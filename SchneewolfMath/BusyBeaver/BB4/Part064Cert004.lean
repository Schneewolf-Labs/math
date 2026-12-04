import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part064
noncomputable def c662M : Machine 4 := unpackMachine4 767701447
noncomputable def c662t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xff3ffcc3f303fb0fecfcf031f037cfc0000cfc00c4c32
noncomputable def c662S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c662t⟩
theorem c662t_closed : every (GhostNGram.checkLocal c662M c662S 1) c662t.values = true := by
  decide +kernel
noncomputable def c662 : VerifiedNonhalting4 := ⟨c662M,
  GhostNGram.check_neverHalts c662M c662S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c662t_closed)⟩
noncomputable def c663M : Machine 4 := unpackMachine4 767717447
noncomputable def c663tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0dc0c400dc037cfc0000c0033f0031
noncomputable def c663tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcf3f33fcf03303fb0fe00cc3f3
noncomputable def c663t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c663tl c663tr
noncomputable def c663S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c663t⟩
theorem c663tl_closed : every (GhostNGram.checkLocal c663M c663S 1) c663tl.values = true := by
  decide +kernel
theorem c663tr_closed : every (GhostNGram.checkLocal c663M c663S 1) c663tr.values = true := by
  decide +kernel
theorem c663t_closed : every (GhostNGram.checkLocal c663M c663S 1) c663t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c663tl c663tr (by decide +kernel) c663tl_closed c663tr_closed
noncomputable def c663 : VerifiedNonhalting4 := ⟨c663M,
  GhostNGram.check_neverHalts c663M c663S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c663t_closed)⟩
noncomputable def c664M : Machine 4 := unpackMachine4 767741447
noncomputable def c664t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3f034c3203f800d0000cfc00c4c0d
noncomputable def c664S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c664t⟩
theorem c664t_closed : every (GhostNGram.checkLocal c664M c664S 1) c664t.values = true := by
  decide +kernel
noncomputable def c664 : VerifiedNonhalting4 := ⟨c664M,
  GhostNGram.check_neverHalts c664M c664S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c664t_closed)⟩
noncomputable def c665M : Machine 4 := unpackMachine4 767773447
noncomputable def c665t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3f0f4c3203f80310003c0033f0c3d
noncomputable def c665S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c665t⟩
theorem c665t_closed : every (GhostNGram.checkLocal c665M c665S 1) c665t.values = true := by
  decide +kernel
noncomputable def c665 : VerifiedNonhalting4 := ⟨c665M,
  GhostNGram.check_neverHalts c665M c665S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c665t_closed)⟩
noncomputable def c666M : Machine 4 := unpackMachine4 767797447
noncomputable def c666t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfccc3203fbc3300c4c3d0003c0033f3c3d
noncomputable def c666S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c666t⟩
theorem c666t_closed : every (GhostNGram.checkLocal c666M c666S 1) c666t.values = true := by
  decide +kernel
noncomputable def c666 : VerifiedNonhalting4 := ⟨c666M,
  GhostNGram.check_neverHalts c666M c666S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c666t_closed)⟩
noncomputable def c667M : Machine 4 := unpackMachine4 767813447
noncomputable def c667t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3f330c80fe00c400033f3c3d
noncomputable def c667S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c667t⟩
theorem c667t_closed : every (GhostNGram.checkLocal c667M c667S 1) c667t.values = true := by
  decide +kernel
noncomputable def c667 : VerifiedNonhalting4 := ⟨c667M,
  GhostNGram.check_neverHalts c667M c667S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c667t_closed)⟩
noncomputable def c668M : Machine 4 := unpackMachine4 8447685467
noncomputable def c668t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3f3c3f3333c3fe03fbcfefff8ff230c8cf23ff00000cf0cfc00c7c3e
noncomputable def c668S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c668t⟩
theorem c668t_closed : every (GhostNGram.checkLocal c668M c668S 1) c668t.values = true := by
  decide +kernel
noncomputable def c668 : VerifiedNonhalting4 := ⟨c668M,
  GhostNGram.check_neverHalts c668M c668S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c668t_closed)⟩
noncomputable def c669M : Machine 4 := unpackMachine4 21247685467
noncomputable def c669tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fc833130c8cf20ff0ffc00003c033f0031
noncomputable def c669tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ffc3f333fc3ff0ff8ffe03f8cfef3fbffe
noncomputable def c669t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c669tl c669tr
noncomputable def c669S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c669t⟩
theorem c669tl_closed : every (GhostNGram.checkLocal c669M c669S 1) c669tl.values = true := by
  decide +kernel
theorem c669tr_closed : every (GhostNGram.checkLocal c669M c669S 1) c669tr.values = true := by
  decide +kernel
theorem c669t_closed : every (GhostNGram.checkLocal c669M c669S 1) c669t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c669tl c669tr (by decide +kernel) c669tl_closed c669tr_closed
noncomputable def c669 : VerifiedNonhalting4 := ⟨c669M,
  GhostNGram.check_neverHalts c669M c669S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c669t_closed)⟩
noncomputable def c670M : Machine 4 := unpackMachine4 2047685487
noncomputable def c670tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c3203fbc31c0c4c3130c8cfcf3f00fc0003000c3f0031
noncomputable def c670tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f3ffcff03c3cfcf3cff3ffcc3f333fbcfecfccc0f
noncomputable def c670t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12542) c670tl c670tr
noncomputable def c670S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c670t⟩
theorem c670tl_closed : every (GhostNGram.checkLocal c670M c670S 1) c670tl.values = true := by
  decide +kernel
theorem c670tr_closed : every (GhostNGram.checkLocal c670M c670S 1) c670tr.values = true := by
  decide +kernel
theorem c670t_closed : every (GhostNGram.checkLocal c670M c670S 1) c670t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12542) c670tl c670tr (by decide +kernel) c670tl_closed c670tr_closed
noncomputable def c670 : VerifiedNonhalting4 := ⟨c670M,
  GhostNGram.check_neverHalts c670M c670S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c670t_closed)⟩
noncomputable def c671M : Machine 4 := unpackMachine4 3327685487
noncomputable def c671t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ff3f03f3f3c3f83f33fcf03130cbcfc0000cfc00c40fe
noncomputable def c671S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c671t⟩
theorem c671t_closed : every (GhostNGram.checkLocal c671M c671S 1) c671t.values = true := by
  decide +kernel
noncomputable def c671 : VerifiedNonhalting4 := ⟨c671M,
  GhostNGram.check_neverHalts c671M c671S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c671t_closed)⟩
noncomputable def c672M : Machine 4 := unpackMachine4 11007685487
noncomputable def c672tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f20cc8f3203c80310000cfc3ff0c32
noncomputable def c672tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3c0cff33fc0f3cf80fe0fcff0f
noncomputable def c672t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c672tl c672tr
noncomputable def c672S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c672t⟩
theorem c672tl_closed : every (GhostNGram.checkLocal c672M c672S 1) c672tl.values = true := by
  decide +kernel
theorem c672tr_closed : every (GhostNGram.checkLocal c672M c672S 1) c672tr.values = true := by
  decide +kernel
theorem c672t_closed : every (GhostNGram.checkLocal c672M c672S 1) c672t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c672tl c672tr (by decide +kernel) c672tl_closed c672tr_closed
noncomputable def c672 : VerifiedNonhalting4 := ⟨c672M,
  GhostNGram.check_neverHalts c672M c672S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c672t_closed)⟩
noncomputable def c673M : Machine 4 := unpackMachine4 17407685487
noncomputable def c673t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfffffffc3ff3f83f30fffc3203f80310000cfc30c8cfe
noncomputable def c673S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c673t⟩
theorem c673t_closed : every (GhostNGram.checkLocal c673M c673S 1) c673t.values = true := by
  decide +kernel
noncomputable def c673 : VerifiedNonhalting4 := ⟨c673M,
  GhostNGram.check_neverHalts c673M c673S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c673t_closed)⟩
noncomputable def c674M : Machine 4 := unpackMachine4 21247685487
noncomputable def c674t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3c3f03f83f300c400033f0c32
noncomputable def c674S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c674t⟩
theorem c674t_closed : every (GhostNGram.checkLocal c674M c674S 1) c674t.values = true := by
  decide +kernel
noncomputable def c674 : VerifiedNonhalting4 := ⟨c674M,
  GhostNGram.check_neverHalts c674M c674S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c674t_closed)⟩
noncomputable def c675M : Machine 4 := unpackMachine4 23807685487
noncomputable def c675t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfffffff0fcffe0fcfcff03f8c320fc8ffc0000cfc00c4cfe
noncomputable def c675S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c675t⟩
theorem c675t_closed : every (GhostNGram.checkLocal c675M c675S 1) c675t.values = true := by
  decide +kernel
noncomputable def c675 : VerifiedNonhalting4 := ⟨c675M,
  GhostNGram.check_neverHalts c675M c675S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c675t_closed)⟩
noncomputable def c676M : Machine 4 := unpackMachine4 25087685487
noncomputable def c676t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfffffffcfff0fccff0ffcc3203f8ffc0000cfc00c43f3
noncomputable def c676S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c676t⟩
theorem c676t_closed : every (GhostNGram.checkLocal c676M c676S 1) c676t.values = true := by
  decide +kernel
noncomputable def c676 : VerifiedNonhalting4 := ⟨c676M,
  GhostNGram.check_neverHalts c676M c676S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c676t_closed)⟩
noncomputable def c677M : Machine 4 := unpackMachine4 767701547
noncomputable def c677t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f30f34c3203f800d0000cfc00c40cd
noncomputable def c677S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c677t⟩
theorem c677t_closed : every (GhostNGram.checkLocal c677M c677S 1) c677t.values = true := by
  decide +kernel
noncomputable def c677 : VerifiedNonhalting4 := ⟨c677M,
  GhostNGram.check_neverHalts c677M c677S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c677t_closed)⟩
noncomputable def c678M : Machine 4 := unpackMachine4 831693227
noncomputable def c678t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xff3ffcc3f303fb0fecfccccdf334031000300cc0c4c32
noncomputable def c678S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c678t⟩
theorem c678t_closed : every (GhostNGram.checkLocal c678M c678S 1) c678t.values = true := by
  decide +kernel
noncomputable def c678 : VerifiedNonhalting4 := ⟨c678M,
  GhostNGram.check_neverHalts c678M c678S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c678t_closed)⟩
noncomputable def c679M : Machine 4 := unpackMachine4 831693247
noncomputable def c679t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xff3ffcc3f303fb0fecfccccdf334031000300cc0c4c32
noncomputable def c679S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c679t⟩
theorem c679t_closed : every (GhostNGram.checkLocal c679M c679S 1) c679t.values = true := by
  decide +kernel
noncomputable def c679 : VerifiedNonhalting4 := ⟨c679M,
  GhostNGram.check_neverHalts c679M c679S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c679t_closed)⟩
noncomputable def c680M : Machine 4 := unpackMachine4 831693267
noncomputable def c680tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x13a78007d65ad7403b6d3000000022810012002f51409d00edb4c000000004034fd0000b1c02740002cb135d00edb4c
noncomputable def c680tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x1db3ea67eac0000e08002800058a0000002e25ab5a9db3d75001276cf5d409a9db3d754d6a76cf5d53ab0000382
noncomputable def c680tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2999900470629) c680tll c680tlr
noncomputable def c680trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2ba780ed9ead3f4001db6800480ed9ea4e9e03b67aab5d1db3ebeaeac001f2d809d1db3ebe4d7476cfaf809d00076da
noncomputable def c680trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xad6ad9f6bac09ab67daeb4d6ad9f6baeb5d00f97db0000d9f520c09d00f97db4d7403e5f6c004b67daeb
noncomputable def c680tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1512579) c680trl c680trr
noncomputable def c680t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1351572552886) c680tl c680tr
noncomputable def c680S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x1db301da002c0038000), (unpackWindows 11 3 5 0x15ae935d69fa02755ad535a8135ae9e9d3c0048000), c680t⟩
theorem c680tll_closed : every (GhostNGram.checkLocal c680M c680S 2) c680tll.values = true := by
  decide +kernel
theorem c680tlr_closed : every (GhostNGram.checkLocal c680M c680S 2) c680tlr.values = true := by
  decide +kernel
theorem c680tl_closed : every (GhostNGram.checkLocal c680M c680S 2) c680tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2999900470629) c680tll c680tlr (by decide +kernel) c680tll_closed c680tlr_closed
theorem c680trl_closed : every (GhostNGram.checkLocal c680M c680S 2) c680trl.values = true := by
  decide +kernel
theorem c680trr_closed : every (GhostNGram.checkLocal c680M c680S 2) c680trr.values = true := by
  decide +kernel
theorem c680tr_closed : every (GhostNGram.checkLocal c680M c680S 2) c680tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1512579) c680trl c680trr (by decide +kernel) c680trl_closed c680trr_closed
theorem c680t_closed : every (GhostNGram.checkLocal c680M c680S 2) c680t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1351572552886) c680tl c680tr (by decide +kernel) c680tl_closed c680tr_closed
noncomputable def c680 : VerifiedNonhalting4 := ⟨c680M,
  GhostNGram.check_neverHalts c680M c680S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c680t_closed)⟩
noncomputable def c681M : Machine 4 := unpackMachine4 831693327
noncomputable def c681t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f33334c3203f80310000c00c03000d
noncomputable def c681S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c681t⟩
theorem c681t_closed : every (GhostNGram.checkLocal c681M c681S 1) c681t.values = true := by
  decide +kernel
noncomputable def c681 : VerifiedNonhalting4 := ⟨c681M,
  GhostNGram.check_neverHalts c681M c681S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c681t_closed)⟩
noncomputable def c682M : Machine 4 := unpackMachine4 831693367
noncomputable def c682t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3f330c80fe00c4000c030ccd
noncomputable def c682S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c682t⟩
theorem c682t_closed : every (GhostNGram.checkLocal c682M c682S 1) c682t.values = true := by
  decide +kernel
noncomputable def c682 : VerifiedNonhalting4 := ⟨c682M,
  GhostNGram.check_neverHalts c682M c682S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c682t_closed)⟩
noncomputable def c683M : Machine 4 := unpackMachine4 831693427
noncomputable def c683t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffcf3f33fcf0fe30c80fe0fccccd003700d00c4000300303cc0c7ccd
noncomputable def c683S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c683t⟩
theorem c683t_closed : every (GhostNGram.checkLocal c683M c683S 1) c683t.values = true := by
  decide +kernel
noncomputable def c683 : VerifiedNonhalting4 := ⟨c683M,
  GhostNGram.check_neverHalts c683M c683S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c683t_closed)⟩
noncomputable def c684M : Machine 4 := unpackMachine4 831693467
noncomputable def c684t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xff3ffcc3f303fb0fecfccccdf334031000303cc0c4c32
noncomputable def c684S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c684t⟩
theorem c684t_closed : every (GhostNGram.checkLocal c684M c684S 1) c684t.values = true := by
  decide +kernel
noncomputable def c684 : VerifiedNonhalting4 := ⟨c684M,
  GhostNGram.check_neverHalts c684M c684S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c684t_closed)⟩
noncomputable def c685M : Machine 4 := unpackMachine4 831693527
noncomputable def c685tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x31c0f30fccff03c000000c03300fc0
noncomputable def c685tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f33fc80fe0ff8c320c34ccd3f34cf2
noncomputable def c685t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c685tl c685tr
noncomputable def c685S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c685t⟩
theorem c685tl_closed : every (GhostNGram.checkLocal c685M c685S 1) c685tl.values = true := by
  decide +kernel
theorem c685tr_closed : every (GhostNGram.checkLocal c685M c685S 1) c685tr.values = true := by
  decide +kernel
theorem c685t_closed : every (GhostNGram.checkLocal c685M c685S 1) c685t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c685tl c685tr (by decide +kernel) c685tl_closed c685tr_closed
noncomputable def c685 : VerifiedNonhalting4 := ⟨c685M,
  GhostNGram.check_neverHalts c685M c685S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c685t_closed)⟩
noncomputable def c686M : Machine 4 := unpackMachine4 831693567
noncomputable def c686t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3fe0fccff230c8cf203f803133370fc000303ccff0fcd
noncomputable def c686S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c686t⟩
theorem c686t_closed : every (GhostNGram.checkLocal c686M c686S 1) c686t.values = true := by
  decide +kernel
noncomputable def c686 : VerifiedNonhalting4 := ⟨c686M,
  GhostNGram.check_neverHalts c686M c686S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c686t_closed)⟩
noncomputable def c687M : Machine 4 := unpackMachine4 831701207
noncomputable def c687t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xff3ffcc3f303fb0fecfccccdf3370310000031c034c32
noncomputable def c687S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c687t⟩
theorem c687t_closed : every (GhostNGram.checkLocal c687M c687S 1) c687t.values = true := by
  decide +kernel
noncomputable def c687 : VerifiedNonhalting4 := ⟨c687M,
  GhostNGram.check_neverHalts c687M c687S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c687t_closed)⟩
noncomputable def c688M : Machine 4 := unpackMachine4 8511709207
noncomputable def c688tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfcc8f0f20f337c0320c0c8f00d3fc340031000000f00030c430cd
noncomputable def c688tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfcc0fcf0fff830f30f3cc00fe033f8c03ef3fc8fff233cf833fe
noncomputable def c688t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246770) c688tl c688tr
noncomputable def c688S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0xf0c0), c688t⟩
theorem c688tl_closed : every (GhostNGram.checkLocal c688M c688S 2) c688tl.values = true := by
  decide +kernel
theorem c688tr_closed : every (GhostNGram.checkLocal c688M c688S 2) c688tr.values = true := by
  decide +kernel
theorem c688t_closed : every (GhostNGram.checkLocal c688M c688S 2) c688t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246770) c688tl c688tr (by decide +kernel) c688tl_closed c688tr_closed
noncomputable def c688 : VerifiedNonhalting4 := ⟨c688M,
  GhostNGram.check_neverHalts c688M c688S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c688t_closed)⟩
noncomputable def c689M : Machine 4 := unpackMachine4 2111717207
noncomputable def c689t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ff3c03f3f3c3f83f33fcfccd30cb031000003133340fe
noncomputable def c689S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c689t⟩
theorem c689t_closed : every (GhostNGram.checkLocal c689M c689S 1) c689t.values = true := by
  decide +kernel
noncomputable def c689 : VerifiedNonhalting4 := ⟨c689M,
  GhostNGram.check_neverHalts c689M c689S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c689t_closed)⟩
noncomputable def c690M : Machine 4 := unpackMachine4 8511717207
noncomputable def c690tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3f0c8f0320f0c83ccd0003430cd0c0c83c310c0c40c3103c0000000c0003c00000c43f31
noncomputable def c690tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3f3ccf0f00f3cc00f030cc03f33303c3ffe033f83cfe003f8ff323cfc8fff20c3f80033
noncomputable def c690t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16178) c690tl c690tr
noncomputable def c690S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 2 3 2 0xc0), c690t⟩
theorem c690tl_closed : every (GhostNGram.checkLocal c690M c690S 2) c690tl.values = true := by
  decide +kernel
theorem c690tr_closed : every (GhostNGram.checkLocal c690M c690S 2) c690tr.values = true := by
  decide +kernel
theorem c690t_closed : every (GhostNGram.checkLocal c690M c690S 2) c690t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16178) c690tl c690tr (by decide +kernel) c690tl_closed c690tr_closed
noncomputable def c690 : VerifiedNonhalting4 := ⟨c690M,
  GhostNGram.check_neverHalts c690M c690S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c690t_closed)⟩
noncomputable def c691M : Machine 4 := unpackMachine4 21311717207
noncomputable def c691tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcfc03cf000fc0c3f0033c00000030c0cc30333c0
noncomputable def c691tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f3103cc70f3133cc70031cff00ffc0000c73031
noncomputable def c691tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16320) c691tlll c691tllr
noncomputable def c691tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33f0dc3c34cf0d0fc34c30d0c034030dc0c340f0d
noncomputable def c691tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc0cb3fcd3ff34f3cdcc33433cdccf343fcd
noncomputable def c691tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12493) c691tlrl c691tlrr
noncomputable def c691tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212785) c691tll c691tlr
noncomputable def c691trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30fe3ffc800fec03f83ff20cfcb33f23cfcb3ff2
noncomputable def c691trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc03ccc033003cc3ffe03ffb0ffe33ffb3ffe
noncomputable def c691trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209150) c691trll c691trlr
noncomputable def c691trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc0ff0ffcf3ff3300ff0ff3c0fccc3f303fcccff3
noncomputable def c691trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf3fff0fff33fffc3ff00fff03ff30ffc0fff
noncomputable def c691trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246015) c691trrl c691trrr
noncomputable def c691tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1011) c691trl c691trr
noncomputable def c691t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61490) c691tl c691tr
noncomputable def c691S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 6 3 2 0x3f30ccc00), c691t⟩
theorem c691tlll_closed : every (GhostNGram.checkLocal c691M c691S 2) c691tlll.values = true := by
  decide +kernel
theorem c691tllr_closed : every (GhostNGram.checkLocal c691M c691S 2) c691tllr.values = true := by
  decide +kernel
theorem c691tll_closed : every (GhostNGram.checkLocal c691M c691S 2) c691tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16320) c691tlll c691tllr (by decide +kernel) c691tlll_closed c691tllr_closed
theorem c691tlrl_closed : every (GhostNGram.checkLocal c691M c691S 2) c691tlrl.values = true := by
  decide +kernel
theorem c691tlrr_closed : every (GhostNGram.checkLocal c691M c691S 2) c691tlrr.values = true := by
  decide +kernel
theorem c691tlr_closed : every (GhostNGram.checkLocal c691M c691S 2) c691tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12493) c691tlrl c691tlrr (by decide +kernel) c691tlrl_closed c691tlrr_closed
theorem c691tl_closed : every (GhostNGram.checkLocal c691M c691S 2) c691tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212785) c691tll c691tlr (by decide +kernel) c691tll_closed c691tlr_closed
theorem c691trll_closed : every (GhostNGram.checkLocal c691M c691S 2) c691trll.values = true := by
  decide +kernel
theorem c691trlr_closed : every (GhostNGram.checkLocal c691M c691S 2) c691trlr.values = true := by
  decide +kernel
theorem c691trl_closed : every (GhostNGram.checkLocal c691M c691S 2) c691trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209150) c691trll c691trlr (by decide +kernel) c691trll_closed c691trlr_closed
theorem c691trrl_closed : every (GhostNGram.checkLocal c691M c691S 2) c691trrl.values = true := by
  decide +kernel
theorem c691trrr_closed : every (GhostNGram.checkLocal c691M c691S 2) c691trrr.values = true := by
  decide +kernel
theorem c691trr_closed : every (GhostNGram.checkLocal c691M c691S 2) c691trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246015) c691trrl c691trrr (by decide +kernel) c691trrl_closed c691trrr_closed
theorem c691tr_closed : every (GhostNGram.checkLocal c691M c691S 2) c691tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1011) c691trl c691trr (by decide +kernel) c691trl_closed c691trr_closed
theorem c691t_closed : every (GhostNGram.checkLocal c691M c691S 2) c691t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61490) c691tl c691tr (by decide +kernel) c691tl_closed c691tr_closed
noncomputable def c691 : VerifiedNonhalting4 := ⟨c691M,
  GhostNGram.check_neverHalts c691M c691S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c691t_closed)⟩
noncomputable def c692M : Machine 4 := unpackMachine4 831773247
noncomputable def c692t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xff3ffcc3f303fb0fecfcccfdf3f40310003c0cc0c4c32
noncomputable def c692S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c692t⟩
theorem c692t_closed : every (GhostNGram.checkLocal c692M c692S 1) c692t.values = true := by
  decide +kernel
noncomputable def c692 : VerifiedNonhalting4 := ⟨c692M,
  GhostNGram.check_neverHalts c692M c692S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c692t_closed)⟩
noncomputable def c693M : Machine 4 := unpackMachine4 831773327
noncomputable def c693t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f333f4c3203fbc0c000000c3030031
noncomputable def c693S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c693t⟩
theorem c693t_closed : every (GhostNGram.checkLocal c693M c693S 1) c693t.values = true := by
  decide +kernel
noncomputable def c693 : VerifiedNonhalting4 := ⟨c693M,
  GhostNGram.check_neverHalts c693M c693S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c693t_closed)⟩
noncomputable def c694M : Machine 4 := unpackMachine4 831773527
noncomputable def c694tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x310ff0ffcfff0cfc00003c0f0f3cfc
noncomputable def c694tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcc0fe0ff8cf233f4ffd30c8ff2
noncomputable def c694t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c694tl c694tr
noncomputable def c694S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c694t⟩
theorem c694tl_closed : every (GhostNGram.checkLocal c694M c694S 1) c694tl.values = true := by
  decide +kernel
theorem c694tr_closed : every (GhostNGram.checkLocal c694M c694S 1) c694tr.values = true := by
  decide +kernel
theorem c694t_closed : every (GhostNGram.checkLocal c694M c694S 1) c694t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c694tl c694tr (by decide +kernel) c694tl_closed c694tr_closed
noncomputable def c694 : VerifiedNonhalting4 := ⟨c694M,
  GhostNGram.check_neverHalts c694M c694S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c694t_closed)⟩
noncomputable def c695M : Machine 4 := unpackMachine4 831813427
noncomputable def c695t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f330c80fef0f403130f4cfdf3f00fc33f0c3c0003c00f0f03fc
noncomputable def c695S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c695t⟩
theorem c695t_closed : every (GhostNGram.checkLocal c695M c695S 1) c695t.values = true := by
  decide +kernel
noncomputable def c695 : VerifiedNonhalting4 := ⟨c695M,
  GhostNGram.check_neverHalts c695M c695S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c695t_closed)⟩
noncomputable def c696M : Machine 4 := unpackMachine4 2239685247
noncomputable def c696t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccff33cff30fcf3f3ffccc3203f8031000300cc0c70fe
noncomputable def c696S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c696t⟩
theorem c696t_closed : every (GhostNGram.checkLocal c696M c696S 1) c696t.values = true := by
  decide +kernel
noncomputable def c696 : VerifiedNonhalting4 := ⟨c696M,
  GhostNGram.check_neverHalts c696M c696S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c696t_closed)⟩
noncomputable def c697M : Machine 4 := unpackMachine4 3519693207
noncomputable def c697t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccff33cff30fcf3f3ffccc3203fb0310000031c0370fe
noncomputable def c697S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c697t⟩
theorem c697t_closed : every (GhostNGram.checkLocal c697M c697S 1) c697t.values = true := by
  decide +kernel
noncomputable def c697 : VerifiedNonhalting4 := ⟨c697M,
  GhostNGram.check_neverHalts c697M c697S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c697t_closed)⟩
noncomputable def c698M : Machine 4 := unpackMachine4 3519733207
noncomputable def c698t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccf30c80fe0fcc00d0000c0000c700d
noncomputable def c698S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c698t⟩
theorem c698t_closed : every (GhostNGram.checkLocal c698M c698S 1) c698t.values = true := by
  decide +kernel
noncomputable def c698 : VerifiedNonhalting4 := ⟨c698M,
  GhostNGram.check_neverHalts c698M c698S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c698t_closed)⟩
noncomputable def c699M : Machine 4 := unpackMachine4 3519773207
noncomputable def c699t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ccfffccccfcfcf0fe0fccff330c803dc0f40310000c00c0c40fe
noncomputable def c699S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c699t⟩
theorem c699t_closed : every (GhostNGram.checkLocal c699M c699S 1) c699t.values = true := by
  decide +kernel
noncomputable def c699 : VerifiedNonhalting4 := ⟨c699M,
  GhostNGram.check_neverHalts c699M c699S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c699t_closed)⟩
noncomputable def c700M : Machine 4 := unpackMachine4 3519813207
noncomputable def c700tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3f703d0cf733d3f0003100000c03300331
noncomputable def c700tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcf0ff83f3333cff230c8f3233c80fe
noncomputable def c700t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c700tl c700tr
noncomputable def c700S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c700t⟩
theorem c700tl_closed : every (GhostNGram.checkLocal c700M c700S 1) c700tl.values = true := by
  decide +kernel
theorem c700tr_closed : every (GhostNGram.checkLocal c700M c700S 1) c700tr.values = true := by
  decide +kernel
theorem c700t_closed : every (GhostNGram.checkLocal c700M c700S 1) c700t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c700tl c700tr (by decide +kernel) c700tl_closed c700tr_closed
noncomputable def c700 : VerifiedNonhalting4 := ⟨c700M,
  GhostNGram.check_neverHalts c700M c700S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c700t_closed)⟩
noncomputable def c701M : Machine 4 := unpackMachine4 8639685387
noncomputable def c701tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xccc323cc80fef03030c000000c3030031
noncomputable def c701tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x333cc0ff03ff0ff3cc3f3f0ccf33fccc00f
noncomputable def c701t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3123) c701tl c701tr
noncomputable def c701S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c701t⟩
theorem c701tl_closed : every (GhostNGram.checkLocal c701M c701S 1) c701tl.values = true := by
  decide +kernel
theorem c701tr_closed : every (GhostNGram.checkLocal c701M c701S 1) c701tr.values = true := by
  decide +kernel
theorem c701t_closed : every (GhostNGram.checkLocal c701M c701S 1) c701t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3123) c701tl c701tr (by decide +kernel) c701tl_closed c701tr_closed
noncomputable def c701 : VerifiedNonhalting4 := ⟨c701M,
  GhostNGram.check_neverHalts c701M c701S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c701t_closed)⟩
noncomputable def c702M : Machine 4 := unpackMachine4 8639685447
noncomputable def c702t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccff0f80fe0fcccf1000033c00c4c32
noncomputable def c702S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c702t⟩
theorem c702t_closed : every (GhostNGram.checkLocal c702M c702S 1) c702t.values = true := by
  decide +kernel
noncomputable def c702 : VerifiedNonhalting4 := ⟨c702M,
  GhostNGram.check_neverHalts c702M c702S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c702t_closed)⟩
noncomputable def c703M : Machine 4 := unpackMachine4 15039685227
noncomputable def c703tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c3203fbc31c0c4c3130c8cccf33300c0003000f030031
noncomputable def c703tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fffffff3fc3ffcffcff3ffcc3f333fbcfecfcccff
noncomputable def c703t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12542) c703tl c703tr
noncomputable def c703S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c703t⟩
theorem c703tl_closed : every (GhostNGram.checkLocal c703M c703S 1) c703tl.values = true := by
  decide +kernel
theorem c703tr_closed : every (GhostNGram.checkLocal c703M c703S 1) c703tr.values = true := by
  decide +kernel
theorem c703t_closed : every (GhostNGram.checkLocal c703M c703S 1) c703t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12542) c703tl c703tr (by decide +kernel) c703tl_closed c703tr_closed
noncomputable def c703 : VerifiedNonhalting4 := ⟨c703M,
  GhostNGram.check_neverHalts c703M c703S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c703t_closed)⟩
noncomputable def c704M : Machine 4 := unpackMachine4 15039685247
noncomputable def c704t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfff3fcff30fcf3f3ffccc3203f80310003c0cc0c70fe
noncomputable def c704S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c704t⟩
theorem c704t_closed : every (GhostNGram.checkLocal c704M c704S 1) c704t.values = true := by
  decide +kernel
noncomputable def c704 : VerifiedNonhalting4 := ⟨c704M,
  GhostNGram.check_neverHalts c704M c704S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c704t_closed)⟩
noncomputable def c705M : Machine 4 := unpackMachine4 15039685267
noncomputable def c705tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x303fbc0fefc3c830323c3c800fe000c4f3ccfcf33f00c00000f00c0cf33c032
noncomputable def c705tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xffffffffc0fff3c3fff0ff0fffcf3f3fcfcc03f33cffbf3fe0cfcc30ff
noncomputable def c705t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13310) c705tl c705tr
noncomputable def c705S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c705t⟩
theorem c705tl_closed : every (GhostNGram.checkLocal c705M c705S 2) c705tl.values = true := by
  decide +kernel
theorem c705tr_closed : every (GhostNGram.checkLocal c705M c705S 2) c705tr.values = true := by
  decide +kernel
theorem c705t_closed : every (GhostNGram.checkLocal c705M c705S 2) c705t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13310) c705tl c705tr (by decide +kernel) c705tl_closed c705tr_closed
noncomputable def c705 : VerifiedNonhalting4 := ⟨c705M,
  GhostNGram.check_neverHalts c705M c705S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c705t_closed)⟩
noncomputable def c706M : Machine 4 := unpackMachine4 15039685287
noncomputable def c706t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3ffff333ff3f3f0cc3f33fcf03303fb0fec0c4000f03003130c8c33
noncomputable def c706S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c706t⟩
theorem c706t_closed : every (GhostNGram.checkLocal c706M c706S 1) c706t.values = true := by
  decide +kernel
noncomputable def c706 : VerifiedNonhalting4 := ⟨c706M,
  GhostNGram.check_neverHalts c706M c706S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c706t_closed)⟩
noncomputable def c707M : Machine 4 := unpackMachine4 15039685327
noncomputable def c707t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcff30c80fe0fcfc0c000000c3030031
noncomputable def c707S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c707t⟩
theorem c707t_closed : every (GhostNGram.checkLocal c707M c707S 1) c707t.values = true := by
  decide +kernel
noncomputable def c707 : VerifiedNonhalting4 := ⟨c707M,
  GhostNGram.check_neverHalts c707M c707S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c707t_closed)⟩
noncomputable def c708M : Machine 4 := unpackMachine4 15039685467
noncomputable def c708tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0f8c32f0cbcfc0003c3c33f0031
noncomputable def c708tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccff33fbcfe0fcfcff
noncomputable def c708t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c708tl c708tr
noncomputable def c708S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c708t⟩
theorem c708tl_closed : every (GhostNGram.checkLocal c708M c708S 1) c708tl.values = true := by
  decide +kernel
theorem c708tr_closed : every (GhostNGram.checkLocal c708M c708S 1) c708tr.values = true := by
  decide +kernel
theorem c708t_closed : every (GhostNGram.checkLocal c708M c708S 1) c708t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c708tl c708tr (by decide +kernel) c708tl_closed c708tr_closed
noncomputable def c708 : VerifiedNonhalting4 := ⟨c708M,
  GhostNGram.check_neverHalts c708M c708S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c708t_closed)⟩
noncomputable def c709M : Machine 4 := unpackMachine4 15039685487
noncomputable def c709t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33ffc330fccc320003c3c00c40fe
noncomputable def c709S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c709t⟩
theorem c709t_closed : every (GhostNGram.checkLocal c709M c709S 1) c709t.values = true := by
  decide +kernel
noncomputable def c709 : VerifiedNonhalting4 := ⟨c709M,
  GhostNGram.check_neverHalts c709M c709S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c709t_closed)⟩
noncomputable def c710M : Machine 4 := unpackMachine4 15039685527
noncomputable def c710tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x310ff0ffcfff0cfc00003c0f0f3cfc
noncomputable def c710tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffc3f333fc0fe30c8cf23fc83fe
noncomputable def c710t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c710tl c710tr
noncomputable def c710S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c710t⟩
theorem c710tl_closed : every (GhostNGram.checkLocal c710M c710S 1) c710tl.values = true := by
  decide +kernel
theorem c710tr_closed : every (GhostNGram.checkLocal c710M c710S 1) c710tr.values = true := by
  decide +kernel
theorem c710t_closed : every (GhostNGram.checkLocal c710M c710S 1) c710t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c710tl c710tr (by decide +kernel) c710tl_closed c710tr_closed
noncomputable def c710 : VerifiedNonhalting4 := ⟨c710M,
  GhostNGram.check_neverHalts c710M c710S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c710t_closed)⟩
noncomputable def c711M : Machine 4 := unpackMachine4 15039685567
noncomputable def c711t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ffccff0ffcffe33f83fe0fccc32fff0031f3f0000f0f0cfc3ff00fe
noncomputable def c711S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c711t⟩
theorem c711t_closed : every (GhostNGram.checkLocal c711M c711S 1) c711t.values = true := by
  decide +kernel
noncomputable def c711 : VerifiedNonhalting4 := ⟨c711M,
  GhostNGram.check_neverHalts c711M c711S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c711t_closed)⟩
noncomputable def c712M : Machine 4 := unpackMachine4 15039685587
noncomputable def c712t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xcff03f83f300c4000f0f0c32
noncomputable def c712S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c712t⟩
theorem c712t_closed : every (GhostNGram.checkLocal c712M c712S 1) c712t.values = true := by
  decide +kernel
noncomputable def c712 : VerifiedNonhalting4 := ⟨c712M,
  GhostNGram.check_neverHalts c712M c712S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c712t_closed)⟩
noncomputable def c713M : Machine 4 := unpackMachine4 16319773207
noncomputable def c713t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcff30c80fe0fccc3d0003c0000c7c3d
noncomputable def c713S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c713t⟩
theorem c713t_closed : every (GhostNGram.checkLocal c713M c713S 1) c713t.values = true := by
  decide +kernel
noncomputable def c713 : VerifiedNonhalting4 := ⟨c713M,
  GhostNGram.check_neverHalts c713M c713S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c713t_closed)⟩
noncomputable def c714M : Machine 4 := unpackMachine4 21439685387
noncomputable def c714tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fc80fe30c8f3233c8fcc00c4ccc00000c00f30331
noncomputable def c714tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffff3f33ffcff3fcfc3f0ccccf30fcc33f
noncomputable def c714t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1022) c714tl c714tr
noncomputable def c714S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c714t⟩
theorem c714tl_closed : every (GhostNGram.checkLocal c714M c714S 1) c714tl.values = true := by
  decide +kernel
theorem c714tr_closed : every (GhostNGram.checkLocal c714M c714S 1) c714tr.values = true := by
  decide +kernel
theorem c714t_closed : every (GhostNGram.checkLocal c714M c714S 1) c714t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1022) c714tl c714tr (by decide +kernel) c714tl_closed c714tr_closed
noncomputable def c714 : VerifiedNonhalting4 := ⟨c714M,
  GhostNGram.check_neverHalts c714M c714S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c714t_closed)⟩
noncomputable def c715M : Machine 4 := unpackMachine4 15231685227
noncomputable def c715tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x31ccf30f3ccfcf33c0cc00003000c3033033cc
noncomputable def c715tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfffc73ff13ffc7cff103fc70ff133fc43ff1
noncomputable def c715tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196657) c715tll c715tlr
noncomputable def c715trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc3f3fcff803f3c0fcf33fe003fb00fe0cff8f3fe
noncomputable def c715trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfffff3fff3ffffcfff03fff0fff33ffc3fff
noncomputable def c715tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246771) c715trl c715trr
noncomputable def c715t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12338) c715tl c715tr
noncomputable def c715S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c715t⟩
theorem c715tll_closed : every (GhostNGram.checkLocal c715M c715S 2) c715tll.values = true := by
  decide +kernel
theorem c715tlr_closed : every (GhostNGram.checkLocal c715M c715S 2) c715tlr.values = true := by
  decide +kernel
theorem c715tl_closed : every (GhostNGram.checkLocal c715M c715S 2) c715tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196657) c715tll c715tlr (by decide +kernel) c715tll_closed c715tlr_closed
theorem c715trl_closed : every (GhostNGram.checkLocal c715M c715S 2) c715trl.values = true := by
  decide +kernel
theorem c715trr_closed : every (GhostNGram.checkLocal c715M c715S 2) c715trr.values = true := by
  decide +kernel
theorem c715tr_closed : every (GhostNGram.checkLocal c715M c715S 2) c715tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246771) c715trl c715trr (by decide +kernel) c715trl_closed c715trr_closed
theorem c715t_closed : every (GhostNGram.checkLocal c715M c715S 2) c715t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12338) c715tl c715tr (by decide +kernel) c715tl_closed c715tr_closed
noncomputable def c715 : VerifiedNonhalting4 := ⟨c715M,
  GhostNGram.check_neverHalts c715M c715S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c715t_closed)⟩
noncomputable def c716M : Machine 4 := unpackMachine4 15231685287
noncomputable def c716tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3fc43032cc3c4f0f1fc3c433cc000c4f00c00003300cfc03030f1
noncomputable def c716tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfc3fc0fff0c3ff30ff3c3ffc03300fcc33fefc0f800fe300ccc0ff
noncomputable def c716t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61502) c716tl c716tr
noncomputable def c716S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0xfcfcc3300), c716t⟩
theorem c716tl_closed : every (GhostNGram.checkLocal c716M c716S 2) c716tl.values = true := by
  decide +kernel
theorem c716tr_closed : every (GhostNGram.checkLocal c716M c716S 2) c716tr.values = true := by
  decide +kernel
theorem c716t_closed : every (GhostNGram.checkLocal c716M c716S 2) c716t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61502) c716tl c716tr (by decide +kernel) c716tl_closed c716tr_closed
noncomputable def c716 : VerifiedNonhalting4 := ⟨c716M,
  GhostNGram.check_neverHalts c716M c716S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c716t_closed)⟩
noncomputable def c717M : Machine 4 := unpackMachine4 15231685467
noncomputable def c717tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c32f0f80310fc4c32f3f0ffc0003c3c33f3ffc
noncomputable def c717tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffcff0ffcffffff83f333fbcfe3ff8cff
noncomputable def c717t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c717tl c717tr
noncomputable def c717S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c717t⟩
theorem c717tl_closed : every (GhostNGram.checkLocal c717M c717S 1) c717tl.values = true := by
  decide +kernel
theorem c717tr_closed : every (GhostNGram.checkLocal c717M c717S 1) c717tr.values = true := by
  decide +kernel
theorem c717t_closed : every (GhostNGram.checkLocal c717M c717S 1) c717t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c717tl c717tr (by decide +kernel) c717tl_closed c717tr_closed
noncomputable def c717 : VerifiedNonhalting4 := ⟨c717M,
  GhostNGram.check_neverHalts c717M c717S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c717t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part064
