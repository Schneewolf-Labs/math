import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part170
noncomputable def c652M : Machine 4 := unpackMachine4 15758701217
noncomputable def c652tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc3f4cfd30f4ff1ffc40fd0fc40f1c3c7c3000c0c3030c73f1
noncomputable def c652tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc3ff3ffc00cfceff3b03f333bc323038ffd0ff73fdfff7cce
noncomputable def c652t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c652tl c652tr
noncomputable def c652S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c652t⟩
theorem c652tl_closed : every (GhostNGram.checkLocal c652M c652S 1) c652tl.values = true := by
  decide +kernel
theorem c652tr_closed : every (GhostNGram.checkLocal c652M c652S 1) c652tr.values = true := by
  decide +kernel
theorem c652t_closed : every (GhostNGram.checkLocal c652M c652S 1) c652t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c652tl c652tr (by decide +kernel) c652tl_closed c652tr_closed
noncomputable def c652 : VerifiedNonhalting4 := ⟨c652M,
  GhostNGram.check_neverHalts c652M c652S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c652t_closed)⟩
noncomputable def c653M : Machine 4 := unpackMachine4 17037101217
noncomputable def c653tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcfd03f70fd3fc43f1cfc7ff133c40f1c3c4c3000c3030f0c3cf1
noncomputable def c653tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33ffc0ff0ffff3bcce3f3b003f038c023038ffd0ff73fdfff4cce
noncomputable def c653t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c653tl c653tr
noncomputable def c653S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c653t⟩
theorem c653tl_closed : every (GhostNGram.checkLocal c653M c653S 1) c653tl.values = true := by
  decide +kernel
theorem c653tr_closed : every (GhostNGram.checkLocal c653M c653S 1) c653tr.values = true := by
  decide +kernel
theorem c653t_closed : every (GhostNGram.checkLocal c653M c653S 1) c653t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c653tl c653tr (by decide +kernel) c653tl_closed c653tr_closed
noncomputable def c653 : VerifiedNonhalting4 := ⟨c653M,
  GhostNGram.check_neverHalts c653M c653S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c653t_closed)⟩
noncomputable def c654M : Machine 4 := unpackMachine4 17038701217
noncomputable def c654tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfdf3f40fd3fc7ff1c3f70f10fc7c3000c0c3003c73f1
noncomputable def c654tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30ffcfff0033f3bfcec0fcc0e333bffdcff4ffd30cbcce
noncomputable def c654t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c654tl c654tr
noncomputable def c654S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c654t⟩
theorem c654tl_closed : every (GhostNGram.checkLocal c654M c654S 1) c654tl.values = true := by
  decide +kernel
theorem c654tr_closed : every (GhostNGram.checkLocal c654M c654S 1) c654tr.values = true := by
  decide +kernel
theorem c654t_closed : every (GhostNGram.checkLocal c654M c654S 1) c654t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c654tl c654tr (by decide +kernel) c654tl_closed c654tr_closed
noncomputable def c654 : VerifiedNonhalting4 := ⟨c654M,
  GhostNGram.check_neverHalts c654M c654S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c654t_closed)⟩
noncomputable def c655M : Machine 4 := unpackMachine4 23438381217
noncomputable def c655tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0e03f40c233080f100c0c303cc03f1
noncomputable def c655tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xccff03f0cff303333b0030c0f0c3
noncomputable def c655t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3854) c655tl c655tr
noncomputable def c655S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c655t⟩
theorem c655tl_closed : every (GhostNGram.checkLocal c655M c655S 1) c655tl.values = true := by
  decide +kernel
theorem c655tr_closed : every (GhostNGram.checkLocal c655M c655S 1) c655tr.values = true := by
  decide +kernel
theorem c655t_closed : every (GhostNGram.checkLocal c655M c655S 1) c655t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3854) c655tl c655tr (by decide +kernel) c655tl_closed c655tr_closed
noncomputable def c655 : VerifiedNonhalting4 := ⟨c655M,
  GhostNGram.check_neverHalts c655M c655S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c655t_closed)⟩
noncomputable def c656M : Machine 4 := unpackMachine4 23439981217
noncomputable def c656tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3038f0e33c83f23fc80f10fc433000c0c303cc00fd
noncomputable def c656tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffcfff03fccff0ffc30c3c33f3b003cc0f3c3
noncomputable def c656t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3278) c656tl c656tr
noncomputable def c656S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c656t⟩
theorem c656tl_closed : every (GhostNGram.checkLocal c656M c656S 1) c656tl.values = true := by
  decide +kernel
theorem c656tr_closed : every (GhostNGram.checkLocal c656M c656S 1) c656tr.values = true := by
  decide +kernel
theorem c656t_closed : every (GhostNGram.checkLocal c656M c656S 1) c656t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3278) c656tl c656tr (by decide +kernel) c656tl_closed c656tr_closed
noncomputable def c656 : VerifiedNonhalting4 := ⟨c656M,
  GhostNGram.check_neverHalts c656M c656S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c656t_closed)⟩
noncomputable def c657M : Machine 4 := unpackMachine4 24716941257
noncomputable def c657t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcc3c0fcc0e333b00303c43f100c0c300c300fd
noncomputable def c657S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c657t⟩
theorem c657t_closed : every (GhostNGram.checkLocal c657M c657S 1) c657t.values = true := by
  decide +kernel
noncomputable def c657 : VerifiedNonhalting4 := ⟨c657M,
  GhostNGram.check_neverHalts c657M c657S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c657t_closed)⟩
noncomputable def c658M : Machine 4 := unpackMachine4 24716941457
noncomputable def c658tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff4cfdf3f7ff10fc4ff103f4cf1fcf00f10cf003030c3c303cf3cf1
noncomputable def c658tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33ffc0ff0ff3f0ccc3f30ffc3ff3bcce3f3bc0efff4c0e333b003
noncomputable def c658t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c658tl c658tr
noncomputable def c658S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c658t⟩
theorem c658tl_closed : every (GhostNGram.checkLocal c658M c658S 1) c658tl.values = true := by
  decide +kernel
theorem c658tr_closed : every (GhostNGram.checkLocal c658M c658S 1) c658tr.values = true := by
  decide +kernel
theorem c658t_closed : every (GhostNGram.checkLocal c658M c658S 1) c658t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c658tl c658tr (by decide +kernel) c658tl_closed c658tr_closed
noncomputable def c658 : VerifiedNonhalting4 := ⟨c658M,
  GhostNGram.check_neverHalts c658M c658S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c658t_closed)⟩
noncomputable def c659M : Machine 4 := unpackMachine4 397109237
noncomputable def c659t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300303f43c230380cc00c0c3000300f1
noncomputable def c659S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c659t⟩
theorem c659t_closed : every (GhostNGram.checkLocal c659M c659S 1) c659t.values = true := by
  decide +kernel
noncomputable def c659 : VerifiedNonhalting4 := ⟨c659M,
  GhostNGram.check_neverHalts c659M c659S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c659t_closed)⟩
noncomputable def c660M : Machine 4 := unpackMachine4 397109277
noncomputable def c660t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc00c00e303800303c40fd00c0c3003303c2
noncomputable def c660S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c660t⟩
theorem c660t_closed : every (GhostNGram.checkLocal c660M c660S 1) c660t.values = true := by
  decide +kernel
noncomputable def c660 : VerifiedNonhalting4 := ⟨c660M,
  GhostNGram.check_neverHalts c660M c660S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c660t_closed)⟩
noncomputable def c661M : Machine 4 := unpackMachine4 397109337
noncomputable def c661t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3303c30cf0e0f08c0ec00c0cc03c433000c0c303cc00fd
noncomputable def c661S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c661t⟩
theorem c661t_closed : every (GhostNGram.checkLocal c661M c661S 1) c661t.values = true := by
  decide +kernel
noncomputable def c661 : VerifiedNonhalting4 := ⟨c661M,
  GhostNGram.check_neverHalts c661M c661S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c661t_closed)⟩
noncomputable def c662M : Machine 4 := unpackMachine4 397109397
noncomputable def c662t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3303c30f0033038f0e0c0c0f103f4f3000c0c3003303c2
noncomputable def c662S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c662t⟩
theorem c662t_closed : every (GhostNGram.checkLocal c662M c662S 1) c662t.values = true := by
  decide +kernel
noncomputable def c662 : VerifiedNonhalting4 := ⟨c662M,
  GhostNGram.check_neverHalts c662M c662S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c662t_closed)⟩
noncomputable def c663M : Machine 4 := unpackMachine4 397109477
noncomputable def c663t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc00c3c230380f100c0c3003f00fd
noncomputable def c663S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c663t⟩
theorem c663t_closed : every (GhostNGram.checkLocal c663M c663S 1) c663t.values = true := by
  decide +kernel
noncomputable def c663 : VerifiedNonhalting4 := ⟨c663M,
  GhostNGram.check_neverHalts c663M c663S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c663t_closed)⟩
noncomputable def c664M : Machine 4 := unpackMachine4 397109577
noncomputable def c664t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc00c3c230380f100c0c3003f00fd
noncomputable def c664S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c664t⟩
theorem c664t_closed : every (GhostNGram.checkLocal c664M c664S 1) c664t.values = true := by
  decide +kernel
noncomputable def c664 : VerifiedNonhalting4 := ⟨c664M,
  GhostNGram.check_neverHalts c664M c664S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c664t_closed)⟩
noncomputable def c665M : Machine 4 := unpackMachine4 397109597
noncomputable def c665t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcf0f0c30f0f0033038f0ecc0c0fd0ff00f13cc003030c033003f03c2
noncomputable def c665S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c665t⟩
theorem c665t_closed : every (GhostNGram.checkLocal c665M c665S 1) c665t.values = true := by
  decide +kernel
noncomputable def c665 : VerifiedNonhalting4 := ⟨c665M,
  GhostNGram.check_neverHalts c665M c665S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c665t_closed)⟩
noncomputable def c666M : Machine 4 := unpackMachine4 397269217
noncomputable def c666t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x30030f08c0e03c403030c00fd
noncomputable def c666S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c666t⟩
theorem c666t_closed : every (GhostNGram.checkLocal c666M c666S 1) c666t.values = true := by
  decide +kernel
noncomputable def c666 : VerifiedNonhalting4 := ⟨c666M,
  GhostNGram.check_neverHalts c666M c666S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c666t_closed)⟩
noncomputable def c667M : Machine 4 := unpackMachine4 1677429217
noncomputable def c667t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf30380cec00c0fd00c0c3003c43c2
noncomputable def c667S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c667t⟩
theorem c667t_closed : every (GhostNGram.checkLocal c667M c667S 1) c667t.values = true := by
  decide +kernel
noncomputable def c667 : VerifiedNonhalting4 := ⟨c667M,
  GhostNGram.check_neverHalts c667M c667S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c667t_closed)⟩
noncomputable def c668M : Machine 4 := unpackMachine4 11917429217
noncomputable def c668t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c0ce000f00303f43c200c0c3003c4c0e
noncomputable def c668S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c668t⟩
theorem c668t_closed : every (GhostNGram.checkLocal c668M c668S 1) c668t.values = true := by
  decide +kernel
noncomputable def c668 : VerifiedNonhalting4 := ⟨c668M,
  GhostNGram.check_neverHalts c668M c668S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c668t_closed)⟩
noncomputable def c669M : Machine 4 := unpackMachine4 14477429217
noncomputable def c669t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f30380cec00c0fd00c0c3003c43c2
noncomputable def c669S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c669t⟩
theorem c669t_closed : every (GhostNGram.checkLocal c669M c669S 1) c669t.values = true := by
  decide +kernel
noncomputable def c669 : VerifiedNonhalting4 := ⟨c669M,
  GhostNGram.check_neverHalts c669M c669S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c669t_closed)⟩
noncomputable def c670M : Machine 4 := unpackMachine4 24717429217
noncomputable def c670t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcff0c300ff303033b003030cc0e03f43c23cc003030c033003c4f0e
noncomputable def c670S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c670t⟩
theorem c670t_closed : every (GhostNGram.checkLocal c670M c670S 1) c670t.values = true := by
  decide +kernel
noncomputable def c670 : VerifiedNonhalting4 := ⟨c670M,
  GhostNGram.check_neverHalts c670M c670S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c670t_closed)⟩
noncomputable def c671M : Machine 4 := unpackMachine4 11917589217
noncomputable def c671t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30c3033c3033c3b003cc0c0fd0f08f3000c0c3003c4c0e
noncomputable def c671S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c671t⟩
theorem c671t_closed : every (GhostNGram.checkLocal c671M c671S 1) c671t.values = true := by
  decide +kernel
noncomputable def c671 : VerifiedNonhalting4 := ⟨c671M,
  GhostNGram.check_neverHalts c671M c671S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c671t_closed)⟩
noncomputable def c672M : Machine 4 := unpackMachine4 24717589217
noncomputable def c672t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfff3c303ff0c3c00f3030f0cc0e03f43c23cc003030c033003c4f0e
noncomputable def c672S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c672t⟩
theorem c672t_closed : every (GhostNGram.checkLocal c672M c672S 1) c672t.values = true := by
  decide +kernel
noncomputable def c672 : VerifiedNonhalting4 := ⟨c672M,
  GhostNGram.check_neverHalts c672M c672S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c672t_closed)⟩
noncomputable def c673M : Machine 4 := unpackMachine4 397909217
noncomputable def c673t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30c3cf0f0033038f0ecc0c0f103f433000c0c303cc03c2
noncomputable def c673S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c673t⟩
theorem c673t_closed : every (GhostNGram.checkLocal c673M c673S 1) c673t.values = true := by
  decide +kernel
noncomputable def c673 : VerifiedNonhalting4 := ⟨c673M,
  GhostNGram.check_neverHalts c673M c673S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c673t_closed)⟩
noncomputable def c674M : Machine 4 := unpackMachine4 398069217
noncomputable def c674tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30833d03f433100c0c303cc00f1
noncomputable def c674tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf0f303c30cf0e0f08fc2303b003
noncomputable def c674t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3266) c674tl c674tr
noncomputable def c674S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c674t⟩
theorem c674tl_closed : every (GhostNGram.checkLocal c674M c674S 1) c674tl.values = true := by
  decide +kernel
theorem c674tr_closed : every (GhostNGram.checkLocal c674M c674S 1) c674tr.values = true := by
  decide +kernel
theorem c674t_closed : every (GhostNGram.checkLocal c674M c674S 1) c674t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3266) c674tl c674tr (by decide +kernel) c674tl_closed c674tr_closed
noncomputable def c674 : VerifiedNonhalting4 := ⟨c674M,
  GhostNGram.check_neverHalts c674M c674S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c674t_closed)⟩
noncomputable def c675M : Machine 4 := unpackMachine4 398229217
noncomputable def c675t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc30f3c3c00cc0e3c3b3030c080fd0008f3000c0c3003c43c2
noncomputable def c675S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c675t⟩
theorem c675t_closed : every (GhostNGram.checkLocal c675M c675S 1) c675t.values = true := by
  decide +kernel
noncomputable def c675 : VerifiedNonhalting4 := ⟨c675M,
  GhostNGram.check_neverHalts c675M c675S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c675t_closed)⟩
noncomputable def c676M : Machine 4 := unpackMachine4 398389217
noncomputable def c676t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30c3cf0c3033c3b003cc0c0fd0f08f3000c0c3003c4c0e
noncomputable def c676S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c676t⟩
theorem c676t_closed : every (GhostNGram.checkLocal c676M c676S 1) c676t.values = true := by
  decide +kernel
noncomputable def c676 : VerifiedNonhalting4 := ⟨c676M,
  GhostNGram.check_neverHalts c676M c676S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c676t_closed)⟩
noncomputable def c677M : Machine 4 := unpackMachine4 398709237
noncomputable def c677tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf1303c430cc3c333f0cccc0c0c00c000c300300c0c3c00c
noncomputable def c677tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3300e3000cf3f2fcfc8300e00fc833f2003f4c0fdf03f733f2
noncomputable def c677t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246001) c677tl c677tr
noncomputable def c677S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 7 3 2 0x3f3f30fc300), c677t⟩
theorem c677tl_closed : every (GhostNGram.checkLocal c677M c677S 2) c677tl.values = true := by
  decide +kernel
theorem c677tr_closed : every (GhostNGram.checkLocal c677M c677S 2) c677tr.values = true := by
  decide +kernel
theorem c677t_closed : every (GhostNGram.checkLocal c677M c677S 2) c677t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246001) c677tl c677tr (by decide +kernel) c677tl_closed c677tr_closed
noncomputable def c677 : VerifiedNonhalting4 := ⟨c677M,
  GhostNGram.check_neverHalts c677M c677S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c677t_closed)⟩
noncomputable def c678M : Machine 4 := unpackMachine4 398709337
noncomputable def c678t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3303c30cf0e0fc8c0ec00cccc03c4f3000c0c300c300fd
noncomputable def c678S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c678t⟩
theorem c678t_closed : every (GhostNGram.checkLocal c678M c678S 1) c678t.values = true := by
  decide +kernel
noncomputable def c678 : VerifiedNonhalting4 := ⟨c678M,
  GhostNGram.check_neverHalts c678M c678S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c678t_closed)⟩
noncomputable def c679M : Machine 4 := unpackMachine4 398709357
noncomputable def c679tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf4ccc03c4c0c00c0c303cc0f0c
noncomputable def c679tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc30f003cc0cc0e03f40f20fc8f0e
noncomputable def c679t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c679tl c679tr
noncomputable def c679S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c679t⟩
theorem c679tl_closed : every (GhostNGram.checkLocal c679M c679S 1) c679tl.values = true := by
  decide +kernel
theorem c679tr_closed : every (GhostNGram.checkLocal c679M c679S 1) c679tr.values = true := by
  decide +kernel
theorem c679t_closed : every (GhostNGram.checkLocal c679M c679S 1) c679t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c679tl c679tr (by decide +kernel) c679tl_closed c679tr_closed
noncomputable def c679 : VerifiedNonhalting4 := ⟨c679M,
  GhostNGram.check_neverHalts c679M c679S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c679t_closed)⟩
noncomputable def c680M : Machine 4 := unpackMachine4 398709377
noncomputable def c680t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30c3cc0c0c33c38c0e0c3b00303f4ccc03c433000c0c303cc03f2
noncomputable def c680S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c680t⟩
theorem c680t_closed : every (GhostNGram.checkLocal c680M c680S 1) c680t.values = true := by
  decide +kernel
noncomputable def c680 : VerifiedNonhalting4 := ⟨c680M,
  GhostNGram.check_neverHalts c680M c680S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c680t_closed)⟩
noncomputable def c681M : Machine 4 := unpackMachine4 398709557
noncomputable def c681t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc00c3fd0fc8c0e3ff00f100c0c3033f00fd
noncomputable def c681S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c681t⟩
theorem c681t_closed : every (GhostNGram.checkLocal c681M c681S 1) c681t.values = true := by
  decide +kernel
noncomputable def c681 : VerifiedNonhalting4 := ⟨c681M,
  GhostNGram.check_neverHalts c681M c681S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c681t_closed)⟩
noncomputable def c682M : Machine 4 := unpackMachine4 11918869217
noncomputable def c682t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcfcc0f0c3c00cf0e0f383030fc80fd33f4f3000c0c3003c4c0e
noncomputable def c682S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c682t⟩
theorem c682t_closed : every (GhostNGram.checkLocal c682M c682S 1) c682t.values = true := by
  decide +kernel
noncomputable def c682 : VerifiedNonhalting4 := ⟨c682M,
  GhostNGram.check_neverHalts c682M c682S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c682t_closed)⟩
noncomputable def c683M : Machine 4 := unpackMachine4 24718869217
noncomputable def c683tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f203f4cfd3ff4f3000c0c300cc00f1
noncomputable def c683tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff0f0f3c303ff3033c383cec00f0c3
noncomputable def c683t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c683tl c683tr
noncomputable def c683S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c683t⟩
theorem c683tl_closed : every (GhostNGram.checkLocal c683M c683S 1) c683tl.values = true := by
  decide +kernel
theorem c683tr_closed : every (GhostNGram.checkLocal c683M c683S 1) c683tr.values = true := by
  decide +kernel
theorem c683t_closed : every (GhostNGram.checkLocal c683M c683S 1) c683t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c683tl c683tr (by decide +kernel) c683tl_closed c683tr_closed
noncomputable def c683 : VerifiedNonhalting4 := ⟨c683M,
  GhostNGram.check_neverHalts c683M c683S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c683t_closed)⟩
noncomputable def c684M : Machine 4 := unpackMachine4 1679029217
noncomputable def c684tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3c0fd00fcbc0f1003f4c0fdcc0c000f1000c300300c0c0c0f1
noncomputable def c684tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc00ff003cf0cefc338c0030c03b300eccfc8f3f2fcfc830ce
noncomputable def c684t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13298) c684tl c684tr
noncomputable def c684S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 7 3 2 0x3f3f30fc300), c684t⟩
theorem c684tl_closed : every (GhostNGram.checkLocal c684M c684S 2) c684tl.values = true := by
  decide +kernel
theorem c684tr_closed : every (GhostNGram.checkLocal c684M c684S 2) c684tr.values = true := by
  decide +kernel
theorem c684t_closed : every (GhostNGram.checkLocal c684M c684S 2) c684t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13298) c684tl c684tr (by decide +kernel) c684tl_closed c684tr_closed
noncomputable def c684 : VerifiedNonhalting4 := ⟨c684M,
  GhostNGram.check_neverHalts c684M c684S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c684t_closed)⟩
noncomputable def c685M : Machine 4 := unpackMachine4 14479029217
noncomputable def c685tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33f2303f7c0fd00fc800f1000c03030cc0c000fd
noncomputable def c685tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf00fcc003300fcf0cefcfc8300e0c33bf0ce
noncomputable def c685t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62450) c685tl c685tr
noncomputable def c685S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 6 3 2 0xfcf0fc300), c685t⟩
theorem c685tl_closed : every (GhostNGram.checkLocal c685M c685S 2) c685tl.values = true := by
  decide +kernel
theorem c685tr_closed : every (GhostNGram.checkLocal c685M c685S 2) c685tr.values = true := by
  decide +kernel
theorem c685t_closed : every (GhostNGram.checkLocal c685M c685S 2) c685t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62450) c685tl c685tr (by decide +kernel) c685tl_closed c685tr_closed
noncomputable def c685 : VerifiedNonhalting4 := ⟨c685M,
  GhostNGram.check_neverHalts c685M c685S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c685t_closed)⟩
noncomputable def c686M : Machine 4 := unpackMachine4 4239189217
noncomputable def c686tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xff20fcb3f233f40fdc3f7cfd33c40f1c3c4c3000c3030f0c3cf1
noncomputable def c686tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333fccf033c003c00f0cf3f383cecf38c0e003b00ef03bfce
noncomputable def c686t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c686tl c686tr
noncomputable def c686S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c686t⟩
theorem c686tl_closed : every (GhostNGram.checkLocal c686M c686S 1) c686tl.values = true := by
  decide +kernel
theorem c686tr_closed : every (GhostNGram.checkLocal c686M c686S 1) c686tr.values = true := by
  decide +kernel
theorem c686t_closed : every (GhostNGram.checkLocal c686M c686S 1) c686t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c686tl c686tr (by decide +kernel) c686tl_closed c686tr_closed
noncomputable def c686 : VerifiedNonhalting4 := ⟨c686M,
  GhostNGram.check_neverHalts c686M c686S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c686t_closed)⟩
noncomputable def c687M : Machine 4 := unpackMachine4 9359189217
noncomputable def c687tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c833d03f40f100c0c303cc003d
noncomputable def c687tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x333cc0f3c3f3033038f0ec00f0c3
noncomputable def c687t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c687tl c687tr
noncomputable def c687S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c687t⟩
theorem c687tl_closed : every (GhostNGram.checkLocal c687M c687S 1) c687tl.values = true := by
  decide +kernel
theorem c687tr_closed : every (GhostNGram.checkLocal c687M c687S 1) c687tr.values = true := by
  decide +kernel
theorem c687t_closed : every (GhostNGram.checkLocal c687M c687S 1) c687t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c687tl c687tr (by decide +kernel) c687tl_closed c687tr_closed
noncomputable def c687 : VerifiedNonhalting4 := ⟨c687M,
  GhostNGram.check_neverHalts c687M c687S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c687t_closed)⟩
noncomputable def c688M : Machine 4 := unpackMachine4 10639189217
noncomputable def c688t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xccf030f0c3c00c30e3c3b3030fc80f103f433000c0c303cc0c0e
noncomputable def c688S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c688t⟩
theorem c688t_closed : every (GhostNGram.checkLocal c688M c688S 1) c688t.values = true := by
  decide +kernel
noncomputable def c688 : VerifiedNonhalting4 := ⟨c688M,
  GhostNGram.check_neverHalts c688M c688S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c688t_closed)⟩
noncomputable def c689M : Machine 4 := unpackMachine4 11919189217
noncomputable def c689t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc3cccfcc0c003c00f0c330380fd0fc8f3000c0c3003c4f0e
noncomputable def c689S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c689t⟩
theorem c689t_closed : every (GhostNGram.checkLocal c689M c689S 1) c689t.values = true := by
  decide +kernel
noncomputable def c689 : VerifiedNonhalting4 := ⟨c689M,
  GhostNGram.check_neverHalts c689M c689S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c689t_closed)⟩
noncomputable def c690M : Machine 4 := unpackMachine4 17039189217
noncomputable def c690tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcfc8ff233f7cfd0fcb0f103f7c3000c0c3003c70fd
noncomputable def c690tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfff3ff00303ff0ffcf38fce303bc0e0f3bfce
noncomputable def c690t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c690tl c690tr
noncomputable def c690S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c690t⟩
theorem c690tl_closed : every (GhostNGram.checkLocal c690M c690S 1) c690tl.values = true := by
  decide +kernel
theorem c690tr_closed : every (GhostNGram.checkLocal c690M c690S 1) c690tr.values = true := by
  decide +kernel
theorem c690t_closed : every (GhostNGram.checkLocal c690M c690S 1) c690t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c690tl c690tr (by decide +kernel) c690tl_closed c690tr_closed
noncomputable def c690 : VerifiedNonhalting4 := ⟨c690M,
  GhostNGram.check_neverHalts c690M c690S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c690t_closed)⟩
noncomputable def c691M : Machine 4 := unpackMachine4 24719189217
noncomputable def c691tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30380fd0fc8f3000c0c300cc00f1
noncomputable def c691tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffccff0ffc3c3c00f303c30f3c3
noncomputable def c691t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3854) c691tl c691tr
noncomputable def c691S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c691t⟩
theorem c691tl_closed : every (GhostNGram.checkLocal c691M c691S 1) c691tl.values = true := by
  decide +kernel
theorem c691tr_closed : every (GhostNGram.checkLocal c691M c691S 1) c691tr.values = true := by
  decide +kernel
theorem c691t_closed : every (GhostNGram.checkLocal c691M c691S 1) c691t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3854) c691tl c691tr (by decide +kernel) c691tl_closed c691tr_closed
noncomputable def c691 : VerifiedNonhalting4 := ⟨c691M,
  GhostNGram.check_neverHalts c691M c691S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c691t_closed)⟩
noncomputable def c692M : Machine 4 := unpackMachine4 2959509217
noncomputable def c692tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc0ff40ffdc00f400fdc03f43ff0003c433f0000c0303003fc00ff1
noncomputable def c692tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x30f3ccfcf0ff38c0033033ccff20c038c3f2303c803f203fc833ce
noncomputable def c692t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 200701) c692tl c692tr
noncomputable def c692S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c692t⟩
theorem c692tl_closed : every (GhostNGram.checkLocal c692M c692S 2) c692tl.values = true := by
  decide +kernel
theorem c692tr_closed : every (GhostNGram.checkLocal c692M c692S 2) c692tr.values = true := by
  decide +kernel
theorem c692t_closed : every (GhostNGram.checkLocal c692M c692S 2) c692t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 200701) c692tl c692tr (by decide +kernel) c692tl_closed c692tr_closed
noncomputable def c692 : VerifiedNonhalting4 := ⟨c692M,
  GhostNGram.check_neverHalts c692M c692S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c692t_closed)⟩
noncomputable def c693M : Machine 4 := unpackMachine4 4239509217
noncomputable def c693tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x2f7b80fbba92aa40ceef0552b80fbba90000f38ca04000011579595ee03eeea65750007dc8bdd4001f7200028008aa80000000060000055e718054a000676c00000003281
noncomputable def c693tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x1528000865795d4000259ef75000091f54ae00655b8055000040301548abe47caa9011583e95ee001d5b8002d5e750e00008abce08002800050e9418000328af7b800756e
noncomputable def c693t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3206461522818) c693tl c693tr
noncomputable def c693S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x6408aa2af0011579c0038000), (unpackWindows 10 3 5 0x2f7bcaf754ae55495285eea95d402a80028000), c693t⟩
theorem c693tl_closed : every (GhostNGram.checkLocal c693M c693S 2) c693tl.values = true := by
  decide +kernel
theorem c693tr_closed : every (GhostNGram.checkLocal c693M c693S 2) c693tr.values = true := by
  decide +kernel
theorem c693t_closed : every (GhostNGram.checkLocal c693M c693S 2) c693t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3206461522818) c693tl c693tr (by decide +kernel) c693tl_closed c693tr_closed
noncomputable def c693 : VerifiedNonhalting4 := ⟨c693M,
  GhostNGram.check_neverHalts c693M c693S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c693t_closed)⟩
noncomputable def c694M : Machine 4 := unpackMachine4 5519509217
noncomputable def c694tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x64b757f6aa0002d5fdaa854b757f6aa152d8016aa80000000060000055e7180000a0022aa192d8016aa8
noncomputable def c694tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x2aa40b6770400001157950000fed5e54000000328164a0005b2c152855fdcb064a157f72c00003ce3281
noncomputable def c694tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1453846523056) c694tlll c694tllr
noncomputable def c694tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x2aa4fed5fb76a902d57ed83240b55fb60c93fb9dc183240b67704aa93fb9dc1daa4fee7704aa902d57ed
noncomputable def c694tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x94196abfb280555aafeca96d56abfb28002800050e8324fed5fb400022af3820001dabce08002d5e750e
noncomputable def c694tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3756284139501) c694tlrl c694tlrr
noncomputable def c694tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3756220325313) c694tll c694tlr
noncomputable def c694trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x1548abe47d92dd5fd5660154000100d92d801656696d5dabfb2a50676afeca54b6005959952dd5fd566
noncomputable def c694trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x83240b560fcaa902d583fdaa40b560ff6a9011583f0155dabe47e5060000b232aa404560fe0c9011583f
noncomputable def c694trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22912104735) c694trll c694trlr
noncomputable def c694trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x9419dabe5de5065aaf97796d5dabe5de50622af97794180002d6e5b522af97796d56abe5dd92855fd65764a0005995d52855fd65764a0002195f6a93fb583f8324fed60fd528000865754a0005995e5b50000b5b
noncomputable def c694tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 732627163199) c694trl c694trr
noncomputable def c694t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22941466314) c694tl c694tr
noncomputable def c694S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x157f400b3fb505aa0457b57daaf455e0022af38000), (unpackWindows 12 3 5 0x64b6a96e0c96d522aa4c9415284a0c96d402a80028000), c694t⟩
theorem c694tlll_closed : every (GhostNGram.checkLocal c694M c694S 2) c694tlll.values = true := by
  decide +kernel
theorem c694tllr_closed : every (GhostNGram.checkLocal c694M c694S 2) c694tllr.values = true := by
  decide +kernel
theorem c694tll_closed : every (GhostNGram.checkLocal c694M c694S 2) c694tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1453846523056) c694tlll c694tllr (by decide +kernel) c694tlll_closed c694tllr_closed
theorem c694tlrl_closed : every (GhostNGram.checkLocal c694M c694S 2) c694tlrl.values = true := by
  decide +kernel
theorem c694tlrr_closed : every (GhostNGram.checkLocal c694M c694S 2) c694tlrr.values = true := by
  decide +kernel
theorem c694tlr_closed : every (GhostNGram.checkLocal c694M c694S 2) c694tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3756284139501) c694tlrl c694tlrr (by decide +kernel) c694tlrl_closed c694tlrr_closed
theorem c694tl_closed : every (GhostNGram.checkLocal c694M c694S 2) c694tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3756220325313) c694tll c694tlr (by decide +kernel) c694tll_closed c694tlr_closed
theorem c694trll_closed : every (GhostNGram.checkLocal c694M c694S 2) c694trll.values = true := by
  decide +kernel
theorem c694trlr_closed : every (GhostNGram.checkLocal c694M c694S 2) c694trlr.values = true := by
  decide +kernel
theorem c694trl_closed : every (GhostNGram.checkLocal c694M c694S 2) c694trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22912104735) c694trll c694trlr (by decide +kernel) c694trll_closed c694trlr_closed
theorem c694trr_closed : every (GhostNGram.checkLocal c694M c694S 2) c694trr.values = true := by
  decide +kernel
theorem c694tr_closed : every (GhostNGram.checkLocal c694M c694S 2) c694tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 732627163199) c694trl c694trr (by decide +kernel) c694trl_closed c694trr_closed
theorem c694t_closed : every (GhostNGram.checkLocal c694M c694S 2) c694t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22941466314) c694tl c694tr (by decide +kernel) c694tl_closed c694tr_closed
noncomputable def c694 : VerifiedNonhalting4 := ⟨c694M,
  GhostNGram.check_neverHalts c694M c694S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c694t_closed)⟩
noncomputable def c695M : Machine 4 := unpackMachine4 8079509217
noncomputable def c695tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c380fd0fc8c0e0fc00f100c0c303cc03f1
noncomputable def c695tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33cfc03f30fc33f0c33f3b003cc0f3c3
noncomputable def c695t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3278) c695tl c695tr
noncomputable def c695S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c695t⟩
theorem c695tl_closed : every (GhostNGram.checkLocal c695M c695S 1) c695tl.values = true := by
  decide +kernel
theorem c695tr_closed : every (GhostNGram.checkLocal c695M c695S 1) c695tr.values = true := by
  decide +kernel
theorem c695t_closed : every (GhostNGram.checkLocal c695M c695S 1) c695t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3278) c695tl c695tr (by decide +kernel) c695tl_closed c695tr_closed
noncomputable def c695 : VerifiedNonhalting4 := ⟨c695M,
  GhostNGram.check_neverHalts c695M c695S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c695t_closed)⟩
noncomputable def c696M : Machine 4 := unpackMachine4 20879509217
noncomputable def c696tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f40f10fc43f000c0c3033c0ff0
noncomputable def c696tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfff03fc3fcfce0fc8c0e333b003
noncomputable def c696t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c696tl c696tr
noncomputable def c696S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c696t⟩
theorem c696tl_closed : every (GhostNGram.checkLocal c696M c696S 1) c696tl.values = true := by
  decide +kernel
theorem c696tr_closed : every (GhostNGram.checkLocal c696M c696S 1) c696tr.values = true := by
  decide +kernel
theorem c696t_closed : every (GhostNGram.checkLocal c696M c696S 1) c696t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c696tl c696tr (by decide +kernel) c696tl_closed c696tr_closed
noncomputable def c696 : VerifiedNonhalting4 := ⟨c696M,
  GhostNGram.check_neverHalts c696M c696S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c696t_closed)⟩
noncomputable def c697M : Machine 4 := unpackMachine4 22159509217
noncomputable def c697tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfdf3f7ff10fc4ff103f40f133c7c3000c0c300fc3cf1
noncomputable def c697tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ffcffc0ffc00f03fc3fc3ce3f38cce303bc0ef33bfce
noncomputable def c697t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c697tl c697tr
noncomputable def c697S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c697t⟩
theorem c697tl_closed : every (GhostNGram.checkLocal c697M c697S 1) c697tl.values = true := by
  decide +kernel
theorem c697tr_closed : every (GhostNGram.checkLocal c697M c697S 1) c697tr.values = true := by
  decide +kernel
theorem c697t_closed : every (GhostNGram.checkLocal c697M c697S 1) c697t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c697tl c697tr (by decide +kernel) c697tl_closed c697tr_closed
noncomputable def c697 : VerifiedNonhalting4 := ⟨c697M,
  GhostNGram.check_neverHalts c697M c697S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c697t_closed)⟩
noncomputable def c698M : Machine 4 := unpackMachine4 399829217
noncomputable def c698t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x30030fc8c0e03c403030c00fd
noncomputable def c698S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c698t⟩
theorem c698t_closed : every (GhostNGram.checkLocal c698M c698S 1) c698t.values = true := by
  decide +kernel
noncomputable def c698 : VerifiedNonhalting4 := ⟨c698M,
  GhostNGram.check_neverHalts c698M c698S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c698t_closed)⟩
noncomputable def c699M : Machine 4 := unpackMachine4 399989217
noncomputable def c699t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0f3c3cc0cf0ec00f0c30fc80f103f433000c0c303cc0c0e
noncomputable def c699S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c699t⟩
theorem c699t_closed : every (GhostNGram.checkLocal c699M c699S 1) c699t.values = true := by
  decide +kernel
noncomputable def c699 : VerifiedNonhalting4 := ⟨c699M,
  GhostNGram.check_neverHalts c699M c699S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c699t_closed)⟩
noncomputable def c700M : Machine 4 := unpackMachine4 396957217
noncomputable def c700t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c3cf0f3033c3b003c30c0f103f433000c0c303cc0c0e
noncomputable def c700S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c700t⟩
theorem c700t_closed : every (GhostNGram.checkLocal c700M c700S 1) c700t.values = true := by
  decide +kernel
noncomputable def c700 : VerifiedNonhalting4 := ⟨c700M,
  GhostNGram.check_neverHalts c700M c700S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c700t_closed)⟩
noncomputable def c701M : Machine 4 := unpackMachine4 461813277
noncomputable def c701tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x334c313cc40f13cc0c0c00c0c300cc0f0c
noncomputable def c701tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc30cf0ec00f303c30bcc2f00b302fc08c0e
noncomputable def c701t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12290) c701tl c701tr
noncomputable def c701S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c701t⟩
theorem c701tl_closed : every (GhostNGram.checkLocal c701M c701S 1) c701tl.values = true := by
  decide +kernel
theorem c701tr_closed : every (GhostNGram.checkLocal c701M c701S 1) c701tr.values = true := by
  decide +kernel
theorem c701t_closed : every (GhostNGram.checkLocal c701M c701S 1) c701t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12290) c701tl c701tr (by decide +kernel) c701tl_closed c701tr_closed
noncomputable def c701 : VerifiedNonhalting4 := ⟨c701M,
  GhostNGram.check_neverHalts c701M c701S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c701t_closed)⟩
noncomputable def c702M : Machine 4 := unpackMachine4 461821277
noncomputable def c702tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c40cd30c43313cc4c0c0c3033000c0c303cc0f0c
noncomputable def c702tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc0f0c33038f0ec00f0c2330bf02f00b302030bcc2
noncomputable def c702t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12290) c702tl c702tr
noncomputable def c702S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c702t⟩
theorem c702tl_closed : every (GhostNGram.checkLocal c702M c702S 1) c702tl.values = true := by
  decide +kernel
theorem c702tr_closed : every (GhostNGram.checkLocal c702M c702S 1) c702tr.values = true := by
  decide +kernel
theorem c702t_closed : every (GhostNGram.checkLocal c702M c702S 1) c702t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12290) c702tl c702tr (by decide +kernel) c702tl_closed c702tr_closed
noncomputable def c702 : VerifiedNonhalting4 := ⟨c702M,
  GhostNGram.check_neverHalts c702M c702S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c702t_closed)⟩
noncomputable def c703M : Machine 4 := unpackMachine4 461829277
noncomputable def c703tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc008f3103c40cd3030f0c00c0c303cc0c31
noncomputable def c703tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc30cf0ec00f303c30bcc20c0b302fc08c0e
noncomputable def c703t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c703tl c703tr
noncomputable def c703S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c703t⟩
theorem c703tl_closed : every (GhostNGram.checkLocal c703M c703S 1) c703tl.values = true := by
  decide +kernel
theorem c703tr_closed : every (GhostNGram.checkLocal c703M c703S 1) c703tr.values = true := by
  decide +kernel
theorem c703t_closed : every (GhostNGram.checkLocal c703M c703S 1) c703t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c703tl c703tr (by decide +kernel) c703tl_closed c703tr_closed
noncomputable def c703 : VerifiedNonhalting4 := ⟨c703M,
  GhostNGram.check_neverHalts c703M c703S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c703t_closed)⟩
noncomputable def c704M : Machine 4 := unpackMachine4 461837277
noncomputable def c704tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x2c0080f130c4f310334c0c3c30f3000c0c300030031
noncomputable def c704tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3303c30f0033038f0e0c0ff02c30b302f0083023c0bcc2
noncomputable def c704t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c704tl c704tr
noncomputable def c704S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c704t⟩
theorem c704tl_closed : every (GhostNGram.checkLocal c704M c704S 1) c704tl.values = true := by
  decide +kernel
theorem c704tr_closed : every (GhostNGram.checkLocal c704M c704S 1) c704tr.values = true := by
  decide +kernel
theorem c704t_closed : every (GhostNGram.checkLocal c704M c704S 1) c704t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c704tl c704tr (by decide +kernel) c704tl_closed c704tr_closed
noncomputable def c704 : VerifiedNonhalting4 := ⟨c704M,
  GhostNGram.check_neverHalts c704M c704S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c704t_closed)⟩
noncomputable def c705M : Machine 4 := unpackMachine4 461909277
noncomputable def c705tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc00bc023cc40f103f4c0c3c3033000c0c303cc0c31
noncomputable def c705tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc30f3c33c3b003cc0f3c2ff0bcc2fc0b0c20f08c0e
noncomputable def c705t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13058) c705tl c705tr
noncomputable def c705S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c705t⟩
theorem c705tl_closed : every (GhostNGram.checkLocal c705M c705S 1) c705tl.values = true := by
  decide +kernel
theorem c705tr_closed : every (GhostNGram.checkLocal c705M c705S 1) c705tr.values = true := by
  decide +kernel
theorem c705t_closed : every (GhostNGram.checkLocal c705M c705S 1) c705t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13058) c705tl c705tr (by decide +kernel) c705tl_closed c705tr_closed
noncomputable def c705 : VerifiedNonhalting4 := ⟨c705M,
  GhostNGram.check_neverHalts c705M c705S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c705t_closed)⟩
noncomputable def c706M : Machine 4 := unpackMachine4 461917277
noncomputable def c706tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3302c00bc0203c43313cc40fd3c30c0c0c3033000c0c303cc0c31
noncomputable def c706tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33c3c30c3c3c00cc0e3c3b3033f083c2cf08cc2030b0c2f30bfc2
noncomputable def c706t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16130) c706tl c706tr
noncomputable def c706S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c706t⟩
theorem c706tl_closed : every (GhostNGram.checkLocal c706M c706S 1) c706tl.values = true := by
  decide +kernel
theorem c706tr_closed : every (GhostNGram.checkLocal c706M c706S 1) c706tr.values = true := by
  decide +kernel
theorem c706t_closed : every (GhostNGram.checkLocal c706M c706S 1) c706t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16130) c706tl c706tr (by decide +kernel) c706tl_closed c706tr_closed
noncomputable def c706 : VerifiedNonhalting4 := ⟨c706M,
  GhostNGram.check_neverHalts c706M c706S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c706t_closed)⟩
noncomputable def c707M : Machine 4 := unpackMachine4 461765337
noncomputable def c707t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc00fc023038c3100c000c30300f1
noncomputable def c707S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c707t⟩
theorem c707t_closed : every (GhostNGram.checkLocal c707M c707S 1) c707t.values = true := by
  decide +kernel
noncomputable def c707 : VerifiedNonhalting4 := ⟨c707M,
  GhostNGram.check_neverHalts c707M c707S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c707t_closed)⟩
noncomputable def c708M : Machine 4 := unpackMachine4 461813357
noncomputable def c708t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc00fc0230380f100c0c0c30c400d
noncomputable def c708S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c708t⟩
theorem c708t_closed : every (GhostNGram.checkLocal c708M c708S 1) c708t.values = true := by
  decide +kernel
noncomputable def c708 : VerifiedNonhalting4 := ⟨c708M,
  GhostNGram.check_neverHalts c708M c708S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c708t_closed)⟩
noncomputable def c709M : Machine 4 := unpackMachine4 461829357
noncomputable def c709t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3003000bc0230380f100c0c0c30c400d
noncomputable def c709S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c709t⟩
theorem c709t_closed : every (GhostNGram.checkLocal c709M c709S 1) c709t.values = true := by
  decide +kernel
noncomputable def c709 : VerifiedNonhalting4 := ⟨c709M,
  GhostNGram.check_neverHalts c709M c709S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c709t_closed)⟩
noncomputable def c710M : Machine 4 := unpackMachine4 461837357
noncomputable def c710t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf003300bc023038c3103c4c0c00c000c00c400d
noncomputable def c710S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c710t⟩
theorem c710t_closed : every (GhostNGram.checkLocal c710M c710S 1) c710t.values = true := by
  decide +kernel
noncomputable def c710 : VerifiedNonhalting4 := ⟨c710M,
  GhostNGram.check_neverHalts c710M c710S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c710t_closed)⟩
noncomputable def c711M : Machine 4 := unpackMachine4 461901357
noncomputable def c711t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc00fc0230380f100c0c0c30c403d
noncomputable def c711S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c711t⟩
theorem c711t_closed : every (GhostNGram.checkLocal c711M c711S 1) c711t.values = true := by
  decide +kernel
noncomputable def c711 : VerifiedNonhalting4 := ⟨c711M,
  GhostNGram.check_neverHalts c711M c711S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c711t_closed)⟩
noncomputable def c712M : Machine 4 := unpackMachine4 461909357
noncomputable def c712tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf4f3103c4f0c00c03303030c31
noncomputable def c712tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc30f003cc0cc0efc080c2f308f0e
noncomputable def c712t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c712tl c712tr
noncomputable def c712S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c712t⟩
theorem c712tl_closed : every (GhostNGram.checkLocal c712M c712S 1) c712tl.values = true := by
  decide +kernel
theorem c712tr_closed : every (GhostNGram.checkLocal c712M c712S 1) c712tr.values = true := by
  decide +kernel
theorem c712t_closed : every (GhostNGram.checkLocal c712M c712S 1) c712t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c712tl c712tr (by decide +kernel) c712tl_closed c712tr_closed
noncomputable def c712 : VerifiedNonhalting4 := ⟨c712M,
  GhostNGram.check_neverHalts c712M c712S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c712t_closed)⟩
noncomputable def c713M : Machine 4 := unpackMachine4 461917357
noncomputable def c713tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf100f4c310cc4f310c30f0c00c000c3030031
noncomputable def c713tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3c30cf0ec00f303330bcc2f008f02fc08c0e
noncomputable def c713t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c713tl c713tr
noncomputable def c713S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c713t⟩
theorem c713tl_closed : every (GhostNGram.checkLocal c713M c713S 1) c713tl.values = true := by
  decide +kernel
theorem c713tr_closed : every (GhostNGram.checkLocal c713M c713S 1) c713tr.values = true := by
  decide +kernel
theorem c713t_closed : every (GhostNGram.checkLocal c713M c713S 1) c713t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c713tl c713tr (by decide +kernel) c713tl_closed c713tr_closed
noncomputable def c713 : VerifiedNonhalting4 := ⟨c713M,
  GhostNGram.check_neverHalts c713M c713S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c713t_closed)⟩
noncomputable def c714M : Machine 4 := unpackMachine4 461765377
noncomputable def c714t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c00c00e300bc023038c3103c4c0c00c000c00c4002
noncomputable def c714S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c714t⟩
theorem c714t_closed : every (GhostNGram.checkLocal c714M c714S 1) c714t.values = true := by
  decide +kernel
noncomputable def c714 : VerifiedNonhalting4 := ⟨c714M,
  GhostNGram.check_neverHalts c714M c714S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c714t_closed)⟩
noncomputable def c715M : Machine 4 := unpackMachine4 1741765397
noncomputable def c715t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cc0ec00c0f100c0c0c30c7c02
noncomputable def c715S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c715t⟩
theorem c715t_closed : every (GhostNGram.checkLocal c715M c715S 1) c715t.values = true := by
  decide +kernel
noncomputable def c715 : VerifiedNonhalting4 := ⟨c715M,
  GhostNGram.check_neverHalts c715M c715S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c715t_closed)⟩
noncomputable def c716M : Machine 4 := unpackMachine4 3021765397
noncomputable def c716t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc00c00ff008c0e000cc3103c4c0c00c000c00c4c02
noncomputable def c716S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c716t⟩
theorem c716t_closed : every (GhostNGram.checkLocal c716M c716S 1) c716t.values = true := by
  decide +kernel
noncomputable def c716 : VerifiedNonhalting4 := ⟨c716M,
  GhostNGram.check_neverHalts c716M c716S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c716t_closed)⟩
noncomputable def c717M : Machine 4 := unpackMachine4 4301765397
noncomputable def c717t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff008c0ec00c0f100c0c0c30c4002
noncomputable def c717S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c717t⟩
theorem c717t_closed : every (GhostNGram.checkLocal c717M c717S 1) c717t.values = true := by
  decide +kernel
noncomputable def c717 : VerifiedNonhalting4 := ⟨c717M,
  GhostNGram.check_neverHalts c717M c717S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c717t_closed)⟩
noncomputable def c718M : Machine 4 := unpackMachine4 5581765397
noncomputable def c718t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc00c00ff008c0e000cc3103c4c0c00c000c00c4c02
noncomputable def c718S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c718t⟩
theorem c718t_closed : every (GhostNGram.checkLocal c718M c718S 1) c718t.values = true := by
  decide +kernel
noncomputable def c718 : VerifiedNonhalting4 := ⟨c718M,
  GhostNGram.check_neverHalts c718M c718S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c718t_closed)⟩
noncomputable def c719M : Machine 4 := unpackMachine4 8141765397
noncomputable def c719t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cc0ec00c0f100c0c0c30c7c02
noncomputable def c719S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c719t⟩
theorem c719t_closed : every (GhostNGram.checkLocal c719M c719S 1) c719t.values = true := by
  decide +kernel
noncomputable def c719 : VerifiedNonhalting4 := ⟨c719M,
  GhostNGram.check_neverHalts c719M c719S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c719t_closed)⟩
noncomputable def c720M : Machine 4 := unpackMachine4 9421765397
noncomputable def c720t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc00c00ff008c0e000cc3103c4c0c00c000c00c4c02
noncomputable def c720S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c720t⟩
theorem c720t_closed : every (GhostNGram.checkLocal c720M c720S 1) c720t.values = true := by
  decide +kernel
noncomputable def c720 : VerifiedNonhalting4 := ⟨c720M,
  GhostNGram.check_neverHalts c720M c720S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c720t_closed)⟩
noncomputable def c721M : Machine 4 := unpackMachine4 10701765397
noncomputable def c721t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff008c0ec00c0f100c0c0c30c4002
noncomputable def c721S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c721t⟩
theorem c721t_closed : every (GhostNGram.checkLocal c721M c721S 1) c721t.values = true := by
  decide +kernel
noncomputable def c721 : VerifiedNonhalting4 := ⟨c721M,
  GhostNGram.check_neverHalts c721M c721S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c721t_closed)⟩
noncomputable def c722M : Machine 4 := unpackMachine4 11981765397
noncomputable def c722t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc00c00ff008c0e000cc3103c4c0c00c000c00c4c02
noncomputable def c722S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c722t⟩
theorem c722t_closed : every (GhostNGram.checkLocal c722M c722S 1) c722t.values = true := by
  decide +kernel
noncomputable def c722 : VerifiedNonhalting4 := ⟨c722M,
  GhostNGram.check_neverHalts c722M c722S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c722t_closed)⟩
noncomputable def c723M : Machine 4 := unpackMachine4 15821765397
noncomputable def c723t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcc0ec00c0f100c0c0c30c7c02
noncomputable def c723S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c723t⟩
theorem c723t_closed : every (GhostNGram.checkLocal c723M c723S 1) c723t.values = true := by
  decide +kernel
noncomputable def c723 : VerifiedNonhalting4 := ⟨c723M,
  GhostNGram.check_neverHalts c723M c723S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c723t_closed)⟩
noncomputable def c724M : Machine 4 := unpackMachine4 17101765397
noncomputable def c724t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc00c03ff008c0e000cc3103c4c0c00c000c00c4c02
noncomputable def c724S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c724t⟩
theorem c724t_closed : every (GhostNGram.checkLocal c724M c724S 1) c724t.values = true := by
  decide +kernel
noncomputable def c724 : VerifiedNonhalting4 := ⟨c724M,
  GhostNGram.check_neverHalts c724M c724S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c724t_closed)⟩
noncomputable def c725M : Machine 4 := unpackMachine4 22221765397
noncomputable def c725t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcc0ec00c0f100c0c0c30c7c02
noncomputable def c725S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c725t⟩
theorem c725t_closed : every (GhostNGram.checkLocal c725M c725S 1) c725t.values = true := by
  decide +kernel
noncomputable def c725 : VerifiedNonhalting4 := ⟨c725M,
  GhostNGram.check_neverHalts c725M c725S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c725t_closed)⟩
noncomputable def c726M : Machine 4 := unpackMachine4 23501765397
noncomputable def c726tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf008f3103c4f0c00c03303030c31
noncomputable def c726tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff303c30cf0e030bcc2303b003
noncomputable def c726t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16130) c726tl c726tr
noncomputable def c726S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c726t⟩
theorem c726tl_closed : every (GhostNGram.checkLocal c726M c726S 1) c726tl.values = true := by
  decide +kernel
theorem c726tr_closed : every (GhostNGram.checkLocal c726M c726S 1) c726tr.values = true := by
  decide +kernel
theorem c726t_closed : every (GhostNGram.checkLocal c726M c726S 1) c726t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16130) c726tl c726tr (by decide +kernel) c726tl_closed c726tr_closed
noncomputable def c726 : VerifiedNonhalting4 := ⟨c726M,
  GhostNGram.check_neverHalts c726M c726S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c726t_closed)⟩
noncomputable def c727M : Machine 4 := unpackMachine4 24781765397
noncomputable def c727tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x300bc020cc4f3103c4f0c00c4c0c00c000c0c30c31
noncomputable def c727tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30c300ff003cc0c0c33038f0efc08cc2f308003
noncomputable def c727t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3842) c727tl c727tr
noncomputable def c727S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c727t⟩
theorem c727tl_closed : every (GhostNGram.checkLocal c727M c727S 1) c727tl.values = true := by
  decide +kernel
theorem c727tr_closed : every (GhostNGram.checkLocal c727M c727S 1) c727tr.values = true := by
  decide +kernel
theorem c727t_closed : every (GhostNGram.checkLocal c727M c727S 1) c727t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3842) c727tl c727tr (by decide +kernel) c727tl_closed c727tr_closed
noncomputable def c727 : VerifiedNonhalting4 := ⟨c727M,
  GhostNGram.check_neverHalts c727M c727S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c727t_closed)⟩
noncomputable def c728M : Machine 4 := unpackMachine4 461813437
noncomputable def c728tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc313cc433cffc0c3c3cf0cf0f3c033000c3c30fcc0ff0
noncomputable def c728tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30c3cf0f0033038f0ecc0ff02f308fcd33343cdf00bfc2
noncomputable def c728t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c728tl c728tr
noncomputable def c728S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c728t⟩
theorem c728tl_closed : every (GhostNGram.checkLocal c728M c728S 1) c728tl.values = true := by
  decide +kernel
theorem c728tr_closed : every (GhostNGram.checkLocal c728M c728S 1) c728tr.values = true := by
  decide +kernel
theorem c728t_closed : every (GhostNGram.checkLocal c728M c728S 1) c728t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c728tl c728tr (by decide +kernel) c728tl_closed c728tr_closed
noncomputable def c728 : VerifiedNonhalting4 := ⟨c728M,
  GhostNGram.check_neverHalts c728M c728S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c728t_closed)⟩
noncomputable def c729M : Machine 4 := unpackMachine4 461829437
noncomputable def c729tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf340f133343313cf0c313cc4c3c3fc3ff033c0030f0c3f30f3c033c
noncomputable def c729tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcf0f0c30f0f3033c3b003030cc0e3f0bfc2330bc020c0bf02f30830e
noncomputable def c729t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c729tl c729tr
noncomputable def c729S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c729t⟩
theorem c729tl_closed : every (GhostNGram.checkLocal c729M c729S 1) c729tl.values = true := by
  decide +kernel
theorem c729tr_closed : every (GhostNGram.checkLocal c729M c729S 1) c729tr.values = true := by
  decide +kernel
theorem c729t_closed : every (GhostNGram.checkLocal c729M c729S 1) c729t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c729tl c729tr (by decide +kernel) c729tl_closed c729tr_closed
noncomputable def c729 : VerifiedNonhalting4 := ⟨c729M,
  GhostNGram.check_neverHalts c729M c729S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c729t_closed)⟩
noncomputable def c730M : Machine 4 := unpackMachine4 461893437
noncomputable def c730tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ff3cfc0ff3c3c00c3c3030f0cfc
noncomputable def c730tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc00fc023038cfd30c7c3103c7cfd
noncomputable def c730t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c730tl c730tr
noncomputable def c730S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c730t⟩
theorem c730tl_closed : every (GhostNGram.checkLocal c730M c730S 1) c730tl.values = true := by
  decide +kernel
theorem c730tr_closed : every (GhostNGram.checkLocal c730M c730S 1) c730tr.values = true := by
  decide +kernel
theorem c730t_closed : every (GhostNGram.checkLocal c730M c730S 1) c730t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c730tl c730tr (by decide +kernel) c730tl_closed c730tr_closed
noncomputable def c730 : VerifiedNonhalting4 := ⟨c730M,
  GhostNGram.check_neverHalts c730M c730S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c730t_closed)⟩
noncomputable def c731M : Machine 4 := unpackMachine4 461813497
noncomputable def c731t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x300fc03f008c0ec00c0f10034c3c00c003c30c4c0d
noncomputable def c731S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c731t⟩
theorem c731t_closed : every (GhostNGram.checkLocal c731M c731S 1) c731t.values = true := by
  decide +kernel
noncomputable def c731 : VerifiedNonhalting4 := ⟨c731M,
  GhostNGram.check_neverHalts c731M c731S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c731t_closed)⟩
noncomputable def c732M : Machine 4 := unpackMachine4 461829497
noncomputable def c732tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30340f1003403100c003c30f0c31
noncomputable def c732tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf00f003300cc0e300bc020038003
noncomputable def c732t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 2) c732tl c732tr
noncomputable def c732S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c732t⟩
theorem c732tl_closed : every (GhostNGram.checkLocal c732M c732S 1) c732tl.values = true := by
  decide +kernel
theorem c732tr_closed : every (GhostNGram.checkLocal c732M c732S 1) c732tr.values = true := by
  decide +kernel
theorem c732t_closed : every (GhostNGram.checkLocal c732M c732S 1) c732t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 2) c732tl c732tr (by decide +kernel) c732tl_closed c732tr_closed
noncomputable def c732 : VerifiedNonhalting4 := ⟨c732M,
  GhostNGram.check_neverHalts c732M c732S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c732t_closed)⟩
noncomputable def c733M : Machine 4 := unpackMachine4 4301765537
noncomputable def c733tllll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x10c53defcb05314f7bf2c0b543defcb06550f7bf2c2b543defcb00000f7bde5000002cf794000000006000003def180000167bc6000543defcb0
noncomputable def c733tlllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x43140b3f2c0b5402cfcb065500b3f2c2b5402cfcb0431567bf2c14c559efcb02d5167bf2c195459efcb0ad5167bf2c005402cfcb0
noncomputable def c733tlll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22642883760) c733tllll c733tlllr
noncomputable def c733tllrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x16af7bdf50a863def7d4aa18f7bdf518a63def7d4431400432c14c50010cb02d5000432c19540010cb0ad5000432c0002bdef7d4
noncomputable def c733tllrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x432b67bdf52a8659ef7d4629967bdf5005ad9ef7d4ad6af7bdf50002d9ef7d4532af7bdf50b5abdef7d4656af7bdf50a8659ef7d4
noncomputable def c733tllr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1153934751700) c733tllrl c733tllrr
noncomputable def c733tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1427274267824) c733tlll c733tllr
noncomputable def c733tlrll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xb5a82cf7d4656a0b3df5005a82cf7d4432a0b3df514ca82cf7d42a180b3df52a8602cf7d42d6b67bdf5195ad9ef7d4ad6b67bdf518a602cf7d4
noncomputable def c733tlrlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xca04b5a80167d4656a0059f52b5a80167d462980059f510ca80167d4000a0059f50a8600167d4aa180059f514ca80167d4
noncomputable def c733tlrl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2979233855444) c733tlrll c733tlrlr
noncomputable def c733tlrrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x532af7e6a84002bdf9aa1016af7e6a850cabdf9aa12d6a004aa8595a8012aa1000a001aa850ca8012aa1532a004aa86b5a8012aa1
noncomputable def c733tlrrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x16a0866a84b5ad9f9aa1656b67e6a86b5ad9f9aa1016b67e6a850cad9f9aa1656af7e6a86b5abdf9aa1000b67e6a854cad9f9aa1
noncomputable def c733tlrr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 780272638625) c733tlrrl c733tlrrr
noncomputable def c733tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 64893569) c733tlrl c733tlrr
noncomputable def c733tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1428842018772) c733tll c733tlr
noncomputable def c733trlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x18a63df9aa92a1967e6aa58a60012aa92a18f7e6aa6a863df9aa9ad6a0866a84a860012aa9532a0866a84b5a8219aa1656a0866a86a860012aa9
noncomputable def c733trllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xaa18f7bd4f8002d9ef40e016a0002c68a863def53e62980866aa4002800040e629967e6aa4a860219aa9aa180866aa4002bdef40e
noncomputable def c733trll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2922282719913) c733trlll c733trllr
noncomputable def c733trlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x432a0002d28a86001653eaa1800594f98a6001653e2a180b3d4faa8602cf53e2a1967bd4faa8659ef53e629967bd4f98a602cf53e
noncomputable def c733trlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xad6af7bd1994cabdef4662d6af7bd19995abdef4666298000216805abdef466656a0002d2ab5a8000b4aaa1800021690cabdef466
noncomputable def c733trlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1428747717450) c733trlrl c733trlrr
noncomputable def c733trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1693892670782) c733trll c733trlr
noncomputable def c733trrll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x195a82cf466ad6a0b3d1990ca82cf466532a0b3d198b5a82cf466656b67bd19ab5ad9ef466432b67bd1994cad9ef4662d6b67bd19805a82cf466
noncomputable def c733trrlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x4314f7bd8fcb543def63f6550f7bd8feb543def63fad6a00411980540000303532a0041198b5a8010466656a00411980543def63f
noncomputable def c733trrl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1153869874278) c733trrll c733trrlr
noncomputable def c733trrrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xad500b3d8fc05402cf63f2d500b3d8fd95402cf63fad5167bd8fd0c559ef63f015167bd8fcb5459ef63f655167bd8fd4c559ef63f
noncomputable def c733trrrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x5314000256d9540000943ad50000250d0c5000095bad5000598fd0c5001663f53140b3d8fcb54001663f655000598fd4c5001663f
noncomputable def c733trrr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1152396359231) c733trrrl c733trrrr
noncomputable def c733trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1427336263231) c733trrl c733trrr
noncomputable def c733tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 24387712102) c733trl c733trr
noncomputable def c733t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1153872009889) c733tl c733tr
noncomputable def c733S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0xb0010059f67bdef78000), (unpackWindows 17 3 5 0x56b5656a5ad54caa195016ac532a86150c5314862ab5432a82d5002a00028000), c733t⟩
theorem c733tllll_closed : every (GhostNGram.checkLocal c733M c733S 2) c733tllll.values = true := by
  decide +kernel
theorem c733tlllr_closed : every (GhostNGram.checkLocal c733M c733S 2) c733tlllr.values = true := by
  decide +kernel
theorem c733tlll_closed : every (GhostNGram.checkLocal c733M c733S 2) c733tlll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22642883760) c733tllll c733tlllr (by decide +kernel) c733tllll_closed c733tlllr_closed
theorem c733tllrl_closed : every (GhostNGram.checkLocal c733M c733S 2) c733tllrl.values = true := by
  decide +kernel
theorem c733tllrr_closed : every (GhostNGram.checkLocal c733M c733S 2) c733tllrr.values = true := by
  decide +kernel
theorem c733tllr_closed : every (GhostNGram.checkLocal c733M c733S 2) c733tllr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1153934751700) c733tllrl c733tllrr (by decide +kernel) c733tllrl_closed c733tllrr_closed
theorem c733tll_closed : every (GhostNGram.checkLocal c733M c733S 2) c733tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1427274267824) c733tlll c733tllr (by decide +kernel) c733tlll_closed c733tllr_closed
theorem c733tlrll_closed : every (GhostNGram.checkLocal c733M c733S 2) c733tlrll.values = true := by
  decide +kernel
theorem c733tlrlr_closed : every (GhostNGram.checkLocal c733M c733S 2) c733tlrlr.values = true := by
  decide +kernel
theorem c733tlrl_closed : every (GhostNGram.checkLocal c733M c733S 2) c733tlrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2979233855444) c733tlrll c733tlrlr (by decide +kernel) c733tlrll_closed c733tlrlr_closed
theorem c733tlrrl_closed : every (GhostNGram.checkLocal c733M c733S 2) c733tlrrl.values = true := by
  decide +kernel
theorem c733tlrrr_closed : every (GhostNGram.checkLocal c733M c733S 2) c733tlrrr.values = true := by
  decide +kernel
theorem c733tlrr_closed : every (GhostNGram.checkLocal c733M c733S 2) c733tlrr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 780272638625) c733tlrrl c733tlrrr (by decide +kernel) c733tlrrl_closed c733tlrrr_closed
theorem c733tlr_closed : every (GhostNGram.checkLocal c733M c733S 2) c733tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 64893569) c733tlrl c733tlrr (by decide +kernel) c733tlrl_closed c733tlrr_closed
theorem c733tl_closed : every (GhostNGram.checkLocal c733M c733S 2) c733tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1428842018772) c733tll c733tlr (by decide +kernel) c733tll_closed c733tlr_closed
theorem c733trlll_closed : every (GhostNGram.checkLocal c733M c733S 2) c733trlll.values = true := by
  decide +kernel
theorem c733trllr_closed : every (GhostNGram.checkLocal c733M c733S 2) c733trllr.values = true := by
  decide +kernel
theorem c733trll_closed : every (GhostNGram.checkLocal c733M c733S 2) c733trll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2922282719913) c733trlll c733trllr (by decide +kernel) c733trlll_closed c733trllr_closed
theorem c733trlrl_closed : every (GhostNGram.checkLocal c733M c733S 2) c733trlrl.values = true := by
  decide +kernel
theorem c733trlrr_closed : every (GhostNGram.checkLocal c733M c733S 2) c733trlrr.values = true := by
  decide +kernel
theorem c733trlr_closed : every (GhostNGram.checkLocal c733M c733S 2) c733trlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1428747717450) c733trlrl c733trlrr (by decide +kernel) c733trlrl_closed c733trlrr_closed
theorem c733trl_closed : every (GhostNGram.checkLocal c733M c733S 2) c733trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1693892670782) c733trll c733trlr (by decide +kernel) c733trll_closed c733trlr_closed
theorem c733trrll_closed : every (GhostNGram.checkLocal c733M c733S 2) c733trrll.values = true := by
  decide +kernel
theorem c733trrlr_closed : every (GhostNGram.checkLocal c733M c733S 2) c733trrlr.values = true := by
  decide +kernel
theorem c733trrl_closed : every (GhostNGram.checkLocal c733M c733S 2) c733trrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1153869874278) c733trrll c733trrlr (by decide +kernel) c733trrll_closed c733trrlr_closed
theorem c733trrrl_closed : every (GhostNGram.checkLocal c733M c733S 2) c733trrrl.values = true := by
  decide +kernel
theorem c733trrrr_closed : every (GhostNGram.checkLocal c733M c733S 2) c733trrrr.values = true := by
  decide +kernel
theorem c733trrr_closed : every (GhostNGram.checkLocal c733M c733S 2) c733trrr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1152396359231) c733trrrl c733trrrr (by decide +kernel) c733trrrl_closed c733trrrr_closed
theorem c733trr_closed : every (GhostNGram.checkLocal c733M c733S 2) c733trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1427336263231) c733trrl c733trrr (by decide +kernel) c733trrl_closed c733trrr_closed
theorem c733tr_closed : every (GhostNGram.checkLocal c733M c733S 2) c733tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 24387712102) c733trl c733trr (by decide +kernel) c733trl_closed c733trr_closed
theorem c733t_closed : every (GhostNGram.checkLocal c733M c733S 2) c733t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1153872009889) c733tl c733tr (by decide +kernel) c733tl_closed c733tr_closed
noncomputable def c733 : VerifiedNonhalting4 := ⟨c733M,
  GhostNGram.check_neverHalts c733M c733S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c733t_closed)⟩
noncomputable def c734M : Machine 4 := unpackMachine4 9421765537
noncomputable def c734tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfc0bcc203c43f1f0080fc30c4c3c00c03f03cf0f31
noncomputable def c734tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc33f3cfcf0f00fcc3f003cc0ccce3038f0e3f3b0c3
noncomputable def c734t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16322) c734tl c734tr
noncomputable def c734S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c734t⟩
theorem c734tl_closed : every (GhostNGram.checkLocal c734M c734S 1) c734tl.values = true := by
  decide +kernel
theorem c734tr_closed : every (GhostNGram.checkLocal c734M c734S 1) c734tr.values = true := by
  decide +kernel
theorem c734t_closed : every (GhostNGram.checkLocal c734M c734S 1) c734t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16322) c734tl c734tr (by decide +kernel) c734tl_closed c734tr_closed
noncomputable def c734 : VerifiedNonhalting4 := ⟨c734M,
  GhostNGram.check_neverHalts c734M c734S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c734t_closed)⟩
noncomputable def c735M : Machine 4 := unpackMachine4 10701765537
noncomputable def c735tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf008f020fc4f3103c4c0203f0c3c3cf03f000c00f000f0c31
noncomputable def c735tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc33f3cfc03f0c3cf0f30fc00ccce3f38c0ef30bfc23c3b303
noncomputable def c735t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16130) c735tl c735tr
noncomputable def c735S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c735t⟩
theorem c735tl_closed : every (GhostNGram.checkLocal c735M c735S 1) c735tl.values = true := by
  decide +kernel
theorem c735tr_closed : every (GhostNGram.checkLocal c735M c735S 1) c735tr.values = true := by
  decide +kernel
theorem c735t_closed : every (GhostNGram.checkLocal c735M c735S 1) c735t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16130) c735tl c735tr (by decide +kernel) c735tl_closed c735tr_closed
noncomputable def c735 : VerifiedNonhalting4 := ⟨c735M,
  GhostNGram.check_neverHalts c735M c735S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c735t_closed)⟩
noncomputable def c736M : Machine 4 := unpackMachine4 22221765537
noncomputable def c736tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3c4cf130c4ffcfff3c31f3f00fc33f0c3c00c03f0f0f03fc
noncomputable def c736tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc3ff3ffc00cfceff3b03f3338c0ef03bff10fc4ff1f00bcce
noncomputable def c736t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c736tl c736tr
noncomputable def c736S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c736t⟩
theorem c736tl_closed : every (GhostNGram.checkLocal c736M c736S 1) c736tl.values = true := by
  decide +kernel
theorem c736tr_closed : every (GhostNGram.checkLocal c736M c736S 1) c736tr.values = true := by
  decide +kernel
theorem c736t_closed : every (GhostNGram.checkLocal c736M c736S 1) c736t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c736tl c736tr (by decide +kernel) c736tl_closed c736tr_closed
noncomputable def c736 : VerifiedNonhalting4 := ⟨c736M,
  GhostNGram.check_neverHalts c736M c736S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c736t_closed)⟩
noncomputable def c737M : Machine 4 := unpackMachine4 23501765537
noncomputable def c737tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfc08cc20fc4f3103c7c0203f033c3cf03f000c00f030f0c31
noncomputable def c737tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc3ff3ffc0ff0c3cf0f33fc00ccce3f38c0e3f0bfc23c3b303
noncomputable def c737t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15554) c737tl c737tr
noncomputable def c737S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c737t⟩
theorem c737tl_closed : every (GhostNGram.checkLocal c737M c737S 1) c737tl.values = true := by
  decide +kernel
theorem c737tr_closed : every (GhostNGram.checkLocal c737M c737S 1) c737tr.values = true := by
  decide +kernel
theorem c737t_closed : every (GhostNGram.checkLocal c737M c737S 1) c737t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15554) c737tl c737tr (by decide +kernel) c737tl_closed c737tr_closed
noncomputable def c737 : VerifiedNonhalting4 := ⟨c737M,
  GhostNGram.check_neverHalts c737M c737S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c737t_closed)⟩
noncomputable def c738M : Machine 4 := unpackMachine4 461813557
noncomputable def c738t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc30f003cc0cc0efc0bcc23c380cd3cc40f13cf00300cc0c3c30c7c02
noncomputable def c738S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c738t⟩
theorem c738t_closed : every (GhostNGram.checkLocal c738M c738S 1) c738t.values = true := by
  decide +kernel
noncomputable def c738 : VerifiedNonhalting4 := ⟨c738M,
  GhostNGram.check_neverHalts c738M c738S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c738t_closed)⟩
noncomputable def c739M : Machine 4 := unpackMachine4 461821557
noncomputable def c739tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcd0cc4f3103c4f3c00c0c3c0cf0c31
noncomputable def c739tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc30f003cc0cc0efc08cc2f308f0e
noncomputable def c739t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c739tl c739tr
noncomputable def c739S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c739t⟩
theorem c739tl_closed : every (GhostNGram.checkLocal c739M c739S 1) c739tl.values = true := by
  decide +kernel
theorem c739tr_closed : every (GhostNGram.checkLocal c739M c739S 1) c739tr.values = true := by
  decide +kernel
theorem c739t_closed : every (GhostNGram.checkLocal c739M c739S 1) c739t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c739tl c739tr (by decide +kernel) c739tl_closed c739tr_closed
noncomputable def c739 : VerifiedNonhalting4 := ⟨c739M,
  GhostNGram.check_neverHalts c739M c739S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c739t_closed)⟩
noncomputable def c740M : Machine 4 := unpackMachine4 461829557
noncomputable def c740t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc30f003cc0cc0efc0bcc23c3bc0203c40cd30c403030f0f3c3cc4302
noncomputable def c740S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c740t⟩
theorem c740t_closed : every (GhostNGram.checkLocal c740M c740S 1) c740t.values = true := by
  decide +kernel
noncomputable def c740 : VerifiedNonhalting4 := ⟨c740M,
  GhostNGram.check_neverHalts c740M c740S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c740t_closed)⟩
noncomputable def c741M : Machine 4 := unpackMachine4 461837557
noncomputable def c741tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3008f3103c40cd3cf003100c003c30f0c31
noncomputable def c741tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30c3c00c303cc0cc0e3c0bf02f308f0e
noncomputable def c741t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c741tl c741tr
noncomputable def c741S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c741t⟩
theorem c741tl_closed : every (GhostNGram.checkLocal c741M c741S 1) c741tl.values = true := by
  decide +kernel
theorem c741tr_closed : every (GhostNGram.checkLocal c741M c741S 1) c741tr.values = true := by
  decide +kernel
theorem c741t_closed : every (GhostNGram.checkLocal c741M c741S 1) c741t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c741tl c741tr (by decide +kernel) c741tl_closed c741tr_closed
noncomputable def c741 : VerifiedNonhalting4 := ⟨c741M,
  GhostNGram.check_neverHalts c741M c741S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c741t_closed)⟩
noncomputable def c742M : Machine 4 := unpackMachine4 461909557
noncomputable def c742tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c023cc40f103f4f3c00c033030f0c31
noncomputable def c742tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33c3c00f303c30cc0ef3083c2ff08f0e
noncomputable def c742t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16130) c742tl c742tr
noncomputable def c742S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c742t⟩
theorem c742tl_closed : every (GhostNGram.checkLocal c742M c742S 1) c742tl.values = true := by
  decide +kernel
theorem c742tr_closed : every (GhostNGram.checkLocal c742M c742S 1) c742tr.values = true := by
  decide +kernel
theorem c742t_closed : every (GhostNGram.checkLocal c742M c742S 1) c742t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16130) c742tl c742tr (by decide +kernel) c742tl_closed c742tr_closed
noncomputable def c742 : VerifiedNonhalting4 := ⟨c742M,
  GhostNGram.check_neverHalts c742M c742S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c742t_closed)⟩
noncomputable def c743M : Machine 4 := unpackMachine4 461917557
noncomputable def c743tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c02fc08f3103c40fd3cf0c3100c0c3c0cf0331
noncomputable def c743tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf0f303c30c3c33038f0ef308fc2ff0b003
noncomputable def c743t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3266) c743tl c743tr
noncomputable def c743S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c743t⟩
theorem c743tl_closed : every (GhostNGram.checkLocal c743M c743S 1) c743tl.values = true := by
  decide +kernel
theorem c743tr_closed : every (GhostNGram.checkLocal c743M c743S 1) c743tr.values = true := by
  decide +kernel
theorem c743t_closed : every (GhostNGram.checkLocal c743M c743S 1) c743t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3266) c743tl c743tr (by decide +kernel) c743tl_closed c743tr_closed
noncomputable def c743 : VerifiedNonhalting4 := ⟨c743M,
  GhostNGram.check_neverHalts c743M c743S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c743t_closed)⟩
noncomputable def c744M : Machine 4 := unpackMachine4 1741765577
noncomputable def c744t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf30380cec00c0f100c0c3c30c7c02
noncomputable def c744S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c744t⟩
theorem c744t_closed : every (GhostNGram.checkLocal c744M c744S 1) c744t.values = true := by
  decide +kernel
noncomputable def c744 : VerifiedNonhalting4 := ⟨c744M,
  GhostNGram.check_neverHalts c744M c744S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c744t_closed)⟩
noncomputable def c745M : Machine 4 := unpackMachine4 3021765577
noncomputable def c745tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc02f008f3130c433103c433c3cf003c00c033030f0031
noncomputable def c745tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c30fc00f303c30cc0e3c38cc2fc080c2f3080ce
noncomputable def c745t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3842) c745tl c745tr
noncomputable def c745S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c745t⟩
theorem c745tl_closed : every (GhostNGram.checkLocal c745M c745S 1) c745tl.values = true := by
  decide +kernel
theorem c745tr_closed : every (GhostNGram.checkLocal c745M c745S 1) c745tr.values = true := by
  decide +kernel
theorem c745t_closed : every (GhostNGram.checkLocal c745M c745S 1) c745t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3842) c745tl c745tr (by decide +kernel) c745tl_closed c745tr_closed
noncomputable def c745 : VerifiedNonhalting4 := ⟨c745M,
  GhostNGram.check_neverHalts c745M c745S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c745t_closed)⟩
noncomputable def c746M : Machine 4 := unpackMachine4 4301765577
noncomputable def c746t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cc0e033b00303c400200c0c3c30c7c02
noncomputable def c746S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c746t⟩
theorem c746t_closed : every (GhostNGram.checkLocal c746M c746S 1) c746t.values = true := by
  decide +kernel
noncomputable def c746 : VerifiedNonhalting4 := ⟨c746M,
  GhostNGram.check_neverHalts c746M c746S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c746t_closed)⟩
noncomputable def c747M : Machine 4 := unpackMachine4 5581765577
noncomputable def c747tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf008f0203c43313cc4c0200c433c3cf003c00c033030f0c31
noncomputable def c747tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3c30f030c303cc0f0c3000cf0e033bcc20308cc2303b003
noncomputable def c747t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16130) c747tl c747tr
noncomputable def c747S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c747t⟩
theorem c747tl_closed : every (GhostNGram.checkLocal c747M c747S 1) c747tl.values = true := by
  decide +kernel
theorem c747tr_closed : every (GhostNGram.checkLocal c747M c747S 1) c747tr.values = true := by
  decide +kernel
theorem c747t_closed : every (GhostNGram.checkLocal c747M c747S 1) c747t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16130) c747tl c747tr (by decide +kernel) c747tl_closed c747tr_closed
noncomputable def c747 : VerifiedNonhalting4 := ⟨c747M,
  GhostNGram.check_neverHalts c747M c747S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c747t_closed)⟩
noncomputable def c748M : Machine 4 := unpackMachine4 8141765577
noncomputable def c748t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf30380cec00c0f100c0c3c30c7c02
noncomputable def c748S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c748t⟩
theorem c748t_closed : every (GhostNGram.checkLocal c748M c748S 1) c748t.values = true := by
  decide +kernel
noncomputable def c748 : VerifiedNonhalting4 := ⟨c748M,
  GhostNGram.check_neverHalts c748M c748S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c748t_closed)⟩
noncomputable def c749M : Machine 4 := unpackMachine4 9421765577
noncomputable def c749tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc02f008c313cc40f130f0f3c00c033000f0031
noncomputable def c749tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf0c3f003cc0f0c33038f0efc080c2f3080ce
noncomputable def c749t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3842) c749tl c749tr
noncomputable def c749S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c749t⟩
theorem c749tl_closed : every (GhostNGram.checkLocal c749M c749S 1) c749tl.values = true := by
  decide +kernel
theorem c749tr_closed : every (GhostNGram.checkLocal c749M c749S 1) c749tr.values = true := by
  decide +kernel
theorem c749t_closed : every (GhostNGram.checkLocal c749M c749S 1) c749t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3842) c749tl c749tr (by decide +kernel) c749tl_closed c749tr_closed
noncomputable def c749 : VerifiedNonhalting4 := ⟨c749M,
  GhostNGram.check_neverHalts c749M c749S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c749t_closed)⟩
noncomputable def c750M : Machine 4 := unpackMachine4 10701765577
noncomputable def c750t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cc0e033b00303c400200c0c3c30c7c02
noncomputable def c750S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c750t⟩
theorem c750t_closed : every (GhostNGram.checkLocal c750M c750S 1) c750t.values = true := by
  decide +kernel
noncomputable def c750 : VerifiedNonhalting4 := ⟨c750M,
  GhostNGram.check_neverHalts c750M c750S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c750t_closed)⟩
noncomputable def c751M : Machine 4 := unpackMachine4 11981765577
noncomputable def c751tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf008f023cc40f13008f3c00c403c00c033030f0c31
noncomputable def c751tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf0c3f003cc0f0c33c380ce030bcc23038003
noncomputable def c751t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16130) c751tl c751tr
noncomputable def c751S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c751t⟩
theorem c751tl_closed : every (GhostNGram.checkLocal c751M c751S 1) c751tl.values = true := by
  decide +kernel
theorem c751tr_closed : every (GhostNGram.checkLocal c751M c751S 1) c751tr.values = true := by
  decide +kernel
theorem c751t_closed : every (GhostNGram.checkLocal c751M c751S 1) c751t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16130) c751tl c751tr (by decide +kernel) c751tl_closed c751tr_closed
noncomputable def c751 : VerifiedNonhalting4 := ⟨c751M,
  GhostNGram.check_neverHalts c751M c751S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c751t_closed)⟩
noncomputable def c752M : Machine 4 := unpackMachine4 15821765577
noncomputable def c752t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f30380cec00c0f100c0c3c30c7c02
noncomputable def c752S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c752t⟩
theorem c752t_closed : every (GhostNGram.checkLocal c752M c752S 1) c752t.values = true := by
  decide +kernel
noncomputable def c752 : VerifiedNonhalting4 := ⟨c752M,
  GhostNGram.check_neverHalts c752M c752S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c752t_closed)⟩
noncomputable def c753M : Machine 4 := unpackMachine4 17101765577
noncomputable def c753tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf008f023cc40f1300833c3cf003c00c033030f0c31
noncomputable def c753tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f0cff003cc0f0c33038f0e0308cc2f3080ce
noncomputable def c753t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16130) c753tl c753tr
noncomputable def c753S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c753t⟩
theorem c753tl_closed : every (GhostNGram.checkLocal c753M c753S 1) c753tl.values = true := by
  decide +kernel
theorem c753tr_closed : every (GhostNGram.checkLocal c753M c753S 1) c753tr.values = true := by
  decide +kernel
theorem c753t_closed : every (GhostNGram.checkLocal c753M c753S 1) c753t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16130) c753tl c753tr (by decide +kernel) c753tl_closed c753tr_closed
noncomputable def c753 : VerifiedNonhalting4 := ⟨c753M,
  GhostNGram.check_neverHalts c753M c753S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c753t_closed)⟩
noncomputable def c754M : Machine 4 := unpackMachine4 22221765577
noncomputable def c754t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f30380cec00c0f100c0c3c30c7c02
noncomputable def c754S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c754t⟩
theorem c754t_closed : every (GhostNGram.checkLocal c754M c754S 1) c754t.values = true := by
  decide +kernel
noncomputable def c754 : VerifiedNonhalting4 := ⟨c754M,
  GhostNGram.check_neverHalts c754M c754S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c754t_closed)⟩
noncomputable def c755M : Machine 4 := unpackMachine4 23501765577
noncomputable def c755tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f023cc40f1f008f3c00c033030f0c31
noncomputable def c755tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33fcc0f0c300fc0cef308c0e3c3b003
noncomputable def c755t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c755tl c755tr
noncomputable def c755S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c755t⟩
theorem c755tl_closed : every (GhostNGram.checkLocal c755M c755S 1) c755tl.values = true := by
  decide +kernel
theorem c755tr_closed : every (GhostNGram.checkLocal c755M c755S 1) c755tr.values = true := by
  decide +kernel
theorem c755t_closed : every (GhostNGram.checkLocal c755M c755S 1) c755t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c755tl c755tr (by decide +kernel) c755tl_closed c755tr_closed
noncomputable def c755 : VerifiedNonhalting4 := ⟨c755M,
  GhostNGram.check_neverHalts c755M c755S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c755t_closed)⟩
noncomputable def c756M : Machine 4 := unpackMachine4 24781765577
noncomputable def c756tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c02fc083313cc40f10cf0f3c00c033030f0c31
noncomputable def c756tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f0cff303030f0c33c380ce330bcc2303b003
noncomputable def c756t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c756tl c756tr
noncomputable def c756S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c756t⟩
theorem c756tl_closed : every (GhostNGram.checkLocal c756M c756S 1) c756tl.values = true := by
  decide +kernel
theorem c756tr_closed : every (GhostNGram.checkLocal c756M c756S 1) c756tr.values = true := by
  decide +kernel
theorem c756t_closed : every (GhostNGram.checkLocal c756M c756S 1) c756t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c756tl c756tr (by decide +kernel) c756tl_closed c756tr_closed
noncomputable def c756 : VerifiedNonhalting4 := ⟨c756M,
  GhostNGram.check_neverHalts c756M c756S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c756t_closed)⟩
noncomputable def c757M : Machine 4 := unpackMachine4 1741765597
noncomputable def c757tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0083313cc40f10cf0f3c00c003c30f0c31
noncomputable def c757tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfcc0c0c3c30cf0e330bcc2303b003
noncomputable def c757t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16130) c757tl c757tr
noncomputable def c757S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c757t⟩
theorem c757tl_closed : every (GhostNGram.checkLocal c757M c757S 1) c757tl.values = true := by
  decide +kernel
theorem c757tr_closed : every (GhostNGram.checkLocal c757M c757S 1) c757tr.values = true := by
  decide +kernel
theorem c757t_closed : every (GhostNGram.checkLocal c757M c757S 1) c757t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16130) c757tl c757tr (by decide +kernel) c757tl_closed c757tr_closed
noncomputable def c757 : VerifiedNonhalting4 := ⟨c757M,
  GhostNGram.check_neverHalts c757M c757S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c757t_closed)⟩
noncomputable def c758M : Machine 4 := unpackMachine4 4301765597
noncomputable def c758tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c023c080f10cc4f313008f3c00c4c3c00c003c0cf0c31
noncomputable def c758tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30c3033f303c00c303030c30e3c3800e330bcc23038003
noncomputable def c758t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16130) c758tl c758tr
noncomputable def c758S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c758t⟩
theorem c758tl_closed : every (GhostNGram.checkLocal c758M c758S 1) c758tl.values = true := by
  decide +kernel
theorem c758tr_closed : every (GhostNGram.checkLocal c758M c758S 1) c758tr.values = true := by
  decide +kernel
theorem c758t_closed : every (GhostNGram.checkLocal c758M c758S 1) c758t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16130) c758tl c758tr (by decide +kernel) c758tl_closed c758tr_closed
noncomputable def c758 : VerifiedNonhalting4 := ⟨c758M,
  GhostNGram.check_neverHalts c758M c758S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c758t_closed)⟩
noncomputable def c759M : Machine 4 := unpackMachine4 5581765597
noncomputable def c759tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c023c080f10cc4f313008f3c00c4c3c00c003c0cf0c31
noncomputable def c759tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30f033f0c3cc0c0c3003c003c00cc0e330bcc23c38303
noncomputable def c759t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16130) c759tl c759tr
noncomputable def c759S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c759t⟩
theorem c759tl_closed : every (GhostNGram.checkLocal c759M c759S 1) c759tl.values = true := by
  decide +kernel
theorem c759tr_closed : every (GhostNGram.checkLocal c759M c759S 1) c759tr.values = true := by
  decide +kernel
theorem c759t_closed : every (GhostNGram.checkLocal c759M c759S 1) c759t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16130) c759tl c759tr (by decide +kernel) c759tl_closed c759tr_closed
noncomputable def c759 : VerifiedNonhalting4 := ⟨c759M,
  GhostNGram.check_neverHalts c759M c759S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c759t_closed)⟩
noncomputable def c760M : Machine 4 := unpackMachine4 8141765597
noncomputable def c760t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x33f303c30cf0ef308c0ec00fc023cc40f13cf00300cc0c3c30c7f02
noncomputable def c760S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c760t⟩
theorem c760t_closed : every (GhostNGram.checkLocal c760M c760S 1) c760t.values = true := by
  decide +kernel
noncomputable def c760 : VerifiedNonhalting4 := ⟨c760M,
  GhostNGram.check_neverHalts c760M c760S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c760t_closed)⟩
noncomputable def c761M : Machine 4 := unpackMachine4 9421765597
noncomputable def c761tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c020cc4f3103c4f3c00c0c3c0cf0c31
noncomputable def c761tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfcc0c0c3c30cf0e330bcc2303b003
noncomputable def c761t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16130) c761tl c761tr
noncomputable def c761S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c761t⟩
theorem c761tl_closed : every (GhostNGram.checkLocal c761M c761S 1) c761tl.values = true := by
  decide +kernel
theorem c761tr_closed : every (GhostNGram.checkLocal c761M c761S 1) c761tr.values = true := by
  decide +kernel
theorem c761t_closed : every (GhostNGram.checkLocal c761M c761S 1) c761t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16130) c761tl c761tr (by decide +kernel) c761tl_closed c761tr_closed
noncomputable def c761 : VerifiedNonhalting4 := ⟨c761M,
  GhostNGram.check_neverHalts c761M c761S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c761t_closed)⟩
noncomputable def c762M : Machine 4 := unpackMachine4 10701765597
noncomputable def c762t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x33f303c30cf0ef308c0ec00c30203c7c0230c403030f0f3c3cc7f02
noncomputable def c762S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c762t⟩
theorem c762t_closed : every (GhostNGram.checkLocal c762M c762S 1) c762t.values = true := by
  decide +kernel
noncomputable def c762 : VerifiedNonhalting4 := ⟨c762M,
  GhostNGram.check_neverHalts c762M c762S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c762t_closed)⟩
noncomputable def c763M : Machine 4 := unpackMachine4 11981765597
noncomputable def c763tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x300bc020cc4f3103c4f3c00c4c3c00c003c0cf0c31
noncomputable def c763tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30c3033c303cc0c0c33038f0efc08cc2f30b003
noncomputable def c763t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3842) c763tl c763tr
noncomputable def c763S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c763t⟩
theorem c763tl_closed : every (GhostNGram.checkLocal c763M c763S 1) c763tl.values = true := by
  decide +kernel
theorem c763tr_closed : every (GhostNGram.checkLocal c763M c763S 1) c763tr.values = true := by
  decide +kernel
theorem c763t_closed : every (GhostNGram.checkLocal c763M c763S 1) c763t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3842) c763tl c763tr (by decide +kernel) c763tl_closed c763tr_closed
noncomputable def c763 : VerifiedNonhalting4 := ⟨c763M,
  GhostNGram.check_neverHalts c763M c763S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c763t_closed)⟩
noncomputable def c764M : Machine 4 := unpackMachine4 14541765597
noncomputable def c764t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcc0ec00c0f100c0c3c30c7c02
noncomputable def c764S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c764t⟩
theorem c764t_closed : every (GhostNGram.checkLocal c764M c764S 1) c764t.values = true := by
  decide +kernel
noncomputable def c764 : VerifiedNonhalting4 := ⟨c764M,
  GhostNGram.check_neverHalts c764M c764S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c764t_closed)⟩
noncomputable def c765M : Machine 4 := unpackMachine4 17101765597
noncomputable def c765t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcc0ec00c0f100c0c3c30c7c02
noncomputable def c765S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c765t⟩
theorem c765t_closed : every (GhostNGram.checkLocal c765M c765S 1) c765t.values = true := by
  decide +kernel
noncomputable def c765 : VerifiedNonhalting4 := ⟨c765M,
  GhostNGram.check_neverHalts c765M c765S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c765t_closed)⟩
noncomputable def c766M : Machine 4 := unpackMachine4 23501765597
noncomputable def c766tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f023cc40f1f008f3c00c033030f0c31
noncomputable def c766tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xffcc0f0c3cf0cf0e0f0bfc2303b003
noncomputable def c766t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15554) c766tl c766tr
noncomputable def c766S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c766t⟩
theorem c766tl_closed : every (GhostNGram.checkLocal c766M c766S 1) c766tl.values = true := by
  decide +kernel
theorem c766tr_closed : every (GhostNGram.checkLocal c766M c766S 1) c766tr.values = true := by
  decide +kernel
theorem c766t_closed : every (GhostNGram.checkLocal c766M c766S 1) c766t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15554) c766tl c766tr (by decide +kernel) c766tl_closed c766tr_closed
noncomputable def c766 : VerifiedNonhalting4 := ⟨c766M,
  GhostNGram.check_neverHalts c766M c766S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c766t_closed)⟩
noncomputable def c767M : Machine 4 := unpackMachine4 24781765597
noncomputable def c767tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f023308f3103c7c023cf0c3100c0c3c0cf0331
noncomputable def c767tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33c303fc0c3c30c3c33c3b0033f0bfc2303b303
noncomputable def c767t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15554) c767tl c767tr
noncomputable def c767S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c767t⟩
theorem c767tl_closed : every (GhostNGram.checkLocal c767M c767S 1) c767tl.values = true := by
  decide +kernel
theorem c767tr_closed : every (GhostNGram.checkLocal c767M c767S 1) c767tr.values = true := by
  decide +kernel
theorem c767t_closed : every (GhostNGram.checkLocal c767M c767S 1) c767t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15554) c767tl c767tr (by decide +kernel) c767tl_closed c767tr_closed
noncomputable def c767 : VerifiedNonhalting4 := ⟨c767M,
  GhostNGram.check_neverHalts c767M c767S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c767t_closed)⟩
noncomputable def c768M : Machine 4 := unpackMachine4 461973237
noncomputable def c768t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc00fc0230380f100c000c30c4c0d
noncomputable def c768S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c768t⟩
theorem c768t_closed : every (GhostNGram.checkLocal c768M c768S 1) c768t.values = true := by
  decide +kernel
noncomputable def c768 : VerifiedNonhalting4 := ⟨c768M,
  GhostNGram.check_neverHalts c768M c768S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c768t_closed)⟩
noncomputable def c769M : Machine 4 := unpackMachine4 461973257
noncomputable def c769t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0ec00cc0d300bc0230c40f100c000c00c400d
noncomputable def c769S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c769t⟩
theorem c769t_closed : every (GhostNGram.checkLocal c769M c769S 1) c769t.values = true := by
  decide +kernel
noncomputable def c769 : VerifiedNonhalting4 := ⟨c769M,
  GhostNGram.check_neverHalts c769M c769S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c769t_closed)⟩
noncomputable def c770M : Machine 4 := unpackMachine4 461973277
noncomputable def c770t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x303b0030008c02f0080f1003403100c000c30c4c0d
noncomputable def c770S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c770t⟩
theorem c770t_closed : every (GhostNGram.checkLocal c770M c770S 1) c770t.values = true := by
  decide +kernel
noncomputable def c770 : VerifiedNonhalting4 := ⟨c770M,
  GhostNGram.check_neverHalts c770M c770S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c770t_closed)⟩
noncomputable def c771M : Machine 4 := unpackMachine4 461973297
noncomputable def c771t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf003300bc0230380f1003403100c000c30c4c0d
noncomputable def c771S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c771t⟩
theorem c771t_closed : every (GhostNGram.checkLocal c771M c771S 1) c771t.values = true := by
  decide +kernel
noncomputable def c771 : VerifiedNonhalting4 := ⟨c771M,
  GhostNGram.check_neverHalts c771M c771S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c771t_closed)⟩
noncomputable def c772M : Machine 4 := unpackMachine4 461973337
noncomputable def c772t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc00fc0230380f100c000c30c4c0d
noncomputable def c772S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c772t⟩
theorem c772t_closed : every (GhostNGram.checkLocal c772M c772S 1) c772t.values = true := by
  decide +kernel
noncomputable def c772 : VerifiedNonhalting4 := ⟨c772M,
  GhostNGram.check_neverHalts c772M c772S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c772t_closed)⟩
noncomputable def c773M : Machine 4 := unpackMachine4 461973357
noncomputable def c773t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0ec00cc0d300bc0230c40f100c000c00c400d
noncomputable def c773S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c773t⟩
theorem c773t_closed : every (GhostNGram.checkLocal c773M c773S 1) c773t.values = true := by
  decide +kernel
noncomputable def c773 : VerifiedNonhalting4 := ⟨c773M,
  GhostNGram.check_neverHalts c773M c773S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c773t_closed)⟩
noncomputable def c774M : Machine 4 := unpackMachine4 461973377
noncomputable def c774t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x303b0030008c02f0080f1003403100c000c30c4c0d
noncomputable def c774S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c774t⟩
theorem c774t_closed : every (GhostNGram.checkLocal c774M c774S 1) c774t.values = true := by
  decide +kernel
noncomputable def c774 : VerifiedNonhalting4 := ⟨c774M,
  GhostNGram.check_neverHalts c774M c774S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c774t_closed)⟩
noncomputable def c775M : Machine 4 := unpackMachine4 461973397
noncomputable def c775t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf003300bc0230380f1003403100c000c30c4c0d
noncomputable def c775S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c775t⟩
theorem c775t_closed : every (GhostNGram.checkLocal c775M c775S 1) c775t.values = true := by
  decide +kernel
noncomputable def c775 : VerifiedNonhalting4 := ⟨c775M,
  GhostNGram.check_neverHalts c775M c775S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c775t_closed)⟩
noncomputable def c776M : Machine 4 := unpackMachine4 461973437
noncomputable def c776tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0d30c4f3103c4f3000c0c300cc003c
noncomputable def c776tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30c33c3b003cc0fcc20337c02fc08c0e
noncomputable def c776t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3853) c776tl c776tr
noncomputable def c776S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c776t⟩
theorem c776tl_closed : every (GhostNGram.checkLocal c776M c776S 1) c776tl.values = true := by
  decide +kernel
theorem c776tr_closed : every (GhostNGram.checkLocal c776M c776S 1) c776tr.values = true := by
  decide +kernel
theorem c776t_closed : every (GhostNGram.checkLocal c776M c776S 1) c776t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3853) c776tl c776tr (by decide +kernel) c776tl_closed c776tr_closed
noncomputable def c776 : VerifiedNonhalting4 := ⟨c776M,
  GhostNGram.check_neverHalts c776M c776S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c776t_closed)⟩
noncomputable def c777M : Machine 4 := unpackMachine4 461973457
noncomputable def c777t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc00fc0230380f100c003c30c4c0d
noncomputable def c777S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c777t⟩
theorem c777t_closed : every (GhostNGram.checkLocal c777M c777S 1) c777t.values = true := by
  decide +kernel
noncomputable def c777 : VerifiedNonhalting4 := ⟨c777M,
  GhostNGram.check_neverHalts c777M c777S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c777t_closed)⟩
noncomputable def c778M : Machine 4 := unpackMachine4 461973477
noncomputable def c778t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc00cc02f008c0e03c400d00c003c30c4c0d
noncomputable def c778S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c778t⟩
theorem c778t_closed : every (GhostNGram.checkLocal c778M c778S 1) c778t.values = true := by
  decide +kernel
noncomputable def c778 : VerifiedNonhalting4 := ⟨c778M,
  GhostNGram.check_neverHalts c778M c778S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c778t_closed)⟩
noncomputable def c779M : Machine 4 := unpackMachine4 461973497
noncomputable def c779t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x300fc02303b00303c400d00c003c30c4c0d
noncomputable def c779S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c779t⟩
theorem c779t_closed : every (GhostNGram.checkLocal c779M c779S 1) c779t.values = true := by
  decide +kernel
noncomputable def c779 : VerifiedNonhalting4 := ⟨c779M,
  GhostNGram.check_neverHalts c779M c779S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c779t_closed)⟩
noncomputable def c780M : Machine 4 := unpackMachine4 461973557
noncomputable def c780t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc00fc0230380f100c003c30c4c0d
noncomputable def c780S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c780t⟩
theorem c780t_closed : every (GhostNGram.checkLocal c780M c780S 1) c780t.values = true := by
  decide +kernel
noncomputable def c780 : VerifiedNonhalting4 := ⟨c780M,
  GhostNGram.check_neverHalts c780M c780S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c780t_closed)⟩
noncomputable def c781M : Machine 4 := unpackMachine4 461973577
noncomputable def c781tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf0d03c4c0d0c3433100c003c30c4f31
noncomputable def c781tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30c33c3b003cc0fcc2fc080c23308c0e
noncomputable def c781t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c781tl c781tr
noncomputable def c781S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c781t⟩
theorem c781tl_closed : every (GhostNGram.checkLocal c781M c781S 1) c781tl.values = true := by
  decide +kernel
theorem c781tr_closed : every (GhostNGram.checkLocal c781M c781S 1) c781tr.values = true := by
  decide +kernel
theorem c781t_closed : every (GhostNGram.checkLocal c781M c781S 1) c781t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c781tl c781tr (by decide +kernel) c781tl_closed c781tr_closed
noncomputable def c781 : VerifiedNonhalting4 := ⟨c781M,
  GhostNGram.check_neverHalts c781M c781S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c781t_closed)⟩
noncomputable def c782M : Machine 4 := unpackMachine4 461973597
noncomputable def c782tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf0d03c4c0d0c3433100c003c30c4f31
noncomputable def c782tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30c3c00f303030cc0efc08cc2f308f0e
noncomputable def c782t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c782tl c782tr
noncomputable def c782S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c782t⟩
theorem c782tl_closed : every (GhostNGram.checkLocal c782M c782S 1) c782tl.values = true := by
  decide +kernel
theorem c782tr_closed : every (GhostNGram.checkLocal c782M c782S 1) c782tr.values = true := by
  decide +kernel
theorem c782t_closed : every (GhostNGram.checkLocal c782M c782S 1) c782t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c782tl c782tr (by decide +kernel) c782tl_closed c782tr_closed
noncomputable def c782 : VerifiedNonhalting4 := ⟨c782M,
  GhostNGram.check_neverHalts c782M c782S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c782t_closed)⟩
noncomputable def c783M : Machine 4 := unpackMachine4 8141997217
noncomputable def c783t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cc0ec00cc0d00c0c3103c7c02
noncomputable def c783S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c783t⟩
theorem c783t_closed : every (GhostNGram.checkLocal c783M c783S 1) c783t.values = true := by
  decide +kernel
noncomputable def c783 : VerifiedNonhalting4 := ⟨c783M,
  GhostNGram.check_neverHalts c783M c783S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c783t_closed)⟩
noncomputable def c784M : Machine 4 := unpackMachine4 20941997217
noncomputable def c784tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c4c313cc4ff000c00f033c0031
noncomputable def c784tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc0bc023c083cd0034c0d3c34c02
noncomputable def c784tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c784tll c784tlr
noncomputable def c784tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcfff33fc3fc03fc30f3c3c0fc303000f003333bfc23038f0e3f3b303
noncomputable def c784t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15554) c784tl c784tr
noncomputable def c784S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c784t⟩
theorem c784tll_closed : every (GhostNGram.checkLocal c784M c784S 1) c784tll.values = true := by
  decide +kernel
theorem c784tlr_closed : every (GhostNGram.checkLocal c784M c784S 1) c784tlr.values = true := by
  decide +kernel
theorem c784tl_closed : every (GhostNGram.checkLocal c784M c784S 1) c784tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c784tll c784tlr (by decide +kernel) c784tll_closed c784tlr_closed
theorem c784tr_closed : every (GhostNGram.checkLocal c784M c784S 1) c784tr.values = true := by
  decide +kernel
theorem c784t_closed : every (GhostNGram.checkLocal c784M c784S 1) c784t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15554) c784tl c784tr (by decide +kernel) c784tl_closed c784tr_closed
noncomputable def c784 : VerifiedNonhalting4 := ⟨c784M,
  GhostNGram.check_neverHalts c784M c784S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c784t_closed)⟩
noncomputable def c785M : Machine 4 := unpackMachine4 462053237
noncomputable def c785t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300330f7c023038c3100c000c03300f1
noncomputable def c785S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c785t⟩
theorem c785t_closed : every (GhostNGram.checkLocal c785M c785S 1) c785t.values = true := by
  decide +kernel
noncomputable def c785 : VerifiedNonhalting4 := ⟨c785M,
  GhostNGram.check_neverHalts c785M c785S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c785t_closed)⟩
noncomputable def c786M : Machine 4 := unpackMachine4 462053337
noncomputable def c786t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc30f003cc0cc0efc0bcc23c38f3d03c4c3d30c40300cc00cc3cc7c02
noncomputable def c786S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c786t⟩
theorem c786t_closed : every (GhostNGram.checkLocal c786M c786S 1) c786t.values = true := by
  decide +kernel
noncomputable def c786 : VerifiedNonhalting4 := ⟨c786M,
  GhostNGram.check_neverHalts c786M c786S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c786t_closed)⟩
noncomputable def c787M : Machine 4 := unpackMachine4 462053437
noncomputable def c787tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfff3cfc0ff0ffcf0f00fc00c3c3030f0cfc
noncomputable def c787tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3003f3f7c02303bc3df0c40f130f4cfd
noncomputable def c787t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3121) c787tl c787tr
noncomputable def c787S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c787t⟩
theorem c787tl_closed : every (GhostNGram.checkLocal c787M c787S 1) c787tl.values = true := by
  decide +kernel
theorem c787tr_closed : every (GhostNGram.checkLocal c787M c787S 1) c787tr.values = true := by
  decide +kernel
theorem c787t_closed : every (GhostNGram.checkLocal c787M c787S 1) c787t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3121) c787tl c787tr (by decide +kernel) c787tl_closed c787tr_closed
noncomputable def c787 : VerifiedNonhalting4 := ⟨c787M,
  GhostNGram.check_neverHalts c787M c787S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c787t_closed)⟩
noncomputable def c788M : Machine 4 := unpackMachine4 462053457
noncomputable def c788t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc00fc0230380f100c00fc30c4c3d
noncomputable def c788S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c788t⟩
theorem c788t_closed : every (GhostNGram.checkLocal c788M c788S 1) c788t.values = true := by
  decide +kernel
noncomputable def c788 : VerifiedNonhalting4 := ⟨c788M,
  GhostNGram.check_neverHalts c788M c788S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c788t_closed)⟩
noncomputable def c789M : Machine 4 := unpackMachine4 462053477
noncomputable def c789t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc00fc0230380f100c00fc30c4c3d
noncomputable def c789S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c789t⟩
theorem c789t_closed : every (GhostNGram.checkLocal c789M c789S 1) c789t.values = true := by
  decide +kernel
noncomputable def c789 : VerifiedNonhalting4 := ⟨c789M,
  GhostNGram.check_neverHalts c789M c789S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c789t_closed)⟩
noncomputable def c790M : Machine 4 := unpackMachine4 1742061217
noncomputable def c790tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f3f10c0f733f100fc433f13cfc400f1303c43031000c30030cc0c7c0f1
noncomputable def c790tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3003fc00f3c33bf0ce3000c300ecc03bc0fd003f4c0fd3c00830ce
noncomputable def c790t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208957) c790tl c790tr
noncomputable def c790S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 7 3 2 0x3f3f30fc300), c790t⟩
theorem c790tl_closed : every (GhostNGram.checkLocal c790M c790S 2) c790tl.values = true := by
  decide +kernel
theorem c790tr_closed : every (GhostNGram.checkLocal c790M c790S 2) c790tr.values = true := by
  decide +kernel
theorem c790t_closed : every (GhostNGram.checkLocal c790M c790S 2) c790t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208957) c790tl c790tr (by decide +kernel) c790tl_closed c790tr_closed
noncomputable def c790 : VerifiedNonhalting4 := ⟨c790M,
  GhostNGram.check_neverHalts c790M c790S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c790t_closed)⟩
noncomputable def c791M : Machine 4 := unpackMachine4 14542061217
noncomputable def c791tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3f4f3f1fcfc4303d003c403f1000c330300c0c433f1
noncomputable def c791tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c03ffc338c003300fc30cef03f4f0020c038f0ce
noncomputable def c791t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49405) c791tl c791tr
noncomputable def c791S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 6 3 2 0xfcf0fc300), c791t⟩
theorem c791tl_closed : every (GhostNGram.checkLocal c791M c791S 2) c791tl.values = true := by
  decide +kernel
theorem c791tr_closed : every (GhostNGram.checkLocal c791M c791S 2) c791tr.values = true := by
  decide +kernel
theorem c791t_closed : every (GhostNGram.checkLocal c791M c791S 2) c791t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49405) c791tl c791tr (by decide +kernel) c791tl_closed c791tr_closed
noncomputable def c791 : VerifiedNonhalting4 := ⟨c791M,
  GhostNGram.check_neverHalts c791M c791S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c791t_closed)⟩
noncomputable def c792M : Machine 4 := unpackMachine4 1742069217
noncomputable def c792t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf30380cec00cc3d00c0c3103c7c02
noncomputable def c792S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c792t⟩
theorem c792t_closed : every (GhostNGram.checkLocal c792M c792S 1) c792t.values = true := by
  decide +kernel
noncomputable def c792 : VerifiedNonhalting4 := ⟨c792M,
  GhostNGram.check_neverHalts c792M c792S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c792t_closed)⟩
noncomputable def c793M : Machine 4 := unpackMachine4 14542069217
noncomputable def c793tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c0203f43fd0cf40f130f4f3d0cc4ff030c4f3000c0c3033c0f31
noncomputable def c793tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33fcf0c03fcc0c0cec00f0c33038fc2ff0bcc20308cc20f08f0e
noncomputable def c793t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16130) c793tl c793tr
noncomputable def c793S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c793t⟩
theorem c793tl_closed : every (GhostNGram.checkLocal c793M c793S 1) c793tl.values = true := by
  decide +kernel
theorem c793tr_closed : every (GhostNGram.checkLocal c793M c793S 1) c793tr.values = true := by
  decide +kernel
theorem c793t_closed : every (GhostNGram.checkLocal c793M c793S 1) c793t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16130) c793tl c793tr (by decide +kernel) c793tl_closed c793tr_closed
noncomputable def c793 : VerifiedNonhalting4 := ⟨c793M,
  GhostNGram.check_neverHalts c793M c793S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c793t_closed)⟩
noncomputable def c794M : Machine 4 := unpackMachine4 8142077217
noncomputable def c794t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x33f303c30cf0ef308c0ec00fc0230f4f3d3cc40300cc0c3103c7f02
noncomputable def c794S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c794t⟩
theorem c794t_closed : every (GhostNGram.checkLocal c794M c794S 1) c794t.values = true := by
  decide +kernel
noncomputable def c794 : VerifiedNonhalting4 := ⟨c794M,
  GhostNGram.check_neverHalts c794M c794S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c794t_closed)⟩
noncomputable def c795M : Machine 4 := unpackMachine4 20942077217
noncomputable def c795tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c43313cc4ff000c0cf00fc0c31
noncomputable def c795tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf30bf0233083fd30f433d3cf7c02
noncomputable def c795tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c795tll c795tlr
noncomputable def c795tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcffc0ffc3ff03f0f0f3c3ccfc0c3c00f303333bfc23038f0e3f3b0c3
noncomputable def c795t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4034) c795tl c795tr
noncomputable def c795S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c795t⟩
theorem c795tll_closed : every (GhostNGram.checkLocal c795M c795S 1) c795tll.values = true := by
  decide +kernel
theorem c795tlr_closed : every (GhostNGram.checkLocal c795M c795S 1) c795tlr.values = true := by
  decide +kernel
theorem c795tl_closed : every (GhostNGram.checkLocal c795M c795S 1) c795tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c795tll c795tlr (by decide +kernel) c795tll_closed c795tlr_closed
theorem c795tr_closed : every (GhostNGram.checkLocal c795M c795S 1) c795tr.values = true := by
  decide +kernel
theorem c795t_closed : every (GhostNGram.checkLocal c795M c795S 1) c795t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4034) c795tl c795tr (by decide +kernel) c795tl_closed c795tr_closed
noncomputable def c795 : VerifiedNonhalting4 := ⟨c795M,
  GhostNGram.check_neverHalts c795M c795S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c795t_closed)⟩
noncomputable def c796M : Machine 4 := unpackMachine4 4302293217
noncomputable def c796t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303cc0ec00cc03003700200c0c3103c7c02
noncomputable def c796S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c796t⟩
theorem c796t_closed : every (GhostNGram.checkLocal c796M c796S 1) c796t.values = true := by
  decide +kernel
noncomputable def c796 : VerifiedNonhalting4 := ⟨c796M,
  GhostNGram.check_neverHalts c796M c796S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c796t_closed)⟩
noncomputable def c797M : Machine 4 := unpackMachine4 4302373217
noncomputable def c797t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x300f0c00cc00f0c338f0020c038c003c000803f1000f43031000c000f0003c4c002
noncomputable def c797S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0x3300), c797t⟩
theorem c797t_closed : every (GhostNGram.checkLocal c797M c797S 2) c797t.values = true := by
  decide +kernel
noncomputable def c797 : VerifiedNonhalting4 := ⟨c797M,
  GhostNGram.check_neverHalts c797M c797S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c797t_closed)⟩
noncomputable def c798M : Machine 4 := unpackMachine4 8142245237
noncomputable def c798t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303cc0ec00c0f100c000c30c7c02
noncomputable def c798S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c798t⟩
theorem c798t_closed : every (GhostNGram.checkLocal c798M c798S 1) c798t.values = true := by
  decide +kernel
noncomputable def c798 : VerifiedNonhalting4 := ⟨c798M,
  GhostNGram.check_neverHalts c798M c798S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c798t_closed)⟩
noncomputable def c799M : Machine 4 := unpackMachine4 8142245257
noncomputable def c799t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf303fc02303b00330c40f100c000c00c4c02
noncomputable def c799S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c799t⟩
theorem c799t_closed : every (GhostNGram.checkLocal c799M c799S 1) c799t.values = true := by
  decide +kernel
noncomputable def c799 : VerifiedNonhalting4 := ⟨c799M,
  GhostNGram.check_neverHalts c799M c799S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c799t_closed)⟩
noncomputable def c800M : Machine 4 := unpackMachine4 8142245277
noncomputable def c800t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf303c003f008c0ec00c0f1000803100c000c30c4c02
noncomputable def c800S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c800t⟩
theorem c800t_closed : every (GhostNGram.checkLocal c800M c800S 1) c800t.values = true := by
  decide +kernel
noncomputable def c800 : VerifiedNonhalting4 := ⟨c800M,
  GhostNGram.check_neverHalts c800M c800S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c800t_closed)⟩
noncomputable def c801M : Machine 4 := unpackMachine4 8142245297
noncomputable def c801t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cc0f3038003c00c0f1300803100c000c30c7c02
noncomputable def c801S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c801t⟩
theorem c801t_closed : every (GhostNGram.checkLocal c801M c801S 1) c801t.values = true := by
  decide +kernel
noncomputable def c801 : VerifiedNonhalting4 := ⟨c801M,
  GhostNGram.check_neverHalts c801M c801S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c801t_closed)⟩
noncomputable def c802M : Machine 4 := unpackMachine4 8142245337
noncomputable def c802t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303cc0ec00c0f100c000c30c7c02
noncomputable def c802S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c802t⟩
theorem c802t_closed : every (GhostNGram.checkLocal c802M c802S 1) c802t.values = true := by
  decide +kernel
noncomputable def c802 : VerifiedNonhalting4 := ⟨c802M,
  GhostNGram.check_neverHalts c802M c802S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c802t_closed)⟩
noncomputable def c803M : Machine 4 := unpackMachine4 8142245357
noncomputable def c803t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf303fc02303b00330c40f100c000c00c4c02
noncomputable def c803S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c803t⟩
theorem c803t_closed : every (GhostNGram.checkLocal c803M c803S 1) c803t.values = true := by
  decide +kernel
noncomputable def c803 : VerifiedNonhalting4 := ⟨c803M,
  GhostNGram.check_neverHalts c803M c803S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c803t_closed)⟩
noncomputable def c804M : Machine 4 := unpackMachine4 8142245377
noncomputable def c804t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf303c003f008c0ec00c0f1000803100c000c30c4c02
noncomputable def c804S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c804t⟩
theorem c804t_closed : every (GhostNGram.checkLocal c804M c804S 1) c804t.values = true := by
  decide +kernel
noncomputable def c804 : VerifiedNonhalting4 := ⟨c804M,
  GhostNGram.check_neverHalts c804M c804S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c804t_closed)⟩
noncomputable def c805M : Machine 4 := unpackMachine4 8142245397
noncomputable def c805t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cc0f3038003c00c0f1300803100c000c30c7c02
noncomputable def c805S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c805t⟩
theorem c805t_closed : every (GhostNGram.checkLocal c805M c805S 1) c805t.values = true := by
  decide +kernel
noncomputable def c805 : VerifiedNonhalting4 := ⟨c805M,
  GhostNGram.check_neverHalts c805M c805S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c805t_closed)⟩
noncomputable def c806M : Machine 4 := unpackMachine4 8142245457
noncomputable def c806t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303cc0ec00c0f100c003c30c7c02
noncomputable def c806S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c806t⟩
theorem c806t_closed : every (GhostNGram.checkLocal c806M c806S 1) c806t.values = true := by
  decide +kernel
noncomputable def c806 : VerifiedNonhalting4 := ⟨c806M,
  GhostNGram.check_neverHalts c806M c806S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c806t_closed)⟩
noncomputable def c807M : Machine 4 := unpackMachine4 8142245477
noncomputable def c807t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303cc0ec00c00f03c4c0200c003c30c7c02
noncomputable def c807S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c807t⟩
theorem c807t_closed : every (GhostNGram.checkLocal c807M c807S 1) c807t.values = true := by
  decide +kernel
noncomputable def c807 : VerifiedNonhalting4 := ⟨c807M,
  GhostNGram.check_neverHalts c807M c807S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c807t_closed)⟩
noncomputable def c808M : Machine 4 := unpackMachine4 8142245557
noncomputable def c808t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303cc0ec00c0f100c003c30c7c02
noncomputable def c808S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c808t⟩
theorem c808t_closed : every (GhostNGram.checkLocal c808M c808S 1) c808t.values = true := by
  decide +kernel
noncomputable def c808 : VerifiedNonhalting4 := ⟨c808M,
  GhostNGram.check_neverHalts c808M c808S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c808t_closed)⟩
noncomputable def c809M : Machine 4 := unpackMachine4 8142245577
noncomputable def c809tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc08c02f008f0230c4f3100c003c00c40f1
noncomputable def c809tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c3f0c3003cc0fc00c303f308c0e3c3b303
noncomputable def c809t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c809tl c809tr
noncomputable def c809S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c809t⟩
theorem c809tl_closed : every (GhostNGram.checkLocal c809M c809S 1) c809tl.values = true := by
  decide +kernel
theorem c809tr_closed : every (GhostNGram.checkLocal c809M c809S 1) c809tr.values = true := by
  decide +kernel
theorem c809t_closed : every (GhostNGram.checkLocal c809M c809S 1) c809t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c809tl c809tr (by decide +kernel) c809tl_closed c809tr_closed
noncomputable def c809 : VerifiedNonhalting4 := ⟨c809M,
  GhostNGram.check_neverHalts c809M c809S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c809t_closed)⟩
noncomputable def c810M : Machine 4 := unpackMachine4 8142245597
noncomputable def c810tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcc203c7c02fc0833100c003c30c4f31
noncomputable def c810tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf0fc30cc0f0c3f3033038f0ec00c0c3
noncomputable def c810t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15554) c810tl c810tr
noncomputable def c810S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c810t⟩
theorem c810tl_closed : every (GhostNGram.checkLocal c810M c810S 1) c810tl.values = true := by
  decide +kernel
theorem c810tr_closed : every (GhostNGram.checkLocal c810M c810S 1) c810tr.values = true := by
  decide +kernel
theorem c810t_closed : every (GhostNGram.checkLocal c810M c810S 1) c810t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15554) c810tl c810tr (by decide +kernel) c810tl_closed c810tr_closed
noncomputable def c810 : VerifiedNonhalting4 := ⟨c810M,
  GhostNGram.check_neverHalts c810M c810S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c810t_closed)⟩
noncomputable def c811M : Machine 4 := unpackMachine4 9422293217
noncomputable def c811t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303cc0ec00c00d00c0c3103c7c02
noncomputable def c811S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c811t⟩
theorem c811t_closed : every (GhostNGram.checkLocal c811M c811S 1) c811t.values = true := by
  decide +kernel
noncomputable def c811 : VerifiedNonhalting4 := ⟨c811M,
  GhostNGram.check_neverHalts c811M c811S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c811t_closed)⟩
noncomputable def c812M : Machine 4 := unpackMachine4 9422373217
noncomputable def c812t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc03cc0f3038ccec00c3f100f4c3100c00f003c7c02
noncomputable def c812S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c812t⟩
theorem c812t_closed : every (GhostNGram.checkLocal c812M c812S 1) c812t.values = true := by
  decide +kernel
noncomputable def c812 : VerifiedNonhalting4 := ⟨c812M,
  GhostNGram.check_neverHalts c812M c812S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c812t_closed)⟩
noncomputable def c813M : Machine 4 := unpackMachine4 10702245217
noncomputable def c813t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf303c0030038c0ec00c0023008c3100c003103c7c02
noncomputable def c813S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c813t⟩
theorem c813t_closed : every (GhostNGram.checkLocal c813M c813S 1) c813t.values = true := by
  decide +kernel
noncomputable def c813 : VerifiedNonhalting4 := ⟨c813M,
  GhostNGram.check_neverHalts c813M c813S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c813t_closed)⟩
noncomputable def c814M : Machine 4 := unpackMachine4 11982245217
noncomputable def c814t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf303cc0e000f00303c4c0200c003130c7c02
noncomputable def c814S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c814t⟩
theorem c814t_closed : every (GhostNGram.checkLocal c814M c814S 1) c814t.values = true := by
  decide +kernel
noncomputable def c814 : VerifiedNonhalting4 := ⟨c814M,
  GhostNGram.check_neverHalts c814M c814S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c814t_closed)⟩
noncomputable def c815M : Machine 4 := unpackMachine4 20942245237
noncomputable def c815t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3ff008c0ec00cc3100c000c03300f1
noncomputable def c815S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c815t⟩
theorem c815t_closed : every (GhostNGram.checkLocal c815M c815S 1) c815t.values = true := by
  decide +kernel
noncomputable def c815 : VerifiedNonhalting4 := ⟨c815M,
  GhostNGram.check_neverHalts c815M c815S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c815t_closed)⟩
noncomputable def c816M : Machine 4 := unpackMachine4 20942245337
noncomputable def c816t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3cff0c330ff0033038f0ecc0ff0203c7c0230c40300cc00cc3cc7cc2
noncomputable def c816S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c816t⟩
theorem c816t_closed : every (GhostNGram.checkLocal c816M c816S 1) c816t.values = true := by
  decide +kernel
noncomputable def c816 : VerifiedNonhalting4 := ⟨c816M,
  GhostNGram.check_neverHalts c816M c816S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c816t_closed)⟩
noncomputable def c817M : Machine 4 := unpackMachine4 20942245477
noncomputable def c817t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fcc0ec00c0f100c00fc30c7c02
noncomputable def c817S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c817t⟩
theorem c817t_closed : every (GhostNGram.checkLocal c817M c817S 1) c817t.values = true := by
  decide +kernel
noncomputable def c817 : VerifiedNonhalting4 := ⟨c817M,
  GhostNGram.check_neverHalts c817M c817S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c817t_closed)⟩
noncomputable def c818M : Machine 4 := unpackMachine4 20942245497
noncomputable def c818t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fcc0ec00c0f100c00fc30c7c02
noncomputable def c818S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c818t⟩
theorem c818t_closed : every (GhostNGram.checkLocal c818M c818S 1) c818t.values = true := by
  decide +kernel
noncomputable def c818 : VerifiedNonhalting4 := ⟨c818M,
  GhostNGram.check_neverHalts c818M c818S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c818t_closed)⟩
noncomputable def c819M : Machine 4 := unpackMachine4 22222293217
noncomputable def c819t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3cff0c330ff0033038f0ecc0ff020337c023cc40300cc0c3103c7cc2
noncomputable def c819S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c819t⟩
theorem c819t_closed : every (GhostNGram.checkLocal c819M c819S 1) c819t.values = true := by
  decide +kernel
noncomputable def c819 : VerifiedNonhalting4 := ⟨c819M,
  GhostNGram.check_neverHalts c819M c819S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c819t_closed)⟩
noncomputable def c820M : Machine 4 := unpackMachine4 23502245217
noncomputable def c820tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc2f30bc023c0bf023cc40f100c003130c4c02
noncomputable def c820tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cfc03f30fc33f0c0f3033c380cec00f0c3
noncomputable def c820t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c820tl c820tr
noncomputable def c820S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c820t⟩
theorem c820tl_closed : every (GhostNGram.checkLocal c820M c820S 1) c820tl.values = true := by
  decide +kernel
theorem c820tr_closed : every (GhostNGram.checkLocal c820M c820S 1) c820tr.values = true := by
  decide +kernel
theorem c820t_closed : every (GhostNGram.checkLocal c820M c820S 1) c820t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c820tl c820tr (by decide +kernel) c820tl_closed c820tr_closed
noncomputable def c820 : VerifiedNonhalting4 := ⟨c820M,
  GhostNGram.check_neverHalts c820M c820S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c820t_closed)⟩
noncomputable def c821M : Machine 4 := unpackMachine4 24782245217
noncomputable def c821tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfc2ff0bf02330bcc23cc40f100c0c310cc7c02
noncomputable def c821tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3f03ff3c330fc33f030f0c33c3b003cc0c3c3
noncomputable def c821t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c821tl c821tr
noncomputable def c821S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c821t⟩
theorem c821tl_closed : every (GhostNGram.checkLocal c821M c821S 1) c821tl.values = true := by
  decide +kernel
theorem c821tr_closed : every (GhostNGram.checkLocal c821M c821S 1) c821tr.values = true := by
  decide +kernel
theorem c821t_closed : every (GhostNGram.checkLocal c821M c821S 1) c821t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c821tl c821tr (by decide +kernel) c821tl_closed c821tr_closed
noncomputable def c821 : VerifiedNonhalting4 := ⟨c821M,
  GhostNGram.check_neverHalts c821M c821S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c821t_closed)⟩
noncomputable def c822M : Machine 4 := unpackMachine4 20942597217
noncomputable def c822tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccdf3340f130c7c310fc43f03fc0cf000c3c30f3c3ff0
noncomputable def c822tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfff3ffc0fc0ffc3fccce3f3bc323f37fcd303b003
noncomputable def c822t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c822tl c822tr
noncomputable def c822S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c822t⟩
theorem c822tl_closed : every (GhostNGram.checkLocal c822M c822S 1) c822tl.values = true := by
  decide +kernel
theorem c822tr_closed : every (GhostNGram.checkLocal c822M c822S 1) c822tr.values = true := by
  decide +kernel
theorem c822t_closed : every (GhostNGram.checkLocal c822M c822S 1) c822t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c822tl c822tr (by decide +kernel) c822tl_closed c822tr_closed
noncomputable def c822 : VerifiedNonhalting4 := ⟨c822M,
  GhostNGram.check_neverHalts c822M c822S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c822t_closed)⟩
noncomputable def c823M : Machine 4 := unpackMachine4 462613257
noncomputable def c823t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3003f0c8c0e33340f1c3c7ccd30c4f0cfc3030c00c3c30cc33c31
noncomputable def c823S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c823t⟩
theorem c823t_closed : every (GhostNGram.checkLocal c823M c823S 1) c823t.values = true := by
  decide +kernel
noncomputable def c823 : VerifiedNonhalting4 := ⟨c823M,
  GhostNGram.check_neverHalts c823M c823S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c823t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part170
