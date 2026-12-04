import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part091
noncomputable def c655M : Machine 4 := unpackMachine4 446864637
noncomputable def c655t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0c3f20ff83fd03f4cfd3ff433c3fc003c3cc003030c033033c00c1
noncomputable def c655S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c655t⟩
theorem c655t_closed : every (GhostNGram.checkLocal c655M c655S 1) c655t.values = true := by
  decide +kernel
noncomputable def c655 : VerifiedNonhalting4 := ⟨c655M,
  GhostNGram.check_neverHalts c655M c655S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c655t_closed)⟩
noncomputable def c656M : Machine 4 := unpackMachine4 1295024637
noncomputable def c656t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf33b00fffcb3f23fc8ccec3f70c103f403c00c0c3003043f2
noncomputable def c656S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c656t⟩
theorem c656t_closed : every (GhostNGram.checkLocal c656M c656S 1) c656t.values = true := by
  decide +kernel
noncomputable def c656 : VerifiedNonhalting4 := ⟨c656M,
  GhostNGram.check_neverHalts c656M c656S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c656t_closed)⟩
noncomputable def c657M : Machine 4 := unpackMachine4 2575024637
noncomputable def c657t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x300f333bcce3fc83f2cfcbff203f40c1c30403c00c0c3000070fd
noncomputable def c657S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c657t⟩
theorem c657t_closed : every (GhostNGram.checkLocal c657M c657S 1) c657t.values = true := by
  decide +kernel
noncomputable def c657 : VerifiedNonhalting4 := ⟨c657M,
  GhostNGram.check_neverHalts c657M c657S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c657t_closed)⟩
noncomputable def c658M : Machine 4 := unpackMachine4 3855024637
noncomputable def c658tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc80fdc3f40c100c0c3000f30c1
noncomputable def c658tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc03cccef338ff2f0c83f2cfcbff2
noncomputable def c658t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c658tl c658tr
noncomputable def c658S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c658t⟩
theorem c658tl_closed : every (GhostNGram.checkLocal c658M c658S 1) c658tl.values = true := by
  decide +kernel
theorem c658tr_closed : every (GhostNGram.checkLocal c658M c658S 1) c658tr.values = true := by
  decide +kernel
theorem c658t_closed : every (GhostNGram.checkLocal c658M c658S 1) c658t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c658tl c658tr (by decide +kernel) c658tl_closed c658tr_closed
noncomputable def c658 : VerifiedNonhalting4 := ⟨c658M,
  GhostNGram.check_neverHalts c658M c658S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c658t_closed)⟩
noncomputable def c659M : Machine 4 := unpackMachine4 7695024637
noncomputable def c659t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc03c3f233380c100c0c3000f00fd
noncomputable def c659S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c659t⟩
theorem c659t_closed : every (GhostNGram.checkLocal c659M c659S 1) c659t.values = true := by
  decide +kernel
noncomputable def c659 : VerifiedNonhalting4 := ⟨c659M,
  GhostNGram.check_neverHalts c659M c659S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c659t_closed)⟩
noncomputable def c660M : Machine 4 := unpackMachine4 8975024637
noncomputable def c660tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3307c0103070c100f303c00c303030c0c01
noncomputable def c660tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300fffc8ccef33b3f203f70fd0fc8ff2
noncomputable def c660t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15553) c660tl c660tr
noncomputable def c660S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c660t⟩
theorem c660tl_closed : every (GhostNGram.checkLocal c660M c660S 1) c660tl.values = true := by
  decide +kernel
theorem c660tr_closed : every (GhostNGram.checkLocal c660M c660S 1) c660tr.values = true := by
  decide +kernel
theorem c660t_closed : every (GhostNGram.checkLocal c660M c660S 1) c660t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15553) c660tl c660tr (by decide +kernel) c660tl_closed c660tr_closed
noncomputable def c660 : VerifiedNonhalting4 := ⟨c660M,
  GhostNGram.check_neverHalts c660M c660S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c660t_closed)⟩
noncomputable def c661M : Machine 4 := unpackMachine4 10255024637
noncomputable def c661t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc03fc320fc8cce03040fd00c0c3000f0c32
noncomputable def c661S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c661t⟩
theorem c661t_closed : every (GhostNGram.checkLocal c661M c661S 1) c661t.values = true := by
  decide +kernel
noncomputable def c661 : VerifiedNonhalting4 := ⟨c661M,
  GhostNGram.check_neverHalts c661M c661S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c661t_closed)⟩
noncomputable def c662M : Machine 4 := unpackMachine4 14095024637
noncomputable def c662t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf33b03fffcb3f23fc8ccec3f70c103f403c00c0c3003043f2
noncomputable def c662S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c662t⟩
theorem c662t_closed : every (GhostNGram.checkLocal c662M c662S 1) c662t.values = true := by
  decide +kernel
noncomputable def c662 : VerifiedNonhalting4 := ⟨c662M,
  GhostNGram.check_neverHalts c662M c662S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c662t_closed)⟩
noncomputable def c663M : Machine 4 := unpackMachine4 15375024637
noncomputable def c663tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcc130040c1c30403c00c303030c303c
noncomputable def c663tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303fffc8ccef33b3f203f70fd0fc8ff2
noncomputable def c663t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15553) c663tl c663tr
noncomputable def c663S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c663t⟩
theorem c663tl_closed : every (GhostNGram.checkLocal c663M c663S 1) c663tl.values = true := by
  decide +kernel
theorem c663tr_closed : every (GhostNGram.checkLocal c663M c663S 1) c663tr.values = true := by
  decide +kernel
theorem c663t_closed : every (GhostNGram.checkLocal c663M c663S 1) c663t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15553) c663tl c663tr (by decide +kernel) c663tl_closed c663tr_closed
noncomputable def c663 : VerifiedNonhalting4 := ⟨c663M,
  GhostNGram.check_neverHalts c663M c663S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c663t_closed)⟩
noncomputable def c664M : Machine 4 := unpackMachine4 16655024637
noncomputable def c664t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0fcccef338ff20fcb3f2ffc8c3203f70fd030403030c003cc307c32
noncomputable def c664S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c664t⟩
theorem c664t_closed : every (GhostNGram.checkLocal c664M c664S 1) c664t.values = true := by
  decide +kernel
noncomputable def c664 : VerifiedNonhalting4 := ⟨c664M,
  GhostNGram.check_neverHalts c664M c664S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c664t_closed)⟩
noncomputable def c665M : Machine 4 := unpackMachine4 20495024637
noncomputable def c665t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc3ff3ff3f383f2333b03f03f403c0304cf000c0c303fc03fd
noncomputable def c665S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c665t⟩
theorem c665t_closed : every (GhostNGram.checkLocal c665M c665S 1) c665t.values = true := by
  decide +kernel
noncomputable def c665 : VerifiedNonhalting4 := ⟨c665M,
  GhostNGram.check_neverHalts c665M c665S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c665t_closed)⟩
noncomputable def c666M : Machine 4 := unpackMachine4 21775024637
noncomputable def c666tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3070c1330703c00c0c3000f00c1
noncomputable def c666tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0fcccef338ff2c3f43f2cfcbff2
noncomputable def c666t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c666tl c666tr
noncomputable def c666S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c666t⟩
theorem c666tl_closed : every (GhostNGram.checkLocal c666M c666S 1) c666tl.values = true := by
  decide +kernel
theorem c666tr_closed : every (GhostNGram.checkLocal c666M c666S 1) c666tr.values = true := by
  decide +kernel
theorem c666t_closed : every (GhostNGram.checkLocal c666M c666S 1) c666t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c666tl c666tr (by decide +kernel) c666tl_closed c666tr_closed
noncomputable def c666 : VerifiedNonhalting4 := ⟨c666M,
  GhostNGram.check_neverHalts c666M c666S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c666t_closed)⟩
noncomputable def c667M : Machine 4 := unpackMachine4 2591024637
noncomputable def c667t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3c3f233380c100c0c3000f00fd
noncomputable def c667S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c667t⟩
theorem c667t_closed : every (GhostNGram.checkLocal c667M c667S 1) c667t.values = true := by
  decide +kernel
noncomputable def c667 : VerifiedNonhalting4 := ⟨c667M,
  GhostNGram.check_neverHalts c667M c667S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c667t_closed)⟩
noncomputable def c668M : Machine 4 := unpackMachine4 7711024637
noncomputable def c668t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f3830f0fc80fd0ff4cce0cf0ff000f0f3000c0c3033c00c1
noncomputable def c668S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c668t⟩
theorem c668t_closed : every (GhostNGram.checkLocal c668M c668S 1) c668t.values = true := by
  decide +kernel
noncomputable def c668 : VerifiedNonhalting4 := ⟨c668M,
  GhostNGram.check_neverHalts c668M c668S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c668t_closed)⟩
noncomputable def c669M : Machine 4 := unpackMachine4 8991024637
noncomputable def c669t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3ccce3f383fd03040fd0fc833c3fc003c3cc003030c033033c0001
noncomputable def c669S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c669t⟩
theorem c669t_closed : every (GhostNGram.checkLocal c669M c669S 1) c669t.values = true := by
  decide +kernel
noncomputable def c669 : VerifiedNonhalting4 := ⟨c669M,
  GhostNGram.check_neverHalts c669M c669S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c669t_closed)⟩
noncomputable def c670M : Machine 4 := unpackMachine4 10271024637
noncomputable def c670tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x14950e08f9b800050ecdce0000e0af9b800038200003850e0800200036a539ce0000e08002000048c0000000060004480001800000000c806e738000382
noncomputable def c670tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x70a3f01f2002a97c003aa92cd2000e05525980002a92a1f01f20552f28f9b800acd2cdf20002ea8007800383601f2000ef080038070cd2
noncomputable def c670t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 448402) c670tl c670tr
noncomputable def c670S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0xaa2a9200e000280018000), (unpackWindows 10 3 5 0x337c80f9be6e7cdf373dce739ce001c0020000), c670t⟩
theorem c670tl_closed : every (GhostNGram.checkLocal c670M c670S 2) c670tl.values = true := by
  decide +kernel
theorem c670tr_closed : every (GhostNGram.checkLocal c670M c670S 2) c670tr.values = true := by
  decide +kernel
theorem c670t_closed : every (GhostNGram.checkLocal c670M c670S 2) c670t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 448402) c670tl c670tr (by decide +kernel) c670tl_closed c670tr_closed
noncomputable def c670 : VerifiedNonhalting4 := ⟨c670M,
  GhostNGram.check_neverHalts c670M c670S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c670t_closed)⟩
noncomputable def c671M : Machine 4 := unpackMachine4 15391024637
noncomputable def c671tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3f4cc1f3040fdc0f00c100c0c3000f30c1
noncomputable def c671tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3f0cff33f3cfcccecfc8ff2ffcbcce
noncomputable def c671t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c671tl c671tr
noncomputable def c671S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c671t⟩
theorem c671tl_closed : every (GhostNGram.checkLocal c671M c671S 1) c671tl.values = true := by
  decide +kernel
theorem c671tr_closed : every (GhostNGram.checkLocal c671M c671S 1) c671tr.values = true := by
  decide +kernel
theorem c671t_closed : every (GhostNGram.checkLocal c671M c671S 1) c671t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c671tl c671tr (by decide +kernel) c671tl_closed c671tr_closed
noncomputable def c671 : VerifiedNonhalting4 := ⟨c671M,
  GhostNGram.check_neverHalts c671M c671S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c671t_closed)⟩
noncomputable def c672M : Machine 4 := unpackMachine4 21791024637
noncomputable def c672t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f3833f0fc80fd0ff4cce0cf0ff000f0f3000c0c3033c00c1
noncomputable def c672S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c672t⟩
theorem c672t_closed : every (GhostNGram.checkLocal c672M c672S 1) c672t.values = true := by
  decide +kernel
noncomputable def c672 : VerifiedNonhalting4 := ⟨c672M,
  GhostNGram.check_neverHalts c672M c672S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c672t_closed)⟩
noncomputable def c673M : Machine 4 := unpackMachine4 1327024637
noncomputable def c673tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cc103070c1330403c00c303030c303c
noncomputable def c673tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03ccfef3f8ff2c3f43f2cfcbff2
noncomputable def c673t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c673tl c673tr
noncomputable def c673S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c673t⟩
theorem c673tl_closed : every (GhostNGram.checkLocal c673M c673S 1) c673tl.values = true := by
  decide +kernel
theorem c673tr_closed : every (GhostNGram.checkLocal c673M c673S 1) c673tr.values = true := by
  decide +kernel
theorem c673t_closed : every (GhostNGram.checkLocal c673M c673S 1) c673t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c673tl c673tr (by decide +kernel) c673tl_closed c673tr_closed
noncomputable def c673 : VerifiedNonhalting4 := ⟨c673M,
  GhostNGram.check_neverHalts c673M c673S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c673t_closed)⟩
noncomputable def c674M : Machine 4 := unpackMachine4 2607024637
noncomputable def c674t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c0f33fbcfe3fc83f2cfcbff203f40c1c30403c00c0c30c0070fd
noncomputable def c674S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c674t⟩
theorem c674t_closed : every (GhostNGram.checkLocal c674M c674S 1) c674t.values = true := by
  decide +kernel
noncomputable def c674 : VerifiedNonhalting4 := ⟨c674M,
  GhostNGram.check_neverHalts c674M c674S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c674t_closed)⟩
noncomputable def c675M : Machine 4 := unpackMachine4 3887024637
noncomputable def c675tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0c80fdc3f40c100c0c3000f30c1
noncomputable def c675tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03ccfef3f8ff2f0c83f2cfcbff2
noncomputable def c675t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c675tl c675tr
noncomputable def c675S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c675t⟩
theorem c675tl_closed : every (GhostNGram.checkLocal c675M c675S 1) c675tl.values = true := by
  decide +kernel
theorem c675tr_closed : every (GhostNGram.checkLocal c675M c675S 1) c675tr.values = true := by
  decide +kernel
theorem c675t_closed : every (GhostNGram.checkLocal c675M c675S 1) c675t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c675tl c675tr (by decide +kernel) c675tl_closed c675tr_closed
noncomputable def c675 : VerifiedNonhalting4 := ⟨c675M,
  GhostNGram.check_neverHalts c675M c675S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c675t_closed)⟩
noncomputable def c676M : Machine 4 := unpackMachine4 7727024637
noncomputable def c676tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cf00c100f0c3c0cf3cf03fc3c3000c0c3033c3ff0
noncomputable def c676tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f3ffcff03cccff33ccfe0ff8ffd33f43fd0fc8ffe
noncomputable def c676t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c676tl c676tr
noncomputable def c676S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c676t⟩
theorem c676tl_closed : every (GhostNGram.checkLocal c676M c676S 1) c676tl.values = true := by
  decide +kernel
theorem c676tr_closed : every (GhostNGram.checkLocal c676M c676S 1) c676tr.values = true := by
  decide +kernel
theorem c676t_closed : every (GhostNGram.checkLocal c676M c676S 1) c676t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c676tl c676tr (by decide +kernel) c676tl_closed c676tr_closed
noncomputable def c676 : VerifiedNonhalting4 := ⟨c676M,
  GhostNGram.check_neverHalts c676M c676S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c676t_closed)⟩
noncomputable def c677M : Machine 4 := unpackMachine4 14127024637
noncomputable def c677tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33f40c103f403c00c0c30f0c3c3c
noncomputable def c677tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ffc3f33fcffe0fc8cfe0ffbffe
noncomputable def c677t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c677tl c677tr
noncomputable def c677S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c677t⟩
theorem c677tl_closed : every (GhostNGram.checkLocal c677M c677S 1) c677tl.values = true := by
  decide +kernel
theorem c677tr_closed : every (GhostNGram.checkLocal c677M c677S 1) c677tr.values = true := by
  decide +kernel
theorem c677t_closed : every (GhostNGram.checkLocal c677M c677S 1) c677t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c677tl c677tr (by decide +kernel) c677tl_closed c677tr_closed
noncomputable def c677 : VerifiedNonhalting4 := ⟨c677M,
  GhostNGram.check_neverHalts c677M c677S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c677t_closed)⟩
noncomputable def c678M : Machine 4 := unpackMachine4 15407024637
noncomputable def c678tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcc1f0040c1c30403c00c303030c303c
noncomputable def c678tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3fffc8cfef3fb3f203f70fd0fc8ff2
noncomputable def c678t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15553) c678tl c678tr
noncomputable def c678S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c678t⟩
theorem c678tl_closed : every (GhostNGram.checkLocal c678M c678S 1) c678tl.values = true := by
  decide +kernel
theorem c678tr_closed : every (GhostNGram.checkLocal c678M c678S 1) c678tr.values = true := by
  decide +kernel
theorem c678t_closed : every (GhostNGram.checkLocal c678M c678S 1) c678t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15553) c678tl c678tr (by decide +kernel) c678tl_closed c678tr_closed
noncomputable def c678 : VerifiedNonhalting4 := ⟨c678M,
  GhostNGram.check_neverHalts c678M c678S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c678t_closed)⟩
noncomputable def c679M : Machine 4 := unpackMachine4 16687024637
noncomputable def c679t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3ff0c83f233f80c100c0c3000f00fd
noncomputable def c679S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c679t⟩
theorem c679t_closed : every (GhostNGram.checkLocal c679M c679S 1) c679t.values = true := by
  decide +kernel
noncomputable def c679 : VerifiedNonhalting4 := ⟨c679M,
  GhostNGram.check_neverHalts c679M c679S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c679t_closed)⟩
noncomputable def c680M : Machine 4 := unpackMachine4 20527024637
noncomputable def c680tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffc0307cfc0ff0ffc00f3c3c00c0c30f0c0cfc
noncomputable def c680tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3ffffef0fccff33f83fe33f7cfd0fc8ffe
noncomputable def c680t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c680tl c680tr
noncomputable def c680S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c680t⟩
theorem c680tl_closed : every (GhostNGram.checkLocal c680M c680S 1) c680tl.values = true := by
  decide +kernel
theorem c680tr_closed : every (GhostNGram.checkLocal c680M c680S 1) c680tr.values = true := by
  decide +kernel
theorem c680t_closed : every (GhostNGram.checkLocal c680M c680S 1) c680t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c680tl c680tr (by decide +kernel) c680tl_closed c680tr_closed
noncomputable def c680 : VerifiedNonhalting4 := ⟨c680M,
  GhostNGram.check_neverHalts c680M c680S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c680t_closed)⟩
noncomputable def c681M : Machine 4 := unpackMachine4 21807024637
noncomputable def c681tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ff4cfd0ff40c100c0c3000f00fd
noncomputable def c681tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffffcff3fffc3f33f83fe3ff8cff
noncomputable def c681t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c681tl c681tr
noncomputable def c681S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c681t⟩
theorem c681tl_closed : every (GhostNGram.checkLocal c681M c681S 1) c681tl.values = true := by
  decide +kernel
theorem c681tr_closed : every (GhostNGram.checkLocal c681M c681S 1) c681tr.values = true := by
  decide +kernel
theorem c681t_closed : every (GhostNGram.checkLocal c681M c681S 1) c681t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c681tl c681tr (by decide +kernel) c681tl_closed c681tr_closed
noncomputable def c681 : VerifiedNonhalting4 := ⟨c681M,
  GhostNGram.check_neverHalts c681M c681S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c681t_closed)⟩
noncomputable def c682M : Machine 4 := unpackMachine4 23087024637
noncomputable def c682t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0fc3f233f80c100c0c3000f00fd
noncomputable def c682S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c682t⟩
theorem c682t_closed : every (GhostNGram.checkLocal c682M c682S 1) c682t.values = true := by
  decide +kernel
noncomputable def c682 : VerifiedNonhalting4 := ⟨c682M,
  GhostNGram.check_neverHalts c682M c682S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c682t_closed)⟩
noncomputable def c683M : Machine 4 := unpackMachine4 7743024637
noncomputable def c683t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cf33f8ffe0ff40c103f43f200f0cf03fc033000c0c303cc033c
noncomputable def c683S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c683t⟩
theorem c683t_closed : every (GhostNGram.checkLocal c683M c683S 1) c683t.values = true := by
  decide +kernel
noncomputable def c683 : VerifiedNonhalting4 := ⟨c683M,
  GhostNGram.check_neverHalts c683M c683S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c683t_closed)⟩
noncomputable def c684M : Machine 4 := unpackMachine4 14143024637
noncomputable def c684tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f3fc0030433fc3c3f3f0fc3cff0f03cfc0f3f030000c03030000f030fc
noncomputable def c684tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3ffffffff00ffc0fff0fffc33fe3cff803f23c3f7f0fd0c3fbf3fe
noncomputable def c684t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 253) c684tl c684tr
noncomputable def c684S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c684t⟩
theorem c684tl_closed : every (GhostNGram.checkLocal c684M c684S 2) c684tl.values = true := by
  decide +kernel
theorem c684tr_closed : every (GhostNGram.checkLocal c684M c684S 2) c684tr.values = true := by
  decide +kernel
theorem c684t_closed : every (GhostNGram.checkLocal c684M c684S 2) c684t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 253) c684tl c684tr (by decide +kernel) c684tl_closed c684tr_closed
noncomputable def c684 : VerifiedNonhalting4 := ⟨c684M,
  GhostNGram.check_neverHalts c684M c684S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c684t_closed)⟩
noncomputable def c685M : Machine 4 := unpackMachine4 20543024637
noncomputable def c685tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfff3f3fc03ff033fcfc3f003fc3cff030fc3c0f3f03c03fc000300c0c3f030000f0f0fc
noncomputable def c685tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xffffc3fff3fffc03ff3cffbf3fe03ffc30fefc3f403f2003f7fffc003040fc13c3f433fe
noncomputable def c685t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65532) c685tl c685tr
noncomputable def c685S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0xfcf0c0), c685t⟩
theorem c685tl_closed : every (GhostNGram.checkLocal c685M c685S 2) c685tl.values = true := by
  decide +kernel
theorem c685tr_closed : every (GhostNGram.checkLocal c685M c685S 2) c685tr.values = true := by
  decide +kernel
theorem c685t_closed : every (GhostNGram.checkLocal c685M c685S 2) c685t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65532) c685tl c685tr (by decide +kernel) c685tl_closed c685tr_closed
noncomputable def c685 : VerifiedNonhalting4 := ⟨c685M,
  GhostNGram.check_neverHalts c685M c685S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c685t_closed)⟩
noncomputable def c686M : Machine 4 := unpackMachine4 21823024637
noncomputable def c686tlll : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 10 0x3b79000039a49ef330000038ccef330000038c013790000038c26f2700000180000040000038c00000000001800008700000180de6670000018076f330000038c
noncomputable def c686tllr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 9 0xde67b00069cacccf796a56d9a4de7796a56d9a4001db00069cacde7791a56d9a4de779000039a403b791a56d9a4ccf791a56d9a403b796a56d9a4
noncomputable def c686tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 3605818318535076) c686tlll c686tllr
noncomputable def c686tlrl : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 10 0x76f335b52bdb4cef3300d2bdb40137900d2bdb40000e5b52bdb40000e00d2bdb476f3300d2bdb4001db4ada9cacde67b4ada9cac26f3b4ada9cac9ef3300d2bdb4
noncomputable def c686tlrr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 9 0xeb72010000400075ddc000044adb5ddc00000000032010009b1a56dcd4cef335b52bdb4013795b52bdb40009b00003cd40009b6a56dcd4
noncomputable def c686tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 2796278644915636) c686tlrl c686tlrr
noncomputable def c686tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 685249147608236) c686tll c686tlr
noncomputable def c686trll : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 10 0x9ef331a56d4ed013790000349d0000e1a56d4ed76f331a56d4ed76f330000349d9ef330000349d000001a56d711000006a56d711000040000349dcef330000349d
noncomputable def c686trlr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 9 0x111a56daa6013796a56d4ed00000000698920001100003aa69ef336a56d4ed013791a56d4ed0000e6a56d4ed76f336a56d4edcef336a56d4ed
noncomputable def c686trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 3640702484796653) c686trll c686trlr
noncomputable def c686trrl : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 9 0x9b4ada95e6ccf794ada95cede7794ada95ce0009b000695e6de779000695ce000004ada98ba03b79000695ceccf79000695ce03b794ada95ce
noncomputable def c686trrr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 9 0x45b52b6efde67b5b52b6e726f3b5b52b6e70000400d2b6ef26f3b00d2b6e7000004adb5bc7001db00d2b6e7de67b00d2b6e7001db5b52b6e7
noncomputable def c686trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 482247) c686trrl c686trrr
noncomputable def c686tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 74798520998) c686trl c686trr
noncomputable def c686t : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 1533768193) c686tl c686tr
noncomputable def c686S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 4 5 0x4adb5000756a56d1a56d5b52b00d2b4ada9000690000300000), (unpackWindows 14 4 5 0x26f3bde67b001db0009bde779ccf7903b7901379cef339ef3376f330000e0000400000), c686t⟩
theorem c686tlll_closed : every (GhostNGram.checkLocal c686M c686S 3) c686tlll.values = true := by
  decide +kernel
theorem c686tllr_closed : every (GhostNGram.checkLocal c686M c686S 3) c686tllr.values = true := by
  decide +kernel
theorem c686tll_closed : every (GhostNGram.checkLocal c686M c686S 3) c686tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 3605818318535076) c686tlll c686tllr (by decide +kernel) c686tlll_closed c686tllr_closed
theorem c686tlrl_closed : every (GhostNGram.checkLocal c686M c686S 3) c686tlrl.values = true := by
  decide +kernel
theorem c686tlrr_closed : every (GhostNGram.checkLocal c686M c686S 3) c686tlrr.values = true := by
  decide +kernel
theorem c686tlr_closed : every (GhostNGram.checkLocal c686M c686S 3) c686tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 2796278644915636) c686tlrl c686tlrr (by decide +kernel) c686tlrl_closed c686tlrr_closed
theorem c686tl_closed : every (GhostNGram.checkLocal c686M c686S 3) c686tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 685249147608236) c686tll c686tlr (by decide +kernel) c686tll_closed c686tlr_closed
theorem c686trll_closed : every (GhostNGram.checkLocal c686M c686S 3) c686trll.values = true := by
  decide +kernel
theorem c686trlr_closed : every (GhostNGram.checkLocal c686M c686S 3) c686trlr.values = true := by
  decide +kernel
theorem c686trl_closed : every (GhostNGram.checkLocal c686M c686S 3) c686trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 3640702484796653) c686trll c686trlr (by decide +kernel) c686trll_closed c686trlr_closed
theorem c686trrl_closed : every (GhostNGram.checkLocal c686M c686S 3) c686trrl.values = true := by
  decide +kernel
theorem c686trrr_closed : every (GhostNGram.checkLocal c686M c686S 3) c686trrr.values = true := by
  decide +kernel
theorem c686trr_closed : every (GhostNGram.checkLocal c686M c686S 3) c686trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 482247) c686trrl c686trrr (by decide +kernel) c686trrl_closed c686trrr_closed
theorem c686tr_closed : every (GhostNGram.checkLocal c686M c686S 3) c686tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 74798520998) c686trl c686trr (by decide +kernel) c686trl_closed c686trr_closed
theorem c686t_closed : every (GhostNGram.checkLocal c686M c686S 3) c686t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 1533768193) c686tl c686tr (by decide +kernel) c686tl_closed c686tr_closed
noncomputable def c686 : VerifiedNonhalting4 := ⟨c686M,
  GhostNGram.check_neverHalts c686M c686S 3
    (ghost_check_of_parts _ _ _ (by decide +kernel) c686t_closed)⟩
noncomputable def c687M : Machine 4 := unpackMachine4 1282384637
noncomputable def c687t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333fccf3fc83f2cfcbff203f40c1c30403c00c0c30c0f30fd
noncomputable def c687S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c687t⟩
theorem c687t_closed : every (GhostNGram.checkLocal c687M c687S 1) c687t.values = true := by
  decide +kernel
noncomputable def c687 : VerifiedNonhalting4 := ⟨c687M,
  GhostNGram.check_neverHalts c687M c687S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c687t_closed)⟩
noncomputable def c688M : Machine 4 := unpackMachine4 2562384637
noncomputable def c688tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30fdc30703d03f700100c0c3000f00c1
noncomputable def c688tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33fc0f333cff2f3c83f2cfcbff2
noncomputable def c688t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c688tl c688tr
noncomputable def c688S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c688t⟩
theorem c688tl_closed : every (GhostNGram.checkLocal c688M c688S 1) c688tl.values = true := by
  decide +kernel
theorem c688tr_closed : every (GhostNGram.checkLocal c688M c688S 1) c688tr.values = true := by
  decide +kernel
theorem c688t_closed : every (GhostNGram.checkLocal c688M c688S 1) c688t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c688tl c688tr (by decide +kernel) c688tl_closed c688tr_closed
noncomputable def c688 : VerifiedNonhalting4 := ⟨c688M,
  GhostNGram.check_neverHalts c688M c688S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c688t_closed)⟩
noncomputable def c689M : Machine 4 := unpackMachine4 3845584637
noncomputable def c689t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333fccfffcb3f23fcb00ec3f70c103f403c00c0c3003043f2
noncomputable def c689S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c689t⟩
theorem c689t_closed : every (GhostNGram.checkLocal c689M c689S 1) c689t.values = true := by
  decide +kernel
noncomputable def c689 : VerifiedNonhalting4 := ⟨c689M,
  GhostNGram.check_neverHalts c689M c689S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c689t_closed)⟩
noncomputable def c690M : Machine 4 := unpackMachine4 3848784637
noncomputable def c690t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ccfc038ccf3fc83f2cfcbff203f40c1c30403c00c0c3000070fd
noncomputable def c690S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c690t⟩
theorem c690t_closed : every (GhostNGram.checkLocal c690M c690S 1) c690t.values = true := by
  decide +kernel
noncomputable def c690 : VerifiedNonhalting4 := ⟨c690M,
  GhostNGram.check_neverHalts c690M c690S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c690t_closed)⟩
noncomputable def c691M : Machine 4 := unpackMachine4 3861584637
noncomputable def c691t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x333c3f2c0380c100c0c3000f00fd
noncomputable def c691S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c691t⟩
theorem c691t_closed : every (GhostNGram.checkLocal c691M c691S 1) c691t.values = true := by
  decide +kernel
noncomputable def c691 : VerifiedNonhalting4 := ⟨c691M,
  GhostNGram.check_neverHalts c691M c691S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c691t_closed)⟩
noncomputable def c692M : Machine 4 := unpackMachine4 3864784637
noncomputable def c692tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3307c0103070c100f303c00c303030c0c01
noncomputable def c692tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccfffcb00e333f3f203f70fd0fc8ff2
noncomputable def c692t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15553) c692tl c692tr
noncomputable def c692S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c692t⟩
theorem c692tl_closed : every (GhostNGram.checkLocal c692M c692S 1) c692tl.values = true := by
  decide +kernel
theorem c692tr_closed : every (GhostNGram.checkLocal c692M c692S 1) c692tr.values = true := by
  decide +kernel
theorem c692t_closed : every (GhostNGram.checkLocal c692M c692S 1) c692t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15553) c692tl c692tr (by decide +kernel) c692tl_closed c692tr_closed
noncomputable def c692 : VerifiedNonhalting4 := ⟨c692M,
  GhostNGram.check_neverHalts c692M c692S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c692t_closed)⟩
noncomputable def c693M : Machine 4 := unpackMachine4 3877584637
noncomputable def c693t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333fccfffcb3f23fcb03ec3f70c103f403c00c0c3003043f2
noncomputable def c693S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c693t⟩
theorem c693t_closed : every (GhostNGram.checkLocal c693M c693S 1) c693t.values = true := by
  decide +kernel
noncomputable def c693 : VerifiedNonhalting4 := ⟨c693M,
  GhostNGram.check_neverHalts c693M c693S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c693t_closed)⟩
noncomputable def c694M : Machine 4 := unpackMachine4 3880784637
noncomputable def c694tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcc130040c1c30403c00c303030c303c
noncomputable def c694tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccfffcb03e333f3f203f70fd0fc8ff2
noncomputable def c694t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15553) c694tl c694tr
noncomputable def c694S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c694t⟩
theorem c694tl_closed : every (GhostNGram.checkLocal c694M c694S 1) c694tl.values = true := by
  decide +kernel
theorem c694tr_closed : every (GhostNGram.checkLocal c694M c694S 1) c694tr.values = true := by
  decide +kernel
theorem c694t_closed : every (GhostNGram.checkLocal c694M c694S 1) c694t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15553) c694tl c694tr (by decide +kernel) c694tl_closed c694tr_closed
noncomputable def c694 : VerifiedNonhalting4 := ⟨c694M,
  GhostNGram.check_neverHalts c694M c694S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c694t_closed)⟩
noncomputable def c695M : Machine 4 := unpackMachine4 3893584637
noncomputable def c695t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333cfcfc3f83f2c0fb3fe03f403c0304cf000c0c303fc03fd
noncomputable def c695S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c695t⟩
theorem c695t_closed : every (GhostNGram.checkLocal c695M c695S 1) c695t.values = true := by
  decide +kernel
noncomputable def c695 : VerifiedNonhalting4 := ⟨c695M,
  GhostNGram.check_neverHalts c695M c695S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c695t_closed)⟩
noncomputable def c696M : Machine 4 := unpackMachine4 3896784637
noncomputable def c696tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3070c1330703c00c0c3000f00c1
noncomputable def c696tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33f03e333cff2c3f43f2cfcbff2
noncomputable def c696t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c696tl c696tr
noncomputable def c696S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c696t⟩
theorem c696tl_closed : every (GhostNGram.checkLocal c696M c696S 1) c696tl.values = true := by
  decide +kernel
theorem c696tr_closed : every (GhostNGram.checkLocal c696M c696S 1) c696tr.values = true := by
  decide +kernel
theorem c696t_closed : every (GhostNGram.checkLocal c696M c696S 1) c696t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c696tl c696tr (by decide +kernel) c696tl_closed c696tr_closed
noncomputable def c696 : VerifiedNonhalting4 := ⟨c696M,
  GhostNGram.check_neverHalts c696M c696S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c696t_closed)⟩
noncomputable def c697M : Machine 4 := unpackMachine4 5186384637
noncomputable def c697t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ccfc03cccfffcb3f23fc8003c3f70c103f403c00c0c3003043f2
noncomputable def c697S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c697t⟩
theorem c697t_closed : every (GhostNGram.checkLocal c697M c697S 1) c697t.values = true := by
  decide +kernel
noncomputable def c697 : VerifiedNonhalting4 := ⟨c697M,
  GhostNGram.check_neverHalts c697M c697S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c697t_closed)⟩
noncomputable def c698M : Machine 4 := unpackMachine4 5250384637
noncomputable def c698t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf33f00f333fff2cfc8ff2000f0fdc3040fd000403030c003c03043f2
noncomputable def c698S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c698t⟩
theorem c698t_closed : every (GhostNGram.checkLocal c698M c698S 1) c698t.values = true := by
  decide +kernel
noncomputable def c698 : VerifiedNonhalting4 := ⟨c698M,
  GhostNGram.check_neverHalts c698M c698S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c698t_closed)⟩
noncomputable def c699M : Machine 4 := unpackMachine4 5314384637
noncomputable def c699tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303203f70fd00c80c100c0c3000f30c1
noncomputable def c699tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33f00f333c003cfc8ff2ffc8c03
noncomputable def c699t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c699tl c699tr
noncomputable def c699S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c699t⟩
theorem c699tl_closed : every (GhostNGram.checkLocal c699M c699S 1) c699tl.values = true := by
  decide +kernel
theorem c699tr_closed : every (GhostNGram.checkLocal c699M c699S 1) c699tr.values = true := by
  decide +kernel
theorem c699t_closed : every (GhostNGram.checkLocal c699M c699S 1) c699t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c699tl c699tr (by decide +kernel) c699tl_closed c699tr_closed
noncomputable def c699 : VerifiedNonhalting4 := ⟨c699M,
  GhostNGram.check_neverHalts c699M c699S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c699t_closed)⟩
noncomputable def c700M : Machine 4 := unpackMachine4 5506384637
noncomputable def c700tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cc103070c1330403c00c303030c303c
noncomputable def c700tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccf000f00f333cff2c3f43f2cfcbff2
noncomputable def c700t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c700tl c700tr
noncomputable def c700S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c700t⟩
theorem c700tl_closed : every (GhostNGram.checkLocal c700M c700S 1) c700tl.values = true := by
  decide +kernel
theorem c700tr_closed : every (GhostNGram.checkLocal c700M c700S 1) c700tr.values = true := by
  decide +kernel
theorem c700t_closed : every (GhostNGram.checkLocal c700M c700S 1) c700t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c700tl c700tr (by decide +kernel) c700tl_closed c700tr_closed
noncomputable def c700 : VerifiedNonhalting4 := ⟨c700M,
  GhostNGram.check_neverHalts c700M c700S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c700t_closed)⟩
noncomputable def c701M : Machine 4 := unpackMachine4 5570384637
noncomputable def c701tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f40c1c30400100c0c3000f3001
noncomputable def c701tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33f00f333fff20fcb3f23fc8003
noncomputable def c701t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c701tl c701tr
noncomputable def c701S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c701t⟩
theorem c701tl_closed : every (GhostNGram.checkLocal c701M c701S 1) c701tl.values = true := by
  decide +kernel
theorem c701tr_closed : every (GhostNGram.checkLocal c701M c701S 1) c701tr.values = true := by
  decide +kernel
theorem c701t_closed : every (GhostNGram.checkLocal c701M c701S 1) c701t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c701tl c701tr (by decide +kernel) c701tl_closed c701tr_closed
noncomputable def c701 : VerifiedNonhalting4 := ⟨c701M,
  GhostNGram.check_neverHalts c701M c701S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c701t_closed)⟩
noncomputable def c702M : Machine 4 := unpackMachine4 5826384637
noncomputable def c702t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ccfc03cccfffcb3f23fc8033c3f70c103f403c00c0c3003043f2
noncomputable def c702S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c702t⟩
theorem c702t_closed : every (GhostNGram.checkLocal c702M c702S 1) c702t.values = true := by
  decide +kernel
noncomputable def c702 : VerifiedNonhalting4 := ⟨c702M,
  GhostNGram.check_neverHalts c702M c702S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c702t_closed)⟩
noncomputable def c703M : Machine 4 := unpackMachine4 5890384637
noncomputable def c703tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3040c1c304cc100f303c00c303030c0c01
noncomputable def c703tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccf00cf00f333cff2c3f43f2cfcbff2
noncomputable def c703t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c703tl c703tr
noncomputable def c703S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c703t⟩
theorem c703tl_closed : every (GhostNGram.checkLocal c703M c703S 1) c703tl.values = true := by
  decide +kernel
theorem c703tr_closed : every (GhostNGram.checkLocal c703M c703S 1) c703tr.values = true := by
  decide +kernel
theorem c703t_closed : every (GhostNGram.checkLocal c703M c703S 1) c703t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c703tl c703tr (by decide +kernel) c703tl_closed c703tr_closed
noncomputable def c703 : VerifiedNonhalting4 := ⟨c703M,
  GhostNGram.check_neverHalts c703M c703S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c703t_closed)⟩
noncomputable def c704M : Machine 4 := unpackMachine4 5954384637
noncomputable def c704tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3203f70fd30c80c100c0c3000f30c1
noncomputable def c704tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33f00f333c033cfc8ff2ffcbc33
noncomputable def c704t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c704tl c704tr
noncomputable def c704S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c704t⟩
theorem c704tl_closed : every (GhostNGram.checkLocal c704M c704S 1) c704tl.values = true := by
  decide +kernel
theorem c704tr_closed : every (GhostNGram.checkLocal c704M c704S 1) c704tr.values = true := by
  decide +kernel
theorem c704t_closed : every (GhostNGram.checkLocal c704M c704S 1) c704t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c704tl c704tr (by decide +kernel) c704tl_closed c704tr_closed
noncomputable def c704 : VerifiedNonhalting4 := ⟨c704M,
  GhostNGram.check_neverHalts c704M c704S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c704t_closed)⟩
noncomputable def c705M : Machine 4 := unpackMachine4 6210384637
noncomputable def c705t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ccfc03cccfffcb3f23fc8033c3f70c103f403c00c0c3003043f2
noncomputable def c705S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c705t⟩
theorem c705t_closed : every (GhostNGram.checkLocal c705M c705S 1) c705t.values = true := by
  decide +kernel
noncomputable def c705 : VerifiedNonhalting4 := ⟨c705M,
  GhostNGram.check_neverHalts c705M c705S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c705t_closed)⟩
noncomputable def c706M : Machine 4 := unpackMachine4 11586384637
noncomputable def c706t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3f3c30f333c3f203f43fd000c33c3fc003c3cc003030c033033c00c1
noncomputable def c706S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c706t⟩
theorem c706t_closed : every (GhostNGram.checkLocal c706M c706S 1) c706t.values = true := by
  decide +kernel
noncomputable def c706 : VerifiedNonhalting4 := ⟨c706M,
  GhostNGram.check_neverHalts c706M c706S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c706t_closed)⟩
noncomputable def c707M : Machine 4 := unpackMachine4 11906384637
noncomputable def c707t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfcf0c3cccf0fc80fd0ff40030cf0ff000f0f3000c0c3033c00c1
noncomputable def c707S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c707t⟩
theorem c707t_closed : every (GhostNGram.checkLocal c707M c707S 1) c707t.values = true := by
  decide +kernel
noncomputable def c707 : VerifiedNonhalting4 := ⟨c707M,
  GhostNGram.check_neverHalts c707M c707S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c707t_closed)⟩
noncomputable def c708M : Machine 4 := unpackMachine4 11970384637
noncomputable def c708tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf0ff000f0f3000c0c300cc0cf0
noncomputable def c708tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f3c30f333c3f203040fd0ff4003
noncomputable def c708t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1) c708tl c708tr
noncomputable def c708S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c708t⟩
theorem c708tl_closed : every (GhostNGram.checkLocal c708M c708S 1) c708tl.values = true := by
  decide +kernel
theorem c708tr_closed : every (GhostNGram.checkLocal c708M c708S 1) c708tr.values = true := by
  decide +kernel
theorem c708t_closed : every (GhostNGram.checkLocal c708M c708S 1) c708t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1) c708tl c708tr (by decide +kernel) c708tl_closed c708tr_closed
noncomputable def c708 : VerifiedNonhalting4 := ⟨c708M,
  GhostNGram.check_neverHalts c708M c708S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c708t_closed)⟩
noncomputable def c709M : Machine 4 := unpackMachine4 12610384637
noncomputable def c709t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfcf0c3cccf0fc80fd0ff40330cf0ff000f0f3000c0c3033c00c1
noncomputable def c709S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c709t⟩
theorem c709t_closed : every (GhostNGram.checkLocal c709M c709S 1) c709t.values = true := by
  decide +kernel
noncomputable def c709 : VerifiedNonhalting4 := ⟨c709M,
  GhostNGram.check_neverHalts c709M c709S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c709t_closed)⟩
noncomputable def c710M : Machine 4 := unpackMachine4 14111184637
noncomputable def c710tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x46a0001232699800048caa66000123235480001800000000060004480001804cd20000600002000048c
noncomputable def c710tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x9a6601ad391337ef3bcb03d5fbcef2c1337af3bcb03d52000e6b1337806bcb03d5e01af2c0f57af3bcb0
noncomputable def c710tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1319762934188) c710tlll c710tllr
noncomputable def c710tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x8000d69400bef3bcf00000000c80400b806bcf04cd39de67b0f54e7799ec002ebcef3c13348d799ecaa67bced39007aef3b4e401eabced39007a806b4e49a66bced392a99af3b4e49a67bced390f548d799ec
noncomputable def c710tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2927423304932) c710tll c710tlr
noncomputable def c710trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x4cd2bced939334806b64e3d5201ad9380006f3b38200019de77740002f3b382000001ae24807ae779dbd9a679de76f6a99e779dbdaa6635e76f6a9980035a5046a000d6966998d79dbd01ea35e76f40000d79ddd
noncomputable def c710trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0xf9de6bbc0000d7cbc7000e35e6bbc07ae76c7a79a679db1e9ea99e76c7a70022000eabea998d6c7a700019df2e7e6998d6c7a7000ebcef959334ef3b64e3d53bced938008806be56000fbcef95807a8d6c7a7
noncomputable def c710tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1053524473422) c710trl c710trr
noncomputable def c710t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2652544972197) c710tl c710tr
noncomputable def c710S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x1bced79de7791af201ac0018000), (unpackWindows 10 3 5 0x11a80f5aa6734cc0089ea94cd2001c0020000), c710t⟩
theorem c710tlll_closed : every (GhostNGram.checkLocal c710M c710S 2) c710tlll.values = true := by
  decide +kernel
theorem c710tllr_closed : every (GhostNGram.checkLocal c710M c710S 2) c710tllr.values = true := by
  decide +kernel
theorem c710tll_closed : every (GhostNGram.checkLocal c710M c710S 2) c710tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1319762934188) c710tlll c710tllr (by decide +kernel) c710tlll_closed c710tllr_closed
theorem c710tlr_closed : every (GhostNGram.checkLocal c710M c710S 2) c710tlr.values = true := by
  decide +kernel
theorem c710tl_closed : every (GhostNGram.checkLocal c710M c710S 2) c710tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2927423304932) c710tll c710tlr (by decide +kernel) c710tll_closed c710tlr_closed
theorem c710trl_closed : every (GhostNGram.checkLocal c710M c710S 2) c710trl.values = true := by
  decide +kernel
theorem c710trr_closed : every (GhostNGram.checkLocal c710M c710S 2) c710trr.values = true := by
  decide +kernel
theorem c710tr_closed : every (GhostNGram.checkLocal c710M c710S 2) c710tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1053524473422) c710trl c710trr (by decide +kernel) c710trl_closed c710trr_closed
theorem c710t_closed : every (GhostNGram.checkLocal c710M c710S 2) c710t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2652544972197) c710tl c710tr (by decide +kernel) c710tl_closed c710tr_closed
noncomputable def c710 : VerifiedNonhalting4 := ⟨c710M,
  GhostNGram.check_neverHalts c710M c710S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c710t_closed)⟩
noncomputable def c711M : Machine 4 := unpackMachine4 14143184637
noncomputable def c711tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfcff000c1fc3f033fc3cff0f03cfc0f3f030000c03030000f0f0fc
noncomputable def c711tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xffffffffc30ff03ffc3fff0cff8f3fe3c3f7f0fd00fcbf3fe
noncomputable def c711t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 253) c711tl c711tr
noncomputable def c711S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c711t⟩
theorem c711tl_closed : every (GhostNGram.checkLocal c711M c711S 2) c711tl.values = true := by
  decide +kernel
theorem c711tr_closed : every (GhostNGram.checkLocal c711M c711S 2) c711tr.values = true := by
  decide +kernel
theorem c711t_closed : every (GhostNGram.checkLocal c711M c711S 2) c711t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 253) c711tl c711tr (by decide +kernel) c711tl_closed c711tr_closed
noncomputable def c711 : VerifiedNonhalting4 := ⟨c711M,
  GhostNGram.check_neverHalts c711M c711S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c711t_closed)⟩
noncomputable def c712M : Machine 4 := unpackMachine4 15391184637
noncomputable def c712tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfdc3f4cc1f307c3dc0f00c100c0c3000f30c1
noncomputable def c712tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfff3ff33f3cfff3f333bccecfc8ff2ffc833f
noncomputable def c712t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c712tl c712tr
noncomputable def c712S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c712t⟩
theorem c712tl_closed : every (GhostNGram.checkLocal c712M c712S 1) c712tl.values = true := by
  decide +kernel
theorem c712tr_closed : every (GhostNGram.checkLocal c712M c712S 1) c712tr.values = true := by
  decide +kernel
theorem c712t_closed : every (GhostNGram.checkLocal c712M c712S 1) c712t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c712tl c712tr (by decide +kernel) c712tl_closed c712tr_closed
noncomputable def c712 : VerifiedNonhalting4 := ⟨c712M,
  GhostNGram.check_neverHalts c712M c712S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c712t_closed)⟩
noncomputable def c713M : Machine 4 := unpackMachine4 16645584637
noncomputable def c713tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cc103070c1330403c00c303030c303c
noncomputable def c713tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ffc0e33fcff2c3f43f2cfcbff2
noncomputable def c713t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c713tl c713tr
noncomputable def c713S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c713t⟩
theorem c713tl_closed : every (GhostNGram.checkLocal c713M c713S 1) c713tl.values = true := by
  decide +kernel
theorem c713tr_closed : every (GhostNGram.checkLocal c713M c713S 1) c713tr.values = true := by
  decide +kernel
theorem c713t_closed : every (GhostNGram.checkLocal c713M c713S 1) c713t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c713tl c713tr (by decide +kernel) c713tl_closed c713tr_closed
noncomputable def c713 : VerifiedNonhalting4 := ⟨c713M,
  GhostNGram.check_neverHalts c713M c713S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c713t_closed)⟩
noncomputable def c714M : Machine 4 := unpackMachine4 16648784637
noncomputable def c714t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cfff038cff3fc83f2cfcbff203f40c1c30403c00c0c30c0070fd
noncomputable def c714S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c714t⟩
theorem c714t_closed : every (GhostNGram.checkLocal c714M c714S 1) c714t.values = true := by
  decide +kernel
noncomputable def c714 : VerifiedNonhalting4 := ⟨c714M,
  GhostNGram.check_neverHalts c714M c714S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c714t_closed)⟩
noncomputable def c715M : Machine 4 := unpackMachine4 16661584637
noncomputable def c715tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3c0cf3ff0f3c0ff000f0f30fcc3c3000c0c300cc0cf0
noncomputable def c715tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcff3ffc3cefc3bcceff38ffd0fc8cfd03040fd0ff7c0e
noncomputable def c715t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3900) c715tl c715tr
noncomputable def c715S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c715t⟩
theorem c715tl_closed : every (GhostNGram.checkLocal c715M c715S 1) c715tl.values = true := by
  decide +kernel
theorem c715tr_closed : every (GhostNGram.checkLocal c715M c715S 1) c715tr.values = true := by
  decide +kernel
theorem c715t_closed : every (GhostNGram.checkLocal c715M c715S 1) c715t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3900) c715tl c715tr (by decide +kernel) c715tl_closed c715tr_closed
noncomputable def c715 : VerifiedNonhalting4 := ⟨c715M,
  GhostNGram.check_neverHalts c715M c715S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c715t_closed)⟩
noncomputable def c716M : Machine 4 := unpackMachine4 16664784637
noncomputable def c716tllll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x2679af2bca099e60caf281c79af2bca099e6b62f282679806bca071e6b62f281c79832bca099e60003282679800038c71e60003280f33800018000000000600043800018000080000e31c79806bca0
noncomputable def c716tlllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x38ec5b26b0f33b16c9ac038e35b26b2679f6ddca03cce000e6b0f338d6c9ac99e7d477282679ad1dca071e7d477282679811dca099e7dcaf281c79811dca071e6b477281c79f6ddca0
noncomputable def c716tlll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1956885216416) c716tllll c716tlllr
noncomputable def c716tllrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x3ccf6ee66b1c79806bcb03cce8ee66b0f33e5799ac038e8ee66b00e3dbb99ac3ccec5e66b0f338d799ac038ec5e66b0f3380199ac3ccf95b26b00e380199ac038e35e66b00e3e5799ac
noncomputable def c716tllrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x80477361c79811dcd871e7dcaf2c2679af2bcb0001ddcaf2c2679f72bcb0001cbcaf2c1c79832bcb099e60caf2c2679ad8bcb0001cb62f2c1c79ad8bcb0001c0caf2c1c79af2bcb0
noncomputable def c716tllr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2643955465392) c716tllrl c716tllrr
noncomputable def c716tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 61175417260) c716tlll c716tllr
noncomputable def c716tlrll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x99e601acf900072d8b3e499e60000f92679f6ddcd871e60000f91c79806b3e40009db77361c79f51dcd899e7d477362679ad1dcd80008b477361c79ad1dcd80009d477361c79f6ddcd8
noncomputable def c716tlrlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x99e60474f900072d1d3e4001c0474f91c79f72b3e499e7dcacf91c79811d3e499e6bcacf900072f2b3e471e6bcacf91c79832b3e499e6b62cf90007032b3e499e60cacf90007772b3e4
noncomputable def c716tlrl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1956808012772) c716tlrll c716tlrlr
noncomputable def c716tlrrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x3ccec5a27d00e3e5689f43cce35a27d0f3380089f4038e35a27d00e3b1689f499e7db74f9000776dd3e471e7db74f91c79f51d3e499e6b474f90007751d3e499e7d474f900e380089f4
noncomputable def c716tlrrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x16ee5c44002000359d00016ed8804000000320100008ed880400023b9711038f6eda7d00e3a3b69f43cce8eda7d00e3dba89f4038e8ea27d0f33a3a89f43ccf6ea27d0f33dbb69f4
noncomputable def c716tlrr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1044722911732) c716tlrrl c716tlrrr
noncomputable def c716tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1956807562212) c716tlrl c716tlrr
noncomputable def c716tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2643956194520) c716tll c716tlr
noncomputable def c716trlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0xf33e56c5cd3ccec5b17340e3e56c5cd000195e5ce4000656c7390000c5e5ce40e3b16c5cd99e6c5b1674007316c59d71e6c5b1675c798d6c59d99e6000d6740070d6c59d99e635b1674000316c739
noncomputable def c716trllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x8d760023b5775d8008ed53ccf6ee5734f33a3b95cd038f6ee57340088008ed53ccf95e5734f33b1795cd038f95e5734f338d795cd3cce00657340e38d795cd038ec5e57340e3a3b95cd
noncomputable def c716trll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 61069170125) c716trlll c716trllr
noncomputable def c716trlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x236edbb5635ddbb6ed58d768edbb5775ddba8ed500228edbb5775da3b6ed5dd768ea3b5775de568ed58d768ea3b5775db168ed5dd7635a3b5635db168ed58d7795a3b5635ddba8ed5
noncomputable def c716trlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x1ddcad879c79f72b61e71e6bcad87a679832b61e001cbcad87a679af2b61e001c0cad879c79ad8b61e99e6b62d878000006b892046a000103abba800040e001cb62d879c79832b61e
noncomputable def c716trlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3804766105301) c716trlrl c716trlrr
noncomputable def c716trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2430294462165) c716trll c716trlr
noncomputable def c716trrll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x1db76d180e3806b64e0000b62e2e811af72bdb2aeebdcaf6c8000011db46046abcaf6c811a832bdb2aeea0caf6c811aad8bdb2046a01af6cabba806bdb2aeeab62f6cabbaaf2bdb2
noncomputable def c716trrlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x46a0476dbabba811db6eaeebd47519abba811d466aeeab47519abbaf6dd466aeeabcad19abbaad8b466aeea0cad19abba8000466038eb62d938f33ad8b64eaeea01ad19abbaf72b466
noncomputable def c716trrl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1044617016910) c716trrll c716trrlr
noncomputable def c716trrrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x8d76c5b2abf75db16caafdd7635b2abc0088d6caaf8d7635b2abc008b16caaf8d76000eabebbaf6ddb6e0022000eabebbaf51db6eaeeab476db811af51db6e046bdb76dbb75d8003aaf
noncomputable def c716trrrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x8d776ee6abf75ddbb9aaf8d768ee6abe35de579aafdd7795e6abf75da3b9aaf8d76c5e6abe35d8d79aafdd7635e6abe35d8019aaf8d7795b2abf75de56caafdd760066abf75db179aaf
noncomputable def c716trrr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2388052655) c716trrrl c716trrrr
noncomputable def c716trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 75880323950) c716trrl c716trrr
noncomputable def c716tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2644079982110) c716trl c716trr
noncomputable def c716t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1956760270237) c716tl c716tr
noncomputable def c716S : GhostNGram.Certificate 4 := ⟨(unpackWindows 28 3 5 0xedbbd47568e811db7728ee72bcb1791af20066ddb23b6cad8c5b06b6772b5e560cad6c5806bb7508ea32b431681ad000200018000), (unpackWindows 12 3 5 0xdd771aeebba823599e6e3cc008800e3cce071c0020000), c716t⟩
theorem c716tllll_closed : every (GhostNGram.checkLocal c716M c716S 2) c716tllll.values = true := by
  decide +kernel
theorem c716tlllr_closed : every (GhostNGram.checkLocal c716M c716S 2) c716tlllr.values = true := by
  decide +kernel
theorem c716tlll_closed : every (GhostNGram.checkLocal c716M c716S 2) c716tlll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1956885216416) c716tllll c716tlllr (by decide +kernel) c716tllll_closed c716tlllr_closed
theorem c716tllrl_closed : every (GhostNGram.checkLocal c716M c716S 2) c716tllrl.values = true := by
  decide +kernel
theorem c716tllrr_closed : every (GhostNGram.checkLocal c716M c716S 2) c716tllrr.values = true := by
  decide +kernel
theorem c716tllr_closed : every (GhostNGram.checkLocal c716M c716S 2) c716tllr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2643955465392) c716tllrl c716tllrr (by decide +kernel) c716tllrl_closed c716tllrr_closed
theorem c716tll_closed : every (GhostNGram.checkLocal c716M c716S 2) c716tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 61175417260) c716tlll c716tllr (by decide +kernel) c716tlll_closed c716tllr_closed
theorem c716tlrll_closed : every (GhostNGram.checkLocal c716M c716S 2) c716tlrll.values = true := by
  decide +kernel
theorem c716tlrlr_closed : every (GhostNGram.checkLocal c716M c716S 2) c716tlrlr.values = true := by
  decide +kernel
theorem c716tlrl_closed : every (GhostNGram.checkLocal c716M c716S 2) c716tlrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1956808012772) c716tlrll c716tlrlr (by decide +kernel) c716tlrll_closed c716tlrlr_closed
theorem c716tlrrl_closed : every (GhostNGram.checkLocal c716M c716S 2) c716tlrrl.values = true := by
  decide +kernel
theorem c716tlrrr_closed : every (GhostNGram.checkLocal c716M c716S 2) c716tlrrr.values = true := by
  decide +kernel
theorem c716tlrr_closed : every (GhostNGram.checkLocal c716M c716S 2) c716tlrr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1044722911732) c716tlrrl c716tlrrr (by decide +kernel) c716tlrrl_closed c716tlrrr_closed
theorem c716tlr_closed : every (GhostNGram.checkLocal c716M c716S 2) c716tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1956807562212) c716tlrl c716tlrr (by decide +kernel) c716tlrl_closed c716tlrr_closed
theorem c716tl_closed : every (GhostNGram.checkLocal c716M c716S 2) c716tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2643956194520) c716tll c716tlr (by decide +kernel) c716tll_closed c716tlr_closed
theorem c716trlll_closed : every (GhostNGram.checkLocal c716M c716S 2) c716trlll.values = true := by
  decide +kernel
theorem c716trllr_closed : every (GhostNGram.checkLocal c716M c716S 2) c716trllr.values = true := by
  decide +kernel
theorem c716trll_closed : every (GhostNGram.checkLocal c716M c716S 2) c716trll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 61069170125) c716trlll c716trllr (by decide +kernel) c716trlll_closed c716trllr_closed
theorem c716trlrl_closed : every (GhostNGram.checkLocal c716M c716S 2) c716trlrl.values = true := by
  decide +kernel
theorem c716trlrr_closed : every (GhostNGram.checkLocal c716M c716S 2) c716trlrr.values = true := by
  decide +kernel
theorem c716trlr_closed : every (GhostNGram.checkLocal c716M c716S 2) c716trlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3804766105301) c716trlrl c716trlrr (by decide +kernel) c716trlrl_closed c716trlrr_closed
theorem c716trl_closed : every (GhostNGram.checkLocal c716M c716S 2) c716trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2430294462165) c716trll c716trlr (by decide +kernel) c716trll_closed c716trlr_closed
theorem c716trrll_closed : every (GhostNGram.checkLocal c716M c716S 2) c716trrll.values = true := by
  decide +kernel
theorem c716trrlr_closed : every (GhostNGram.checkLocal c716M c716S 2) c716trrlr.values = true := by
  decide +kernel
theorem c716trrl_closed : every (GhostNGram.checkLocal c716M c716S 2) c716trrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1044617016910) c716trrll c716trrlr (by decide +kernel) c716trrll_closed c716trrlr_closed
theorem c716trrrl_closed : every (GhostNGram.checkLocal c716M c716S 2) c716trrrl.values = true := by
  decide +kernel
theorem c716trrrr_closed : every (GhostNGram.checkLocal c716M c716S 2) c716trrrr.values = true := by
  decide +kernel
theorem c716trrr_closed : every (GhostNGram.checkLocal c716M c716S 2) c716trrr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2388052655) c716trrrl c716trrrr (by decide +kernel) c716trrrl_closed c716trrrr_closed
theorem c716trr_closed : every (GhostNGram.checkLocal c716M c716S 2) c716trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 75880323950) c716trrl c716trrr (by decide +kernel) c716trrl_closed c716trrr_closed
theorem c716tr_closed : every (GhostNGram.checkLocal c716M c716S 2) c716tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2644079982110) c716trl c716trr (by decide +kernel) c716trl_closed c716trr_closed
theorem c716t_closed : every (GhostNGram.checkLocal c716M c716S 2) c716t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1956760270237) c716tl c716tr (by decide +kernel) c716tl_closed c716tr_closed
noncomputable def c716 : VerifiedNonhalting4 := ⟨c716M,
  GhostNGram.check_neverHalts c716M c716S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c716t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part091
