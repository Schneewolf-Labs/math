import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part170
noncomputable def c2563M : Machine 4 := unpackMachine4 16206637217
noncomputable def c2563t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcff33f3cff033303bc0e0cffccdf3c4ccdc3c4030f0c00f133c4c32
noncomputable def c2563S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2563t⟩
theorem c2563t_closed : every (GhostNGram.checkLocal c2563M c2563S 1) c2563t.values = true := by
  decide +kernel
noncomputable def c2563 : VerifiedNonhalting4 := ⟨c2563M,
  GhostNGram.check_neverHalts c2563M c2563S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2563t_closed)⟩
noncomputable def c2564M : Machine 4 := unpackMachine4 18766637217
noncomputable def c2564t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcff33f3cffcf3c0cccf30cfcc0ef334c32c3c4030f0c00f13337c0e
noncomputable def c2564S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2564t⟩
theorem c2564t_closed : every (GhostNGram.checkLocal c2564M c2564S 1) c2564t.values = true := by
  decide +kernel
noncomputable def c2564 : VerifiedNonhalting4 := ⟨c2564M,
  GhostNGram.check_neverHalts c2564M c2564S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2564t_closed)⟩
noncomputable def c2565M : Machine 4 := unpackMachine4 22606637217
noncomputable def c2565tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x330cdcc0c8fcf1ff3c430cd033c43cf1000c0f030003c73cf1
noncomputable def c2565tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf0cffc0f300cfcc33ffcc38c033cc038330e3cc38c0f3
noncomputable def c2565t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12302) c2565tl c2565tr
noncomputable def c2565S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 7 3 2 0x3f3f30fc300), c2565t⟩
theorem c2565tl_closed : every (GhostNGram.checkLocal c2565M c2565S 2) c2565tl.values = true := by
  decide +kernel
theorem c2565tr_closed : every (GhostNGram.checkLocal c2565M c2565S 2) c2565tr.values = true := by
  decide +kernel
theorem c2565t_closed : every (GhostNGram.checkLocal c2565M c2565S 2) c2565t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12302) c2565tl c2565tr (by decide +kernel) c2565tl_closed c2565tr_closed
noncomputable def c2565 : VerifiedNonhalting4 := ⟨c2565M,
  GhostNGram.check_neverHalts c2565M c2565S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2565t_closed)⟩
noncomputable def c2566M : Machine 4 := unpackMachine4 25166637217
noncomputable def c2566tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf30efcc38300ecc038330e0c33730cd000c0f030003c73032
noncomputable def c2566tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf0cfffcf300cfcc33f0f3cf3cf3303cfc0f3033ccfcf3
noncomputable def c2566t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49203) c2566tl c2566tr
noncomputable def c2566S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 7 3 2 0x3f3f30fc300), c2566t⟩
theorem c2566tl_closed : every (GhostNGram.checkLocal c2566M c2566S 2) c2566tl.values = true := by
  decide +kernel
theorem c2566tr_closed : every (GhostNGram.checkLocal c2566M c2566S 2) c2566tr.values = true := by
  decide +kernel
theorem c2566t_closed : every (GhostNGram.checkLocal c2566M c2566S 2) c2566t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49203) c2566tl c2566tr (by decide +kernel) c2566tl_closed c2566tr_closed
noncomputable def c2566 : VerifiedNonhalting4 := ⟨c2566M,
  GhostNGram.check_neverHalts c2566M c2566S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2566t_closed)⟩
noncomputable def c2567M : Machine 4 := unpackMachine4 25166677217
noncomputable def c2567tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xff3b033f33bc0e3338fce30c8cfdf3f40f100c3c30c3c4c0e
noncomputable def c2567tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ffffff0ffccfff3ff3fff0ffff3c0ff3f3f3cc3f33fcf0ff
noncomputable def c2567t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3315) c2567tl c2567tr
noncomputable def c2567S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2567t⟩
theorem c2567tl_closed : every (GhostNGram.checkLocal c2567M c2567S 1) c2567tl.values = true := by
  decide +kernel
theorem c2567tr_closed : every (GhostNGram.checkLocal c2567M c2567S 1) c2567tr.values = true := by
  decide +kernel
theorem c2567t_closed : every (GhostNGram.checkLocal c2567M c2567S 1) c2567t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3315) c2567tl c2567tr (by decide +kernel) c2567tl_closed c2567tr_closed
noncomputable def c2567 : VerifiedNonhalting4 := ⟨c2567M,
  GhostNGram.check_neverHalts c2567M c2567S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2567t_closed)⟩
noncomputable def c2568M : Machine 4 := unpackMachine4 846693237
noncomputable def c2568t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x303b033c3c4cfd30c83cccf3000c00c3c3003300f1
noncomputable def c2568S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2568t⟩
theorem c2568t_closed : every (GhostNGram.checkLocal c2568M c2568S 1) c2568t.values = true := by
  decide +kernel
noncomputable def c2568 : VerifiedNonhalting4 := ⟨c2568M,
  GhostNGram.check_neverHalts c2568M c2568S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2568t_closed)⟩
noncomputable def c2569M : Machine 4 := unpackMachine4 846693437
noncomputable def c2569t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0ccc323038cfd03c70f1f3f4ffc0ff33fc33f0030f0c3c3cf3f3ffc
noncomputable def c2569S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2569t⟩
theorem c2569t_closed : every (GhostNGram.checkLocal c2569M c2569S 1) c2569t.values = true := by
  decide +kernel
noncomputable def c2569 : VerifiedNonhalting4 := ⟨c2569M,
  GhostNGram.check_neverHalts c2569M c2569S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2569t_closed)⟩
noncomputable def c2570M : Machine 4 := unpackMachine4 846693457
noncomputable def c2570t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0cccfd30c8c0ecff00f100c3c300ff30f1
noncomputable def c2570S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2570t⟩
theorem c2570t_closed : every (GhostNGram.checkLocal c2570M c2570S 1) c2570t.values = true := by
  decide +kernel
noncomputable def c2570 : VerifiedNonhalting4 := ⟨c2570M,
  GhostNGram.check_neverHalts c2570M c2570S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2570t_closed)⟩
noncomputable def c2571M : Machine 4 := unpackMachine4 3406701217
noncomputable def c2571tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfdf3f403d3fc7ff103f70f10fc403100c3c3003c73f1
noncomputable def c2571tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30cfcf3f0333f3bfcec03cc0e333bffdcff4ffd30cbcce
noncomputable def c2571t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c2571tl c2571tr
noncomputable def c2571S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2571t⟩
theorem c2571tl_closed : every (GhostNGram.checkLocal c2571M c2571S 1) c2571tl.values = true := by
  decide +kernel
theorem c2571tr_closed : every (GhostNGram.checkLocal c2571M c2571S 1) c2571tr.values = true := by
  decide +kernel
theorem c2571t_closed : every (GhostNGram.checkLocal c2571M c2571S 1) c2571t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c2571tl c2571tr (by decide +kernel) c2571tl_closed c2571tr_closed
noncomputable def c2571 : VerifiedNonhalting4 := ⟨c2571M,
  GhostNGram.check_neverHalts c2571M c2571S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2571t_closed)⟩
noncomputable def c2572M : Machine 4 := unpackMachine4 4686701217
noncomputable def c2572tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc43f1cfc40f100c0c30f0c30f1
noncomputable def c2572tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfff73fd3ff7cfd03f70fd33f43fd
noncomputable def c2572tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c2572tll c2572tlr
noncomputable def c2572trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f3bcce0f380ce30c800e3038cce
noncomputable def c2572trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf3f0cf0f3f00f00cf033003c0cf
noncomputable def c2572tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16334) c2572trl c2572trr
noncomputable def c2572t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c2572tl c2572tr
noncomputable def c2572S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2572t⟩
theorem c2572tll_closed : every (GhostNGram.checkLocal c2572M c2572S 1) c2572tll.values = true := by
  decide +kernel
theorem c2572tlr_closed : every (GhostNGram.checkLocal c2572M c2572S 1) c2572tlr.values = true := by
  decide +kernel
theorem c2572tl_closed : every (GhostNGram.checkLocal c2572M c2572S 1) c2572tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c2572tll c2572tlr (by decide +kernel) c2572tll_closed c2572tlr_closed
theorem c2572trl_closed : every (GhostNGram.checkLocal c2572M c2572S 1) c2572trl.values = true := by
  decide +kernel
theorem c2572trr_closed : every (GhostNGram.checkLocal c2572M c2572S 1) c2572trr.values = true := by
  decide +kernel
theorem c2572tr_closed : every (GhostNGram.checkLocal c2572M c2572S 1) c2572tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16334) c2572trl c2572trr (by decide +kernel) c2572trl_closed c2572trr_closed
theorem c2572t_closed : every (GhostNGram.checkLocal c2572M c2572S 1) c2572t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c2572tl c2572tr (by decide +kernel) c2572tl_closed c2572tr_closed
noncomputable def c2572 : VerifiedNonhalting4 := ⟨c2572M,
  GhostNGram.check_neverHalts c2572M c2572S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2572t_closed)⟩
noncomputable def c2573M : Machine 4 := unpackMachine4 5966701217
noncomputable def c2573tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ff7ffd0ff4cfdf3f73fd3fc43f1cfc40f100c3c30c3c7ff1
noncomputable def c2573tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cfcf3c0cf003f00fc33ffce00cfcce3038cce3f3b033
noncomputable def c2573t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c2573tl c2573tr
noncomputable def c2573S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2573t⟩
theorem c2573tl_closed : every (GhostNGram.checkLocal c2573M c2573S 1) c2573tl.values = true := by
  decide +kernel
theorem c2573tr_closed : every (GhostNGram.checkLocal c2573M c2573S 1) c2573tr.values = true := by
  decide +kernel
theorem c2573t_closed : every (GhostNGram.checkLocal c2573M c2573S 1) c2573t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c2573tl c2573tr (by decide +kernel) c2573tl_closed c2573tr_closed
noncomputable def c2573 : VerifiedNonhalting4 := ⟨c2573M,
  GhostNGram.check_neverHalts c2573M c2573S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2573t_closed)⟩
noncomputable def c2574M : Machine 4 := unpackMachine4 8526701217
noncomputable def c2574tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x3281000b7932f0005c8072bc0000b2bcaf00002c98cbc0000000006014938000180000ac632f000028e4cbc0
noncomputable def c2574tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x28ebbca90001795de54aa48003a9d015401d769400031977950000cbbca040004aef28100012bbde540004997795
noncomputable def c2574tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 98497153) c2574tll c2574tlr
noncomputable def c2574trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x550000483000a395e0f8002de5783e017201d61b8002b19783e2a920000e08002800050e000b2bbe0f8002c99783e
noncomputable def c2574trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x1612bc997c0585e4c65f016001c997c058498c65f0161795e4fcb9800039570160c63197c0580e4c65f
noncomputable def c2574tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 23637358911) c2574trl c2574trr
noncomputable def c2574t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 686127077) c2574tl c2574tr
noncomputable def c2574S : GhostNGram.Certificate 4 := ⟨(unpackWindows 14 3 5 0x2f2b8e57932ec65c03acaf200e52bbef260e4c9318c6300018000), (unpackWindows 5 3 5 0xb9015455240028000), c2574t⟩
theorem c2574tll_closed : every (GhostNGram.checkLocal c2574M c2574S 2) c2574tll.values = true := by
  decide +kernel
theorem c2574tlr_closed : every (GhostNGram.checkLocal c2574M c2574S 2) c2574tlr.values = true := by
  decide +kernel
theorem c2574tl_closed : every (GhostNGram.checkLocal c2574M c2574S 2) c2574tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 98497153) c2574tll c2574tlr (by decide +kernel) c2574tll_closed c2574tlr_closed
theorem c2574trl_closed : every (GhostNGram.checkLocal c2574M c2574S 2) c2574trl.values = true := by
  decide +kernel
theorem c2574trr_closed : every (GhostNGram.checkLocal c2574M c2574S 2) c2574trr.values = true := by
  decide +kernel
theorem c2574tr_closed : every (GhostNGram.checkLocal c2574M c2574S 2) c2574tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 23637358911) c2574trl c2574trr (by decide +kernel) c2574trl_closed c2574trr_closed
theorem c2574t_closed : every (GhostNGram.checkLocal c2574M c2574S 2) c2574t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 686127077) c2574tl c2574tr (by decide +kernel) c2574tl_closed c2574tr_closed
noncomputable def c2574 : VerifiedNonhalting4 := ⟨c2574M,
  GhostNGram.check_neverHalts c2574M c2574S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2574t_closed)⟩
noncomputable def c2575M : Machine 4 := unpackMachine4 11086701217
noncomputable def c2575tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xff73fd33f4ff1ffc7cfd0fc40f1c3c7cf000c3c30ffc33f1
noncomputable def c2575tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc33f3cfc0ccfceff3b00f333bf32303bc32fff4c323ccbcce
noncomputable def c2575t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c2575tl c2575tr
noncomputable def c2575S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2575t⟩
theorem c2575tl_closed : every (GhostNGram.checkLocal c2575M c2575S 1) c2575tl.values = true := by
  decide +kernel
theorem c2575tr_closed : every (GhostNGram.checkLocal c2575M c2575S 1) c2575tr.values = true := by
  decide +kernel
theorem c2575t_closed : every (GhostNGram.checkLocal c2575M c2575S 1) c2575t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c2575tl c2575tr (by decide +kernel) c2575tl_closed c2575tr_closed
noncomputable def c2575 : VerifiedNonhalting4 := ⟨c2575M,
  GhostNGram.check_neverHalts c2575M c2575S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2575t_closed)⟩
noncomputable def c2576M : Machine 4 := unpackMachine4 16206701217
noncomputable def c2576tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33f7cfd03f7ff130f70fdcfc70f10fc4c3100c3c3003c4ff1
noncomputable def c2576tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc3ff3ffc0ccfceff3b03f333bc32303bffdcff4ffd30cbcce
noncomputable def c2576t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c2576tl c2576tr
noncomputable def c2576S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2576t⟩
theorem c2576tl_closed : every (GhostNGram.checkLocal c2576M c2576S 1) c2576tl.values = true := by
  decide +kernel
theorem c2576tr_closed : every (GhostNGram.checkLocal c2576M c2576S 1) c2576tr.values = true := by
  decide +kernel
theorem c2576t_closed : every (GhostNGram.checkLocal c2576M c2576S 1) c2576t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c2576tl c2576tr (by decide +kernel) c2576tl_closed c2576tr_closed
noncomputable def c2576 : VerifiedNonhalting4 := ⟨c2576M,
  GhostNGram.check_neverHalts c2576M c2576S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2576t_closed)⟩
noncomputable def c2577M : Machine 4 := unpackMachine4 17486701217
noncomputable def c2577tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xff73fdffc4cfdf3f43f1cfc40f100c3c30c3c4ff1
noncomputable def c2577tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30ffcffffcec0cf03f333bccefff4c323038fce
noncomputable def c2577t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c2577tl c2577tr
noncomputable def c2577S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2577t⟩
theorem c2577tl_closed : every (GhostNGram.checkLocal c2577M c2577S 1) c2577tl.values = true := by
  decide +kernel
theorem c2577tr_closed : every (GhostNGram.checkLocal c2577M c2577S 1) c2577tr.values = true := by
  decide +kernel
theorem c2577t_closed : every (GhostNGram.checkLocal c2577M c2577S 1) c2577t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c2577tl c2577tr (by decide +kernel) c2577tl_closed c2577tr_closed
noncomputable def c2577 : VerifiedNonhalting4 := ⟨c2577M,
  GhostNGram.check_neverHalts c2577M c2577S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2577t_closed)⟩
noncomputable def c2578M : Machine 4 := unpackMachine4 18766701217
noncomputable def c2578tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0cbffd30cb3fdf3f43fd3ff7ff1cfc4ff1c3c4030f0c00f10fc4cfd
noncomputable def c2578tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffff3ff3ffccfff0ff0fff3ff03f30cfc33ff38ccef338fcec0ccc3f
noncomputable def c2578t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c2578tl c2578tr
noncomputable def c2578S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2578t⟩
theorem c2578tl_closed : every (GhostNGram.checkLocal c2578M c2578S 1) c2578tl.values = true := by
  decide +kernel
theorem c2578tr_closed : every (GhostNGram.checkLocal c2578M c2578S 1) c2578tr.values = true := by
  decide +kernel
theorem c2578t_closed : every (GhostNGram.checkLocal c2578M c2578S 1) c2578t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c2578tl c2578tr (by decide +kernel) c2578tl_closed c2578tr_closed
noncomputable def c2578 : VerifiedNonhalting4 := ⟨c2578M,
  GhostNGram.check_neverHalts c2578M c2578S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2578t_closed)⟩
noncomputable def c2579M : Machine 4 := unpackMachine4 21326701217
noncomputable def c2579tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33f7cfd3fc43f1cfc7ff103c4ff0ffc0cf000c3c30f3c30f1
noncomputable def c2579tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30ffcfff0333f3bfcec0fcc0e333bffdcff4ffd30cbcce
noncomputable def c2579t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c2579tl c2579tr
noncomputable def c2579S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2579t⟩
theorem c2579tl_closed : every (GhostNGram.checkLocal c2579M c2579S 1) c2579tl.values = true := by
  decide +kernel
theorem c2579tr_closed : every (GhostNGram.checkLocal c2579M c2579S 1) c2579tr.values = true := by
  decide +kernel
theorem c2579t_closed : every (GhostNGram.checkLocal c2579M c2579S 1) c2579t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c2579tl c2579tr (by decide +kernel) c2579tl_closed c2579tr_closed
noncomputable def c2579 : VerifiedNonhalting4 := ⟨c2579M,
  GhostNGram.check_neverHalts c2579M c2579S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2579t_closed)⟩
noncomputable def c2580M : Machine 4 := unpackMachine4 22606701217
noncomputable def c2580tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cfd0ff7ff1cfc4ff133f4cf1f3c40f100c3c30c3c43f1
noncomputable def c2580tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30ffcfff0333f3bfcec0ffc0e3338c323ff7ffd303bcce
noncomputable def c2580t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c2580tl c2580tr
noncomputable def c2580S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2580t⟩
theorem c2580tl_closed : every (GhostNGram.checkLocal c2580M c2580S 1) c2580tl.values = true := by
  decide +kernel
theorem c2580tr_closed : every (GhostNGram.checkLocal c2580M c2580S 1) c2580tr.values = true := by
  decide +kernel
theorem c2580t_closed : every (GhostNGram.checkLocal c2580M c2580S 1) c2580t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c2580tl c2580tr (by decide +kernel) c2580tl_closed c2580tr_closed
noncomputable def c2580 : VerifiedNonhalting4 := ⟨c2580M,
  GhostNGram.check_neverHalts c2580M c2580S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2580t_closed)⟩
noncomputable def c2581M : Machine 4 := unpackMachine4 25166701217
noncomputable def c2581tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ff7ffd0ff4cfdf3f73fd3fc43f1cfc40f100c3c30c3c7ff1
noncomputable def c2581tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc3ff3ffffcfcf33fcf03fc0ccfceff38cce303bc0ef338cf3
noncomputable def c2581t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c2581tl c2581tr
noncomputable def c2581S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2581t⟩
theorem c2581tl_closed : every (GhostNGram.checkLocal c2581M c2581S 1) c2581tl.values = true := by
  decide +kernel
theorem c2581tr_closed : every (GhostNGram.checkLocal c2581M c2581S 1) c2581tr.values = true := by
  decide +kernel
theorem c2581t_closed : every (GhostNGram.checkLocal c2581M c2581S 1) c2581t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c2581tl c2581tr (by decide +kernel) c2581tl_closed c2581tr_closed
noncomputable def c2581 : VerifiedNonhalting4 := ⟨c2581M,
  GhostNGram.check_neverHalts c2581M c2581S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2581t_closed)⟩
noncomputable def c2582M : Machine 4 := unpackMachine4 4686709217
noncomputable def c2582t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3033033f3ce30383ce00cccfd30c80f100c3c30c3c400e
noncomputable def c2582S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2582t⟩
theorem c2582t_closed : every (GhostNGram.checkLocal c2582M c2582S 1) c2582t.values = true := by
  decide +kernel
noncomputable def c2582 : VerifiedNonhalting4 := ⟨c2582M,
  GhostNGram.check_neverHalts c2582M c2582S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2582t_closed)⟩
noncomputable def c2583M : Machine 4 := unpackMachine4 5966709217
noncomputable def c2583t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf033c0330f3b3cec0cccfd30c80f100c3c30c3c4c0e
noncomputable def c2583S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2583t⟩
theorem c2583t_closed : every (GhostNGram.checkLocal c2583M c2583S 1) c2583t.values = true := by
  decide +kernel
noncomputable def c2583 : VerifiedNonhalting4 := ⟨c2583M,
  GhostNGram.check_neverHalts c2583M c2583S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2583t_closed)⟩
noncomputable def c2584M : Machine 4 := unpackMachine4 8526709217
noncomputable def c2584tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x30fdcc3f4fcf10f3c73cf1ff3c7c330003c40330000c0f03030cc00cf1
noncomputable def c2584tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xcfc033cc0f3f0f38c033f03cff30e00f38330e0c03b300e3cc38c3ce
noncomputable def c2584t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208946) c2584tl c2584tr
noncomputable def c2584S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 7 3 2 0x3f3f30fc300), c2584t⟩
theorem c2584tl_closed : every (GhostNGram.checkLocal c2584M c2584S 2) c2584tl.values = true := by
  decide +kernel
theorem c2584tr_closed : every (GhostNGram.checkLocal c2584M c2584S 2) c2584tr.values = true := by
  decide +kernel
theorem c2584t_closed : every (GhostNGram.checkLocal c2584M c2584S 2) c2584t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208946) c2584tl c2584tr (by decide +kernel) c2584tl_closed c2584tr_closed
noncomputable def c2584 : VerifiedNonhalting4 := ⟨c2584M,
  GhostNGram.check_neverHalts c2584M c2584S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2584t_closed)⟩
noncomputable def c2585M : Machine 4 := unpackMachine4 16206709217
noncomputable def c2585tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0c8cfdf3f4c3203c70f100c3c3030c4c3d
noncomputable def c2585tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3ff03300fc0ffcf38fce033b0ce0f3bfce
noncomputable def c2585t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c2585tl c2585tr
noncomputable def c2585S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2585t⟩
theorem c2585tl_closed : every (GhostNGram.checkLocal c2585M c2585S 1) c2585tl.values = true := by
  decide +kernel
theorem c2585tr_closed : every (GhostNGram.checkLocal c2585M c2585S 1) c2585tr.values = true := by
  decide +kernel
theorem c2585t_closed : every (GhostNGram.checkLocal c2585M c2585S 1) c2585t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c2585tl c2585tr (by decide +kernel) c2585tl_closed c2585tr_closed
noncomputable def c2585 : VerifiedNonhalting4 := ⟨c2585M,
  GhostNGram.check_neverHalts c2585M c2585S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2585t_closed)⟩
noncomputable def c2586M : Machine 4 := unpackMachine4 17486709217
noncomputable def c2586t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x303303fcc0e0f3b3cec3c4cfd00c3c3003c4c32
noncomputable def c2586S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2586t⟩
theorem c2586t_closed : every (GhostNGram.checkLocal c2586M c2586S 1) c2586t.values = true := by
  decide +kernel
noncomputable def c2586 : VerifiedNonhalting4 := ⟨c2586M,
  GhostNGram.check_neverHalts c2586M c2586S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2586t_closed)⟩
noncomputable def c2587M : Machine 4 := unpackMachine4 18766709217
noncomputable def c2587tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0ef3f4c32f0cb0f100c3c3003c4cfd
noncomputable def c2587tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3fcc3f03ff033cf38fceff3bc33
noncomputable def c2587t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 974) c2587tl c2587tr
noncomputable def c2587S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2587t⟩
theorem c2587tl_closed : every (GhostNGram.checkLocal c2587M c2587S 1) c2587tl.values = true := by
  decide +kernel
theorem c2587tr_closed : every (GhostNGram.checkLocal c2587M c2587S 1) c2587tr.values = true := by
  decide +kernel
theorem c2587t_closed : every (GhostNGram.checkLocal c2587M c2587S 1) c2587t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 974) c2587tl c2587tr (by decide +kernel) c2587tl_closed c2587tr_closed
noncomputable def c2587 : VerifiedNonhalting4 := ⟨c2587M,
  GhostNGram.check_neverHalts c2587M c2587S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2587t_closed)⟩
noncomputable def c2588M : Machine 4 := unpackMachine4 22606709217
noncomputable def c2588tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33f7cfdcfc4ff1ffc4cf1f3c40f100c3c30c3c43f1
noncomputable def c2588tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ff0ffff3b033c0fc3cecf38cce303bc0ef338fce
noncomputable def c2588t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c2588tl c2588tr
noncomputable def c2588S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2588t⟩
theorem c2588tl_closed : every (GhostNGram.checkLocal c2588M c2588S 1) c2588tl.values = true := by
  decide +kernel
theorem c2588tr_closed : every (GhostNGram.checkLocal c2588M c2588S 1) c2588tr.values = true := by
  decide +kernel
theorem c2588t_closed : every (GhostNGram.checkLocal c2588M c2588S 1) c2588t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c2588tl c2588tr (by decide +kernel) c2588tl_closed c2588tr_closed
noncomputable def c2588 : VerifiedNonhalting4 := ⟨c2588M,
  GhostNGram.check_neverHalts c2588M c2588S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2588t_closed)⟩
noncomputable def c2589M : Machine 4 := unpackMachine4 25166709217
noncomputable def c2589tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3383ce303bc0e3338cfdf3f40f100c3c30c3c4c32
noncomputable def c2589tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ff0ff3fcfff3c0ffcf30fcf0333f3bfce33cf3f3
noncomputable def c2589t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13262) c2589tl c2589tr
noncomputable def c2589S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2589t⟩
theorem c2589tl_closed : every (GhostNGram.checkLocal c2589M c2589S 1) c2589tl.values = true := by
  decide +kernel
theorem c2589tr_closed : every (GhostNGram.checkLocal c2589M c2589S 1) c2589tr.values = true := by
  decide +kernel
theorem c2589t_closed : every (GhostNGram.checkLocal c2589M c2589S 1) c2589t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13262) c2589tl c2589tr (by decide +kernel) c2589tl_closed c2589tr_closed
noncomputable def c2589 : VerifiedNonhalting4 := ⟨c2589M,
  GhostNGram.check_neverHalts c2589M c2589S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2589t_closed)⟩
noncomputable def c2590M : Machine 4 := unpackMachine4 3406717217
noncomputable def c2590t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcf3f00f0f3c3f3333b033cfccc3203f4cfd03c4030f0c0031c3c4c0e
noncomputable def c2590S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2590t⟩
theorem c2590t_closed : every (GhostNGram.checkLocal c2590M c2590S 1) c2590t.values = true := by
  decide +kernel
noncomputable def c2590 : VerifiedNonhalting4 := ⟨c2590M,
  GhostNGram.check_neverHalts c2590M c2590S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2590t_closed)⟩
noncomputable def c2591M : Machine 4 := unpackMachine4 4686717217
noncomputable def c2591tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc0e033803233f7cfd30cb0f103f7c3000c0c3003c70fd
noncomputable def c2591tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfcfff3c3cf003f00fcf3f3f33fcf033333bcce0fcfff3
noncomputable def c2591t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12494) c2591tl c2591tr
noncomputable def c2591S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2591t⟩
theorem c2591tl_closed : every (GhostNGram.checkLocal c2591M c2591S 1) c2591tl.values = true := by
  decide +kernel
theorem c2591tr_closed : every (GhostNGram.checkLocal c2591M c2591S 1) c2591tr.values = true := by
  decide +kernel
theorem c2591t_closed : every (GhostNGram.checkLocal c2591M c2591S 1) c2591t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12494) c2591tl c2591tr (by decide +kernel) c2591tl_closed c2591tr_closed
noncomputable def c2591 : VerifiedNonhalting4 := ⟨c2591M,
  GhostNGram.check_neverHalts c2591M c2591S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2591t_closed)⟩
noncomputable def c2592M : Machine 4 := unpackMachine4 5966717217
noncomputable def c2592t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cfcf3c00f00cf033033ccfd30c80f100c3c30c3c4c0e
noncomputable def c2592S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2592t⟩
theorem c2592t_closed : every (GhostNGram.checkLocal c2592M c2592S 1) c2592t.values = true := by
  decide +kernel
noncomputable def c2592 : VerifiedNonhalting4 := ⟨c2592M,
  GhostNGram.check_neverHalts c2592M c2592S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2592t_closed)⟩
noncomputable def c2593M : Machine 4 := unpackMachine4 8526717217
noncomputable def c2593tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x18656e94aa4800038200013c55e54aa4800399d0000c656e94004e18cac000133c32b000028e78aa80000000060149380001800012c632b000000003281
noncomputable def c2593tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x984f0c657026039e195c0550073c270260c63195c098618c6570154000120c00062af48300133c560f8004b19585e0013865617800032b7483
noncomputable def c2593t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 671089934) c2593tl c2593tr
noncomputable def c2593S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x73c4f15c32ac654039cf0cc318c6300018000), (unpackWindows 5 3 5 0xaa2a9200240028000), c2593t⟩
theorem c2593tl_closed : every (GhostNGram.checkLocal c2593M c2593S 2) c2593tl.values = true := by
  decide +kernel
theorem c2593tr_closed : every (GhostNGram.checkLocal c2593M c2593S 2) c2593tr.values = true := by
  decide +kernel
theorem c2593t_closed : every (GhostNGram.checkLocal c2593M c2593S 2) c2593t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 671089934) c2593tl c2593tr (by decide +kernel) c2593tl_closed c2593tr_closed
noncomputable def c2593 : VerifiedNonhalting4 := ⟨c2593M,
  GhostNGram.check_neverHalts c2593M c2593S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2593t_closed)⟩
noncomputable def c2594M : Machine 4 := unpackMachine4 11086717217
noncomputable def c2594tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3f40f1c3c4cfdf3c0ff000c3c3033c3ff0
noncomputable def c2594tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303b3323ccbf3230cbc32cff4ffdfff4332
noncomputable def c2594tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c2594tll c2594tlr
noncomputable def c2594trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3cffcec0cc0f3333bccecc38f0efc38fce
noncomputable def c2594trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcf0f3f3cf3f3f00fcfccff3ffcf0cf
noncomputable def c2594tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1011) c2594trl c2594trr
noncomputable def c2594t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 782) c2594tl c2594tr
noncomputable def c2594S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2594t⟩
theorem c2594tll_closed : every (GhostNGram.checkLocal c2594M c2594S 1) c2594tll.values = true := by
  decide +kernel
theorem c2594tlr_closed : every (GhostNGram.checkLocal c2594M c2594S 1) c2594tlr.values = true := by
  decide +kernel
theorem c2594tl_closed : every (GhostNGram.checkLocal c2594M c2594S 1) c2594tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c2594tll c2594tlr (by decide +kernel) c2594tll_closed c2594tlr_closed
theorem c2594trl_closed : every (GhostNGram.checkLocal c2594M c2594S 1) c2594trl.values = true := by
  decide +kernel
theorem c2594trr_closed : every (GhostNGram.checkLocal c2594M c2594S 1) c2594trr.values = true := by
  decide +kernel
theorem c2594tr_closed : every (GhostNGram.checkLocal c2594M c2594S 1) c2594tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1011) c2594trl c2594trr (by decide +kernel) c2594trl_closed c2594trr_closed
theorem c2594t_closed : every (GhostNGram.checkLocal c2594M c2594S 1) c2594t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 782) c2594tl c2594tr (by decide +kernel) c2594tl_closed c2594tr_closed
noncomputable def c2594 : VerifiedNonhalting4 := ⟨c2594M,
  GhostNGram.check_neverHalts c2594M c2594S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2594t_closed)⟩
noncomputable def c2595M : Machine 4 := unpackMachine4 16206717217
noncomputable def c2595t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcffcc0ec0cc3ffc3c4cfd00c3c3003c4c32
noncomputable def c2595S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2595t⟩
theorem c2595t_closed : every (GhostNGram.checkLocal c2595M c2595S 1) c2595t.values = true := by
  decide +kernel
noncomputable def c2595 : VerifiedNonhalting4 := ⟨c2595M,
  GhostNGram.check_neverHalts c2595M c2595S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2595t_closed)⟩
noncomputable def c2596M : Machine 4 := unpackMachine4 17486717217
noncomputable def c2596t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfff3ff333b033c0fccfd30c80f100c3c30c3c4c0e
noncomputable def c2596S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2596t⟩
theorem c2596t_closed : every (GhostNGram.checkLocal c2596M c2596S 1) c2596t.values = true := by
  decide +kernel
noncomputable def c2596 : VerifiedNonhalting4 := ⟨c2596M,
  GhostNGram.check_neverHalts c2596M c2596S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2596t_closed)⟩
noncomputable def c2597M : Machine 4 := unpackMachine4 18766717217
noncomputable def c2597tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0ef3f4c32f0cb0f100c3c3003c4cfd
noncomputable def c2597tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffff3ff3fffcfff0cfc3f33fc3ff
noncomputable def c2597t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12339) c2597tl c2597tr
noncomputable def c2597S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2597t⟩
theorem c2597tl_closed : every (GhostNGram.checkLocal c2597M c2597S 1) c2597tl.values = true := by
  decide +kernel
theorem c2597tr_closed : every (GhostNGram.checkLocal c2597M c2597S 1) c2597tr.values = true := by
  decide +kernel
theorem c2597t_closed : every (GhostNGram.checkLocal c2597M c2597S 1) c2597t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12339) c2597tl c2597tr (by decide +kernel) c2597tl_closed c2597tr_closed
noncomputable def c2597 : VerifiedNonhalting4 := ⟨c2597M,
  GhostNGram.check_neverHalts c2597M c2597S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2597t_closed)⟩
noncomputable def c2598M : Machine 4 := unpackMachine4 21326717217
noncomputable def c2598tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcffc00ff00ffc333f0000c0f0300cfc0f3f0
noncomputable def c2598tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcfff4cffd0fff730fd003c40ff10c3f40ffd
noncomputable def c2598tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65520) c2598tll c2598tlr
noncomputable def c2598trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xffccc03303fcc3fce0c03833ce3cf38ffce
noncomputable def c2598trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf3ffc0fff33ffcc3ff303ffc0ff00fffc3ff
noncomputable def c2598tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212979) c2598trl c2598trr
noncomputable def c2598t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208946) c2598tl c2598tr
noncomputable def c2598S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 5 3 2 0xfcc3300), c2598t⟩
theorem c2598tll_closed : every (GhostNGram.checkLocal c2598M c2598S 2) c2598tll.values = true := by
  decide +kernel
theorem c2598tlr_closed : every (GhostNGram.checkLocal c2598M c2598S 2) c2598tlr.values = true := by
  decide +kernel
theorem c2598tl_closed : every (GhostNGram.checkLocal c2598M c2598S 2) c2598tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65520) c2598tll c2598tlr (by decide +kernel) c2598tll_closed c2598tlr_closed
theorem c2598trl_closed : every (GhostNGram.checkLocal c2598M c2598S 2) c2598trl.values = true := by
  decide +kernel
theorem c2598trr_closed : every (GhostNGram.checkLocal c2598M c2598S 2) c2598trr.values = true := by
  decide +kernel
theorem c2598tr_closed : every (GhostNGram.checkLocal c2598M c2598S 2) c2598tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212979) c2598trl c2598trr (by decide +kernel) c2598trl_closed c2598trr_closed
theorem c2598t_closed : every (GhostNGram.checkLocal c2598M c2598S 2) c2598t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208946) c2598tl c2598tr (by decide +kernel) c2598tl_closed c2598tr_closed
noncomputable def c2598 : VerifiedNonhalting4 := ⟨c2598M,
  GhostNGram.check_neverHalts c2598M c2598S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2598t_closed)⟩
noncomputable def c2599M : Machine 4 := unpackMachine4 22606717217
noncomputable def c2599tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfc7cf10fc70f100c3c3003c4cf1
noncomputable def c2599tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30c8ffdfff43fdffc4cfdf3f73fd
noncomputable def c2599tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c2599tll c2599tlr
noncomputable def c2599tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffff3ff3fff0ffffcf03f0fff3f3c0cc3f33f3bc0e333bcceff38ff3
noncomputable def c2599t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c2599tl c2599tr
noncomputable def c2599S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2599t⟩
theorem c2599tll_closed : every (GhostNGram.checkLocal c2599M c2599S 1) c2599tll.values = true := by
  decide +kernel
theorem c2599tlr_closed : every (GhostNGram.checkLocal c2599M c2599S 1) c2599tlr.values = true := by
  decide +kernel
theorem c2599tl_closed : every (GhostNGram.checkLocal c2599M c2599S 1) c2599tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c2599tll c2599tlr (by decide +kernel) c2599tll_closed c2599tlr_closed
theorem c2599tr_closed : every (GhostNGram.checkLocal c2599M c2599S 1) c2599tr.values = true := by
  decide +kernel
theorem c2599t_closed : every (GhostNGram.checkLocal c2599M c2599S 1) c2599t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c2599tl c2599tr (by decide +kernel) c2599tl_closed c2599tr_closed
noncomputable def c2599 : VerifiedNonhalting4 := ⟨c2599M,
  GhostNGram.check_neverHalts c2599M c2599S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2599t_closed)⟩
noncomputable def c2600M : Machine 4 := unpackMachine4 25166717217
noncomputable def c2600tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfceff38cce303bc0ef338cfdf3f40f100c3c30c3c4c32
noncomputable def c2600tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ffffffc3fc3ffcffcff3ffcc3f333cfcf3cfcf03f
noncomputable def c2600t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12339) c2600tl c2600tr
noncomputable def c2600S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2600t⟩
theorem c2600tl_closed : every (GhostNGram.checkLocal c2600M c2600S 1) c2600tl.values = true := by
  decide +kernel
theorem c2600tr_closed : every (GhostNGram.checkLocal c2600M c2600S 1) c2600tr.values = true := by
  decide +kernel
theorem c2600t_closed : every (GhostNGram.checkLocal c2600M c2600S 1) c2600t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12339) c2600tl c2600tr (by decide +kernel) c2600tl_closed c2600tr_closed
noncomputable def c2600 : VerifiedNonhalting4 := ⟨c2600M,
  GhostNGram.check_neverHalts c2600M c2600S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2600t_closed)⟩
noncomputable def c2601M : Machine 4 := unpackMachine4 847413257
noncomputable def c2601t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c0ec0ccc32f3c400d30380f1c3c40cc00c3030c330cf1
noncomputable def c2601S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c2601t⟩
theorem c2601t_closed : every (GhostNGram.checkLocal c2601M c2601S 1) c2601t.values = true := by
  decide +kernel
noncomputable def c2601 : VerifiedNonhalting4 := ⟨c2601M,
  GhostNGram.check_neverHalts c2601M c2601S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2601t_closed)⟩
noncomputable def c2602M : Machine 4 := unpackMachine4 4687365297
noncomputable def c2602tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f103c70f10fc40cc00c00f0c3c30cc
noncomputable def c2602tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300ff33b033003cc0effc403230c8cce
noncomputable def c2602t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c2602tl c2602tr
noncomputable def c2602S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2602t⟩
theorem c2602tl_closed : every (GhostNGram.checkLocal c2602M c2602S 1) c2602tl.values = true := by
  decide +kernel
theorem c2602tr_closed : every (GhostNGram.checkLocal c2602M c2602S 1) c2602tr.values = true := by
  decide +kernel
theorem c2602t_closed : every (GhostNGram.checkLocal c2602M c2602S 1) c2602t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c2602tl c2602tr (by decide +kernel) c2602tl_closed c2602tr_closed
noncomputable def c2602 : VerifiedNonhalting4 := ⟨c2602M,
  GhostNGram.check_neverHalts c2602M c2602S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2602t_closed)⟩
noncomputable def c2603M : Machine 4 := unpackMachine4 8527365297
noncomputable def c2603t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3033003cc0ef3c4c32f0380f1c3c40cc00c3030c330cf1
noncomputable def c2603S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c2603t⟩
theorem c2603t_closed : every (GhostNGram.checkLocal c2603M c2603S 1) c2603t.values = true := by
  decide +kernel
noncomputable def c2603 : VerifiedNonhalting4 := ⟨c2603M,
  GhostNGram.check_neverHalts c2603M c2603S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2603t_closed)⟩
noncomputable def c2604M : Machine 4 := unpackMachine4 847373337
noncomputable def c2604tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xccdcc0c8cfcc33330c3cc003c4030c03c303330000c00c300fcc0c0cc
noncomputable def c2604tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x30ccccf330f038c033330cf33f2cffcb30f2ccccb3f32cf3c8300e
noncomputable def c2604t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212018) c2604tl c2604tr
noncomputable def c2604S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c2604t⟩
theorem c2604tl_closed : every (GhostNGram.checkLocal c2604M c2604S 2) c2604tl.values = true := by
  decide +kernel
theorem c2604tr_closed : every (GhostNGram.checkLocal c2604M c2604S 2) c2604tr.values = true := by
  decide +kernel
theorem c2604t_closed : every (GhostNGram.checkLocal c2604M c2604S 2) c2604t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212018) c2604tl c2604tr (by decide +kernel) c2604tl_closed c2604tr_closed
noncomputable def c2604 : VerifiedNonhalting4 := ⟨c2604M,
  GhostNGram.check_neverHalts c2604M c2604S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2604t_closed)⟩
noncomputable def c2605M : Machine 4 := unpackMachine4 847381337
noncomputable def c2605t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc0330333730320c03800f1000c0333030330030d
noncomputable def c2605S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 3 3 2 0x3300), c2605t⟩
theorem c2605t_closed : every (GhostNGram.checkLocal c2605M c2605S 2) c2605t.values = true := by
  decide +kernel
noncomputable def c2605 : VerifiedNonhalting4 := ⟨c2605M,
  GhostNGram.check_neverHalts c2605M c2605S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2605t_closed)⟩
noncomputable def c2606M : Machine 4 := unpackMachine4 847389337
noncomputable def c2606t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3cc300e00c38c033003c40ccd000c03330303333032
noncomputable def c2606S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 3 3 2 0x3300), c2606t⟩
theorem c2606t_closed : every (GhostNGram.checkLocal c2606M c2606S 2) c2606t.values = true := by
  decide +kernel
noncomputable def c2606 : VerifiedNonhalting4 := ⟨c2606M,
  GhostNGram.check_neverHalts c2606M c2606S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2606t_closed)⟩
noncomputable def c2607M : Machine 4 := unpackMachine4 847413337
noncomputable def c2607tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x333400f1033c73330000c003300ccc0c0cc
noncomputable def c2607tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x333ccc033303cc330ecc0c8300ecc03b330e
noncomputable def c2607t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52429) c2607tl c2607tr
noncomputable def c2607S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c2607t⟩
theorem c2607tl_closed : every (GhostNGram.checkLocal c2607M c2607S 2) c2607tl.values = true := by
  decide +kernel
theorem c2607tr_closed : every (GhostNGram.checkLocal c2607M c2607S 2) c2607tr.values = true := by
  decide +kernel
theorem c2607t_closed : every (GhostNGram.checkLocal c2607M c2607S 2) c2607t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52429) c2607tl c2607tr (by decide +kernel) c2607tl_closed c2607tr_closed
noncomputable def c2607 : VerifiedNonhalting4 := ⟨c2607M,
  GhostNGram.check_neverHalts c2607M c2607S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2607t_closed)⟩
noncomputable def c2608M : Machine 4 := unpackMachine4 847453337
noncomputable def c2608tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xcfdcc0c8cfcc33330c3cc003c4330c0fc303f30000c0333003030c0cc
noncomputable def c2608tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x30ccccf330f038c033330cf33f2cffcb30f2ccccb3f32cf3c8300e
noncomputable def c2608t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212018) c2608tl c2608tr
noncomputable def c2608S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c2608t⟩
theorem c2608tl_closed : every (GhostNGram.checkLocal c2608M c2608S 2) c2608tl.values = true := by
  decide +kernel
theorem c2608tr_closed : every (GhostNGram.checkLocal c2608M c2608S 2) c2608tr.values = true := by
  decide +kernel
theorem c2608t_closed : every (GhostNGram.checkLocal c2608M c2608S 2) c2608t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212018) c2608tl c2608tr (by decide +kernel) c2608tl_closed c2608tr_closed
noncomputable def c2608 : VerifiedNonhalting4 := ⟨c2608M,
  GhostNGram.check_neverHalts c2608M c2608S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2608t_closed)⟩
noncomputable def c2609M : Machine 4 := unpackMachine4 847461337
noncomputable def c2609tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xccf400f13c3c7f0f1fccc0c0cc000c033303ccc3c0cc
noncomputable def c2609tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf00cc300efc038c0333f3f7fcfdfccf40cfd0f3f73032
noncomputable def c2609t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62269) c2609tl c2609tr
noncomputable def c2609S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 6 3 2 0xfcf0fc300), c2609t⟩
theorem c2609tl_closed : every (GhostNGram.checkLocal c2609M c2609S 2) c2609tl.values = true := by
  decide +kernel
theorem c2609tr_closed : every (GhostNGram.checkLocal c2609M c2609S 2) c2609tr.values = true := by
  decide +kernel
theorem c2609t_closed : every (GhostNGram.checkLocal c2609M c2609S 2) c2609t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62269) c2609tl c2609tr (by decide +kernel) c2609tl_closed c2609tr_closed
noncomputable def c2609 : VerifiedNonhalting4 := ⟨c2609M,
  GhostNGram.check_neverHalts c2609M c2609S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2609t_closed)⟩
noncomputable def c2610M : Machine 4 := unpackMachine4 847469337
noncomputable def c2610t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x300ccc0f30cc38300ecc03b330e333f400f1033f73330000c03330303333032
noncomputable def c2610S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xcc3300), c2610t⟩
theorem c2610t_closed : every (GhostNGram.checkLocal c2610M c2610S 2) c2610t.values = true := by
  decide +kernel
noncomputable def c2610 : VerifiedNonhalting4 := ⟨c2610M,
  GhostNGram.check_neverHalts c2610M c2610S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2610t_closed)⟩
noncomputable def c2611M : Machine 4 := unpackMachine4 847413357
noncomputable def c2611tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c3730320ccc43f31003c433cc33f30c0cc000c00c30333303fcc
noncomputable def c2611tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x330cccf330c0383c0e300ccf3f2cffc8fcf2cfcc8f0f2ccfc8fff2
noncomputable def c2611t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212018) c2611tl c2611tr
noncomputable def c2611S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 3 3 2 0x3300), c2611t⟩
theorem c2611tl_closed : every (GhostNGram.checkLocal c2611M c2611S 2) c2611tl.values = true := by
  decide +kernel
theorem c2611tr_closed : every (GhostNGram.checkLocal c2611M c2611S 2) c2611tr.values = true := by
  decide +kernel
theorem c2611t_closed : every (GhostNGram.checkLocal c2611M c2611S 2) c2611t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212018) c2611tl c2611tr (by decide +kernel) c2611tl_closed c2611tr_closed
noncomputable def c2611 : VerifiedNonhalting4 := ⟨c2611M,
  GhostNGram.check_neverHalts c2611M c2611S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2611t_closed)⟩
noncomputable def c2612M : Machine 4 := unpackMachine4 847437357
noncomputable def c2612tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf103c3403310ccc40f3100f3033cc000c0c0cc033300fcc
noncomputable def c2612tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x30cc3ff20c038c0330f3c8fcf20fcc830f23c3c833f2
noncomputable def c2612t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208946) c2612tl c2612tr
noncomputable def c2612S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0x3300), c2612t⟩
theorem c2612tl_closed : every (GhostNGram.checkLocal c2612M c2612S 2) c2612tl.values = true := by
  decide +kernel
theorem c2612tr_closed : every (GhostNGram.checkLocal c2612M c2612S 2) c2612tr.values = true := by
  decide +kernel
theorem c2612t_closed : every (GhostNGram.checkLocal c2612M c2612S 2) c2612t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208946) c2612tl c2612tr (by decide +kernel) c2612tl_closed c2612tr_closed
noncomputable def c2612 : VerifiedNonhalting4 := ⟨c2612M,
  GhostNGram.check_neverHalts c2612M c2612S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2612t_closed)⟩
noncomputable def c2613M : Machine 4 := unpackMachine4 2127365377
noncomputable def c2613tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfc4c3f13333000f1303c70cf03033300f0000c30030033c00ccc
noncomputable def c2613tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3003cc30f0f33b3cce300cf300e0c33b333200cc833320c03b30ce
noncomputable def c2613t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208946) c2613tl c2613tr
noncomputable def c2613S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c2613t⟩
theorem c2613tl_closed : every (GhostNGram.checkLocal c2613M c2613S 2) c2613tl.values = true := by
  decide +kernel
theorem c2613tr_closed : every (GhostNGram.checkLocal c2613M c2613S 2) c2613tr.values = true := by
  decide +kernel
theorem c2613t_closed : every (GhostNGram.checkLocal c2613M c2613S 2) c2613t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208946) c2613tl c2613tr (by decide +kernel) c2613tl_closed c2613tr_closed
noncomputable def c2613 : VerifiedNonhalting4 := ⟨c2613M,
  GhostNGram.check_neverHalts c2613M c2613S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2613t_closed)⟩
noncomputable def c2614M : Machine 4 := unpackMachine4 4687365377
noncomputable def c2614tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x55259d674f24f91f59d3c55247d674f24f96759d3c0154001f4924f90007d2400000000600000660718000007d660515490007d24
noncomputable def c2614tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x1038ca04b756759ed0bdd59d67b400000003281bdd5acb7b40b751f59ed0bdd403b7b400556b2ded02dd5acb7b42f751f59ed0
noncomputable def c2614tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 787322166992) c2614tlll c2614tllr
noncomputable def c2614tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x2a920000e0805beb3dba92defacf6ea6f7beb3dba9016f96f6ea4b7be5bdba92dee76f6ea6f7b9dbdba9000b96f6ea6f7be5bdba9
noncomputable def c2614tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xaaa1f596c2a49e000247aeaa000091e000a03eb2a8002e60750ea4920000e080006b30382000a0001439f27800091e
noncomputable def c2614tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2140101673858) c2614tlrl c2614tlrr
noncomputable def c2614tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 24593030057) c2614tll c2614tlr
noncomputable def c2614trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x7c9facea599f2780fa966a49e03ea59aeaa00fa9667c9faceb32a927eb3acca7c9e03eb32a92780faccabaa803eb32aeaa6b3acca
noncomputable def c2614trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2f7beb2d576bdee03b55d805beb2d5762defacb55daeaa67596eabaa9acea59aeaa00076eabaa87d65ba8b7b80ed576
noncomputable def c2614trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2828214184294) c2614trll c2614trlr
noncomputable def c2614trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xbdd47d668dc0556b30a1fbdd4001e8dcb751f59a370154000120e4f90000483bdee7d655d8b7be759576bdef9d655d95490000483
noncomputable def c2614trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x154967597eb93e47d65fad5491f597eb93e59d65fae4f900077ebbdd59d668def7500faa67bdd5acea99d54900077eb
noncomputable def c2614trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 787429562935) c2614trrl c2614trrr
noncomputable def c2614tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 789098894710) c2614trl c2614trr
noncomputable def c2614t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 732937164482) c2614tl c2614tr
noncomputable def c2614S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x359d00faceb27d675986b2d01db981c0038000), (unpackWindows 13 3 5 0x5ef72dee02deeaa2a9293e5493df27deea2dd402a80028000), c2614t⟩
theorem c2614tlll_closed : every (GhostNGram.checkLocal c2614M c2614S 2) c2614tlll.values = true := by
  decide +kernel
theorem c2614tllr_closed : every (GhostNGram.checkLocal c2614M c2614S 2) c2614tllr.values = true := by
  decide +kernel
theorem c2614tll_closed : every (GhostNGram.checkLocal c2614M c2614S 2) c2614tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 787322166992) c2614tlll c2614tllr (by decide +kernel) c2614tlll_closed c2614tllr_closed
theorem c2614tlrl_closed : every (GhostNGram.checkLocal c2614M c2614S 2) c2614tlrl.values = true := by
  decide +kernel
theorem c2614tlrr_closed : every (GhostNGram.checkLocal c2614M c2614S 2) c2614tlrr.values = true := by
  decide +kernel
theorem c2614tlr_closed : every (GhostNGram.checkLocal c2614M c2614S 2) c2614tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2140101673858) c2614tlrl c2614tlrr (by decide +kernel) c2614tlrl_closed c2614tlrr_closed
theorem c2614tl_closed : every (GhostNGram.checkLocal c2614M c2614S 2) c2614tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 24593030057) c2614tll c2614tlr (by decide +kernel) c2614tll_closed c2614tlr_closed
theorem c2614trll_closed : every (GhostNGram.checkLocal c2614M c2614S 2) c2614trll.values = true := by
  decide +kernel
theorem c2614trlr_closed : every (GhostNGram.checkLocal c2614M c2614S 2) c2614trlr.values = true := by
  decide +kernel
theorem c2614trl_closed : every (GhostNGram.checkLocal c2614M c2614S 2) c2614trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2828214184294) c2614trll c2614trlr (by decide +kernel) c2614trll_closed c2614trlr_closed
theorem c2614trrl_closed : every (GhostNGram.checkLocal c2614M c2614S 2) c2614trrl.values = true := by
  decide +kernel
theorem c2614trrr_closed : every (GhostNGram.checkLocal c2614M c2614S 2) c2614trrr.values = true := by
  decide +kernel
theorem c2614trr_closed : every (GhostNGram.checkLocal c2614M c2614S 2) c2614trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 787429562935) c2614trrl c2614trrr (by decide +kernel) c2614trrl_closed c2614trrr_closed
theorem c2614tr_closed : every (GhostNGram.checkLocal c2614M c2614S 2) c2614tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 789098894710) c2614trl c2614trr (by decide +kernel) c2614trl_closed c2614trr_closed
theorem c2614t_closed : every (GhostNGram.checkLocal c2614M c2614S 2) c2614t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 732937164482) c2614tl c2614tr (by decide +kernel) c2614tl_closed c2614tr_closed
noncomputable def c2614 : VerifiedNonhalting4 := ⟨c2614M,
  GhostNGram.check_neverHalts c2614M c2614S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2614t_closed)⟩
noncomputable def c2615M : Machine 4 := unpackMachine4 9807365377
noncomputable def c2615tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x29f5d75c93659d674d0002e5dd75c00219d674d20d91f59d3493647d674d20d96759d349364001f4900550007d248364001f49000067591800000000060000065c718000007d65c500081f59d34
noncomputable def c2615tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x6bae816000b9d654380003bae816000b971d4380006b2e382000a00014380029f5950e2a920000e080029f54ba9000b9d52ea40006b232810000000ca0400038e3281000b9752ea5b248000382
noncomputable def c2615tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 779474780) c2615tll c2615tlr
noncomputable def c2615trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x550000483041a03ea5d8106eb3a9766c9bacea59805beb3aed26c9a03ea598106eb2e976016facbbb48106eb3acca6c9baceb32810680facca000a03eb2a80006b3acc26c9a03eb32805b80faed2
noncomputable def c2615trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x83659d65bae4d967596eb83647d65bae0d900076eb9364001dbae4d91f596eb015403ea99c0081f5d6bb00219d75aee0d967596bb0155acba87e0d91f596bb00219775aec0556b3aa67
noncomputable def c2615tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2532151657603) c2615trl c2615trr
noncomputable def c2615t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1865760639262) c2615tl c2615tr
noncomputable def c2615S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x19d74faee5ddd67403eb3ac9f59d65d971c0038000), (unpackWindows 8 3 5 0x936506c8008364d041a02a80028000), c2615t⟩
theorem c2615tll_closed : every (GhostNGram.checkLocal c2615M c2615S 2) c2615tll.values = true := by
  decide +kernel
theorem c2615tlr_closed : every (GhostNGram.checkLocal c2615M c2615S 2) c2615tlr.values = true := by
  decide +kernel
theorem c2615tl_closed : every (GhostNGram.checkLocal c2615M c2615S 2) c2615tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 779474780) c2615tll c2615tlr (by decide +kernel) c2615tll_closed c2615tlr_closed
theorem c2615trl_closed : every (GhostNGram.checkLocal c2615M c2615S 2) c2615trl.values = true := by
  decide +kernel
theorem c2615trr_closed : every (GhostNGram.checkLocal c2615M c2615S 2) c2615trr.values = true := by
  decide +kernel
theorem c2615tr_closed : every (GhostNGram.checkLocal c2615M c2615S 2) c2615tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2532151657603) c2615trl c2615trr (by decide +kernel) c2615trl_closed c2615trr_closed
theorem c2615t_closed : every (GhostNGram.checkLocal c2615M c2615S 2) c2615t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1865760639262) c2615tl c2615tr (by decide +kernel) c2615tl_closed c2615tr_closed
noncomputable def c2615 : VerifiedNonhalting4 := ⟨c2615M,
  GhostNGram.check_neverHalts c2615M c2615S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2615t_closed)⟩
noncomputable def c2616M : Machine 4 := unpackMachine4 11087365377
noncomputable def c2616tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33f30cccc30f30c0cc000c00cf0003300ccc
noncomputable def c2616tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcccc803320ccc83c3200fc43032cc0cb3c32
noncomputable def c2616tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c2616tll c2616tlr
noncomputable def c2616trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc338300e0f03b33f2cfccb30f2cf3cb3ff2
noncomputable def c2616trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33c3ccc0f30c3ccf33300cccc3330cccc00f
noncomputable def c2616tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15566) c2616trl c2616trr
noncomputable def c2616t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16178) c2616tl c2616tr
noncomputable def c2616S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c2616t⟩
theorem c2616tll_closed : every (GhostNGram.checkLocal c2616M c2616S 2) c2616tll.values = true := by
  decide +kernel
theorem c2616tlr_closed : every (GhostNGram.checkLocal c2616M c2616S 2) c2616tlr.values = true := by
  decide +kernel
theorem c2616tl_closed : every (GhostNGram.checkLocal c2616M c2616S 2) c2616tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c2616tll c2616tlr (by decide +kernel) c2616tll_closed c2616tlr_closed
theorem c2616trl_closed : every (GhostNGram.checkLocal c2616M c2616S 2) c2616trl.values = true := by
  decide +kernel
theorem c2616trr_closed : every (GhostNGram.checkLocal c2616M c2616S 2) c2616trr.values = true := by
  decide +kernel
theorem c2616tr_closed : every (GhostNGram.checkLocal c2616M c2616S 2) c2616tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15566) c2616trl c2616trr (by decide +kernel) c2616trl_closed c2616trr_closed
theorem c2616t_closed : every (GhostNGram.checkLocal c2616M c2616S 2) c2616t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16178) c2616tl c2616tr (by decide +kernel) c2616tl_closed c2616tr_closed
noncomputable def c2616 : VerifiedNonhalting4 := ⟨c2616M,
  GhostNGram.check_neverHalts c2616M c2616S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2616t_closed)⟩
noncomputable def c2617M : Machine 4 := unpackMachine4 12367365377
noncomputable def c2617tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x29f5dd6493657d5f4d0002ddddd6400217d5f4d20d91f57d3493647d5f4d20d95f57d349364001f4900550007d248364001f4900005f57180000000006000005dc718000007d5dc500081f57d34
noncomputable def c2617tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x6afabc26c9a000247800280fabaa0000eeea0580029f5750e000b7d5d4380006bba816000a0001439b2480003820001abb8e080006ae32810000000ca0400038e32812a920000e08002ddc750e
noncomputable def c2617tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 771087716) c2617tll c2617tlr
noncomputable def c2617trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x2ddd4cab9364000120c0556aeea1f041babea5d8106eaee976041a03ea5d805500004836c9a03ea57805c80faed20173abebb49b26eafabca6c9a03eaf28106eafabca0173abbbb49b26eafa95e
noncomputable def c2617trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x207d75bac0085f5d6eb93657d5dbae4d91f576eb83657d5dbac0085ddd6eb9364001dbac0556afaa5f8364001dbae0d95f576bb000b7d532ae0d91f576bb015403ea97e0d91f576eb
noncomputable def c2617tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 703941803) c2617trl c2617trr
noncomputable def c2617t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 70465334218) c2617tl c2617tr
noncomputable def c2617S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x17d74faeddddd5f403eafab9f57d5dd771c0038000), (unpackWindows 8 3 5 0x936506c8008364d041a02a80028000), c2617t⟩
theorem c2617tll_closed : every (GhostNGram.checkLocal c2617M c2617S 2) c2617tll.values = true := by
  decide +kernel
theorem c2617tlr_closed : every (GhostNGram.checkLocal c2617M c2617S 2) c2617tlr.values = true := by
  decide +kernel
theorem c2617tl_closed : every (GhostNGram.checkLocal c2617M c2617S 2) c2617tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 771087716) c2617tll c2617tlr (by decide +kernel) c2617tll_closed c2617tlr_closed
theorem c2617trl_closed : every (GhostNGram.checkLocal c2617M c2617S 2) c2617trl.values = true := by
  decide +kernel
theorem c2617trr_closed : every (GhostNGram.checkLocal c2617M c2617S 2) c2617trr.values = true := by
  decide +kernel
theorem c2617tr_closed : every (GhostNGram.checkLocal c2617M c2617S 2) c2617tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 703941803) c2617trl c2617trr (by decide +kernel) c2617trl_closed c2617trr_closed
theorem c2617t_closed : every (GhostNGram.checkLocal c2617M c2617S 2) c2617t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 70465334218) c2617tl c2617tr (by decide +kernel) c2617tl_closed c2617tr_closed
noncomputable def c2617 : VerifiedNonhalting4 := ⟨c2617M,
  GhostNGram.check_neverHalts c2617M c2617S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2617t_closed)⟩
noncomputable def c2618M : Machine 4 := unpackMachine4 17487365377
noncomputable def c2618tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3320ccc800f100fc7303203330c3cc000c00cf030330cfcc
noncomputable def c2618tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc33f33cfc3cce300ccc03fcffc8300ecc3cb3cf2ccfc830ce
noncomputable def c2618t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16178) c2618tl c2618tr
noncomputable def c2618S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0x3300), c2618t⟩
theorem c2618tl_closed : every (GhostNGram.checkLocal c2618M c2618S 2) c2618tl.values = true := by
  decide +kernel
theorem c2618tr_closed : every (GhostNGram.checkLocal c2618M c2618S 2) c2618tr.values = true := by
  decide +kernel
theorem c2618t_closed : every (GhostNGram.checkLocal c2618M c2618S 2) c2618t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16178) c2618tl c2618tr (by decide +kernel) c2618tl_closed c2618tr_closed
noncomputable def c2618 : VerifiedNonhalting4 := ⟨c2618M,
  GhostNGram.check_neverHalts c2618M c2618S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2618t_closed)⟩
noncomputable def c2619M : Machine 4 := unpackMachine4 22607365377
noncomputable def c2619tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x81f59d348364001f4924d90007d24e364001f4900001f597140000000060000065c718000019d646000550007d24
noncomputable def c2619tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x2df99d674d24d96759d34e3659d674d00086759d3493647d674d38d91f59d342df87d674d20d96759d34
noncomputable def c2619tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2257306623284) c2619tlll c2619tllr
noncomputable def c2619tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x6b2e382000b9d56ea4aa480003826c920000e08002e5d5ba90000000ca0400038e32810001ac8ca040029f55ba9
noncomputable def c2619tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x1aceb30afc6800091e000a03eb2a80006b2e816000b971d4380029f5950e000b9d65439b26800091e
noncomputable def c2619tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 671089934) c2619tlrl c2619tlrr
noncomputable def c2619tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 779458396) c2619tll c2619tlr
noncomputable def c2619trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x10680fa966016facbb95805b80fae56016faceb959b26eb3acca6c9a03eb32afc680facca041baceb32afc6eb3acca
noncomputable def c2619trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xe364000120c05500004839364000120efc6eb3a966bf1a03ea598106eb3a9666c9bacea59805beb3acf2
noncomputable def c2619trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1865761663334) c2619trll c2619trlr
noncomputable def c2619trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x38d900076eb0155aceab9e0d900076eb9364001dbacb7e67596bb00207d65aecb7e1f596bb00219d65aec05500faae7
noncomputable def c2619trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x2df99d65bae4d967596ebe3659d65bacb7e1f596eb83647d65bae4d91f596ebe3647d65bae0d967596eb
noncomputable def c2619trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 789737141995) c2619trrl c2619trrr
noncomputable def c2619tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22929402527) c2619trl c2619trr
noncomputable def c2619t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 70465334474) c2619tl c2619tr
noncomputable def c2619S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0xd67403eb3ac9f59d65d971c0038000), (unpackWindows 12 3 5 0x2df802df8d949b283640042fc6b64d041a02a80028000), c2619t⟩
theorem c2619tlll_closed : every (GhostNGram.checkLocal c2619M c2619S 2) c2619tlll.values = true := by
  decide +kernel
theorem c2619tllr_closed : every (GhostNGram.checkLocal c2619M c2619S 2) c2619tllr.values = true := by
  decide +kernel
theorem c2619tll_closed : every (GhostNGram.checkLocal c2619M c2619S 2) c2619tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2257306623284) c2619tlll c2619tllr (by decide +kernel) c2619tlll_closed c2619tllr_closed
theorem c2619tlrl_closed : every (GhostNGram.checkLocal c2619M c2619S 2) c2619tlrl.values = true := by
  decide +kernel
theorem c2619tlrr_closed : every (GhostNGram.checkLocal c2619M c2619S 2) c2619tlrr.values = true := by
  decide +kernel
theorem c2619tlr_closed : every (GhostNGram.checkLocal c2619M c2619S 2) c2619tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 671089934) c2619tlrl c2619tlrr (by decide +kernel) c2619tlrl_closed c2619tlrr_closed
theorem c2619tl_closed : every (GhostNGram.checkLocal c2619M c2619S 2) c2619tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 779458396) c2619tll c2619tlr (by decide +kernel) c2619tll_closed c2619tlr_closed
theorem c2619trll_closed : every (GhostNGram.checkLocal c2619M c2619S 2) c2619trll.values = true := by
  decide +kernel
theorem c2619trlr_closed : every (GhostNGram.checkLocal c2619M c2619S 2) c2619trlr.values = true := by
  decide +kernel
theorem c2619trl_closed : every (GhostNGram.checkLocal c2619M c2619S 2) c2619trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1865761663334) c2619trll c2619trlr (by decide +kernel) c2619trll_closed c2619trlr_closed
theorem c2619trrl_closed : every (GhostNGram.checkLocal c2619M c2619S 2) c2619trrl.values = true := by
  decide +kernel
theorem c2619trrr_closed : every (GhostNGram.checkLocal c2619M c2619S 2) c2619trrr.values = true := by
  decide +kernel
theorem c2619trr_closed : every (GhostNGram.checkLocal c2619M c2619S 2) c2619trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 789737141995) c2619trrl c2619trrr (by decide +kernel) c2619trrl_closed c2619trrr_closed
theorem c2619tr_closed : every (GhostNGram.checkLocal c2619M c2619S 2) c2619tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22929402527) c2619trl c2619trr (by decide +kernel) c2619trl_closed c2619trr_closed
theorem c2619t_closed : every (GhostNGram.checkLocal c2619M c2619S 2) c2619t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 70465334474) c2619tl c2619tr (by decide +kernel) c2619tl_closed c2619tr_closed
noncomputable def c2619 : VerifiedNonhalting4 := ⟨c2619M,
  GhostNGram.check_neverHalts c2619M c2619S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2619t_closed)⟩
noncomputable def c2620M : Machine 4 := unpackMachine4 23887365377
noncomputable def c2620tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xccc803f1cc0c803320333003cc000c00cf03033000f1
noncomputable def c2620tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcf3f300ccc03f30cfc30ce0c3c83cf20c0383cce
noncomputable def c2620t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3890) c2620tl c2620tr
noncomputable def c2620S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30fc300), (unpackWindows 3 3 2 0x3300), c2620t⟩
theorem c2620tl_closed : every (GhostNGram.checkLocal c2620M c2620S 2) c2620tl.values = true := by
  decide +kernel
theorem c2620tr_closed : every (GhostNGram.checkLocal c2620M c2620S 2) c2620tr.values = true := by
  decide +kernel
theorem c2620t_closed : every (GhostNGram.checkLocal c2620M c2620S 2) c2620t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3890) c2620tl c2620tr (by decide +kernel) c2620tl_closed c2620tr_closed
noncomputable def c2620 : VerifiedNonhalting4 := ⟨c2620M,
  GhostNGram.check_neverHalts c2620M c2620S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2620t_closed)⟩
noncomputable def c2621M : Machine 4 := unpackMachine4 25167365377
noncomputable def c2621tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x81f57d348364001f4924d90007d24e364001f4900001f57714000000006000005dc718000017d5c6000550007d24
noncomputable def c2621tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x2e797d5f4d24d95f57d34e3657d5f4d00085f57d3493647d5f4d38d91f57d342e787d5f4d20d95f57d34
noncomputable def c2621tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2257306615092) c2621tlll c2621tllr
noncomputable def c2621tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x29f5750e0001abb8e08002800050e000b771d438aa480003820000000ca0400038e32810001ab8ca05b248000382
noncomputable def c2621tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xcf1a03eaf2810680fabca6c9a03eaf2800280fabaa0001abea059b26800091ecf1a00024780006afabc2
noncomputable def c2621tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 771061006) c2621tlrl c2621tlrr
noncomputable def c2621tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 771063140) c2621tll c2621tlr
noncomputable def c2621trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x106eafa95e041a03ea579b2680fa95ecf1a03ea57805c80fae566c9babeaf2b3c6eafabca0173abbb95805ceafae56
noncomputable def c2621trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xa7d572ac0556aeea9f000b77572ae4d90000483cf1babea57805ceafabf20154000120f8d90000483
noncomputable def c2621trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1865872812382) c2621trll c2621trlr
noncomputable def c2621trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x81f576eb9364001dbaf8d900076eb2e78001dbac0556afaadf2e787d5daecb9e5f576bb015403eab7e0d900076eb
noncomputable def c2621trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x2e797d5dbae4d95f576ebe3657d5dbac0085f576eb93647d5dbaf8d91f576eb2e787d5dbae0d95f576eb
noncomputable def c2621trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2257306613483) c2621trrl c2621trrr
noncomputable def c2621tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 771054763) c2621trl c2621trr
noncomputable def c2621t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 70576483274) c2621tl c2621tr
noncomputable def c2621S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0xd5f403eafab9f57d5dd771c0038000), (unpackWindows 12 3 5 0x2e7802e78d949b2836400433c6b64d041a02a80028000), c2621t⟩
theorem c2621tlll_closed : every (GhostNGram.checkLocal c2621M c2621S 2) c2621tlll.values = true := by
  decide +kernel
theorem c2621tllr_closed : every (GhostNGram.checkLocal c2621M c2621S 2) c2621tllr.values = true := by
  decide +kernel
theorem c2621tll_closed : every (GhostNGram.checkLocal c2621M c2621S 2) c2621tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2257306615092) c2621tlll c2621tllr (by decide +kernel) c2621tlll_closed c2621tllr_closed
theorem c2621tlrl_closed : every (GhostNGram.checkLocal c2621M c2621S 2) c2621tlrl.values = true := by
  decide +kernel
theorem c2621tlrr_closed : every (GhostNGram.checkLocal c2621M c2621S 2) c2621tlrr.values = true := by
  decide +kernel
theorem c2621tlr_closed : every (GhostNGram.checkLocal c2621M c2621S 2) c2621tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 771061006) c2621tlrl c2621tlrr (by decide +kernel) c2621tlrl_closed c2621tlrr_closed
theorem c2621tl_closed : every (GhostNGram.checkLocal c2621M c2621S 2) c2621tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 771063140) c2621tll c2621tlr (by decide +kernel) c2621tll_closed c2621tlr_closed
theorem c2621trll_closed : every (GhostNGram.checkLocal c2621M c2621S 2) c2621trll.values = true := by
  decide +kernel
theorem c2621trlr_closed : every (GhostNGram.checkLocal c2621M c2621S 2) c2621trlr.values = true := by
  decide +kernel
theorem c2621trl_closed : every (GhostNGram.checkLocal c2621M c2621S 2) c2621trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1865872812382) c2621trll c2621trlr (by decide +kernel) c2621trll_closed c2621trlr_closed
theorem c2621trrl_closed : every (GhostNGram.checkLocal c2621M c2621S 2) c2621trrl.values = true := by
  decide +kernel
theorem c2621trrr_closed : every (GhostNGram.checkLocal c2621M c2621S 2) c2621trrr.values = true := by
  decide +kernel
theorem c2621trr_closed : every (GhostNGram.checkLocal c2621M c2621S 2) c2621trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2257306613483) c2621trrl c2621trrr (by decide +kernel) c2621trrl_closed c2621trrr_closed
theorem c2621tr_closed : every (GhostNGram.checkLocal c2621M c2621S 2) c2621tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 771054763) c2621trl c2621trr (by decide +kernel) c2621trl_closed c2621trr_closed
theorem c2621t_closed : every (GhostNGram.checkLocal c2621M c2621S 2) c2621t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 70576483274) c2621tl c2621tr (by decide +kernel) c2621tl_closed c2621tr_closed
noncomputable def c2621 : VerifiedNonhalting4 := ⟨c2621M,
  GhostNGram.check_neverHalts c2621M c2621S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2621t_closed)⟩
noncomputable def c2622M : Machine 4 := unpackMachine4 4687365397
noncomputable def c2622tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x2aa900003822aa403eeb04aa48000382956a03eeaa400035bb28154aa03eeaa6b5a80fbaa9000a03b7172b550007dc854a0001f7200001daddb8000000006000550007c249554001f7200000003281
noncomputable def c2622tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x5500ed93754a0000247c00280f8bab9554000247c0550000483000076e1c5eb55000091fad6a001d5b952a800756e956a001d5b805b80076e2000a0001438aa90007836001c03b5b880029dad56e
noncomputable def c2622t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2545036559234) c2622tl c2622tr
noncomputable def c2622S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x3b5a03b40038000), (unpackWindows 10 3 5 0x2b5acab554aa554952856aa955402a80028000), c2622t⟩
theorem c2622tl_closed : every (GhostNGram.checkLocal c2622M c2622S 2) c2622tl.values = true := by
  decide +kernel
theorem c2622tr_closed : every (GhostNGram.checkLocal c2622M c2622S 2) c2622tr.values = true := by
  decide +kernel
theorem c2622t_closed : every (GhostNGram.checkLocal c2622M c2622S 2) c2622t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2545036559234) c2622tl c2622tr (by decide +kernel) c2622tl_closed c2622tr_closed
noncomputable def c2622 : VerifiedNonhalting4 := ⟨c2622M,
  GhostNGram.check_neverHalts c2622M c2622S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2622t_closed)⟩
noncomputable def c2623M : Machine 4 := unpackMachine4 8527365397
noncomputable def c2623tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcfcc8f0f2003c73032cf0c833cc33f30c0cc000c00c30333303fcc
noncomputable def c2623tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfccc0f0f330cc333333ccc300e0f03b3ff2ccfc8f3f23ffc8c033
noncomputable def c2623t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64754) c2623tl c2623tr
noncomputable def c2623S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 3 3 2 0x3300), c2623t⟩
theorem c2623tl_closed : every (GhostNGram.checkLocal c2623M c2623S 2) c2623tl.values = true := by
  decide +kernel
theorem c2623tr_closed : every (GhostNGram.checkLocal c2623M c2623S 2) c2623tr.values = true := by
  decide +kernel
theorem c2623t_closed : every (GhostNGram.checkLocal c2623M c2623S 2) c2623t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64754) c2623tl c2623tr (by decide +kernel) c2623tl_closed c2623tr_closed
noncomputable def c2623 : VerifiedNonhalting4 := ⟨c2623M,
  GhostNGram.check_neverHalts c2623M c2623S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2623t_closed)⟩
noncomputable def c2624M : Machine 4 := unpackMachine4 9807365397
noncomputable def c2624tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3031cf30fcc00c4ccc00c00ccc3303cc
noncomputable def c2624tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c8f32fcc8c323cc40f1c3c7c32
noncomputable def c2624tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3121) c2624tll c2624tlr
noncomputable def c2624trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcccfcec0ccf0e3fcbff23038cce
noncomputable def c2624trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf3f30fc33f00f3ccf0f3cfcc30f
noncomputable def c2624tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13107) c2624trl c2624trr
noncomputable def c2624t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c2624tl c2624tr
noncomputable def c2624S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c2624t⟩
theorem c2624tll_closed : every (GhostNGram.checkLocal c2624M c2624S 1) c2624tll.values = true := by
  decide +kernel
theorem c2624tlr_closed : every (GhostNGram.checkLocal c2624M c2624S 1) c2624tlr.values = true := by
  decide +kernel
theorem c2624tl_closed : every (GhostNGram.checkLocal c2624M c2624S 1) c2624tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3121) c2624tll c2624tlr (by decide +kernel) c2624tll_closed c2624tlr_closed
theorem c2624trl_closed : every (GhostNGram.checkLocal c2624M c2624S 1) c2624trl.values = true := by
  decide +kernel
theorem c2624trr_closed : every (GhostNGram.checkLocal c2624M c2624S 1) c2624trr.values = true := by
  decide +kernel
theorem c2624tr_closed : every (GhostNGram.checkLocal c2624M c2624S 1) c2624tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13107) c2624trl c2624trr (by decide +kernel) c2624trl_closed c2624trr_closed
theorem c2624t_closed : every (GhostNGram.checkLocal c2624M c2624S 1) c2624t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c2624tl c2624tr (by decide +kernel) c2624tl_closed c2624tr_closed
noncomputable def c2624 : VerifiedNonhalting4 := ⟨c2624M,
  GhostNGram.check_neverHalts c2624M c2624S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2624t_closed)⟩
noncomputable def c2625M : Machine 4 := unpackMachine4 11087365397
noncomputable def c2625tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xff3033cc03f30cfcc30330cccc000c000f00033003cc
noncomputable def c2625tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf3cb3f320c3c8f0f2030c83c3200fc43032cc0cb3c32
noncomputable def c2625tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c2625tll c2625tlr
noncomputable def c2625trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf338300e0f03830ce0ffcb3ff20cfcb33f23cfc8fff2
noncomputable def c2625trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33c3cc00f3303c0f0f03ccccf33330cc03330cccc3f33
noncomputable def c2625tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49203) c2625trl c2625trr
noncomputable def c2625t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64754) c2625tl c2625tr
noncomputable def c2625S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 3 3 2 0x3300), c2625t⟩
theorem c2625tll_closed : every (GhostNGram.checkLocal c2625M c2625S 2) c2625tll.values = true := by
  decide +kernel
theorem c2625tlr_closed : every (GhostNGram.checkLocal c2625M c2625S 2) c2625tlr.values = true := by
  decide +kernel
theorem c2625tl_closed : every (GhostNGram.checkLocal c2625M c2625S 2) c2625tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c2625tll c2625tlr (by decide +kernel) c2625tll_closed c2625tlr_closed
theorem c2625trl_closed : every (GhostNGram.checkLocal c2625M c2625S 2) c2625trl.values = true := by
  decide +kernel
theorem c2625trr_closed : every (GhostNGram.checkLocal c2625M c2625S 2) c2625trr.values = true := by
  decide +kernel
theorem c2625tr_closed : every (GhostNGram.checkLocal c2625M c2625S 2) c2625tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49203) c2625trl c2625trr (by decide +kernel) c2625trl_closed c2625trr_closed
theorem c2625t_closed : every (GhostNGram.checkLocal c2625M c2625S 2) c2625t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64754) c2625tl c2625tr (by decide +kernel) c2625tl_closed c2625tr_closed
noncomputable def c2625 : VerifiedNonhalting4 := ⟨c2625M,
  GhostNGram.check_neverHalts c2625M c2625S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2625t_closed)⟩
noncomputable def c2626M : Machine 4 := unpackMachine4 16207365397
noncomputable def c2626tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcc0c733cc3cf33f3cc0c33330cc000c0c0ccf033033cc
noncomputable def c2626tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc3cb30323c0c8f0f2ccfc4f3f10c3c730f10cfc7f3f1
noncomputable def c2626tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c2626tll c2626tlr
noncomputable def c2626trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf00ff33333cccff333300cfc0333c038f0cefc3383333
noncomputable def c2626trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3ff3f0fcff3f3f3fcfccf3f30cffc33f03cffcf3f
noncomputable def c2626tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 831) c2626trl c2626trr
noncomputable def c2626t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12302) c2626tl c2626tr
noncomputable def c2626S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0x3f3f30fc300), c2626t⟩
theorem c2626tll_closed : every (GhostNGram.checkLocal c2626M c2626S 2) c2626tll.values = true := by
  decide +kernel
theorem c2626tlr_closed : every (GhostNGram.checkLocal c2626M c2626S 2) c2626tlr.values = true := by
  decide +kernel
theorem c2626tl_closed : every (GhostNGram.checkLocal c2626M c2626S 2) c2626tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c2626tll c2626tlr (by decide +kernel) c2626tll_closed c2626tlr_closed
theorem c2626trl_closed : every (GhostNGram.checkLocal c2626M c2626S 2) c2626trl.values = true := by
  decide +kernel
theorem c2626trr_closed : every (GhostNGram.checkLocal c2626M c2626S 2) c2626trr.values = true := by
  decide +kernel
theorem c2626tr_closed : every (GhostNGram.checkLocal c2626M c2626S 2) c2626tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 831) c2626trl c2626trr (by decide +kernel) c2626trl_closed c2626trr_closed
theorem c2626t_closed : every (GhostNGram.checkLocal c2626M c2626S 2) c2626t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12302) c2626tl c2626tr (by decide +kernel) c2626tl_closed c2626tr_closed
noncomputable def c2626 : VerifiedNonhalting4 := ⟨c2626M,
  GhostNGram.check_neverHalts c2626M c2626S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2626t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part170
