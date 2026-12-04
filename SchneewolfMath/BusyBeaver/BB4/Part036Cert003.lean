import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part036
noncomputable def c552M : Machine 4 := unpackMachine4 9667099467
noncomputable def c552t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccf3f3fff2fccbcf203cc30d00c8f3c0000c3c0007c32
noncomputable def c552S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c552t⟩
theorem c552t_closed : every (GhostNGram.checkLocal c552M c552S 1) c552t.values = true := by
  decide +kernel
noncomputable def c552 : VerifiedNonhalting4 := ⟨c552M,
  GhostNGram.check_neverHalts c552M c552S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c552t_closed)⟩
noncomputable def c553M : Machine 4 := unpackMachine4 9667107467
noncomputable def c553t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccf3f3fff2fccbcf203cc30d00c8f3c0000c3c0007c32
noncomputable def c553S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c553t⟩
theorem c553t_closed : every (GhostNGram.checkLocal c553M c553S 1) c553t.values = true := by
  decide +kernel
noncomputable def c553 : VerifiedNonhalting4 := ⟨c553M,
  GhostNGram.check_neverHalts c553M c553S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c553t_closed)⟩
noncomputable def c554M : Machine 4 := unpackMachine4 9667115467
noncomputable def c554tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc340010034c3c0000c003c00f3c
noncomputable def c554tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f3c0f3333fff2f0cbf32f3c8033
noncomputable def c554t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c554tl c554tr
noncomputable def c554S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c554t⟩
theorem c554tl_closed : every (GhostNGram.checkLocal c554M c554S 1) c554tl.values = true := by
  decide +kernel
theorem c554tr_closed : every (GhostNGram.checkLocal c554M c554S 1) c554tr.values = true := by
  decide +kernel
theorem c554t_closed : every (GhostNGram.checkLocal c554M c554S 1) c554t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c554tl c554tr (by decide +kernel) c554tl_closed c554tr_closed
noncomputable def c554 : VerifiedNonhalting4 := ⟨c554M,
  GhostNGram.check_neverHalts c554M c554S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c554t_closed)⟩
noncomputable def c555M : Machine 4 := unpackMachine4 9667131467
noncomputable def c555t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccf00cbc3203cc0010000cc030f033d
noncomputable def c555S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c555t⟩
theorem c555t_closed : every (GhostNGram.checkLocal c555M c555S 1) c555t.values = true := by
  decide +kernel
noncomputable def c555 : VerifiedNonhalting4 := ⟨c555M,
  GhostNGram.check_neverHalts c555M c555S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c555t_closed)⟩
noncomputable def c556M : Machine 4 := unpackMachine4 9667147467
noncomputable def c556tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0c833d00c80010000c3c3cf0301
noncomputable def c556tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f3cccf0f3fff233cbcf23fc80f3
noncomputable def c556t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c556tl c556tr
noncomputable def c556S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c556t⟩
theorem c556tl_closed : every (GhostNGram.checkLocal c556M c556S 1) c556tl.values = true := by
  decide +kernel
theorem c556tr_closed : every (GhostNGram.checkLocal c556M c556S 1) c556tr.values = true := by
  decide +kernel
theorem c556t_closed : every (GhostNGram.checkLocal c556M c556S 1) c556t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c556tl c556tr (by decide +kernel) c556tl_closed c556tr_closed
noncomputable def c556 : VerifiedNonhalting4 := ⟨c556M,
  GhostNGram.check_neverHalts c556M c556S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c556t_closed)⟩
noncomputable def c557M : Machine 4 := unpackMachine4 9667155467
noncomputable def c557t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333fccf33cfc3203cfcf3fcf433d3cf7c3c0000c3c0004032
noncomputable def c557S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c557t⟩
theorem c557t_closed : every (GhostNGram.checkLocal c557M c557S 1) c557t.values = true := by
  decide +kernel
noncomputable def c557 : VerifiedNonhalting4 := ⟨c557M,
  GhostNGram.check_neverHalts c557M c557S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c557t_closed)⟩
noncomputable def c558M : Machine 4 := unpackMachine4 9667171467
noncomputable def c558t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfcf03ccccff3cbc32fccbff20cf40010c04c3c00000c03cf0032
noncomputable def c558S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c558t⟩
theorem c558t_closed : every (GhostNGram.checkLocal c558M c558S 1) c558t.values = true := by
  decide +kernel
noncomputable def c558 : VerifiedNonhalting4 := ⟨c558M,
  GhostNGram.check_neverHalts c558M c558S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c558t_closed)⟩
noncomputable def c559M : Machine 4 := unpackMachine4 9667179467
noncomputable def c559t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfcf03ccccff3c8332fccbff200c80c10cf4f3c0000c3c0007c32
noncomputable def c559S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c559t⟩
theorem c559t_closed : every (GhostNGram.checkLocal c559M c559S 1) c559t.values = true := by
  decide +kernel
noncomputable def c559 : VerifiedNonhalting4 := ⟨c559M,
  GhostNGram.check_neverHalts c559M c559S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c559t_closed)⟩
noncomputable def c560M : Machine 4 := unpackMachine4 9667195467
noncomputable def c560t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccf3f3fff2fccbcf203cc33d00c8f3c0000c3c0007c32
noncomputable def c560S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c560t⟩
theorem c560t_closed : every (GhostNGram.checkLocal c560M c560S 1) c560t.values = true := by
  decide +kernel
noncomputable def c560 : VerifiedNonhalting4 := ⟨c560M,
  GhostNGram.check_neverHalts c560M c560S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c560t_closed)⟩
noncomputable def c561M : Machine 4 := unpackMachine4 10953443467
noncomputable def c561t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3f3c0f3333fff2fccbcf20c3bc320f04032000400030f0f3c0304332
noncomputable def c561S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c561t⟩
theorem c561t_closed : every (GhostNGram.checkLocal c561M c561S 1) c561t.values = true := by
  decide +kernel
noncomputable def c561 : VerifiedNonhalting4 := ⟨c561M,
  GhostNGram.check_neverHalts c561M c561S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c561t_closed)⟩
noncomputable def c562M : Machine 4 := unpackMachine4 10959843467
noncomputable def c562t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x333c30e03cc0320000c3c0007c32
noncomputable def c562S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c562t⟩
theorem c562t_closed : every (GhostNGram.checkLocal c562M c562S 1) c562t.values = true := by
  decide +kernel
noncomputable def c562 : VerifiedNonhalting4 := ⟨c562M,
  GhostNGram.check_neverHalts c562M c562S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c562t_closed)⟩
noncomputable def c563M : Machine 4 := unpackMachine4 10966243467
noncomputable def c563t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccf3f3c30ef3cbff203cc032f0c8f3c0000c3c0007f32
noncomputable def c563S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c563t⟩
theorem c563t_closed : every (GhostNGram.checkLocal c563M c563S 1) c563t.values = true := by
  decide +kernel
noncomputable def c563 : VerifiedNonhalting4 := ⟨c563M,
  GhostNGram.check_neverHalts c563M c563S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c563t_closed)⟩
noncomputable def c564M : Machine 4 := unpackMachine4 10969443467
noncomputable def c564t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccf3f3c30ef3cbff203cc032f0c8f3c0000c3c0007f32
noncomputable def c564S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c564t⟩
theorem c564t_closed : every (GhostNGram.checkLocal c564M c564S 1) c564t.values = true := by
  decide +kernel
noncomputable def c564 : VerifiedNonhalting4 := ⟨c564M,
  GhostNGram.check_neverHalts c564M c564S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c564t_closed)⟩
noncomputable def c565M : Machine 4 := unpackMachine4 10985443467
noncomputable def c565t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccff0c833e03cccc10000c3c0004032
noncomputable def c565S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c565t⟩
theorem c565t_closed : every (GhostNGram.checkLocal c565M c565S 1) c565t.values = true := by
  decide +kernel
noncomputable def c565 : VerifiedNonhalting4 := ⟨c565M,
  GhostNGram.check_neverHalts c565M c565S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c565t_closed)⟩
noncomputable def c566M : Machine 4 := unpackMachine4 10991843467
noncomputable def c566t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333fccf33cff3e03cfcf30cf8032f0cbc3c0000c3c0004f3e
noncomputable def c566S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c566t⟩
theorem c566t_closed : every (GhostNGram.checkLocal c566M c566S 1) c566t.values = true := by
  decide +kernel
noncomputable def c566 : VerifiedNonhalting4 := ⟨c566M,
  GhostNGram.check_neverHalts c566M c566S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c566t_closed)⟩
noncomputable def c567M : Machine 4 := unpackMachine4 10998243467
noncomputable def c567t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfcf03ccccfffcbf32f3c833e00c80010c04c3c00000c03cf3c32
noncomputable def c567S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c567t⟩
theorem c567t_closed : every (GhostNGram.checkLocal c567M c567S 1) c567t.values = true := by
  decide +kernel
noncomputable def c567 : VerifiedNonhalting4 := ⟨c567M,
  GhostNGram.check_neverHalts c567M c567S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c567t_closed)⟩
noncomputable def c568M : Machine 4 := unpackMachine4 11001443467
noncomputable def c568t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfcf03ccccfffcbf32f3c833ef0c80c100c8f3c0000c3c0004332
noncomputable def c568S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c568t⟩
theorem c568t_closed : every (GhostNGram.checkLocal c568M c568S 1) c568t.values = true := by
  decide +kernel
noncomputable def c568 : VerifiedNonhalting4 := ⟨c568M,
  GhostNGram.check_neverHalts c568M c568S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c568t_closed)⟩
noncomputable def c569M : Machine 4 := unpackMachine4 12227051467
noncomputable def c569tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x323cf00010034f000000c000c00c3c
noncomputable def c569tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f3c30f333c033fccbcf2ffc80f3
noncomputable def c569t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c569tl c569tr
noncomputable def c569S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c569t⟩
theorem c569tl_closed : every (GhostNGram.checkLocal c569M c569S 1) c569tl.values = true := by
  decide +kernel
theorem c569tr_closed : every (GhostNGram.checkLocal c569M c569S 1) c569tr.values = true := by
  decide +kernel
theorem c569t_closed : every (GhostNGram.checkLocal c569M c569S 1) c569t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c569tl c569tr (by decide +kernel) c569tl_closed c569tr_closed
noncomputable def c569 : VerifiedNonhalting4 := ⟨c569M,
  GhostNGram.check_neverHalts c569M c569S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c569t_closed)⟩
noncomputable def c570M : Machine 4 := unpackMachine4 12227059467
noncomputable def c570tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3200043010034c3c0000c003c00f3c
noncomputable def c570tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f3c30f333c033fccbcf2ffc80f3
noncomputable def c570t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c570tl c570tr
noncomputable def c570S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c570t⟩
theorem c570tl_closed : every (GhostNGram.checkLocal c570M c570S 1) c570tl.values = true := by
  decide +kernel
theorem c570tr_closed : every (GhostNGram.checkLocal c570M c570S 1) c570tr.values = true := by
  decide +kernel
theorem c570t_closed : every (GhostNGram.checkLocal c570M c570S 1) c570t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c570tl c570tr (by decide +kernel) c570tl_closed c570tr_closed
noncomputable def c570 : VerifiedNonhalting4 := ⟨c570M,
  GhostNGram.check_neverHalts c570M c570S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c570t_closed)⟩
noncomputable def c571M : Machine 4 := unpackMachine4 12227067467
noncomputable def c571tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c32000400d00c8c3c0000c003c00f3c
noncomputable def c571tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f3c30f333c033fccbcf2ffc80f3
noncomputable def c571t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c571tl c571tr
noncomputable def c571S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c571t⟩
theorem c571tl_closed : every (GhostNGram.checkLocal c571M c571S 1) c571tl.values = true := by
  decide +kernel
theorem c571tr_closed : every (GhostNGram.checkLocal c571M c571S 1) c571tr.values = true := by
  decide +kernel
theorem c571t_closed : every (GhostNGram.checkLocal c571M c571S 1) c571t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c571tl c571tr (by decide +kernel) c571tl_closed c571tr_closed
noncomputable def c571 : VerifiedNonhalting4 := ⟨c571M,
  GhostNGram.check_neverHalts c571M c571S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c571t_closed)⟩
noncomputable def c572M : Machine 4 := unpackMachine4 12227075467
noncomputable def c572t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc3c30cf00cccf032030cc00f300c3400010303430c00000033000c0f00032
noncomputable def c572S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 2 3 2 0xc0), c572t⟩
theorem c572t_closed : every (GhostNGram.checkLocal c572M c572S 2) c572t.values = true := by
  decide +kernel
noncomputable def c572 : VerifiedNonhalting4 := ⟨c572M,
  GhostNGram.check_neverHalts c572M c572S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c572t_closed)⟩
noncomputable def c573M : Machine 4 := unpackMachine4 12227091467
noncomputable def c573tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc80010034c3c0000c003c00f3c
noncomputable def c573tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f3c30f333c033fccbcf2ffc80f3
noncomputable def c573t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c573tl c573tr
noncomputable def c573S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c573t⟩
theorem c573tl_closed : every (GhostNGram.checkLocal c573M c573S 1) c573tl.values = true := by
  decide +kernel
theorem c573tr_closed : every (GhostNGram.checkLocal c573M c573S 1) c573tr.values = true := by
  decide +kernel
theorem c573t_closed : every (GhostNGram.checkLocal c573M c573S 1) c573t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c573tl c573tr (by decide +kernel) c573tl_closed c573tr_closed
noncomputable def c573 : VerifiedNonhalting4 := ⟨c573M,
  GhostNGram.check_neverHalts c573M c573S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c573t_closed)⟩
noncomputable def c574M : Machine 4 := unpackMachine4 12227099467
noncomputable def c574tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc80010034c3c0000c003c00f3c
noncomputable def c574tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f3c30f333c033fccbcf2ffc80f3
noncomputable def c574t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c574tl c574tr
noncomputable def c574S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c574t⟩
theorem c574tl_closed : every (GhostNGram.checkLocal c574M c574S 1) c574tl.values = true := by
  decide +kernel
theorem c574tr_closed : every (GhostNGram.checkLocal c574M c574S 1) c574tr.values = true := by
  decide +kernel
theorem c574t_closed : every (GhostNGram.checkLocal c574M c574S 1) c574t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c574tl c574tr (by decide +kernel) c574tl_closed c574tr_closed
noncomputable def c574 : VerifiedNonhalting4 := ⟨c574M,
  GhostNGram.check_neverHalts c574M c574S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c574t_closed)⟩
noncomputable def c575M : Machine 4 := unpackMachine4 12227107467
noncomputable def c575tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc80010034c3c0000c003c00f3c
noncomputable def c575tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f3c30f333c033fccbcf2ffc80f3
noncomputable def c575t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c575tl c575tr
noncomputable def c575S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c575t⟩
theorem c575tl_closed : every (GhostNGram.checkLocal c575M c575S 1) c575tl.values = true := by
  decide +kernel
theorem c575tr_closed : every (GhostNGram.checkLocal c575M c575S 1) c575tr.values = true := by
  decide +kernel
theorem c575t_closed : every (GhostNGram.checkLocal c575M c575S 1) c575t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c575tl c575tr (by decide +kernel) c575tl_closed c575tr_closed
noncomputable def c575 : VerifiedNonhalting4 := ⟨c575M,
  GhostNGram.check_neverHalts c575M c575S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c575t_closed)⟩
noncomputable def c576M : Machine 4 := unpackMachine4 12227155467
noncomputable def c576tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xbddb294b520004e252d48bdda000ab10004ca52d4805db294b522f768007d38bdda002f4e00048044a9c00000000402f768000a9cbdda0002ab01768051d38
noncomputable def c576tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2f76816ed60001228bb580176add8d48bddab763522f7680eed60bddaec4b5201769dd8d48bddb894b520004bb12d4805daec4b522f769dd8d48
noncomputable def c576tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 100632177992) c576tlll c576tllr
noncomputable def c576tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xbdeeb76aed400b8a3abb505ee776aed6f7b9ddabb505eeb76aed6f7b80fabb505ee05eaed4000625aba50001176ae940004a5aba505ee03eaed6f7b817abb5
noncomputable def c576tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x44382bb6a000162817bbb1abb5bdeeec6aed6eda800038205ef896aed6f7be25abb505ef296aed6f7bca5abb5002f896aed400bbb1abb5
noncomputable def c576tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3164974005) c576tlrl c576tlrr
noncomputable def c576tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 8705) c576tll c576tlr
noncomputable def c576trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xbdda002dd5c004805175705ee05bb0def7b816ec37bdda001dd5c0000a2ec2705ee03bb0dc00062524830000221d20c0004a524830001176120ef7b80eec37
noncomputable def c576trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x17bbb1295fbdeeec4a57ef7be25295f0000ec4a57c00bbb1295f0001894a57c00be25295f002f294a57c17bca5295fbdef294a57c17be25295f
noncomputable def c576trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 77932895) c576trll c576trlr
noncomputable def c576trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x5ee0145bac00bca526ebbdee03b9baef7b816e6eb002e28b9baef7badd895fbdee001dbac00badd895f05ee776257ef7b9dd895f05eeb76257ef7b800b6eb
noncomputable def c576trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x17badd86ebbdeeb761baef7bbb126eb05ee7761baef7b9dd86ebbdef8949bac00bbb126ebbdef2949bac00be2526eb05ef8949bac17bbb126eb
noncomputable def c576trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 101949187819) c576trrl c576trrr
noncomputable def c576tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3118303583) c576trl c576trr
noncomputable def c576t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 41473288338) c576tl c576tr
noncomputable def c576S : GhostNGram.Certificate 4 := ⟨(unpackWindows 14 3 5 0x16ec1dd87625894a5290051145c05b8077000b000e01100010000), (unpackWindows 6 3 5 0x2f7b82f7002f7bb40048000), c576t⟩
theorem c576tlll_closed : every (GhostNGram.checkLocal c576M c576S 2) c576tlll.values = true := by
  decide +kernel
theorem c576tllr_closed : every (GhostNGram.checkLocal c576M c576S 2) c576tllr.values = true := by
  decide +kernel
theorem c576tll_closed : every (GhostNGram.checkLocal c576M c576S 2) c576tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 100632177992) c576tlll c576tllr (by decide +kernel) c576tlll_closed c576tllr_closed
theorem c576tlrl_closed : every (GhostNGram.checkLocal c576M c576S 2) c576tlrl.values = true := by
  decide +kernel
theorem c576tlrr_closed : every (GhostNGram.checkLocal c576M c576S 2) c576tlrr.values = true := by
  decide +kernel
theorem c576tlr_closed : every (GhostNGram.checkLocal c576M c576S 2) c576tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3164974005) c576tlrl c576tlrr (by decide +kernel) c576tlrl_closed c576tlrr_closed
theorem c576tl_closed : every (GhostNGram.checkLocal c576M c576S 2) c576tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 8705) c576tll c576tlr (by decide +kernel) c576tll_closed c576tlr_closed
theorem c576trll_closed : every (GhostNGram.checkLocal c576M c576S 2) c576trll.values = true := by
  decide +kernel
theorem c576trlr_closed : every (GhostNGram.checkLocal c576M c576S 2) c576trlr.values = true := by
  decide +kernel
theorem c576trl_closed : every (GhostNGram.checkLocal c576M c576S 2) c576trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 77932895) c576trll c576trlr (by decide +kernel) c576trll_closed c576trlr_closed
theorem c576trrl_closed : every (GhostNGram.checkLocal c576M c576S 2) c576trrl.values = true := by
  decide +kernel
theorem c576trrr_closed : every (GhostNGram.checkLocal c576M c576S 2) c576trrr.values = true := by
  decide +kernel
theorem c576trr_closed : every (GhostNGram.checkLocal c576M c576S 2) c576trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 101949187819) c576trrl c576trrr (by decide +kernel) c576trrl_closed c576trrr_closed
theorem c576tr_closed : every (GhostNGram.checkLocal c576M c576S 2) c576tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3118303583) c576trl c576trr (by decide +kernel) c576trl_closed c576trr_closed
theorem c576t_closed : every (GhostNGram.checkLocal c576M c576S 2) c576t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 41473288338) c576tl c576tr (by decide +kernel) c576tl_closed c576tr_closed
noncomputable def c576 : VerifiedNonhalting4 := ⟨c576M,
  GhostNGram.check_neverHalts c576M c576S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c576t_closed)⟩
noncomputable def c577M : Machine 4 := unpackMachine4 12227171467
noncomputable def c577tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3d3cf00010c040c00000c003c00c3c
noncomputable def c577tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcf03cc30f333fff2f0cbf32f3c8033
noncomputable def c577t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c577tl c577tr
noncomputable def c577S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c577t⟩
theorem c577tl_closed : every (GhostNGram.checkLocal c577M c577S 1) c577tl.values = true := by
  decide +kernel
theorem c577tr_closed : every (GhostNGram.checkLocal c577M c577S 1) c577tr.values = true := by
  decide +kernel
theorem c577t_closed : every (GhostNGram.checkLocal c577M c577S 1) c577t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c577tl c577tr (by decide +kernel) c577tl_closed c577tr_closed
noncomputable def c577 : VerifiedNonhalting4 := ⟨c577M,
  GhostNGram.check_neverHalts c577M c577S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c577t_closed)⟩
noncomputable def c578M : Machine 4 := unpackMachine4 12227179467
noncomputable def c578tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3200040c100f4c3c0000c003c00f3c
noncomputable def c578tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcf03cc30f333fff20ccbf32f3c8033
noncomputable def c578t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c578tl c578tr
noncomputable def c578S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c578t⟩
theorem c578tl_closed : every (GhostNGram.checkLocal c578M c578S 1) c578tl.values = true := by
  decide +kernel
theorem c578tr_closed : every (GhostNGram.checkLocal c578M c578S 1) c578tr.values = true := by
  decide +kernel
theorem c578t_closed : every (GhostNGram.checkLocal c578M c578S 1) c578t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c578tl c578tr (by decide +kernel) c578tl_closed c578tr_closed
noncomputable def c578 : VerifiedNonhalting4 := ⟨c578M,
  GhostNGram.check_neverHalts c578M c578S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c578t_closed)⟩
noncomputable def c579M : Machine 4 := unpackMachine4 12227195467
noncomputable def c579tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc800100f4c3c0000c003c00f3c
noncomputable def c579tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f3c30f333c033fccbcf2ffc80f3
noncomputable def c579t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c579tl c579tr
noncomputable def c579S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c579t⟩
theorem c579tl_closed : every (GhostNGram.checkLocal c579M c579S 1) c579tl.values = true := by
  decide +kernel
theorem c579tr_closed : every (GhostNGram.checkLocal c579M c579S 1) c579tr.values = true := by
  decide +kernel
theorem c579t_closed : every (GhostNGram.checkLocal c579M c579S 1) c579t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c579tl c579tr (by decide +kernel) c579tl_closed c579tr_closed
noncomputable def c579 : VerifiedNonhalting4 := ⟨c579M,
  GhostNGram.check_neverHalts c579M c579S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c579t_closed)⟩
noncomputable def c580M : Machine 4 := unpackMachine4 16067099467
noncomputable def c580t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33fc032f0c80f30034c0d0000c3c0007c0d
noncomputable def c580S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c580t⟩
theorem c580t_closed : every (GhostNGram.checkLocal c580M c580S 1) c580t.values = true := by
  decide +kernel
noncomputable def c580 : VerifiedNonhalting4 := ⟨c580M,
  GhostNGram.check_neverHalts c580M c580S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c580t_closed)⟩
noncomputable def c581M : Machine 4 := unpackMachine4 16067179467
noncomputable def c581tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff7f3d33f7cfd00043c10000c3c3cf3c3d
noncomputable def c581tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fffff203cccff0ccbf32fff4032f0cbcf2
noncomputable def c581t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c581tl c581tr
noncomputable def c581S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c581t⟩
theorem c581tl_closed : every (GhostNGram.checkLocal c581M c581S 1) c581tl.values = true := by
  decide +kernel
theorem c581tr_closed : every (GhostNGram.checkLocal c581M c581S 1) c581tr.values = true := by
  decide +kernel
theorem c581t_closed : every (GhostNGram.checkLocal c581M c581S 1) c581t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c581tl c581tr (by decide +kernel) c581tl_closed c581tr_closed
noncomputable def c581 : VerifiedNonhalting4 := ⟨c581M,
  GhostNGram.check_neverHalts c581M c581S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c581t_closed)⟩
noncomputable def c582M : Machine 4 := unpackMachine4 18627091467
noncomputable def c582tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x320004c0df034c3c0003c0000f3c3c
noncomputable def c582tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3fc0ff33fcc3ff0cbc3303cfc3f
noncomputable def c582t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c582tl c582tr
noncomputable def c582S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c582t⟩
theorem c582tl_closed : every (GhostNGram.checkLocal c582M c582S 1) c582tl.values = true := by
  decide +kernel
theorem c582tr_closed : every (GhostNGram.checkLocal c582M c582S 1) c582tr.values = true := by
  decide +kernel
theorem c582t_closed : every (GhostNGram.checkLocal c582M c582S 1) c582t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c582tl c582tr (by decide +kernel) c582tl_closed c582tr_closed
noncomputable def c582 : VerifiedNonhalting4 := ⟨c582M,
  GhostNGram.check_neverHalts c582M c582S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c582t_closed)⟩
noncomputable def c583M : Machine 4 := unpackMachine4 18627099467
noncomputable def c583t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33ffcff03cfc32f0cfc3ff03400d3034c3c0003c000004032
noncomputable def c583S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c583t⟩
theorem c583t_closed : every (GhostNGram.checkLocal c583M c583S 1) c583t.values = true := by
  decide +kernel
noncomputable def c583 : VerifiedNonhalting4 := ⟨c583M,
  GhostNGram.check_neverHalts c583M c583S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c583t_closed)⟩
noncomputable def c584M : Machine 4 := unpackMachine4 18627179467
noncomputable def c584tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30fd03f04f03dfc0f43f3c00003f0000c0f00001
noncomputable def c584tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3fff40ffd0fff4f3fdfc3f403fd0cff7f3fd
noncomputable def c584tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61693) c584tll c584tlr
noncomputable def c584trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33cff033003ccf3f2000c8f03203cc8fff2
noncomputable def c584trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xffffc3fff3fffcf3fffc0fc30fffc3fff3ff
noncomputable def c584tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61503) c584trl c584trr
noncomputable def c584t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 262141) c584tl c584tr
noncomputable def c584S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x3f3c3f00), (unpackWindows 4 3 2 0xfcf0c0), c584t⟩
theorem c584tll_closed : every (GhostNGram.checkLocal c584M c584S 2) c584tll.values = true := by
  decide +kernel
theorem c584tlr_closed : every (GhostNGram.checkLocal c584M c584S 2) c584tlr.values = true := by
  decide +kernel
theorem c584tl_closed : every (GhostNGram.checkLocal c584M c584S 2) c584tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61693) c584tll c584tlr (by decide +kernel) c584tll_closed c584tlr_closed
theorem c584trl_closed : every (GhostNGram.checkLocal c584M c584S 2) c584trl.values = true := by
  decide +kernel
theorem c584trr_closed : every (GhostNGram.checkLocal c584M c584S 2) c584trr.values = true := by
  decide +kernel
theorem c584tr_closed : every (GhostNGram.checkLocal c584M c584S 2) c584tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61503) c584trl c584trr (by decide +kernel) c584trl_closed c584trr_closed
theorem c584t_closed : every (GhostNGram.checkLocal c584M c584S 2) c584t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 262141) c584tl c584tr (by decide +kernel) c584tl_closed c584tr_closed
noncomputable def c584 : VerifiedNonhalting4 := ⟨c584M,
  GhostNGram.check_neverHalts c584M c584S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c584t_closed)⟩
noncomputable def c585M : Machine 4 := unpackMachine4 21196643467
noncomputable def c585t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xcc3fcc0f30c3ff30ce3003830ce003cf003200004003200ff000000c0f3303c30ff0f032
noncomputable def c585S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0xcc3300), c585t⟩
theorem c585t_closed : every (GhostNGram.checkLocal c585M c585S 2) c585t.values = true := by
  decide +kernel
noncomputable def c585 : VerifiedNonhalting4 := ⟨c585M,
  GhostNGram.check_neverHalts c585M c585S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c585t_closed)⟩
noncomputable def c586M : Machine 4 := unpackMachine4 21206243467
noncomputable def c586tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0c80010c040320cf0f3c00003c030f03fc
noncomputable def c586tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ffc0f333fc3ffffc8cce33cbcf23fc8fce
noncomputable def c586t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c586tl c586tr
noncomputable def c586S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c586t⟩
theorem c586tl_closed : every (GhostNGram.checkLocal c586M c586S 1) c586tl.values = true := by
  decide +kernel
theorem c586tr_closed : every (GhostNGram.checkLocal c586M c586S 1) c586tr.values = true := by
  decide +kernel
theorem c586t_closed : every (GhostNGram.checkLocal c586M c586S 1) c586t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c586tl c586tr (by decide +kernel) c586tl_closed c586tr_closed
noncomputable def c586 : VerifiedNonhalting4 := ⟨c586M,
  GhostNGram.check_neverHalts c586M c586S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c586t_closed)⟩
noncomputable def c587M : Machine 4 := unpackMachine4 21212643467
noncomputable def c587t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ffc0f333fccceffc830e3f3bf3200cbc320ff000030f0f3c0007cf2
noncomputable def c587S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c587t⟩
theorem c587t_closed : every (GhostNGram.checkLocal c587M c587S 1) c587t.values = true := by
  decide +kernel
noncomputable def c587 : VerifiedNonhalting4 := ⟨c587M,
  GhostNGram.check_neverHalts c587M c587S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c587t_closed)⟩
noncomputable def c588M : Machine 4 := unpackMachine4 21215843467
noncomputable def c588tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c32000430100c8f3c00000c030f03fc
noncomputable def c588tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffc33f33fcfcef3cbff233380f3
noncomputable def c588t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c588tl c588tr
noncomputable def c588S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c588t⟩
theorem c588tl_closed : every (GhostNGram.checkLocal c588M c588S 1) c588tl.values = true := by
  decide +kernel
theorem c588tr_closed : every (GhostNGram.checkLocal c588M c588S 1) c588tr.values = true := by
  decide +kernel
theorem c588t_closed : every (GhostNGram.checkLocal c588M c588S 1) c588t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c588tl c588tr (by decide +kernel) c588tl_closed c588tr_closed
noncomputable def c588 : VerifiedNonhalting4 := ⟨c588M,
  GhostNGram.check_neverHalts c588M c588S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c588t_closed)⟩
noncomputable def c589M : Machine 4 := unpackMachine4 21222243467
noncomputable def c589t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33ffcfff3fbc3233f80f30004ffcfff3c3c0000c3c0ff0032
noncomputable def c589S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c589t⟩
theorem c589t_closed : every (GhostNGram.checkLocal c589M c589S 1) c589t.values = true := by
  decide +kernel
noncomputable def c589 : VerifiedNonhalting4 := ⟨c589M,
  GhostNGram.check_neverHalts c589M c589S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c589t_closed)⟩
noncomputable def c590M : Machine 4 := unpackMachine4 21228643467
noncomputable def c590t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33ffcfff3fbc3e33f80f300cbffc00043fc0000c3c3ff3c32
noncomputable def c590S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c590t⟩
theorem c590t_closed : every (GhostNGram.checkLocal c590M c590S 1) c590t.values = true := by
  decide +kernel
noncomputable def c590 : VerifiedNonhalting4 := ⟨c590M,
  GhostNGram.check_neverHalts c590M c590S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c590t_closed)⟩
noncomputable def c591M : Machine 4 := unpackMachine4 21238243467
noncomputable def c591t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfff0c8cfe03cc0010000c3c0ff0032
noncomputable def c591S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c591t⟩
theorem c591t_closed : every (GhostNGram.checkLocal c591M c591S 1) c591t.values = true := by
  decide +kernel
noncomputable def c591 : VerifiedNonhalting4 := ⟨c591M,
  GhostNGram.check_neverHalts c591M c591S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c591t_closed)⟩
noncomputable def c592M : Machine 4 := unpackMachine4 21244643467
noncomputable def c592tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f20004032f0c83fc0000c3c33f0ffc
noncomputable def c592tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33fc0f30fccffe33fbcfe0ffbffe
noncomputable def c592t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c592tl c592tr
noncomputable def c592S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c592t⟩
theorem c592tl_closed : every (GhostNGram.checkLocal c592M c592S 1) c592tl.values = true := by
  decide +kernel
theorem c592tr_closed : every (GhostNGram.checkLocal c592M c592S 1) c592tr.values = true := by
  decide +kernel
theorem c592t_closed : every (GhostNGram.checkLocal c592M c592S 1) c592t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c592tl c592tr (by decide +kernel) c592tl_closed c592tr_closed
noncomputable def c592 : VerifiedNonhalting4 := ⟨c592M,
  GhostNGram.check_neverHalts c592M c592S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c592t_closed)⟩
noncomputable def c593M : Machine 4 := unpackMachine4 21247843467
noncomputable def c593tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c32000430100c8f3c00003c030f03fc
noncomputable def c593tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffccff0ffcffef3cbff233f80f3
noncomputable def c593t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c593tl c593tr
noncomputable def c593S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c593t⟩
theorem c593tl_closed : every (GhostNGram.checkLocal c593M c593S 1) c593tl.values = true := by
  decide +kernel
theorem c593tr_closed : every (GhostNGram.checkLocal c593M c593S 1) c593tr.values = true := by
  decide +kernel
theorem c593t_closed : every (GhostNGram.checkLocal c593M c593S 1) c593t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c593tl c593tr (by decide +kernel) c593tl_closed c593tr_closed
noncomputable def c593 : VerifiedNonhalting4 := ⟨c593M,
  GhostNGram.check_neverHalts c593M c593S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c593t_closed)⟩
noncomputable def c594M : Machine 4 := unpackMachine4 22467059467
noncomputable def c594t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33fc032f0c80f300340cd0000c3c00043cd
noncomputable def c594S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c594t⟩
theorem c594t_closed : every (GhostNGram.checkLocal c594M c594S 1) c594t.values = true := by
  decide +kernel
noncomputable def c594 : VerifiedNonhalting4 := ⟨c594M,
  GhostNGram.check_neverHalts c594M c594S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c594t_closed)⟩
noncomputable def c595M : Machine 4 := unpackMachine4 22467075467
noncomputable def c595tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0c83cd00c80010000c3c3cf03c1
noncomputable def c595tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffccff0ffc0f3fccbcf2ffc80ff
noncomputable def c595t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c595tl c595tr
noncomputable def c595S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c595t⟩
theorem c595tl_closed : every (GhostNGram.checkLocal c595M c595S 1) c595tl.values = true := by
  decide +kernel
theorem c595tr_closed : every (GhostNGram.checkLocal c595M c595S 1) c595tr.values = true := by
  decide +kernel
theorem c595t_closed : every (GhostNGram.checkLocal c595M c595S 1) c595t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c595tl c595tr (by decide +kernel) c595tl_closed c595tr_closed
noncomputable def c595 : VerifiedNonhalting4 := ⟨c595M,
  GhostNGram.check_neverHalts c595M c595S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c595t_closed)⟩
noncomputable def c596M : Machine 4 := unpackMachine4 22467091467
noncomputable def c596t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33fcfffffcbf32f3c80f300c80010f34c3c00003003cf3c32
noncomputable def c596S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c596t⟩
theorem c596t_closed : every (GhostNGram.checkLocal c596M c596S 1) c596t.values = true := by
  decide +kernel
noncomputable def c596 : VerifiedNonhalting4 := ⟨c596M,
  GhostNGram.check_neverHalts c596M c596S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c596t_closed)⟩
noncomputable def c597M : Machine 4 := unpackMachine4 22467099467
noncomputable def c597t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33fcfffffcbf32f3c80f300c83010f34f3c0000c3c0007c32
noncomputable def c597S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c597t⟩
theorem c597t_closed : every (GhostNGram.checkLocal c597M c597S 1) c597t.values = true := by
  decide +kernel
noncomputable def c597 : VerifiedNonhalting4 := ⟨c597M,
  GhostNGram.check_neverHalts c597M c597S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c597t_closed)⟩
noncomputable def c598M : Machine 4 := unpackMachine4 22467107467
noncomputable def c598t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33fcfffffcbf32f3c80f3f0c83cd00c8f3c0000c3c0004332
noncomputable def c598S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c598t⟩
theorem c598t_closed : every (GhostNGram.checkLocal c598M c598S 1) c598t.values = true := by
  decide +kernel
noncomputable def c598 : VerifiedNonhalting4 := ⟨c598M,
  GhostNGram.check_neverHalts c598M c598S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c598t_closed)⟩
noncomputable def c599M : Machine 4 := unpackMachine4 22467115467
noncomputable def c599tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc34f3c000400d3300fc00000c003c00c3c
noncomputable def c599tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ffc33303cccfff3cbff200cbc32fcc8033
noncomputable def c599t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c599tl c599tr
noncomputable def c599S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c599t⟩
theorem c599tl_closed : every (GhostNGram.checkLocal c599M c599S 1) c599tl.values = true := by
  decide +kernel
theorem c599tr_closed : every (GhostNGram.checkLocal c599M c599S 1) c599tr.values = true := by
  decide +kernel
theorem c599t_closed : every (GhostNGram.checkLocal c599M c599S 1) c599t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c599tl c599tr (by decide +kernel) c599tl_closed c599tr_closed
noncomputable def c599 : VerifiedNonhalting4 := ⟨c599M,
  GhostNGram.check_neverHalts c599M c599S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c599t_closed)⟩
noncomputable def c600M : Machine 4 := unpackMachine4 22467155467
noncomputable def c600t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33ffc3203cc3fd0000c3c0004032
noncomputable def c600S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c600t⟩
theorem c600t_closed : every (GhostNGram.checkLocal c600M c600S 1) c600t.values = true := by
  decide +kernel
noncomputable def c600 : VerifiedNonhalting4 := ⟨c600M,
  GhostNGram.check_neverHalts c600M c600S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c600t_closed)⟩
noncomputable def c601M : Machine 4 := unpackMachine4 22467171467
noncomputable def c601t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfff03cccfff3cbc32fccbff20ff40010c04c3c00003c03cf0032
noncomputable def c601S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c601t⟩
theorem c601t_closed : every (GhostNGram.checkLocal c601M c601S 1) c601t.values = true := by
  decide +kernel
noncomputable def c601 : VerifiedNonhalting4 := ⟨c601M,
  GhostNGram.check_neverHalts c601M c601S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c601t_closed)⟩
noncomputable def c602M : Machine 4 := unpackMachine4 22467179467
noncomputable def c602t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfff03cccfff3c8332fccbff200c83c10ff4f3c0000c3c0007c32
noncomputable def c602S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c602t⟩
theorem c602t_closed : every (GhostNGram.checkLocal c602M c602S 1) c602t.values = true := by
  decide +kernel
noncomputable def c602 : VerifiedNonhalting4 := ⟨c602M,
  GhostNGram.check_neverHalts c602M c602S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c602t_closed)⟩
noncomputable def c603M : Machine 4 := unpackMachine4 23759843467
noncomputable def c603tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3c33803ce03fc803f23cfc8fff23c0c80001000c833fc00000303c0fff0f0f2
noncomputable def c603tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf3ffc3fff0cffc03fff0ffc0ffff03ffc03f003fc00f303f38ffce03fcc30ff
noncomputable def c603t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62414) c603tl c603tr
noncomputable def c603S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c603t⟩
theorem c603tl_closed : every (GhostNGram.checkLocal c603M c603S 2) c603tl.values = true := by
  decide +kernel
theorem c603tr_closed : every (GhostNGram.checkLocal c603M c603S 2) c603tr.values = true := by
  decide +kernel
theorem c603t_closed : every (GhostNGram.checkLocal c603M c603S 2) c603t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62414) c603tl c603tr (by decide +kernel) c603tl_closed c603tr_closed
noncomputable def c603 : VerifiedNonhalting4 := ⟨c603M,
  GhostNGram.check_neverHalts c603M c603S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c603t_closed)⟩
noncomputable def c604M : Machine 4 := unpackMachine4 23766243467
noncomputable def c604t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33fcfff0f3bcf2ffc80f3f0c800100c8c3c00003003cf3f32
noncomputable def c604S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c604t⟩
theorem c604t_closed : every (GhostNGram.checkLocal c604M c604S 1) c604t.values = true := by
  decide +kernel
noncomputable def c604 : VerifiedNonhalting4 := ⟨c604M,
  GhostNGram.check_neverHalts c604M c604S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c604t_closed)⟩
noncomputable def c605M : Machine 4 := unpackMachine4 23769443467
noncomputable def c605t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33fcfff0f3bcf2ffc80f3f0c830100c8f3c0000c3c0007f32
noncomputable def c605S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c605t⟩
theorem c605t_closed : every (GhostNGram.checkLocal c605M c605S 1) c605t.values = true := by
  decide +kernel
noncomputable def c605 : VerifiedNonhalting4 := ⟨c605M,
  GhostNGram.check_neverHalts c605M c605S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c605t_closed)⟩
noncomputable def c606M : Machine 4 := unpackMachine4 23791843467
noncomputable def c606t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33fc3fe03cc0320000c3c0007c32
noncomputable def c606S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c606t⟩
theorem c606t_closed : every (GhostNGram.checkLocal c606M c606S 1) c606t.values = true := by
  decide +kernel
noncomputable def c606 : VerifiedNonhalting4 := ⟨c606M,
  GhostNGram.check_neverHalts c606M c606S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c606t_closed)⟩
noncomputable def c607M : Machine 4 := unpackMachine4 23798243467
noncomputable def c607t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfff03cccffffcbf32f3c83fe00c80010c04c3c00003c03cf3c32
noncomputable def c607S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c607t⟩
theorem c607t_closed : every (GhostNGram.checkLocal c607M c607S 1) c607t.values = true := by
  decide +kernel
noncomputable def c607 : VerifiedNonhalting4 := ⟨c607M,
  GhostNGram.check_neverHalts c607M c607S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c607t_closed)⟩
noncomputable def c608M : Machine 4 := unpackMachine4 23801443467
noncomputable def c608t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfff03cccffffcbf32f3c83fef0c83c100c8f3c0000c3c0004332
noncomputable def c608S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c608t⟩
theorem c608t_closed : every (GhostNGram.checkLocal c608M c608S 1) c608t.values = true := by
  decide +kernel
noncomputable def c608 : VerifiedNonhalting4 := ⟨c608M,
  GhostNGram.check_neverHalts c608M c608S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c608t_closed)⟩
noncomputable def c609M : Machine 4 := unpackMachine4 25039843467
noncomputable def c609tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xae6a03b73d0004b6edcdc4e6a03b73d139a8002ccc00000000400004804489cae6a000333000489edcdc
noncomputable def c609tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x2620009e480000044382cd7200016280000002201ae6a05b73d139ab6edcf4ae6adbb73d335c8000382
noncomputable def c609tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1347144834292) c609tlll c609tllr
noncomputable def c609tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x4e74000a6fc00036edba7ae7400026beb9d000099f0000f6dd20c0005db7483000027b6e9f35cddb7d36cd72b6df4d809cddb7d36cd7276df4db35c800bd360272013f4d809c9db7d360272b6df4d80000887483
noncomputable def c609tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3529523625270) c609tll c609tlr
noncomputable def c609trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0xae6a002db9eb9a80076e74e6a002db9eb9d36ededfae7405b7b7d39d36ededf4e6a001db9eb9d00ededfcd72dbb6f5d39d00ededfcd7205b6f5c09c80edbd7cd7203b6f5c09c816dbd70272dbb6f5d39d016dedf
noncomputable def c609trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0xcd7376f6baf35cadbdaeb027376f6baf35c9dbdaeb0272014ebac09c9dbdaeb0272b6f6baeb9addb76e7001376ddb9d39addb76e74e6ab6ddb9d39a9db76e7ae6a76ddb9c004adb76e7ae6ab6ddb9f35c8013aeb
noncomputable def c609tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1239119591) c609trl c609trr
noncomputable def c609t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1208284871) c609tl c609tr
noncomputable def c609S : GhostNGram.Certificate 4 := ⟨(unpackWindows 13 3 5 0x5db75b6e76dc027b6ed13da05b4076800b000e01100010000), (unpackWindows 6 3 5 0x335c8139ae6a9cd40048000), c609t⟩
theorem c609tlll_closed : every (GhostNGram.checkLocal c609M c609S 2) c609tlll.values = true := by
  decide +kernel
theorem c609tllr_closed : every (GhostNGram.checkLocal c609M c609S 2) c609tllr.values = true := by
  decide +kernel
theorem c609tll_closed : every (GhostNGram.checkLocal c609M c609S 2) c609tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1347144834292) c609tlll c609tllr (by decide +kernel) c609tlll_closed c609tllr_closed
theorem c609tlr_closed : every (GhostNGram.checkLocal c609M c609S 2) c609tlr.values = true := by
  decide +kernel
theorem c609tl_closed : every (GhostNGram.checkLocal c609M c609S 2) c609tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3529523625270) c609tll c609tlr (by decide +kernel) c609tll_closed c609tlr_closed
theorem c609trl_closed : every (GhostNGram.checkLocal c609M c609S 2) c609trl.values = true := by
  decide +kernel
theorem c609trr_closed : every (GhostNGram.checkLocal c609M c609S 2) c609trr.values = true := by
  decide +kernel
theorem c609tr_closed : every (GhostNGram.checkLocal c609M c609S 2) c609tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1239119591) c609trl c609trr (by decide +kernel) c609trl_closed c609trr_closed
theorem c609t_closed : every (GhostNGram.checkLocal c609M c609S 2) c609t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1208284871) c609tl c609tr (by decide +kernel) c609tl_closed c609tr_closed
noncomputable def c609 : VerifiedNonhalting4 := ⟨c609M,
  GhostNGram.check_neverHalts c609M c609S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c609t_closed)⟩
noncomputable def c610M : Machine 4 := unpackMachine4 25062243467
noncomputable def c610tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x489edbd40012d9b6f5137cb66dbcc4df205b6f3337c816dbcccdf2d9b6f3137c80028bc4df203b6f30004804489c0000000040337c800089ccdf200022b337c80edbcc
noncomputable def c610tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xbe6eb6cf2d809bcdb3cb6026e76cf2daf9b9db3cb6026eb6cf2daf9b8007cb6be6e002f2daf98800058abe620000e08000004438202620009e4809b804fcb6
noncomputable def c610tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 8705) c610tll c610tlr
noncomputable def c610trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x1276cdb7d37c9db36df4df2002db1f37c800b6c70012013db1c000366daa74df2001db1c0004db54830000221d20c0003db5483000027b6a9f37c80076c7
noncomputable def c610trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x26ed9b679ef9bb66d9e7be6e03b679c09b816d9e7be6e05b679d37ccdb36dfcdf336cdb7f37cadb36df0012b6cdb7d37cadb36df001336cdb7c09b80ed9e7
noncomputable def c610tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3538144671455) c610trl c610trr
noncomputable def c610t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3271638596790) c610tl c610tr
noncomputable def c610S : GhostNGram.Certificate 4 := ⟨(unpackWindows 13 3 5 0x4db35b6676cc027b66d13da05b4076800b000e01100010000), (unpackWindows 6 3 5 0x337ca6f9be6e04dc0048000), c610t⟩
theorem c610tll_closed : every (GhostNGram.checkLocal c610M c610S 2) c610tll.values = true := by
  decide +kernel
theorem c610tlr_closed : every (GhostNGram.checkLocal c610M c610S 2) c610tlr.values = true := by
  decide +kernel
theorem c610tl_closed : every (GhostNGram.checkLocal c610M c610S 2) c610tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 8705) c610tll c610tlr (by decide +kernel) c610tll_closed c610tlr_closed
theorem c610trl_closed : every (GhostNGram.checkLocal c610M c610S 2) c610trl.values = true := by
  decide +kernel
theorem c610trr_closed : every (GhostNGram.checkLocal c610M c610S 2) c610trr.values = true := by
  decide +kernel
theorem c610tr_closed : every (GhostNGram.checkLocal c610M c610S 2) c610tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3538144671455) c610trl c610trr (by decide +kernel) c610trl_closed c610trr_closed
theorem c610t_closed : every (GhostNGram.checkLocal c610M c610S 2) c610t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3271638596790) c610tl c610tr (by decide +kernel) c610tl_closed c610tr_closed
noncomputable def c610 : VerifiedNonhalting4 := ⟨c610M,
  GhostNGram.check_neverHalts c610M c610S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c610t_closed)⟩
noncomputable def c611M : Machine 4 := unpackMachine4 25071843467
noncomputable def c611tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3cc0ff33c3f8f3fe3fff80001000c833fc00000303c0fff0f032
noncomputable def c611tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xffffffffff3ff03ffc3fff00ffc33ff0c3fcf0fffc3fcf3ff
noncomputable def c611t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258111) c611tl c611tr
noncomputable def c611S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c611t⟩
theorem c611tl_closed : every (GhostNGram.checkLocal c611M c611S 2) c611tl.values = true := by
  decide +kernel
theorem c611tr_closed : every (GhostNGram.checkLocal c611M c611S 2) c611tr.values = true := by
  decide +kernel
theorem c611t_closed : every (GhostNGram.checkLocal c611M c611S 2) c611t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258111) c611tl c611tr (by decide +kernel) c611tl_closed c611tr_closed
noncomputable def c611 : VerifiedNonhalting4 := ⟨c611M,
  GhostNGram.check_neverHalts c611M c611S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c611t_closed)⟩
noncomputable def c612M : Machine 4 := unpackMachine4 710251487
noncomputable def c612t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf3f03bc33003bc0d00c8c0ef0040013007c00000300030f0c0d
noncomputable def c612S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c612t⟩
theorem c612t_closed : every (GhostNGram.checkLocal c612M c612S 1) c612t.values = true := by
  decide +kernel
noncomputable def c612 : VerifiedNonhalting4 := ⟨c612M,
  GhostNGram.check_neverHalts c612M c612S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c612t_closed)⟩
noncomputable def c613M : Machine 4 := unpackMachine4 716651487
noncomputable def c613tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0d0004c01f004c3c0003000f003c3c
noncomputable def c613tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf3f0cc0f333ccc0e00cb032003bc0e
noncomputable def c613t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15373) c613tl c613tr
noncomputable def c613S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c613t⟩
theorem c613tl_closed : every (GhostNGram.checkLocal c613M c613S 1) c613tl.values = true := by
  decide +kernel
theorem c613tr_closed : every (GhostNGram.checkLocal c613M c613S 1) c613tr.values = true := by
  decide +kernel
theorem c613t_closed : every (GhostNGram.checkLocal c613M c613S 1) c613t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15373) c613tl c613tr (by decide +kernel) c613tl_closed c613tr_closed
noncomputable def c613 : VerifiedNonhalting4 := ⟨c613M,
  GhostNGram.check_neverHalts c613M c613S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c613t_closed)⟩
noncomputable def c614M : Machine 4 := unpackMachine4 726251487
noncomputable def c614tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c01f0f0001300403c0003000f000c3c
noncomputable def c614tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ccc33f0ccc0ef034032003bc0e
noncomputable def c614t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c614tl c614tr
noncomputable def c614S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c614t⟩
theorem c614tl_closed : every (GhostNGram.checkLocal c614M c614S 1) c614tl.values = true := by
  decide +kernel
theorem c614tr_closed : every (GhostNGram.checkLocal c614M c614S 1) c614tr.values = true := by
  decide +kernel
theorem c614t_closed : every (GhostNGram.checkLocal c614M c614S 1) c614t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c614tl c614tr (by decide +kernel) c614tl_closed c614tr_closed
noncomputable def c614 : VerifiedNonhalting4 := ⟨c614M,
  GhostNGram.check_neverHalts c614M c614S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c614t_closed)⟩
noncomputable def c615M : Machine 4 := unpackMachine4 729451487
noncomputable def c615t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3cfc0ef0cc00ef034032303800d3007c0130f0000c003c000004c0d
noncomputable def c615S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c615t⟩
theorem c615t_closed : every (GhostNGram.checkLocal c615M c615S 1) c615t.values = true := by
  decide +kernel
noncomputable def c615 : VerifiedNonhalting4 := ⟨c615M,
  GhostNGram.check_neverHalts c615M c615S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c615t_closed)⟩
noncomputable def c616M : Machine 4 := unpackMachine4 732651487
noncomputable def c616t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf3f03bc33003bc0d00c8c0ef0040013007c00000300030f0c0d
noncomputable def c616S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c616t⟩
theorem c616t_closed : every (GhostNGram.checkLocal c616M c616S 1) c616t.values = true := by
  decide +kernel
noncomputable def c616 : VerifiedNonhalting4 := ⟨c616M,
  GhostNGram.check_neverHalts c616M c616S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c616t_closed)⟩
noncomputable def c617M : Machine 4 := unpackMachine4 742251487
noncomputable def c617tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0040013007c0000030003000c3c
noncomputable def c617tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cfc3ef0cc03e3037c0d00c8c3e
noncomputable def c617t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13) c617tl c617tr
noncomputable def c617S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c617t⟩
theorem c617tl_closed : every (GhostNGram.checkLocal c617M c617S 1) c617tl.values = true := by
  decide +kernel
theorem c617tr_closed : every (GhostNGram.checkLocal c617M c617S 1) c617tr.values = true := by
  decide +kernel
theorem c617t_closed : every (GhostNGram.checkLocal c617M c617S 1) c617t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13) c617tl c617tr (by decide +kernel) c617tl_closed c617tr_closed
noncomputable def c617 : VerifiedNonhalting4 := ⟨c617M,
  GhostNGram.check_neverHalts c617M c617S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c617t_closed)⟩
noncomputable def c618M : Machine 4 := unpackMachine4 745451487
noncomputable def c618t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf3f0fbc3300fbc0d00c8c3ef0040013007c00000300030f0c0d
noncomputable def c618S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c618t⟩
theorem c618t_closed : every (GhostNGram.checkLocal c618M c618S 1) c618t.values = true := by
  decide +kernel
noncomputable def c618 : VerifiedNonhalting4 := ⟨c618M,
  GhostNGram.check_neverHalts c618M c618S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c618t_closed)⟩
noncomputable def c619M : Machine 4 := unpackMachine4 751851487
noncomputable def c619t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ccc33f0ccc3e00c803ef0f8c0d3007c0130f0000c003c000007c0d
noncomputable def c619S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c619t⟩
theorem c619t_closed : every (GhostNGram.checkLocal c619M c619S 1) c619t.values = true := by
  decide +kernel
noncomputable def c619 : VerifiedNonhalting4 := ⟨c619M,
  GhostNGram.check_neverHalts c619M c619S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c619t_closed)⟩
noncomputable def c620M : Machine 4 := unpackMachine4 761451487
noncomputable def c620tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x7d5e0542ad2d578150ab47d6c00014a2d5b00005284cde0542ad1f578000528b55e00014a0004804499c000000004013378000508001306c267133b0000528
noncomputable def c620tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x88040002a0db254ced06c2ad1f5b41b0ab4b56d06c2ad1f57c1b0ab4b55f06c2ad2d5b0150ab44cec0542ad1f5b0150ab44cdf06c2ad000b41b0ab4
noncomputable def c620tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2954169012) c620tlll c620tllr
noncomputable def c620tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x9daaa836cf6b6aaa0db3d9beaa836cf6afaaa0db3d05aaa836cf676a800ab3dadaa002acf6afa800ab3d0266002acf66fa800ab3d05aa002acf4099aa0db3d
noncomputable def c620tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xadaa002a1640002a0d859abea002a16416a800a8599daa002a166b6ab60db3d0266002a16416ab60db3d9bead836cf6afab60db3d9daad836cf66fa800a859
noncomputable def c620tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 41261521725) c620tlrl c620tlrr
noncomputable def c620tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 56679205) c620tll c620tlr
noncomputable def c620trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x9daad836166b6ab60d8599bead836166afab60d85905aad836166b6aaa0d8590000d83616416aaa0d8599beaa836166afaaa0d8599daaa836164099b60d859
noncomputable def c620trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x4cdf06c1b59f57c1b06d64cec0541b59f5b01506d6b56c0541b59f5781506d6b55e0541b58004c1b06ce000106c0e0800481506ce4cde0541b5800b01506d6
noncomputable def c620trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 279426) c620trll c620trlr
noncomputable def c620trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x9daa0029f0eb6a800a7c39bea0029f0eafa800a7c305aa0029f0c00008874830000d81d20df5b41b06d6002d06c1b5933b41b06d6b56d06c1b580998002793
noncomputable def c620trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x276ab60d7c3adaad835f0e6fab60d7c3abead835f0c16ab60d7c39daaa835f0eb6aaa0d7c39beaa835f0eafaaa0d7c305aaa835f0c099b60d7c3
noncomputable def c620trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 41248937923) c620trrl c620trrr
noncomputable def c620tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3115933435606) c620trl c620trr
noncomputable def c620t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 41248938073) c620tl c620tr
noncomputable def c620S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0x83600541b06aa0d001401100010000), (unpackWindows 15 3 5 0x16ad9f5b2676002d5b5676a82d5abeb37d4099daaf7d5e99bc0048000), c620t⟩
theorem c620tlll_closed : every (GhostNGram.checkLocal c620M c620S 2) c620tlll.values = true := by
  decide +kernel
theorem c620tllr_closed : every (GhostNGram.checkLocal c620M c620S 2) c620tllr.values = true := by
  decide +kernel
theorem c620tll_closed : every (GhostNGram.checkLocal c620M c620S 2) c620tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2954169012) c620tlll c620tllr (by decide +kernel) c620tlll_closed c620tllr_closed
theorem c620tlrl_closed : every (GhostNGram.checkLocal c620M c620S 2) c620tlrl.values = true := by
  decide +kernel
theorem c620tlrr_closed : every (GhostNGram.checkLocal c620M c620S 2) c620tlrr.values = true := by
  decide +kernel
theorem c620tlr_closed : every (GhostNGram.checkLocal c620M c620S 2) c620tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 41261521725) c620tlrl c620tlrr (by decide +kernel) c620tlrl_closed c620tlrr_closed
theorem c620tl_closed : every (GhostNGram.checkLocal c620M c620S 2) c620tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 56679205) c620tll c620tlr (by decide +kernel) c620tll_closed c620tlr_closed
theorem c620trll_closed : every (GhostNGram.checkLocal c620M c620S 2) c620trll.values = true := by
  decide +kernel
theorem c620trlr_closed : every (GhostNGram.checkLocal c620M c620S 2) c620trlr.values = true := by
  decide +kernel
theorem c620trl_closed : every (GhostNGram.checkLocal c620M c620S 2) c620trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 279426) c620trll c620trlr (by decide +kernel) c620trll_closed c620trlr_closed
theorem c620trrl_closed : every (GhostNGram.checkLocal c620M c620S 2) c620trrl.values = true := by
  decide +kernel
theorem c620trrr_closed : every (GhostNGram.checkLocal c620M c620S 2) c620trrr.values = true := by
  decide +kernel
theorem c620trr_closed : every (GhostNGram.checkLocal c620M c620S 2) c620trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 41248937923) c620trrl c620trrr (by decide +kernel) c620trrl_closed c620trrr_closed
theorem c620tr_closed : every (GhostNGram.checkLocal c620M c620S 2) c620tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3115933435606) c620trl c620trr (by decide +kernel) c620trl_closed c620trr_closed
theorem c620t_closed : every (GhostNGram.checkLocal c620M c620S 2) c620t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 41248938073) c620tl c620tr (by decide +kernel) c620tl_closed c620tr_closed
noncomputable def c620 : VerifiedNonhalting4 := ⟨c620M,
  GhostNGram.check_neverHalts c620M c620S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c620t_closed)⟩
noncomputable def c621M : Machine 4 := unpackMachine4 8387059487
noncomputable def c621tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc0dcc070c10004f3cfcf3001f0f3cc030f03000003c00fc0033c
noncomputable def c621tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ccf033cccf33cff3303cfcf3fccbc323cc80323c37f0d30cbc33
noncomputable def c621t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15373) c621tl c621tr
noncomputable def c621S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c621t⟩
theorem c621tl_closed : every (GhostNGram.checkLocal c621M c621S 1) c621tl.values = true := by
  decide +kernel
theorem c621tr_closed : every (GhostNGram.checkLocal c621M c621S 1) c621tr.values = true := by
  decide +kernel
theorem c621t_closed : every (GhostNGram.checkLocal c621M c621S 1) c621t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15373) c621tl c621tr (by decide +kernel) c621tl_closed c621tr_closed
noncomputable def c621 : VerifiedNonhalting4 := ⟨c621M,
  GhostNGram.check_neverHalts c621M c621S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c621t_closed)⟩
noncomputable def c622M : Machine 4 := unpackMachine4 9667059487
noncomputable def c622tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0370c13037301c0043010307f3cf0f0f3cf300000f003f0030f0001
noncomputable def c622tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ccf033cccf03cfc33fccfcf33ccbc320cc80323c37f0d30cbf32
noncomputable def c622t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 781) c622tl c622tr
noncomputable def c622S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c622t⟩
theorem c622tl_closed : every (GhostNGram.checkLocal c622M c622S 1) c622tl.values = true := by
  decide +kernel
theorem c622tr_closed : every (GhostNGram.checkLocal c622M c622S 1) c622tr.values = true := by
  decide +kernel
theorem c622t_closed : every (GhostNGram.checkLocal c622M c622S 1) c622t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 781) c622tl c622tr (by decide +kernel) c622tl_closed c622tr_closed
noncomputable def c622 : VerifiedNonhalting4 := ⟨c622M,
  GhostNGram.check_neverHalts c622M c622S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c622t_closed)⟩
noncomputable def c623M : Machine 4 := unpackMachine4 21187059487
noncomputable def c623tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcf0c3cf0f0f3cf3003c00003c00fc03fc0
noncomputable def c623tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf04301cc070c1fff0001f3f03fc3ff3001
noncomputable def c623tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3324) c623tll c623tlr
noncomputable def c623trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcccf32fccbc3300c8c32f034f0dfc37c32
noncomputable def c623trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff33ffcff3ffff3ff3cfff3f0fc0ff
noncomputable def c623tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 243) c623trl c623trr
noncomputable def c623t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c623tl c623tr
noncomputable def c623S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c623t⟩
theorem c623tll_closed : every (GhostNGram.checkLocal c623M c623S 1) c623tll.values = true := by
  decide +kernel
theorem c623tlr_closed : every (GhostNGram.checkLocal c623M c623S 1) c623tlr.values = true := by
  decide +kernel
theorem c623tl_closed : every (GhostNGram.checkLocal c623M c623S 1) c623tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3324) c623tll c623tlr (by decide +kernel) c623tll_closed c623tlr_closed
theorem c623trl_closed : every (GhostNGram.checkLocal c623M c623S 1) c623trl.values = true := by
  decide +kernel
theorem c623trr_closed : every (GhostNGram.checkLocal c623M c623S 1) c623trr.values = true := by
  decide +kernel
theorem c623tr_closed : every (GhostNGram.checkLocal c623M c623S 1) c623tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 243) c623trl c623trr (by decide +kernel) c623trl_closed c623trr_closed
theorem c623t_closed : every (GhostNGram.checkLocal c623M c623S 1) c623t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c623tl c623tr (by decide +kernel) c623tl_closed c623tr_closed
noncomputable def c623 : VerifiedNonhalting4 := ⟨c623M,
  GhostNGram.check_neverHalts c623M c623S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c623t_closed)⟩
noncomputable def c624M : Machine 4 := unpackMachine4 22467059487
noncomputable def c624t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3cc30ff3c0c803cd000c8f0333c037c00100034303c00003f0000000400cd
noncomputable def c624S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0xf0c0), c624t⟩
theorem c624t_closed : every (GhostNGram.checkLocal c624M c624S 2) c624t.values = true := by
  decide +kernel
noncomputable def c624 : VerifiedNonhalting4 := ⟨c624M,
  GhostNGram.check_neverHalts c624M c624S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c624t_closed)⟩
noncomputable def c625M : Machine 4 := unpackMachine4 707091487
noncomputable def c625t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0cc0f3f03403230cfc3c000403c0003c0030f0c0d
noncomputable def c625S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c625t⟩
theorem c625t_closed : every (GhostNGram.checkLocal c625M c625S 1) c625t.values = true := by
  decide +kernel
noncomputable def c625 : VerifiedNonhalting4 := ⟨c625M,
  GhostNGram.check_neverHalts c625M c625S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c625t_closed)⟩
noncomputable def c626M : Machine 4 := unpackMachine4 707099487
noncomputable def c626t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cfc0d00cbc33000400d0003c0030f0c0d
noncomputable def c626S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c626t⟩
theorem c626t_closed : every (GhostNGram.checkLocal c626M c626S 1) c626t.values = true := by
  decide +kernel
noncomputable def c626 : VerifiedNonhalting4 := ⟨c626M,
  GhostNGram.check_neverHalts c626M c626S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c626t_closed)⟩
noncomputable def c627M : Machine 4 := unpackMachine4 710307487
noncomputable def c627t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf3f03bc33003bc0d00c8c0ef0040013007c00000300030f0c0d
noncomputable def c627S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c627t⟩
theorem c627t_closed : every (GhostNGram.checkLocal c627M c627S 1) c627t.values = true := by
  decide +kernel
noncomputable def c627 : VerifiedNonhalting4 := ⟨c627M,
  GhostNGram.check_neverHalts c627M c627S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c627t_closed)⟩
noncomputable def c628M : Machine 4 := unpackMachine4 716707487
noncomputable def c628t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3cc0f333cfc0e0038c0ef0cc0323037c0df0f0000f000c3c0007032
noncomputable def c628S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c628t⟩
theorem c628t_closed : every (GhostNGram.checkLocal c628M c628S 1) c628t.values = true := by
  decide +kernel
noncomputable def c628 : VerifiedNonhalting4 := ⟨c628M,
  GhostNGram.check_neverHalts c628M c628S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c628t_closed)⟩
noncomputable def c629M : Machine 4 := unpackMachine4 726307487
noncomputable def c629t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf330cfc333038032003bc0e3037c3c000403c0003c0030f3c0d
noncomputable def c629S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c629t⟩
theorem c629t_closed : every (GhostNGram.checkLocal c629M c629S 1) c629t.values = true := by
  decide +kernel
noncomputable def c629 : VerifiedNonhalting4 := ⟨c629M,
  GhostNGram.check_neverHalts c629M c629S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c629t_closed)⟩
noncomputable def c630M : Machine 4 := unpackMachine4 729507487
noncomputable def c630t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c3303ccc0e00c800ef03800d3034c3c0003c000007c0d
noncomputable def c630S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c630t⟩
theorem c630t_closed : every (GhostNGram.checkLocal c630M c630S 1) c630t.values = true := by
  decide +kernel
noncomputable def c630 : VerifiedNonhalting4 := ⟨c630M,
  GhostNGram.check_neverHalts c630M c630S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c630t_closed)⟩
noncomputable def c631M : Machine 4 := unpackMachine4 732707487
noncomputable def c631t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0cc0f30038c0ef038c0df034c3c0003c000004032
noncomputable def c631S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c631t⟩
theorem c631t_closed : every (GhostNGram.checkLocal c631M c631S 1) c631t.values = true := by
  decide +kernel
noncomputable def c631 : VerifiedNonhalting4 := ⟨c631M,
  GhostNGram.check_neverHalts c631M c631S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c631t_closed)⟩
noncomputable def c632M : Machine 4 := unpackMachine4 742307487
noncomputable def c632t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0cc0f330f803200fbc3e30340010037c000000c0030f3c0d
noncomputable def c632S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c632t⟩
theorem c632t_closed : every (GhostNGram.checkLocal c632M c632S 1) c632t.values = true := by
  decide +kernel
noncomputable def c632 : VerifiedNonhalting4 := ⟨c632M,
  GhostNGram.check_neverHalts c632M c632S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c632t_closed)⟩
noncomputable def c633M : Machine 4 := unpackMachine4 745507487
noncomputable def c633t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0cc0f330f803200fbc3e3034c01f004c3c0003c000007c0d
noncomputable def c633S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c633t⟩
theorem c633t_closed : every (GhostNGram.checkLocal c633M c633S 1) c633t.values = true := by
  decide +kernel
noncomputable def c633 : VerifiedNonhalting4 := ⟨c633M,
  GhostNGram.check_neverHalts c633M c633S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c633t_closed)⟩
noncomputable def c634M : Machine 4 := unpackMachine4 751907487
noncomputable def c634t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c3303cfc3e00f8c3e30ccc0df034c3c0003c000004032
noncomputable def c634S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c634t⟩
theorem c634t_closed : every (GhostNGram.checkLocal c634M c634S 1) c634t.values = true := by
  decide +kernel
noncomputable def c634 : VerifiedNonhalting4 := ⟨c634M,
  GhostNGram.check_neverHalts c634M c634S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c634t_closed)⟩
noncomputable def c635M : Machine 4 := unpackMachine4 761507487
noncomputable def c635tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3c37f0d30340010307c0d3cf0c3cf0f3f000003c00f303f3c
noncomputable def c635tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cfcf3f0ccf3efcfbf33f0f803e30f80323337ccd0cc833e
noncomputable def c635t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c635tl c635tr
noncomputable def c635S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c635t⟩
theorem c635tl_closed : every (GhostNGram.checkLocal c635M c635S 1) c635tl.values = true := by
  decide +kernel
theorem c635tr_closed : every (GhostNGram.checkLocal c635M c635S 1) c635tr.values = true := by
  decide +kernel
theorem c635t_closed : every (GhostNGram.checkLocal c635M c635S 1) c635t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c635tl c635tr (by decide +kernel) c635tl_closed c635tr_closed
noncomputable def c635 : VerifiedNonhalting4 := ⟨c635M,
  GhostNGram.check_neverHalts c635M c635S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c635t_closed)⟩
noncomputable def c636M : Machine 4 := unpackMachine4 8387115487
noncomputable def c636t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c0f003cc0ff0cc03230cc0f33037c3c000403c0003c0030f3c0d
noncomputable def c636S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c636t⟩
theorem c636t_closed : every (GhostNGram.checkLocal c636M c636S 1) c636t.values = true := by
  decide +kernel
noncomputable def c636 : VerifiedNonhalting4 := ⟨c636M,
  GhostNGram.check_neverHalts c636M c636S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c636t_closed)⟩
noncomputable def c637M : Machine 4 := unpackMachine4 9667115487
noncomputable def c637t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c0f003cc0ff0cc03200cc0f330340010037c000000c0030f3c0d
noncomputable def c637S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c637t⟩
theorem c637t_closed : every (GhostNGram.checkLocal c637M c637S 1) c637t.values = true := by
  decide +kernel
noncomputable def c637 : VerifiedNonhalting4 := ⟨c637M,
  GhostNGram.check_neverHalts c637M c637S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c637t_closed)⟩
noncomputable def c638M : Machine 4 := unpackMachine4 21187115487
noncomputable def c638tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x430133f3f3c03f3cfcf0f3cc030f3f000003c000300f3c
noncomputable def c638tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf3ffcfcc3ff3cc03ff0ffc33fccff0df034f0d00c80f3
noncomputable def c638t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c638tl c638tr
noncomputable def c638S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c638t⟩
theorem c638tl_closed : every (GhostNGram.checkLocal c638M c638S 1) c638tl.values = true := by
  decide +kernel
theorem c638tr_closed : every (GhostNGram.checkLocal c638M c638S 1) c638tr.values = true := by
  decide +kernel
theorem c638t_closed : every (GhostNGram.checkLocal c638M c638S 1) c638t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c638tl c638tr (by decide +kernel) c638tl_closed c638tr_closed
noncomputable def c638 : VerifiedNonhalting4 := ⟨c638M,
  GhostNGram.check_neverHalts c638M c638S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c638t_closed)⟩
noncomputable def c639M : Machine 4 := unpackMachine4 22467115487
noncomputable def c639tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3c3303cc030f0f000000c00f003f00
noncomputable def c639tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c37c0d0c3400dfcf00010304c0d
noncomputable def c639tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3900) c639tll c639tlr
noncomputable def c639trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xccc033f0cc0320334ccdf334332
noncomputable def c639trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcfc33f3cfcc3f03cfcf300ffc3f
noncomputable def c639tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16179) c639trl c639trr
noncomputable def c639t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16141) c639tl c639tr
noncomputable def c639S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c639t⟩
theorem c639tll_closed : every (GhostNGram.checkLocal c639M c639S 1) c639tll.values = true := by
  decide +kernel
theorem c639tlr_closed : every (GhostNGram.checkLocal c639M c639S 1) c639tlr.values = true := by
  decide +kernel
theorem c639tl_closed : every (GhostNGram.checkLocal c639M c639S 1) c639tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3900) c639tll c639tlr (by decide +kernel) c639tll_closed c639tlr_closed
theorem c639trl_closed : every (GhostNGram.checkLocal c639M c639S 1) c639trl.values = true := by
  decide +kernel
theorem c639trr_closed : every (GhostNGram.checkLocal c639M c639S 1) c639trr.values = true := by
  decide +kernel
theorem c639tr_closed : every (GhostNGram.checkLocal c639M c639S 1) c639tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16179) c639trl c639trr (by decide +kernel) c639trl_closed c639trr_closed
theorem c639t_closed : every (GhostNGram.checkLocal c639M c639S 1) c639t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16141) c639tl c639tr (by decide +kernel) c639tl_closed c639tr_closed
noncomputable def c639 : VerifiedNonhalting4 := ⟨c639M,
  GhostNGram.check_neverHalts c639M c639S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c639t_closed)⟩
noncomputable def c640M : Machine 4 := unpackMachine4 710339487
noncomputable def c640t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf3f03bc33003bc3d00c8c0ef0040013007c00000300030f0c3d
noncomputable def c640S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c640t⟩
theorem c640t_closed : every (GhostNGram.checkLocal c640M c640S 1) c640t.values = true := by
  decide +kernel
noncomputable def c640 : VerifiedNonhalting4 := ⟨c640M,
  GhostNGram.check_neverHalts c640M c640S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c640t_closed)⟩
noncomputable def c641M : Machine 4 := unpackMachine4 726339487
noncomputable def c641t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf330cfc33303bc3d00cbc0ef007c3c000403c0003c0030f0c3d
noncomputable def c641S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c641t⟩
theorem c641t_closed : every (GhostNGram.checkLocal c641M c641S 1) c641t.values = true := by
  decide +kernel
noncomputable def c641 : VerifiedNonhalting4 := ⟨c641M,
  GhostNGram.check_neverHalts c641M c641S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c641t_closed)⟩
noncomputable def c642M : Machine 4 := unpackMachine4 729539487
noncomputable def c642t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf3f03bc33003bc3d00c8c0e00f4c01f004c3c0003c000004c3d
noncomputable def c642S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c642t⟩
theorem c642t_closed : every (GhostNGram.checkLocal c642M c642S 1) c642t.values = true := by
  decide +kernel
noncomputable def c642 : VerifiedNonhalting4 := ⟨c642M,
  GhostNGram.check_neverHalts c642M c642S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c642t_closed)⟩
noncomputable def c643M : Machine 4 := unpackMachine4 732739487
noncomputable def c643t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c3303ccc0e00c800ef03bc0130f4c3c0003c000007c3d
noncomputable def c643S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c643t⟩
theorem c643t_closed : every (GhostNGram.checkLocal c643M c643S 1) c643t.values = true := by
  decide +kernel
noncomputable def c643 : VerifiedNonhalting4 := ⟨c643M,
  GhostNGram.check_neverHalts c643M c643S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c643t_closed)⟩
noncomputable def c644M : Machine 4 := unpackMachine4 761539487
noncomputable def c644t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf3f0fbc3300c8cfdf3f4c3ef0f7c0130f4c3c0003c0000040fd
noncomputable def c644S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c644t⟩
theorem c644t_closed : every (GhostNGram.checkLocal c644M c644S 1) c644t.values = true := by
  decide +kernel
noncomputable def c644 : VerifiedNonhalting4 := ⟨c644M,
  GhostNGram.check_neverHalts c644M c644S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c644t_closed)⟩
noncomputable def c645M : Machine 4 := unpackMachine4 8387147487
noncomputable def c645tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3d3cf3f3c0007c3c0003c0030f033c
noncomputable def c645tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33fcf3333c0f300cbc32f0cccf3
noncomputable def c645t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c645tl c645tr
noncomputable def c645S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c645t⟩
theorem c645tl_closed : every (GhostNGram.checkLocal c645M c645S 1) c645tl.values = true := by
  decide +kernel
theorem c645tr_closed : every (GhostNGram.checkLocal c645M c645S 1) c645tr.values = true := by
  decide +kernel
theorem c645t_closed : every (GhostNGram.checkLocal c645M c645S 1) c645t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c645tl c645tr (by decide +kernel) c645tl_closed c645tr_closed
noncomputable def c645 : VerifiedNonhalting4 := ⟨c645M,
  GhostNGram.check_neverHalts c645M c645S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c645t_closed)⟩
noncomputable def c646M : Machine 4 := unpackMachine4 9667147487
noncomputable def c646tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3c30f3c3c3cf3cc00003c00fc03fc0
noncomputable def c646tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcf433d3cf4c3dfff00010c07c3d
noncomputable def c646tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15612) c646tll c646tlr
noncomputable def c646trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3ffcbc33fccfcf2f0cbf3233c8ff2
noncomputable def c646trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3c3cf3f3cccfffcfc0ffc3fccf
noncomputable def c646tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15603) c646trl c646trr
noncomputable def c646t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c646tl c646tr
noncomputable def c646S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c646t⟩
theorem c646tll_closed : every (GhostNGram.checkLocal c646M c646S 1) c646tll.values = true := by
  decide +kernel
theorem c646tlr_closed : every (GhostNGram.checkLocal c646M c646S 1) c646tlr.values = true := by
  decide +kernel
theorem c646tl_closed : every (GhostNGram.checkLocal c646M c646S 1) c646tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15612) c646tll c646tlr (by decide +kernel) c646tll_closed c646tlr_closed
theorem c646trl_closed : every (GhostNGram.checkLocal c646M c646S 1) c646trl.values = true := by
  decide +kernel
theorem c646trr_closed : every (GhostNGram.checkLocal c646M c646S 1) c646trr.values = true := by
  decide +kernel
theorem c646tr_closed : every (GhostNGram.checkLocal c646M c646S 1) c646tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15603) c646trl c646trr (by decide +kernel) c646trl_closed c646trr_closed
theorem c646t_closed : every (GhostNGram.checkLocal c646M c646S 1) c646t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c646tl c646tr (by decide +kernel) c646tl_closed c646tr_closed
noncomputable def c646 : VerifiedNonhalting4 := ⟨c646M,
  GhostNGram.check_neverHalts c646M c646S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c646t_closed)⟩
noncomputable def c647M : Machine 4 := unpackMachine4 21187147487
noncomputable def c647t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cff03cccfff0cbc3d00cbc330004ffcfff0c3c0003c000ff0c3d
noncomputable def c647S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c647t⟩
theorem c647t_closed : every (GhostNGram.checkLocal c647M c647S 1) c647t.values = true := by
  decide +kernel
noncomputable def c647 : VerifiedNonhalting4 := ⟨c647M,
  GhostNGram.check_neverHalts c647M c647S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c647t_closed)⟩
noncomputable def c648M : Machine 4 := unpackMachine4 3267171487
noncomputable def c648tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcf0c3cf0f0f3c0300cc00003c00fc03cc0
noncomputable def c648tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30f70c100f703dc00430133f3cfc0007301
noncomputable def c648tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 252) c648tll c648tlr
noncomputable def c648trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0cfc323ccbf32fcf40320cf733d3cf4c32
noncomputable def c648trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccffc3c0cf333fc0f03cfcf3303cf0f
noncomputable def c648tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16179) c648trl c648trr
noncomputable def c648t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c648tl c648tr
noncomputable def c648S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c648t⟩
theorem c648tll_closed : every (GhostNGram.checkLocal c648M c648S 1) c648tll.values = true := by
  decide +kernel
theorem c648tlr_closed : every (GhostNGram.checkLocal c648M c648S 1) c648tlr.values = true := by
  decide +kernel
theorem c648tl_closed : every (GhostNGram.checkLocal c648M c648S 1) c648tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 252) c648tll c648tlr (by decide +kernel) c648tll_closed c648tlr_closed
theorem c648trl_closed : every (GhostNGram.checkLocal c648M c648S 1) c648trl.values = true := by
  decide +kernel
theorem c648trr_closed : every (GhostNGram.checkLocal c648M c648S 1) c648trr.values = true := by
  decide +kernel
theorem c648tr_closed : every (GhostNGram.checkLocal c648M c648S 1) c648tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16179) c648trl c648trr (by decide +kernel) c648trl_closed c648trr_closed
theorem c648t_closed : every (GhostNGram.checkLocal c648M c648S 1) c648t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c648tl c648tr (by decide +kernel) c648tl_closed c648tr_closed
noncomputable def c648 : VerifiedNonhalting4 := ⟨c648M,
  GhostNGram.check_neverHalts c648M c648S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c648t_closed)⟩
noncomputable def c649M : Machine 4 := unpackMachine4 4547171487
noncomputable def c649tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3d33f3cfc0007c3c0003c0030f00fc
noncomputable def c649tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03fcf3303c0f300cb032f0cccf3
noncomputable def c649t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c649tl c649tr
noncomputable def c649S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c649t⟩
theorem c649tl_closed : every (GhostNGram.checkLocal c649M c649S 1) c649tl.values = true := by
  decide +kernel
theorem c649tr_closed : every (GhostNGram.checkLocal c649M c649S 1) c649tr.values = true := by
  decide +kernel
theorem c649t_closed : every (GhostNGram.checkLocal c649M c649S 1) c649t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c649tl c649tr (by decide +kernel) c649tl_closed c649tr_closed
noncomputable def c649 : VerifiedNonhalting4 := ⟨c649M,
  GhostNGram.check_neverHalts c649M c649S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c649t_closed)⟩
noncomputable def c650M : Machine 4 := unpackMachine4 5827171487
noncomputable def c650tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c303f3000c30330c0cf003fc00000033000fc0033300
noncomputable def c650tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c3c0c0f3303cfc0f0fcc0033003cc0cf303fcc0
noncomputable def c650tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258240) c650tlll c650tllr
noncomputable def c650tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xccfc3c3f3f0fc033f030fcff0f3333cfccf330fc
noncomputable def c650tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf03d00c04c03df00f7fcfc0f3f33cfc3f3f00001
noncomputable def c650tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 249084) c650tlrl c650tlrr
noncomputable def c650tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212028) c650tll c650tlr
noncomputable def c650trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3333d30cf7c33d0ccf7fc3d330f7cc3d3f0f4033d
noncomputable def c650trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3fc33fc0cfcc333f0cfc033fccf40032030c8f033
noncomputable def c650trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62269) c650trll c650trlr
noncomputable def c650trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3ccf33c3cff0f3333ccc0f33cccff333003cfc0f3
noncomputable def c650trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f30f0cc3f330f3cc3cfc0fff3ccf00ffc03ffc0f
noncomputable def c650trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64755) c650trrl c650trrr
noncomputable def c650tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246579) c650trl c650trr
noncomputable def c650t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258109) c650tl c650tr
noncomputable def c650S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 7 3 2 0x3f3f30fc300), c650t⟩
theorem c650tlll_closed : every (GhostNGram.checkLocal c650M c650S 2) c650tlll.values = true := by
  decide +kernel
theorem c650tllr_closed : every (GhostNGram.checkLocal c650M c650S 2) c650tllr.values = true := by
  decide +kernel
theorem c650tll_closed : every (GhostNGram.checkLocal c650M c650S 2) c650tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258240) c650tlll c650tllr (by decide +kernel) c650tlll_closed c650tllr_closed
theorem c650tlrl_closed : every (GhostNGram.checkLocal c650M c650S 2) c650tlrl.values = true := by
  decide +kernel
theorem c650tlrr_closed : every (GhostNGram.checkLocal c650M c650S 2) c650tlrr.values = true := by
  decide +kernel
theorem c650tlr_closed : every (GhostNGram.checkLocal c650M c650S 2) c650tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 249084) c650tlrl c650tlrr (by decide +kernel) c650tlrl_closed c650tlrr_closed
theorem c650tl_closed : every (GhostNGram.checkLocal c650M c650S 2) c650tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212028) c650tll c650tlr (by decide +kernel) c650tll_closed c650tlr_closed
theorem c650trll_closed : every (GhostNGram.checkLocal c650M c650S 2) c650trll.values = true := by
  decide +kernel
theorem c650trlr_closed : every (GhostNGram.checkLocal c650M c650S 2) c650trlr.values = true := by
  decide +kernel
theorem c650trl_closed : every (GhostNGram.checkLocal c650M c650S 2) c650trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62269) c650trll c650trlr (by decide +kernel) c650trll_closed c650trlr_closed
theorem c650trrl_closed : every (GhostNGram.checkLocal c650M c650S 2) c650trrl.values = true := by
  decide +kernel
theorem c650trrr_closed : every (GhostNGram.checkLocal c650M c650S 2) c650trrr.values = true := by
  decide +kernel
theorem c650trr_closed : every (GhostNGram.checkLocal c650M c650S 2) c650trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64755) c650trrl c650trrr (by decide +kernel) c650trrl_closed c650trrr_closed
theorem c650tr_closed : every (GhostNGram.checkLocal c650M c650S 2) c650tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246579) c650trl c650trr (by decide +kernel) c650trl_closed c650trr_closed
theorem c650t_closed : every (GhostNGram.checkLocal c650M c650S 2) c650t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258109) c650tl c650tr (by decide +kernel) c650tl_closed c650tr_closed
noncomputable def c650 : VerifiedNonhalting4 := ⟨c650M,
  GhostNGram.check_neverHalts c650M c650S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c650t_closed)⟩
noncomputable def c651M : Machine 4 := unpackMachine4 8387171487
noncomputable def c651tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3f00fc33f0c3c0003c0000f3c3c
noncomputable def c651tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03c0f3303cc3330f7c3d00cbc33
noncomputable def c651t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1) c651tl c651tr
noncomputable def c651S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c651t⟩
theorem c651tl_closed : every (GhostNGram.checkLocal c651M c651S 1) c651tl.values = true := by
  decide +kernel
theorem c651tr_closed : every (GhostNGram.checkLocal c651M c651S 1) c651tr.values = true := by
  decide +kernel
theorem c651t_closed : every (GhostNGram.checkLocal c651M c651S 1) c651t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1) c651tl c651tr (by decide +kernel) c651tl_closed c651tr_closed
noncomputable def c651 : VerifiedNonhalting4 := ⟨c651M,
  GhostNGram.check_neverHalts c651M c651S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c651t_closed)⟩
noncomputable def c652M : Machine 4 := unpackMachine4 9667171487
noncomputable def c652tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x430133f3f3c03f3cfcf0f3cc030f3f000003c000300f3c
noncomputable def c652tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf0ffc3cc0f03cfcf3f03c032f0ccf3d30f7c3dfcf7f33
noncomputable def c652t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c652tl c652tr
noncomputable def c652S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c652t⟩
theorem c652tl_closed : every (GhostNGram.checkLocal c652M c652S 1) c652tl.values = true := by
  decide +kernel
theorem c652tr_closed : every (GhostNGram.checkLocal c652M c652S 1) c652tr.values = true := by
  decide +kernel
theorem c652t_closed : every (GhostNGram.checkLocal c652M c652S 1) c652t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c652tl c652tr (by decide +kernel) c652tl_closed c652tr_closed
noncomputable def c652 : VerifiedNonhalting4 := ⟨c652M,
  GhostNGram.check_neverHalts c652M c652S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c652t_closed)⟩
noncomputable def c653M : Machine 4 := unpackMachine4 12227171487
noncomputable def c653tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc07cfc00040fc3cf3f3c33f0c3c0303cc03c000003003c00fc03c3c
noncomputable def c653tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f0ff03cf0f003c0f3f3ccc0ff0cc03200ccf3d30f7c3dfcf7f33
noncomputable def c653t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c653tl c653tr
noncomputable def c653S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c653t⟩
theorem c653tl_closed : every (GhostNGram.checkLocal c653M c653S 1) c653tl.values = true := by
  decide +kernel
theorem c653tr_closed : every (GhostNGram.checkLocal c653M c653S 1) c653tr.values = true := by
  decide +kernel
theorem c653t_closed : every (GhostNGram.checkLocal c653M c653S 1) c653t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c653tl c653tr (by decide +kernel) c653tl_closed c653tr_closed
noncomputable def c653 : VerifiedNonhalting4 := ⟨c653M,
  GhostNGram.check_neverHalts c653M c653S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c653t_closed)⟩
noncomputable def c654M : Machine 4 := unpackMachine4 14787171487
noncomputable def c654t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30ffc3ff0cfc3d00c80f30004cfcf3f0c3c0003c0003f0c3d
noncomputable def c654S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c654t⟩
theorem c654t_closed : every (GhostNGram.checkLocal c654M c654S 1) c654t.values = true := by
  decide +kernel
noncomputable def c654 : VerifiedNonhalting4 := ⟨c654M,
  GhostNGram.check_neverHalts c654M c654S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c654t_closed)⟩
noncomputable def c655M : Machine 4 := unpackMachine4 18627171487
noncomputable def c655t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30ffc3ff0cfc3d00c80f30004cfcf3f0c3c0003c0003f0c3d
noncomputable def c655S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c655t⟩
theorem c655t_closed : every (GhostNGram.checkLocal c655M c655S 1) c655t.values = true := by
  decide +kernel
noncomputable def c655 : VerifiedNonhalting4 := ⟨c655M,
  GhostNGram.check_neverHalts c655M c655S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c655t_closed)⟩
noncomputable def c656M : Machine 4 := unpackMachine4 21187171487
noncomputable def c656t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30ffc3ff0cfc3d00c80f30004cfcf3f0c3c0003c0003f0c3d
noncomputable def c656S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c656t⟩
theorem c656t_closed : every (GhostNGram.checkLocal c656M c656S 1) c656t.values = true := by
  decide +kernel
noncomputable def c656 : VerifiedNonhalting4 := ⟨c656M,
  GhostNGram.check_neverHalts c656M c656S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c656t_closed)⟩
noncomputable def c657M : Machine 4 := unpackMachine4 22467171487
noncomputable def c657tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcf0c3cf0f0f3cf3003c00003c00fc03fc0
noncomputable def c657tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cf430130f7c3d3ff3ffc33f3cfc0ff0001
noncomputable def c657tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 252) c657tll c657tlr
noncomputable def c657trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cc032f0cff330ff4ffd03f4cfdf3f7ffd
noncomputable def c657trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff33ffcff3ffcf3fffccc3ff0fff3f
noncomputable def c657tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15603) c657trl c657trr
noncomputable def c657t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16189) c657tl c657tr
noncomputable def c657S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c657t⟩
theorem c657tll_closed : every (GhostNGram.checkLocal c657M c657S 1) c657tll.values = true := by
  decide +kernel
theorem c657tlr_closed : every (GhostNGram.checkLocal c657M c657S 1) c657tlr.values = true := by
  decide +kernel
theorem c657tl_closed : every (GhostNGram.checkLocal c657M c657S 1) c657tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 252) c657tll c657tlr (by decide +kernel) c657tll_closed c657tlr_closed
theorem c657trl_closed : every (GhostNGram.checkLocal c657M c657S 1) c657trl.values = true := by
  decide +kernel
theorem c657trr_closed : every (GhostNGram.checkLocal c657M c657S 1) c657trr.values = true := by
  decide +kernel
theorem c657tr_closed : every (GhostNGram.checkLocal c657M c657S 1) c657tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15603) c657trl c657trr (by decide +kernel) c657trl_closed c657trr_closed
theorem c657t_closed : every (GhostNGram.checkLocal c657M c657S 1) c657t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16189) c657tl c657tr (by decide +kernel) c657tl_closed c657tr_closed
noncomputable def c657 : VerifiedNonhalting4 := ⟨c657M,
  GhostNGram.check_neverHalts c657M c657S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c657t_closed)⟩
noncomputable def c658M : Machine 4 := unpackMachine4 25027171487
noncomputable def c658tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3d00c8ffc0004c3d03f0cfc0003c0030f3cfc
noncomputable def c658tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffcff0ffcffff0fc0ff03cc3f330fccff
noncomputable def c658t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15411) c658tl c658tr
noncomputable def c658S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c658t⟩
theorem c658tl_closed : every (GhostNGram.checkLocal c658M c658S 1) c658tl.values = true := by
  decide +kernel
theorem c658tr_closed : every (GhostNGram.checkLocal c658M c658S 1) c658tr.values = true := by
  decide +kernel
theorem c658t_closed : every (GhostNGram.checkLocal c658M c658S 1) c658t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15411) c658tl c658tr (by decide +kernel) c658tl_closed c658tr_closed
noncomputable def c658 : VerifiedNonhalting4 := ⟨c658M,
  GhostNGram.check_neverHalts c658M c658S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c658t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part036
