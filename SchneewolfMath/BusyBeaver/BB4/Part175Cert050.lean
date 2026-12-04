import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part175
noncomputable def c4562M : Machine 4 := unpackMachine4 18790077217
noncomputable def c4562t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fffffff3ffc3f33fc3ff30fbcfdf0c80f100c3c3033f7c33
noncomputable def c4562S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4562t⟩
theorem c4562t_closed : every (GhostNGram.checkLocal c4562M c4562S 1) c4562t.values = true := by
  decide +kernel
noncomputable def c4562 : VerifiedNonhalting4 := ⟨c4562M,
  GhostNGram.check_neverHalts c4562M c4562S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4562t_closed)⟩
noncomputable def c4563M : Machine 4 := unpackMachine4 18790397217
noncomputable def c4563t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fffffff3ffc3f33fc3ff30fbcfdf0c80f100c3c3033f7c33
noncomputable def c4563S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4563t⟩
theorem c4563t_closed : every (GhostNGram.checkLocal c4563M c4563S 1) c4563t.values = true := by
  decide +kernel
noncomputable def c4563 : VerifiedNonhalting4 := ⟨c4563M,
  GhostNGram.check_neverHalts c4563M c4563S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4563t_closed)⟩
noncomputable def c4564M : Machine 4 := unpackMachine4 18979357257
noncomputable def c4564tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xff30f3cc03f30f0cc000c0f03003fc033cc
noncomputable def c4564tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30ff430fd00ff4c0fd003c40ff1f00f7c0fd
noncomputable def c4564tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65484) c4564tll c4564tlr
noncomputable def c4564tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xffcf03f0c3fc3ff33cfcc0ff33ffccf0f30fffbf0330c0f80ffd33ff7cffd0cff833f3
noncomputable def c4564t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246781) c4564tl c4564tr
noncomputable def c4564S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c4564t⟩
theorem c4564tll_closed : every (GhostNGram.checkLocal c4564M c4564S 2) c4564tll.values = true := by
  decide +kernel
theorem c4564tlr_closed : every (GhostNGram.checkLocal c4564M c4564S 2) c4564tlr.values = true := by
  decide +kernel
theorem c4564tl_closed : every (GhostNGram.checkLocal c4564M c4564S 2) c4564tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65484) c4564tll c4564tlr (by decide +kernel) c4564tll_closed c4564tlr_closed
theorem c4564tr_closed : every (GhostNGram.checkLocal c4564M c4564S 2) c4564tr.values = true := by
  decide +kernel
theorem c4564t_closed : every (GhostNGram.checkLocal c4564M c4564S 2) c4564t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246781) c4564tl c4564tr (by decide +kernel) c4564tl_closed c4564tr_closed
noncomputable def c4564 : VerifiedNonhalting4 := ⟨c4564M,
  GhostNGram.check_neverHalts c4564M c4564S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4564t_closed)⟩
noncomputable def c4565M : Machine 4 := unpackMachine4 18979357277
noncomputable def c4565tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc3f30f0cc03f3030cc000c330303c0c330cc
noncomputable def c4565tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc3f4c0fdf03f400f1f3f303fcccff3300f1
noncomputable def c4565tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53196) c4565tll c4565tlr
noncomputable def c4565trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcfccc3fefc0cc03fe300fbc03e0c0fb03fe
noncomputable def c4565trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf0fff03ff30fff30ff3cfccf03f0c3fc03ff
noncomputable def c4565tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209907) c4565trl c4565trr
noncomputable def c4565t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209149) c4565tl c4565tr
noncomputable def c4565S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0xfcc3f0cc00), c4565t⟩
theorem c4565tll_closed : every (GhostNGram.checkLocal c4565M c4565S 2) c4565tll.values = true := by
  decide +kernel
theorem c4565tlr_closed : every (GhostNGram.checkLocal c4565M c4565S 2) c4565tlr.values = true := by
  decide +kernel
theorem c4565tl_closed : every (GhostNGram.checkLocal c4565M c4565S 2) c4565tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53196) c4565tll c4565tlr (by decide +kernel) c4565tll_closed c4565tlr_closed
theorem c4565trl_closed : every (GhostNGram.checkLocal c4565M c4565S 2) c4565trl.values = true := by
  decide +kernel
theorem c4565trr_closed : every (GhostNGram.checkLocal c4565M c4565S 2) c4565trr.values = true := by
  decide +kernel
theorem c4565tr_closed : every (GhostNGram.checkLocal c4565M c4565S 2) c4565tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209907) c4565trl c4565trr (by decide +kernel) c4565trl_closed c4565trr_closed
theorem c4565t_closed : every (GhostNGram.checkLocal c4565M c4565S 2) c4565t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209149) c4565tl c4565tr (by decide +kernel) c4565tl_closed c4565tr_closed
noncomputable def c4565 : VerifiedNonhalting4 := ⟨c4565M,
  GhostNGram.check_neverHalts c4565M c4565S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4565t_closed)⟩
noncomputable def c4566M : Machine 4 := unpackMachine4 18979357357
noncomputable def c4566tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf333c0cfc30cccf3c03f000c3c30fcc3ff0
noncomputable def c4566tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3f4f3dfcf4cfd30f7c3dff300f10fc433d
noncomputable def c4566tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4044) c4566tll c4566tlr
noncomputable def c4566trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffcff3303cfcf333f8ffefff4c3e3cfbc33
noncomputable def c4566trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3fc3ff3ffc0fff0fcf3ffcfccff
noncomputable def c4566tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3135) c4566trl c4566trr
noncomputable def c4566t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c4566tl c4566tr
noncomputable def c4566S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c4566t⟩
theorem c4566tll_closed : every (GhostNGram.checkLocal c4566M c4566S 1) c4566tll.values = true := by
  decide +kernel
theorem c4566tlr_closed : every (GhostNGram.checkLocal c4566M c4566S 1) c4566tlr.values = true := by
  decide +kernel
theorem c4566tl_closed : every (GhostNGram.checkLocal c4566M c4566S 1) c4566tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4044) c4566tll c4566tlr (by decide +kernel) c4566tll_closed c4566tlr_closed
theorem c4566trl_closed : every (GhostNGram.checkLocal c4566M c4566S 1) c4566trl.values = true := by
  decide +kernel
theorem c4566trr_closed : every (GhostNGram.checkLocal c4566M c4566S 1) c4566trr.values = true := by
  decide +kernel
theorem c4566tr_closed : every (GhostNGram.checkLocal c4566M c4566S 1) c4566tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3135) c4566trl c4566trr (by decide +kernel) c4566trl_closed c4566trr_closed
theorem c4566t_closed : every (GhostNGram.checkLocal c4566M c4566S 1) c4566t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c4566tl c4566tr (by decide +kernel) c4566tl_closed c4566tr_closed
noncomputable def c4566 : VerifiedNonhalting4 := ⟨c4566M,
  GhostNGram.check_neverHalts c4566M c4566S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4566t_closed)⟩
noncomputable def c4567M : Machine 4 := unpackMachine4 18979357377
noncomputable def c4567tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff4cfdf3f40f1f333fcc0fc7c0c3fc3ff0f3c0030f0c0cf00fc0ccc
noncomputable def c4567tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfffc3ff3ffccff0fcfc3ff3fcffefcf8cfe0cfbffd30fbc3e3cfbc33
noncomputable def c4567t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c4567tl c4567tr
noncomputable def c4567S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c4567t⟩
theorem c4567tl_closed : every (GhostNGram.checkLocal c4567M c4567S 1) c4567tl.values = true := by
  decide +kernel
theorem c4567tr_closed : every (GhostNGram.checkLocal c4567M c4567S 1) c4567tr.values = true := by
  decide +kernel
theorem c4567t_closed : every (GhostNGram.checkLocal c4567M c4567S 1) c4567t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c4567tl c4567tr (by decide +kernel) c4567tl_closed c4567tr_closed
noncomputable def c4567 : VerifiedNonhalting4 := ⟨c4567M,
  GhostNGram.check_neverHalts c4567M c4567S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4567t_closed)⟩
noncomputable def c4568M : Machine 4 := unpackMachine4 18979357457
noncomputable def c4568t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfffc3ff3ffccfff0cfc3ff3ffcfdf0f4cfdf3f0030f0c0cfc03c4c3e
noncomputable def c4568S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4568t⟩
theorem c4568t_closed : every (GhostNGram.checkLocal c4568M c4568S 1) c4568t.values = true := by
  decide +kernel
noncomputable def c4568 : VerifiedNonhalting4 := ⟨c4568M,
  GhostNGram.check_neverHalts c4568M c4568S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4568t_closed)⟩
noncomputable def c4569M : Machine 4 := unpackMachine4 18979357477
noncomputable def c4569t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfffc3ff3ffccfff0cfc3ff3fcc3e33f7cfdf3f0030f0c0cfc03c7c3e
noncomputable def c4569S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4569t⟩
theorem c4569t_closed : every (GhostNGram.checkLocal c4569M c4569S 1) c4569t.values = true := by
  decide +kernel
noncomputable def c4569 : VerifiedNonhalting4 := ⟨c4569M,
  GhostNGram.check_neverHalts c4569M c4569S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4569t_closed)⟩
noncomputable def c4570M : Machine 4 := unpackMachine4 18979357577
noncomputable def c4570tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fe33f7cfd30fbcfc00c3c3033f00f1
noncomputable def c4570tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccfffffbc33f0ffcff
noncomputable def c4570t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4094) c4570tl c4570tr
noncomputable def c4570S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4570t⟩
theorem c4570tl_closed : every (GhostNGram.checkLocal c4570M c4570S 1) c4570tl.values = true := by
  decide +kernel
theorem c4570tr_closed : every (GhostNGram.checkLocal c4570M c4570S 1) c4570tr.values = true := by
  decide +kernel
theorem c4570t_closed : every (GhostNGram.checkLocal c4570M c4570S 1) c4570t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4094) c4570tl c4570tr (by decide +kernel) c4570tl_closed c4570tr_closed
noncomputable def c4570 : VerifiedNonhalting4 := ⟨c4570M,
  GhostNGram.check_neverHalts c4570M c4570S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4570t_closed)⟩
noncomputable def c4571M : Machine 4 := unpackMachine4 19043357217
noncomputable def c4571t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfffffffcfff0fccff0fffcfd30f80f100c3c3033f7c33
noncomputable def c4571S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4571t⟩
theorem c4571t_closed : every (GhostNGram.checkLocal c4571M c4571S 1) c4571t.values = true := by
  decide +kernel
noncomputable def c4571 : VerifiedNonhalting4 := ⟨c4571M,
  GhostNGram.check_neverHalts c4571M c4571S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4571t_closed)⟩
noncomputable def c4572M : Machine 4 := unpackMachine4 19107357237
noncomputable def c4572tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30fbcf133f7cfdf0300f100c3030f0c0cf1
noncomputable def c4572tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3fc3ff3fffc3f33fbcfef0cccff
noncomputable def c4572t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c4572tl c4572tr
noncomputable def c4572S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4572t⟩
theorem c4572tl_closed : every (GhostNGram.checkLocal c4572M c4572S 1) c4572tl.values = true := by
  decide +kernel
theorem c4572tr_closed : every (GhostNGram.checkLocal c4572M c4572S 1) c4572tr.values = true := by
  decide +kernel
theorem c4572t_closed : every (GhostNGram.checkLocal c4572M c4572S 1) c4572t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c4572tl c4572tr (by decide +kernel) c4572tl_closed c4572tr_closed
noncomputable def c4572 : VerifiedNonhalting4 := ⟨c4572M,
  GhostNGram.check_neverHalts c4572M c4572S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4572t_closed)⟩
noncomputable def c4573M : Machine 4 := unpackMachine4 19107357337
noncomputable def c4573tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3e03c4cfdf3f4c0c00c3c300033c0c
noncomputable def c4573tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccfff3fbc33f0ffcff
noncomputable def c4573t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c4573tl c4573tr
noncomputable def c4573S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4573t⟩
theorem c4573tl_closed : every (GhostNGram.checkLocal c4573M c4573S 1) c4573tl.values = true := by
  decide +kernel
theorem c4573tr_closed : every (GhostNGram.checkLocal c4573M c4573S 1) c4573tr.values = true := by
  decide +kernel
theorem c4573t_closed : every (GhostNGram.checkLocal c4573M c4573S 1) c4573t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c4573tl c4573tr (by decide +kernel) c4573tl_closed c4573tr_closed
noncomputable def c4573 : VerifiedNonhalting4 := ⟨c4573M,
  GhostNGram.check_neverHalts c4573M c4573S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4573t_closed)⟩
noncomputable def c4574M : Machine 4 := unpackMachine4 19107357357
noncomputable def c4574tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f8cfdf3f4c3e03c4c3d00c3c30f033c3d
noncomputable def c4574tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3fc3ff3ffc0fff0ccc3ff0fccff
noncomputable def c4574t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15614) c4574tl c4574tr
noncomputable def c4574S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4574t⟩
theorem c4574tl_closed : every (GhostNGram.checkLocal c4574M c4574S 1) c4574tl.values = true := by
  decide +kernel
theorem c4574tr_closed : every (GhostNGram.checkLocal c4574M c4574S 1) c4574tr.values = true := by
  decide +kernel
theorem c4574t_closed : every (GhostNGram.checkLocal c4574M c4574S 1) c4574t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15614) c4574tl c4574tr (by decide +kernel) c4574tl_closed c4574tr_closed
noncomputable def c4574 : VerifiedNonhalting4 := ⟨c4574M,
  GhostNGram.check_neverHalts c4574M c4574S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4574t_closed)⟩
noncomputable def c4575M : Machine 4 := unpackMachine4 19107357377
noncomputable def c4575tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0fbcfd30f80f100c3c30f030cfd
noncomputable def c4575tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccfff3fbc33f0ffcff
noncomputable def c4575t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c4575tl c4575tr
noncomputable def c4575S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4575t⟩
theorem c4575tl_closed : every (GhostNGram.checkLocal c4575M c4575S 1) c4575tl.values = true := by
  decide +kernel
theorem c4575tr_closed : every (GhostNGram.checkLocal c4575M c4575S 1) c4575tr.values = true := by
  decide +kernel
theorem c4575t_closed : every (GhostNGram.checkLocal c4575M c4575S 1) c4575t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c4575tl c4575tr (by decide +kernel) c4575tl_closed c4575tr_closed
noncomputable def c4575 : VerifiedNonhalting4 := ⟨c4575M,
  GhostNGram.check_neverHalts c4575M c4575S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4575t_closed)⟩
noncomputable def c4576M : Machine 4 := unpackMachine4 19107357397
noncomputable def c4576tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33fbcfd30f80f100c3c30f030cfd
noncomputable def c4576tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccfff0ccc3ff0ffcff
noncomputable def c4576t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15614) c4576tl c4576tr
noncomputable def c4576S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4576t⟩
theorem c4576tl_closed : every (GhostNGram.checkLocal c4576M c4576S 1) c4576tl.values = true := by
  decide +kernel
theorem c4576tr_closed : every (GhostNGram.checkLocal c4576M c4576S 1) c4576tr.values = true := by
  decide +kernel
theorem c4576t_closed : every (GhostNGram.checkLocal c4576M c4576S 1) c4576t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15614) c4576tl c4576tr (by decide +kernel) c4576tl_closed c4576tr_closed
noncomputable def c4576 : VerifiedNonhalting4 := ⟨c4576M,
  GhostNGram.check_neverHalts c4576M c4576S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4576t_closed)⟩
noncomputable def c4577M : Machine 4 := unpackMachine4 19107357437
noncomputable def c4577t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfffc3ff3ffccfff0cfc3ff3fccfef3f4c3e03c4030f0c3c3c33f7cfe
noncomputable def c4577S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4577t⟩
theorem c4577t_closed : every (GhostNGram.checkLocal c4577M c4577S 1) c4577t.values = true := by
  decide +kernel
noncomputable def c4577 : VerifiedNonhalting4 := ⟨c4577M,
  GhostNGram.check_neverHalts c4577M c4577S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4577t_closed)⟩
noncomputable def c4578M : Machine 4 := unpackMachine4 19107357497
noncomputable def c4578t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfffc3ff3ffccfff0cfc3ff3fccfef3f4c3e03c4030f0c3c3c33f7cfe
noncomputable def c4578S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4578t⟩
theorem c4578t_closed : every (GhostNGram.checkLocal c4578M c4578S 1) c4578t.values = true := by
  decide +kernel
noncomputable def c4578 : VerifiedNonhalting4 := ⟨c4578M,
  GhostNGram.check_neverHalts c4578M c4578S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4578t_closed)⟩
noncomputable def c4579M : Machine 4 := unpackMachine4 19107357537
noncomputable def c4579tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfc4cfd3ff3ffc03c4cfcf3f03f000c3c30f0f03fc
noncomputable def c4579tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffccfff3fc3ff3ffbc3330f8cfef3fbc3f
noncomputable def c4579t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c4579tl c4579tr
noncomputable def c4579S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c4579t⟩
theorem c4579tl_closed : every (GhostNGram.checkLocal c4579M c4579S 1) c4579tl.values = true := by
  decide +kernel
theorem c4579tr_closed : every (GhostNGram.checkLocal c4579M c4579S 1) c4579tr.values = true := by
  decide +kernel
theorem c4579t_closed : every (GhostNGram.checkLocal c4579M c4579S 1) c4579t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c4579tl c4579tr (by decide +kernel) c4579tl_closed c4579tr_closed
noncomputable def c4579 : VerifiedNonhalting4 := ⟨c4579M,
  GhostNGram.check_neverHalts c4579M c4579S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4579t_closed)⟩
noncomputable def c4580M : Machine 4 := unpackMachine4 19107357557
noncomputable def c4580t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfffc3ff3ffccfff0cfc3ff3fccfef3f4c3e03c4030f0c3c3c33f7cfe
noncomputable def c4580S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4580t⟩
theorem c4580t_closed : every (GhostNGram.checkLocal c4580M c4580S 1) c4580t.values = true := by
  decide +kernel
noncomputable def c4580 : VerifiedNonhalting4 := ⟨c4580M,
  GhostNGram.check_neverHalts c4580M c4580S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4580t_closed)⟩
noncomputable def c4581M : Machine 4 := unpackMachine4 19107357577
noncomputable def c4581t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfffc3ff3ffccfff0cfc3ff3fccfef3f4c3e03c4030f0c3c3c33f7cfe
noncomputable def c4581S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4581t⟩
theorem c4581t_closed : every (GhostNGram.checkLocal c4581M c4581S 1) c4581t.values = true := by
  decide +kernel
noncomputable def c4581 : VerifiedNonhalting4 := ⟨c4581M,
  GhostNGram.check_neverHalts c4581M c4581S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4581t_closed)⟩
noncomputable def c4582M : Machine 4 := unpackMachine4 19107357597
noncomputable def c4582t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfffc3ff3ffccfff0cfc3ff3fccfef3f4c3e03c4030f0c3c3c33f7cfe
noncomputable def c4582S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4582t⟩
theorem c4582t_closed : every (GhostNGram.checkLocal c4582M c4582S 1) c4582t.values = true := by
  decide +kernel
noncomputable def c4582 : VerifiedNonhalting4 := ⟨c4582M,
  GhostNGram.check_neverHalts c4582M c4582S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4582t_closed)⟩
noncomputable def c4583M : Machine 4 := unpackMachine4 20515357237
noncomputable def c4583tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x1a9a000384c0000000ca05a9a0e6f5c04b5201ce8f0a9a0e6f5c02a68000e1300000e6f1804d200000c300548000180000000006029030000180835200006000548073a3c
noncomputable def c4583tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x1cde5d34800737b7000a39bd238a968e6f4ae6a5a39bd2b92d4cdeb6d1000a000123a90680039a54d20000da6400280039a5015337adb46906800048e
noncomputable def c4583t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 81670785) c4583tl c4583tr
noncomputable def c4583S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0xe639bc0018000), (unpackWindows 10 3 5 0x1a9a15344d214835a96952d4b5202a40028000), c4583t⟩
theorem c4583tl_closed : every (GhostNGram.checkLocal c4583M c4583S 2) c4583tl.values = true := by
  decide +kernel
theorem c4583tr_closed : every (GhostNGram.checkLocal c4583M c4583S 2) c4583tr.values = true := by
  decide +kernel
theorem c4583t_closed : every (GhostNGram.checkLocal c4583M c4583S 2) c4583t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 81670785) c4583tl c4583tr (by decide +kernel) c4583tl_closed c4583tr_closed
noncomputable def c4583 : VerifiedNonhalting4 := ⟨c4583M,
  GhostNGram.check_neverHalts c4583M c4583S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4583t_closed)⟩
noncomputable def c4584M : Machine 4 := unpackMachine4 20643357257
noncomputable def c4584tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf03f400f103fc7c03d3c330f3cc000c0f03003fc0ffcc
noncomputable def c4584tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3ff3c30cf3c33ff0c33fef0ff7cffd0c0f83ffe
noncomputable def c4584t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12541) c4584tl c4584tr
noncomputable def c4584S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c4584t⟩
theorem c4584tl_closed : every (GhostNGram.checkLocal c4584M c4584S 2) c4584tl.values = true := by
  decide +kernel
theorem c4584tr_closed : every (GhostNGram.checkLocal c4584M c4584S 2) c4584tr.values = true := by
  decide +kernel
theorem c4584t_closed : every (GhostNGram.checkLocal c4584M c4584S 2) c4584t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12541) c4584tl c4584tr (by decide +kernel) c4584tl_closed c4584tr_closed
noncomputable def c4584 : VerifiedNonhalting4 := ⟨c4584M,
  GhostNGram.check_neverHalts c4584M c4584S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4584t_closed)⟩
noncomputable def c4585M : Machine 4 := unpackMachine4 20771357257
noncomputable def c4585tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3c3fdf03f430fd03fc4ffcc003c7c03d3c3300ff03ffc0f0f0000c0f0303cfc0f3cc
noncomputable def c4585tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3fffcfff00fffc03ff03ffc3ff3cf0c3ffe3c30c303ef3ff43ffd0cff8ffc3
noncomputable def c4585t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13309) c4585tl c4585tr
noncomputable def c4585S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c4585t⟩
theorem c4585tl_closed : every (GhostNGram.checkLocal c4585M c4585S 2) c4585tl.values = true := by
  decide +kernel
theorem c4585tr_closed : every (GhostNGram.checkLocal c4585M c4585S 2) c4585tr.values = true := by
  decide +kernel
theorem c4585t_closed : every (GhostNGram.checkLocal c4585M c4585S 2) c4585t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13309) c4585tl c4585tr (by decide +kernel) c4585tl_closed c4585tr_closed
noncomputable def c4585 : VerifiedNonhalting4 := ⟨c4585M,
  GhostNGram.check_neverHalts c4585M c4585S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4585t_closed)⟩
noncomputable def c4586M : Machine 4 := unpackMachine4 20963357257
noncomputable def c4586tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xccf7cf3df00f400f103fc7c33d3cf30f0cc3f33003f0000c0f03003fc0ffcc
noncomputable def c4586tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x33fc03ff3cf0cf0c33f30cffc30cffbcffd0c0fbccfdf03f430fdf0ff43ffe
noncomputable def c4586t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16189) c4586tl c4586tr
noncomputable def c4586S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0xf0c0), c4586t⟩
theorem c4586tl_closed : every (GhostNGram.checkLocal c4586M c4586S 2) c4586tl.values = true := by
  decide +kernel
theorem c4586tr_closed : every (GhostNGram.checkLocal c4586M c4586S 2) c4586tr.values = true := by
  decide +kernel
theorem c4586t_closed : every (GhostNGram.checkLocal c4586M c4586S 2) c4586t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16189) c4586tl c4586tr (by decide +kernel) c4586tl_closed c4586tr_closed
noncomputable def c4586 : VerifiedNonhalting4 := ⟨c4586M,
  GhostNGram.check_neverHalts c4586M c4586S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4586t_closed)⟩
noncomputable def c4587M : Machine 4 := unpackMachine4 21027357257
noncomputable def c4587tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf03f430fd03fc4ffcc003c7c03d3c3300ff03ffc0f0f0000c0f0303cfc0f3cc
noncomputable def c4587tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3ff03ffcf3c30fff8f0c33ff0c333e0fcf83ffd0cff7cffd0c0f833fe
noncomputable def c4587t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246781) c4587tl c4587tr
noncomputable def c4587S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c4587t⟩
theorem c4587tl_closed : every (GhostNGram.checkLocal c4587M c4587S 2) c4587tl.values = true := by
  decide +kernel
theorem c4587tr_closed : every (GhostNGram.checkLocal c4587M c4587S 2) c4587tr.values = true := by
  decide +kernel
theorem c4587t_closed : every (GhostNGram.checkLocal c4587M c4587S 2) c4587t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246781) c4587tl c4587tr (by decide +kernel) c4587tl_closed c4587tr_closed
noncomputable def c4587 : VerifiedNonhalting4 := ⟨c4587M,
  GhostNGram.check_neverHalts c4587M c4587S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4587t_closed)⟩
noncomputable def c4588M : Machine 4 := unpackMachine4 21091357257
noncomputable def c4588tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3cf30f0cc03330fccc3ccc0ff30000c0f0303f0c00ff0
noncomputable def c4588tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c0fdf0cf40f3df3cf7cc3d003c40ff1f00f4033d
noncomputable def c4588tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65484) c4588tll c4588tlr
noncomputable def c4588trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30f0f833fe0fffbcffdf33f43cfdf0ff4303e
noncomputable def c4588trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3ff3ff0c333f0fcfcfcc300c0cf0c30330cf3c3
noncomputable def c4588tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3075) c4588trl c4588trr
noncomputable def c4588t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12541) c4588tl c4588tr
noncomputable def c4588S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c4588t⟩
theorem c4588tll_closed : every (GhostNGram.checkLocal c4588M c4588S 2) c4588tll.values = true := by
  decide +kernel
theorem c4588tlr_closed : every (GhostNGram.checkLocal c4588M c4588S 2) c4588tlr.values = true := by
  decide +kernel
theorem c4588tl_closed : every (GhostNGram.checkLocal c4588M c4588S 2) c4588tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65484) c4588tll c4588tlr (by decide +kernel) c4588tll_closed c4588tlr_closed
theorem c4588trl_closed : every (GhostNGram.checkLocal c4588M c4588S 2) c4588trl.values = true := by
  decide +kernel
theorem c4588trr_closed : every (GhostNGram.checkLocal c4588M c4588S 2) c4588trr.values = true := by
  decide +kernel
theorem c4588tr_closed : every (GhostNGram.checkLocal c4588M c4588S 2) c4588tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3075) c4588trl c4588trr (by decide +kernel) c4588trl_closed c4588trr_closed
theorem c4588t_closed : every (GhostNGram.checkLocal c4588M c4588S 2) c4588t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12541) c4588tl c4588tr (by decide +kernel) c4588tl_closed c4588tr_closed
noncomputable def c4588 : VerifiedNonhalting4 := ⟨c4588M,
  GhostNGram.check_neverHalts c4588M c4588S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4588t_closed)⟩
noncomputable def c4589M : Machine 4 := unpackMachine4 21283357257
noncomputable def c4589tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf103fc40fcc0ff30ffcc3c33033cc000c0f03003fc0f3cc
noncomputable def c4589tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33fd3cff403fd30ff7c3fd0c3f4f0fdfc0f4c0fdf03f7f0fd
noncomputable def c4589tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245821) c4589tll c4589tlr
noncomputable def c4589trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf0f30cfcc303e0cff83ffe0fff4fffd03ff4cffdf3ff7fffd
noncomputable def c4589trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3fffcf3ff03ffc3fff3c3fc03ff03fcc3ff33ffcc33ff
noncomputable def c4589tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62451) c4589trl c4589trr
noncomputable def c4589t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259069) c4589tl c4589tr
noncomputable def c4589S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c4589t⟩
theorem c4589tll_closed : every (GhostNGram.checkLocal c4589M c4589S 2) c4589tll.values = true := by
  decide +kernel
theorem c4589tlr_closed : every (GhostNGram.checkLocal c4589M c4589S 2) c4589tlr.values = true := by
  decide +kernel
theorem c4589tl_closed : every (GhostNGram.checkLocal c4589M c4589S 2) c4589tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245821) c4589tll c4589tlr (by decide +kernel) c4589tll_closed c4589tlr_closed
theorem c4589trl_closed : every (GhostNGram.checkLocal c4589M c4589S 2) c4589trl.values = true := by
  decide +kernel
theorem c4589trr_closed : every (GhostNGram.checkLocal c4589M c4589S 2) c4589trr.values = true := by
  decide +kernel
theorem c4589tr_closed : every (GhostNGram.checkLocal c4589M c4589S 2) c4589tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62451) c4589trl c4589trr (by decide +kernel) c4589trl_closed c4589trr_closed
theorem c4589t_closed : every (GhostNGram.checkLocal c4589M c4589S 2) c4589t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259069) c4589tl c4589tr (by decide +kernel) c4589tl_closed c4589tr_closed
noncomputable def c4589 : VerifiedNonhalting4 := ⟨c4589M,
  GhostNGram.check_neverHalts c4589M c4589S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4589t_closed)⟩
noncomputable def c4590M : Machine 4 := unpackMachine4 21411357257
noncomputable def c4590tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc3f7c3fd03fc7c03df03f4f3cc3ff300ff0000c0f0303c33000f1
noncomputable def c4590tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f3ffffffff03ffc3fc03ff3c3ccf3f30c0f833fe0fff8fff3
noncomputable def c4590t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 249853) c4590tl c4590tr
noncomputable def c4590S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c4590t⟩
theorem c4590tl_closed : every (GhostNGram.checkLocal c4590M c4590S 2) c4590tl.values = true := by
  decide +kernel
theorem c4590tr_closed : every (GhostNGram.checkLocal c4590M c4590S 2) c4590tr.values = true := by
  decide +kernel
theorem c4590t_closed : every (GhostNGram.checkLocal c4590M c4590S 2) c4590t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 249853) c4590tl c4590tr (by decide +kernel) c4590tl_closed c4590tr_closed
noncomputable def c4590 : VerifiedNonhalting4 := ⟨c4590M,
  GhostNGram.check_neverHalts c4590M c4590S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4590t_closed)⟩
noncomputable def c4591M : Machine 4 := unpackMachine4 21539357257
noncomputable def c4591tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x30fd303f7c0fd03fc4ffcc003c7c03d03f3033cc3cf300ff0000c0f0303c3303fcc
noncomputable def c4591tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3ff0ffccfff33cfccf0f30cfcc0ff30cffbcffd0c0f80ffd30ff7c3fd33ff43ffe
noncomputable def c4591t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1021) c4591tl c4591tr
noncomputable def c4591S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c4591t⟩
theorem c4591tl_closed : every (GhostNGram.checkLocal c4591M c4591S 2) c4591tl.values = true := by
  decide +kernel
theorem c4591tr_closed : every (GhostNGram.checkLocal c4591M c4591S 2) c4591tr.values = true := by
  decide +kernel
theorem c4591t_closed : every (GhostNGram.checkLocal c4591M c4591S 2) c4591t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1021) c4591tl c4591tr (by decide +kernel) c4591tl_closed c4591tr_closed
noncomputable def c4591 : VerifiedNonhalting4 := ⟨c4591M,
  GhostNGram.check_neverHalts c4591M c4591S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4591t_closed)⟩
noncomputable def c4592M : Machine 4 := unpackMachine4 21603357257
noncomputable def c4592tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3c0fd0c3f400f103fc7c03d3c330f3cc000c0f03003fc0ffcc
noncomputable def c4592tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3ff03ffcf0f33cfccfff30c0f833fe0cff7cffd0fff43ffe
noncomputable def c4592t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246781) c4592tl c4592tr
noncomputable def c4592S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c4592t⟩
theorem c4592tl_closed : every (GhostNGram.checkLocal c4592M c4592S 2) c4592tl.values = true := by
  decide +kernel
theorem c4592tr_closed : every (GhostNGram.checkLocal c4592M c4592S 2) c4592tr.values = true := by
  decide +kernel
theorem c4592t_closed : every (GhostNGram.checkLocal c4592M c4592S 2) c4592t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246781) c4592tl c4592tr (by decide +kernel) c4592tl_closed c4592tr_closed
noncomputable def c4592 : VerifiedNonhalting4 := ⟨c4592M,
  GhostNGram.check_neverHalts c4592M c4592S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4592t_closed)⟩
noncomputable def c4593M : Machine 4 := unpackMachine4 21667357257
noncomputable def c4593tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf03f400f103fc7c03d3c330f3cc000c0f03003fc0ffcc
noncomputable def c4593tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3ff3c3ccf3f33ffcc33fef0ff7cffd0c0f83ffe
noncomputable def c4593t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12541) c4593tl c4593tr
noncomputable def c4593S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c4593t⟩
theorem c4593tl_closed : every (GhostNGram.checkLocal c4593M c4593S 2) c4593tl.values = true := by
  decide +kernel
theorem c4593tr_closed : every (GhostNGram.checkLocal c4593M c4593S 2) c4593tr.values = true := by
  decide +kernel
theorem c4593t_closed : every (GhostNGram.checkLocal c4593M c4593S 2) c4593t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12541) c4593tl c4593tr (by decide +kernel) c4593tl_closed c4593tr_closed
noncomputable def c4593 : VerifiedNonhalting4 := ⟨c4593M,
  GhostNGram.check_neverHalts c4593M c4593S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4593t_closed)⟩
noncomputable def c4594M : Machine 4 := unpackMachine4 21731357257
noncomputable def c4594tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x30fd00ff7c03d003c40ff1f03f4f3cc03f300ff0000c0f0303c330ffcc
noncomputable def c4594tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcffc3fff03fccfff300ffc3ffe3c3cc303e03ff7cffd0cff8f3f3
noncomputable def c4594t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246781) c4594tl c4594tr
noncomputable def c4594S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c4594t⟩
theorem c4594tl_closed : every (GhostNGram.checkLocal c4594M c4594S 2) c4594tl.values = true := by
  decide +kernel
theorem c4594tr_closed : every (GhostNGram.checkLocal c4594M c4594S 2) c4594tr.values = true := by
  decide +kernel
theorem c4594t_closed : every (GhostNGram.checkLocal c4594M c4594S 2) c4594t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246781) c4594tl c4594tr (by decide +kernel) c4594tl_closed c4594tr_closed
noncomputable def c4594 : VerifiedNonhalting4 := ⟨c4594M,
  GhostNGram.check_neverHalts c4594M c4594S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4594t_closed)⟩
noncomputable def c4595M : Machine 4 := unpackMachine4 20515677277
noncomputable def c4595tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xca04c5300002817a0c0000a05727800040c000000006000558000180000038b46000558071934
noncomputable def c4595tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x1c5a5c0028e2d58e2ae4000df1a4f40000302000a000e2b4a628000302418a0000c08002800058e
noncomputable def c4595t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 73020033) c4595tl c4595tr
noncomputable def c4595S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0xe238b40018000), (unpackWindows 10 3 5 0xab92e4f015727a1e8318a6418a53140028000), c4595t⟩
theorem c4595tl_closed : every (GhostNGram.checkLocal c4595M c4595S 2) c4595tl.values = true := by
  decide +kernel
theorem c4595tr_closed : every (GhostNGram.checkLocal c4595M c4595S 2) c4595tr.values = true := by
  decide +kernel
theorem c4595t_closed : every (GhostNGram.checkLocal c4595M c4595S 2) c4595t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 73020033) c4595tl c4595tr (by decide +kernel) c4595tl_closed c4595tr_closed
noncomputable def c4595 : VerifiedNonhalting4 := ⟨c4595M,
  GhostNGram.check_neverHalts c4595M c4595S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4595t_closed)⟩
noncomputable def c4596M : Machine 4 := unpackMachine4 20515837277
noncomputable def c4596t : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x1c5a5c0028e2d58e2ae4000df1a4f40000302418c0000c09e830000302000a000163800280038ad0000000ca0400045a32815c9e00010300000000180015600006000000e2d180015601c64d0c630000302
noncomputable def c4596S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0xe238b40018000), (unpackWindows 9 3 5 0x15725c9e02ae4f43d06418c63180028000), c4596t⟩
theorem c4596t_closed : every (GhostNGram.checkLocal c4596M c4596S 2) c4596t.values = true := by
  decide +kernel
noncomputable def c4596 : VerifiedNonhalting4 := ⟨c4596M,
  GhostNGram.check_neverHalts c4596M c4596S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4596t_closed)⟩
noncomputable def c4597M : Machine 4 := unpackMachine4 20517277277
noncomputable def c4597tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xca04e5380002817a0e0000a05727800040c000000006000558000180000038b46000558071934
noncomputable def c4597tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x1c5a5c0028e2d58e2ae4000df1a4f40000382000a000e2b4a72800038241ca0000e08002800058e
noncomputable def c4597t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 73020033) c4597tl c4597tr
noncomputable def c4597S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0xe238b40018000), (unpackWindows 10 3 5 0xab92e4f015727a1e839ca741ca53940028000), c4597t⟩
theorem c4597tl_closed : every (GhostNGram.checkLocal c4597M c4597S 2) c4597tl.values = true := by
  decide +kernel
theorem c4597tr_closed : every (GhostNGram.checkLocal c4597M c4597S 2) c4597tr.values = true := by
  decide +kernel
theorem c4597t_closed : every (GhostNGram.checkLocal c4597M c4597S 2) c4597t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 73020033) c4597tl c4597tr (by decide +kernel) c4597tl_closed c4597tr_closed
noncomputable def c4597 : VerifiedNonhalting4 := ⟨c4597M,
  GhostNGram.check_neverHalts c4597M c4597S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4597t_closed)⟩
noncomputable def c4598M : Machine 4 := unpackMachine4 20517437277
noncomputable def c4598t : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x1c5a5c0028e2d58e2ae4000df1a4f4000038241ce0000e09e838000382000a000163800280038ad0000000ca0400045a32815c9e00010300000000180015600006000000e2d180015601c64d0e738000382
noncomputable def c4598S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0xe238b40018000), (unpackWindows 9 3 5 0x15725c9e02ae4f43d0741ce739c0028000), c4598t⟩
theorem c4598t_closed : every (GhostNGram.checkLocal c4598M c4598S 2) c4598t.values = true := by
  decide +kernel
noncomputable def c4598 : VerifiedNonhalting4 := ⟨c4598M,
  GhostNGram.check_neverHalts c4598M c4598S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4598t_closed)⟩
noncomputable def c4599M : Machine 4 := unpackMachine4 20515357297
noncomputable def c4599tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf103fc4f0cc3cf30ffcc3cfc00ff0000c0f0303c3c0fff0
noncomputable def c4599tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xffff3fffc0ff00fffc3ff0cff83ffe0cff43ffd0c0fbc03f
noncomputable def c4599t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12541) c4599tl c4599tr
noncomputable def c4599S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c4599t⟩
theorem c4599tl_closed : every (GhostNGram.checkLocal c4599M c4599S 2) c4599tl.values = true := by
  decide +kernel
theorem c4599tr_closed : every (GhostNGram.checkLocal c4599M c4599S 2) c4599tr.values = true := by
  decide +kernel
theorem c4599t_closed : every (GhostNGram.checkLocal c4599M c4599S 2) c4599t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12541) c4599tl c4599tr (by decide +kernel) c4599tl_closed c4599tr_closed
noncomputable def c4599 : VerifiedNonhalting4 := ⟨c4599M,
  GhostNGram.check_neverHalts c4599M c4599S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4599t_closed)⟩
noncomputable def c4600M : Machine 4 := unpackMachine4 20515357337
noncomputable def c4600tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf0cfc3000c3033c0cf3c03f000c3c30fcc3ff0
noncomputable def c4600tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffcf3e33f8ffe33f4ffdff300f10fc4c3e
noncomputable def c4600t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15564) c4600tl c4600tr
noncomputable def c4600S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4600t⟩
theorem c4600tl_closed : every (GhostNGram.checkLocal c4600M c4600S 1) c4600tl.values = true := by
  decide +kernel
theorem c4600tr_closed : every (GhostNGram.checkLocal c4600M c4600S 1) c4600tr.values = true := by
  decide +kernel
theorem c4600t_closed : every (GhostNGram.checkLocal c4600M c4600S 1) c4600t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15564) c4600tl c4600tr (by decide +kernel) c4600tl_closed c4600tr_closed
noncomputable def c4600 : VerifiedNonhalting4 := ⟨c4600M,
  GhostNGram.check_neverHalts c4600M c4600S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4600t_closed)⟩
noncomputable def c4601M : Machine 4 := unpackMachine4 20515357357
noncomputable def c4601tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fcc03c7c0cfc33cccf3c03f000c3c30fcc3ff0
noncomputable def c4601tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffccfe3ff80ff3ff4c3e30f4f3d33f4f3e
noncomputable def c4601t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c4601tl c4601tr
noncomputable def c4601S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4601t⟩
theorem c4601tl_closed : every (GhostNGram.checkLocal c4601M c4601S 1) c4601tl.values = true := by
  decide +kernel
theorem c4601tr_closed : every (GhostNGram.checkLocal c4601M c4601S 1) c4601tr.values = true := by
  decide +kernel
theorem c4601t_closed : every (GhostNGram.checkLocal c4601M c4601S 1) c4601t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c4601tl c4601tr (by decide +kernel) c4601tl_closed c4601tr_closed
noncomputable def c4601 : VerifiedNonhalting4 := ⟨c4601M,
  GhostNGram.check_neverHalts c4601M c4601S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4601t_closed)⟩
noncomputable def c4602M : Machine 4 := unpackMachine4 20515357377
noncomputable def c4602tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff33c0cf3303f000c3c30f3c3ff0
noncomputable def c4602tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffccfe3ff8c3e0fc4cfd3ff4f3e
noncomputable def c4602t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c4602tl c4602tr
noncomputable def c4602S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4602t⟩
theorem c4602tl_closed : every (GhostNGram.checkLocal c4602M c4602S 1) c4602tl.values = true := by
  decide +kernel
theorem c4602tr_closed : every (GhostNGram.checkLocal c4602M c4602S 1) c4602tr.values = true := by
  decide +kernel
theorem c4602t_closed : every (GhostNGram.checkLocal c4602M c4602S 1) c4602t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c4602tl c4602tr (by decide +kernel) c4602tl_closed c4602tr_closed
noncomputable def c4602 : VerifiedNonhalting4 := ⟨c4602M,
  GhostNGram.check_neverHalts c4602M c4602S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4602t_closed)⟩
noncomputable def c4603M : Machine 4 := unpackMachine4 20643357397
noncomputable def c4603tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cccff33c0cfc300ccf3c03f000c3c30fcc3ff0
noncomputable def c4603tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3f0ffcffe0c0cc3f30f8f3e0fc4cfd3ff4cfe
noncomputable def c4603t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c4603tl c4603tr
noncomputable def c4603S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4603t⟩
theorem c4603tl_closed : every (GhostNGram.checkLocal c4603M c4603S 1) c4603tl.values = true := by
  decide +kernel
theorem c4603tr_closed : every (GhostNGram.checkLocal c4603M c4603S 1) c4603tr.values = true := by
  decide +kernel
theorem c4603t_closed : every (GhostNGram.checkLocal c4603M c4603S 1) c4603t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c4603tl c4603tr (by decide +kernel) c4603tl_closed c4603tr_closed
noncomputable def c4603 : VerifiedNonhalting4 := ⟨c4603M,
  GhostNGram.check_neverHalts c4603M c4603S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4603t_closed)⟩
noncomputable def c4604M : Machine 4 := unpackMachine4 21283357397
noncomputable def c4604tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x333ff0f033f0c03c3cf000c3c30fcc03f0
noncomputable def c4604tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfd33c43f13fc7fccf3303cc3f300f1
noncomputable def c4604tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3276) c4604tll c4604tlr
noncomputable def c4604trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xffefcf8cfef3fbc3e3ff7ffd30f8f3e
noncomputable def c4604trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffffcfc3ff3ffc33f0cccc3ff0fcf3f
noncomputable def c4604tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16382) c4604trl c4604trr
noncomputable def c4604t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c4604tl c4604tr
noncomputable def c4604S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c4604t⟩
theorem c4604tll_closed : every (GhostNGram.checkLocal c4604M c4604S 1) c4604tll.values = true := by
  decide +kernel
theorem c4604tlr_closed : every (GhostNGram.checkLocal c4604M c4604S 1) c4604tlr.values = true := by
  decide +kernel
theorem c4604tl_closed : every (GhostNGram.checkLocal c4604M c4604S 1) c4604tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3276) c4604tll c4604tlr (by decide +kernel) c4604tll_closed c4604tlr_closed
theorem c4604trl_closed : every (GhostNGram.checkLocal c4604M c4604S 1) c4604trl.values = true := by
  decide +kernel
theorem c4604trr_closed : every (GhostNGram.checkLocal c4604M c4604S 1) c4604trr.values = true := by
  decide +kernel
theorem c4604tr_closed : every (GhostNGram.checkLocal c4604M c4604S 1) c4604tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16382) c4604trl c4604trr (by decide +kernel) c4604trl_closed c4604trr_closed
theorem c4604t_closed : every (GhostNGram.checkLocal c4604M c4604S 1) c4604t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c4604tl c4604tr (by decide +kernel) c4604tl_closed c4604tr_closed
noncomputable def c4604 : VerifiedNonhalting4 := ⟨c4604M,
  GhostNGram.check_neverHalts c4604M c4604S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4604t_closed)⟩
noncomputable def c4605M : Machine 4 := unpackMachine4 20515357437
noncomputable def c4605tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffcf3f03fc3ff3c3c00c3c300fc0cfc
noncomputable def c4605tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff3ff83ff3ffcc3e0fc4cfdf3f4cfe
noncomputable def c4605t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c4605tl c4605tr
noncomputable def c4605S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c4605t⟩
theorem c4605tl_closed : every (GhostNGram.checkLocal c4605M c4605S 1) c4605tl.values = true := by
  decide +kernel
theorem c4605tr_closed : every (GhostNGram.checkLocal c4605M c4605S 1) c4605tr.values = true := by
  decide +kernel
theorem c4605t_closed : every (GhostNGram.checkLocal c4605M c4605S 1) c4605t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c4605tl c4605tr (by decide +kernel) c4605tl_closed c4605tr_closed
noncomputable def c4605 : VerifiedNonhalting4 := ⟨c4605M,
  GhostNGram.check_neverHalts c4605M c4605S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4605t_closed)⟩
noncomputable def c4606M : Machine 4 := unpackMachine4 20515357457
noncomputable def c4606tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3f0fd0c3f4f0fd03fc4fffc003c7f03d03ff033fc3cff00ff0000c0f0303c3f03ffc
noncomputable def c4606tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xffff03ffc3fff0cffcf0ff00ffcf3ff0cffbfffd0c0f83ffd3cff7f3fd3fff43ffe
noncomputable def c4606t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13309) c4606tl c4606tr
noncomputable def c4606S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c4606t⟩
theorem c4606tl_closed : every (GhostNGram.checkLocal c4606M c4606S 2) c4606tl.values = true := by
  decide +kernel
theorem c4606tr_closed : every (GhostNGram.checkLocal c4606M c4606S 2) c4606tr.values = true := by
  decide +kernel
theorem c4606t_closed : every (GhostNGram.checkLocal c4606M c4606S 2) c4606t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13309) c4606tl c4606tr (by decide +kernel) c4606tl_closed c4606tr_closed
noncomputable def c4606 : VerifiedNonhalting4 := ⟨c4606M,
  GhostNGram.check_neverHalts c4606M c4606S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4606t_closed)⟩
noncomputable def c4607M : Machine 4 := unpackMachine4 20515517477
noncomputable def c4607tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33c7cf13ff3ffc03c7c3cf3f3c3000c30300fc03fc
noncomputable def c4607tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ffffff3ffbffe0fffc3e33fbc0233f7cfd30fbcfe
noncomputable def c4607t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c4607tl c4607tr
noncomputable def c4607S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c4607t⟩
theorem c4607tl_closed : every (GhostNGram.checkLocal c4607M c4607S 1) c4607tl.values = true := by
  decide +kernel
theorem c4607tr_closed : every (GhostNGram.checkLocal c4607M c4607S 1) c4607tr.values = true := by
  decide +kernel
theorem c4607t_closed : every (GhostNGram.checkLocal c4607M c4607S 1) c4607t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c4607tl c4607tr (by decide +kernel) c4607tl_closed c4607tr_closed
noncomputable def c4607 : VerifiedNonhalting4 := ⟨c4607M,
  GhostNGram.check_neverHalts c4607M c4607S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4607t_closed)⟩
noncomputable def c4608M : Machine 4 := unpackMachine4 20515677477
noncomputable def c4608tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xca04c5300002817a4c0000a05737800048c000000006000558000180000038b460005580719b4
noncomputable def c4608tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x1c5a5c0028e2d58e2ae6000df1a6f48000302000a000e2b4a628000302498a0000c08002800058e
noncomputable def c4608t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 73020033) c4608tl c4608tr
noncomputable def c4608S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0xe238b40018000), (unpackWindows 10 3 5 0xab9ae6f015737a5e9318a6498a53140028000), c4608t⟩
theorem c4608tl_closed : every (GhostNGram.checkLocal c4608M c4608S 2) c4608tl.values = true := by
  decide +kernel
theorem c4608tr_closed : every (GhostNGram.checkLocal c4608M c4608S 2) c4608tr.values = true := by
  decide +kernel
theorem c4608t_closed : every (GhostNGram.checkLocal c4608M c4608S 2) c4608t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 73020033) c4608tl c4608tr (by decide +kernel) c4608tl_closed c4608tr_closed
noncomputable def c4608 : VerifiedNonhalting4 := ⟨c4608M,
  GhostNGram.check_neverHalts c4608M c4608S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4608t_closed)⟩
noncomputable def c4609M : Machine 4 := unpackMachine4 20515837477
noncomputable def c4609tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xf3ff00ffcc3ff0f3fc3c3f3f0fcfcff3fff0f3fc0fff003fc000303c0c3f030c3fc3f03c
noncomputable def c4609tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3ffd3c3f7f0fd0c3f4fff1fffc730fdc3fc700f103fc7fffccfff0fffc003c7cff1
noncomputable def c4609tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16380) c4609tll c4609tlr
noncomputable def c4609trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x33ffefcff83ffeccffbf0fe0cff8f3fe0c0fbc002fc00800023fff7fffdc000bf03e
noncomputable def c4609trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3ffffcfffcfffff3ffc0fffc3ffc3fff3cffc33ffccfff03ffffff803fff0ffff3ff
noncomputable def c4609tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65534) c4609trl c4609trr
noncomputable def c4609t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212989) c4609tl c4609tr
noncomputable def c4609S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 7 3 2 0x3f3f30fcc00), c4609t⟩
theorem c4609tll_closed : every (GhostNGram.checkLocal c4609M c4609S 2) c4609tll.values = true := by
  decide +kernel
theorem c4609tlr_closed : every (GhostNGram.checkLocal c4609M c4609S 2) c4609tlr.values = true := by
  decide +kernel
theorem c4609tl_closed : every (GhostNGram.checkLocal c4609M c4609S 2) c4609tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16380) c4609tll c4609tlr (by decide +kernel) c4609tll_closed c4609tlr_closed
theorem c4609trl_closed : every (GhostNGram.checkLocal c4609M c4609S 2) c4609trl.values = true := by
  decide +kernel
theorem c4609trr_closed : every (GhostNGram.checkLocal c4609M c4609S 2) c4609trr.values = true := by
  decide +kernel
theorem c4609tr_closed : every (GhostNGram.checkLocal c4609M c4609S 2) c4609tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65534) c4609trl c4609trr (by decide +kernel) c4609trl_closed c4609trr_closed
theorem c4609t_closed : every (GhostNGram.checkLocal c4609M c4609S 2) c4609t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212989) c4609tl c4609tr (by decide +kernel) c4609tl_closed c4609tr_closed
noncomputable def c4609 : VerifiedNonhalting4 := ⟨c4609M,
  GhostNGram.check_neverHalts c4609M c4609S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4609t_closed)⟩
noncomputable def c4610M : Machine 4 := unpackMachine4 20516317477
noncomputable def c4610tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf10fc43fc3ff3ffc30f3c3c00c3c300fc3cfc
noncomputable def c4610tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffcffefff83fff0f8cfef3f7c0230fbcfe
noncomputable def c4610t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c4610tl c4610tr
noncomputable def c4610S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c4610t⟩
theorem c4610tl_closed : every (GhostNGram.checkLocal c4610M c4610S 1) c4610tl.values = true := by
  decide +kernel
theorem c4610tr_closed : every (GhostNGram.checkLocal c4610M c4610S 1) c4610tr.values = true := by
  decide +kernel
theorem c4610t_closed : every (GhostNGram.checkLocal c4610M c4610S 1) c4610t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c4610tl c4610tr (by decide +kernel) c4610tl_closed c4610tr_closed
noncomputable def c4610 : VerifiedNonhalting4 := ⟨c4610M,
  GhostNGram.check_neverHalts c4610M c4610S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4610t_closed)⟩
noncomputable def c4611M : Machine 4 := unpackMachine4 20516477477
noncomputable def c4611tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c3d33f43f1fff00f130f7cfc0ff03f000c3c30f0f0ffc
noncomputable def c4611tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfffffffcff03fccff0fffcfe3ffbc3ef008c3e33fbffe
noncomputable def c4611t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c4611tl c4611tr
noncomputable def c4611S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c4611t⟩
theorem c4611tl_closed : every (GhostNGram.checkLocal c4611M c4611S 1) c4611tl.values = true := by
  decide +kernel
theorem c4611tr_closed : every (GhostNGram.checkLocal c4611M c4611S 1) c4611tr.values = true := by
  decide +kernel
theorem c4611t_closed : every (GhostNGram.checkLocal c4611M c4611S 1) c4611t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c4611tl c4611tr (by decide +kernel) c4611tl_closed c4611tr_closed
noncomputable def c4611 : VerifiedNonhalting4 := ⟨c4611M,
  GhostNGram.check_neverHalts c4611M c4611S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4611t_closed)⟩
noncomputable def c4612M : Machine 4 := unpackMachine4 20516637477
noncomputable def c4612tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f133f4ffcfff00f1f0f3cfc00c3c300fc03fc
noncomputable def c4612tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffffe0ffcfff33fbcfef008c3ef0f8ffe
noncomputable def c4612t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c4612tl c4612tr
noncomputable def c4612S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c4612t⟩
theorem c4612tl_closed : every (GhostNGram.checkLocal c4612M c4612S 1) c4612tl.values = true := by
  decide +kernel
theorem c4612tr_closed : every (GhostNGram.checkLocal c4612M c4612S 1) c4612tr.values = true := by
  decide +kernel
theorem c4612t_closed : every (GhostNGram.checkLocal c4612M c4612S 1) c4612t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c4612tl c4612tr (by decide +kernel) c4612tl_closed c4612tr_closed
noncomputable def c4612 : VerifiedNonhalting4 := ⟨c4612M,
  GhostNGram.check_neverHalts c4612M c4612S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4612t_closed)⟩
noncomputable def c4613M : Machine 4 := unpackMachine4 20516797477
noncomputable def c4613tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f133f7ffc0ff0ffc03c40fc33f03f000c3c30f0f3cfc
noncomputable def c4613tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ffffff30ffc3f0fffcfe3ffbc3ef008c3e33fbffe
noncomputable def c4613t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c4613tl c4613tr
noncomputable def c4613S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c4613t⟩
theorem c4613tl_closed : every (GhostNGram.checkLocal c4613M c4613S 1) c4613tl.values = true := by
  decide +kernel
theorem c4613tr_closed : every (GhostNGram.checkLocal c4613M c4613S 1) c4613tr.values = true := by
  decide +kernel
theorem c4613t_closed : every (GhostNGram.checkLocal c4613M c4613S 1) c4613t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c4613tl c4613tr (by decide +kernel) c4613tl_closed c4613tr_closed
noncomputable def c4613 : VerifiedNonhalting4 := ⟨c4613M,
  GhostNGram.check_neverHalts c4613M c4613S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4613t_closed)⟩
noncomputable def c4614M : Machine 4 := unpackMachine4 20517117477
noncomputable def c4614tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f133f4ffcfff00f1f0f3cfc00c3c300fc03fc
noncomputable def c4614tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffffe0ffcfff33fbcfef0c8c3ef0f8ffe
noncomputable def c4614t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c4614tl c4614tr
noncomputable def c4614S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c4614t⟩
theorem c4614tl_closed : every (GhostNGram.checkLocal c4614M c4614S 1) c4614tl.values = true := by
  decide +kernel
theorem c4614tr_closed : every (GhostNGram.checkLocal c4614M c4614S 1) c4614tr.values = true := by
  decide +kernel
theorem c4614t_closed : every (GhostNGram.checkLocal c4614M c4614S 1) c4614t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c4614tl c4614tr (by decide +kernel) c4614tl_closed c4614tr_closed
noncomputable def c4614 : VerifiedNonhalting4 := ⟨c4614M,
  GhostNGram.check_neverHalts c4614M c4614S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4614t_closed)⟩
noncomputable def c4615M : Machine 4 := unpackMachine4 20517277477
noncomputable def c4615tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf10fc4ffcfff3c31f0f3cfc00c3c300fc03fc
noncomputable def c4615tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffcffefff83fff0f8cfef3f7c3230fbcfe
noncomputable def c4615t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c4615tl c4615tr
noncomputable def c4615S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c4615t⟩
theorem c4615tl_closed : every (GhostNGram.checkLocal c4615M c4615S 1) c4615tl.values = true := by
  decide +kernel
theorem c4615tr_closed : every (GhostNGram.checkLocal c4615M c4615S 1) c4615tr.values = true := by
  decide +kernel
theorem c4615t_closed : every (GhostNGram.checkLocal c4615M c4615S 1) c4615t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c4615tl c4615tr (by decide +kernel) c4615tl_closed c4615tr_closed
noncomputable def c4615 : VerifiedNonhalting4 := ⟨c4615M,
  GhostNGram.check_neverHalts c4615M c4615S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4615t_closed)⟩
noncomputable def c4616M : Machine 4 := unpackMachine4 20517437477
noncomputable def c4616tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f133f4ffcfff00f1f0f3cfc00c3c300fc03fc
noncomputable def c4616tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffffe0ffcfff33fbcfef0c8c3ef0f8ffe
noncomputable def c4616t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c4616tl c4616tr
noncomputable def c4616S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c4616t⟩
theorem c4616tl_closed : every (GhostNGram.checkLocal c4616M c4616S 1) c4616tl.values = true := by
  decide +kernel
theorem c4616tr_closed : every (GhostNGram.checkLocal c4616M c4616S 1) c4616tr.values = true := by
  decide +kernel
theorem c4616t_closed : every (GhostNGram.checkLocal c4616M c4616S 1) c4616t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c4616tl c4616tr (by decide +kernel) c4616tl_closed c4616tr_closed
noncomputable def c4616 : VerifiedNonhalting4 := ⟨c4616M,
  GhostNGram.check_neverHalts c4616M c4616S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4616t_closed)⟩
noncomputable def c4617M : Machine 4 := unpackMachine4 20517917477
noncomputable def c4617tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf10fc43fc3ff3ffcf0f0cfc00c3c300fc3cfc
noncomputable def c4617tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffcffefff83fff0f8cfef3f7c3230fbcfe
noncomputable def c4617t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c4617tl c4617tr
noncomputable def c4617S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c4617t⟩
theorem c4617tl_closed : every (GhostNGram.checkLocal c4617M c4617S 1) c4617tl.values = true := by
  decide +kernel
theorem c4617tr_closed : every (GhostNGram.checkLocal c4617M c4617S 1) c4617tr.values = true := by
  decide +kernel
theorem c4617t_closed : every (GhostNGram.checkLocal c4617M c4617S 1) c4617t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c4617tl c4617tr (by decide +kernel) c4617tl_closed c4617tr_closed
noncomputable def c4617 : VerifiedNonhalting4 := ⟨c4617M,
  GhostNGram.check_neverHalts c4617M c4617S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4617t_closed)⟩
noncomputable def c4618M : Machine 4 := unpackMachine4 20518077477
noncomputable def c4618tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f133f4ffcfff00f1f0f3cfc00c3c300fc03fc
noncomputable def c4618tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffffe0ffcfff33fbcfef0c8c3ef0f8ffe
noncomputable def c4618t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c4618tl c4618tr
noncomputable def c4618S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c4618t⟩
theorem c4618tl_closed : every (GhostNGram.checkLocal c4618M c4618S 1) c4618tl.values = true := by
  decide +kernel
theorem c4618tr_closed : every (GhostNGram.checkLocal c4618M c4618S 1) c4618tr.values = true := by
  decide +kernel
theorem c4618t_closed : every (GhostNGram.checkLocal c4618M c4618S 1) c4618t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c4618tl c4618tr (by decide +kernel) c4618tl_closed c4618tr_closed
noncomputable def c4618 : VerifiedNonhalting4 := ⟨c4618M,
  GhostNGram.check_neverHalts c4618M c4618S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4618t_closed)⟩
noncomputable def c4619M : Machine 4 := unpackMachine4 20518237477
noncomputable def c4619tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f133f4ffcfff00f1f0f3cfc00c3c300fc03fc
noncomputable def c4619tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffffe0ffcfff33fbcfef0c8c3ef0f8ffe
noncomputable def c4619t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c4619tl c4619tr
noncomputable def c4619S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c4619t⟩
theorem c4619tl_closed : every (GhostNGram.checkLocal c4619M c4619S 1) c4619tl.values = true := by
  decide +kernel
theorem c4619tr_closed : every (GhostNGram.checkLocal c4619M c4619S 1) c4619tr.values = true := by
  decide +kernel
theorem c4619t_closed : every (GhostNGram.checkLocal c4619M c4619S 1) c4619t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c4619tl c4619tr (by decide +kernel) c4619tl_closed c4619tr_closed
noncomputable def c4619 : VerifiedNonhalting4 := ⟨c4619M,
  GhostNGram.check_neverHalts c4619M c4619S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4619t_closed)⟩
noncomputable def c4620M : Machine 4 := unpackMachine4 20518397477
noncomputable def c4620tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33f7cfdfff00f10fc7cfc0ff03f000c3c30f0f0ffc
noncomputable def c4620tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffccfff3fc3fff3f8ffe30fbc3e33fbffe
noncomputable def c4620t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c4620tl c4620tr
noncomputable def c4620S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c4620t⟩
theorem c4620tl_closed : every (GhostNGram.checkLocal c4620M c4620S 1) c4620tl.values = true := by
  decide +kernel
theorem c4620tr_closed : every (GhostNGram.checkLocal c4620M c4620S 1) c4620tr.values = true := by
  decide +kernel
theorem c4620t_closed : every (GhostNGram.checkLocal c4620M c4620S 1) c4620t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c4620tl c4620tr (by decide +kernel) c4620tl_closed c4620tr_closed
noncomputable def c4620 : VerifiedNonhalting4 := ⟨c4620M,
  GhostNGram.check_neverHalts c4620M c4620S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4620t_closed)⟩
noncomputable def c4621M : Machine 4 := unpackMachine4 20515357497
noncomputable def c4621tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3fc4fffc003c4f0fc000c0f03003fc0f3fc
noncomputable def c4621tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xffffc03fffcffff03f0c0f833fe0fffbf0ff
noncomputable def c4621t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12541) c4621tl c4621tr
noncomputable def c4621S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c4621t⟩
theorem c4621tl_closed : every (GhostNGram.checkLocal c4621M c4621S 2) c4621tl.values = true := by
  decide +kernel
theorem c4621tr_closed : every (GhostNGram.checkLocal c4621M c4621S 2) c4621tr.values = true := by
  decide +kernel
theorem c4621t_closed : every (GhostNGram.checkLocal c4621M c4621S 2) c4621t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12541) c4621tl c4621tr (by decide +kernel) c4621tl_closed c4621tr_closed
noncomputable def c4621 : VerifiedNonhalting4 := ⟨c4621M,
  GhostNGram.check_neverHalts c4621M c4621S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4621t_closed)⟩
noncomputable def c4622M : Machine 4 := unpackMachine4 20515357537
noncomputable def c4622t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffccfe3ff8cfd03c43f130f8ffcf3f03fcf0f0030f0c03f033f3ffc
noncomputable def c4622S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4622t⟩
theorem c4622t_closed : every (GhostNGram.checkLocal c4622M c4622S 1) c4622t.values = true := by
  decide +kernel
noncomputable def c4622 : VerifiedNonhalting4 := ⟨c4622M,
  GhostNGram.check_neverHalts c4622M c4622S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4622t_closed)⟩
noncomputable def c4623M : Machine 4 := unpackMachine4 20515357557
noncomputable def c4623t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ff83ff30f8cfd3ff4cfe03c7cfcfff03f000c3c30f0f03f1
noncomputable def c4623S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4623t⟩
theorem c4623t_closed : every (GhostNGram.checkLocal c4623M c4623S 1) c4623t.values = true := by
  decide +kernel
noncomputable def c4623 : VerifiedNonhalting4 := ⟨c4623M,
  GhostNGram.check_neverHalts c4623M c4623S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4623t_closed)⟩
noncomputable def c4624M : Machine 4 := unpackMachine4 20515357577
noncomputable def c4624t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffe0ffcc3e0fc4cfd33fbcfcfff03f000c3c30f0f00f1
noncomputable def c4624S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4624t⟩
theorem c4624t_closed : every (GhostNGram.checkLocal c4624M c4624S 1) c4624t.values = true := by
  decide +kernel
noncomputable def c4624 : VerifiedNonhalting4 := ⟨c4624M,
  GhostNGram.check_neverHalts c4624M c4624S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4624t_closed)⟩
noncomputable def c4625M : Machine 4 := unpackMachine4 21795357237
noncomputable def c4625tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xff1fc33000f1f03c7c00c000c300303c0c0f0cc
noncomputable def c4625tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c3ff0cffbf3fe00ffc303efffc430fdcc3f7303e
noncomputable def c4625t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65521) c4625tl c4625tr
noncomputable def c4625S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0xfcfcc3f00), c4625t⟩
theorem c4625tl_closed : every (GhostNGram.checkLocal c4625M c4625S 2) c4625tl.values = true := by
  decide +kernel
theorem c4625tr_closed : every (GhostNGram.checkLocal c4625M c4625S 2) c4625tr.values = true := by
  decide +kernel
theorem c4625t_closed : every (GhostNGram.checkLocal c4625M c4625S 2) c4625t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65521) c4625tl c4625tr (by decide +kernel) c4625tl_closed c4625tr_closed
noncomputable def c4625 : VerifiedNonhalting4 := ⟨c4625M,
  GhostNGram.check_neverHalts c4625M c4625S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4625t_closed)⟩
noncomputable def c4626M : Machine 4 := unpackMachine4 21923357257
noncomputable def c4626t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf0c300ffc30fd0c0f833fe003c40ff1000c0f0303c333c03d
noncomputable def c4626S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0xf0c0), c4626t⟩
theorem c4626t_closed : every (GhostNGram.checkLocal c4626M c4626S 2) c4626t.values = true := by
  decide +kernel
noncomputable def c4626 : VerifiedNonhalting4 := ⟨c4626M,
  GhostNGram.check_neverHalts c4626M c4626S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4626t_closed)⟩
noncomputable def c4627M : Machine 4 := unpackMachine4 22051357257
noncomputable def c4627tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x280039a52e5c0000e36b97000038d000039b4a0735cb66d74c0000000ca04000366d281cd7239b5d3335c800374c017239b5d3335c80001800000000060005480001800172000dd3005cb66d74c
noncomputable def c4627tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x2e6a39b6796b9a8e6d9e5ae6a000e796b974db3bb52e6a000e7940028e6d9e5ae5c01ceed735cb671aa92e5c01ceed735c8e71aa9cd720046aa405c8e71aa90172d9c6aa4b974db3bb5
noncomputable def c4627tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 24830352041) c4627tll c4627tlr
noncomputable def c4627trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x136cda5cb95000089fae6b36cf31ab9a8073cc62e6b36cf3180000073697ae6a0003318002cdb3cb62e6a0003318002800048e2e6ad9b6796b9ab66d9e5000a01cf2d8b9a8073cc6
noncomputable def c4627trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x2e5536ce37eb954db38df2e5401ce37c05ccdb36d7cd7336cdb5eb9500738df017201cdb5c05cb67753bcd72d9dd4ec05c8e7753b0172001d4ef35c800753bcd7239dd4ef35c80736d7
noncomputable def c4627tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2994934384799) c4627trl c4627trr
noncomputable def c4627t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 728160741) c4627tl c4627tr
noncomputable def c4627S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x26d980736cda39b40018000), (unpackWindows 6 3 5 0x335c80b9ae6a5cd40028000), c4627t⟩
theorem c4627tll_closed : every (GhostNGram.checkLocal c4627M c4627S 2) c4627tll.values = true := by
  decide +kernel
theorem c4627tlr_closed : every (GhostNGram.checkLocal c4627M c4627S 2) c4627tlr.values = true := by
  decide +kernel
theorem c4627tl_closed : every (GhostNGram.checkLocal c4627M c4627S 2) c4627tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 24830352041) c4627tll c4627tlr (by decide +kernel) c4627tll_closed c4627tlr_closed
theorem c4627trl_closed : every (GhostNGram.checkLocal c4627M c4627S 2) c4627trl.values = true := by
  decide +kernel
theorem c4627trr_closed : every (GhostNGram.checkLocal c4627M c4627S 2) c4627trr.values = true := by
  decide +kernel
theorem c4627tr_closed : every (GhostNGram.checkLocal c4627M c4627S 2) c4627tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2994934384799) c4627trl c4627trr (by decide +kernel) c4627trl_closed c4627trr_closed
theorem c4627t_closed : every (GhostNGram.checkLocal c4627M c4627S 2) c4627t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 728160741) c4627tl c4627tr (by decide +kernel) c4627tl_closed c4627tr_closed
noncomputable def c4627 : VerifiedNonhalting4 := ⟨c4627M,
  GhostNGram.check_neverHalts c4627M c4627S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4627t_closed)⟩
noncomputable def c4628M : Machine 4 := unpackMachine4 22179357257
noncomputable def c4628tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xffc73ff1f03c400f1303c40ff13c330f30cfcc30330c000c0f030ccc33f0cc
noncomputable def c4628tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x30fffc3fffc30ff3fe3c30c03ff0cff8303ecc0f830fdfffc7c03dcc3f4f3fe
noncomputable def c4628t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65521) c4628tl c4628tr
noncomputable def c4628S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0x3f3f30fc300), c4628t⟩
theorem c4628tl_closed : every (GhostNGram.checkLocal c4628M c4628S 2) c4628tl.values = true := by
  decide +kernel
theorem c4628tr_closed : every (GhostNGram.checkLocal c4628M c4628S 2) c4628tr.values = true := by
  decide +kernel
theorem c4628t_closed : every (GhostNGram.checkLocal c4628M c4628S 2) c4628t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65521) c4628tl c4628tr (by decide +kernel) c4628tl_closed c4628tr_closed
noncomputable def c4628 : VerifiedNonhalting4 := ⟨c4628M,
  GhostNGram.check_neverHalts c4628M c4628S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4628t_closed)⟩
noncomputable def c4629M : Machine 4 := unpackMachine4 22243357257
noncomputable def c4629tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2179d72c854daf6000e15217980ec854017603b215005d800385400000000600054800018085e600006026bd8003854
noncomputable def c4629tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x17b8000038d0000cabca040003eaf2812ee00000e3400000032810176cabe1526bdb2af854daf6cabe1500000eaf281
noncomputable def c4629tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 25190123604) c4629tlll c4629tllr
noncomputable def c4629tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x21798eaf5c15ee076572f4bb86595cbd5ee196572f4bb832b9bb1bce0001eec4bb80007bb1bce0cae6ec4bb81d95cbd
noncomputable def c4629tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xbcd603b2bb770bb2afacd000a03b2bb770b8003acd85e6fabd70405dbeaf5c19c2e000eb3670bb2afacd
noncomputable def c4629tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 25114113473) c4629tlrl c4629tlrr
noncomputable def c4629tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 671103653) c4629tll c4629tlr
noncomputable def c4629trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2f358075dbe9c2e000267b70b800099e000a01d76f8002b2afaed000b5cb2bb6f35d72caed2ed75cb2bb4002800048e
noncomputable def c4629trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x9c2f965679a70b9d959e6dc2e765679af35d5f5dbe000a76576f8002e595dbe000b57d76f8bb5d5f5dbe
noncomputable def c4629trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 804635762110) c4629trll c4629trlr
noncomputable def c4629trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x5d800764301767655ebe179e5957af01779655ebc00055f5797000001d5e5c0001d9579700019655e5e1799d957af
noncomputable def c4629trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x2ee157d5f7cbb800757dfbce157d5f7f6bdb2b9643daf6001d90c05db2b96439af6cae590ef3800757df
noncomputable def c4629trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2662208665155) c4629trrl c4629trrr
noncomputable def c4629tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3782764747238) c4629trl c4629trr
noncomputable def c4629t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 804636248813) c4629tl c4629tr
noncomputable def c4629S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0xcae6afae5953b2a01d5957d72c01d8001c0018000), (unpackWindows 12 3 5 0xdaf735ec05dee179c2f0bccbb85e702ed779ac0028000), c4629t⟩
theorem c4629tlll_closed : every (GhostNGram.checkLocal c4629M c4629S 2) c4629tlll.values = true := by
  decide +kernel
theorem c4629tllr_closed : every (GhostNGram.checkLocal c4629M c4629S 2) c4629tllr.values = true := by
  decide +kernel
theorem c4629tll_closed : every (GhostNGram.checkLocal c4629M c4629S 2) c4629tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 25190123604) c4629tlll c4629tllr (by decide +kernel) c4629tlll_closed c4629tllr_closed
theorem c4629tlrl_closed : every (GhostNGram.checkLocal c4629M c4629S 2) c4629tlrl.values = true := by
  decide +kernel
theorem c4629tlrr_closed : every (GhostNGram.checkLocal c4629M c4629S 2) c4629tlrr.values = true := by
  decide +kernel
theorem c4629tlr_closed : every (GhostNGram.checkLocal c4629M c4629S 2) c4629tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 25114113473) c4629tlrl c4629tlrr (by decide +kernel) c4629tlrl_closed c4629tlrr_closed
theorem c4629tl_closed : every (GhostNGram.checkLocal c4629M c4629S 2) c4629tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 671103653) c4629tll c4629tlr (by decide +kernel) c4629tll_closed c4629tlr_closed
theorem c4629trll_closed : every (GhostNGram.checkLocal c4629M c4629S 2) c4629trll.values = true := by
  decide +kernel
theorem c4629trlr_closed : every (GhostNGram.checkLocal c4629M c4629S 2) c4629trlr.values = true := by
  decide +kernel
theorem c4629trl_closed : every (GhostNGram.checkLocal c4629M c4629S 2) c4629trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 804635762110) c4629trll c4629trlr (by decide +kernel) c4629trll_closed c4629trlr_closed
theorem c4629trrl_closed : every (GhostNGram.checkLocal c4629M c4629S 2) c4629trrl.values = true := by
  decide +kernel
theorem c4629trrr_closed : every (GhostNGram.checkLocal c4629M c4629S 2) c4629trrr.values = true := by
  decide +kernel
theorem c4629trr_closed : every (GhostNGram.checkLocal c4629M c4629S 2) c4629trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2662208665155) c4629trrl c4629trrr (by decide +kernel) c4629trrl_closed c4629trrr_closed
theorem c4629tr_closed : every (GhostNGram.checkLocal c4629M c4629S 2) c4629tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3782764747238) c4629trl c4629trr (by decide +kernel) c4629trl_closed c4629trr_closed
theorem c4629t_closed : every (GhostNGram.checkLocal c4629M c4629S 2) c4629t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 804636248813) c4629tl c4629tr (by decide +kernel) c4629tl_closed c4629tr_closed
noncomputable def c4629 : VerifiedNonhalting4 := ⟨c4629M,
  GhostNGram.check_neverHalts c4629M c4629S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4629t_closed)⟩
noncomputable def c4630M : Machine 4 := unpackMachine4 22307357257
noncomputable def c4630tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3c0fd0c3f40ff13ff3000f1f00f4fff03c330f0f0000c0f0303cfc0f3cc
noncomputable def c4630tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3ff03ffcf3c30fff8f0c33ff0c333e0fcf83ffd0cff7cffd0c0f833fe
noncomputable def c4630t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246781) c4630tl c4630tr
noncomputable def c4630S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c4630t⟩
theorem c4630tl_closed : every (GhostNGram.checkLocal c4630M c4630S 2) c4630tl.values = true := by
  decide +kernel
theorem c4630tr_closed : every (GhostNGram.checkLocal c4630M c4630S 2) c4630tr.values = true := by
  decide +kernel
theorem c4630t_closed : every (GhostNGram.checkLocal c4630M c4630S 2) c4630t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246781) c4630tl c4630tr (by decide +kernel) c4630tl_closed c4630tr_closed
noncomputable def c4630 : VerifiedNonhalting4 := ⟨c4630M,
  GhostNGram.check_neverHalts c4630M c4630S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4630t_closed)⟩
noncomputable def c4631M : Machine 4 := unpackMachine4 22371357257
noncomputable def c4631tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3c33df3cf7c03d003c40ff1f30f4ff303c330fc30000c0f0303ccc0fccc
noncomputable def c4631tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x333f00ffcfcc303c0cf0c300f0c33fe0000c303e033f43cfd0f0f80c03
noncomputable def c4631t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12541) c4631tl c4631tr
noncomputable def c4631S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0xfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c4631t⟩
theorem c4631tl_closed : every (GhostNGram.checkLocal c4631M c4631S 2) c4631tl.values = true := by
  decide +kernel
theorem c4631tr_closed : every (GhostNGram.checkLocal c4631M c4631S 2) c4631tr.values = true := by
  decide +kernel
theorem c4631t_closed : every (GhostNGram.checkLocal c4631M c4631S 2) c4631t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12541) c4631tl c4631tr (by decide +kernel) c4631tl_closed c4631tr_closed
noncomputable def c4631 : VerifiedNonhalting4 := ⟨c4631M,
  GhostNGram.check_neverHalts c4631M c4631S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4631t_closed)⟩
noncomputable def c4632M : Machine 4 := unpackMachine4 22563357257
noncomputable def c4632tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf0ff433fd0c3f7f03df03f7f0fd03fc4ffcc003c4f0cc000c0f0303cf33c03d
noncomputable def c4632tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3ffcffff00ffcfff33c3fcf3ff3c3cc33fe0fffbfffdf3ff43ffd0c0f8f3f3
noncomputable def c4632t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259069) c4632tl c4632tr
noncomputable def c4632S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c4632t⟩
theorem c4632tl_closed : every (GhostNGram.checkLocal c4632M c4632S 2) c4632tl.values = true := by
  decide +kernel
theorem c4632tr_closed : every (GhostNGram.checkLocal c4632M c4632S 2) c4632tr.values = true := by
  decide +kernel
theorem c4632t_closed : every (GhostNGram.checkLocal c4632M c4632S 2) c4632t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259069) c4632tl c4632tr (by decide +kernel) c4632tl_closed c4632tr_closed
noncomputable def c4632 : VerifiedNonhalting4 := ⟨c4632M,
  GhostNGram.check_neverHalts c4632M c4632S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4632t_closed)⟩
noncomputable def c4633M : Machine 4 := unpackMachine4 22627357257
noncomputable def c4633tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x17359d5d3000000032818ae359d5d332b88e7574c017239d5d332b8d67574c0172000dd322b8800374ccae2000dd322b88000180000000006000548000180cae200006022b88e7574c
noncomputable def c4633tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0xb970073bd55c5d3acef54b95d6759c52e5639d6715715d6759c55c5c01cef5571580039c52e56000e714b97000038d000159b4a05717000038d000a000e6957158e759c5
noncomputable def c4633tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 15127169) c4633tll c4633tlr
noncomputable def c4633trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x13acda5e2b88073aaf2e573ace378b9580738de5c573ace3780000073697000b3acf2d8b95800089e000a01cf2d8002800048e000a39d6794002d6759e55c56000227971580738de
noncomputable def c4633trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x32b8d6775bb017359dd6ec05c8e775bb8ae239dd6ef2b88e775bb8ae359dd6ee2b880075bbcae2001d6ef2b8ceb3aaf017201ceabe2b8ceb3aaf01733aceabc05c80075bb
noncomputable def c4633tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3485500652207) c4633trl c4633trr
noncomputable def c4633t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 796530523093) c4633tl c4633tr
noncomputable def c4633S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x2b3a8e759d6601cc0018000), (unpackWindows 7 3 5 0x2e72b8c5712e56b8ac0028000), c4633t⟩
theorem c4633tll_closed : every (GhostNGram.checkLocal c4633M c4633S 2) c4633tll.values = true := by
  decide +kernel
theorem c4633tlr_closed : every (GhostNGram.checkLocal c4633M c4633S 2) c4633tlr.values = true := by
  decide +kernel
theorem c4633tl_closed : every (GhostNGram.checkLocal c4633M c4633S 2) c4633tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 15127169) c4633tll c4633tlr (by decide +kernel) c4633tll_closed c4633tlr_closed
theorem c4633trl_closed : every (GhostNGram.checkLocal c4633M c4633S 2) c4633trl.values = true := by
  decide +kernel
theorem c4633trr_closed : every (GhostNGram.checkLocal c4633M c4633S 2) c4633trr.values = true := by
  decide +kernel
theorem c4633tr_closed : every (GhostNGram.checkLocal c4633M c4633S 2) c4633tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3485500652207) c4633trl c4633trr (by decide +kernel) c4633trl_closed c4633trr_closed
theorem c4633t_closed : every (GhostNGram.checkLocal c4633M c4633S 2) c4633t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 796530523093) c4633tl c4633tr (by decide +kernel) c4633tl_closed c4633tr_closed
noncomputable def c4633 : VerifiedNonhalting4 := ⟨c4633M,
  GhostNGram.check_neverHalts c4633M c4633S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4633t_closed)⟩
noncomputable def c4634M : Machine 4 := unpackMachine4 22691357257
noncomputable def c4634tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3cffd3cff40ffd3c3f7c0fd0c3f7c3fd03fc4ffcc003c4f0cc000c0f0303cf33c03d
noncomputable def c4634tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xffffffff0cffff0ff00ffff3ff3ffccf3f303fcc3ffe0c0f833fe3c3cff03f
noncomputable def c4634t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65533) c4634tl c4634tr
noncomputable def c4634S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c4634t⟩
theorem c4634tl_closed : every (GhostNGram.checkLocal c4634M c4634S 2) c4634tl.values = true := by
  decide +kernel
theorem c4634tr_closed : every (GhostNGram.checkLocal c4634M c4634S 2) c4634tr.values = true := by
  decide +kernel
theorem c4634t_closed : every (GhostNGram.checkLocal c4634M c4634S 2) c4634t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65533) c4634tl c4634tr (by decide +kernel) c4634tl_closed c4634tr_closed
noncomputable def c4634 : VerifiedNonhalting4 := ⟨c4634M,
  GhostNGram.check_neverHalts c4634M c4634S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4634t_closed)⟩
noncomputable def c4635M : Machine 4 := unpackMachine4 22819357257
noncomputable def c4635tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x30fd303f7c0fd03fc4ffcc003c7c03d03f3033cc3cf300ff0000c0f0303c3303fcc
noncomputable def c4635tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3ff0ffccfff33cfccf0f30cfcc0ff30cffbcffd0c0f80ffd30ff7c3fd33ff43ffe
noncomputable def c4635t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1021) c4635tl c4635tr
noncomputable def c4635S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c4635t⟩
theorem c4635tl_closed : every (GhostNGram.checkLocal c4635M c4635S 2) c4635tl.values = true := by
  decide +kernel
theorem c4635tr_closed : every (GhostNGram.checkLocal c4635M c4635S 2) c4635tr.values = true := by
  decide +kernel
theorem c4635t_closed : every (GhostNGram.checkLocal c4635M c4635S 2) c4635t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1021) c4635tl c4635tr (by decide +kernel) c4635tl_closed c4635tr_closed
noncomputable def c4635 : VerifiedNonhalting4 := ⟨c4635M,
  GhostNGram.check_neverHalts c4635M c4635S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4635t_closed)⟩
noncomputable def c4636M : Machine 4 := unpackMachine4 22883357257
noncomputable def c4636tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30fdf0ff40ff1f00f7c0fd3cf30ffcc000c0f0303c33000f1
noncomputable def c4636tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3ffcf3f33ffcc03ff0cff83ffef3ff43ffd0c0f8f0f3
noncomputable def c4636t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13309) c4636tl c4636tr
noncomputable def c4636S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c4636t⟩
theorem c4636tl_closed : every (GhostNGram.checkLocal c4636M c4636S 2) c4636tl.values = true := by
  decide +kernel
theorem c4636tr_closed : every (GhostNGram.checkLocal c4636M c4636S 2) c4636tr.values = true := by
  decide +kernel
theorem c4636t_closed : every (GhostNGram.checkLocal c4636M c4636S 2) c4636t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13309) c4636tl c4636tr (by decide +kernel) c4636tl_closed c4636tr_closed
noncomputable def c4636 : VerifiedNonhalting4 := ⟨c4636M,
  GhostNGram.check_neverHalts c4636M c4636S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4636t_closed)⟩
noncomputable def c4637M : Machine 4 := unpackMachine4 22947357257
noncomputable def c4637t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf0f300ffc30fd0c0f833fe003c40ff1000c0f0303c333c03d
noncomputable def c4637S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0xf0c0), c4637t⟩
theorem c4637t_closed : every (GhostNGram.checkLocal c4637M c4637S 2) c4637t.values = true := by
  decide +kernel
noncomputable def c4637 : VerifiedNonhalting4 := ⟨c4637M,
  GhostNGram.check_neverHalts c4637M c4637S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4637t_closed)⟩
noncomputable def c4638M : Machine 4 := unpackMachine4 23011357257
noncomputable def c4638tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30fdf0ff40ff1f00f7c0fd3cf30ffcc000c0f0303c33000f1
noncomputable def c4638tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33ff0fffc0ff33ffcc03ff0fff8f0f3f3ff4303e0cff8f3f3
noncomputable def c4638t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4093) c4638tl c4638tr
noncomputable def c4638S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c4638t⟩
theorem c4638tl_closed : every (GhostNGram.checkLocal c4638M c4638S 2) c4638tl.values = true := by
  decide +kernel
theorem c4638tr_closed : every (GhostNGram.checkLocal c4638M c4638S 2) c4638tr.values = true := by
  decide +kernel
theorem c4638t_closed : every (GhostNGram.checkLocal c4638M c4638S 2) c4638t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4093) c4638tl c4638tr (by decide +kernel) c4638tl_closed c4638tr_closed
noncomputable def c4638 : VerifiedNonhalting4 := ⟨c4638M,
  GhostNGram.check_neverHalts c4638M c4638S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4638t_closed)⟩
noncomputable def c4639M : Machine 4 := unpackMachine4 21859357277
noncomputable def c4639tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f0ccc0333c0cc3c330f030000c03030cc0c000cc
noncomputable def c4639tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc03f7fff1003f7cff1c03c40ff1c3fc4fff1
noncomputable def c4639tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c4639tll c4639tlr
noncomputable def c4639trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xccff8303e0cffb003e0c3f730fd000fbc03e
noncomputable def c4639trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf0ffc03ffc0ffcf3c300f0f03c3f0f0ff3c3
noncomputable def c4639tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259070) c4639trl c4639trr
noncomputable def c4639t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246013) c4639tl c4639tr
noncomputable def c4639S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0x3f3f30fcc00), c4639t⟩
theorem c4639tll_closed : every (GhostNGram.checkLocal c4639M c4639S 2) c4639tll.values = true := by
  decide +kernel
theorem c4639tlr_closed : every (GhostNGram.checkLocal c4639M c4639S 2) c4639tlr.values = true := by
  decide +kernel
theorem c4639tl_closed : every (GhostNGram.checkLocal c4639M c4639S 2) c4639tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c4639tll c4639tlr (by decide +kernel) c4639tll_closed c4639tlr_closed
theorem c4639trl_closed : every (GhostNGram.checkLocal c4639M c4639S 2) c4639trl.values = true := by
  decide +kernel
theorem c4639trr_closed : every (GhostNGram.checkLocal c4639M c4639S 2) c4639trr.values = true := by
  decide +kernel
theorem c4639tr_closed : every (GhostNGram.checkLocal c4639M c4639S 2) c4639tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259070) c4639trl c4639trr (by decide +kernel) c4639trl_closed c4639trr_closed
theorem c4639t_closed : every (GhostNGram.checkLocal c4639M c4639S 2) c4639t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246013) c4639tl c4639tr (by decide +kernel) c4639tl_closed c4639tr_closed
noncomputable def c4639 : VerifiedNonhalting4 := ⟨c4639M,
  GhostNGram.check_neverHalts c4639M c4639S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4639t_closed)⟩
noncomputable def c4640M : Machine 4 := unpackMachine4 21923357277
noncomputable def c4640t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf3c300ffc303e0c3f7c03e0cff800f103fc4f030000c330303c333c0fd
noncomputable def c4640S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0x3c3f00), c4640t⟩
theorem c4640t_closed : every (GhostNGram.checkLocal c4640M c4640S 2) c4640t.values = true := by
  decide +kernel
noncomputable def c4640 : VerifiedNonhalting4 := ⟨c4640M,
  GhostNGram.check_neverHalts c4640M c4640S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4640t_closed)⟩
noncomputable def c4641M : Machine 4 := unpackMachine4 22307357277
noncomputable def c4641tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x2ac3800363c016a000d8f2ac8be6f9a00162f9be680ec8be6f9a03b0e000d8f0058806f9a03b2201be680ec38000180000000006000538000180ab0e0000602ac8806f9a0
noncomputable def c4641tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x28df37c561d837cdf15876000379d000137aca04002800379d2d58000de7405acdf363c0000000ca04ec3cdf363cab0e37cd8f005a8df363cab0f37cd8f00000deb281
noncomputable def c4641tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1014566434364) c4641tll c4641tlr
noncomputable def c4641trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x2be6faae61d801bcf38b564de889e2d5837a22798764de889e000a01beab9876000038e2d580000e38b564df37c5000b37cdf158764df37c5000a0000e398760de889e
noncomputable def c4641trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xab0ef9bd0cc05abe6f433ab0e01bd0cc05a806f4333b0ef9bd0cc000006f5970000f9bd65c0028de88d661d8f9bcf38b563e6f3ce000b37a2358ec3806f433
noncomputable def c4641tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 779000148942) c4641trl c4641trr
noncomputable def c4641t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 779014322117) c4641tl c4641tr
noncomputable def c4641S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x26f98df37cde01bc0018000), (unpackWindows 7 3 5 0x2d4b5630ecab0e761c0028000), c4641t⟩
theorem c4641tll_closed : every (GhostNGram.checkLocal c4641M c4641S 2) c4641tll.values = true := by
  decide +kernel
theorem c4641tlr_closed : every (GhostNGram.checkLocal c4641M c4641S 2) c4641tlr.values = true := by
  decide +kernel
theorem c4641tl_closed : every (GhostNGram.checkLocal c4641M c4641S 2) c4641tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1014566434364) c4641tll c4641tlr (by decide +kernel) c4641tll_closed c4641tlr_closed
theorem c4641trl_closed : every (GhostNGram.checkLocal c4641M c4641S 2) c4641trl.values = true := by
  decide +kernel
theorem c4641trr_closed : every (GhostNGram.checkLocal c4641M c4641S 2) c4641trr.values = true := by
  decide +kernel
theorem c4641tr_closed : every (GhostNGram.checkLocal c4641M c4641S 2) c4641tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 779000148942) c4641trl c4641trr (by decide +kernel) c4641trl_closed c4641trr_closed
theorem c4641t_closed : every (GhostNGram.checkLocal c4641M c4641S 2) c4641t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 779014322117) c4641tl c4641tr (by decide +kernel) c4641tl_closed c4641tr_closed
noncomputable def c4641 : VerifiedNonhalting4 := ⟨c4641M,
  GhostNGram.check_neverHalts c4641M c4641S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4641t_closed)⟩
noncomputable def c4642M : Machine 4 := unpackMachine4 22371357277
noncomputable def c4642tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xb7800039a5000039bca040004d55695000a000e69405b800384c000000006000548000180bc1200006000000003281
noncomputable def c4642tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x28e6aadf0000aab4c0c0000073797016e01cd50c00034c63032de000012380028073bbe00006318c0c00055a6303
noncomputable def c4642t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 671089806) c4642tl c4642tr
noncomputable def c4642S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x4d5500e6aab473555a6698c63180018000), (unpackWindows 4 3 5 0x16e5bc00028000), c4642t⟩
theorem c4642tl_closed : every (GhostNGram.checkLocal c4642M c4642S 2) c4642tl.values = true := by
  decide +kernel
theorem c4642tr_closed : every (GhostNGram.checkLocal c4642M c4642S 2) c4642tr.values = true := by
  decide +kernel
theorem c4642t_closed : every (GhostNGram.checkLocal c4642M c4642S 2) c4642t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 671089806) c4642tl c4642tr (by decide +kernel) c4642tl_closed c4642tr_closed
noncomputable def c4642 : VerifiedNonhalting4 := ⟨c4642M,
  GhostNGram.check_neverHalts c4642M c4642S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4642t_closed)⟩
noncomputable def c4643M : Machine 4 := unpackMachine4 22499357277
noncomputable def c4643t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3ff3cfcff3f30c0f830fdf00f833fe03fc7f0cc003c4f030000c330303c333c0fd
noncomputable def c4643S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 5 3 2 0x3f3c3f00), c4643t⟩
theorem c4643t_closed : every (GhostNGram.checkLocal c4643M c4643S 2) c4643t.values = true := by
  decide +kernel
noncomputable def c4643 : VerifiedNonhalting4 := ⟨c4643M,
  GhostNGram.check_neverHalts c4643M c4643S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4643t_closed)⟩
noncomputable def c4644M : Machine 4 := unpackMachine4 22563357277
noncomputable def c4644tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x3281000038aca0405a8003644016a37cd91005acdf3644ab2a000d8f2aca8df363c000000006000538000180ab0e0000602acacdf363c
noncomputable def c4644tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x28df38d52d5837ce3559548df37c52d5337cdf15954cdf37c52d52000df1595480037c5000a000e274b56000389d6558000e274b548df37c5
noncomputable def c4644tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 81965697) c4644tll c4644tlr
noncomputable def c4644trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x1956006face2d58f9beb380028071aae000af9c6ab8b56006face000a0000e38b56000038e000b37ce354b564df38d5655937ce355956000038e
noncomputable def c4644trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xab2af9c52cc05a80714b3ab2a01c52cc05abe714b3ab2a01be69c05abe6f9a7000001c565c0003e71597016a01be69eacabe6f9a7
noncomputable def c4644tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1741137836750) c4644trl c4644trr
noncomputable def c4644t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1741086996693) c4644tl c4644tr
noncomputable def c4644S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0x9be637cdf3880717cde01bc0018000), (unpackWindows 6 3 5 0x2aca80b565585ab00028000), c4644t⟩
theorem c4644tll_closed : every (GhostNGram.checkLocal c4644M c4644S 2) c4644tll.values = true := by
  decide +kernel
theorem c4644tlr_closed : every (GhostNGram.checkLocal c4644M c4644S 2) c4644tlr.values = true := by
  decide +kernel
theorem c4644tl_closed : every (GhostNGram.checkLocal c4644M c4644S 2) c4644tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 81965697) c4644tll c4644tlr (by decide +kernel) c4644tll_closed c4644tlr_closed
theorem c4644trl_closed : every (GhostNGram.checkLocal c4644M c4644S 2) c4644trl.values = true := by
  decide +kernel
theorem c4644trr_closed : every (GhostNGram.checkLocal c4644M c4644S 2) c4644trr.values = true := by
  decide +kernel
theorem c4644tr_closed : every (GhostNGram.checkLocal c4644M c4644S 2) c4644tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1741137836750) c4644trl c4644trr (by decide +kernel) c4644trl_closed c4644trr_closed
theorem c4644t_closed : every (GhostNGram.checkLocal c4644M c4644S 2) c4644t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1741086996693) c4644tl c4644tr (by decide +kernel) c4644tl_closed c4644tr_closed
noncomputable def c4644 : VerifiedNonhalting4 := ⟨c4644M,
  GhostNGram.check_neverHalts c4644M c4644S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4644t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part175
