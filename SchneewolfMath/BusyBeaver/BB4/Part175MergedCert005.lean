import SchneewolfMath.BusyBeaver.BB4Partition

set_option Elab.async false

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

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part175
noncomputable def c4645M : Machine 4 := unpackMachine4 22691357277
noncomputable def c4645tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0xbb80003aa5017601cf2b400066f3c9d000139cf2740005e73c9d000a000ea94000000328100003abca0770480001800000000060005480001800176000e1500004f37695
noncomputable def c4645tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x3e6f39e7000a39e6fbc003ce739e7017601d570cbb580039d7000f79ce79c0005e79383000001d5e5c00066ed3832ee000012380028075dbe000139e4e0c003cf379b7
noncomputable def c4645t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 671089806) c4645tl c4645tr
noncomputable def c4645S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0xe799e6e01d7379de739ce601cc0018000), (unpackWindows 4 3 5 0x1765dc00028000), c4645t⟩
theorem c4645tl_closed : every (GhostNGram.checkLocal c4645M c4645S 2) c4645tl.values = true := by
  decide +kernel
theorem c4645tr_closed : every (GhostNGram.checkLocal c4645M c4645S 2) c4645tr.values = true := by
  decide +kernel
theorem c4645t_closed : every (GhostNGram.checkLocal c4645M c4645S 2) c4645t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 671089806) c4645tl c4645tr (by decide +kernel) c4645tl_closed c4645tr_closed
noncomputable def c4645 : VerifiedNonhalting4 := ⟨c4645M,
  GhostNGram.check_neverHalts c4645M c4645S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4645t_closed)⟩
noncomputable def c4646M : Machine 4 := unpackMachine4 22819357277
noncomputable def c4646tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf3f303fcc03f330fcc33f3330cc3c330f030000c330300c333f0cc
noncomputable def c4646tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33ff13ffc4cff1f3fc43ff1c03c40ff13ff33ffcc003c70ff1
noncomputable def c4646tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212940) c4646tll c4646tlr
noncomputable def c4646trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc3fef0ff8303e00ffb03fecc3f4c03e303f7c0fd0c3f7c03e
noncomputable def c4646trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc3fff0ffff3f300fff03ff0cfcf33f3ccff8f3fefcff8f3f3
noncomputable def c4646tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13310) c4646trl c4646trr
noncomputable def c4646t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 262129) c4646tl c4646tr
noncomputable def c4646S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c4646t⟩
theorem c4646tll_closed : every (GhostNGram.checkLocal c4646M c4646S 2) c4646tll.values = true := by
  decide +kernel
theorem c4646tlr_closed : every (GhostNGram.checkLocal c4646M c4646S 2) c4646tlr.values = true := by
  decide +kernel
theorem c4646tl_closed : every (GhostNGram.checkLocal c4646M c4646S 2) c4646tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212940) c4646tll c4646tlr (by decide +kernel) c4646tll_closed c4646tlr_closed
theorem c4646trl_closed : every (GhostNGram.checkLocal c4646M c4646S 2) c4646trl.values = true := by
  decide +kernel
theorem c4646trr_closed : every (GhostNGram.checkLocal c4646M c4646S 2) c4646trr.values = true := by
  decide +kernel
theorem c4646tr_closed : every (GhostNGram.checkLocal c4646M c4646S 2) c4646tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13310) c4646trl c4646trr (by decide +kernel) c4646trl_closed c4646trr_closed
theorem c4646t_closed : every (GhostNGram.checkLocal c4646M c4646S 2) c4646t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 262129) c4646tl c4646tr (by decide +kernel) c4646tl_closed c4646tr_closed
noncomputable def c4646 : VerifiedNonhalting4 := ⟨c4646M,
  GhostNGram.check_neverHalts c4646M c4646S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4646t_closed)⟩
noncomputable def c4647M : Machine 4 := unpackMachine4 22883357277
noncomputable def c4647tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x16637a58f0059800363c8b2237a58f26c88de963c9b0e00006022c8800363c0000000060005380001808b0e00006026c8800363c
noncomputable def c4647tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x2cd837a5f15916000379d2cd8000de759160de97c5000037aca0400025eb2819b2297a58f0059a5e963c0000000ca04002800379d
noncomputable def c4647tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2390323271228) c4647tll c4647tlr
noncomputable def c4647trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x2cd8f4be299916006f8a62cd801be2999163d2f8a6000a0000e39916000038e2cd897a5f140028de97cd000a97a5f34b36000038e
noncomputable def c4647trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x59bd2f4b3016601bd2ce2c8bd2f4b39b22f4bd2ce2c8806f4b3000af4be6b8000006f5970000f4bd65e6c8806f4b3
noncomputable def c4647tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 671545774) c4647trl c4647trr
noncomputable def c4647t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1723932252101) c4647tl c4647tr
noncomputable def c4647S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x1e97806f4bd237a40018000), (unpackWindows 7 3 5 0x2ce6c8c5912cd8c8b00028000), c4647t⟩
theorem c4647tll_closed : every (GhostNGram.checkLocal c4647M c4647S 2) c4647tll.values = true := by
  decide +kernel
theorem c4647tlr_closed : every (GhostNGram.checkLocal c4647M c4647S 2) c4647tlr.values = true := by
  decide +kernel
theorem c4647tl_closed : every (GhostNGram.checkLocal c4647M c4647S 2) c4647tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2390323271228) c4647tll c4647tlr (by decide +kernel) c4647tll_closed c4647tlr_closed
theorem c4647trl_closed : every (GhostNGram.checkLocal c4647M c4647S 2) c4647trl.values = true := by
  decide +kernel
theorem c4647trr_closed : every (GhostNGram.checkLocal c4647M c4647S 2) c4647trr.values = true := by
  decide +kernel
theorem c4647tr_closed : every (GhostNGram.checkLocal c4647M c4647S 2) c4647tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 671545774) c4647trl c4647trr (by decide +kernel) c4647trl_closed c4647trr_closed
theorem c4647t_closed : every (GhostNGram.checkLocal c4647M c4647S 2) c4647t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1723932252101) c4647tl c4647tr (by decide +kernel) c4647tl_closed c4647tr_closed
noncomputable def c4647 : VerifiedNonhalting4 := ⟨c4647M,
  GhostNGram.check_neverHalts c4647M c4647S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4647t_closed)⟩
noncomputable def c4648M : Machine 4 := unpackMachine4 23011357277
noncomputable def c4648tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xb7800039a5000039bca040004d75695000a000e69405b800384c000000006000548000180bc1200006000000003281
noncomputable def c4648tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x28e6badf0000bab4e0c0000073797016e01cd70c00034e73832de000012380028073bbe0000739ce0c00055a7383
noncomputable def c4648t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 671089806) c4648tl c4648tr
noncomputable def c4648S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x4d7500e6bab4735d5a769ce739c0018000), (unpackWindows 4 3 5 0x16e5bc00028000), c4648t⟩
theorem c4648tl_closed : every (GhostNGram.checkLocal c4648M c4648S 2) c4648tl.values = true := by
  decide +kernel
theorem c4648tr_closed : every (GhostNGram.checkLocal c4648M c4648S 2) c4648tr.values = true := by
  decide +kernel
theorem c4648t_closed : every (GhostNGram.checkLocal c4648M c4648S 2) c4648t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 671089806) c4648tl c4648tr (by decide +kernel) c4648tl_closed c4648tr_closed
noncomputable def c4648 : VerifiedNonhalting4 := ⟨c4648M,
  GhostNGram.check_neverHalts c4648M c4648S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4648t_closed)⟩
noncomputable def c4649M : Machine 4 := unpackMachine4 21795357297
noncomputable def c4649tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x38b4a04000362d2810166d8b5d126b9b62d7440000000ca066b98003744016638b5d126b980001800000000060005380001800166000dd126b98e2d744
noncomputable def c4649tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xb358e2d8cd5cd638b6334b3580038cd5cd6000e3340028e2d8cd9ae638d56e4059b6355b9016600256e66b980095b9016638d56e66b9b6355b9
noncomputable def c4649tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 671103133) c4649tll c4649tlr
noncomputable def c4649trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xb35c5b19d65cd716c6758002c5b19b62cd601c675973580719d62cd6000269973580009a62cd6d8b6335735b62d8cd000a0000e3800280719b6
noncomputable def c4649trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xb3745b1ab75cdd16c6ade6b9c5b16af2cdc01c6add7370071ab7016601c5abe6b980716af5cdc000123c0000071697000116c5a5c059c5b16af
noncomputable def c4649tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 770678195343) c4649trl c4649trr
noncomputable def c4649t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 727898317) c4649tl c4649tr
noncomputable def c4649S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x22d880716c5a38b40018000), (unpackWindows 6 3 5 0x26b980b35cd659ac0028000), c4649t⟩
theorem c4649tll_closed : every (GhostNGram.checkLocal c4649M c4649S 2) c4649tll.values = true := by
  decide +kernel
theorem c4649tlr_closed : every (GhostNGram.checkLocal c4649M c4649S 2) c4649tlr.values = true := by
  decide +kernel
theorem c4649tl_closed : every (GhostNGram.checkLocal c4649M c4649S 2) c4649tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 671103133) c4649tll c4649tlr (by decide +kernel) c4649tll_closed c4649tlr_closed
theorem c4649trl_closed : every (GhostNGram.checkLocal c4649M c4649S 2) c4649trl.values = true := by
  decide +kernel
theorem c4649trr_closed : every (GhostNGram.checkLocal c4649M c4649S 2) c4649trr.values = true := by
  decide +kernel
theorem c4649tr_closed : every (GhostNGram.checkLocal c4649M c4649S 2) c4649tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 770678195343) c4649trl c4649trr (by decide +kernel) c4649trl_closed c4649trr_closed
theorem c4649t_closed : every (GhostNGram.checkLocal c4649M c4649S 2) c4649t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 727898317) c4649tl c4649tr (by decide +kernel) c4649tl_closed c4649tr_closed
noncomputable def c4649 : VerifiedNonhalting4 := ⟨c4649M,
  GhostNGram.check_neverHalts c4649M c4649S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4649t_closed)⟩
noncomputable def c4650M : Machine 4 := unpackMachine4 21795357337
noncomputable def c4650tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc30c0cf030f0cf3c3ff000c3c30fcc000c
noncomputable def c4650tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffcf3e33f8ffe33f4ffdff300f10fc4c3e
noncomputable def c4650t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15564) c4650tl c4650tr
noncomputable def c4650S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4650t⟩
theorem c4650tl_closed : every (GhostNGram.checkLocal c4650M c4650S 1) c4650tl.values = true := by
  decide +kernel
theorem c4650tr_closed : every (GhostNGram.checkLocal c4650M c4650S 1) c4650tr.values = true := by
  decide +kernel
theorem c4650t_closed : every (GhostNGram.checkLocal c4650M c4650S 1) c4650t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15564) c4650tl c4650tr (by decide +kernel) c4650tl_closed c4650tr_closed
noncomputable def c4650 : VerifiedNonhalting4 := ⟨c4650M,
  GhostNGram.check_neverHalts c4650M c4650S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4650t_closed)⟩
noncomputable def c4651M : Machine 4 := unpackMachine4 21795357357
noncomputable def c4651tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c7f0cf333fccf3c3ff000c3c30fcc3c0c
noncomputable def c4651tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffccfe3ff80ff3ff4c3e30f4f3d33f4f3e
noncomputable def c4651t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c4651tl c4651tr
noncomputable def c4651S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4651t⟩
theorem c4651tl_closed : every (GhostNGram.checkLocal c4651M c4651S 1) c4651tl.values = true := by
  decide +kernel
theorem c4651tr_closed : every (GhostNGram.checkLocal c4651M c4651S 1) c4651tr.values = true := by
  decide +kernel
theorem c4651t_closed : every (GhostNGram.checkLocal c4651M c4651S 1) c4651t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c4651tl c4651tr (by decide +kernel) c4651tl_closed c4651tr_closed
noncomputable def c4651 : VerifiedNonhalting4 := ⟨c4651M,
  GhostNGram.check_neverHalts c4651M c4651S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4651t_closed)⟩
noncomputable def c4652M : Machine 4 := unpackMachine4 21795357377
noncomputable def c4652t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffccfe3ff8c3e33f4ffd3cf80f1f333fccffc0030f0c3cf0f0303f1
noncomputable def c4652S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4652t⟩
theorem c4652t_closed : every (GhostNGram.checkLocal c4652M c4652S 1) c4652t.values = true := by
  decide +kernel
noncomputable def c4652 : VerifiedNonhalting4 := ⟨c4652M,
  GhostNGram.check_neverHalts c4652M c4652S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4652t_closed)⟩
noncomputable def c4653M : Machine 4 := unpackMachine4 21795357437
noncomputable def c4653tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xbc6a35b62b2b1a80038acbc6a000e2b2b1a8d6d8ac01520000602358800038c00000000602b138000180bc4e0000600b78800038c
noncomputable def c4653tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x39bca0405b8d6d8cc016ed5b633000000032818d62b6aead0b78adabab4bc6ad5b62b2358806bab42de201aead005b80038cc
noncomputable def c4653tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2962107062444) c4653tll c4653tlr
noncomputable def c4653trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xa0001238b78b56d5d5000a35b6774002b56d9dd8d6235b5754b788d6d5d58d62000d674b78800359d000a000e696358b56d5d5
noncomputable def c4653trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x5badab6c7016e01adb1eb1aadab6c7bc6ab6adb1eb1a806b6c7000ab6ceef800000737970000b6cde5ef1a806b6c7
noncomputable def c4653tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 671562686) c4653trl c4653trr
noncomputable def c4653t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 57078401) c4653tl c4653tr
noncomputable def c4653S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0x5b6601cdab68d6d5b5601ac0018000), (unpackWindows 7 3 5 0x2def1ad6352de31ac40028000), c4653t⟩
theorem c4653tll_closed : every (GhostNGram.checkLocal c4653M c4653S 2) c4653tll.values = true := by
  decide +kernel
theorem c4653tlr_closed : every (GhostNGram.checkLocal c4653M c4653S 2) c4653tlr.values = true := by
  decide +kernel
theorem c4653tl_closed : every (GhostNGram.checkLocal c4653M c4653S 2) c4653tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2962107062444) c4653tll c4653tlr (by decide +kernel) c4653tll_closed c4653tlr_closed
theorem c4653trl_closed : every (GhostNGram.checkLocal c4653M c4653S 2) c4653trl.values = true := by
  decide +kernel
theorem c4653trr_closed : every (GhostNGram.checkLocal c4653M c4653S 2) c4653trr.values = true := by
  decide +kernel
theorem c4653tr_closed : every (GhostNGram.checkLocal c4653M c4653S 2) c4653tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 671562686) c4653trl c4653trr (by decide +kernel) c4653trl_closed c4653trr_closed
theorem c4653t_closed : every (GhostNGram.checkLocal c4653M c4653S 2) c4653t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 57078401) c4653tl c4653tr (by decide +kernel) c4653tl_closed c4653tr_closed
noncomputable def c4653 : VerifiedNonhalting4 := ⟨c4653M,
  GhostNGram.check_neverHalts c4653M c4653S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4653t_closed)⟩
noncomputable def c4654M : Machine 4 := unpackMachine4 21795357457
noncomputable def c4654tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f0fd0cff40ff1fc0f430fd3cff0fffc000c0f0303c3f000f1
noncomputable def c4654tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3fffc03ff3cffc0fff0cff83ffe0fff7fffd0c0f8f0ff
noncomputable def c4654t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259069) c4654tl c4654tr
noncomputable def c4654S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c4654t⟩
theorem c4654tl_closed : every (GhostNGram.checkLocal c4654M c4654S 2) c4654tl.values = true := by
  decide +kernel
theorem c4654tr_closed : every (GhostNGram.checkLocal c4654M c4654S 2) c4654tr.values = true := by
  decide +kernel
theorem c4654t_closed : every (GhostNGram.checkLocal c4654M c4654S 2) c4654t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259069) c4654tl c4654tr (by decide +kernel) c4654tl_closed c4654tr_closed
noncomputable def c4654 : VerifiedNonhalting4 := ⟨c4654M,
  GhostNGram.check_neverHalts c4654M c4654S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4654t_closed)⟩
noncomputable def c4655M : Machine 4 := unpackMachine4 21795357477
noncomputable def c4655tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x22d8a5e96bc016237a5af22d88de96bc016297a5af005880036bc0000000060005380001808b4e00006022d880036bc
noncomputable def c4655tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x6c5a37a5f140028de97c52c5a37a5f14b16800379d000037aca0400025eb281000a000de75b16800379d
noncomputable def c4655tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 12929) c4655tll c4655tlr
noncomputable def c4655trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x2c5af4be298b16806f8a66c5a01be298b16800038e2c5a97a5f15b16a5e97c5000a0000e39b16800038e
noncomputable def c4655trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x8b62f4bd2de2d8806f4b70162f4bd2dc0003d2f597000a01be2b8002bd2f8ae000001bd65c058806f4b7
noncomputable def c4655tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1861529827494) c4655trl c4655trr
noncomputable def c4655t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 710842309) c4655tl c4655tr
noncomputable def c4655S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x1e97806f4bd237a40018000), (unpackWindows 6 3 5 0x22d880b16c5a58b40028000), c4655t⟩
theorem c4655tll_closed : every (GhostNGram.checkLocal c4655M c4655S 2) c4655tll.values = true := by
  decide +kernel
theorem c4655tlr_closed : every (GhostNGram.checkLocal c4655M c4655S 2) c4655tlr.values = true := by
  decide +kernel
theorem c4655tl_closed : every (GhostNGram.checkLocal c4655M c4655S 2) c4655tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 12929) c4655tll c4655tlr (by decide +kernel) c4655tll_closed c4655tlr_closed
theorem c4655trl_closed : every (GhostNGram.checkLocal c4655M c4655S 2) c4655trl.values = true := by
  decide +kernel
theorem c4655trr_closed : every (GhostNGram.checkLocal c4655M c4655S 2) c4655trr.values = true := by
  decide +kernel
theorem c4655tr_closed : every (GhostNGram.checkLocal c4655M c4655S 2) c4655tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1861529827494) c4655trl c4655trr (by decide +kernel) c4655trl_closed c4655trr_closed
theorem c4655t_closed : every (GhostNGram.checkLocal c4655M c4655S 2) c4655t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 710842309) c4655tl c4655tr (by decide +kernel) c4655tl_closed c4655tr_closed
noncomputable def c4655 : VerifiedNonhalting4 := ⟨c4655M,
  GhostNGram.check_neverHalts c4655M c4655S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4655t_closed)⟩
noncomputable def c4656M : Machine 4 := unpackMachine4 21923357497
noncomputable def c4656tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3cff40ffd0c3f4f0fd00ff4fffc003c4f0fc000c0f0303cff00ff1
noncomputable def c4656tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3fffffffc03ff0cffff3ff03f0ff03f0c0f833fe0fffbf0ff
noncomputable def c4656t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65533) c4656tl c4656tr
noncomputable def c4656S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c4656t⟩
theorem c4656tl_closed : every (GhostNGram.checkLocal c4656M c4656S 2) c4656tl.values = true := by
  decide +kernel
theorem c4656tr_closed : every (GhostNGram.checkLocal c4656M c4656S 2) c4656tr.values = true := by
  decide +kernel
theorem c4656t_closed : every (GhostNGram.checkLocal c4656M c4656S 2) c4656t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65533) c4656tl c4656tr (by decide +kernel) c4656tl_closed c4656tr_closed
noncomputable def c4656 : VerifiedNonhalting4 := ⟨c4656M,
  GhostNGram.check_neverHalts c4656M c4656S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4656t_closed)⟩
noncomputable def c4657M : Machine 4 := unpackMachine4 21987357497
noncomputable def c4657tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3fff0f3fc0fff0f0fc000c0f0300c3f033fc
noncomputable def c4657tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3fff40ffd0fff433fd03fc430fd3c3f4f3fd
noncomputable def c4657tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c4657tll c4657tlr
noncomputable def c4657trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c3fcf03ffc0fc3ffe00ff833fe03ff80fc3
noncomputable def c4657trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xffffc3fff3fffff3ff00ffc33ff3cffc0fff
noncomputable def c4657tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258303) c4657trl c4657trr
noncomputable def c4657t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12350) c4657tl c4657tr
noncomputable def c4657S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c4657t⟩
theorem c4657tll_closed : every (GhostNGram.checkLocal c4657M c4657S 2) c4657tll.values = true := by
  decide +kernel
theorem c4657tlr_closed : every (GhostNGram.checkLocal c4657M c4657S 2) c4657tlr.values = true := by
  decide +kernel
theorem c4657tl_closed : every (GhostNGram.checkLocal c4657M c4657S 2) c4657tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c4657tll c4657tlr (by decide +kernel) c4657tll_closed c4657tlr_closed
theorem c4657trl_closed : every (GhostNGram.checkLocal c4657M c4657S 2) c4657trl.values = true := by
  decide +kernel
theorem c4657trr_closed : every (GhostNGram.checkLocal c4657M c4657S 2) c4657trr.values = true := by
  decide +kernel
theorem c4657tr_closed : every (GhostNGram.checkLocal c4657M c4657S 2) c4657tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258303) c4657trl c4657trr (by decide +kernel) c4657trl_closed c4657trr_closed
theorem c4657t_closed : every (GhostNGram.checkLocal c4657M c4657S 2) c4657t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12350) c4657tl c4657tr (by decide +kernel) c4657tl_closed c4657tr_closed
noncomputable def c4657 : VerifiedNonhalting4 := ⟨c4657M,
  GhostNGram.check_neverHalts c4657M c4657S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4657t_closed)⟩
noncomputable def c4658M : Machine 4 := unpackMachine4 22563357497
noncomputable def c4658tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xffd0fff433fd0c3f4f0fd3cff4fffc003c4f0fc000c0f0303cff00ff1
noncomputable def c4658tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xffffffff0cffff3ff03ffff03ffc3fc3ffe0c0f833fe03fcc03ff
noncomputable def c4658t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65533) c4658tl c4658tr
noncomputable def c4658S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c4658t⟩
theorem c4658tl_closed : every (GhostNGram.checkLocal c4658M c4658S 2) c4658tl.values = true := by
  decide +kernel
theorem c4658tr_closed : every (GhostNGram.checkLocal c4658M c4658S 2) c4658tr.values = true := by
  decide +kernel
theorem c4658t_closed : every (GhostNGram.checkLocal c4658M c4658S 2) c4658t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65533) c4658tl c4658tr (by decide +kernel) c4658tl_closed c4658tr_closed
noncomputable def c4658 : VerifiedNonhalting4 := ⟨c4658M,
  GhostNGram.check_neverHalts c4658M c4658S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4658t_closed)⟩
noncomputable def c4659M : Machine 4 := unpackMachine4 22627357497
noncomputable def c4659tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf3fd03ff40ff10c3f4f0fd3cff0fffc000c0f0303c3f000f1
noncomputable def c4659tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3fffffffc03ff0cffff3ff03fcff03f0c0f833fe0fffbf0ff
noncomputable def c4659t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65533) c4659tl c4659tr
noncomputable def c4659S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c4659t⟩
theorem c4659tl_closed : every (GhostNGram.checkLocal c4659M c4659S 2) c4659tl.values = true := by
  decide +kernel
theorem c4659tr_closed : every (GhostNGram.checkLocal c4659M c4659S 2) c4659tr.values = true := by
  decide +kernel
theorem c4659t_closed : every (GhostNGram.checkLocal c4659M c4659S 2) c4659t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65533) c4659tl c4659tr (by decide +kernel) c4659tl_closed c4659tr_closed
noncomputable def c4659 : VerifiedNonhalting4 := ⟨c4659M,
  GhostNGram.check_neverHalts c4659M c4659S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4659t_closed)⟩
noncomputable def c4660M : Machine 4 := unpackMachine4 21795357537
noncomputable def c4660t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffccfe3ff8cfd03c43f130f8ffcf3f03fcf0f0030f0c03f033f3ffc
noncomputable def c4660S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4660t⟩
theorem c4660t_closed : every (GhostNGram.checkLocal c4660M c4660S 1) c4660t.values = true := by
  decide +kernel
noncomputable def c4660 : VerifiedNonhalting4 := ⟨c4660M,
  GhostNGram.check_neverHalts c4660M c4660S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4660t_closed)⟩
noncomputable def c4661M : Machine 4 := unpackMachine4 21795357557
noncomputable def c4661t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffe0ffcc3e33f4ffd33fbffc03c7c3c00c3c30f3f03f1
noncomputable def c4661S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4661t⟩
theorem c4661t_closed : every (GhostNGram.checkLocal c4661M c4661S 1) c4661t.values = true := by
  decide +kernel
noncomputable def c4661 : VerifiedNonhalting4 := ⟨c4661M,
  GhostNGram.check_neverHalts c4661M c4661S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4661t_closed)⟩
noncomputable def c4662M : Machine 4 := unpackMachine4 21795357577
noncomputable def c4662t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ff83ff33f4c3e33fbffc03c7c3c00c3c30f3f03f1
noncomputable def c4662S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4662t⟩
theorem c4662t_closed : every (GhostNGram.checkLocal c4662M c4662S 1) c4662t.values = true := by
  decide +kernel
noncomputable def c4662 : VerifiedNonhalting4 := ⟨c4662M,
  GhostNGram.check_neverHalts c4662M c4662S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4662t_closed)⟩
noncomputable def c4663M : Machine 4 := unpackMachine4 23075517237
noncomputable def c4663t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffccfd0f08c3e03303cc00c3c3000300f1
noncomputable def c4663S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4663t⟩
theorem c4663t_closed : every (GhostNGram.checkLocal c4663M c4663S 1) c4663t.values = true := by
  decide +kernel
noncomputable def c4663 : VerifiedNonhalting4 := ⟨c4663M,
  GhostNGram.check_neverHalts c4663M c4663S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4663t_closed)⟩
noncomputable def c4664M : Machine 4 := unpackMachine4 23075517277
noncomputable def c4664tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc3f730fd003c700f1303c403ccc0f30f030000c300300c030c3cc
noncomputable def c4664tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc0ffcc3ff003fb00fe00fff3fc20c0f8cfc203f0b0fc20ff0b303e
noncomputable def c4664t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49154) c4664tl c4664tr
noncomputable def c4664S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 5 3 2 0x330ccc00), c4664t⟩
theorem c4664tl_closed : every (GhostNGram.checkLocal c4664M c4664S 2) c4664tl.values = true := by
  decide +kernel
theorem c4664tr_closed : every (GhostNGram.checkLocal c4664M c4664S 2) c4664tr.values = true := by
  decide +kernel
theorem c4664t_closed : every (GhostNGram.checkLocal c4664M c4664S 2) c4664t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49154) c4664tl c4664tr (by decide +kernel) c4664tl_closed c4664tr_closed
noncomputable def c4664 : VerifiedNonhalting4 := ⟨c4664M,
  GhostNGram.check_neverHalts c4664M c4664S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4664t_closed)⟩
noncomputable def c4665M : Machine 4 := unpackMachine4 23075517337
noncomputable def c4665t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff30f8f3e3ff40f133f43c20333cf0ffc033000c3c30fcc03cc
noncomputable def c4665S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4665t⟩
theorem c4665t_closed : every (GhostNGram.checkLocal c4665M c4665S 1) c4665t.values = true := by
  decide +kernel
noncomputable def c4665 : VerifiedNonhalting4 := ⟨c4665M,
  GhostNGram.check_neverHalts c4665M c4665S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4665t_closed)⟩
noncomputable def c4666M : Machine 4 := unpackMachine4 23075517377
noncomputable def c4666tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ccff33c0c0333cccf3c03f000c3c3003c3ff0
noncomputable def c4666tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffcf3e33f8ffe0c083c20fc4cfd3ff4c3e
noncomputable def c4666t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c4666tl c4666tr
noncomputable def c4666S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4666t⟩
theorem c4666tl_closed : every (GhostNGram.checkLocal c4666M c4666S 1) c4666tl.values = true := by
  decide +kernel
theorem c4666tr_closed : every (GhostNGram.checkLocal c4666M c4666S 1) c4666tr.values = true := by
  decide +kernel
theorem c4666t_closed : every (GhostNGram.checkLocal c4666M c4666S 1) c4666t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c4666tl c4666tr (by decide +kernel) c4666tl_closed c4666tr_closed
noncomputable def c4666 : VerifiedNonhalting4 := ⟨c4666M,
  GhostNGram.check_neverHalts c4666M c4666S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4666t_closed)⟩
noncomputable def c4667M : Machine 4 := unpackMachine4 23075517437
noncomputable def c4667tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfff3cfc0ff0ffcf0f00fc00c3c3030f0cfc
noncomputable def c4667tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffffe0ffcfff30f83fe33f7cfd0f08ffe
noncomputable def c4667t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c4667tl c4667tr
noncomputable def c4667S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c4667t⟩
theorem c4667tl_closed : every (GhostNGram.checkLocal c4667M c4667S 1) c4667tl.values = true := by
  decide +kernel
theorem c4667tr_closed : every (GhostNGram.checkLocal c4667M c4667S 1) c4667tr.values = true := by
  decide +kernel
theorem c4667t_closed : every (GhostNGram.checkLocal c4667M c4667S 1) c4667t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c4667tl c4667tr (by decide +kernel) c4667tl_closed c4667tr_closed
noncomputable def c4667 : VerifiedNonhalting4 := ⟨c4667M,
  GhostNGram.check_neverHalts c4667M c4667S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4667t_closed)⟩
noncomputable def c4668M : Machine 4 := unpackMachine4 23075517457
noncomputable def c4668t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fc3ff3ff43c230f80f130f40fc00c3c300ff0cfd
noncomputable def c4668S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4668t⟩
theorem c4668t_closed : every (GhostNGram.checkLocal c4668M c4668S 1) c4668t.values = true := by
  decide +kernel
noncomputable def c4668 : VerifiedNonhalting4 := ⟨c4668M,
  GhostNGram.check_neverHalts c4668M c4668S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4668t_closed)⟩
noncomputable def c4669M : Machine 4 := unpackMachine4 23075517477
noncomputable def c4669tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcf1f3c7ffc0ff0ffc03c40fc33f3c3000c3030f0f3cfc
noncomputable def c4669tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfffffffffe0ff8ffe0fffc3e33f83c2f3f7c0230fbcfe
noncomputable def c4669t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c4669tl c4669tr
noncomputable def c4669S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c4669t⟩
theorem c4669tl_closed : every (GhostNGram.checkLocal c4669M c4669S 1) c4669tl.values = true := by
  decide +kernel
theorem c4669tr_closed : every (GhostNGram.checkLocal c4669M c4669S 1) c4669tr.values = true := by
  decide +kernel
theorem c4669t_closed : every (GhostNGram.checkLocal c4669M c4669S 1) c4669t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c4669tl c4669tr (by decide +kernel) c4669tl_closed c4669tr_closed
noncomputable def c4669 : VerifiedNonhalting4 := ⟨c4669M,
  GhostNGram.check_neverHalts c4669M c4669S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4669t_closed)⟩
noncomputable def c4670M : Machine 4 := unpackMachine4 23075517537
noncomputable def c4670tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xffc33f3cfc0ff3c3c00c3c300fc00fc
noncomputable def c4670tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffccfe3ff83c203c43f133f4c3e
noncomputable def c4670t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c4670tl c4670tr
noncomputable def c4670S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4670t⟩
theorem c4670tl_closed : every (GhostNGram.checkLocal c4670M c4670S 1) c4670tl.values = true := by
  decide +kernel
theorem c4670tr_closed : every (GhostNGram.checkLocal c4670M c4670S 1) c4670tr.values = true := by
  decide +kernel
theorem c4670t_closed : every (GhostNGram.checkLocal c4670M c4670S 1) c4670t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c4670tl c4670tr (by decide +kernel) c4670tl_closed c4670tr_closed
noncomputable def c4670 : VerifiedNonhalting4 := ⟨c4670M,
  GhostNGram.check_neverHalts c4670M c4670S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4670t_closed)⟩
noncomputable def c4671M : Machine 4 := unpackMachine4 23075517557
noncomputable def c4671t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffccfe3ff83c233f4ffd30f80f10ff3ffc03f0030f0c3c3cf3f03f1
noncomputable def c4671S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4671t⟩
theorem c4671t_closed : every (GhostNGram.checkLocal c4671M c4671S 1) c4671t.values = true := by
  decide +kernel
noncomputable def c4671 : VerifiedNonhalting4 := ⟨c4671M,
  GhostNGram.check_neverHalts c4671M c4671S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4671t_closed)⟩
noncomputable def c4672M : Machine 4 := unpackMachine4 23075517577
noncomputable def c4672t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff33f43c230f83fc00c3c3003f00f1
noncomputable def c4672S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4672t⟩
theorem c4672t_closed : every (GhostNGram.checkLocal c4672M c4672S 1) c4672t.values = true := by
  decide +kernel
noncomputable def c4672 : VerifiedNonhalting4 := ⟨c4672M,
  GhostNGram.check_neverHalts c4672M c4672S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4672t_closed)⟩
noncomputable def c4673M : Machine 4 := unpackMachine4 23203677217
noncomputable def c4673t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffc3c230f83c303f4cfd00c3c3003c43fd
noncomputable def c4673S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4673t⟩
theorem c4673t_closed : every (GhostNGram.checkLocal c4673M c4673S 1) c4673t.values = true := by
  decide +kernel
noncomputable def c4673 : VerifiedNonhalting4 := ⟨c4673M,
  GhostNGram.check_neverHalts c4673M c4673S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4673t_closed)⟩
noncomputable def c4674M : Machine 4 := unpackMachine4 23331677217
noncomputable def c4674t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff0ffc3c230f83c303f4cfd00c3c3003c43fd
noncomputable def c4674S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4674t⟩
theorem c4674t_closed : every (GhostNGram.checkLocal c4674M c4674S 1) c4674t.values = true := by
  decide +kernel
noncomputable def c4674 : VerifiedNonhalting4 := ⟨c4674M,
  GhostNGram.check_neverHalts c4674M c4674S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4674t_closed)⟩
noncomputable def c4675M : Machine 4 := unpackMachine4 23459677217
noncomputable def c4675t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffcf3e0f0c3c20ff4ffd30f80fdffc00f1fcc0030f0c0330f3c0cfd
noncomputable def c4675S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4675t⟩
theorem c4675t_closed : every (GhostNGram.checkLocal c4675M c4675S 1) c4675t.values = true := by
  decide +kernel
noncomputable def c4675 : VerifiedNonhalting4 := ⟨c4675M,
  GhostNGram.check_neverHalts c4675M c4675S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4675t_closed)⟩
noncomputable def c4676M : Machine 4 := unpackMachine4 23523677217
noncomputable def c4676tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30fd33f733dc0f433d03f7ff00cc7f3000c3c30f3c00f1
noncomputable def c4676tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f0c3ff030ccc30f0cfc230f8cc2cff4ffd0f08f3e
noncomputable def c4676t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c4676tl c4676tr
noncomputable def c4676S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4676t⟩
theorem c4676tl_closed : every (GhostNGram.checkLocal c4676M c4676S 1) c4676tl.values = true := by
  decide +kernel
theorem c4676tr_closed : every (GhostNGram.checkLocal c4676M c4676S 1) c4676tr.values = true := by
  decide +kernel
theorem c4676t_closed : every (GhostNGram.checkLocal c4676M c4676S 1) c4676t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c4676tl c4676tr (by decide +kernel) c4676tl_closed c4676tr_closed
noncomputable def c4676 : VerifiedNonhalting4 := ⟨c4676M,
  GhostNGram.check_neverHalts c4676M c4676S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4676t_closed)⟩
noncomputable def c4677M : Machine 4 := unpackMachine4 23651677217
noncomputable def c4677tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33f40f103f7cf000c3c30fcc3ff0
noncomputable def c4677tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffc3030f0cf3e3ff43c230f8003
noncomputable def c4677t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c4677tl c4677tr
noncomputable def c4677S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4677t⟩
theorem c4677tl_closed : every (GhostNGram.checkLocal c4677M c4677S 1) c4677tl.values = true := by
  decide +kernel
theorem c4677tr_closed : every (GhostNGram.checkLocal c4677M c4677S 1) c4677tr.values = true := by
  decide +kernel
theorem c4677t_closed : every (GhostNGram.checkLocal c4677M c4677S 1) c4677t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c4677tl c4677tr (by decide +kernel) c4677tl_closed c4677tr_closed
noncomputable def c4677 : VerifiedNonhalting4 := ⟨c4677M,
  GhostNGram.check_neverHalts c4677M c4677S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4677t_closed)⟩
noncomputable def c4678M : Machine 4 := unpackMachine4 23843677217
noncomputable def c4678t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f30ffcffd0f08c3e03f4cfd00c3c3003c43fd
noncomputable def c4678S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4678t⟩
theorem c4678t_closed : every (GhostNGram.checkLocal c4678M c4678S 1) c4678t.values = true := by
  decide +kernel
noncomputable def c4678 : VerifiedNonhalting4 := ⟨c4678M,
  GhostNGram.check_neverHalts c4678M c4678S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4678t_closed)⟩
noncomputable def c4679M : Machine 4 := unpackMachine4 24227677217
noncomputable def c4679t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffc3c230f83f303f4cfd00c3c3003c43fd
noncomputable def c4679S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4679t⟩
theorem c4679t_closed : every (GhostNGram.checkLocal c4679M c4679S 1) c4679t.values = true := by
  decide +kernel
noncomputable def c4679 : VerifiedNonhalting4 := ⟨c4679M,
  GhostNGram.check_neverHalts c4679M c4679S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4679t_closed)⟩
noncomputable def c4680M : Machine 4 := unpackMachine4 24291677217
noncomputable def c4680t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffc3c230f83f303f4cfd00c3c3003c43fd
noncomputable def c4680S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4680t⟩
theorem c4680t_closed : every (GhostNGram.checkLocal c4680M c4680S 1) c4680t.values = true := by
  decide +kernel
noncomputable def c4680 : VerifiedNonhalting4 := ⟨c4680M,
  GhostNGram.check_neverHalts c4680M c4680S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4680t_closed)⟩
noncomputable def c4681M : Machine 4 := unpackMachine4 23075837237
noncomputable def c4681tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccc30300ccc33000c00c3030f0c300c
noncomputable def c4681tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c70f133c7fcc0f333cc3f300f1
noncomputable def c4681tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15564) c4681tll c4681tlr
noncomputable def c4681trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f8c3ef0f8fc2f3f43c2cf0bfc2
noncomputable def c4681trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffff3ff3fffffe0ffb3fe3ff83ff
noncomputable def c4681tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12542) c4681trl c4681trr
noncomputable def c4681t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c4681tl c4681tr
noncomputable def c4681S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c4681t⟩
theorem c4681tll_closed : every (GhostNGram.checkLocal c4681M c4681S 1) c4681tll.values = true := by
  decide +kernel
theorem c4681tlr_closed : every (GhostNGram.checkLocal c4681M c4681S 1) c4681tlr.values = true := by
  decide +kernel
theorem c4681tl_closed : every (GhostNGram.checkLocal c4681M c4681S 1) c4681tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15564) c4681tll c4681tlr (by decide +kernel) c4681tll_closed c4681tlr_closed
theorem c4681trl_closed : every (GhostNGram.checkLocal c4681M c4681S 1) c4681trl.values = true := by
  decide +kernel
theorem c4681trr_closed : every (GhostNGram.checkLocal c4681M c4681S 1) c4681trr.values = true := by
  decide +kernel
theorem c4681tr_closed : every (GhostNGram.checkLocal c4681M c4681S 1) c4681tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12542) c4681trl c4681trr (by decide +kernel) c4681trl_closed c4681trr_closed
theorem c4681t_closed : every (GhostNGram.checkLocal c4681M c4681S 1) c4681t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c4681tl c4681tr (by decide +kernel) c4681tl_closed c4681tr_closed
noncomputable def c4681 : VerifiedNonhalting4 := ⟨c4681M,
  GhostNGram.check_neverHalts c4681M c4681S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4681t_closed)⟩
noncomputable def c4682M : Machine 4 := unpackMachine4 23075837337
noncomputable def c4682tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3330c0c0c30f0cf3c3ff000c3c30fcc000c
noncomputable def c4682tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff3cf80fe0ff83c203c4cfd3ff4c3e
noncomputable def c4682t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4044) c4682tl c4682tr
noncomputable def c4682S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4682t⟩
theorem c4682tl_closed : every (GhostNGram.checkLocal c4682M c4682S 1) c4682tl.values = true := by
  decide +kernel
theorem c4682tr_closed : every (GhostNGram.checkLocal c4682M c4682S 1) c4682tr.values = true := by
  decide +kernel
theorem c4682t_closed : every (GhostNGram.checkLocal c4682M c4682S 1) c4682t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4044) c4682tl c4682tr (by decide +kernel) c4682tl_closed c4682tr_closed
noncomputable def c4682 : VerifiedNonhalting4 := ⟨c4682M,
  GhostNGram.check_neverHalts c4682M c4682S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4682t_closed)⟩
noncomputable def c4683M : Machine 4 := unpackMachine4 23075837437
noncomputable def c4683tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f4ffcfff00f1f0f0cfc00c3c3030f3cfc
noncomputable def c4683tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffffff83ff3ffc3fe0f08c3e03f8ffe
noncomputable def c4683t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c4683tl c4683tr
noncomputable def c4683S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c4683t⟩
theorem c4683tl_closed : every (GhostNGram.checkLocal c4683M c4683S 1) c4683tl.values = true := by
  decide +kernel
theorem c4683tr_closed : every (GhostNGram.checkLocal c4683M c4683S 1) c4683tr.values = true := by
  decide +kernel
theorem c4683t_closed : every (GhostNGram.checkLocal c4683M c4683S 1) c4683t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c4683tl c4683tr (by decide +kernel) c4683tl_closed c4683tr_closed
noncomputable def c4683 : VerifiedNonhalting4 := ⟨c4683M,
  GhostNGram.check_neverHalts c4683M c4683S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4683t_closed)⟩
noncomputable def c4684M : Machine 4 := unpackMachine4 23075837457
noncomputable def c4684tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0c4ffcfff0cfc00c3c3030f3cfc
noncomputable def c4684tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf008002c00bcfdc3c7c3d33f7ffd
noncomputable def c4684tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c4684tll c4684tlr
noncomputable def c4684tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffff3ff3fffcfffff8cff0fff3fec3f83fe30fb3c23f0bfc203f8ffe
noncomputable def c4684t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c4684tl c4684tr
noncomputable def c4684S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c4684t⟩
theorem c4684tll_closed : every (GhostNGram.checkLocal c4684M c4684S 1) c4684tll.values = true := by
  decide +kernel
theorem c4684tlr_closed : every (GhostNGram.checkLocal c4684M c4684S 1) c4684tlr.values = true := by
  decide +kernel
theorem c4684tl_closed : every (GhostNGram.checkLocal c4684M c4684S 1) c4684tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c4684tll c4684tlr (by decide +kernel) c4684tll_closed c4684tlr_closed
theorem c4684tr_closed : every (GhostNGram.checkLocal c4684M c4684S 1) c4684tr.values = true := by
  decide +kernel
theorem c4684t_closed : every (GhostNGram.checkLocal c4684M c4684S 1) c4684t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c4684tl c4684tr (by decide +kernel) c4684tl_closed c4684tr_closed
noncomputable def c4684 : VerifiedNonhalting4 := ⟨c4684M,
  GhostNGram.check_neverHalts c4684M c4684S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4684t_closed)⟩
noncomputable def c4685M : Machine 4 := unpackMachine4 23075837477
noncomputable def c4685tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0b002f00bcfdc3c4cfd000bffcf3f0ffcf0f0030f0c0c3c33f00f1
noncomputable def c4685tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fffcffcffffffb3fe3ff83fff3f80fec3f8c3e3f0bfc2f0f83fe
noncomputable def c4685t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13250) c4685tl c4685tr
noncomputable def c4685S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c4685t⟩
theorem c4685tl_closed : every (GhostNGram.checkLocal c4685M c4685S 1) c4685tl.values = true := by
  decide +kernel
theorem c4685tr_closed : every (GhostNGram.checkLocal c4685M c4685S 1) c4685tr.values = true := by
  decide +kernel
theorem c4685t_closed : every (GhostNGram.checkLocal c4685M c4685S 1) c4685t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13250) c4685tl c4685tr (by decide +kernel) c4685tl_closed c4685tr_closed
noncomputable def c4685 : VerifiedNonhalting4 := ⟨c4685M,
  GhostNGram.check_neverHalts c4685M c4685S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4685t_closed)⟩
noncomputable def c4686M : Machine 4 := unpackMachine4 23075837537
noncomputable def c4686tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ff0cfcf3f03fc30f3c3c00c3c300fc00fc
noncomputable def c4686tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffccfe0ff8ffe0f08c3e03c43f133f40fe
noncomputable def c4686t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c4686tl c4686tr
noncomputable def c4686S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4686t⟩
theorem c4686tl_closed : every (GhostNGram.checkLocal c4686M c4686S 1) c4686tl.values = true := by
  decide +kernel
theorem c4686tr_closed : every (GhostNGram.checkLocal c4686M c4686S 1) c4686tr.values = true := by
  decide +kernel
theorem c4686t_closed : every (GhostNGram.checkLocal c4686M c4686S 1) c4686t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c4686tl c4686tr (by decide +kernel) c4686tl_closed c4686tr_closed
noncomputable def c4686 : VerifiedNonhalting4 := ⟨c4686M,
  GhostNGram.check_neverHalts c4686M c4686S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4686t_closed)⟩
noncomputable def c4687M : Machine 4 := unpackMachine4 23075837577
noncomputable def c4687t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xff83ff0f08c3e03f8ffc03c4c3c00c3c3033f0cfd
noncomputable def c4687S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4687t⟩
theorem c4687t_closed : every (GhostNGram.checkLocal c4687M c4687S 1) c4687t.values = true := by
  decide +kernel
noncomputable def c4687 : VerifiedNonhalting4 := ⟨c4687M,
  GhostNGram.check_neverHalts c4687M c4687S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4687t_closed)⟩
noncomputable def c4688M : Machine 4 := unpackMachine4 23075837597
noncomputable def c4688t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xff0ffc0fe0f08c3e0ff8ffc03c4c3c00c3c3033f0cfd
noncomputable def c4688S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4688t⟩
theorem c4688t_closed : every (GhostNGram.checkLocal c4688M c4688S 1) c4688t.values = true := by
  decide +kernel
noncomputable def c4688 : VerifiedNonhalting4 := ⟨c4688M,
  GhostNGram.check_neverHalts c4688M c4688S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4688t_closed)⟩
noncomputable def c4689M : Machine 4 := unpackMachine4 23075997217
noncomputable def c4689t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcc3e03fccfd00c3c3003c43c2
noncomputable def c4689S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4689t⟩
theorem c4689t_closed : every (GhostNGram.checkLocal c4689M c4689S 1) c4689t.values = true := by
  decide +kernel
noncomputable def c4689 : VerifiedNonhalting4 := ⟨c4689M,
  GhostNGram.check_neverHalts c4689M c4689S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4689t_closed)⟩
noncomputable def c4690M : Machine 4 := unpackMachine4 23076317217
noncomputable def c4690t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf3e0ffc3c233f4ffd30fbcf0ffc033000c3c30fcc00f1
noncomputable def c4690S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4690t⟩
theorem c4690t_closed : every (GhostNGram.checkLocal c4690M c4690S 1) c4690t.values = true := by
  decide +kernel
noncomputable def c4690 : VerifiedNonhalting4 := ⟨c4690M,
  GhostNGram.check_neverHalts c4690M c4690S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4690t_closed)⟩
noncomputable def c4691M : Machine 4 := unpackMachine4 23204477217
noncomputable def c4691tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33d0cc40f100f7cf000c3c30fcc3ff0
noncomputable def c4691tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcf3e030cfc23ff4cc20f08c3e
noncomputable def c4691t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c4691tl c4691tr
noncomputable def c4691S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4691t⟩
theorem c4691tl_closed : every (GhostNGram.checkLocal c4691M c4691S 1) c4691tl.values = true := by
  decide +kernel
theorem c4691tr_closed : every (GhostNGram.checkLocal c4691M c4691S 1) c4691tr.values = true := by
  decide +kernel
theorem c4691t_closed : every (GhostNGram.checkLocal c4691M c4691S 1) c4691t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c4691tl c4691tr (by decide +kernel) c4691tl_closed c4691tr_closed
noncomputable def c4691 : VerifiedNonhalting4 := ⟨c4691M,
  GhostNGram.check_neverHalts c4691M c4691S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4691t_closed)⟩
noncomputable def c4692M : Machine 4 := unpackMachine4 23332477217
noncomputable def c4692tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ff40f10cf4cfdf3c3ff000c3c30fcc0331
noncomputable def c4692tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff030c03f0cfcc3e33083c23f08f3e
noncomputable def c4692t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c4692tl c4692tr
noncomputable def c4692S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4692t⟩
theorem c4692tl_closed : every (GhostNGram.checkLocal c4692M c4692S 1) c4692tl.values = true := by
  decide +kernel
theorem c4692tr_closed : every (GhostNGram.checkLocal c4692M c4692S 1) c4692tr.values = true := by
  decide +kernel
theorem c4692t_closed : every (GhostNGram.checkLocal c4692M c4692S 1) c4692t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c4692tl c4692tr (by decide +kernel) c4692tl_closed c4692tr_closed
noncomputable def c4692 : VerifiedNonhalting4 := ⟨c4692M,
  GhostNGram.check_neverHalts c4692M c4692S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4692t_closed)⟩
noncomputable def c4693M : Machine 4 := unpackMachine4 23460477217
noncomputable def c4693tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33dffc033103c7f3000c3c300cc3cf0
noncomputable def c4693tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcf3e030cfc23ff4cc20f08c3e
noncomputable def c4693t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c4693tl c4693tr
noncomputable def c4693S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4693t⟩
theorem c4693tl_closed : every (GhostNGram.checkLocal c4693M c4693S 1) c4693tl.values = true := by
  decide +kernel
theorem c4693tr_closed : every (GhostNGram.checkLocal c4693M c4693S 1) c4693tr.values = true := by
  decide +kernel
theorem c4693t_closed : every (GhostNGram.checkLocal c4693M c4693S 1) c4693t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c4693tl c4693tr (by decide +kernel) c4693tl_closed c4693tr_closed
noncomputable def c4693 : VerifiedNonhalting4 := ⟨c4693M,
  GhostNGram.check_neverHalts c4693M c4693S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4693t_closed)⟩
noncomputable def c4694M : Machine 4 := unpackMachine4 23524477217
noncomputable def c4694tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf433103c7cf000c3c30fcc3ff0
noncomputable def c4694tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcf3e030cfc23ff4cc20f08c3e
noncomputable def c4694t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c4694tl c4694tr
noncomputable def c4694S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4694t⟩
theorem c4694tl_closed : every (GhostNGram.checkLocal c4694M c4694S 1) c4694tl.values = true := by
  decide +kernel
theorem c4694tr_closed : every (GhostNGram.checkLocal c4694M c4694S 1) c4694tr.values = true := by
  decide +kernel
theorem c4694t_closed : every (GhostNGram.checkLocal c4694M c4694S 1) c4694t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c4694tl c4694tr (by decide +kernel) c4694tl_closed c4694tr_closed
noncomputable def c4694 : VerifiedNonhalting4 := ⟨c4694M,
  GhostNGram.check_neverHalts c4694M c4694S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4694t_closed)⟩
noncomputable def c4695M : Machine 4 := unpackMachine4 23588477217
noncomputable def c4695tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33d33f433103c403df3c3ff000c3c30fcc0031
noncomputable def c4695tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffcc3e3cf80c333083c230083023c08fc2
noncomputable def c4695t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c4695tl c4695tr
noncomputable def c4695S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4695t⟩
theorem c4695tl_closed : every (GhostNGram.checkLocal c4695M c4695S 1) c4695tl.values = true := by
  decide +kernel
theorem c4695tr_closed : every (GhostNGram.checkLocal c4695M c4695S 1) c4695tr.values = true := by
  decide +kernel
theorem c4695t_closed : every (GhostNGram.checkLocal c4695M c4695S 1) c4695t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c4695tl c4695tr (by decide +kernel) c4695tl_closed c4695tr_closed
noncomputable def c4695 : VerifiedNonhalting4 := ⟨c4695M,
  GhostNGram.check_neverHalts c4695M c4695S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4695t_closed)⟩
noncomputable def c4696M : Machine 4 := unpackMachine4 23652477217
noncomputable def c4696tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfd0cc40f10cf7cf000c3c30fcc3ff0
noncomputable def c4696tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff000c303030cc3e33083c23f08f3e
noncomputable def c4696t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c4696tl c4696tr
noncomputable def c4696S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4696t⟩
theorem c4696tl_closed : every (GhostNGram.checkLocal c4696M c4696S 1) c4696tl.values = true := by
  decide +kernel
theorem c4696tr_closed : every (GhostNGram.checkLocal c4696M c4696S 1) c4696tr.values = true := by
  decide +kernel
theorem c4696t_closed : every (GhostNGram.checkLocal c4696M c4696S 1) c4696t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c4696tl c4696tr (by decide +kernel) c4696tl_closed c4696tr_closed
noncomputable def c4696 : VerifiedNonhalting4 := ⟨c4696M,
  GhostNGram.check_neverHalts c4696M c4696S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4696t_closed)⟩
noncomputable def c4697M : Machine 4 := unpackMachine4 23844477217
noncomputable def c4697tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cf40f130f433df3c3ff000c3c30fcc0331
noncomputable def c4697tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff3cf80f303fcfc23ff4cc20f08c3e
noncomputable def c4697t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c4697tl c4697tr
noncomputable def c4697S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4697t⟩
theorem c4697tl_closed : every (GhostNGram.checkLocal c4697M c4697S 1) c4697tl.values = true := by
  decide +kernel
theorem c4697tr_closed : every (GhostNGram.checkLocal c4697M c4697S 1) c4697tr.values = true := by
  decide +kernel
theorem c4697t_closed : every (GhostNGram.checkLocal c4697M c4697S 1) c4697t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c4697tl c4697tr (by decide +kernel) c4697tl_closed c4697tr_closed
noncomputable def c4697 : VerifiedNonhalting4 := ⟨c4697M,
  GhostNGram.check_neverHalts c4697M c4697S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4697t_closed)⟩
noncomputable def c4698M : Machine 4 := unpackMachine4 23908477217
noncomputable def c4698tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf433103c7cf000c3c30fcc3ff0
noncomputable def c4698tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcf3e03ccfc23ff4cc20f08c3e
noncomputable def c4698t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c4698tl c4698tr
noncomputable def c4698S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4698t⟩
theorem c4698tl_closed : every (GhostNGram.checkLocal c4698M c4698S 1) c4698tl.values = true := by
  decide +kernel
theorem c4698tr_closed : every (GhostNGram.checkLocal c4698M c4698S 1) c4698tr.values = true := by
  decide +kernel
theorem c4698t_closed : every (GhostNGram.checkLocal c4698M c4698S 1) c4698t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c4698tl c4698tr (by decide +kernel) c4698tl_closed c4698tr_closed
noncomputable def c4698 : VerifiedNonhalting4 := ⟨c4698M,
  GhostNGram.check_neverHalts c4698M c4698S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4698t_closed)⟩
noncomputable def c4699M : Machine 4 := unpackMachine4 24228477217
noncomputable def c4699tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf433103c7cf000c3c30fcc3ff0
noncomputable def c4699tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcf3e03ccfc23ff4cc20f08c3e
noncomputable def c4699t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c4699tl c4699tr
noncomputable def c4699S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4699t⟩
theorem c4699tl_closed : every (GhostNGram.checkLocal c4699M c4699S 1) c4699tl.values = true := by
  decide +kernel
theorem c4699tr_closed : every (GhostNGram.checkLocal c4699M c4699S 1) c4699tr.values = true := by
  decide +kernel
theorem c4699t_closed : every (GhostNGram.checkLocal c4699M c4699S 1) c4699t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c4699tl c4699tr (by decide +kernel) c4699tl_closed c4699tr_closed
noncomputable def c4699 : VerifiedNonhalting4 := ⟨c4699M,
  GhostNGram.check_neverHalts c4699M c4699S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4699t_closed)⟩
noncomputable def c4700M : Machine 4 := unpackMachine4 24292477217
noncomputable def c4700tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfd0cc40f10cf7cf000c3c30fcc3ff0
noncomputable def c4700tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffc0f30fccc3e33083c23f08f3e
noncomputable def c4700t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c4700tl c4700tr
noncomputable def c4700S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4700t⟩
theorem c4700tl_closed : every (GhostNGram.checkLocal c4700M c4700S 1) c4700tl.values = true := by
  decide +kernel
theorem c4700tr_closed : every (GhostNGram.checkLocal c4700M c4700S 1) c4700tr.values = true := by
  decide +kernel
theorem c4700t_closed : every (GhostNGram.checkLocal c4700M c4700S 1) c4700t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c4700tl c4700tr (by decide +kernel) c4700tl_closed c4700tr_closed
noncomputable def c4700 : VerifiedNonhalting4 := ⟨c4700M,
  GhostNGram.check_neverHalts c4700M c4700S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4700t_closed)⟩
noncomputable def c4701M : Machine 4 := unpackMachine4 23076637217
noncomputable def c4701t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cf83ff0f080020c08c3e33f7ff003c7f3000c3c30f3c0ffd
noncomputable def c4701S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4701t⟩
theorem c4701t_closed : every (GhostNGram.checkLocal c4701M c4701S 1) c4701t.values = true := by
  decide +kernel
noncomputable def c4701 : VerifiedNonhalting4 := ⟨c4701M,
  GhostNGram.check_neverHalts c4701M c4701S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4701t_closed)⟩
noncomputable def c4702M : Machine 4 := unpackMachine4 23268797217
noncomputable def c4702t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff0f08c3e0c0ccfd00c3c3003c40c2
noncomputable def c4702S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4702t⟩
theorem c4702t_closed : every (GhostNGram.checkLocal c4702M c4702S 1) c4702t.values = true := by
  decide +kernel
noncomputable def c4702 : VerifiedNonhalting4 := ⟨c4702M,
  GhostNGram.check_neverHalts c4702M c4702S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4702t_closed)⟩
noncomputable def c4703M : Machine 4 := unpackMachine4 23332797217
noncomputable def c4703t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xff0ffc3c30c0c0c300fc0c20f080f100c3c3033f4c3e
noncomputable def c4703S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4703t⟩
theorem c4703t_closed : every (GhostNGram.checkLocal c4703M c4703S 1) c4703t.values = true := by
  decide +kernel
noncomputable def c4703 : VerifiedNonhalting4 := ⟨c4703M,
  GhostNGram.check_neverHalts c4703M c4703S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4703t_closed)⟩
noncomputable def c4704M : Machine 4 := unpackMachine4 23460797217
noncomputable def c4704t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3030ffcc3e3ff43c23cfbff003c7f3000c3c30f3c0cfd
noncomputable def c4704S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4704t⟩
theorem c4704t_closed : every (GhostNGram.checkLocal c4704M c4704S 1) c4704t.values = true := by
  decide +kernel
noncomputable def c4704 : VerifiedNonhalting4 := ⟨c4704M,
  GhostNGram.check_neverHalts c4704M c4704S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4704t_closed)⟩
noncomputable def c4705M : Machine 4 := unpackMachine4 23524797217
noncomputable def c4705tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xffd00c40f133f7cf000c3c30fcc3ff0
noncomputable def c4705tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffc30300fcc3e3c080c20f08f3e
noncomputable def c4705t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c4705tl c4705tr
noncomputable def c4705S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4705t⟩
theorem c4705tl_closed : every (GhostNGram.checkLocal c4705M c4705S 1) c4705tl.values = true := by
  decide +kernel
theorem c4705tr_closed : every (GhostNGram.checkLocal c4705M c4705S 1) c4705tr.values = true := by
  decide +kernel
theorem c4705t_closed : every (GhostNGram.checkLocal c4705M c4705S 1) c4705t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c4705tl c4705tr (by decide +kernel) c4705tl_closed c4705tr_closed
noncomputable def c4705 : VerifiedNonhalting4 := ⟨c4705M,
  GhostNGram.check_neverHalts c4705M c4705S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4705t_closed)⟩
noncomputable def c4706M : Machine 4 := unpackMachine4 23588797217
noncomputable def c4706t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff000c30330f80020f08f3e33f7ff003c7f3000c3c30f3c0ffd
noncomputable def c4706S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4706t⟩
theorem c4706t_closed : every (GhostNGram.checkLocal c4706M c4706S 1) c4706t.values = true := by
  decide +kernel
noncomputable def c4706 : VerifiedNonhalting4 := ⟨c4706M,
  GhostNGram.check_neverHalts c4706M c4706S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4706t_closed)⟩
noncomputable def c4707M : Machine 4 := unpackMachine4 23652797217
noncomputable def c4707t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc0c3ff3cf83c230f800333f7ff003c7f3000c3c30f3c0ffd
noncomputable def c4707S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4707t⟩
theorem c4707t_closed : every (GhostNGram.checkLocal c4707M c4707S 1) c4707t.values = true := by
  decide +kernel
noncomputable def c4707 : VerifiedNonhalting4 := ⟨c4707M,
  GhostNGram.check_neverHalts c4707M c4707S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4707t_closed)⟩
noncomputable def c4708M : Machine 4 := unpackMachine4 23908797217
noncomputable def c4708tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ff40f133f7cf000c3c30fcc3ff0
noncomputable def c4708tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffc3330cfcc3e33083c23f08f3e
noncomputable def c4708t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c4708tl c4708tr
noncomputable def c4708S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4708t⟩
theorem c4708tl_closed : every (GhostNGram.checkLocal c4708M c4708S 1) c4708tl.values = true := by
  decide +kernel
theorem c4708tr_closed : every (GhostNGram.checkLocal c4708M c4708S 1) c4708tr.values = true := by
  decide +kernel
theorem c4708t_closed : every (GhostNGram.checkLocal c4708M c4708S 1) c4708t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c4708tl c4708tr (by decide +kernel) c4708tl_closed c4708tr_closed
noncomputable def c4708 : VerifiedNonhalting4 := ⟨c4708M,
  GhostNGram.check_neverHalts c4708M c4708S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4708t_closed)⟩
noncomputable def c4709M : Machine 4 := unpackMachine4 24164797217
noncomputable def c4709t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3330ffcc3e3ff43c23cfbff003c7f3000c3c30f3c0cfd
noncomputable def c4709S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4709t⟩
theorem c4709t_closed : every (GhostNGram.checkLocal c4709M c4709S 1) c4709t.values = true := by
  decide +kernel
noncomputable def c4709 : VerifiedNonhalting4 := ⟨c4709M,
  GhostNGram.check_neverHalts c4709M c4709S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4709t_closed)⟩
noncomputable def c4710M : Machine 4 := unpackMachine4 24228797217
noncomputable def c4710t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xccc3ff30f80c20f08f3e33f7ff003c7f3000c3c30f3c0ffd
noncomputable def c4710S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4710t⟩
theorem c4710t_closed : every (GhostNGram.checkLocal c4710M c4710S 1) c4710t.values = true := by
  decide +kernel
noncomputable def c4710 : VerifiedNonhalting4 := ⟨c4710M,
  GhostNGram.check_neverHalts c4710M c4710S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4710t_closed)⟩
noncomputable def c4711M : Machine 4 := unpackMachine4 24292797217
noncomputable def c4711t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff03cc3f33cf83c230f833333f7ff003c7f3000c3c30f3c0ffd
noncomputable def c4711S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4711t⟩
theorem c4711t_closed : every (GhostNGram.checkLocal c4711M c4711S 1) c4711t.values = true := by
  decide +kernel
noncomputable def c4711 : VerifiedNonhalting4 := ⟨c4711M,
  GhostNGram.check_neverHalts c4711M c4711S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4711t_closed)⟩
noncomputable def c4712M : Machine 4 := unpackMachine4 23077117237
noncomputable def c4712tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3c70f13f303cccf33fcc33300ccc33000c00c3c30c033ccc
noncomputable def c4712tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ffffff0ffcffefffb3ff0ffbff230fb3f2f3f43f23fcb3fe
noncomputable def c4712t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c4712tl c4712tr
noncomputable def c4712S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c4712t⟩
theorem c4712tl_closed : every (GhostNGram.checkLocal c4712M c4712S 1) c4712tl.values = true := by
  decide +kernel
theorem c4712tr_closed : every (GhostNGram.checkLocal c4712M c4712S 1) c4712tr.values = true := by
  decide +kernel
theorem c4712t_closed : every (GhostNGram.checkLocal c4712M c4712S 1) c4712t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c4712tl c4712tr (by decide +kernel) c4712tl_closed c4712tr_closed
noncomputable def c4712 : VerifiedNonhalting4 := ⟨c4712M,
  GhostNGram.check_neverHalts c4712M c4712S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4712t_closed)⟩
noncomputable def c4713M : Machine 4 := unpackMachine4 23077117337
noncomputable def c4713t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff30f8f3e3ff40f133f43f23333ff00c33f3000c3c30f3c0fcc
noncomputable def c4713S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4713t⟩
theorem c4713t_closed : every (GhostNGram.checkLocal c4713M c4713S 1) c4713t.values = true := by
  decide +kernel
noncomputable def c4713 : VerifiedNonhalting4 := ⟨c4713M,
  GhostNGram.check_neverHalts c4713M c4713S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4713t_closed)⟩
noncomputable def c4714M : Machine 4 := unpackMachine4 23077117397
noncomputable def c4714tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcc3030f0c3333cf000c3c30fcc3ff0
noncomputable def c4714tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff3cf803f0cfc3f233f4ffd03c8c3e
noncomputable def c4714t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c4714tl c4714tr
noncomputable def c4714S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4714t⟩
theorem c4714tl_closed : every (GhostNGram.checkLocal c4714M c4714S 1) c4714tl.values = true := by
  decide +kernel
theorem c4714tr_closed : every (GhostNGram.checkLocal c4714M c4714S 1) c4714tr.values = true := by
  decide +kernel
theorem c4714t_closed : every (GhostNGram.checkLocal c4714M c4714S 1) c4714t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c4714tl c4714tr (by decide +kernel) c4714tl_closed c4714tr_closed
noncomputable def c4714 : VerifiedNonhalting4 := ⟨c4714M,
  GhostNGram.check_neverHalts c4714M c4714S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4714t_closed)⟩
noncomputable def c4715M : Machine 4 := unpackMachine4 23077117437
noncomputable def c4715tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfd3ff3ffc03c4cfc00c3c30f0f3cfc
noncomputable def c4715tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffcffe0fc8c3e0ffbffe
noncomputable def c4715t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c4715tl c4715tr
noncomputable def c4715S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c4715t⟩
theorem c4715tl_closed : every (GhostNGram.checkLocal c4715M c4715S 1) c4715tl.values = true := by
  decide +kernel
theorem c4715tr_closed : every (GhostNGram.checkLocal c4715M c4715S 1) c4715tr.values = true := by
  decide +kernel
theorem c4715t_closed : every (GhostNGram.checkLocal c4715M c4715S 1) c4715t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c4715tl c4715tr (by decide +kernel) c4715tl_closed c4715tr_closed
noncomputable def c4715 : VerifiedNonhalting4 := ⟨c4715M,
  GhostNGram.check_neverHalts c4715M c4715S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4715t_closed)⟩
noncomputable def c4716M : Machine 4 := unpackMachine4 23077117457
noncomputable def c4716t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfff33fc3ff30fbffd0fc83fe33f40f1f0f4cfc00c3c303ff3cfd
noncomputable def c4716S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4716t⟩
theorem c4716t_closed : every (GhostNGram.checkLocal c4716M c4716S 1) c4716t.values = true := by
  decide +kernel
noncomputable def c4716 : VerifiedNonhalting4 := ⟨c4716M,
  GhostNGram.check_neverHalts c4716M c4716S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4716t_closed)⟩
noncomputable def c4717M : Machine 4 := unpackMachine4 23077117477
noncomputable def c4717tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3f7ffc03c4cfd33f3cfc00c3c30f0f0ffc
noncomputable def c4717tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffffe0ffcffff3f83fe0fc8c3ef0f8ffe
noncomputable def c4717t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c4717tl c4717tr
noncomputable def c4717S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c4717t⟩
theorem c4717tl_closed : every (GhostNGram.checkLocal c4717M c4717S 1) c4717tl.values = true := by
  decide +kernel
theorem c4717tr_closed : every (GhostNGram.checkLocal c4717M c4717S 1) c4717tr.values = true := by
  decide +kernel
theorem c4717t_closed : every (GhostNGram.checkLocal c4717M c4717S 1) c4717t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c4717tl c4717tr (by decide +kernel) c4717tl_closed c4717tr_closed
noncomputable def c4717 : VerifiedNonhalting4 := ⟨c4717M,
  GhostNGram.check_neverHalts c4717M c4717S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4717t_closed)⟩
noncomputable def c4718M : Machine 4 := unpackMachine4 23077117537
noncomputable def c4718tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ff3cfc0ff3c3c00c3c300fc0cfc
noncomputable def c4718tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffccfe3ff83f203c43f133f4c3e
noncomputable def c4718t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c4718tl c4718tr
noncomputable def c4718S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4718t⟩
theorem c4718tl_closed : every (GhostNGram.checkLocal c4718M c4718S 1) c4718tl.values = true := by
  decide +kernel
theorem c4718tr_closed : every (GhostNGram.checkLocal c4718M c4718S 1) c4718tr.values = true := by
  decide +kernel
theorem c4718t_closed : every (GhostNGram.checkLocal c4718M c4718S 1) c4718t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c4718tl c4718tr (by decide +kernel) c4718tl_closed c4718tr_closed
noncomputable def c4718 : VerifiedNonhalting4 := ⟨c4718M,
  GhostNGram.check_neverHalts c4718M c4718S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4718t_closed)⟩
noncomputable def c4719M : Machine 4 := unpackMachine4 23077117577
noncomputable def c4719t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffc3f230f83fe3ff00f100c3c3033f0cfd
noncomputable def c4719S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4719t⟩
theorem c4719t_closed : every (GhostNGram.checkLocal c4719M c4719S 1) c4719t.values = true := by
  decide +kernel
noncomputable def c4719 : VerifiedNonhalting4 := ⟨c4719M,
  GhostNGram.check_neverHalts c4719M c4719S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4719t_closed)⟩
noncomputable def c4720M : Machine 4 := unpackMachine4 23077117597
noncomputable def c4720t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff33f43f230f8ffc00c3c3033f00f1
noncomputable def c4720S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4720t⟩
theorem c4720t_closed : every (GhostNGram.checkLocal c4720M c4720S 1) c4720t.values = true := by
  decide +kernel
noncomputable def c4720 : VerifiedNonhalting4 := ⟨c4720M,
  GhostNGram.check_neverHalts c4720M c4720S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4720t_closed)⟩
noncomputable def c4721M : Machine 4 := unpackMachine4 23077277217
noncomputable def c4721t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffc3f230f8cfd00c3c3003c4ffd
noncomputable def c4721S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4721t⟩
theorem c4721t_closed : every (GhostNGram.checkLocal c4721M c4721S 1) c4721t.values = true := by
  decide +kernel
noncomputable def c4721 : VerifiedNonhalting4 := ⟨c4721M,
  GhostNGram.check_neverHalts c4721M c4721S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4721t_closed)⟩
noncomputable def c4722M : Machine 4 := unpackMachine4 23077437237
noncomputable def c4722tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcccf0300ccc33000c00c3030f0c300c
noncomputable def c4722tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c70f133c7fcc0f333cc3f300f1
noncomputable def c4722tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15564) c4722tll c4722tlr
noncomputable def c4722trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33f8c3ef0f8ff2f3f43f2cfcbff2
noncomputable def c4722trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffff3ff3fffffe0ffb3fe3ff83ff
noncomputable def c4722tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15614) c4722trl c4722trr
noncomputable def c4722t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c4722tl c4722tr
noncomputable def c4722S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c4722t⟩
theorem c4722tll_closed : every (GhostNGram.checkLocal c4722M c4722S 1) c4722tll.values = true := by
  decide +kernel
theorem c4722tlr_closed : every (GhostNGram.checkLocal c4722M c4722S 1) c4722tlr.values = true := by
  decide +kernel
theorem c4722tl_closed : every (GhostNGram.checkLocal c4722M c4722S 1) c4722tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15564) c4722tll c4722tlr (by decide +kernel) c4722tll_closed c4722tlr_closed
theorem c4722trl_closed : every (GhostNGram.checkLocal c4722M c4722S 1) c4722trl.values = true := by
  decide +kernel
theorem c4722trr_closed : every (GhostNGram.checkLocal c4722M c4722S 1) c4722trr.values = true := by
  decide +kernel
theorem c4722tr_closed : every (GhostNGram.checkLocal c4722M c4722S 1) c4722tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15614) c4722trl c4722trr (by decide +kernel) c4722trl_closed c4722trr_closed
theorem c4722t_closed : every (GhostNGram.checkLocal c4722M c4722S 1) c4722t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c4722tl c4722tr (by decide +kernel) c4722tl_closed c4722tr_closed
noncomputable def c4722 : VerifiedNonhalting4 := ⟨c4722M,
  GhostNGram.check_neverHalts c4722M c4722S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4722t_closed)⟩
noncomputable def c4723M : Machine 4 := unpackMachine4 23077437337
noncomputable def c4723tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc30c0cf030f0cf3c3ff000c3c30fcc000c
noncomputable def c4723tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffcf3e33f8ffe3ff43f2ff300f133f4c3e
noncomputable def c4723t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15564) c4723tl c4723tr
noncomputable def c4723S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4723t⟩
theorem c4723tl_closed : every (GhostNGram.checkLocal c4723M c4723S 1) c4723tl.values = true := by
  decide +kernel
theorem c4723tr_closed : every (GhostNGram.checkLocal c4723M c4723S 1) c4723tr.values = true := by
  decide +kernel
theorem c4723t_closed : every (GhostNGram.checkLocal c4723M c4723S 1) c4723t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15564) c4723tl c4723tr (by decide +kernel) c4723tl_closed c4723tr_closed
noncomputable def c4723 : VerifiedNonhalting4 := ⟨c4723M,
  GhostNGram.check_neverHalts c4723M c4723S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4723t_closed)⟩
noncomputable def c4724M : Machine 4 := unpackMachine4 23077437357
noncomputable def c4724tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c7f0cf333fccf3c3ff000c3c30fcc3c0c
noncomputable def c4724tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffccfe3ff80ff0fc8c3e3cf4cfd3ff4f3e
noncomputable def c4724t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c4724tl c4724tr
noncomputable def c4724S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4724t⟩
theorem c4724tl_closed : every (GhostNGram.checkLocal c4724M c4724S 1) c4724tl.values = true := by
  decide +kernel
theorem c4724tr_closed : every (GhostNGram.checkLocal c4724M c4724S 1) c4724tr.values = true := by
  decide +kernel
theorem c4724t_closed : every (GhostNGram.checkLocal c4724M c4724S 1) c4724t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c4724tl c4724tr (by decide +kernel) c4724tl_closed c4724tr_closed
noncomputable def c4724 : VerifiedNonhalting4 := ⟨c4724M,
  GhostNGram.check_neverHalts c4724M c4724S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4724t_closed)⟩
noncomputable def c4725M : Machine 4 := unpackMachine4 23077437377
noncomputable def c4725t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffccfe3ff8c3e3ff43f23cf80f1f333fccffc0030f0c3cf0f030cfd
noncomputable def c4725S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4725t⟩
theorem c4725t_closed : every (GhostNGram.checkLocal c4725M c4725S 1) c4725t.values = true := by
  decide +kernel
noncomputable def c4725 : VerifiedNonhalting4 := ⟨c4725M,
  GhostNGram.check_neverHalts c4725M c4725S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4725t_closed)⟩
noncomputable def c4726M : Machine 4 := unpackMachine4 23077437397
noncomputable def c4726tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xff300f13c33f0cf333ff03033f3000c3c30f3c3c0c
noncomputable def c4726tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cfc3ff3ff803f30fcf3e03f83f23ff40f230f8cfe
noncomputable def c4726t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c4726tl c4726tr
noncomputable def c4726S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4726t⟩
theorem c4726tl_closed : every (GhostNGram.checkLocal c4726M c4726S 1) c4726tl.values = true := by
  decide +kernel
theorem c4726tr_closed : every (GhostNGram.checkLocal c4726M c4726S 1) c4726tr.values = true := by
  decide +kernel
theorem c4726t_closed : every (GhostNGram.checkLocal c4726M c4726S 1) c4726t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c4726tl c4726tr (by decide +kernel) c4726tl_closed c4726tr_closed
noncomputable def c4726 : VerifiedNonhalting4 := ⟨c4726M,
  GhostNGram.check_neverHalts c4726M c4726S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4726t_closed)⟩
noncomputable def c4727M : Machine 4 := unpackMachine4 23077437437
noncomputable def c4727tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfd3ff3ffc03c4cfc00c3c30f0f3cfc
noncomputable def c4727tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffffff83ff3ffc3fe0fc8c3e33f8ffe
noncomputable def c4727t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c4727tl c4727tr
noncomputable def c4727S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c4727t⟩
theorem c4727tl_closed : every (GhostNGram.checkLocal c4727M c4727S 1) c4727tl.values = true := by
  decide +kernel
theorem c4727tr_closed : every (GhostNGram.checkLocal c4727M c4727S 1) c4727tr.values = true := by
  decide +kernel
theorem c4727t_closed : every (GhostNGram.checkLocal c4727M c4727S 1) c4727t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c4727tl c4727tr (by decide +kernel) c4727tl_closed c4727tr_closed
noncomputable def c4727 : VerifiedNonhalting4 := ⟨c4727M,
  GhostNGram.check_neverHalts c4727M c4727S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4727t_closed)⟩
noncomputable def c4728M : Machine 4 := unpackMachine4 23077437457
noncomputable def c4728tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33f7cfdf0c40f1f0f7cfc3ff3c3c00c3c3033f3ffc
noncomputable def c4728tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ffffff33ffcff0ffc3fe3ff8c3ef0c83f233fbffe
noncomputable def c4728t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c4728tl c4728tr
noncomputable def c4728S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c4728t⟩
theorem c4728tl_closed : every (GhostNGram.checkLocal c4728M c4728S 1) c4728tl.values = true := by
  decide +kernel
theorem c4728tr_closed : every (GhostNGram.checkLocal c4728M c4728S 1) c4728tr.values = true := by
  decide +kernel
theorem c4728t_closed : every (GhostNGram.checkLocal c4728M c4728S 1) c4728t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c4728tl c4728tr (by decide +kernel) c4728tl_closed c4728tr_closed
noncomputable def c4728 : VerifiedNonhalting4 := ⟨c4728M,
  GhostNGram.check_neverHalts c4728M c4728S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4728t_closed)⟩
noncomputable def c4729M : Machine 4 := unpackMachine4 23077437477
noncomputable def c4729tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfdf0cbffc03c4cfd33f3cfc00c3c30f0f0ffc
noncomputable def c4729tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffffe0ffcffff3f83fe30fbc3e33f8ffe
noncomputable def c4729t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c4729tl c4729tr
noncomputable def c4729S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c4729t⟩
theorem c4729tl_closed : every (GhostNGram.checkLocal c4729M c4729S 1) c4729tl.values = true := by
  decide +kernel
theorem c4729tr_closed : every (GhostNGram.checkLocal c4729M c4729S 1) c4729tr.values = true := by
  decide +kernel
theorem c4729t_closed : every (GhostNGram.checkLocal c4729M c4729S 1) c4729t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c4729tl c4729tr (by decide +kernel) c4729tl_closed c4729tr_closed
noncomputable def c4729 : VerifiedNonhalting4 := ⟨c4729M,
  GhostNGram.check_neverHalts c4729M c4729S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4729t_closed)⟩
noncomputable def c4730M : Machine 4 := unpackMachine4 23077437537
noncomputable def c4730tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ff3cfc0ff3c3c00c3c300fc0cfc
noncomputable def c4730tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffccfe3ff83f203c43f133f4c3e
noncomputable def c4730t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c4730tl c4730tr
noncomputable def c4730S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4730t⟩
theorem c4730tl_closed : every (GhostNGram.checkLocal c4730M c4730S 1) c4730tl.values = true := by
  decide +kernel
theorem c4730tr_closed : every (GhostNGram.checkLocal c4730M c4730S 1) c4730tr.values = true := by
  decide +kernel
theorem c4730t_closed : every (GhostNGram.checkLocal c4730M c4730S 1) c4730t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c4730tl c4730tr (by decide +kernel) c4730tl_closed c4730tr_closed
noncomputable def c4730 : VerifiedNonhalting4 := ⟨c4730M,
  GhostNGram.check_neverHalts c4730M c4730S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4730t_closed)⟩
noncomputable def c4731M : Machine 4 := unpackMachine4 23077437557
noncomputable def c4731t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffe0ffcc3e3ff43f233fbffc03c7c3c00c3c30f3f0cfd
noncomputable def c4731S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4731t⟩
theorem c4731t_closed : every (GhostNGram.checkLocal c4731M c4731S 1) c4731t.values = true := by
  decide +kernel
noncomputable def c4731 : VerifiedNonhalting4 := ⟨c4731M,
  GhostNGram.check_neverHalts c4731M c4731S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4731t_closed)⟩
noncomputable def c4732M : Machine 4 := unpackMachine4 23077437577
noncomputable def c4732t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ff83ff0fc8c3e33fbffc03c7c3c00c3c30f3f0cfd
noncomputable def c4732S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4732t⟩
theorem c4732t_closed : every (GhostNGram.checkLocal c4732M c4732S 1) c4732t.values = true := by
  decide +kernel
noncomputable def c4732 : VerifiedNonhalting4 := ⟨c4732M,
  GhostNGram.check_neverHalts c4732M c4732S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4732t_closed)⟩
noncomputable def c4733M : Machine 4 := unpackMachine4 23077437597
noncomputable def c4733tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c4ffcfff0cfc00c3c30f0f3cfc
noncomputable def c4733tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffccff0ffc3fe0fc8c3e33f8ffe
noncomputable def c4733t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c4733tl c4733tr
noncomputable def c4733S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4733t⟩
theorem c4733tl_closed : every (GhostNGram.checkLocal c4733M c4733S 1) c4733tl.values = true := by
  decide +kernel
theorem c4733tr_closed : every (GhostNGram.checkLocal c4733M c4733S 1) c4733tr.values = true := by
  decide +kernel
theorem c4733t_closed : every (GhostNGram.checkLocal c4733M c4733S 1) c4733t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c4733tl c4733tr (by decide +kernel) c4733tl_closed c4733tr_closed
noncomputable def c4733 : VerifiedNonhalting4 := ⟨c4733M,
  GhostNGram.check_neverHalts c4733M c4733S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4733t_closed)⟩
noncomputable def c4734M : Machine 4 := unpackMachine4 23077597237
noncomputable def c4734tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcfd03c70f13f303cccf33fcc33300ccc33000c00c3c30c033ccc
noncomputable def c4734tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fffcffcffff3ffffe33fc3ffcff8c3e0ff8ff20fcb3f2ffc8ffe
noncomputable def c4734t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c4734tl c4734tr
noncomputable def c4734S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c4734t⟩
theorem c4734tl_closed : every (GhostNGram.checkLocal c4734M c4734S 1) c4734tl.values = true := by
  decide +kernel
theorem c4734tr_closed : every (GhostNGram.checkLocal c4734M c4734S 1) c4734tr.values = true := by
  decide +kernel
theorem c4734t_closed : every (GhostNGram.checkLocal c4734M c4734S 1) c4734t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c4734tl c4734tr (by decide +kernel) c4734tl_closed c4734tr_closed
noncomputable def c4734 : VerifiedNonhalting4 := ⟨c4734M,
  GhostNGram.check_neverHalts c4734M c4734S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4734t_closed)⟩
noncomputable def c4735M : Machine 4 := unpackMachine4 23077597337
noncomputable def c4735tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf10c30ccc3f33cf000c3c30fcc3ff0
noncomputable def c4735tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffccff0ffcf3e3ff43f230f83fe
noncomputable def c4735t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c4735tl c4735tr
noncomputable def c4735S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4735t⟩
theorem c4735tl_closed : every (GhostNGram.checkLocal c4735M c4735S 1) c4735tl.values = true := by
  decide +kernel
theorem c4735tr_closed : every (GhostNGram.checkLocal c4735M c4735S 1) c4735tr.values = true := by
  decide +kernel
theorem c4735t_closed : every (GhostNGram.checkLocal c4735M c4735S 1) c4735t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c4735tl c4735tr (by decide +kernel) c4735tl_closed c4735tr_closed
noncomputable def c4735 : VerifiedNonhalting4 := ⟨c4735M,
  GhostNGram.check_neverHalts c4735M c4735S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4735t_closed)⟩
noncomputable def c4736M : Machine 4 := unpackMachine4 23077597397
noncomputable def c4736tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33f4ffd3330fcc03c7ff03033f3000c3c30f3c0f0c
noncomputable def c4736tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xffcfff0cfcf3f33fc3fe00fcf3e0fc8c3e03f8c3f
noncomputable def c4736t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c4736tl c4736tr
noncomputable def c4736S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4736t⟩
theorem c4736tl_closed : every (GhostNGram.checkLocal c4736M c4736S 1) c4736tl.values = true := by
  decide +kernel
theorem c4736tr_closed : every (GhostNGram.checkLocal c4736M c4736S 1) c4736tr.values = true := by
  decide +kernel
theorem c4736t_closed : every (GhostNGram.checkLocal c4736M c4736S 1) c4736t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c4736tl c4736tr (by decide +kernel) c4736tl_closed c4736tr_closed
noncomputable def c4736 : VerifiedNonhalting4 := ⟨c4736M,
  GhostNGram.check_neverHalts c4736M c4736S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4736t_closed)⟩
noncomputable def c4737M : Machine 4 := unpackMachine4 23077597437
noncomputable def c4737tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfd3ff3ffc03c4cfc00c3c30f0f3cfc
noncomputable def c4737tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff33fc3ff3ffcffe0fc8c3e0ffbffe
noncomputable def c4737t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c4737tl c4737tr
noncomputable def c4737S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c4737t⟩
theorem c4737tl_closed : every (GhostNGram.checkLocal c4737M c4737S 1) c4737tl.values = true := by
  decide +kernel
theorem c4737tr_closed : every (GhostNGram.checkLocal c4737M c4737S 1) c4737tr.values = true := by
  decide +kernel
theorem c4737t_closed : every (GhostNGram.checkLocal c4737M c4737S 1) c4737t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c4737tl c4737tr (by decide +kernel) c4737tl_closed c4737tr_closed
noncomputable def c4737 : VerifiedNonhalting4 := ⟨c4737M,
  GhostNGram.check_neverHalts c4737M c4737S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4737t_closed)⟩
noncomputable def c4738M : Machine 4 := unpackMachine4 23077597457
noncomputable def c4738t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfff33fc3ff30fbffd0fc83fe33f40f1f0f4cfc00c3c303ff3cfd
noncomputable def c4738S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4738t⟩
theorem c4738t_closed : every (GhostNGram.checkLocal c4738M c4738S 1) c4738t.values = true := by
  decide +kernel
noncomputable def c4738 : VerifiedNonhalting4 := ⟨c4738M,
  GhostNGram.check_neverHalts c4738M c4738S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4738t_closed)⟩
noncomputable def c4739M : Machine 4 := unpackMachine4 23077597537
noncomputable def c4739tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c43fc3ff3ffcf0f0cfc00c3c300fc3cfc
noncomputable def c4739tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfff3ff8cff0ffccfe33f43f230f83fe
noncomputable def c4739t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c4739tl c4739tr
noncomputable def c4739S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4739t⟩
theorem c4739tl_closed : every (GhostNGram.checkLocal c4739M c4739S 1) c4739tl.values = true := by
  decide +kernel
theorem c4739tr_closed : every (GhostNGram.checkLocal c4739M c4739S 1) c4739tr.values = true := by
  decide +kernel
theorem c4739t_closed : every (GhostNGram.checkLocal c4739M c4739S 1) c4739t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c4739tl c4739tr (by decide +kernel) c4739tl_closed c4739tr_closed
noncomputable def c4739 : VerifiedNonhalting4 := ⟨c4739M,
  GhostNGram.check_neverHalts c4739M c4739S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4739t_closed)⟩
noncomputable def c4740M : Machine 4 := unpackMachine4 23077597577
noncomputable def c4740t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xffcfff30f83fe33fc0f133f4cfc00c3c303ff03f2
noncomputable def c4740S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4740t⟩
theorem c4740t_closed : every (GhostNGram.checkLocal c4740M c4740S 1) c4740t.values = true := by
  decide +kernel
noncomputable def c4740 : VerifiedNonhalting4 := ⟨c4740M,
  GhostNGram.check_neverHalts c4740M c4740S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4740t_closed)⟩
noncomputable def c4741M : Machine 4 := unpackMachine4 23077597597
noncomputable def c4741t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xffcfff30f83fe33fc0f133f4cfc00c3c303ff03f2
noncomputable def c4741S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4741t⟩
theorem c4741t_closed : every (GhostNGram.checkLocal c4741M c4741S 1) c4741t.values = true := by
  decide +kernel
noncomputable def c4741 : VerifiedNonhalting4 := ⟨c4741M,
  GhostNGram.check_neverHalts c4741M c4741S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4741t_closed)⟩
noncomputable def c4742M : Machine 4 := unpackMachine4 23077917237
noncomputable def c4742tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x7aed99c5ba000000032815db4000e990abb0079d4c7aec01e7530abb66716e801563ccec700006667180b6a800010300558000180000000006035440000180a3d600006016f58f33b44
noncomputable def c4742tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x1e665edaa00799bf7adf99c56d8002e66758e2adf99c56d976d0f338d2000a00016396f5ce2d7d900003ccce0b5478003cadb6a8000de840028003cad015738b5f67547800058e
noncomputable def c4742t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 80622209) c4742tl c4742tr
noncomputable def c4742S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x3c8f33cce3999c0018000), (unpackWindows 11 3 5 0xbb69ebb1576b6a9aa3deb7956f5bd602ac0028000), c4742t⟩
theorem c4742tl_closed : every (GhostNGram.checkLocal c4742M c4742S 2) c4742tl.values = true := by
  decide +kernel
theorem c4742tr_closed : every (GhostNGram.checkLocal c4742M c4742S 2) c4742tr.values = true := by
  decide +kernel
theorem c4742t_closed : every (GhostNGram.checkLocal c4742M c4742S 2) c4742t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 80622209) c4742tl c4742tr (by decide +kernel) c4742tl_closed c4742tr_closed
noncomputable def c4742 : VerifiedNonhalting4 := ⟨c4742M,
  GhostNGram.check_neverHalts c4742M c4742S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4742t_closed)⟩
noncomputable def c4743M : Machine 4 := unpackMachine4 23077917297
noncomputable def c4743tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xf3f23c3c833f203fc4ffcc003c430fd03f3033cc3cf300ff0000c0f0303c3303fcc
noncomputable def c4743tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x33fffcffff0ffc03ff30ffc0fff303fc3ffef00fc303e0ffc8fff20cffbc0ff
noncomputable def c4743t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4082) c4743tl c4743tr
noncomputable def c4743S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c4743t⟩
theorem c4743tl_closed : every (GhostNGram.checkLocal c4743M c4743S 2) c4743tl.values = true := by
  decide +kernel
theorem c4743tr_closed : every (GhostNGram.checkLocal c4743M c4743S 2) c4743tr.values = true := by
  decide +kernel
theorem c4743t_closed : every (GhostNGram.checkLocal c4743M c4743S 2) c4743t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4082) c4743tl c4743tr (by decide +kernel) c4743tl_closed c4743tr_closed
noncomputable def c4743 : VerifiedNonhalting4 := ⟨c4743M,
  GhostNGram.check_neverHalts c4743M c4743S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4743t_closed)⟩
noncomputable def c4744M : Machine 4 := unpackMachine4 23077917337
noncomputable def c4744tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf0cfc3000c3033c0cf3c03f000c3c30fcc3ff0
noncomputable def c4744tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffe0ffcc3e3cf8cfe33f4ffdff300f10fc43f2
noncomputable def c4744t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15564) c4744tl c4744tr
noncomputable def c4744S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4744t⟩
theorem c4744tl_closed : every (GhostNGram.checkLocal c4744M c4744S 1) c4744tl.values = true := by
  decide +kernel
theorem c4744tr_closed : every (GhostNGram.checkLocal c4744M c4744S 1) c4744tr.values = true := by
  decide +kernel
theorem c4744t_closed : every (GhostNGram.checkLocal c4744M c4744S 1) c4744t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15564) c4744tl c4744tr (by decide +kernel) c4744tl_closed c4744tr_closed
noncomputable def c4744 : VerifiedNonhalting4 := ⟨c4744M,
  GhostNGram.check_neverHalts c4744M c4744S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4744t_closed)⟩
noncomputable def c4745M : Machine 4 := unpackMachine4 23077917357
noncomputable def c4745tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fcc03c7c0cfc33cccf3c03f000c3c30fcc3ff0
noncomputable def c4745tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff0ffcf3e33f8ffe3ff43f230f4f3d33f4c3e
noncomputable def c4745t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c4745tl c4745tr
noncomputable def c4745S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4745t⟩
theorem c4745tl_closed : every (GhostNGram.checkLocal c4745M c4745S 1) c4745tl.values = true := by
  decide +kernel
theorem c4745tr_closed : every (GhostNGram.checkLocal c4745M c4745S 1) c4745tr.values = true := by
  decide +kernel
theorem c4745t_closed : every (GhostNGram.checkLocal c4745M c4745S 1) c4745t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c4745tl c4745tr (by decide +kernel) c4745tl_closed c4745tr_closed
noncomputable def c4745 : VerifiedNonhalting4 := ⟨c4745M,
  GhostNGram.check_neverHalts c4745M c4745S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4745t_closed)⟩
noncomputable def c4746M : Machine 4 := unpackMachine4 23077917377
noncomputable def c4746tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf1f033cccff303f000c3c30f3c3ff0
noncomputable def c4746tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffccfe3ff8c3e33f4ffd0fc8f3e
noncomputable def c4746t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c4746tl c4746tr
noncomputable def c4746S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4746t⟩
theorem c4746tl_closed : every (GhostNGram.checkLocal c4746M c4746S 1) c4746tl.values = true := by
  decide +kernel
theorem c4746tr_closed : every (GhostNGram.checkLocal c4746M c4746S 1) c4746tr.values = true := by
  decide +kernel
theorem c4746t_closed : every (GhostNGram.checkLocal c4746M c4746S 1) c4746t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c4746tl c4746tr (by decide +kernel) c4746tl_closed c4746tr_closed
noncomputable def c4746 : VerifiedNonhalting4 := ⟨c4746M,
  GhostNGram.check_neverHalts c4746M c4746S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4746t_closed)⟩
noncomputable def c4747M : Machine 4 := unpackMachine4 23077917397
noncomputable def c4747tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3fcc03c7f0cf030f0cf3303f0ffc3f3000c3c30f3c0c0c
noncomputable def c4747tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf3f0ffc03f33f8ffe30fcc3e3cf80f233f4ffd0fc80fe
noncomputable def c4747t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c4747tl c4747tr
noncomputable def c4747S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4747t⟩
theorem c4747tl_closed : every (GhostNGram.checkLocal c4747M c4747S 1) c4747tl.values = true := by
  decide +kernel
theorem c4747tr_closed : every (GhostNGram.checkLocal c4747M c4747S 1) c4747tr.values = true := by
  decide +kernel
theorem c4747t_closed : every (GhostNGram.checkLocal c4747M c4747S 1) c4747t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c4747tl c4747tr (by decide +kernel) c4747tl_closed c4747tr_closed
noncomputable def c4747 : VerifiedNonhalting4 := ⟨c4747M,
  GhostNGram.check_neverHalts c4747M c4747S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4747t_closed)⟩
noncomputable def c4748M : Machine 4 := unpackMachine4 23077917437
noncomputable def c4748tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc4ffcfff00f1f0f0cfc00c3c300fc3cfc
noncomputable def c4748tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffffe0ffcfff33f83fef3f43f230f8ffe
noncomputable def c4748t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c4748tl c4748tr
noncomputable def c4748S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c4748t⟩
theorem c4748tl_closed : every (GhostNGram.checkLocal c4748M c4748S 1) c4748tl.values = true := by
  decide +kernel
theorem c4748tr_closed : every (GhostNGram.checkLocal c4748M c4748S 1) c4748tr.values = true := by
  decide +kernel
theorem c4748t_closed : every (GhostNGram.checkLocal c4748M c4748S 1) c4748t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c4748tl c4748tr (by decide +kernel) c4748tl_closed c4748tr_closed
noncomputable def c4748 : VerifiedNonhalting4 := ⟨c4748M,
  GhostNGram.check_neverHalts c4748M c4748S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4748t_closed)⟩
noncomputable def c4749M : Machine 4 := unpackMachine4 23077917457
noncomputable def c4749tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c3d33f40f1fff3c310fc4cfcf3f03f000c3c30f0f0ffc
noncomputable def c4749tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfffffffcfffff8cff0ffccfe0ff83f2fff7c3230f8ffe
noncomputable def c4749t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c4749tl c4749tr
noncomputable def c4749S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c4749t⟩
theorem c4749tl_closed : every (GhostNGram.checkLocal c4749M c4749S 1) c4749tl.values = true := by
  decide +kernel
theorem c4749tr_closed : every (GhostNGram.checkLocal c4749M c4749S 1) c4749tr.values = true := by
  decide +kernel
theorem c4749t_closed : every (GhostNGram.checkLocal c4749M c4749S 1) c4749t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c4749tl c4749tr (by decide +kernel) c4749tl_closed c4749tr_closed
noncomputable def c4749 : VerifiedNonhalting4 := ⟨c4749M,
  GhostNGram.check_neverHalts c4749M c4749S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4749t_closed)⟩
noncomputable def c4750M : Machine 4 := unpackMachine4 23077917477
noncomputable def c4750tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33f7cfdfff00f10fc4cfcf3f03f000c3c30f0f0ffc
noncomputable def c4750tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffcffefff83ff33fbcfe0fc8c3ef0f83fe
noncomputable def c4750t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c4750tl c4750tr
noncomputable def c4750S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c4750t⟩
theorem c4750tl_closed : every (GhostNGram.checkLocal c4750M c4750S 1) c4750tl.values = true := by
  decide +kernel
theorem c4750tr_closed : every (GhostNGram.checkLocal c4750M c4750S 1) c4750tr.values = true := by
  decide +kernel
theorem c4750t_closed : every (GhostNGram.checkLocal c4750M c4750S 1) c4750t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c4750tl c4750tr (by decide +kernel) c4750tl_closed c4750tr_closed
noncomputable def c4750 : VerifiedNonhalting4 := ⟨c4750M,
  GhostNGram.check_neverHalts c4750M c4750S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4750t_closed)⟩
noncomputable def c4751M : Machine 4 := unpackMachine4 23077917537
noncomputable def c4751tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ff3cfc0ff3c3c00c3c300fc0cfc
noncomputable def c4751tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffccfe3ff83f203c43f133f4c3e
noncomputable def c4751t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c4751tl c4751tr
noncomputable def c4751S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4751t⟩
theorem c4751tl_closed : every (GhostNGram.checkLocal c4751M c4751S 1) c4751tl.values = true := by
  decide +kernel
theorem c4751tr_closed : every (GhostNGram.checkLocal c4751M c4751S 1) c4751tr.values = true := by
  decide +kernel
theorem c4751t_closed : every (GhostNGram.checkLocal c4751M c4751S 1) c4751t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c4751tl c4751tr (by decide +kernel) c4751tl_closed c4751tr_closed
noncomputable def c4751 : VerifiedNonhalting4 := ⟨c4751M,
  GhostNGram.check_neverHalts c4751M c4751S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4751t_closed)⟩
noncomputable def c4752M : Machine 4 := unpackMachine4 23077917557
noncomputable def c4752t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff33f8ffe0fc8cfd3ff4c3e03c7cfcfff03f000c3c30f0f03f1
noncomputable def c4752S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4752t⟩
theorem c4752t_closed : every (GhostNGram.checkLocal c4752M c4752S 1) c4752t.values = true := by
  decide +kernel
noncomputable def c4752 : VerifiedNonhalting4 := ⟨c4752M,
  GhostNGram.check_neverHalts c4752M c4752S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4752t_closed)⟩
noncomputable def c4753M : Machine 4 := unpackMachine4 23077917577
noncomputable def c4753t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ff83ff30f8cfd0fc8cfe03c7cfcfff03f000c3c30f0f03f1
noncomputable def c4753S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4753t⟩
theorem c4753t_closed : every (GhostNGram.checkLocal c4753M c4753S 1) c4753t.values = true := by
  decide +kernel
noncomputable def c4753 : VerifiedNonhalting4 := ⟨c4753M,
  GhostNGram.check_neverHalts c4753M c4753S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4753t_closed)⟩
noncomputable def c4754M : Machine 4 := unpackMachine4 23077917597
noncomputable def c4754tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf1f3f0ffcfff3c3c00c3c300fc0cfc
noncomputable def c4754tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfff3ff8cff0ffccfe33f43f230f83fe
noncomputable def c4754t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c4754tl c4754tr
noncomputable def c4754S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4754t⟩
theorem c4754tl_closed : every (GhostNGram.checkLocal c4754M c4754S 1) c4754tl.values = true := by
  decide +kernel
theorem c4754tr_closed : every (GhostNGram.checkLocal c4754M c4754S 1) c4754tr.values = true := by
  decide +kernel
theorem c4754t_closed : every (GhostNGram.checkLocal c4754M c4754S 1) c4754t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c4754tl c4754tr (by decide +kernel) c4754tl_closed c4754tr_closed
noncomputable def c4754 : VerifiedNonhalting4 := ⟨c4754M,
  GhostNGram.check_neverHalts c4754M c4754S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4754t_closed)⟩
noncomputable def c4755M : Machine 4 := unpackMachine4 23078077237
noncomputable def c4755tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x2b8900036a1000a000eeb400000032812d70000e571b5c000395c0001789ca06b89000040c016a01df110055800018000000000603124000018093560000602ada8077c44
noncomputable def c4755tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x1de25eb8900778b76d5a3bc6af8b5c0ef17ca6d703bc5f2b126800058e000a3bc6a780000ef1382016b78bdb86adade2f6e1000a0001638b568ef1abe
noncomputable def c4755t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3377589140397) c4755tl c4755tr
noncomputable def c4755S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0xee3bc40018000), (unpackWindows 10 3 5 0x1b5c16b8ab6a02d6b8936ad2d5b89340028000), c4755t⟩
theorem c4755tl_closed : every (GhostNGram.checkLocal c4755M c4755S 2) c4755tl.values = true := by
  decide +kernel
theorem c4755tr_closed : every (GhostNGram.checkLocal c4755M c4755S 2) c4755tr.values = true := by
  decide +kernel
theorem c4755t_closed : every (GhostNGram.checkLocal c4755M c4755S 2) c4755t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3377589140397) c4755tl c4755tr (by decide +kernel) c4755tl_closed c4755tr_closed
noncomputable def c4755 : VerifiedNonhalting4 := ⟨c4755M,
  GhostNGram.check_neverHalts c4755M c4755S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4755t_closed)⟩
noncomputable def c4756M : Machine 4 := unpackMachine4 23078077277
noncomputable def c4756tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x2f8880076a1000a000eab400055e7281be2e01d70f000000032819e22001da86f88800040c016601d70f22d980001800000000060005580001809e22000103278b8075c3c
noncomputable def c4756tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x9e2201d5edef8880757b72cf0000e35b17c00038d6000001d5e5c0028eaf99e2cf03abef18002800058ec4500000e080000eaf382c45a000267b17c0eafbc6
noncomputable def c4756t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3373294172877) c4756tl c4756tr
noncomputable def c4756S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0xea3abc0018000), (unpackWindows 10 3 5 0x317c1678be2f3c5c059df119e2388b40028000), c4756t⟩
theorem c4756tl_closed : every (GhostNGram.checkLocal c4756M c4756S 2) c4756tl.values = true := by
  decide +kernel
theorem c4756tr_closed : every (GhostNGram.checkLocal c4756M c4756S 2) c4756tr.values = true := by
  decide +kernel
theorem c4756t_closed : every (GhostNGram.checkLocal c4756M c4756S 2) c4756t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3373294172877) c4756tl c4756tr (by decide +kernel) c4756tl_closed c4756tr_closed
noncomputable def c4756 : VerifiedNonhalting4 := ⟨c4756M,
  GhostNGram.check_neverHalts c4756M c4756S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4756t_closed)⟩
noncomputable def c4757M : Machine 4 := unpackMachine4 23078077297
noncomputable def c4757tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3ffd3c3c80ff10c3f433fd3cf30ffcc000c0f0303c33000f1
noncomputable def c4757tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xffff3fffc0ff00fffc3ff0cff83ffe03fc8fff20c0fbc03f
noncomputable def c4757t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62450) c4757tl c4757tr
noncomputable def c4757S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c4757t⟩
theorem c4757tl_closed : every (GhostNGram.checkLocal c4757M c4757S 2) c4757tl.values = true := by
  decide +kernel
theorem c4757tr_closed : every (GhostNGram.checkLocal c4757M c4757S 2) c4757tr.values = true := by
  decide +kernel
theorem c4757t_closed : every (GhostNGram.checkLocal c4757M c4757S 2) c4757t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62450) c4757tl c4757tr (by decide +kernel) c4757tl_closed c4757tr_closed
noncomputable def c4757 : VerifiedNonhalting4 := ⟨c4757M,
  GhostNGram.check_neverHalts c4757M c4757S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4757t_closed)⟩
noncomputable def c4758M : Machine 4 := unpackMachine4 23078077337
noncomputable def c4758tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f0cf330c0cf030f0cf3c3ff000c3c30fcc000c
noncomputable def c4758tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffcf3e33f8ffe3ff43f203c43f133f4c3e
noncomputable def c4758t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16332) c4758tl c4758tr
noncomputable def c4758S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4758t⟩
theorem c4758tl_closed : every (GhostNGram.checkLocal c4758M c4758S 1) c4758tl.values = true := by
  decide +kernel
theorem c4758tr_closed : every (GhostNGram.checkLocal c4758M c4758S 1) c4758tr.values = true := by
  decide +kernel
theorem c4758t_closed : every (GhostNGram.checkLocal c4758M c4758S 1) c4758t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16332) c4758tl c4758tr (by decide +kernel) c4758tl_closed c4758tr_closed
noncomputable def c4758 : VerifiedNonhalting4 := ⟨c4758M,
  GhostNGram.check_neverHalts c4758M c4758S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4758t_closed)⟩
noncomputable def c4759M : Machine 4 := unpackMachine4 23078077357
noncomputable def c4759tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf10fc7f0cf333fccf3c3ff000c3c30fcc3c0c
noncomputable def c4759tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffccfe3ff80ff0fc8c3e3cf4cfd3ff4f3e
noncomputable def c4759t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c4759tl c4759tr
noncomputable def c4759S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4759t⟩
theorem c4759tl_closed : every (GhostNGram.checkLocal c4759M c4759S 1) c4759tl.values = true := by
  decide +kernel
theorem c4759tr_closed : every (GhostNGram.checkLocal c4759M c4759S 1) c4759tr.values = true := by
  decide +kernel
theorem c4759t_closed : every (GhostNGram.checkLocal c4759M c4759S 1) c4759t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c4759tl c4759tr (by decide +kernel) c4759tl_closed c4759tr_closed
noncomputable def c4759 : VerifiedNonhalting4 := ⟨c4759M,
  GhostNGram.check_neverHalts c4759M c4759S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4759t_closed)⟩
noncomputable def c4760M : Machine 4 := unpackMachine4 23078077377
noncomputable def c4760tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c7cccff33ff000c3c30f3c3c0c
noncomputable def c4760tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffccfe3ff8c3e33f4ffd0fc8f3e
noncomputable def c4760t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c4760tl c4760tr
noncomputable def c4760S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4760t⟩
theorem c4760tl_closed : every (GhostNGram.checkLocal c4760M c4760S 1) c4760tl.values = true := by
  decide +kernel
theorem c4760tr_closed : every (GhostNGram.checkLocal c4760M c4760S 1) c4760tr.values = true := by
  decide +kernel
theorem c4760t_closed : every (GhostNGram.checkLocal c4760M c4760S 1) c4760t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c4760tl c4760tr (by decide +kernel) c4760tl_closed c4760tr_closed
noncomputable def c4760 : VerifiedNonhalting4 := ⟨c4760M,
  GhostNGram.check_neverHalts c4760M c4760S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4760t_closed)⟩
noncomputable def c4761M : Machine 4 := unpackMachine4 23078077397
noncomputable def c4761tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf10fc7ccc3c33f0cff33ff03033f3000c3c30f3c3c0c
noncomputable def c4761tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cfc3ff3ff803f30fcf3e03f83f23ff40f230f8cfe
noncomputable def c4761t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c4761tl c4761tr
noncomputable def c4761S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4761t⟩
theorem c4761tl_closed : every (GhostNGram.checkLocal c4761M c4761S 1) c4761tl.values = true := by
  decide +kernel
theorem c4761tr_closed : every (GhostNGram.checkLocal c4761M c4761S 1) c4761tr.values = true := by
  decide +kernel
theorem c4761t_closed : every (GhostNGram.checkLocal c4761M c4761S 1) c4761t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c4761tl c4761tr (by decide +kernel) c4761tl_closed c4761tr_closed
noncomputable def c4761 : VerifiedNonhalting4 := ⟨c4761M,
  GhostNGram.check_neverHalts c4761M c4761S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4761t_closed)⟩
noncomputable def c4762M : Machine 4 := unpackMachine4 23078077437
noncomputable def c4762tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f7ffc03c43f133f3cfc00c3c30f0f0ffc
noncomputable def c4762tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffffff83ff3ffc3fe0fc8c3e33f8ffe
noncomputable def c4762t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c4762tl c4762tr
noncomputable def c4762S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c4762t⟩
theorem c4762tl_closed : every (GhostNGram.checkLocal c4762M c4762S 1) c4762tl.values = true := by
  decide +kernel
theorem c4762tr_closed : every (GhostNGram.checkLocal c4762M c4762S 1) c4762tr.values = true := by
  decide +kernel
theorem c4762t_closed : every (GhostNGram.checkLocal c4762M c4762S 1) c4762t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c4762tl c4762tr (by decide +kernel) c4762tl_closed c4762tr_closed
noncomputable def c4762 : VerifiedNonhalting4 := ⟨c4762M,
  GhostNGram.check_neverHalts c4762M c4762S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4762t_closed)⟩
noncomputable def c4763M : Machine 4 := unpackMachine4 23078077457
noncomputable def c4763tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfdf3f43f1f0c40f1f0f7cfc3ff3c3c00c3c3033f3ffc
noncomputable def c4763tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ffffff33ffcff0ffc3fe3ff8c3ef0c83f233fbffe
noncomputable def c4763t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c4763tl c4763tr
noncomputable def c4763S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c4763t⟩
theorem c4763tl_closed : every (GhostNGram.checkLocal c4763M c4763S 1) c4763tl.values = true := by
  decide +kernel
theorem c4763tr_closed : every (GhostNGram.checkLocal c4763M c4763S 1) c4763tr.values = true := by
  decide +kernel
theorem c4763t_closed : every (GhostNGram.checkLocal c4763M c4763S 1) c4763t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c4763tl c4763tr (by decide +kernel) c4763tl_closed c4763tr_closed
noncomputable def c4763 : VerifiedNonhalting4 := ⟨c4763M,
  GhostNGram.check_neverHalts c4763M c4763S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4763t_closed)⟩
noncomputable def c4764M : Machine 4 := unpackMachine4 23078077477
noncomputable def c4764tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfdf3f7ffc03c43f133f3cfc00c3c30f0f0ffc
noncomputable def c4764tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffcffefff83ff33fbcfe0fc8c3ef0f83fe
noncomputable def c4764t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c4764tl c4764tr
noncomputable def c4764S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c4764t⟩
theorem c4764tl_closed : every (GhostNGram.checkLocal c4764M c4764S 1) c4764tl.values = true := by
  decide +kernel
theorem c4764tr_closed : every (GhostNGram.checkLocal c4764M c4764S 1) c4764tr.values = true := by
  decide +kernel
theorem c4764t_closed : every (GhostNGram.checkLocal c4764M c4764S 1) c4764t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c4764tl c4764tr (by decide +kernel) c4764tl_closed c4764tr_closed
noncomputable def c4764 : VerifiedNonhalting4 := ⟨c4764M,
  GhostNGram.check_neverHalts c4764M c4764S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4764t_closed)⟩
noncomputable def c4765M : Machine 4 := unpackMachine4 23078077537
noncomputable def c4765tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ff3cfc0ff3c3c00c3c300fc0cfc
noncomputable def c4765tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffccfe3ff83f203c43f133f4c3e
noncomputable def c4765t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c4765tl c4765tr
noncomputable def c4765S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4765t⟩
theorem c4765tl_closed : every (GhostNGram.checkLocal c4765M c4765S 1) c4765tl.values = true := by
  decide +kernel
theorem c4765tr_closed : every (GhostNGram.checkLocal c4765M c4765S 1) c4765tr.values = true := by
  decide +kernel
theorem c4765t_closed : every (GhostNGram.checkLocal c4765M c4765S 1) c4765t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c4765tl c4765tr (by decide +kernel) c4765tl_closed c4765tr_closed
noncomputable def c4765 : VerifiedNonhalting4 := ⟨c4765M,
  GhostNGram.check_neverHalts c4765M c4765S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4765t_closed)⟩
noncomputable def c4766M : Machine 4 := unpackMachine4 23078077557
noncomputable def c4766t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ff83ff30f8ffd0fc8cfe0fc7ffc03c7c3c00c3c30f3f0cfd
noncomputable def c4766S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4766t⟩
theorem c4766t_closed : every (GhostNGram.checkLocal c4766M c4766S 1) c4766t.values = true := by
  decide +kernel
noncomputable def c4766 : VerifiedNonhalting4 := ⟨c4766M,
  GhostNGram.check_neverHalts c4766M c4766S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4766t_closed)⟩
noncomputable def c4767M : Machine 4 := unpackMachine4 23078077577
noncomputable def c4767t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffe0ffcc3e33f43f233fbffc03c7c3c00c3c30f3f03f1
noncomputable def c4767S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4767t⟩
theorem c4767t_closed : every (GhostNGram.checkLocal c4767M c4767S 1) c4767t.values = true := by
  decide +kernel
noncomputable def c4767 : VerifiedNonhalting4 := ⟨c4767M,
  GhostNGram.check_neverHalts c4767M c4767S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4767t_closed)⟩
noncomputable def c4768M : Machine 4 := unpackMachine4 23078077597
noncomputable def c4768tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f13ff3ffc03c4cfc00c3c30f0f3cfc
noncomputable def c4768tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffccff0ffc3fe0fc8c3e33f8ffe
noncomputable def c4768t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c4768tl c4768tr
noncomputable def c4768S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4768t⟩
theorem c4768tl_closed : every (GhostNGram.checkLocal c4768M c4768S 1) c4768tl.values = true := by
  decide +kernel
theorem c4768tr_closed : every (GhostNGram.checkLocal c4768M c4768S 1) c4768tr.values = true := by
  decide +kernel
theorem c4768t_closed : every (GhostNGram.checkLocal c4768M c4768S 1) c4768t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c4768tl c4768tr (by decide +kernel) c4768tl_closed c4768tr_closed
noncomputable def c4768 : VerifiedNonhalting4 := ⟨c4768M,
  GhostNGram.check_neverHalts c4768M c4768S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4768t_closed)⟩
noncomputable def c4769M : Machine 4 := unpackMachine4 23078237217
noncomputable def c4769t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3ff0fc8c3e03c4030f0c0cfd
noncomputable def c4769S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4769t⟩
theorem c4769t_closed : every (GhostNGram.checkLocal c4769M c4769S 1) c4769t.values = true := by
  decide +kernel
noncomputable def c4769 : VerifiedNonhalting4 := ⟨c4769M,
  GhostNGram.check_neverHalts c4769M c4769S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4769t_closed)⟩
noncomputable def c4770M : Machine 4 := unpackMachine4 23206397217
noncomputable def c4770t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffc3f230f83c303f4cfd00c3c3003c43fd
noncomputable def c4770S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4770t⟩
theorem c4770t_closed : every (GhostNGram.checkLocal c4770M c4770S 1) c4770t.values = true := by
  decide +kernel
noncomputable def c4770 : VerifiedNonhalting4 := ⟨c4770M,
  GhostNGram.check_neverHalts c4770M c4770S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4770t_closed)⟩
noncomputable def c4771M : Machine 4 := unpackMachine4 23334397217
noncomputable def c4771t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff30f83c303fccfd00c3c3003c43f2
noncomputable def c4771S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4771t⟩
theorem c4771t_closed : every (GhostNGram.checkLocal c4771M c4771S 1) c4771t.values = true := by
  decide +kernel
noncomputable def c4771 : VerifiedNonhalting4 := ⟨c4771M,
  GhostNGram.check_neverHalts c4771M c4771S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4771t_closed)⟩
noncomputable def c4772M : Machine 4 := unpackMachine4 23462397217
noncomputable def c4772t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0c3ff30f8ffd0fc8f3e03c7cf0ffc033000c3c30fcc0cfd
noncomputable def c4772S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4772t⟩
theorem c4772t_closed : every (GhostNGram.checkLocal c4772M c4772S 1) c4772t.values = true := by
  decide +kernel
noncomputable def c4772 : VerifiedNonhalting4 := ⟨c4772M,
  GhostNGram.check_neverHalts c4772M c4772S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4772t_closed)⟩
noncomputable def c4773M : Machine 4 := unpackMachine4 23526397217
noncomputable def c4773t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c30ffc3f23fc8c3e03c4cfd00c3c300cc4cf2
noncomputable def c4773S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4773t⟩
theorem c4773t_closed : every (GhostNGram.checkLocal c4773M c4773S 1) c4773t.values = true := by
  decide +kernel
noncomputable def c4773 : VerifiedNonhalting4 := ⟨c4773M,
  GhostNGram.check_neverHalts c4773M c4773S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4773t_closed)⟩
noncomputable def c4774M : Machine 4 := unpackMachine4 23590397217
noncomputable def c4774t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff030c3c330f83320fc8f3e33f7ff003c7f3000c3c30f3c0ffd
noncomputable def c4774S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4774t⟩
theorem c4774t_closed : every (GhostNGram.checkLocal c4774M c4774S 1) c4774t.values = true := by
  decide +kernel
noncomputable def c4774 : VerifiedNonhalting4 := ⟨c4774M,
  GhostNGram.check_neverHalts c4774M c4774S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4774t_closed)⟩
noncomputable def c4775M : Machine 4 := unpackMachine4 23654397217
noncomputable def c4775t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff0c0c3c33cf83f230f800333f7ff003c7f3000c3c30f3c0ffd
noncomputable def c4775S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4775t⟩
theorem c4775t_closed : every (GhostNGram.checkLocal c4775M c4775S 1) c4775t.values = true := by
  decide +kernel
noncomputable def c4775 : VerifiedNonhalting4 := ⟨c4775M,
  GhostNGram.check_neverHalts c4775M c4775S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4775t_closed)⟩
noncomputable def c4776M : Machine 4 := unpackMachine4 23846397217
noncomputable def c4776t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff0fc8c3e0fcccfd00c3c3003c4ffd
noncomputable def c4776S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4776t⟩
theorem c4776t_closed : every (GhostNGram.checkLocal c4776M c4776S 1) c4776t.values = true := by
  decide +kernel
noncomputable def c4776 : VerifiedNonhalting4 := ⟨c4776M,
  GhostNGram.check_neverHalts c4776M c4776S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4776t_closed)⟩
noncomputable def c4777M : Machine 4 := unpackMachine4 24230397217
noncomputable def c4777t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcc3e0fcccfd00c3c3003c43f2
noncomputable def c4777S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4777t⟩
theorem c4777t_closed : every (GhostNGram.checkLocal c4777M c4777S 1) c4777t.values = true := by
  decide +kernel
noncomputable def c4777 : VerifiedNonhalting4 := ⟨c4777M,
  GhostNGram.check_neverHalts c4777M c4777S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4777t_closed)⟩
noncomputable def c4778M : Machine 4 := unpackMachine4 24294397217
noncomputable def c4778t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcc3e0fcccfd00c3c3003c43f2
noncomputable def c4778S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4778t⟩
theorem c4778t_closed : every (GhostNGram.checkLocal c4778M c4778S 1) c4778t.values = true := by
  decide +kernel
noncomputable def c4778 : VerifiedNonhalting4 := ⟨c4778M,
  GhostNGram.check_neverHalts c4778M c4778S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4778t_closed)⟩
noncomputable def c4779M : Machine 4 := unpackMachine4 24419357457
noncomputable def c4779t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fc3ff3ff4c3e0f0c0f130f40fc00c3c300ff0cfd
noncomputable def c4779S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4779t⟩
theorem c4779t_closed : every (GhostNGram.checkLocal c4779M c4779S 1) c4779t.values = true := by
  decide +kernel
noncomputable def c4779 : VerifiedNonhalting4 := ⟨c4779M,
  GhostNGram.check_neverHalts c4779M c4779S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4779t_closed)⟩
noncomputable def c4780M : Machine 4 := unpackMachine4 24547357457
noncomputable def c4780t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30ff00ffc303e00ff80fc3003c4f03d000c0f0300c3f030fd
noncomputable def c4780S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 2 3 2 0xc0), c4780t⟩
theorem c4780t_closed : every (GhostNGram.checkLocal c4780M c4780S 2) c4780t.values = true := by
  decide +kernel
noncomputable def c4780 : VerifiedNonhalting4 := ⟨c4780M,
  GhostNGram.check_neverHalts c4780M c4780S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4780t_closed)⟩
noncomputable def c4781M : Machine 4 := unpackMachine4 24547357497
noncomputable def c4781t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30ff00ffc03fe03f0cf03f003c430fd000c0f0300c3f0303e
noncomputable def c4781S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 2 3 2 0xc0), c4781t⟩
theorem c4781t_closed : every (GhostNGram.checkLocal c4781M c4781S 2) c4781t.values = true := by
  decide +kernel
noncomputable def c4781 : VerifiedNonhalting4 := ⟨c4781M,
  GhostNGram.check_neverHalts c4781M c4781S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4781t_closed)⟩
noncomputable def c4782M : Machine 4 := unpackMachine4 24739357217
noncomputable def c4782t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c30ffcc3e33f4ffd3cfbcf0ffc033000c3c30fcc00f1
noncomputable def c4782S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4782t⟩
theorem c4782t_closed : every (GhostNGram.checkLocal c4782M c4782S 1) c4782t.values = true := by
  decide +kernel
noncomputable def c4782 : VerifiedNonhalting4 := ⟨c4782M,
  GhostNGram.check_neverHalts c4782M c4782S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4782t_closed)⟩
noncomputable def c4783M : Machine 4 := unpackMachine4 24803677217
noncomputable def c4783tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x333dc3f40f1c0f433df3c3ff000c3c30fcc0331
noncomputable def c4783tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfc30ffc0c3330c3c33f08c3ecff4ffd3308f3e
noncomputable def c4783t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c4783tl c4783tr
noncomputable def c4783S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4783t⟩
theorem c4783tl_closed : every (GhostNGram.checkLocal c4783M c4783S 1) c4783tl.values = true := by
  decide +kernel
theorem c4783tr_closed : every (GhostNGram.checkLocal c4783M c4783S 1) c4783tr.values = true := by
  decide +kernel
theorem c4783t_closed : every (GhostNGram.checkLocal c4783M c4783S 1) c4783t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c4783tl c4783tr (by decide +kernel) c4783tl_closed c4783tr_closed
noncomputable def c4783 : VerifiedNonhalting4 := ⟨c4783M,
  GhostNGram.check_neverHalts c4783M c4783S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4783t_closed)⟩
noncomputable def c4784M : Machine 4 := unpackMachine4 24805277217
noncomputable def c4784t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfff33fc3ff30f8cf23fc83c3f3f7c3d33f433100c3c3003c7ffd
noncomputable def c4784S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4784t⟩
theorem c4784t_closed : every (GhostNGram.checkLocal c4784M c4784S 1) c4784t.values = true := by
  decide +kernel
noncomputable def c4784 : VerifiedNonhalting4 := ⟨c4784M,
  GhostNGram.check_neverHalts c4784M c4784S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4784t_closed)⟩
noncomputable def c4785M : Machine 4 := unpackMachine4 24868317217
noncomputable def c4785t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c30ffcc3e3ff43023cfbff003c7f3000c3c30f3c0cfd
noncomputable def c4785S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4785t⟩
theorem c4785t_closed : every (GhostNGram.checkLocal c4785M c4785S 1) c4785t.values = true := by
  decide +kernel
noncomputable def c4785 : VerifiedNonhalting4 := ⟨c4785M,
  GhostNGram.check_neverHalts c4785M c4785S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4785t_closed)⟩
noncomputable def c4786M : Machine 4 := unpackMachine4 24870077217
noncomputable def c4786t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c30ffcc3e3ff43323cfbff003c7f3000c3c30f3c0cfd
noncomputable def c4786S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4786t⟩
theorem c4786t_closed : every (GhostNGram.checkLocal c4786M c4786S 1) c4786t.values = true := by
  decide +kernel
noncomputable def c4786 : VerifiedNonhalting4 := ⟨c4786M,
  GhostNGram.check_neverHalts c4786M c4786S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4786t_closed)⟩
noncomputable def c4787M : Machine 4 := unpackMachine4 24870237217
noncomputable def c4787t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff3cf83c30fc833203c8c3e33f7ff003c7f3000c3c30f3c0ffd
noncomputable def c4787S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4787t⟩
theorem c4787t_closed : every (GhostNGram.checkLocal c4787M c4787S 1) c4787t.values = true := by
  decide +kernel
noncomputable def c4787 : VerifiedNonhalting4 := ⟨c4787M,
  GhostNGram.check_neverHalts c4787M c4787S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4787t_closed)⟩
noncomputable def c4788M : Machine 4 := unpackMachine4 25059357457
noncomputable def c4788t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xffcfff0fcfffd30f8cff33f40f1f0f4cfc00c3c303ff3cfd
noncomputable def c4788S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4788t⟩
theorem c4788t_closed : every (GhostNGram.checkLocal c4788M c4788S 1) c4788t.values = true := by
  decide +kernel
noncomputable def c4788 : VerifiedNonhalting4 := ⟨c4788M,
  GhostNGram.check_neverHalts c4788M c4788S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4788t_closed)⟩
noncomputable def c4789M : Machine 4 := unpackMachine4 25187357257
noncomputable def c4789tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x3fe0000123400000032816ce00001237ed9e6f9d5c01fe3ae75726d9e6f9d5c01ff9be75726d98eb9d5cfb66000e15007f8003854fb6600006000000000180015600006026d980001809b66000e153ed98eb9d5c
noncomputable def c4789tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x3fda01d67d8003df37fe66cda01d67d80038075fbe6cda0002698ff680009a6000f5cdff98ffd5f37ee53ff55cdfb95b3d5f37ee53ff401d7b95b368003acd3fda000eb35b3d0075ee56cf55cdfb94002800058e
noncomputable def c4789tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 671103661) c4789tll c4789tlr
noncomputable def c4789trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0xfb677cdf2dc07fd737cb79b677cdf2de6d9d737cb7fb6601d72dc07f8075cb7fb675cdf2dc0005f37c9f000001d5e5c0005737c9f00003abce0cff6d7379f66cdb7cde7d8ff6df379f600019be4e0e6d98075cb7
noncomputable def c4789trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x3e6f9bff01ff9bf5bac0038eb9bff9b679bf5bafed98ebd6eb01fe3af5bafed9e6fd6eb3fdb9be6f3cff68eb9bcf6cdb9be6f3c07f80096c39b660025b0fed980096c36cda3ae6f3e6d98ebd6eb
noncomputable def c4789tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 34325363895) c4789trl c4789trr
noncomputable def c4789t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1870147058166) c4789tl c4789tr
noncomputable def c4789S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x19be475cdf37ae6e01d40018000), (unpackWindows 8 3 5 0x1fff6ce6d99fed6cda001c0028000), c4789t⟩
theorem c4789tll_closed : every (GhostNGram.checkLocal c4789M c4789S 2) c4789tll.values = true := by
  decide +kernel
theorem c4789tlr_closed : every (GhostNGram.checkLocal c4789M c4789S 2) c4789tlr.values = true := by
  decide +kernel
theorem c4789tl_closed : every (GhostNGram.checkLocal c4789M c4789S 2) c4789tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 671103661) c4789tll c4789tlr (by decide +kernel) c4789tll_closed c4789tlr_closed
theorem c4789trl_closed : every (GhostNGram.checkLocal c4789M c4789S 2) c4789trl.values = true := by
  decide +kernel
theorem c4789trr_closed : every (GhostNGram.checkLocal c4789M c4789S 2) c4789trr.values = true := by
  decide +kernel
theorem c4789tr_closed : every (GhostNGram.checkLocal c4789M c4789S 2) c4789tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 34325363895) c4789trl c4789trr (by decide +kernel) c4789trl_closed c4789trr_closed
theorem c4789t_closed : every (GhostNGram.checkLocal c4789M c4789S 2) c4789t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1870147058166) c4789tl c4789tr (by decide +kernel) c4789tl_closed c4789tr_closed
noncomputable def c4789 : VerifiedNonhalting4 := ⟨c4789M,
  GhostNGram.check_neverHalts c4789M c4789S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4789t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part175

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part175
noncomputable def c4790M : Machine 4 := unpackMachine4 25187357297
noncomputable def c4790tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x6eda000e7b4002800048e000a000e6976dddeb7c540000000ca04fb680039eddb7639df1536dd800384c01f639df1536dd800018000000000600054800018001f6000e13007ddeb7c54
noncomputable def c4790tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x5eb73833ee0000163dbb6d6f5df66edb3bd77d8fb6d6f5df6000039bce0cfb68073df66eda01cf7d8003cef5dde6eda00036b80038073dbe000f5bd7778fb6cef5df6
noncomputable def c4790tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1079781625262) c4790tll c4790tlr
noncomputable def c4790trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0xfbc0073edf6ef001cfb7c07d800b6c301f75bd6edf6ddd6f5bb7db76002db0f6dd8073bb701f73bd6edc00056f5b9f000001cde5c0004ef5b9f01f601ceedf6ddcef5bb7
noncomputable def c4790trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0xfb6deb7aef6edb7adebbdbb68e77aef000e39debbcfb68e77aef000f7adebbf6dd8e7d6e301f77af5b8dbbc56f5edf6ef13bd7b7cfbc56f5edf01f639f5b8f6dddebd6e3
noncomputable def c4790tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1081340813023) c4790trl c4790trr
noncomputable def c4790t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1904817997199) c4790tl c4790tr
noncomputable def c4790S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x17adc73bd6f59dea01cc0018000), (unpackWindows 7 3 5 0x1b6ec07db76d3eda001c0028000), c4790t⟩
theorem c4790tll_closed : every (GhostNGram.checkLocal c4790M c4790S 2) c4790tll.values = true := by
  decide +kernel
theorem c4790tlr_closed : every (GhostNGram.checkLocal c4790M c4790S 2) c4790tlr.values = true := by
  decide +kernel
theorem c4790tl_closed : every (GhostNGram.checkLocal c4790M c4790S 2) c4790tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1079781625262) c4790tll c4790tlr (by decide +kernel) c4790tll_closed c4790tlr_closed
theorem c4790trl_closed : every (GhostNGram.checkLocal c4790M c4790S 2) c4790trl.values = true := by
  decide +kernel
theorem c4790trr_closed : every (GhostNGram.checkLocal c4790M c4790S 2) c4790trr.values = true := by
  decide +kernel
theorem c4790tr_closed : every (GhostNGram.checkLocal c4790M c4790S 2) c4790tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1081340813023) c4790trl c4790trr (by decide +kernel) c4790trl_closed c4790trr_closed
theorem c4790t_closed : every (GhostNGram.checkLocal c4790M c4790S 2) c4790t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1904817997199) c4790tl c4790tr (by decide +kernel) c4790tl_closed c4790tr_closed
noncomputable def c4790 : VerifiedNonhalting4 := ⟨c4790M,
  GhostNGram.check_neverHalts c4790M c4790S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4790t_closed)⟩
noncomputable def c4791M : Machine 4 := unpackMachine4 25187357457
noncomputable def c4791tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f3fdffff7f03d0c3f7f0fd3cff0fffc000c0f0303c3f000f1
noncomputable def c4791tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3fffcf3ff03ffc3fff3c3fc03ff0cff83ffe03fcc33ff
noncomputable def c4791t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12350) c4791tl c4791tr
noncomputable def c4791S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c4791t⟩
theorem c4791tl_closed : every (GhostNGram.checkLocal c4791M c4791S 2) c4791tl.values = true := by
  decide +kernel
theorem c4791tr_closed : every (GhostNGram.checkLocal c4791M c4791S 2) c4791tr.values = true := by
  decide +kernel
theorem c4791t_closed : every (GhostNGram.checkLocal c4791M c4791S 2) c4791t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12350) c4791tl c4791tr (by decide +kernel) c4791tl_closed c4791tr_closed
noncomputable def c4791 : VerifiedNonhalting4 := ⟨c4791M,
  GhostNGram.check_neverHalts c4791M c4791S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4791t_closed)⟩
noncomputable def c4792M : Machine 4 := unpackMachine4 25187357477
noncomputable def c4792tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xca0737c8e2bbcc01f2b9aef3337cae6bbcc01f2000df1337c80037c4000000006000548000180cbd2000060007c8e2bbcc
noncomputable def c4792tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x3e6f35cf2baf9b8071cae3e6f15cf2baf9bc573cae3e5e000123af97800048e3e5e000e296f9780038a5000a0001238f9b8071cae
noncomputable def c4792tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 671103141) c4792tll c4792tlr
noncomputable def c4792trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xcdf201c56fc0004573a9f000135cea7c07c80715bf000038b4e0c0002e75383000e01c72d8003c573cd6000f35cf3580000071697
noncomputable def c4792trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2f9bae6b9e7be6e38ae79c003ae6b9e73e6eb9ae79c0038e2b9e7cdf315cd77c07ccd735dfcdf335cd77cf9b8e2b9e7
noncomputable def c4792tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 33493038559) c4792trl c4792trr
noncomputable def c4792t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3271638334638) c4792tl c4792tr
noncomputable def c4792S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x135ce2b980715cd638ac0018000), (unpackWindows 9 3 5 0x66f901f37cdcf9bdf2f3e5e001c0028000), c4792t⟩
theorem c4792tll_closed : every (GhostNGram.checkLocal c4792M c4792S 2) c4792tll.values = true := by
  decide +kernel
theorem c4792tlr_closed : every (GhostNGram.checkLocal c4792M c4792S 2) c4792tlr.values = true := by
  decide +kernel
theorem c4792tl_closed : every (GhostNGram.checkLocal c4792M c4792S 2) c4792tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 671103141) c4792tll c4792tlr (by decide +kernel) c4792tll_closed c4792tlr_closed
theorem c4792trl_closed : every (GhostNGram.checkLocal c4792M c4792S 2) c4792trl.values = true := by
  decide +kernel
theorem c4792trr_closed : every (GhostNGram.checkLocal c4792M c4792S 2) c4792trr.values = true := by
  decide +kernel
theorem c4792tr_closed : every (GhostNGram.checkLocal c4792M c4792S 2) c4792tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 33493038559) c4792trl c4792trr (by decide +kernel) c4792trl_closed c4792trr_closed
theorem c4792t_closed : every (GhostNGram.checkLocal c4792M c4792S 2) c4792t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3271638334638) c4792tl c4792tr (by decide +kernel) c4792tl_closed c4792tr_closed
noncomputable def c4792 : VerifiedNonhalting4 := ⟨c4792M,
  GhostNGram.check_neverHalts c4792M c4792S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4792t_closed)⟩
noncomputable def c4793M : Machine 4 := unpackMachine4 25187357497
noncomputable def c4793tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3ffe03fcc30fd0c0f833fe3cff0fffc000c0f0303c3f000f1
noncomputable def c4793tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xffffc0fff0fffcffff0cffcf3ff3c3fff0ff00ffff3ff
noncomputable def c4793t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258111) c4793tl c4793tr
noncomputable def c4793S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c4793t⟩
theorem c4793tl_closed : every (GhostNGram.checkLocal c4793M c4793S 2) c4793tl.values = true := by
  decide +kernel
theorem c4793tr_closed : every (GhostNGram.checkLocal c4793M c4793S 2) c4793tr.values = true := by
  decide +kernel
theorem c4793t_closed : every (GhostNGram.checkLocal c4793M c4793S 2) c4793t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258111) c4793tl c4793tr (by decide +kernel) c4793tl_closed c4793tr_closed
noncomputable def c4793 : VerifiedNonhalting4 := ⟨c4793M,
  GhostNGram.check_neverHalts c4793M c4793S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4793t_closed)⟩
noncomputable def c4794M : Machine 4 := unpackMachine4 25379357257
noncomputable def c4794tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x30fd303f7c0fd03fc4ffcc003c7c03d03f3033cc3cf300ff0000c0f0303c3303fcc
noncomputable def c4794tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3ff0ffccfff33cfccf0f30cfcc0ff30cffbcffd0c0f80ffd30ff7c3fd33ff43ffe
noncomputable def c4794t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1021) c4794tl c4794tr
noncomputable def c4794S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c4794t⟩
theorem c4794tl_closed : every (GhostNGram.checkLocal c4794M c4794S 2) c4794tl.values = true := by
  decide +kernel
theorem c4794tr_closed : every (GhostNGram.checkLocal c4794M c4794S 2) c4794tr.values = true := by
  decide +kernel
theorem c4794t_closed : every (GhostNGram.checkLocal c4794M c4794S 2) c4794t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1021) c4794tl c4794tr (by decide +kernel) c4794tl_closed c4794tr_closed
noncomputable def c4794 : VerifiedNonhalting4 := ⟨c4794M,
  GhostNGram.check_neverHalts c4794M c4794S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4794t_closed)⟩
noncomputable def c4795M : Machine 4 := unpackMachine4 25379357277
noncomputable def c4795tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x34e32812a6839ae1900000003281a42039ae17134c800374c842039ae1713480e6b85c842e000dd300004da7180015239b6872ee48000180000000006000548000180cb92000060290b800374c
noncomputable def c4795tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x134c80735bb842e01cd6ee90b80735bb000039b4e0d3480073bae2a6801cf2d80000073697842001ceeba997000048e000b369d238002800048e85dc000e69699700039a585dc000123a9080073bae
noncomputable def c4795t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 671103397) c4795tl c4795tr
noncomputable def c4795S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x731cdb369c0018000), (unpackWindows 12 3 5 0x4d33485e10b95344d214842108532e85dc02a40028000), c4795t⟩
theorem c4795tl_closed : every (GhostNGram.checkLocal c4795M c4795S 2) c4795tl.values = true := by
  decide +kernel
theorem c4795tr_closed : every (GhostNGram.checkLocal c4795M c4795S 2) c4795tr.values = true := by
  decide +kernel
theorem c4795t_closed : every (GhostNGram.checkLocal c4795M c4795S 2) c4795t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 671103397) c4795tl c4795tr (by decide +kernel) c4795tl_closed c4795tr_closed
noncomputable def c4795 : VerifiedNonhalting4 := ⟨c4795M,
  GhostNGram.check_neverHalts c4795M c4795S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4795t_closed)⟩
noncomputable def c4796M : Machine 4 := unpackMachine4 25379357357
noncomputable def c4796tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fcc03c7c0cfc33cccf3c03f000c3c30fcc3ff0
noncomputable def c4796tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff0ffccfe3ff83f33ff4c3e30f4f3d33f4f3e
noncomputable def c4796t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c4796tl c4796tr
noncomputable def c4796S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4796t⟩
theorem c4796tl_closed : every (GhostNGram.checkLocal c4796M c4796S 1) c4796tl.values = true := by
  decide +kernel
theorem c4796tr_closed : every (GhostNGram.checkLocal c4796M c4796S 1) c4796tr.values = true := by
  decide +kernel
theorem c4796t_closed : every (GhostNGram.checkLocal c4796M c4796S 1) c4796t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c4796tl c4796tr (by decide +kernel) c4796tl_closed c4796tr_closed
noncomputable def c4796 : VerifiedNonhalting4 := ⟨c4796M,
  GhostNGram.check_neverHalts c4796M c4796S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4796t_closed)⟩
noncomputable def c4797M : Machine 4 := unpackMachine4 25379357377
noncomputable def c4797tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf1f033cccff303f000c3c30f3c3ff0
noncomputable def c4797tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcffe0fccf3e33f4ffd30f8cfe
noncomputable def c4797t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c4797tl c4797tr
noncomputable def c4797S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4797t⟩
theorem c4797tl_closed : every (GhostNGram.checkLocal c4797M c4797S 1) c4797tl.values = true := by
  decide +kernel
theorem c4797tr_closed : every (GhostNGram.checkLocal c4797M c4797S 1) c4797tr.values = true := by
  decide +kernel
theorem c4797t_closed : every (GhostNGram.checkLocal c4797M c4797S 1) c4797t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c4797tl c4797tr (by decide +kernel) c4797tl_closed c4797tr_closed
noncomputable def c4797 : VerifiedNonhalting4 := ⟨c4797M,
  GhostNGram.check_neverHalts c4797M c4797S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4797t_closed)⟩
noncomputable def c4798M : Machine 4 := unpackMachine4 25379357457
noncomputable def c4798tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfc3f7f3fd03fc7f03d0c3f4f3fc3fff00ff0000c0f0303c3f000f1
noncomputable def c4798tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3fff3fffc33ff3cffc0fff03fccf0ff0c0f833fe0fff803ff
noncomputable def c4798t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 262141) c4798tl c4798tr
noncomputable def c4798S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c4798t⟩
theorem c4798tl_closed : every (GhostNGram.checkLocal c4798M c4798S 2) c4798tl.values = true := by
  decide +kernel
theorem c4798tr_closed : every (GhostNGram.checkLocal c4798M c4798S 2) c4798tr.values = true := by
  decide +kernel
theorem c4798t_closed : every (GhostNGram.checkLocal c4798M c4798S 2) c4798t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 262141) c4798tl c4798tr (by decide +kernel) c4798tl_closed c4798tr_closed
noncomputable def c4798 : VerifiedNonhalting4 := ⟨c4798M,
  GhostNGram.check_neverHalts c4798M c4798S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4798t_closed)⟩
noncomputable def c4799M : Machine 4 := unpackMachine4 25379357477
noncomputable def c4799tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xcdf238aef3135cae6bbcc4d72000df1337c80037c44d7238aef300004da7180015238b6a732f480001800000000060005480001800001169c600054ae6da9c
noncomputable def c4799tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xae6e01c72baf9b8071caebe5e0001238002c5a748e000b369d23af9780038a5000a000123800280038a50000000ca0400034e3281ae5e000e296b97800048e
noncomputable def c4799tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3538162203596) c4799tll c4799tlr
noncomputable def c4799trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xab9ae69d35c80715bf0000b9b4e0c0000071697000135cda5ca9ac573cb62a6b35cf2daf9bcd73caebe6f15cf2bab9bcd73cae2a6a01c72d80000e2d383
noncomputable def c4799trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xae6eb9ae79ef9bae6b9e7ae6e38ae79ef9b8e2b9e72a6ab9ae79d35ccd735dfcdf335cd77d35cc5735df015315cd75c054cd735d7cdf315cd77ca9a8e2b9e7
noncomputable def c4799tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3538113992127) c4799trl c4799trr
noncomputable def c4799t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2996752039086) c4799tl c4799tr
noncomputable def c4799S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x135ce2b980715cda38b57358e2b9b4f169c0018000), (unpackWindows 10 3 5 0x337ca6b9be6f5cdca9adf2fae5e02a40028000), c4799t⟩
theorem c4799tll_closed : every (GhostNGram.checkLocal c4799M c4799S 2) c4799tll.values = true := by
  decide +kernel
theorem c4799tlr_closed : every (GhostNGram.checkLocal c4799M c4799S 2) c4799tlr.values = true := by
  decide +kernel
theorem c4799tl_closed : every (GhostNGram.checkLocal c4799M c4799S 2) c4799tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3538162203596) c4799tll c4799tlr (by decide +kernel) c4799tll_closed c4799tlr_closed
theorem c4799trl_closed : every (GhostNGram.checkLocal c4799M c4799S 2) c4799trl.values = true := by
  decide +kernel
theorem c4799trr_closed : every (GhostNGram.checkLocal c4799M c4799S 2) c4799trr.values = true := by
  decide +kernel
theorem c4799tr_closed : every (GhostNGram.checkLocal c4799M c4799S 2) c4799tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3538113992127) c4799trl c4799trr (by decide +kernel) c4799trl_closed c4799trr_closed
theorem c4799t_closed : every (GhostNGram.checkLocal c4799M c4799S 2) c4799t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2996752039086) c4799tl c4799tr (by decide +kernel) c4799tl_closed c4799tr_closed
noncomputable def c4799 : VerifiedNonhalting4 := ⟨c4799M,
  GhostNGram.check_neverHalts c4799M c4799S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4799t_closed)⟩
noncomputable def c4800M : Machine 4 := unpackMachine4 25379357577
noncomputable def c4800t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfcc3ff33f8cfd30f8ffe03c7cfcfff03f000c3c30f0f03f1
noncomputable def c4800S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4800t⟩
theorem c4800t_closed : every (GhostNGram.checkLocal c4800M c4800S 1) c4800t.values = true := by
  decide +kernel
noncomputable def c4800 : VerifiedNonhalting4 := ⟨c4800M,
  GhostNGram.check_neverHalts c4800M c4800S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4800t_closed)⟩
noncomputable def c4801M : Machine 4 := unpackMachine4 25443357257
noncomputable def c4801tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30fdf0ff40ff1f00f7c0fd3cf30ffcc000c0f0303c33000f1
noncomputable def c4801tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3ff03ffcf3f303fccfff30cff83ffef3ff43ffd0c0f8f0f3
noncomputable def c4801t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13309) c4801tl c4801tr
noncomputable def c4801S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c4801t⟩
theorem c4801tl_closed : every (GhostNGram.checkLocal c4801M c4801S 2) c4801tl.values = true := by
  decide +kernel
theorem c4801tr_closed : every (GhostNGram.checkLocal c4801M c4801S 2) c4801tr.values = true := by
  decide +kernel
theorem c4801t_closed : every (GhostNGram.checkLocal c4801M c4801S 2) c4801t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13309) c4801tl c4801tr (by decide +kernel) c4801tl_closed c4801tr_closed
noncomputable def c4801 : VerifiedNonhalting4 := ⟨c4801M,
  GhostNGram.check_neverHalts c4801M c4801S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4801t_closed)⟩
noncomputable def c4802M : Machine 4 := unpackMachine4 25443357457
noncomputable def c4802tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f0fdfcff40ff1fc0f430fd3cff0fffc000c0f0303c3f000f1
noncomputable def c4802tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3fff3fffc33ff3cffc0fff03fccf0ff0c0f833fe0fff803ff
noncomputable def c4802t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 262141) c4802tl c4802tr
noncomputable def c4802S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c4802t⟩
theorem c4802tl_closed : every (GhostNGram.checkLocal c4802M c4802S 2) c4802tl.values = true := by
  decide +kernel
theorem c4802tr_closed : every (GhostNGram.checkLocal c4802M c4802S 2) c4802tr.values = true := by
  decide +kernel
theorem c4802t_closed : every (GhostNGram.checkLocal c4802M c4802S 2) c4802t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 262141) c4802tl c4802tr (by decide +kernel) c4802tl_closed c4802tr_closed
noncomputable def c4802 : VerifiedNonhalting4 := ⟨c4802M,
  GhostNGram.check_neverHalts c4802M c4802S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4802t_closed)⟩
noncomputable def c4803M : Machine 4 := unpackMachine4 25507677217
noncomputable def c4803t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffc3c230f83f303f4cfd00c3c3003c43fd
noncomputable def c4803S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4803t⟩
theorem c4803t_closed : every (GhostNGram.checkLocal c4803M c4803S 1) c4803t.values = true := by
  decide +kernel
noncomputable def c4803 : VerifiedNonhalting4 := ⟨c4803M,
  GhostNGram.check_neverHalts c4803M c4803S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4803t_closed)⟩
noncomputable def c4804M : Machine 4 := unpackMachine4 25507997217
noncomputable def c4804t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff30f83f303fccfd00c3c3003c43c2
noncomputable def c4804S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4804t⟩
theorem c4804t_closed : every (GhostNGram.checkLocal c4804M c4804S 1) c4804t.values = true := by
  decide +kernel
noncomputable def c4804 : VerifiedNonhalting4 := ⟨c4804M,
  GhostNGram.check_neverHalts c4804M c4804S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4804t_closed)⟩
noncomputable def c4805M : Machine 4 := unpackMachine4 25508317217
noncomputable def c4805t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfcc3ff30f8ffd0f08f3e03c7cf0ffc033000c3c30fcc0cfd
noncomputable def c4805S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4805t⟩
theorem c4805t_closed : every (GhostNGram.checkLocal c4805M c4805S 1) c4805t.values = true := by
  decide +kernel
noncomputable def c4805 : VerifiedNonhalting4 := ⟨c4805M,
  GhostNGram.check_neverHalts c4805M c4805S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4805t_closed)⟩
noncomputable def c4806M : Machine 4 := unpackMachine4 25508477217
noncomputable def c4806tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfd0cc40f10cf7cf000c3c30fcc3ff0
noncomputable def c4806tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffc0f30fccc3e33083c23f08f3e
noncomputable def c4806t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c4806tl c4806tr
noncomputable def c4806S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4806t⟩
theorem c4806tl_closed : every (GhostNGram.checkLocal c4806M c4806S 1) c4806tl.values = true := by
  decide +kernel
theorem c4806tr_closed : every (GhostNGram.checkLocal c4806M c4806S 1) c4806tr.values = true := by
  decide +kernel
theorem c4806t_closed : every (GhostNGram.checkLocal c4806M c4806S 1) c4806t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c4806tl c4806tr (by decide +kernel) c4806tl_closed c4806tr_closed
noncomputable def c4806 : VerifiedNonhalting4 := ⟨c4806M,
  GhostNGram.check_neverHalts c4806M c4806S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4806t_closed)⟩
noncomputable def c4807M : Machine 4 := unpackMachine4 25508637217
noncomputable def c4807t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff3cf83f30f080020c08c3e33f7ff003c7f3000c3c30f3c0ffd
noncomputable def c4807S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4807t⟩
theorem c4807t_closed : every (GhostNGram.checkLocal c4807M c4807S 1) c4807t.values = true := by
  decide +kernel
noncomputable def c4807 : VerifiedNonhalting4 := ⟨c4807M,
  GhostNGram.check_neverHalts c4807M c4807S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4807t_closed)⟩
noncomputable def c4808M : Machine 4 := unpackMachine4 25508797217
noncomputable def c4808t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff0ccc3f330f80c20f08f3e33f7ff003c7f3000c3c30f3c0ffd
noncomputable def c4808S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4808t⟩
theorem c4808t_closed : every (GhostNGram.checkLocal c4808M c4808S 1) c4808t.values = true := by
  decide +kernel
noncomputable def c4808 : VerifiedNonhalting4 := ⟨c4808M,
  GhostNGram.check_neverHalts c4808M c4808S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4808t_closed)⟩
noncomputable def c4809M : Machine 4 := unpackMachine4 25509277217
noncomputable def c4809t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff0fc8c3e0fcccfd00c3c3003c4ffd
noncomputable def c4809S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4809t⟩
theorem c4809t_closed : every (GhostNGram.checkLocal c4809M c4809S 1) c4809t.values = true := by
  decide +kernel
noncomputable def c4809 : VerifiedNonhalting4 := ⟨c4809M,
  GhostNGram.check_neverHalts c4809M c4809S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4809t_closed)⟩
noncomputable def c4810M : Machine 4 := unpackMachine4 25509597217
noncomputable def c4810t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ffc3f333fc3ff33f43f200c3c3003c4c3e
noncomputable def c4810S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4810t⟩
theorem c4810t_closed : every (GhostNGram.checkLocal c4810M c4810S 1) c4810t.values = true := by
  decide +kernel
noncomputable def c4810 : VerifiedNonhalting4 := ⟨c4810M,
  GhostNGram.check_neverHalts c4810M c4810S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4810t_closed)⟩
noncomputable def c4811M : Machine 4 := unpackMachine4 25510237217
noncomputable def c4811t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcc3e0fcccfd00c3c3003c43f2
noncomputable def c4811S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4811t⟩
theorem c4811t_closed : every (GhostNGram.checkLocal c4811M c4811S 1) c4811t.values = true := by
  decide +kernel
noncomputable def c4811 : VerifiedNonhalting4 := ⟨c4811M,
  GhostNGram.check_neverHalts c4811M c4811S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4811t_closed)⟩
noncomputable def c4812M : Machine 4 := unpackMachine4 25510397217
noncomputable def c4812t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcc3e0fcccfd00c3c3003c43f2
noncomputable def c4812S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4812t⟩
theorem c4812t_closed : every (GhostNGram.checkLocal c4812M c4812S 1) c4812t.values = true := by
  decide +kernel
noncomputable def c4812 : VerifiedNonhalting4 := ⟨c4812M,
  GhostNGram.check_neverHalts c4812M c4812S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4812t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part175
