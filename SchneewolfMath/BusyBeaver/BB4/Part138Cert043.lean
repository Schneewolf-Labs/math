import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part138
noncomputable def c4550M : Machine 4 := unpackMachine4 21378315557
noncomputable def c4550t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3fffff33ccff3f0fc3cd0cc8ffc00c0cfc0304333
noncomputable def c4550S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4550t⟩
theorem c4550t_closed : every (GhostNGram.checkLocal c4550M c4550S 1) c4550t.values = true := by
  decide +kernel
noncomputable def c4550 : VerifiedNonhalting4 := ⟨c4550M,
  GhostNGram.check_neverHalts c4550M c4550S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4550t_closed)⟩
noncomputable def c4551M : Machine 4 := unpackMachine4 21378331557
noncomputable def c4551t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3c3f0cc8cf3030403033f03fd
noncomputable def c4551S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c4551t⟩
theorem c4551t_closed : every (GhostNGram.checkLocal c4551M c4551S 1) c4551t.values = true := by
  decide +kernel
noncomputable def c4551 : VerifiedNonhalting4 := ⟨c4551M,
  GhostNGram.check_neverHalts c4551M c4551S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4551t_closed)⟩
noncomputable def c4552M : Machine 4 := unpackMachine4 21378355557
noncomputable def c4552t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ffff3fcffff0fccf33fcccff0ff40c10f043fc00c0cfc3ff0332
noncomputable def c4552S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4552t⟩
theorem c4552t_closed : every (GhostNGram.checkLocal c4552M c4552S 1) c4552t.values = true := by
  decide +kernel
noncomputable def c4552 : VerifiedNonhalting4 := ⟨c4552M,
  GhostNGram.check_neverHalts c4552M c4552S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4552t_closed)⟩
noncomputable def c4553M : Machine 4 := unpackMachine4 21378371557
noncomputable def c4553t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cfffffcff30cc8cf3f0fc0c10f04cfc00c03f03ff03fd
noncomputable def c4553S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4553t⟩
theorem c4553t_closed : every (GhostNGram.checkLocal c4553M c4553S 1) c4553t.values = true := by
  decide +kernel
noncomputable def c4553 : VerifiedNonhalting4 := ⟨c4553M,
  GhostNGram.check_neverHalts c4553M c4553S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4553t_closed)⟩
noncomputable def c4554M : Machine 4 := unpackMachine4 21378379557
noncomputable def c4554t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3fffff33ccff3f0fc3c10ff4ffc00c0cfc0304332
noncomputable def c4554S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4554t⟩
theorem c4554t_closed : every (GhostNGram.checkLocal c4554M c4554S 1) c4554t.values = true := by
  decide +kernel
noncomputable def c4554 : VerifiedNonhalting4 := ⟨c4554M,
  GhostNGram.check_neverHalts c4554M c4554S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4554t_closed)⟩
noncomputable def c4555M : Machine 4 := unpackMachine4 21378387557
noncomputable def c4555t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffffcff3fffc3f33ccff333fc3320f043fd3ff003033f03fc03043f2
noncomputable def c4555S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4555t⟩
theorem c4555t_closed : every (GhostNGram.checkLocal c4555M c4555S 1) c4555t.values = true := by
  decide +kernel
noncomputable def c4555 : VerifiedNonhalting4 := ⟨c4555M,
  GhostNGram.check_neverHalts c4555M c4555S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4555t_closed)⟩
noncomputable def c4556M : Machine 4 := unpackMachine4 21378395557
noncomputable def c4556t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffffcff3fffc3f0fccff333fc3320f043fd3ff003033f03fc0304cf3
noncomputable def c4556S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4556t⟩
theorem c4556t_closed : every (GhostNGram.checkLocal c4556M c4556S 1) c4556t.values = true := by
  decide +kernel
noncomputable def c4556 : VerifiedNonhalting4 := ⟨c4556M,
  GhostNGram.check_neverHalts c4556M c4556S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4556t_closed)⟩
noncomputable def c4557M : Machine 4 := unpackMachine4 21391043577
noncomputable def c4557t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ffff3fc3fff0fccf33fcc0ff0cc80c10f04cfc00c03f03ff03ce
noncomputable def c4557S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4557t⟩
theorem c4557t_closed : every (GhostNGram.checkLocal c4557M c4557S 1) c4557t.values = true := by
  decide +kernel
noncomputable def c4557 : VerifiedNonhalting4 := ⟨c4557M,
  GhostNGram.check_neverHalts c4557M c4557S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4557t_closed)⟩
noncomputable def c4558M : Machine 4 := unpackMachine4 21397443577
noncomputable def c4558t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cffffffc3f33ccff3fcfc0c10cc8cfc00c03303ff03ce
noncomputable def c4558S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4558t⟩
theorem c4558t_closed : every (GhostNGram.checkLocal c4558M c4558S 1) c4558t.values = true := by
  decide +kernel
noncomputable def c4558 : VerifiedNonhalting4 := ⟨c4558M,
  GhostNGram.check_neverHalts c4558M c4558S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4558t_closed)⟩
noncomputable def c4559M : Machine 4 := unpackMachine4 21407043577
noncomputable def c4559t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3fffff33ccff3f0fc3320f38ffc00c0cfc0304333
noncomputable def c4559S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4559t⟩
theorem c4559t_closed : every (GhostNGram.checkLocal c4559M c4559S 1) c4559t.values = true := by
  decide +kernel
noncomputable def c4559 : VerifiedNonhalting4 := ⟨c4559M,
  GhostNGram.check_neverHalts c4559M c4559S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4559t_closed)⟩
noncomputable def c4560M : Machine 4 := unpackMachine4 21429443577
noncomputable def c4560t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cfffffcff30ff8cf3f0fc0c10f04cfc00c03f03ff0332
noncomputable def c4560S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4560t⟩
theorem c4560t_closed : every (GhostNGram.checkLocal c4560M c4560S 1) c4560t.values = true := by
  decide +kernel
noncomputable def c4560 : VerifiedNonhalting4 := ⟨c4560M,
  GhostNGram.check_neverHalts c4560M c4560S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4560t_closed)⟩
noncomputable def c4561M : Machine 4 := unpackMachine4 21432643577
noncomputable def c4561t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3fffff33ccff3f0fc3c10cc8ffc00c0cfc03043fe
noncomputable def c4561S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4561t⟩
theorem c4561t_closed : every (GhostNGram.checkLocal c4561M c4561S 1) c4561t.values = true := by
  decide +kernel
noncomputable def c4561 : VerifiedNonhalting4 := ⟨c4561M,
  GhostNGram.check_neverHalts c4561M c4561S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4561t_closed)⟩
noncomputable def c4562M : Machine 4 := unpackMachine4 21439043577
noncomputable def c4562t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffffcff3fffc3f0fccff333fc3fe0cc83f23ff003033f03fc0304cf3
noncomputable def c4562S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4562t⟩
theorem c4562t_closed : every (GhostNGram.checkLocal c4562M c4562S 1) c4562t.values = true := by
  decide +kernel
noncomputable def c4562 : VerifiedNonhalting4 := ⟨c4562M,
  GhostNGram.check_neverHalts c4562M c4562S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4562t_closed)⟩
noncomputable def c4563M : Machine 4 := unpackMachine4 21378243597
noncomputable def c4563t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ffffffc3f33ccff3f3fc0c10f04cfc00c03f03ff0332
noncomputable def c4563S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4563t⟩
theorem c4563t_closed : every (GhostNGram.checkLocal c4563M c4563S 1) c4563t.values = true := by
  decide +kernel
noncomputable def c4563 : VerifiedNonhalting4 := ⟨c4563M,
  GhostNGram.check_neverHalts c4563M c4563S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4563t_closed)⟩
noncomputable def c4564M : Machine 4 := unpackMachine4 22658251237
noncomputable def c4564t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cf3f0fff32ccc8f3233ccccdf3340c100c300cc304332
noncomputable def c4564S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4564t⟩
theorem c4564t_closed : every (GhostNGram.checkLocal c4564M c4564S 1) c4564t.values = true := by
  decide +kernel
noncomputable def c4564 : VerifiedNonhalting4 := ⟨c4564M,
  GhostNGram.check_neverHalts c4564M c4564S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4564t_closed)⟩
noncomputable def c4565M : Machine 4 := unpackMachine4 22658251257
noncomputable def c4565tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30323337ccd00c80c100c300c00070c1
noncomputable def c4565tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0fccf3f3ccc33ccc8f32fccbc33
noncomputable def c4565t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c4565tl c4565tr
noncomputable def c4565S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4565t⟩
theorem c4565tl_closed : every (GhostNGram.checkLocal c4565M c4565S 1) c4565tl.values = true := by
  decide +kernel
theorem c4565tr_closed : every (GhostNGram.checkLocal c4565M c4565S 1) c4565tr.values = true := by
  decide +kernel
theorem c4565t_closed : every (GhostNGram.checkLocal c4565M c4565S 1) c4565t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c4565tl c4565tr (by decide +kernel) c4565tl_closed c4565tr_closed
noncomputable def c4565 : VerifiedNonhalting4 := ⟨c4565M,
  GhostNGram.check_neverHalts c4565M c4565S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4565t_closed)⟩
noncomputable def c4566M : Machine 4 := unpackMachine4 22658251277
noncomputable def c4566t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0fccf3f3ccc333ccbf32f0cc332f334032c304030c0300c13337332
noncomputable def c4566S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4566t⟩
theorem c4566t_closed : every (GhostNGram.checkLocal c4566M c4566S 1) c4566t.values = true := by
  decide +kernel
noncomputable def c4566 : VerifiedNonhalting4 := ⟨c4566M,
  GhostNGram.check_neverHalts c4566M c4566S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4566t_closed)⟩
noncomputable def c4567M : Machine 4 := unpackMachine4 22658251297
noncomputable def c4567t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0fccf3f3ccc33fcc8033f0cf332f334332c304030c0300c13334f32
noncomputable def c4567S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4567t⟩
theorem c4567t_closed : every (GhostNGram.checkLocal c4567M c4567S 1) c4567t.values = true := by
  decide +kernel
noncomputable def c4567 : VerifiedNonhalting4 := ⟨c4567M,
  GhostNGram.check_neverHalts c4567M c4567S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4567t_closed)⟩
noncomputable def c4568M : Machine 4 := unpackMachine4 22658251337
noncomputable def c4568t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0fcccd0cc8cf3c0300c100c0c3000300cd
noncomputable def c4568S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c4568t⟩
theorem c4568t_closed : every (GhostNGram.checkLocal c4568M c4568S 1) c4568t.values = true := by
  decide +kernel
noncomputable def c4568 : VerifiedNonhalting4 := ⟨c4568M,
  GhostNGram.check_neverHalts c4568M c4568S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4568t_closed)⟩
noncomputable def c4569M : Machine 4 := unpackMachine4 22658251477
noncomputable def c4569t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c3f33cfcf3fccb3323ccbc3330c8ccdf3340c100c303cc304332
noncomputable def c4569S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4569t⟩
theorem c4569t_closed : every (GhostNGram.checkLocal c4569M c4569S 1) c4569t.values = true := by
  decide +kernel
noncomputable def c4569 : VerifiedNonhalting4 := ⟨c4569M,
  GhostNGram.check_neverHalts c4569M c4569S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4569t_closed)⟩
noncomputable def c4570M : Machine 4 := unpackMachine4 22658251537
noncomputable def c4570tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3070fc0ff33fc3fc303c00c0cf00fc00fc
noncomputable def c4570tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff3fcfc3ff3fc33233343cd3f34cf3
noncomputable def c4570t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c4570tl c4570tr
noncomputable def c4570S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4570t⟩
theorem c4570tl_closed : every (GhostNGram.checkLocal c4570M c4570S 1) c4570tl.values = true := by
  decide +kernel
theorem c4570tr_closed : every (GhostNGram.checkLocal c4570M c4570S 1) c4570tr.values = true := by
  decide +kernel
theorem c4570t_closed : every (GhostNGram.checkLocal c4570M c4570S 1) c4570t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c4570tl c4570tr (by decide +kernel) c4570tl_closed c4570tr_closed
noncomputable def c4570 : VerifiedNonhalting4 := ⟨c4570M,
  GhostNGram.check_neverHalts c4570M c4570S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4570t_closed)⟩
noncomputable def c4571M : Machine 4 := unpackMachine4 22661467217
noncomputable def c4571t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cf3f0ff00e3ccbf3233cfccd0ccb0c100c00c13337332
noncomputable def c4571S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4571t⟩
theorem c4571t_closed : every (GhostNGram.checkLocal c4571M c4571S 1) c4571t.values = true := by
  decide +kernel
noncomputable def c4571 : VerifiedNonhalting4 := ⟨c4571M,
  GhostNGram.check_neverHalts c4571M c4571S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4571t_closed)⟩
noncomputable def c4572M : Machine 4 := unpackMachine4 22677467217
noncomputable def c4572t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0fc00ec038cf30334ccd00c0c300304332
noncomputable def c4572S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c4572t⟩
theorem c4572t_closed : every (GhostNGram.checkLocal c4572M c4572S 1) c4572t.values = true := by
  decide +kernel
noncomputable def c4572 : VerifiedNonhalting4 := ⟨c4572M,
  GhostNGram.check_neverHalts c4572M c4572S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4572t_closed)⟩
noncomputable def c4573M : Machine 4 := unpackMachine4 22693467217
noncomputable def c4573tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3370cd33370c100c0c3003040cd
noncomputable def c4573tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0fccf3f3cc03eccc8f32fccb03e
noncomputable def c4573t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c4573tl c4573tr
noncomputable def c4573S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4573t⟩
theorem c4573tl_closed : every (GhostNGram.checkLocal c4573M c4573S 1) c4573tl.values = true := by
  decide +kernel
theorem c4573tr_closed : every (GhostNGram.checkLocal c4573M c4573S 1) c4573tr.values = true := by
  decide +kernel
theorem c4573t_closed : every (GhostNGram.checkLocal c4573M c4573S 1) c4573t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c4573tl c4573tr (by decide +kernel) c4573tl_closed c4573tr_closed
noncomputable def c4573 : VerifiedNonhalting4 := ⟨c4573M,
  GhostNGram.check_neverHalts c4573M c4573S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4573t_closed)⟩
noncomputable def c4574M : Machine 4 := unpackMachine4 22709467217
noncomputable def c4574tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc8ccd0f34fcd3fc00c100c0cf00fc03c1
noncomputable def c4574tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff3fcfc3ff3ff3fe03fb0fe0ff8cf3
noncomputable def c4574t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12350) c4574tl c4574tr
noncomputable def c4574S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4574t⟩
theorem c4574tl_closed : every (GhostNGram.checkLocal c4574M c4574S 1) c4574tl.values = true := by
  decide +kernel
theorem c4574tr_closed : every (GhostNGram.checkLocal c4574M c4574S 1) c4574tr.values = true := by
  decide +kernel
theorem c4574t_closed : every (GhostNGram.checkLocal c4574M c4574S 1) c4574t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12350) c4574tl c4574tr (by decide +kernel) c4574tl_closed c4574tr_closed
noncomputable def c4574 : VerifiedNonhalting4 := ⟨c4574M,
  GhostNGram.check_neverHalts c4574M c4574S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4574t_closed)⟩
noncomputable def c4575M : Machine 4 := unpackMachine4 22677475217
noncomputable def c4575t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x333ffcfccf3c0ffc3f333433200c00c1330430e
noncomputable def c4575S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c4575t⟩
theorem c4575t_closed : every (GhostNGram.checkLocal c4575M c4575S 1) c4575t.values = true := by
  decide +kernel
noncomputable def c4575 : VerifiedNonhalting4 := ⟨c4575M,
  GhostNGram.check_neverHalts c4575M c4575S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4575t_closed)⟩
noncomputable def c4576M : Machine 4 := unpackMachine4 22709475217
noncomputable def c4576tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf8ccd3f3433233043c100c00f00304fc1
noncomputable def c4576tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fffc3ffcffcfff33f3fcf03ff0fff3f
noncomputable def c4576t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3315) c4576tl c4576tr
noncomputable def c4576S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4576t⟩
theorem c4576tl_closed : every (GhostNGram.checkLocal c4576M c4576S 1) c4576tl.values = true := by
  decide +kernel
theorem c4576tr_closed : every (GhostNGram.checkLocal c4576M c4576S 1) c4576tr.values = true := by
  decide +kernel
theorem c4576t_closed : every (GhostNGram.checkLocal c4576M c4576S 1) c4576t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3315) c4576tl c4576tr (by decide +kernel) c4576tl_closed c4576tr_closed
noncomputable def c4576 : VerifiedNonhalting4 := ⟨c4576M,
  GhostNGram.check_neverHalts c4576M c4576S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4576t_closed)⟩
noncomputable def c4577M : Machine 4 := unpackMachine4 22658291237
noncomputable def c4577t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3fffff3fcc33233cfc3f33340c10f043f000c00f00c30fcd
noncomputable def c4577S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4577t⟩
theorem c4577t_closed : every (GhostNGram.checkLocal c4577M c4577S 1) c4577t.values = true := by
  decide +kernel
noncomputable def c4577 : VerifiedNonhalting4 := ⟨c4577M,
  GhostNGram.check_neverHalts c4577M c4577S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4577t_closed)⟩
noncomputable def c4578M : Machine 4 := unpackMachine4 22658291257
noncomputable def c4578t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3c3f0cc8cf303040300c30ccd
noncomputable def c4578S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c4578t⟩
theorem c4578t_closed : every (GhostNGram.checkLocal c4578M c4578S 1) c4578t.values = true := by
  decide +kernel
noncomputable def c4578 : VerifiedNonhalting4 := ⟨c4578M,
  GhostNGram.check_neverHalts c4578M c4578S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4578t_closed)⟩
noncomputable def c4579M : Machine 4 := unpackMachine4 22658291277
noncomputable def c4579t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf3ffcfcc3f03c8cf3f0fc0cd333430c00c03300304332
noncomputable def c4579S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c4579t⟩
theorem c4579t_closed : every (GhostNGram.checkLocal c4579M c4579S 1) c4579t.values = true := by
  decide +kernel
noncomputable def c4579 : VerifiedNonhalting4 := ⟨c4579M,
  GhostNGram.check_neverHalts c4579M c4579S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4579t_closed)⟩
noncomputable def c4580M : Machine 4 := unpackMachine4 22658291297
noncomputable def c4580t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf3ffcfcc3f03cccf3f0fc0cd333430c00c03300304332
noncomputable def c4580S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c4580t⟩
theorem c4580t_closed : every (GhostNGram.checkLocal c4580M c4580S 1) c4580t.values = true := by
  decide +kernel
noncomputable def c4580 : VerifiedNonhalting4 := ⟨c4580M,
  GhostNGram.check_neverHalts c4580M c4580S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4580t_closed)⟩
noncomputable def c4581M : Machine 4 := unpackMachine4 22658291337
noncomputable def c4581t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcfccf3f0fcccd00c030c0304332
noncomputable def c4581S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c4581t⟩
theorem c4581t_closed : every (GhostNGram.checkLocal c4581M c4581S 1) c4581t.values = true := by
  decide +kernel
noncomputable def c4581 : VerifiedNonhalting4 := ⟨c4581M,
  GhostNGram.check_neverHalts c4581M c4581S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4581t_closed)⟩
noncomputable def c4582M : Machine 4 := unpackMachine4 22658291357
noncomputable def c4582tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3037c0d00040c1003430c3c30c0c00c000cf033f0c
noncomputable def c4582tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3ffcfff3333cfcf330cfc33f3340320cc8f33
noncomputable def c4582t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c4582tl c4582tr
noncomputable def c4582S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c4582t⟩
theorem c4582tl_closed : every (GhostNGram.checkLocal c4582M c4582S 1) c4582tl.values = true := by
  decide +kernel
theorem c4582tr_closed : every (GhostNGram.checkLocal c4582M c4582S 1) c4582tr.values = true := by
  decide +kernel
theorem c4582t_closed : every (GhostNGram.checkLocal c4582M c4582S 1) c4582t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c4582tl c4582tr (by decide +kernel) c4582tl_closed c4582tr_closed
noncomputable def c4582 : VerifiedNonhalting4 := ⟨c4582M,
  GhostNGram.check_neverHalts c4582M c4582S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4582t_closed)⟩
noncomputable def c4583M : Machine 4 := unpackMachine4 22658291397
noncomputable def c4583tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc80cd3337ccd3c33f0c00c03300c300c1
noncomputable def c4583tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcfc03f30ffc3ffccccf330cfc333ccfcf3
noncomputable def c4583t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 51) c4583tl c4583tr
noncomputable def c4583S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c4583t⟩
theorem c4583tl_closed : every (GhostNGram.checkLocal c4583M c4583S 1) c4583tl.values = true := by
  decide +kernel
theorem c4583tr_closed : every (GhostNGram.checkLocal c4583M c4583S 1) c4583tr.values = true := by
  decide +kernel
theorem c4583t_closed : every (GhostNGram.checkLocal c4583M c4583S 1) c4583t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 51) c4583tl c4583tr (by decide +kernel) c4583tl_closed c4583tr_closed
noncomputable def c4583 : VerifiedNonhalting4 := ⟨c4583M,
  GhostNGram.check_neverHalts c4583M c4583S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4583t_closed)⟩
noncomputable def c4584M : Machine 4 := unpackMachine4 22658291437
noncomputable def c4584t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfffff3ff3fcff30cc8cf3f0fc3cd0304ccd3fc00300cc0cf00cf0fcd
noncomputable def c4584S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4584t⟩
theorem c4584t_closed : every (GhostNGram.checkLocal c4584M c4584S 1) c4584t.values = true := by
  decide +kernel
noncomputable def c4584 : VerifiedNonhalting4 := ⟨c4584M,
  GhostNGram.check_neverHalts c4584M c4584S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4584t_closed)⟩
noncomputable def c4585M : Machine 4 := unpackMachine4 22658291477
noncomputable def c4585t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0fccf233ccccd00c033c0304332
noncomputable def c4585S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c4585t⟩
theorem c4585t_closed : every (GhostNGram.checkLocal c4585M c4585S 1) c4585t.values = true := by
  decide +kernel
noncomputable def c4585 : VerifiedNonhalting4 := ⟨c4585M,
  GhostNGram.check_neverHalts c4585M c4585S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4585t_closed)⟩
noncomputable def c4586M : Machine 4 := unpackMachine4 22658291497
noncomputable def c4586t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3c3f0cc8cf303040300cf0ccd
noncomputable def c4586S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c4586t⟩
theorem c4586t_closed : every (GhostNGram.checkLocal c4586M c4586S 1) c4586t.values = true := by
  decide +kernel
noncomputable def c4586 : VerifiedNonhalting4 := ⟨c4586M,
  GhostNGram.check_neverHalts c4586M c4586S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4586t_closed)⟩
noncomputable def c4587M : Machine 4 := unpackMachine4 22658291537
noncomputable def c4587t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3ffffff0fccf33fcff3f3f343c1333433c00c00f00304332
noncomputable def c4587S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4587t⟩
theorem c4587t_closed : every (GhostNGram.checkLocal c4587M c4587S 1) c4587t.values = true := by
  decide +kernel
noncomputable def c4587 : VerifiedNonhalting4 := ⟨c4587M,
  GhostNGram.check_neverHalts c4587M c4587S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4587t_closed)⟩
noncomputable def c4588M : Machine 4 := unpackMachine4 22658291557
noncomputable def c4588t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcfccf3f0fcccd00c033c0304332
noncomputable def c4588S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c4588t⟩
theorem c4588t_closed : every (GhostNGram.checkLocal c4588M c4588S 1) c4588t.values = true := by
  decide +kernel
noncomputable def c4588 : VerifiedNonhalting4 := ⟨c4588M,
  GhostNGram.check_neverHalts c4588M c4588S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4588t_closed)⟩
noncomputable def c4589M : Machine 4 := unpackMachine4 22658291577
noncomputable def c4589t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf3ffcfcc3f03c8cf3f0fc0cd333433c00c03300304332
noncomputable def c4589S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c4589t⟩
theorem c4589t_closed : every (GhostNGram.checkLocal c4589M c4589S 1) c4589t.values = true := by
  decide +kernel
noncomputable def c4589 : VerifiedNonhalting4 := ⟨c4589M,
  GhostNGram.check_neverHalts c4589M c4589S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4589t_closed)⟩
noncomputable def c4590M : Machine 4 := unpackMachine4 22658291597
noncomputable def c4590t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf3ffcfcc3f03cccf3f0fc0cd333433c00c03300304332
noncomputable def c4590S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c4590t⟩
theorem c4590t_closed : every (GhostNGram.checkLocal c4590M c4590S 1) c4590t.values = true := by
  decide +kernel
noncomputable def c4590 : VerifiedNonhalting4 := ⟨c4590M,
  GhostNGram.check_neverHalts c4590M c4590S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4590t_closed)⟩
noncomputable def c4591M : Machine 4 := unpackMachine4 22658299217
noncomputable def c4591tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x333430d3c37f0d0034c0d00c00010307c0d
noncomputable def c4591tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcfccf3f3cfc3ff0ccf3300c833230cff33
noncomputable def c4591t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c4591tl c4591tr
noncomputable def c4591S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c4591t⟩
theorem c4591tl_closed : every (GhostNGram.checkLocal c4591M c4591S 1) c4591tl.values = true := by
  decide +kernel
theorem c4591tr_closed : every (GhostNGram.checkLocal c4591M c4591S 1) c4591tr.values = true := by
  decide +kernel
theorem c4591t_closed : every (GhostNGram.checkLocal c4591M c4591S 1) c4591t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c4591tl c4591tr (by decide +kernel) c4591tl_closed c4591tr_closed
noncomputable def c4591 : VerifiedNonhalting4 := ⟨c4591M,
  GhostNGram.check_neverHalts c4591M c4591S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4591t_closed)⟩
noncomputable def c4592M : Machine 4 := unpackMachine4 22677507217
noncomputable def c4592t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcfccf3f0fc33200c00c1333430e
noncomputable def c4592S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c4592t⟩
theorem c4592t_closed : every (GhostNGram.checkLocal c4592M c4592S 1) c4592t.values = true := by
  decide +kernel
noncomputable def c4592 : VerifiedNonhalting4 := ⟨c4592M,
  GhostNGram.check_neverHalts c4592M c4592S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4592t_closed)⟩
noncomputable def c4593M : Machine 4 := unpackMachine4 22709507217
noncomputable def c4593t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3ffffff0fccf33fcff3f0cc8ccd3f340c100c00f00f0433e
noncomputable def c4593S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4593t⟩
theorem c4593t_closed : every (GhostNGram.checkLocal c4593M c4593S 1) c4593t.values = true := by
  decide +kernel
noncomputable def c4593 : VerifiedNonhalting4 := ⟨c4593M,
  GhostNGram.check_neverHalts c4593M c4593S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4593t_closed)⟩
noncomputable def c4594M : Machine 4 := unpackMachine4 22658315217
noncomputable def c4594t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcffc3f0cfc33200c00c13334cf3
noncomputable def c4594S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c4594t⟩
theorem c4594t_closed : every (GhostNGram.checkLocal c4594M c4594S 1) c4594t.values = true := by
  decide +kernel
noncomputable def c4594 : VerifiedNonhalting4 := ⟨c4594M,
  GhostNGram.check_neverHalts c4594M c4594S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4594t_closed)⟩
noncomputable def c4595M : Machine 4 := unpackMachine4 22658331277
noncomputable def c4595t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0fccf3f3ccc333ccbf32f0cc332f3f7032c304030f0300c133f7332
noncomputable def c4595S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4595t⟩
theorem c4595t_closed : every (GhostNGram.checkLocal c4595M c4595S 1) c4595t.values = true := by
  decide +kernel
noncomputable def c4595 : VerifiedNonhalting4 := ⟨c4595M,
  GhostNGram.check_neverHalts c4595M c4595S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4595t_closed)⟩
noncomputable def c4596M : Machine 4 := unpackMachine4 22658331297
noncomputable def c4596t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0fccf3f3ccc33fccb033f0cf332f3f4332c304030f0300c133f4f32
noncomputable def c4596S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4596t⟩
theorem c4596t_closed : every (GhostNGram.checkLocal c4596M c4596S 1) c4596t.values = true := by
  decide +kernel
noncomputable def c4596 : VerifiedNonhalting4 := ⟨c4596M,
  GhostNGram.check_neverHalts c4596M c4596S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4596t_closed)⟩
noncomputable def c4597M : Machine 4 := unpackMachine4 22658331337
noncomputable def c4597t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3f33f433233cfc0c00c000c30300c1
noncomputable def c4597S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c4597t⟩
theorem c4597t_closed : every (GhostNGram.checkLocal c4597M c4597S 1) c4597t.values = true := by
  decide +kernel
noncomputable def c4597 : VerifiedNonhalting4 := ⟨c4597M,
  GhostNGram.check_neverHalts c4597M c4597S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4597t_closed)⟩
noncomputable def c4598M : Machine 4 := unpackMachine4 22658331397
noncomputable def c4598t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3ff0fc33233cc03f03040fd00c0c0cf030cfd
noncomputable def c4598S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c4598t⟩
theorem c4598t_closed : every (GhostNGram.checkLocal c4598M c4598S 1) c4598t.values = true := by
  decide +kernel
noncomputable def c4598 : VerifiedNonhalting4 := ⟨c4598M,
  GhostNGram.check_neverHalts c4598M c4598S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4598t_closed)⟩
noncomputable def c4599M : Machine 4 := unpackMachine4 22658331477
noncomputable def c4599t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0fc332f0cccf333f7cfd00c3c3c0307c32
noncomputable def c4599S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4599t⟩
theorem c4599t_closed : every (GhostNGram.checkLocal c4599M c4599S 1) c4599t.values = true := by
  decide +kernel
noncomputable def c4599 : VerifiedNonhalting4 := ⟨c4599M,
  GhostNGram.check_neverHalts c4599M c4599S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4599t_closed)⟩
noncomputable def c4600M : Machine 4 := unpackMachine4 22658331537
noncomputable def c4600tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc10ff0ffcfff0cfc00c03f0f0f3cfc
noncomputable def c4600tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffffc3ff3fccf333f4ffd0cc8ff3
noncomputable def c4600t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c4600tl c4600tr
noncomputable def c4600S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4600t⟩
theorem c4600tl_closed : every (GhostNGram.checkLocal c4600M c4600S 1) c4600tl.values = true := by
  decide +kernel
theorem c4600tr_closed : every (GhostNGram.checkLocal c4600M c4600S 1) c4600tr.values = true := by
  decide +kernel
theorem c4600t_closed : every (GhostNGram.checkLocal c4600M c4600S 1) c4600t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c4600tl c4600tr (by decide +kernel) c4600tl_closed c4600tr_closed
noncomputable def c4600 : VerifiedNonhalting4 := ⟨c4600M,
  GhostNGram.check_neverHalts c4600M c4600S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4600t_closed)⟩
noncomputable def c4601M : Machine 4 := unpackMachine4 22658331597
noncomputable def c4601tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff40c10f04cfdf3f0ffc00c3c3c33f3ffc
noncomputable def c4601tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3fc3ff3fffc3f0cc8cf33fcccff
noncomputable def c4601t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c4601tl c4601tr
noncomputable def c4601S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4601t⟩
theorem c4601tl_closed : every (GhostNGram.checkLocal c4601M c4601S 1) c4601tl.values = true := by
  decide +kernel
theorem c4601tr_closed : every (GhostNGram.checkLocal c4601M c4601S 1) c4601tr.values = true := by
  decide +kernel
theorem c4601t_closed : every (GhostNGram.checkLocal c4601M c4601S 1) c4601t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c4601tl c4601tr (by decide +kernel) c4601tl_closed c4601tr_closed
noncomputable def c4601 : VerifiedNonhalting4 := ⟨c4601M,
  GhostNGram.check_neverHalts c4601M c4601S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4601t_closed)⟩
noncomputable def c4602M : Machine 4 := unpackMachine4 22693547217
noncomputable def c4602t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3f0ccbc3e33cccfd00c3c300307cfd
noncomputable def c4602S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4602t⟩
theorem c4602t_closed : every (GhostNGram.checkLocal c4602M c4602S 1) c4602t.values = true := by
  decide +kernel
noncomputable def c4602 : VerifiedNonhalting4 := ⟨c4602M,
  GhostNGram.check_neverHalts c4602M c4602S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4602t_closed)⟩
noncomputable def c4603M : Machine 4 := unpackMachine4 22658371237
noncomputable def c4603t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3f33f433233cc3cc00c000c03300c1
noncomputable def c4603S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c4603t⟩
theorem c4603t_closed : every (GhostNGram.checkLocal c4603M c4603S 1) c4603t.values = true := by
  decide +kernel
noncomputable def c4603 : VerifiedNonhalting4 := ⟨c4603M,
  GhostNGram.check_neverHalts c4603M c4603S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4603t_closed)⟩
noncomputable def c4604M : Machine 4 := unpackMachine4 22658371257
noncomputable def c4604t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ffff0ffcff33ccffd0cc8ff333f43c103f43cc00c03f003043fd
noncomputable def c4604S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4604t⟩
theorem c4604t_closed : every (GhostNGram.checkLocal c4604M c4604S 1) c4604t.values = true := by
  decide +kernel
noncomputable def c4604 : VerifiedNonhalting4 := ⟨c4604M,
  GhostNGram.check_neverHalts c4604M c4604S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4604t_closed)⟩
noncomputable def c4605M : Machine 4 := unpackMachine4 22658371297
noncomputable def c4605t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xffffff03fcff3f0ffcff0cc8cfd3ff40c100c03cc0f04cf3
noncomputable def c4605S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4605t⟩
theorem c4605t_closed : every (GhostNGram.checkLocal c4605M c4605S 1) c4605t.values = true := by
  decide +kernel
noncomputable def c4605 : VerifiedNonhalting4 := ⟨c4605M,
  GhostNGram.check_neverHalts c4605M c4605S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4605t_closed)⟩
noncomputable def c4606M : Machine 4 := unpackMachine4 22658371337
noncomputable def c4606t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cffffffc3f33ccff3fcfccfd3ff43cc00c03300304332
noncomputable def c4606S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4606t⟩
theorem c4606t_closed : every (GhostNGram.checkLocal c4606M c4606S 1) c4606t.values = true := by
  decide +kernel
noncomputable def c4606 : VerifiedNonhalting4 := ⟨c4606M,
  GhostNGram.check_neverHalts c4606M c4606S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4606t_closed)⟩
noncomputable def c4607M : Machine 4 := unpackMachine4 22658371357
noncomputable def c4607tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3f7f3d33f433d03043c13cf7fcc0f30fcc333003003c00ccf330301
noncomputable def c4607tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ffffcffcffffcfcf33fcfc3ffccfc333ccc332fff403230cccf3
noncomputable def c4607t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c4607tl c4607tr
noncomputable def c4607S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c4607t⟩
theorem c4607tl_closed : every (GhostNGram.checkLocal c4607M c4607S 1) c4607tl.values = true := by
  decide +kernel
theorem c4607tr_closed : every (GhostNGram.checkLocal c4607M c4607S 1) c4607tr.values = true := by
  decide +kernel
theorem c4607t_closed : every (GhostNGram.checkLocal c4607M c4607S 1) c4607t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c4607tl c4607tr (by decide +kernel) c4607tl_closed c4607tr_closed
noncomputable def c4607 : VerifiedNonhalting4 := ⟨c4607M,
  GhostNGram.check_neverHalts c4607M c4607S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4607t_closed)⟩
noncomputable def c4608M : Machine 4 := unpackMachine4 22658371377
noncomputable def c4608t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfffffccf33fcfc3f33f4ffd00c03cc0304332
noncomputable def c4608S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4608t⟩
theorem c4608t_closed : every (GhostNGram.checkLocal c4608M c4608S 1) c4608t.values = true := by
  decide +kernel
noncomputable def c4608 : VerifiedNonhalting4 := ⟨c4608M,
  GhostNGram.check_neverHalts c4608M c4608S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4608t_closed)⟩
noncomputable def c4609M : Machine 4 := unpackMachine4 22658371397
noncomputable def c4609t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3fffff33ccff3f0fcffd0cc80c100c03cc33f4333
noncomputable def c4609S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4609t⟩
theorem c4609t_closed : every (GhostNGram.checkLocal c4609M c4609S 1) c4609t.values = true := by
  decide +kernel
noncomputable def c4609 : VerifiedNonhalting4 := ⟨c4609M,
  GhostNGram.check_neverHalts c4609M c4609S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4609t_closed)⟩
noncomputable def c4610M : Machine 4 := unpackMachine4 22658371437
noncomputable def c4610t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33cfc3ff3f40c133f43323ff3cfc0ff3c3c00c3c3033f3ffc
noncomputable def c4610S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4610t⟩
theorem c4610t_closed : every (GhostNGram.checkLocal c4610M c4610S 1) c4610t.values = true := by
  decide +kernel
noncomputable def c4610 : VerifiedNonhalting4 := ⟨c4610M,
  GhostNGram.check_neverHalts c4610M c4610S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4610t_closed)⟩
noncomputable def c4611M : Machine 4 := unpackMachine4 22658371457
noncomputable def c4611t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3c3f0cc8cf303040300ff0cfd
noncomputable def c4611S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c4611t⟩
theorem c4611t_closed : every (GhostNGram.checkLocal c4611M c4611S 1) c4611t.values = true := by
  decide +kernel
noncomputable def c4611 : VerifiedNonhalting4 := ⟨c4611M,
  GhostNGram.check_neverHalts c4611M c4611S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4611t_closed)⟩
noncomputable def c4612M : Machine 4 := unpackMachine4 22658371497
noncomputable def c4612t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffffcff3fffc3f33ccff333fcffd33f43fd03040300fc03fc0f04332
noncomputable def c4612S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4612t⟩
theorem c4612t_closed : every (GhostNGram.checkLocal c4612M c4612S 1) c4612t.values = true := by
  decide +kernel
noncomputable def c4612 : VerifiedNonhalting4 := ⟨c4612M,
  GhostNGram.check_neverHalts c4612M c4612S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4612t_closed)⟩
noncomputable def c4613M : Machine 4 := unpackMachine4 22658371537
noncomputable def c4613t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cfffffcff30cc8cf3f0fc3c133f43fc00c03f00304ffd
noncomputable def c4613S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4613t⟩
theorem c4613t_closed : every (GhostNGram.checkLocal c4613M c4613S 1) c4613t.values = true := by
  decide +kernel
noncomputable def c4613 : VerifiedNonhalting4 := ⟨c4613M,
  GhostNGram.check_neverHalts c4613M c4613S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4613t_closed)⟩
noncomputable def c4614M : Machine 4 := unpackMachine4 22658371557
noncomputable def c4614t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3fffff33ccff3f0fccfd3ff40c100c03fc0f04332
noncomputable def c4614S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4614t⟩
theorem c4614t_closed : every (GhostNGram.checkLocal c4614M c4614S 1) c4614t.values = true := by
  decide +kernel
noncomputable def c4614 : VerifiedNonhalting4 := ⟨c4614M,
  GhostNGram.check_neverHalts c4614M c4614S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4614t_closed)⟩
noncomputable def c4615M : Machine 4 := unpackMachine4 22658371577
noncomputable def c4615tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ff4cfd0ff40c100c03f00ff03c1
noncomputable def c4615tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffffcff3fffc3f0fc8cf33fcccff
noncomputable def c4615t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c4615tl c4615tr
noncomputable def c4615S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4615t⟩
theorem c4615tl_closed : every (GhostNGram.checkLocal c4615M c4615S 1) c4615tl.values = true := by
  decide +kernel
theorem c4615tr_closed : every (GhostNGram.checkLocal c4615M c4615S 1) c4615tr.values = true := by
  decide +kernel
theorem c4615t_closed : every (GhostNGram.checkLocal c4615M c4615S 1) c4615t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c4615tl c4615tr (by decide +kernel) c4615tl_closed c4615tr_closed
noncomputable def c4615 : VerifiedNonhalting4 := ⟨c4615M,
  GhostNGram.check_neverHalts c4615M c4615S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4615t_closed)⟩
noncomputable def c4616M : Machine 4 := unpackMachine4 22658371597
noncomputable def c4616tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ff4cfd0ff40c100c03f00ff03c1
noncomputable def c4616tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffffcff3fffc3f33cc3f33fcccff
noncomputable def c4616t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c4616tl c4616tr
noncomputable def c4616S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4616t⟩
theorem c4616tl_closed : every (GhostNGram.checkLocal c4616M c4616S 1) c4616tl.values = true := by
  decide +kernel
theorem c4616tr_closed : every (GhostNGram.checkLocal c4616M c4616S 1) c4616tr.values = true := by
  decide +kernel
theorem c4616t_closed : every (GhostNGram.checkLocal c4616M c4616S 1) c4616t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c4616tl c4616tr (by decide +kernel) c4616tl_closed c4616tr_closed
noncomputable def c4616 : VerifiedNonhalting4 := ⟨c4616M,
  GhostNGram.check_neverHalts c4616M c4616S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4616t_closed)⟩
noncomputable def c4617M : Machine 4 := unpackMachine4 22658379217
noncomputable def c4617t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3fffff33ccff3f0fc3fd3ff43c100c00c133f4332
noncomputable def c4617S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4617t⟩
theorem c4617t_closed : every (GhostNGram.checkLocal c4617M c4617S 1) c4617t.values = true := by
  decide +kernel
noncomputable def c4617 : VerifiedNonhalting4 := ⟨c4617M,
  GhostNGram.check_neverHalts c4617M c4617S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4617t_closed)⟩
noncomputable def c4618M : Machine 4 := unpackMachine4 22677587217
noncomputable def c4618t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cffffffc3f33ccff3fcfcffd0cc80c100c033033f43ce
noncomputable def c4618S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4618t⟩
theorem c4618t_closed : every (GhostNGram.checkLocal c4618M c4618S 1) c4618t.values = true := by
  decide +kernel
noncomputable def c4618 : VerifiedNonhalting4 := ⟨c4618M,
  GhostNGram.check_neverHalts c4618M c4618S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4618t_closed)⟩
noncomputable def c4619M : Machine 4 := unpackMachine4 22709587217
noncomputable def c4619t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cfffffcff30ff8cf3f0fccfd3ff40c100c03f00f04332
noncomputable def c4619S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4619t⟩
theorem c4619t_closed : every (GhostNGram.checkLocal c4619M c4619S 1) c4619t.values = true := by
  decide +kernel
noncomputable def c4619 : VerifiedNonhalting4 := ⟨c4619M,
  GhostNGram.check_neverHalts c4619M c4619S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4619t_closed)⟩
noncomputable def c4620M : Machine 4 := unpackMachine4 22658395217
noncomputable def c4620t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xffffff3fcfc3ff3fcffd0cc83c100c00c133f4cf3
noncomputable def c4620S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4620t⟩
theorem c4620t_closed : every (GhostNGram.checkLocal c4620M c4620S 1) c4620t.values = true := by
  decide +kernel
noncomputable def c4620 : VerifiedNonhalting4 := ⟨c4620M,
  GhostNGram.check_neverHalts c4620M c4620S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4620t_closed)⟩
noncomputable def c4621M : Machine 4 := unpackMachine4 23941443257
noncomputable def c4621tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x333200cb0320cc80c100c300c00070c1
noncomputable def c4621tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0fccf3f3ccc33fcc8ccef33bc33
noncomputable def c4621t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c4621tl c4621tr
noncomputable def c4621S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4621t⟩
theorem c4621tl_closed : every (GhostNGram.checkLocal c4621M c4621S 1) c4621tl.values = true := by
  decide +kernel
theorem c4621tr_closed : every (GhostNGram.checkLocal c4621M c4621S 1) c4621tr.values = true := by
  decide +kernel
theorem c4621t_closed : every (GhostNGram.checkLocal c4621M c4621S 1) c4621t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c4621tl c4621tr (by decide +kernel) c4621tl_closed c4621tr_closed
noncomputable def c4621 : VerifiedNonhalting4 := ⟨c4621M,
  GhostNGram.check_neverHalts c4621M c4621S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4621t_closed)⟩
noncomputable def c4622M : Machine 4 := unpackMachine4 23941443457
noncomputable def c4622t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0fccf3f3cccce003b00ef338f320ccb3320304030c0f0c01c307f32
noncomputable def c4622S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4622t⟩
theorem c4622t_closed : every (GhostNGram.checkLocal c4622M c4622S 1) c4622t.values = true := by
  decide +kernel
noncomputable def c4622 : VerifiedNonhalting4 := ⟨c4622M,
  GhostNGram.check_neverHalts c4622M c4622S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4622t_closed)⟩
noncomputable def c4623M : Machine 4 := unpackMachine4 23944651217
noncomputable def c4623t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cf3f0ffccefcc8cce33cc332cccb0c100c00c1c034f32
noncomputable def c4623S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4623t⟩
theorem c4623t_closed : every (GhostNGram.checkLocal c4623M c4623S 1) c4623t.values = true := by
  decide +kernel
noncomputable def c4623 : VerifiedNonhalting4 := ⟨c4623M,
  GhostNGram.check_neverHalts c4623M c4623S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4623t_closed)⟩
noncomputable def c4624M : Machine 4 := unpackMachine4 23944691217
noncomputable def c4624t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0fff3f0cc8cce33cf00dcc3433000c0c3003040cd
noncomputable def c4624S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c4624t⟩
theorem c4624t_closed : every (GhostNGram.checkLocal c4624M c4624S 1) c4624t.values = true := by
  decide +kernel
noncomputable def c4624 : VerifiedNonhalting4 := ⟨c4624M,
  GhostNGram.check_neverHalts c4624M c4624S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4624t_closed)⟩
noncomputable def c4625M : Machine 4 := unpackMachine4 23944771217
noncomputable def c4625tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fd0f0703dc3f4ff000c0cf00fc00c1
noncomputable def c4625tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffffc3ff3fccf30cc8cce3f38ff3
noncomputable def c4625t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c4625tl c4625tr
noncomputable def c4625S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4625t⟩
theorem c4625tl_closed : every (GhostNGram.checkLocal c4625M c4625S 1) c4625tl.values = true := by
  decide +kernel
theorem c4625tr_closed : every (GhostNGram.checkLocal c4625M c4625S 1) c4625tr.values = true := by
  decide +kernel
theorem c4625t_closed : every (GhostNGram.checkLocal c4625M c4625S 1) c4625t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c4625tl c4625tr (by decide +kernel) c4625tl_closed c4625tr_closed
noncomputable def c4625 : VerifiedNonhalting4 := ⟨c4625M,
  GhostNGram.check_neverHalts c4625M c4625S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4625t_closed)⟩
noncomputable def c4626M : Machine 4 := unpackMachine4 23957443237
noncomputable def c4626t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3fffff3fccfce33cfc3f0cc80c10f043f000c00f00c30cce
noncomputable def c4626S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4626t⟩
theorem c4626t_closed : every (GhostNGram.checkLocal c4626M c4626S 1) c4626t.values = true := by
  decide +kernel
noncomputable def c4626 : VerifiedNonhalting4 := ⟨c4626M,
  GhostNGram.check_neverHalts c4626M c4626S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4626t_closed)⟩
noncomputable def c4627M : Machine 4 := unpackMachine4 23957443257
noncomputable def c4627t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3c3f3338cf303040300c30332
noncomputable def c4627S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c4627t⟩
theorem c4627t_closed : every (GhostNGram.checkLocal c4627M c4627S 1) c4627t.values = true := by
  decide +kernel
noncomputable def c4627 : VerifiedNonhalting4 := ⟨c4627M,
  GhostNGram.check_neverHalts c4627M c4627S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4627t_closed)⟩
noncomputable def c4628M : Machine 4 := unpackMachine4 23957443277
noncomputable def c4628t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf3ffcfcc3f3338cf3f0fc33203c830c00c033003040ce
noncomputable def c4628S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c4628t⟩
theorem c4628t_closed : every (GhostNGram.checkLocal c4628M c4628S 1) c4628t.values = true := by
  decide +kernel
noncomputable def c4628 : VerifiedNonhalting4 := ⟨c4628M,
  GhostNGram.check_neverHalts c4628M c4628S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4628t_closed)⟩
noncomputable def c4629M : Machine 4 := unpackMachine4 23957443297
noncomputable def c4629t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf3ffcfcc3f03cccf3f0fc332033830c00c03300304cce
noncomputable def c4629S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c4629t⟩
theorem c4629t_closed : every (GhostNGram.checkLocal c4629M c4629S 1) c4629t.values = true := by
  decide +kernel
noncomputable def c4629 : VerifiedNonhalting4 := ⟨c4629M,
  GhostNGram.check_neverHalts c4629M c4629S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4629t_closed)⟩
noncomputable def c4630M : Machine 4 := unpackMachine4 23957443337
noncomputable def c4630t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcfccf3f0fc33200c030c0304cce
noncomputable def c4630S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c4630t⟩
theorem c4630t_closed : every (GhostNGram.checkLocal c4630M c4630S 1) c4630t.values = true := by
  decide +kernel
noncomputable def c4630 : VerifiedNonhalting4 := ⟨c4630M,
  GhostNGram.check_neverHalts c4630M c4630S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4630t_closed)⟩
noncomputable def c4631M : Machine 4 := unpackMachine4 23957443377
noncomputable def c4631tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x332003bf0c0304032f03030c00c000c3030f0c
noncomputable def c4631tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3ffcfff3333cfcf330cfc33f038ccef338f33
noncomputable def c4631t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c4631tl c4631tr
noncomputable def c4631S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c4631t⟩
theorem c4631tl_closed : every (GhostNGram.checkLocal c4631M c4631S 1) c4631tl.values = true := by
  decide +kernel
theorem c4631tr_closed : every (GhostNGram.checkLocal c4631M c4631S 1) c4631tr.values = true := by
  decide +kernel
theorem c4631t_closed : every (GhostNGram.checkLocal c4631M c4631S 1) c4631t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c4631tl c4631tr (by decide +kernel) c4631tl_closed c4631tr_closed
noncomputable def c4631 : VerifiedNonhalting4 := ⟨c4631M,
  GhostNGram.check_neverHalts c4631M c4631S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4631t_closed)⟩
noncomputable def c4632M : Machine 4 := unpackMachine4 23957443397
noncomputable def c4632tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccef33833203c80ce3c33f0c00c03300c300c1
noncomputable def c4632tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3ffcfc03f30ffc3ffccccf330cfc333ccfcf3
noncomputable def c4632t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 51) c4632tl c4632tr
noncomputable def c4632S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c4632t⟩
theorem c4632tl_closed : every (GhostNGram.checkLocal c4632M c4632S 1) c4632tl.values = true := by
  decide +kernel
theorem c4632tr_closed : every (GhostNGram.checkLocal c4632M c4632S 1) c4632tr.values = true := by
  decide +kernel
theorem c4632t_closed : every (GhostNGram.checkLocal c4632M c4632S 1) c4632t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 51) c4632tl c4632tr (by decide +kernel) c4632tl_closed c4632tr_closed
noncomputable def c4632 : VerifiedNonhalting4 := ⟨c4632M,
  GhostNGram.check_neverHalts c4632M c4632S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4632t_closed)⟩
noncomputable def c4633M : Machine 4 := unpackMachine4 23957443457
noncomputable def c4633t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcfccce33cfc3f330433200c033c030430e
noncomputable def c4633S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c4633t⟩
theorem c4633t_closed : every (GhostNGram.checkLocal c4633M c4633S 1) c4633t.values = true := by
  decide +kernel
noncomputable def c4633 : VerifiedNonhalting4 := ⟨c4633M,
  GhostNGram.check_neverHalts c4633M c4633S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4633t_closed)⟩
noncomputable def c4634M : Machine 4 := unpackMachine4 23957443477
noncomputable def c4634t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0fccce33cc33200c033c0304cf2
noncomputable def c4634S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c4634t⟩
theorem c4634t_closed : every (GhostNGram.checkLocal c4634M c4634S 1) c4634t.values = true := by
  decide +kernel
noncomputable def c4634 : VerifiedNonhalting4 := ⟨c4634M,
  GhostNGram.check_neverHalts c4634M c4634S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4634t_closed)⟩
noncomputable def c4635M : Machine 4 := unpackMachine4 23957443497
noncomputable def c4635t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3c3f3338cf303040300cf0332
noncomputable def c4635S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c4635t⟩
theorem c4635t_closed : every (GhostNGram.checkLocal c4635M c4635S 1) c4635t.values = true := by
  decide +kernel
noncomputable def c4635 : VerifiedNonhalting4 := ⟨c4635M,
  GhostNGram.check_neverHalts c4635M c4635S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4635t_closed)⟩
noncomputable def c4636M : Machine 4 := unpackMachine4 23957443537
noncomputable def c4636t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3ffffff0fccf33fcff3f33383c10cc833c00c00f00304fce
noncomputable def c4636S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4636t⟩
theorem c4636t_closed : every (GhostNGram.checkLocal c4636M c4636S 1) c4636t.values = true := by
  decide +kernel
noncomputable def c4636 : VerifiedNonhalting4 := ⟨c4636M,
  GhostNGram.check_neverHalts c4636M c4636S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4636t_closed)⟩
noncomputable def c4637M : Machine 4 := unpackMachine4 23957443557
noncomputable def c4637t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcfccf3f0fc33200c033c0304cce
noncomputable def c4637S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c4637t⟩
theorem c4637t_closed : every (GhostNGram.checkLocal c4637M c4637S 1) c4637t.values = true := by
  decide +kernel
noncomputable def c4637 : VerifiedNonhalting4 := ⟨c4637M,
  GhostNGram.check_neverHalts c4637M c4637S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4637t_closed)⟩
noncomputable def c4638M : Machine 4 := unpackMachine4 23957443577
noncomputable def c4638t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf3ffcfcc3f3338cf3f0fc33203c833c00c033003040ce
noncomputable def c4638S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c4638t⟩
theorem c4638t_closed : every (GhostNGram.checkLocal c4638M c4638S 1) c4638t.values = true := by
  decide +kernel
noncomputable def c4638 : VerifiedNonhalting4 := ⟨c4638M,
  GhostNGram.check_neverHalts c4638M c4638S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4638t_closed)⟩
noncomputable def c4639M : Machine 4 := unpackMachine4 23957443597
noncomputable def c4639t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf3ffcfcc3f03cccf3f0fc332033833c00c03300304cce
noncomputable def c4639S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c4639t⟩
theorem c4639t_closed : every (GhostNGram.checkLocal c4639M c4639S 1) c4639t.values = true := by
  decide +kernel
noncomputable def c4639 : VerifiedNonhalting4 := ⟨c4639M,
  GhostNGram.check_neverHalts c4639M c4639S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4639t_closed)⟩
noncomputable def c4640M : Machine 4 := unpackMachine4 23960691217
noncomputable def c4640t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcfccf3f0fc33200c00c10c34cce
noncomputable def c4640S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c4640t⟩
theorem c4640t_closed : every (GhostNGram.checkLocal c4640M c4640S 1) c4640t.values = true := by
  decide +kernel
noncomputable def c4640 : VerifiedNonhalting4 := ⟨c4640M,
  GhostNGram.check_neverHalts c4640M c4640S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4640t_closed)⟩
noncomputable def c4641M : Machine 4 := unpackMachine4 23960771217
noncomputable def c4641t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3ffffff0fccf33fcff3f333833d0cc80c100c00f00f04fce
noncomputable def c4641S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4641t⟩
theorem c4641t_closed : every (GhostNGram.checkLocal c4641M c4641S 1) c4641t.values = true := by
  decide +kernel
noncomputable def c4641 : VerifiedNonhalting4 := ⟨c4641M,
  GhostNGram.check_neverHalts c4641M c4641S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4641t_closed)⟩
noncomputable def c4642M : Machine 4 := unpackMachine4 23973443257
noncomputable def c4642t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33cfc3f33fbcfef0ccc32f0cb00100c3c0c0304332
noncomputable def c4642S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4642t⟩
theorem c4642t_closed : every (GhostNGram.checkLocal c4642M c4642S 1) c4642t.values = true := by
  decide +kernel
noncomputable def c4642 : VerifiedNonhalting4 := ⟨c4642M,
  GhostNGram.check_neverHalts c4642M c4642S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4642t_closed)⟩
noncomputable def c4643M : Machine 4 := unpackMachine4 23973443277
noncomputable def c4643t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0fccf3f3ccc3333fbcfef0ccf320ccb332c304030f0300c1c0cbf32
noncomputable def c4643S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4643t⟩
theorem c4643t_closed : every (GhostNGram.checkLocal c4643M c4643S 1) c4643t.values = true := by
  decide +kernel
noncomputable def c4643 : VerifiedNonhalting4 := ⟨c4643M,
  GhostNGram.check_neverHalts c4643M c4643S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4643t_closed)⟩
noncomputable def c4644M : Machine 4 := unpackMachine4 23973443337
noncomputable def c4644t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3f0cc8cfe33cfc0c00c000c30300c1
noncomputable def c4644S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c4644t⟩
theorem c4644t_closed : every (GhostNGram.checkLocal c4644M c4644S 1) c4644t.values = true := by
  decide +kernel
noncomputable def c4644 : VerifiedNonhalting4 := ⟨c4644M,
  GhostNGram.check_neverHalts c4644M c4644S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4644t_closed)⟩
noncomputable def c4645M : Machine 4 := unpackMachine4 23973443477
noncomputable def c4645t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0ffcfef0cccf3f0c833200c3c3c0304cfe
noncomputable def c4645S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4645t⟩
theorem c4645t_closed : every (GhostNGram.checkLocal c4645M c4645S 1) c4645t.values = true := by
  decide +kernel
noncomputable def c4645 : VerifiedNonhalting4 := ⟨c4645M,
  GhostNGram.check_neverHalts c4645M c4645S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4645t_closed)⟩
noncomputable def c4646M : Machine 4 := unpackMachine4 23973443537
noncomputable def c4646tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc10ff0ffcfff0cfc00c03f0f0f3cfc
noncomputable def c4646tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffffc3ff3fccf30cc8cfe3ff8ff3
noncomputable def c4646t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c4646tl c4646tr
noncomputable def c4646S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4646t⟩
theorem c4646tl_closed : every (GhostNGram.checkLocal c4646M c4646S 1) c4646tl.values = true := by
  decide +kernel
theorem c4646tr_closed : every (GhostNGram.checkLocal c4646M c4646S 1) c4646tr.values = true := by
  decide +kernel
theorem c4646t_closed : every (GhostNGram.checkLocal c4646M c4646S 1) c4646t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c4646tl c4646tr (by decide +kernel) c4646tl_closed c4646tr_closed
noncomputable def c4646 : VerifiedNonhalting4 := ⟨c4646M,
  GhostNGram.check_neverHalts c4646M c4646S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4646t_closed)⟩
noncomputable def c4647M : Machine 4 := unpackMachine4 23976651217
noncomputable def c4647t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33cfc3f33f8f3efcfbcfe0ccbcc1f0340c100c3030330433e
noncomputable def c4647S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4647t⟩
theorem c4647t_closed : every (GhostNGram.checkLocal c4647M c4647S 1) c4647t.values = true := by
  decide +kernel
noncomputable def c4647 : VerifiedNonhalting4 := ⟨c4647M,
  GhostNGram.check_neverHalts c4647M c4647S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4647t_closed)⟩
noncomputable def c4648M : Machine 4 := unpackMachine4 23989443237
noncomputable def c4648t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3f0cc8cfe33cc3cc00c000c03300c1
noncomputable def c4648S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c4648t⟩
theorem c4648t_closed : every (GhostNGram.checkLocal c4648M c4648S 1) c4648t.values = true := by
  decide +kernel
noncomputable def c4648 : VerifiedNonhalting4 := ⟨c4648M,
  GhostNGram.check_neverHalts c4648M c4648S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4648t_closed)⟩
noncomputable def c4649M : Machine 4 := unpackMachine4 23989443277
noncomputable def c4649t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ffff0ffcff33cc3fe3ff8ff303f83c10cc83cc00c03f00304cfe
noncomputable def c4649S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4649t⟩
theorem c4649t_closed : every (GhostNGram.checkLocal c4649M c4649S 1) c4649t.values = true := by
  decide +kernel
noncomputable def c4649 : VerifiedNonhalting4 := ⟨c4649M,
  GhostNGram.check_neverHalts c4649M c4649S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4649t_closed)⟩
noncomputable def c4650M : Machine 4 := unpackMachine4 23989443297
noncomputable def c4650tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fe0cc83f233f80c100c03f00f303c1
noncomputable def c4650tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3fc3ff3ffc0ff33ccff3f0fccff
noncomputable def c4650t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4094) c4650tl c4650tr
noncomputable def c4650S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4650t⟩
theorem c4650tl_closed : every (GhostNGram.checkLocal c4650M c4650S 1) c4650tl.values = true := by
  decide +kernel
theorem c4650tr_closed : every (GhostNGram.checkLocal c4650M c4650S 1) c4650tr.values = true := by
  decide +kernel
theorem c4650t_closed : every (GhostNGram.checkLocal c4650M c4650S 1) c4650t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4094) c4650tl c4650tr (by decide +kernel) c4650tl_closed c4650tr_closed
noncomputable def c4650 : VerifiedNonhalting4 := ⟨c4650M,
  GhostNGram.check_neverHalts c4650M c4650S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4650t_closed)⟩
noncomputable def c4651M : Machine 4 := unpackMachine4 23989443337
noncomputable def c4651t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cffffffc3f33ccff3fcfc33233f83cc00c03300304ffe
noncomputable def c4651S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4651t⟩
theorem c4651t_closed : every (GhostNGram.checkLocal c4651M c4651S 1) c4651t.values = true := by
  decide +kernel
noncomputable def c4651 : VerifiedNonhalting4 := ⟨c4651M,
  GhostNGram.check_neverHalts c4651M c4651S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4651t_closed)⟩
noncomputable def c4652M : Machine 4 := unpackMachine4 23989443377
noncomputable def c4652t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfffffccf33fcfc3f0cc8cfe00c03cc0304ffe
noncomputable def c4652S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4652t⟩
theorem c4652t_closed : every (GhostNGram.checkLocal c4652M c4652S 1) c4652t.values = true := by
  decide +kernel
noncomputable def c4652 : VerifiedNonhalting4 := ⟨c4652M,
  GhostNGram.check_neverHalts c4652M c4652S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4652t_closed)⟩
noncomputable def c4653M : Machine 4 := unpackMachine4 23989443397
noncomputable def c4653t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3fffff33ccff3f0fccfe3ff80c100c03cc0cc8333
noncomputable def c4653S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4653t⟩
theorem c4653t_closed : every (GhostNGram.checkLocal c4653M c4653S 1) c4653t.values = true := by
  decide +kernel
noncomputable def c4653 : VerifiedNonhalting4 := ⟨c4653M,
  GhostNGram.check_neverHalts c4653M c4653S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4653t_closed)⟩
noncomputable def c4654M : Machine 4 := unpackMachine4 23989443477
noncomputable def c4654t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3c3f33f8cf303040300ff0332
noncomputable def c4654S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c4654t⟩
theorem c4654t_closed : every (GhostNGram.checkLocal c4654M c4654S 1) c4654t.values = true := by
  decide +kernel
noncomputable def c4654 : VerifiedNonhalting4 := ⟨c4654M,
  GhostNGram.check_neverHalts c4654M c4654S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4654t_closed)⟩
noncomputable def c4655M : Machine 4 := unpackMachine4 23989443497
noncomputable def c4655t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffffcff3fffc3f33ccff333fc3fe0cc8cfe03040300fc03fc0f04ffe
noncomputable def c4655S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4655t⟩
theorem c4655t_closed : every (GhostNGram.checkLocal c4655M c4655S 1) c4655t.values = true := by
  decide +kernel
noncomputable def c4655 : VerifiedNonhalting4 := ⟨c4655M,
  GhostNGram.check_neverHalts c4655M c4655S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4655t_closed)⟩
noncomputable def c4656M : Machine 4 := unpackMachine4 23989443537
noncomputable def c4656t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cfffffcff33ff8cf3f0fc3c10cc83fc00c03f00304cfe
noncomputable def c4656S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4656t⟩
theorem c4656t_closed : every (GhostNGram.checkLocal c4656M c4656S 1) c4656t.values = true := by
  decide +kernel
noncomputable def c4656 : VerifiedNonhalting4 := ⟨c4656M,
  GhostNGram.check_neverHalts c4656M c4656S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4656t_closed)⟩
noncomputable def c4657M : Machine 4 := unpackMachine4 23989443557
noncomputable def c4657t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3fffff33ccff3f0fc33233f80c100c03fc0f04ffe
noncomputable def c4657S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4657t⟩
theorem c4657t_closed : every (GhostNGram.checkLocal c4657M c4657S 1) c4657t.values = true := by
  decide +kernel
noncomputable def c4657 : VerifiedNonhalting4 := ⟨c4657M,
  GhostNGram.check_neverHalts c4657M c4657S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4657t_closed)⟩
noncomputable def c4658M : Machine 4 := unpackMachine4 23989443577
noncomputable def c4658tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33f83320fc80c100c03f00ff03c1
noncomputable def c4658tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffffcff3fffc3f3ff8cf33fcccff
noncomputable def c4658t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1022) c4658tl c4658tr
noncomputable def c4658S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4658t⟩
theorem c4658tl_closed : every (GhostNGram.checkLocal c4658M c4658S 1) c4658tl.values = true := by
  decide +kernel
theorem c4658tr_closed : every (GhostNGram.checkLocal c4658M c4658S 1) c4658tr.values = true := by
  decide +kernel
theorem c4658t_closed : every (GhostNGram.checkLocal c4658M c4658S 1) c4658t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1022) c4658tl c4658tr (by decide +kernel) c4658tl_closed c4658tr_closed
noncomputable def c4658 : VerifiedNonhalting4 := ⟨c4658M,
  GhostNGram.check_neverHalts c4658M c4658S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4658t_closed)⟩
noncomputable def c4659M : Machine 4 := unpackMachine4 23989443597
noncomputable def c4659tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff833233f80c100c03f00ff03c1
noncomputable def c4659tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffffcff3fffc3f33cc3f33fcccff
noncomputable def c4659t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4094) c4659tl c4659tr
noncomputable def c4659S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4659t⟩
theorem c4659tl_closed : every (GhostNGram.checkLocal c4659M c4659S 1) c4659tl.values = true := by
  decide +kernel
theorem c4659tr_closed : every (GhostNGram.checkLocal c4659M c4659S 1) c4659tr.values = true := by
  decide +kernel
theorem c4659t_closed : every (GhostNGram.checkLocal c4659M c4659S 1) c4659t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4094) c4659tl c4659tr (by decide +kernel) c4659tl_closed c4659tr_closed
noncomputable def c4659 : VerifiedNonhalting4 := ⟨c4659M,
  GhostNGram.check_neverHalts c4659M c4659S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4659t_closed)⟩
noncomputable def c4660M : Machine 4 := unpackMachine4 23992691217
noncomputable def c4660t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cffffffc3f33ccff3fcfc33233f80c100c03300f34ffe
noncomputable def c4660S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4660t⟩
theorem c4660t_closed : every (GhostNGram.checkLocal c4660M c4660S 1) c4660t.values = true := by
  decide +kernel
noncomputable def c4660 : VerifiedNonhalting4 := ⟨c4660M,
  GhostNGram.check_neverHalts c4660M c4660S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4660t_closed)⟩
noncomputable def c4661M : Machine 4 := unpackMachine4 23992771217
noncomputable def c4661t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cfffffcff33ff8cf3f0fc3fd0cc80c100c03f00f04cfe
noncomputable def c4661S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4661t⟩
theorem c4661t_closed : every (GhostNGram.checkLocal c4661M c4661S 1) c4661t.values = true := by
  decide +kernel
noncomputable def c4661 : VerifiedNonhalting4 := ⟨c4661M,
  GhostNGram.check_neverHalts c4661M c4661S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4661t_closed)⟩
noncomputable def c4662M : Machine 4 := unpackMachine4 1029467257
noncomputable def c4662t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xcf30cc800e03040300f300cd
noncomputable def c4662S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c4662t⟩
theorem c4662t_closed : every (GhostNGram.checkLocal c4662M c4662S 1) c4662t.values = true := by
  decide +kernel
noncomputable def c4662 : VerifiedNonhalting4 := ⟨c4662M,
  GhostNGram.check_neverHalts c4662M c4662S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4662t_closed)⟩
noncomputable def c4663M : Machine 4 := unpackMachine4 1032667257
noncomputable def c4663t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30cccf300c833200380c100343cc00c00cc00040cd
noncomputable def c4663S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c4663t⟩
theorem c4663t_closed : every (GhostNGram.checkLocal c4663M c4663S 1) c4663t.values = true := by
  decide +kernel
noncomputable def c4663 : VerifiedNonhalting4 := ⟨c4663M,
  GhostNGram.check_neverHalts c4663M c4663S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4663t_closed)⟩
noncomputable def c4664M : Machine 4 := unpackMachine4 1035867257
noncomputable def c4664t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3333cc0320cc800e030400d00c00cc0f300cd
noncomputable def c4664S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c4664t⟩
theorem c4664t_closed : every (GhostNGram.checkLocal c4664M c4664S 1) c4664t.values = true := by
  decide +kernel
noncomputable def c4664 : VerifiedNonhalting4 := ⟨c4664M,
  GhostNGram.check_neverHalts c4664M c4664S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4664t_closed)⟩
noncomputable def c4665M : Machine 4 := unpackMachine4 1045467257
noncomputable def c4665t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xcf30cc800e03040300f300cd
noncomputable def c4665S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c4665t⟩
theorem c4665t_closed : every (GhostNGram.checkLocal c4665M c4665S 1) c4665t.values = true := by
  decide +kernel
noncomputable def c4665 : VerifiedNonhalting4 := ⟨c4665M,
  GhostNGram.check_neverHalts c4665M c4665S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4665t_closed)⟩
noncomputable def c4666M : Machine 4 := unpackMachine4 1048667257
noncomputable def c4666t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30cccf300c833200380c100343cc00c00cc00040cd
noncomputable def c4666S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c4666t⟩
theorem c4666t_closed : every (GhostNGram.checkLocal c4666M c4666S 1) c4666t.values = true := by
  decide +kernel
noncomputable def c4666 : VerifiedNonhalting4 := ⟨c4666M,
  GhostNGram.check_neverHalts c4666M c4666S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4666t_closed)⟩
noncomputable def c4667M : Machine 4 := unpackMachine4 1051867257
noncomputable def c4667t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3333cc0320cc800e030400d00c00cc0f300cd
noncomputable def c4667S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c4667t⟩
theorem c4667t_closed : every (GhostNGram.checkLocal c4667M c4667S 1) c4667t.values = true := by
  decide +kernel
noncomputable def c4667 : VerifiedNonhalting4 := ⟨c4667M,
  GhostNGram.check_neverHalts c4667M c4667S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4667t_closed)⟩
noncomputable def c4668M : Machine 4 := unpackMachine4 1055067257
noncomputable def c4668t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3fcc33333cc3ce0c380ce00cc33203343cd030403003c03cc0f0400e
noncomputable def c4668S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c4668t⟩
theorem c4668t_closed : every (GhostNGram.checkLocal c4668M c4668S 1) c4668t.values = true := by
  decide +kernel
noncomputable def c4668 : VerifiedNonhalting4 := ⟨c4668M,
  GhostNGram.check_neverHalts c4668M c4668S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4668t_closed)⟩
noncomputable def c4669M : Machine 4 := unpackMachine4 1061467257
noncomputable def c4669t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33cc33200f80c100c0c300f300cd
noncomputable def c4669S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c4669t⟩
theorem c4669t_closed : every (GhostNGram.checkLocal c4669M c4669S 1) c4669t.values = true := by
  decide +kernel
noncomputable def c4669 : VerifiedNonhalting4 := ⟨c4669M,
  GhostNGram.check_neverHalts c4669M c4669S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4669t_closed)⟩
noncomputable def c4670M : Machine 4 := unpackMachine4 1064667257
noncomputable def c4670t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33cc33200f80c100c03cc30040cd
noncomputable def c4670S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c4670t⟩
theorem c4670t_closed : every (GhostNGram.checkLocal c4670M c4670S 1) c4670t.values = true := by
  decide +kernel
noncomputable def c4670 : VerifiedNonhalting4 := ⟨c4670M,
  GhostNGram.check_neverHalts c4670M c4670S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4670t_closed)⟩
noncomputable def c4671M : Machine 4 := unpackMachine4 1067867257
noncomputable def c4671tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xdc034fcc03070c133303cc00c00ccc3333cc
noncomputable def c4671tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf3f3cc03e30cfc330ccb332c33403230c8f32
noncomputable def c4671t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c4671tl c4671tr
noncomputable def c4671S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c4671t⟩
theorem c4671tl_closed : every (GhostNGram.checkLocal c4671M c4671S 1) c4671tl.values = true := by
  decide +kernel
theorem c4671tr_closed : every (GhostNGram.checkLocal c4671M c4671S 1) c4671tr.values = true := by
  decide +kernel
theorem c4671t_closed : every (GhostNGram.checkLocal c4671M c4671S 1) c4671t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c4671tl c4671tr (by decide +kernel) c4671tl_closed c4671tr_closed
noncomputable def c4671 : VerifiedNonhalting4 := ⟨c4671M,
  GhostNGram.check_neverHalts c4671M c4671S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4671t_closed)⟩
noncomputable def c4672M : Machine 4 := unpackMachine4 1071067257
noncomputable def c4672t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3333cc0320cc803e030400d00c00cc0f300cd
noncomputable def c4672S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c4672t⟩
theorem c4672t_closed : every (GhostNGram.checkLocal c4672M c4672S 1) c4672t.values = true := by
  decide +kernel
noncomputable def c4672 : VerifiedNonhalting4 := ⟨c4672M,
  GhostNGram.check_neverHalts c4672M c4672S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4672t_closed)⟩
noncomputable def c4673M : Machine 4 := unpackMachine4 1077467257
noncomputable def c4673t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33ccff303f833200f83fe03340c10f043f000c00f00f303cd
noncomputable def c4673S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c4673t⟩
theorem c4673t_closed : every (GhostNGram.checkLocal c4673M c4673S 1) c4673t.values = true := by
  decide +kernel
noncomputable def c4673 : VerifiedNonhalting4 := ⟨c4673M,
  GhostNGram.check_neverHalts c4673M c4673S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4673t_closed)⟩
noncomputable def c4674M : Machine 4 := unpackMachine4 1080667257
noncomputable def c4674t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xcf30cc803e03040300f300cd
noncomputable def c4674S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c4674t⟩
theorem c4674t_closed : every (GhostNGram.checkLocal c4674M c4674S 1) c4674t.values = true := by
  decide +kernel
noncomputable def c4674 : VerifiedNonhalting4 := ⟨c4674M,
  GhostNGram.check_neverHalts c4674M c4674S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4674t_closed)⟩
noncomputable def c4675M : Machine 4 := unpackMachine4 1087067257
noncomputable def c4675t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xff333cc3f30ff803e03f80f30f343c103343cc00c03f00304332
noncomputable def c4675S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c4675t⟩
theorem c4675t_closed : every (GhostNGram.checkLocal c4675M c4675S 1) c4675t.values = true := by
  decide +kernel
noncomputable def c4675 : VerifiedNonhalting4 := ⟨c4675M,
  GhostNGram.check_neverHalts c4675M c4675S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4675t_closed)⟩
noncomputable def c4676M : Machine 4 := unpackMachine4 15106275257
noncomputable def c4676t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc33233cc0c100c0c300f300cd
noncomputable def c4676S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c4676t⟩
theorem c4676t_closed : every (GhostNGram.checkLocal c4676M c4676S 1) c4676t.values = true := by
  decide +kernel
noncomputable def c4676 : VerifiedNonhalting4 := ⟨c4676M,
  GhostNGram.check_neverHalts c4676M c4676S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4676t_closed)⟩
noncomputable def c4677M : Machine 4 := unpackMachine4 1035939257
noncomputable def c4677tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf4c3df0040c1c3073cc3f330cc00c00cc0f30c01
noncomputable def c4677tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33cfcf3c038c0e30cf3323ccb032c3f40320cc800e
noncomputable def c4677t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c4677tl c4677tr
noncomputable def c4677S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c4677t⟩
theorem c4677tl_closed : every (GhostNGram.checkLocal c4677M c4677S 1) c4677tl.values = true := by
  decide +kernel
theorem c4677tr_closed : every (GhostNGram.checkLocal c4677M c4677S 1) c4677tr.values = true := by
  decide +kernel
theorem c4677t_closed : every (GhostNGram.checkLocal c4677M c4677S 1) c4677t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c4677tl c4677tr (by decide +kernel) c4677tl_closed c4677tr_closed
noncomputable def c4677 : VerifiedNonhalting4 := ⟨c4677M,
  GhostNGram.check_neverHalts c4677M c4677S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4677t_closed)⟩
noncomputable def c4678M : Machine 4 := unpackMachine4 1067939257
noncomputable def c4678tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30f40fdc307c01030703dff333cc3f33ccc00c0ccc0f30c01
noncomputable def c4678tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcf3f3cfc3ec0f8c3ef0ccf32fcc833230cbc32ccc803e
noncomputable def c4678t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c4678tl c4678tr
noncomputable def c4678S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4678t⟩
theorem c4678tl_closed : every (GhostNGram.checkLocal c4678M c4678S 1) c4678tl.values = true := by
  decide +kernel
theorem c4678tr_closed : every (GhostNGram.checkLocal c4678M c4678S 1) c4678tr.values = true := by
  decide +kernel
theorem c4678t_closed : every (GhostNGram.checkLocal c4678M c4678S 1) c4678t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c4678tl c4678tr (by decide +kernel) c4678tl_closed c4678tr_closed
noncomputable def c4678 : VerifiedNonhalting4 := ⟨c4678M,
  GhostNGram.check_neverHalts c4678M c4678S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4678t_closed)⟩
noncomputable def c4679M : Machine 4 := unpackMachine4 1029547257
noncomputable def c4679tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf330cc33303cc0fc300c00c303003c00cc
noncomputable def c4679tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfdcf0403dc0f4cc100040c1c3043c1
noncomputable def c4679tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4044) c4679tll c4679tlr
noncomputable def c4679trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0e0ccb3323ccb0320ff73fd00c8c32
noncomputable def c4679trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff333cfcf33fccc33cc38cce3f3bc33
noncomputable def c4679tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 782) c4679trl c4679trr
noncomputable def c4679t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c4679tl c4679tr
noncomputable def c4679S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c4679t⟩
theorem c4679tll_closed : every (GhostNGram.checkLocal c4679M c4679S 1) c4679tll.values = true := by
  decide +kernel
theorem c4679tlr_closed : every (GhostNGram.checkLocal c4679M c4679S 1) c4679tlr.values = true := by
  decide +kernel
theorem c4679tl_closed : every (GhostNGram.checkLocal c4679M c4679S 1) c4679tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4044) c4679tll c4679tlr (by decide +kernel) c4679tll_closed c4679tlr_closed
theorem c4679trl_closed : every (GhostNGram.checkLocal c4679M c4679S 1) c4679trl.values = true := by
  decide +kernel
theorem c4679trr_closed : every (GhostNGram.checkLocal c4679M c4679S 1) c4679trr.values = true := by
  decide +kernel
theorem c4679tr_closed : every (GhostNGram.checkLocal c4679M c4679S 1) c4679tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 782) c4679trl c4679trr (by decide +kernel) c4679trl_closed c4679trr_closed
theorem c4679t_closed : every (GhostNGram.checkLocal c4679M c4679S 1) c4679t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c4679tl c4679tr (by decide +kernel) c4679tl_closed c4679tr_closed
noncomputable def c4679 : VerifiedNonhalting4 := ⟨c4679M,
  GhostNGram.check_neverHalts c4679M c4679S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4679t_closed)⟩
noncomputable def c4680M : Machine 4 := unpackMachine4 1032747257
noncomputable def c4680tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303dc0040c1c3073cc00c0ccc0f30fcc
noncomputable def c4680tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf3303bc3333cf332c3f4c320cc8f32
noncomputable def c4680t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c4680tl c4680tr
noncomputable def c4680S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c4680t⟩
theorem c4680tl_closed : every (GhostNGram.checkLocal c4680M c4680S 1) c4680tl.values = true := by
  decide +kernel
theorem c4680tr_closed : every (GhostNGram.checkLocal c4680M c4680S 1) c4680tr.values = true := by
  decide +kernel
theorem c4680t_closed : every (GhostNGram.checkLocal c4680M c4680S 1) c4680t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c4680tl c4680tr (by decide +kernel) c4680tl_closed c4680tr_closed
noncomputable def c4680 : VerifiedNonhalting4 := ⟨c4680M,
  GhostNGram.check_neverHalts c4680M c4680S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4680t_closed)⟩
noncomputable def c4681M : Machine 4 := unpackMachine4 1035947257
noncomputable def c4681tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3dc0f4fcc03070c133303cc00c00ccc3333cc
noncomputable def c4681tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf3f3ccc0e30cfc330ccb332c3f703230c8f32
noncomputable def c4681t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c4681tl c4681tr
noncomputable def c4681S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c4681t⟩
theorem c4681tl_closed : every (GhostNGram.checkLocal c4681M c4681S 1) c4681tl.values = true := by
  decide +kernel
theorem c4681tr_closed : every (GhostNGram.checkLocal c4681M c4681S 1) c4681tr.values = true := by
  decide +kernel
theorem c4681t_closed : every (GhostNGram.checkLocal c4681M c4681S 1) c4681t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c4681tl c4681tr (by decide +kernel) c4681tl_closed c4681tr_closed
noncomputable def c4681 : VerifiedNonhalting4 := ⟨c4681M,
  GhostNGram.check_neverHalts c4681M c4681S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4681t_closed)⟩
noncomputable def c4682M : Machine 4 := unpackMachine4 1045547257
noncomputable def c4682tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30c100f4001cf30fcc03070cc333300c00c000c03303cc
noncomputable def c4682tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcf3f3ccc333cc8c0ef0ccc320cc803203f70fdc0cb332
noncomputable def c4682t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12349) c4682tl c4682tr
noncomputable def c4682S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c4682t⟩
theorem c4682tl_closed : every (GhostNGram.checkLocal c4682M c4682S 1) c4682tl.values = true := by
  decide +kernel
theorem c4682tr_closed : every (GhostNGram.checkLocal c4682M c4682S 1) c4682tr.values = true := by
  decide +kernel
theorem c4682t_closed : every (GhostNGram.checkLocal c4682M c4682S 1) c4682t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12349) c4682tl c4682tr (by decide +kernel) c4682tl_closed c4682tr_closed
noncomputable def c4682 : VerifiedNonhalting4 := ⟨c4682M,
  GhostNGram.check_neverHalts c4682M c4682S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4682t_closed)⟩
noncomputable def c4683M : Machine 4 := unpackMachine4 1048747257
noncomputable def c4683tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303d03070c100f73cc00c0ccc0f30fcc
noncomputable def c4683tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf3303bc3333cf332c3f4c320cc8f32
noncomputable def c4683t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c4683tl c4683tr
noncomputable def c4683S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c4683t⟩
theorem c4683tl_closed : every (GhostNGram.checkLocal c4683M c4683S 1) c4683tl.values = true := by
  decide +kernel
theorem c4683tr_closed : every (GhostNGram.checkLocal c4683M c4683S 1) c4683tr.values = true := by
  decide +kernel
theorem c4683t_closed : every (GhostNGram.checkLocal c4683M c4683S 1) c4683t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c4683tl c4683tr (by decide +kernel) c4683tl_closed c4683tr_closed
noncomputable def c4683 : VerifiedNonhalting4 := ⟨c4683M,
  GhostNGram.check_neverHalts c4683M c4683S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4683t_closed)⟩
noncomputable def c4684M : Machine 4 := unpackMachine4 1051947257
noncomputable def c4684tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfdc3f403d03070c1c0f43cccf330cc00c00cc3330fcc
noncomputable def c4684tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33cfcf33038c33f0ccf320038332c0c8c32cccb00e
noncomputable def c4684t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c4684tl c4684tr
noncomputable def c4684S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c4684t⟩
theorem c4684tl_closed : every (GhostNGram.checkLocal c4684M c4684S 1) c4684tl.values = true := by
  decide +kernel
theorem c4684tr_closed : every (GhostNGram.checkLocal c4684M c4684S 1) c4684tr.values = true := by
  decide +kernel
theorem c4684t_closed : every (GhostNGram.checkLocal c4684M c4684S 1) c4684t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c4684tl c4684tr (by decide +kernel) c4684tl_closed c4684tr_closed
noncomputable def c4684 : VerifiedNonhalting4 := ⟨c4684M,
  GhostNGram.check_neverHalts c4684M c4684S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4684t_closed)⟩
noncomputable def c4685M : Machine 4 := unpackMachine4 1061547257
noncomputable def c4685t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3e33cfcfd0cc8c3e03040fd00c3c300f30cfd
noncomputable def c4685S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4685t⟩
theorem c4685t_closed : every (GhostNGram.checkLocal c4685M c4685S 1) c4685t.values = true := by
  decide +kernel
noncomputable def c4685 : VerifiedNonhalting4 := ⟨c4685M,
  GhostNGram.check_neverHalts c4685M c4685S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4685t_closed)⟩
noncomputable def c4686M : Machine 4 := unpackMachine4 1064747257
noncomputable def c4686t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33cc33230f80c100c03ccf0040fd
noncomputable def c4686S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c4686t⟩
theorem c4686t_closed : every (GhostNGram.checkLocal c4686M c4686S 1) c4686t.values = true := by
  decide +kernel
noncomputable def c4686 : VerifiedNonhalting4 := ⟨c4686M,
  GhostNGram.check_neverHalts c4686M c4686S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4686t_closed)⟩
noncomputable def c4687M : Machine 4 := unpackMachine4 1067947257
noncomputable def c4687tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x303d03f7fcc03070c10f333cc00c0cccf330fcc
noncomputable def c4687tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3ccc3ef0cccf3ccc8f3230cbc320ccbf32
noncomputable def c4687t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c4687tl c4687tr
noncomputable def c4687S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4687t⟩
theorem c4687tl_closed : every (GhostNGram.checkLocal c4687M c4687S 1) c4687tl.values = true := by
  decide +kernel
theorem c4687tr_closed : every (GhostNGram.checkLocal c4687M c4687S 1) c4687tr.values = true := by
  decide +kernel
theorem c4687t_closed : every (GhostNGram.checkLocal c4687M c4687S 1) c4687t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c4687tl c4687tr (by decide +kernel) c4687tl_closed c4687tr_closed
noncomputable def c4687 : VerifiedNonhalting4 := ⟨c4687M,
  GhostNGram.check_neverHalts c4687M c4687S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4687t_closed)⟩
noncomputable def c4688M : Machine 4 := unpackMachine4 1071147257
noncomputable def c4688tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfd03070c1c0f73cc00c0ccc0f30fcc
noncomputable def c4688tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3cfc3333ccf3230c8332ccc8c3e
noncomputable def c4688t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c4688tl c4688tr
noncomputable def c4688S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c4688t⟩
theorem c4688tl_closed : every (GhostNGram.checkLocal c4688M c4688S 1) c4688tl.values = true := by
  decide +kernel
theorem c4688tr_closed : every (GhostNGram.checkLocal c4688M c4688S 1) c4688tr.values = true := by
  decide +kernel
theorem c4688t_closed : every (GhostNGram.checkLocal c4688M c4688S 1) c4688t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c4688tl c4688tr (by decide +kernel) c4688tl_closed c4688tr_closed
noncomputable def c4688 : VerifiedNonhalting4 := ⟨c4688M,
  GhostNGram.check_neverHalts c4688M c4688S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4688t_closed)⟩
noncomputable def c4689M : Machine 4 := unpackMachine4 1077547257
noncomputable def c4689tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf4fcc03070c133303cc00c00ccc3333cc
noncomputable def c4689tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3ccc3ef0cccf30ccb33203f70fd30c8f32
noncomputable def c4689t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12349) c4689tl c4689tr
noncomputable def c4689S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c4689t⟩
theorem c4689tl_closed : every (GhostNGram.checkLocal c4689M c4689S 1) c4689tl.values = true := by
  decide +kernel
theorem c4689tr_closed : every (GhostNGram.checkLocal c4689M c4689S 1) c4689tr.values = true := by
  decide +kernel
theorem c4689t_closed : every (GhostNGram.checkLocal c4689M c4689S 1) c4689t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12349) c4689tl c4689tr (by decide +kernel) c4689tl_closed c4689tr_closed
noncomputable def c4689 : VerifiedNonhalting4 := ⟨c4689M,
  GhostNGram.check_neverHalts c4689M c4689S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4689t_closed)⟩
noncomputable def c4690M : Machine 4 := unpackMachine4 1080747257
noncomputable def c4690t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xcf30cc8c3e03040300f300fd
noncomputable def c4690S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c4690t⟩
theorem c4690t_closed : every (GhostNGram.checkLocal c4690M c4690S 1) c4690t.values = true := by
  decide +kernel
noncomputable def c4690 : VerifiedNonhalting4 := ⟨c4690M,
  GhostNGram.check_neverHalts c4690M c4690S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4690t_closed)⟩
noncomputable def c4691M : Machine 4 := unpackMachine4 4866355257
noncomputable def c4691tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3d3f300c1c3043cc00c00ccc3333cc
noncomputable def c4691tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0f30cccf3f3cf332c3f70320cc8f32
noncomputable def c4691t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c4691tl c4691tr
noncomputable def c4691S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c4691t⟩
theorem c4691tl_closed : every (GhostNGram.checkLocal c4691M c4691S 1) c4691tl.values = true := by
  decide +kernel
theorem c4691tr_closed : every (GhostNGram.checkLocal c4691M c4691S 1) c4691tr.values = true := by
  decide +kernel
theorem c4691t_closed : every (GhostNGram.checkLocal c4691M c4691S 1) c4691t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c4691tl c4691tr (by decide +kernel) c4691tl_closed c4691tr_closed
noncomputable def c4691 : VerifiedNonhalting4 := ⟨c4691M,
  GhostNGram.check_neverHalts c4691M c4691S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4691t_closed)⟩
noncomputable def c4692M : Machine 4 := unpackMachine4 17666355257
noncomputable def c4692tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc30403d3f33fcc0307ccc0f330cc00c00cc33333cc
noncomputable def c4692tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3ccc3f30cfc3333cf3323ccbc3203f70fd0ccbf32
noncomputable def c4692t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12349) c4692tl c4692tr
noncomputable def c4692S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4692t⟩
theorem c4692tl_closed : every (GhostNGram.checkLocal c4692M c4692S 1) c4692tl.values = true := by
  decide +kernel
theorem c4692tr_closed : every (GhostNGram.checkLocal c4692M c4692S 1) c4692tr.values = true := by
  decide +kernel
theorem c4692t_closed : every (GhostNGram.checkLocal c4692M c4692S 1) c4692t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12349) c4692tl c4692tr (by decide +kernel) c4692tl_closed c4692tr_closed
noncomputable def c4692 : VerifiedNonhalting4 := ⟨c4692M,
  GhostNGram.check_neverHalts c4692M c4692S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4692t_closed)⟩
noncomputable def c4693M : Machine 4 := unpackMachine4 1029443277
noncomputable def c4693t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3333cc33200380ce0f300c100c000c0330032
noncomputable def c4693S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c4693t⟩
theorem c4693t_closed : every (GhostNGram.checkLocal c4693M c4693S 1) c4693t.values = true := by
  decide +kernel
noncomputable def c4693 : VerifiedNonhalting4 := ⟨c4693M,
  GhostNGram.check_neverHalts c4693M c4693S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4693t_closed)⟩
noncomputable def c4694M : Machine 4 := unpackMachine4 1032651277
noncomputable def c4694t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xcf30cc80ce03040300f3000d
noncomputable def c4694S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c4694t⟩
theorem c4694t_closed : every (GhostNGram.checkLocal c4694M c4694S 1) c4694t.values = true := by
  decide +kernel
noncomputable def c4694 : VerifiedNonhalting4 := ⟨c4694M,
  GhostNGram.check_neverHalts c4694M c4694S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4694t_closed)⟩
noncomputable def c4695M : Machine 4 := unpackMachine4 1032667277
noncomputable def c4695t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30cccf30cc800e03380c100343cc00c00cc0004032
noncomputable def c4695S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c4695t⟩
theorem c4695t_closed : every (GhostNGram.checkLocal c4695M c4695S 1) c4695t.values = true := by
  decide +kernel
noncomputable def c4695 : VerifiedNonhalting4 := ⟨c4695M,
  GhostNGram.check_neverHalts c4695M c4695S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4695t_closed)⟩
noncomputable def c4696M : Machine 4 := unpackMachine4 1032731277
noncomputable def c4696tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc30403d3f3000103070cc0f30c0c00c0c3003333cc
noncomputable def c4696tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33cfcf3033b0ce30cf3323ccb032c3f40320cc800e
noncomputable def c4696t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c4696tl c4696tr
noncomputable def c4696S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c4696t⟩
theorem c4696tl_closed : every (GhostNGram.checkLocal c4696M c4696S 1) c4696tl.values = true := by
  decide +kernel
theorem c4696tr_closed : every (GhostNGram.checkLocal c4696M c4696S 1) c4696tr.values = true := by
  decide +kernel
theorem c4696t_closed : every (GhostNGram.checkLocal c4696M c4696S 1) c4696t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c4696tl c4696tr (by decide +kernel) c4696tl_closed c4696tr_closed
noncomputable def c4696 : VerifiedNonhalting4 := ⟨c4696M,
  GhostNGram.check_neverHalts c4696M c4696S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4696t_closed)⟩
noncomputable def c4697M : Machine 4 := unpackMachine4 1032747277
noncomputable def c4697tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf403200040c1c3043cccf330cc00c00cc3330fcc
noncomputable def c4697tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33cfcf3c338c33f0cc00ec03b33230c83323cc80ce
noncomputable def c4697t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c4697tl c4697tr
noncomputable def c4697S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c4697t⟩
theorem c4697tl_closed : every (GhostNGram.checkLocal c4697M c4697S 1) c4697tl.values = true := by
  decide +kernel
theorem c4697tr_closed : every (GhostNGram.checkLocal c4697M c4697S 1) c4697tr.values = true := by
  decide +kernel
theorem c4697t_closed : every (GhostNGram.checkLocal c4697M c4697S 1) c4697t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c4697tl c4697tr (by decide +kernel) c4697tl_closed c4697tr_closed
noncomputable def c4697 : VerifiedNonhalting4 := ⟨c4697M,
  GhostNGram.check_neverHalts c4697M c4697S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4697t_closed)⟩
noncomputable def c4698M : Machine 4 := unpackMachine4 1032755277
noncomputable def c4698t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30cccf30cc800e03380c100f43cc00c00cc0004032
noncomputable def c4698S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c4698t⟩
theorem c4698t_closed : every (GhostNGram.checkLocal c4698M c4698S 1) c4698t.values = true := by
  decide +kernel
noncomputable def c4698 : VerifiedNonhalting4 := ⟨c4698M,
  GhostNGram.check_neverHalts c4698M c4698S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4698t_closed)⟩
noncomputable def c4699M : Machine 4 := unpackMachine4 1035843277
noncomputable def c4699t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33cc00e0338c33030403200c00cc0f30332
noncomputable def c4699S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c4699t⟩
theorem c4699t_closed : every (GhostNGram.checkLocal c4699M c4699S 1) c4699t.values = true := by
  decide +kernel
noncomputable def c4699 : VerifiedNonhalting4 := ⟨c4699M,
  GhostNGram.check_neverHalts c4699M c4699S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4699t_closed)⟩
noncomputable def c4700M : Machine 4 := unpackMachine4 2319043277
noncomputable def c4700t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xf0338cf303040300f30332
noncomputable def c4700S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c4700t⟩
theorem c4700t_closed : every (GhostNGram.checkLocal c4700M c4700S 1) c4700t.values = true := by
  decide +kernel
noncomputable def c4700 : VerifiedNonhalting4 := ⟨c4700M,
  GhostNGram.check_neverHalts c4700M c4700S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4700t_closed)⟩
noncomputable def c4701M : Machine 4 := unpackMachine4 4879043277
noncomputable def c4701tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xe0f040320cc83cc00c00f003300c1
noncomputable def c4701tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c00f033ccf30f3803330ccff3
noncomputable def c4701t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 206) c4701tl c4701tr
noncomputable def c4701S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c4701t⟩
theorem c4701tl_closed : every (GhostNGram.checkLocal c4701M c4701S 1) c4701tl.values = true := by
  decide +kernel
theorem c4701tr_closed : every (GhostNGram.checkLocal c4701M c4701S 1) c4701tr.values = true := by
  decide +kernel
theorem c4701t_closed : every (GhostNGram.checkLocal c4701M c4701S 1) c4701t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 206) c4701tl c4701tr (by decide +kernel) c4701tl_closed c4701tr_closed
noncomputable def c4701 : VerifiedNonhalting4 := ⟨c4701M,
  GhostNGram.check_neverHalts c4701M c4701S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4701t_closed)⟩
noncomputable def c4702M : Machine 4 := unpackMachine4 1061451277
noncomputable def c4702tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3040cdcf30fcc03040ccc33000c00c0c3030303cc
noncomputable def c4702tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf3f3cc0fec3f8c33ccc8f3200cb0320cc803e
noncomputable def c4702t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c4702tl c4702tr
noncomputable def c4702S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c4702t⟩
theorem c4702tl_closed : every (GhostNGram.checkLocal c4702M c4702S 1) c4702tl.values = true := by
  decide +kernel
theorem c4702tr_closed : every (GhostNGram.checkLocal c4702M c4702S 1) c4702tr.values = true := by
  decide +kernel
theorem c4702t_closed : every (GhostNGram.checkLocal c4702M c4702S 1) c4702t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c4702tl c4702tr (by decide +kernel) c4702tl_closed c4702tr_closed
noncomputable def c4702 : VerifiedNonhalting4 := ⟨c4702M,
  GhostNGram.check_neverHalts c4702M c4702S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4702t_closed)⟩
noncomputable def c4703M : Machine 4 := unpackMachine4 1061459277
noncomputable def c4703tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc30400d3f3000103070cc0f30c0c00c0c3003333cc
noncomputable def c4703tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33cfcf303fb0fe30cf3323ccb032c3340320cc803e
noncomputable def c4703t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c4703tl c4703tr
noncomputable def c4703S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c4703t⟩
theorem c4703tl_closed : every (GhostNGram.checkLocal c4703M c4703S 1) c4703tl.values = true := by
  decide +kernel
theorem c4703tr_closed : every (GhostNGram.checkLocal c4703M c4703S 1) c4703tr.values = true := by
  decide +kernel
theorem c4703t_closed : every (GhostNGram.checkLocal c4703M c4703S 1) c4703t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c4703tl c4703tr (by decide +kernel) c4703tl_closed c4703tr_closed
noncomputable def c4703 : VerifiedNonhalting4 := ⟨c4703M,
  GhostNGram.check_neverHalts c4703M c4703S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4703t_closed)⟩
noncomputable def c4704M : Machine 4 := unpackMachine4 1061467277
noncomputable def c4704tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30c103373cc3f300c103330cc00c0c3030303cc
noncomputable def c4704tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3cf0fe30cccf33cc803ec0c8332ccc80fe
noncomputable def c4704t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c4704tl c4704tr
noncomputable def c4704S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c4704t⟩
theorem c4704tl_closed : every (GhostNGram.checkLocal c4704M c4704S 1) c4704tl.values = true := by
  decide +kernel
theorem c4704tr_closed : every (GhostNGram.checkLocal c4704M c4704S 1) c4704tr.values = true := by
  decide +kernel
theorem c4704t_closed : every (GhostNGram.checkLocal c4704M c4704S 1) c4704t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c4704tl c4704tr (by decide +kernel) c4704tl_closed c4704tr_closed
noncomputable def c4704 : VerifiedNonhalting4 := ⟨c4704M,
  GhostNGram.check_neverHalts c4704M c4704S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4704t_closed)⟩
noncomputable def c4705M : Machine 4 := unpackMachine4 1061499277
noncomputable def c4705tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x5ba3c4ecf3b6e8003ae005b63ae22c016dc6b88b005b75ae22c00000073b1c00011c4ec7016e800050c0000000060156e8000180b7540026c700005713b1c
noncomputable def c4705tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x15ae196400b5711c6d000188e196416e8eb865900011ae196416ed6b5ae00000000c80416e8eb5ae005ba01d6b8016ee235ae005bb1ad6b82dd50078659
noncomputable def c4705tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 98472893152) c4705tll c4705tlr
noncomputable def c4705trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x5ba3c31ea800b0003ece00011c30e08000570c382eaac0003a9800b56b5c75b7540000e0800b0eb5c75b76c01d71d400b6235c75002d1ad71d40000064382
noncomputable def c4705trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xf1ae26cc003d6b89b3b75e01e26cc003e2389b3000e3ae26cc00b570cdf6ea8e000120c00b46b8ece002d88e3b3800b0eb8ece002d5ae3b380038003993
noncomputable def c4705tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3151164313294) c4705trl c4705trr
noncomputable def c4705t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 4031632129141) c4705tl c4705tr
noncomputable def c4705S : GhostNGram.Certificate 4 := ⟨(unpackWindows 13 3 5 0x56b88d703ae311c0078ad6b1ad475ae23500eb5c440018000), (unpackWindows 6 3 5 0x16edbb6eaac005add50000), c4705t⟩
theorem c4705tll_closed : every (GhostNGram.checkLocal c4705M c4705S 2) c4705tll.values = true := by
  decide +kernel
theorem c4705tlr_closed : every (GhostNGram.checkLocal c4705M c4705S 2) c4705tlr.values = true := by
  decide +kernel
theorem c4705tl_closed : every (GhostNGram.checkLocal c4705M c4705S 2) c4705tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 98472893152) c4705tll c4705tlr (by decide +kernel) c4705tll_closed c4705tlr_closed
theorem c4705trl_closed : every (GhostNGram.checkLocal c4705M c4705S 2) c4705trl.values = true := by
  decide +kernel
theorem c4705trr_closed : every (GhostNGram.checkLocal c4705M c4705S 2) c4705trr.values = true := by
  decide +kernel
theorem c4705tr_closed : every (GhostNGram.checkLocal c4705M c4705S 2) c4705tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3151164313294) c4705trl c4705trr (by decide +kernel) c4705trl_closed c4705trr_closed
theorem c4705t_closed : every (GhostNGram.checkLocal c4705M c4705S 2) c4705t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 4031632129141) c4705tl c4705tr (by decide +kernel) c4705tl_closed c4705tr_closed
noncomputable def c4705 : VerifiedNonhalting4 := ⟨c4705M,
  GhostNGram.check_neverHalts c4705M c4705S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4705t_closed)⟩
noncomputable def c4706M : Machine 4 := unpackMachine4 1061507277
noncomputable def c4706tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30c103373cc3f300c103330cc00c0c3030303cc
noncomputable def c4706tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3cf0fe30cccf33cc803ec0c8332ccc80fe
noncomputable def c4706t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c4706tl c4706tr
noncomputable def c4706S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c4706t⟩
theorem c4706tl_closed : every (GhostNGram.checkLocal c4706M c4706S 1) c4706tl.values = true := by
  decide +kernel
theorem c4706tr_closed : every (GhostNGram.checkLocal c4706M c4706S 1) c4706tr.values = true := by
  decide +kernel
theorem c4706t_closed : every (GhostNGram.checkLocal c4706M c4706S 1) c4706t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c4706tl c4706tr (by decide +kernel) c4706tl_closed c4706tr_closed
noncomputable def c4706 : VerifiedNonhalting4 := ⟨c4706M,
  GhostNGram.check_neverHalts c4706M c4706S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4706t_closed)⟩
noncomputable def c4707M : Machine 4 := unpackMachine4 1061515277
noncomputable def c4707tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xa6d4002687014db70f50c05373c3d43014d800050c0000000060154d80001800000dc3c60014d8f0f50c
noncomputable def c4707tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xdab6000e78014dcf0f53400013c3db4014d8f0f5340000f1c68700003db1a1c05363c3daa014db70f534
noncomputable def c4707tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 465436) c4707tlll c4707tllr
noncomputable def c4707tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x2987b71b400061ed201daa8000f1b40000003201a5b739ce78000a4f0fb6c0001878c80696db6739e0a5b639ce7836adb6739e0a5b6f6ce7836ad80739e0a5b601ce7836adbdb39e0dab639ce7836adce739e0
noncomputable def c4707tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3757527980512) c4707tll c4707tlr
noncomputable def c4707trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x52c39e36fa9b53db8dbea6d439e36fb6aa0000da60000f190e080003da4382a6d401e36fa9b50000382a6d539cf1b414b4e73c6da6d4d9cf1b69b53db3c6da6d439cf1b414b0e73c6d052cd9cf1b40000064382
noncomputable def c4707trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x2939e1f6e9b500787d30000f6e1f4c14db6787ab000f87b624c14d8e787ab053739e1eac0038003893002987b771b6a380004830028000f71814b3678dbea6d539e36f814b4e78dbe0029878f718003e1e3893
noncomputable def c4707tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2866142481854) c4707trl c4707trr
noncomputable def c4707t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2866085837933) c4707tl c4707tr
noncomputable def c4707S : GhostNGram.Certificate 4 := ⟨(unpackWindows 17 3 5 0x4e786cf039e1edc00789ce6d9cc739bdb300e73c3db878f0fc3db878c0018000), (unpackWindows 6 3 5 0x14d8296daa800529b50000), c4707t⟩
theorem c4707tlll_closed : every (GhostNGram.checkLocal c4707M c4707S 2) c4707tlll.values = true := by
  decide +kernel
theorem c4707tllr_closed : every (GhostNGram.checkLocal c4707M c4707S 2) c4707tllr.values = true := by
  decide +kernel
theorem c4707tll_closed : every (GhostNGram.checkLocal c4707M c4707S 2) c4707tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 465436) c4707tlll c4707tllr (by decide +kernel) c4707tlll_closed c4707tllr_closed
theorem c4707tlr_closed : every (GhostNGram.checkLocal c4707M c4707S 2) c4707tlr.values = true := by
  decide +kernel
theorem c4707tl_closed : every (GhostNGram.checkLocal c4707M c4707S 2) c4707tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3757527980512) c4707tll c4707tlr (by decide +kernel) c4707tll_closed c4707tlr_closed
theorem c4707trl_closed : every (GhostNGram.checkLocal c4707M c4707S 2) c4707trl.values = true := by
  decide +kernel
theorem c4707trr_closed : every (GhostNGram.checkLocal c4707M c4707S 2) c4707trr.values = true := by
  decide +kernel
theorem c4707tr_closed : every (GhostNGram.checkLocal c4707M c4707S 2) c4707tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2866142481854) c4707trl c4707trr (by decide +kernel) c4707trl_closed c4707trr_closed
theorem c4707t_closed : every (GhostNGram.checkLocal c4707M c4707S 2) c4707t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2866085837933) c4707tl c4707tr (by decide +kernel) c4707tl_closed c4707tr_closed
noncomputable def c4707 : VerifiedNonhalting4 := ⟨c4707M,
  GhostNGram.check_neverHalts c4707M c4707S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4707t_closed)⟩
noncomputable def c4708M : Machine 4 := unpackMachine4 1061531277
noncomputable def c4708tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30c103f73cc3f300c103330cc00c0c3030303cc
noncomputable def c4708tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3cf0fe30cccf33cc803ec0c8332ccc80fe
noncomputable def c4708t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c4708tl c4708tr
noncomputable def c4708S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c4708t⟩
theorem c4708tl_closed : every (GhostNGram.checkLocal c4708M c4708S 1) c4708tl.values = true := by
  decide +kernel
theorem c4708tr_closed : every (GhostNGram.checkLocal c4708M c4708S 1) c4708tr.values = true := by
  decide +kernel
theorem c4708t_closed : every (GhostNGram.checkLocal c4708M c4708S 1) c4708t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c4708tl c4708tr (by decide +kernel) c4708tl_closed c4708tr_closed
noncomputable def c4708 : VerifiedNonhalting4 := ⟨c4708M,
  GhostNGram.check_neverHalts c4708M c4708S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4708t_closed)⟩
noncomputable def c4709M : Machine 4 := unpackMachine4 1061539277
noncomputable def c4709tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3f4c3df0f40c1ff33c01c3073ccc3303cc303003030c3c300330fcc
noncomputable def c4709tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cf330cccf303f8c3ef0fb0fefccb3323ccb03233f7cfd0cc803e
noncomputable def c4709t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c4709tl c4709tr
noncomputable def c4709S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4709t⟩
theorem c4709tl_closed : every (GhostNGram.checkLocal c4709M c4709S 1) c4709tl.values = true := by
  decide +kernel
theorem c4709tr_closed : every (GhostNGram.checkLocal c4709M c4709S 1) c4709tr.values = true := by
  decide +kernel
theorem c4709t_closed : every (GhostNGram.checkLocal c4709M c4709S 1) c4709t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c4709tl c4709tr (by decide +kernel) c4709tl_closed c4709tr_closed
noncomputable def c4709 : VerifiedNonhalting4 := ⟨c4709M,
  GhostNGram.check_neverHalts c4709M c4709S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4709t_closed)⟩
noncomputable def c4710M : Machine 4 := unpackMachine4 1061547277
noncomputable def c4710tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f70fd0304fccff330c10f300ccc333c3000c0c3030333cc
noncomputable def c4710tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33cfcf3c3fbc3e03f8c3300f8f32fcc8332f3f7032ccc8c3e
noncomputable def c4710t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c4710tl c4710tr
noncomputable def c4710S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4710t⟩
theorem c4710tl_closed : every (GhostNGram.checkLocal c4710M c4710S 1) c4710tl.values = true := by
  decide +kernel
theorem c4710tr_closed : every (GhostNGram.checkLocal c4710M c4710S 1) c4710tr.values = true := by
  decide +kernel
theorem c4710t_closed : every (GhostNGram.checkLocal c4710M c4710S 1) c4710t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c4710tl c4710tr (by decide +kernel) c4710tl_closed c4710tr_closed
noncomputable def c4710 : VerifiedNonhalting4 := ⟨c4710M,
  GhostNGram.check_neverHalts c4710M c4710S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4710t_closed)⟩
noncomputable def c4711M : Machine 4 := unpackMachine4 1061571277
noncomputable def c4711tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30cc3fc0c0c03303f000c0c3033c33f0
noncomputable def c4711tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfd0f073c13f040c10f333cc3f330c1
noncomputable def c4711tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3276) c4711tll c4711tlr
noncomputable def c4711trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33e3cc803ec0f83320ff73fdc0cb332
noncomputable def c4711trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff333cfcf33fcf3fe03fb0fe0ff8c33
noncomputable def c4711tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13118) c4711trl c4711trr
noncomputable def c4711t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c4711tl c4711tr
noncomputable def c4711S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c4711t⟩
theorem c4711tll_closed : every (GhostNGram.checkLocal c4711M c4711S 1) c4711tll.values = true := by
  decide +kernel
theorem c4711tlr_closed : every (GhostNGram.checkLocal c4711M c4711S 1) c4711tlr.values = true := by
  decide +kernel
theorem c4711tl_closed : every (GhostNGram.checkLocal c4711M c4711S 1) c4711tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3276) c4711tll c4711tlr (by decide +kernel) c4711tll_closed c4711tlr_closed
theorem c4711trl_closed : every (GhostNGram.checkLocal c4711M c4711S 1) c4711trl.values = true := by
  decide +kernel
theorem c4711trr_closed : every (GhostNGram.checkLocal c4711M c4711S 1) c4711trr.values = true := by
  decide +kernel
theorem c4711tr_closed : every (GhostNGram.checkLocal c4711M c4711S 1) c4711tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13118) c4711trl c4711trr (by decide +kernel) c4711trl_closed c4711trr_closed
theorem c4711t_closed : every (GhostNGram.checkLocal c4711M c4711S 1) c4711t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c4711tl c4711tr (by decide +kernel) c4711tl_closed c4711tr_closed
noncomputable def c4711 : VerifiedNonhalting4 := ⟨c4711M,
  GhostNGram.check_neverHalts c4711M c4711S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4711t_closed)⟩
noncomputable def c4712M : Machine 4 := unpackMachine4 1061579277
noncomputable def c4712tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cc03330cc3330ff000c0c3033c0c0c
noncomputable def c4712tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3f4fc103f43c13f300c1c3073c1
noncomputable def c4712tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13260) c4712tll c4712tlr
noncomputable def c4712trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x333e00fb03e0cfb332cff70320cc8f32
noncomputable def c4712trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcfcf33fccc33c3f83fecff8cf3
noncomputable def c4712tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c4712trl c4712trr
noncomputable def c4712t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c4712tl c4712tr
noncomputable def c4712S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c4712t⟩
theorem c4712tll_closed : every (GhostNGram.checkLocal c4712M c4712S 1) c4712tll.values = true := by
  decide +kernel
theorem c4712tlr_closed : every (GhostNGram.checkLocal c4712M c4712S 1) c4712tlr.values = true := by
  decide +kernel
theorem c4712tl_closed : every (GhostNGram.checkLocal c4712M c4712S 1) c4712tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13260) c4712tll c4712tlr (by decide +kernel) c4712tll_closed c4712tlr_closed
theorem c4712trl_closed : every (GhostNGram.checkLocal c4712M c4712S 1) c4712trl.values = true := by
  decide +kernel
theorem c4712trr_closed : every (GhostNGram.checkLocal c4712M c4712S 1) c4712trr.values = true := by
  decide +kernel
theorem c4712tr_closed : every (GhostNGram.checkLocal c4712M c4712S 1) c4712tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c4712trl c4712trr (by decide +kernel) c4712trl_closed c4712trr_closed
theorem c4712t_closed : every (GhostNGram.checkLocal c4712M c4712S 1) c4712t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c4712tl c4712tr (by decide +kernel) c4712tl_closed c4712tr_closed
noncomputable def c4712 : VerifiedNonhalting4 := ⟨c4712M,
  GhostNGram.check_neverHalts c4712M c4712S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4712t_closed)⟩
noncomputable def c4713M : Machine 4 := unpackMachine4 1061595277
noncomputable def c4713tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3330c0c03330cc0fc33f000c0c3033c0ff0
noncomputable def c4713tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30fdcf04fc103f70c1cf30fcc03043c1
noncomputable def c4713tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 972) c4713tll c4713tlr
noncomputable def c4713trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fb03e0cfb33eccc8f32cff70320cc803e
noncomputable def c4713trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff30fcf3f33fcccf30ffb3fe30cfcf3
noncomputable def c4713tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12542) c4713trl c4713trr
noncomputable def c4713t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c4713tl c4713tr
noncomputable def c4713S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c4713t⟩
theorem c4713tll_closed : every (GhostNGram.checkLocal c4713M c4713S 1) c4713tll.values = true := by
  decide +kernel
theorem c4713tlr_closed : every (GhostNGram.checkLocal c4713M c4713S 1) c4713tlr.values = true := by
  decide +kernel
theorem c4713tl_closed : every (GhostNGram.checkLocal c4713M c4713S 1) c4713tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 972) c4713tll c4713tlr (by decide +kernel) c4713tll_closed c4713tlr_closed
theorem c4713trl_closed : every (GhostNGram.checkLocal c4713M c4713S 1) c4713trl.values = true := by
  decide +kernel
theorem c4713trr_closed : every (GhostNGram.checkLocal c4713M c4713S 1) c4713trr.values = true := by
  decide +kernel
theorem c4713tr_closed : every (GhostNGram.checkLocal c4713M c4713S 1) c4713tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12542) c4713trl c4713trr (by decide +kernel) c4713trl_closed c4713trr_closed
theorem c4713t_closed : every (GhostNGram.checkLocal c4713M c4713S 1) c4713t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c4713tl c4713tr (by decide +kernel) c4713tl_closed c4713tr_closed
noncomputable def c4713 : VerifiedNonhalting4 := ⟨c4713M,
  GhostNGram.check_neverHalts c4713M c4713S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4713t_closed)⟩
noncomputable def c4714M : Machine 4 := unpackMachine4 1064651277
noncomputable def c4714t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33cc3320cf80fe0304cc100c30300f30c0d
noncomputable def c4714S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c4714t⟩
theorem c4714t_closed : every (GhostNGram.checkLocal c4714M c4714S 1) c4714t.values = true := by
  decide +kernel
noncomputable def c4714 : VerifiedNonhalting4 := ⟨c4714M,
  GhostNGram.check_neverHalts c4714M c4714S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4714t_closed)⟩
noncomputable def c4715M : Machine 4 := unpackMachine4 1064667277
noncomputable def c4715tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3034c0103070c10f333cc00c00ccc330fcc
noncomputable def c4715tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3cf0fe30cccf300fb03e0ccb3323cc80fe
noncomputable def c4715t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c4715tl c4715tr
noncomputable def c4715S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c4715t⟩
theorem c4715tl_closed : every (GhostNGram.checkLocal c4715M c4715S 1) c4715tl.values = true := by
  decide +kernel
theorem c4715tr_closed : every (GhostNGram.checkLocal c4715M c4715S 1) c4715tr.values = true := by
  decide +kernel
theorem c4715t_closed : every (GhostNGram.checkLocal c4715M c4715S 1) c4715t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c4715tl c4715tr (by decide +kernel) c4715tl_closed c4715tr_closed
noncomputable def c4715 : VerifiedNonhalting4 := ⟨c4715M,
  GhostNGram.check_neverHalts c4715M c4715S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4715t_closed)⟩
noncomputable def c4716M : Machine 4 := unpackMachine4 1064691277
noncomputable def c4716t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3333cc03e00c833203f8c0103040cc00c000c0f30c0d
noncomputable def c4716S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c4716t⟩
theorem c4716t_closed : every (GhostNGram.checkLocal c4716M c4716S 1) c4716t.values = true := by
  decide +kernel
noncomputable def c4716 : VerifiedNonhalting4 := ⟨c4716M,
  GhostNGram.check_neverHalts c4716M c4716S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4716t_closed)⟩
noncomputable def c4717M : Machine 4 := unpackMachine4 1064731277
noncomputable def c4717tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30c130f4c013f33fcc03070cc0f33c0c00c3c3003333cc
noncomputable def c4717tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcf3f3cf0fec0f80fe30ccf32fcc8332f3f7032ccc803e
noncomputable def c4717t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c4717tl c4717tr
noncomputable def c4717S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4717t⟩
theorem c4717tl_closed : every (GhostNGram.checkLocal c4717M c4717S 1) c4717tl.values = true := by
  decide +kernel
theorem c4717tr_closed : every (GhostNGram.checkLocal c4717M c4717S 1) c4717tr.values = true := by
  decide +kernel
theorem c4717t_closed : every (GhostNGram.checkLocal c4717M c4717S 1) c4717t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c4717tl c4717tr (by decide +kernel) c4717tl_closed c4717tr_closed
noncomputable def c4717 : VerifiedNonhalting4 := ⟨c4717M,
  GhostNGram.check_neverHalts c4717M c4717S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4717t_closed)⟩
noncomputable def c4718M : Machine 4 := unpackMachine4 1064747277
noncomputable def c4718tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30c130f7fcc30040c10f333cc00c0cccf330fcc
noncomputable def c4718tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf3f3cc0fec3fbc33fcc803e0ccb3323ccb03e
noncomputable def c4718t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c4718tl c4718tr
noncomputable def c4718S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4718t⟩
theorem c4718tl_closed : every (GhostNGram.checkLocal c4718M c4718S 1) c4718tl.values = true := by
  decide +kernel
theorem c4718tr_closed : every (GhostNGram.checkLocal c4718M c4718S 1) c4718tr.values = true := by
  decide +kernel
theorem c4718t_closed : every (GhostNGram.checkLocal c4718M c4718S 1) c4718t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c4718tl c4718tr (by decide +kernel) c4718tl_closed c4718tr_closed
noncomputable def c4718 : VerifiedNonhalting4 := ⟨c4718M,
  GhostNGram.check_neverHalts c4718M c4718S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4718t_closed)⟩
noncomputable def c4719M : Machine 4 := unpackMachine4 1064755277
noncomputable def c4719tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3d30040c1c3073cc00c0ccc0f30fcc
noncomputable def c4719tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf3c3fbc3333cf03eccc8f3200f80fe
noncomputable def c4719t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c4719tl c4719tr
noncomputable def c4719S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c4719t⟩
theorem c4719tl_closed : every (GhostNGram.checkLocal c4719M c4719S 1) c4719tl.values = true := by
  decide +kernel
theorem c4719tr_closed : every (GhostNGram.checkLocal c4719M c4719S 1) c4719tr.values = true := by
  decide +kernel
theorem c4719t_closed : every (GhostNGram.checkLocal c4719M c4719S 1) c4719t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c4719tl c4719tr (by decide +kernel) c4719tl_closed c4719tr_closed
noncomputable def c4719 : VerifiedNonhalting4 := ⟨c4719M,
  GhostNGram.check_neverHalts c4719M c4719S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4719t_closed)⟩
noncomputable def c4720M : Machine 4 := unpackMachine4 1067843277
noncomputable def c4720tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc32f0cbfcc03070c10f333cc00c0cccf330fcc
noncomputable def c4720tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3cf0fef0cccf3c0f8c3eccc8f32fcc80fe
noncomputable def c4720t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c4720tl c4720tr
noncomputable def c4720S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4720t⟩
theorem c4720tl_closed : every (GhostNGram.checkLocal c4720M c4720S 1) c4720tl.values = true := by
  decide +kernel
theorem c4720tr_closed : every (GhostNGram.checkLocal c4720M c4720S 1) c4720tr.values = true := by
  decide +kernel
theorem c4720t_closed : every (GhostNGram.checkLocal c4720M c4720S 1) c4720t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c4720tl c4720tr (by decide +kernel) c4720tl_closed c4720tr_closed
noncomputable def c4720 : VerifiedNonhalting4 := ⟨c4720M,
  GhostNGram.check_neverHalts c4720M c4720S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4720t_closed)⟩
noncomputable def c4721M : Machine 4 := unpackMachine4 3631043277
noncomputable def c4721tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30c130c8fccc0040c133303cc00c00ccc3333cc
noncomputable def c4721tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cf3303cc33f0cccf3c0f80feccc8f3200fb0fe
noncomputable def c4721t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c4721tl c4721tr
noncomputable def c4721S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c4721t⟩
theorem c4721tl_closed : every (GhostNGram.checkLocal c4721M c4721S 1) c4721tl.values = true := by
  decide +kernel
theorem c4721tr_closed : every (GhostNGram.checkLocal c4721M c4721S 1) c4721tr.values = true := by
  decide +kernel
theorem c4721t_closed : every (GhostNGram.checkLocal c4721M c4721S 1) c4721t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c4721tl c4721tr (by decide +kernel) c4721tl_closed c4721tr_closed
noncomputable def c4721 : VerifiedNonhalting4 := ⟨c4721M,
  GhostNGram.check_neverHalts c4721M c4721S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4721t_closed)⟩
noncomputable def c4722M : Machine 4 := unpackMachine4 16431043277
noncomputable def c4722tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30c10cc8fccf0040c133303cc00c00ccc3333cc
noncomputable def c4722tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cf330fcc33f0cccf330f80fe3cc803ec0fb0fe
noncomputable def c4722t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c4722tl c4722tr
noncomputable def c4722S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c4722t⟩
theorem c4722tl_closed : every (GhostNGram.checkLocal c4722M c4722S 1) c4722tl.values = true := by
  decide +kernel
theorem c4722tr_closed : every (GhostNGram.checkLocal c4722M c4722S 1) c4722tr.values = true := by
  decide +kernel
theorem c4722t_closed : every (GhostNGram.checkLocal c4722M c4722S 1) c4722t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c4722tl c4722tr (by decide +kernel) c4722tl_closed c4722tr_closed
noncomputable def c4722 : VerifiedNonhalting4 := ⟨c4722M,
  GhostNGram.check_neverHalts c4722M c4722S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4722t_closed)⟩
noncomputable def c4723M : Machine 4 := unpackMachine4 3586267297
noncomputable def c4723t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c0cf0cc8c3333cc0c100343cc00c00cc0004032
noncomputable def c4723S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c4723t⟩
theorem c4723t_closed : every (GhostNGram.checkLocal c4723M c4723S 1) c4723t.values = true := by
  decide +kernel
noncomputable def c4723 : VerifiedNonhalting4 := ⟨c4723M,
  GhostNGram.check_neverHalts c4723M c4723S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4723t_closed)⟩
noncomputable def c4724M : Machine 4 := unpackMachine4 3586331297
noncomputable def c4724tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfdc30403d00073cc3f300c133300ccc330cf000c0c3030303cc
noncomputable def c4724tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30cfc03c0cff3ccc3333cc00f3cc8332ccc80320ff73fdc0cb033
noncomputable def c4724t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c4724tl c4724tr
noncomputable def c4724S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c4724t⟩
theorem c4724tl_closed : every (GhostNGram.checkLocal c4724M c4724S 1) c4724tl.values = true := by
  decide +kernel
theorem c4724tr_closed : every (GhostNGram.checkLocal c4724M c4724S 1) c4724tr.values = true := by
  decide +kernel
theorem c4724t_closed : every (GhostNGram.checkLocal c4724M c4724S 1) c4724t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c4724tl c4724tr (by decide +kernel) c4724tl_closed c4724tr_closed
noncomputable def c4724 : VerifiedNonhalting4 := ⟨c4724M,
  GhostNGram.check_neverHalts c4724M c4724S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4724t_closed)⟩
noncomputable def c4725M : Machine 4 := unpackMachine4 3586347297
noncomputable def c4725tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf403200040c1c3043cccf330cc00c00cc3330fcc
noncomputable def c4725tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33f0cff3cc00fc03cc33f0cf33230c83323cc8cf3
noncomputable def c4725t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c4725tl c4725tr
noncomputable def c4725S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c4725t⟩
theorem c4725tl_closed : every (GhostNGram.checkLocal c4725M c4725S 1) c4725tl.values = true := by
  decide +kernel
theorem c4725tr_closed : every (GhostNGram.checkLocal c4725M c4725S 1) c4725tr.values = true := by
  decide +kernel
theorem c4725t_closed : every (GhostNGram.checkLocal c4725M c4725S 1) c4725t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c4725tl c4725tr (by decide +kernel) c4725tl_closed c4725tr_closed
noncomputable def c4725 : VerifiedNonhalting4 := ⟨c4725M,
  GhostNGram.check_neverHalts c4725M c4725S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4725t_closed)⟩
noncomputable def c4726M : Machine 4 := unpackMachine4 4869443297
noncomputable def c4726t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xcf0038cf303040300f30332
noncomputable def c4726S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c4726t⟩
theorem c4726t_closed : every (GhostNGram.checkLocal c4726M c4726S 1) c4726t.values = true := by
  decide +kernel
noncomputable def c4726 : VerifiedNonhalting4 := ⟨c4726M,
  GhostNGram.check_neverHalts c4726M c4726S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4726t_closed)⟩
noncomputable def c4727M : Machine 4 := unpackMachine4 4872643297
noncomputable def c4727t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c0cf0038c3333cc0c100c83cc00c00cc0004332
noncomputable def c4727S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c4727t⟩
theorem c4727t_closed : every (GhostNGram.checkLocal c4727M c4727S 1) c4727t.values = true := by
  decide +kernel
noncomputable def c4727 : VerifiedNonhalting4 := ⟨c4727M,
  GhostNGram.check_neverHalts c4727M c4727S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4727t_closed)⟩
noncomputable def c4728M : Machine 4 := unpackMachine4 4879043297
noncomputable def c4728tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xe0f040320cc83cc00c00f003300c1
noncomputable def c4728tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c00f033ccf30f3803330ccff3
noncomputable def c4728t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 206) c4728tl c4728tr
noncomputable def c4728S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c4728t⟩
theorem c4728tl_closed : every (GhostNGram.checkLocal c4728M c4728S 1) c4728tl.values = true := by
  decide +kernel
theorem c4728tr_closed : every (GhostNGram.checkLocal c4728M c4728S 1) c4728tr.values = true := by
  decide +kernel
theorem c4728t_closed : every (GhostNGram.checkLocal c4728M c4728S 1) c4728t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 206) c4728tl c4728tr (by decide +kernel) c4728tl_closed c4728tr_closed
noncomputable def c4728 : VerifiedNonhalting4 := ⟨c4728M,
  GhostNGram.check_neverHalts c4728M c4728S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4728t_closed)⟩
noncomputable def c4729M : Machine 4 := unpackMachine4 4885443297
noncomputable def c4729t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xcf0038cf303040300f30332
noncomputable def c4729S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c4729t⟩
theorem c4729t_closed : every (GhostNGram.checkLocal c4729M c4729S 1) c4729t.values = true := by
  decide +kernel
noncomputable def c4729 : VerifiedNonhalting4 := ⟨c4729M,
  GhostNGram.check_neverHalts c4729M c4729S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4729t_closed)⟩
noncomputable def c4730M : Machine 4 := unpackMachine4 4888643297
noncomputable def c4730t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c0cf0038c3333cc0c100c83cc00c00cc0004332
noncomputable def c4730S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c4730t⟩
theorem c4730t_closed : every (GhostNGram.checkLocal c4730M c4730S 1) c4730t.values = true := by
  decide +kernel
noncomputable def c4730 : VerifiedNonhalting4 := ⟨c4730M,
  GhostNGram.check_neverHalts c4730M c4730S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4730t_closed)⟩
noncomputable def c4731M : Machine 4 := unpackMachine4 4895043297
noncomputable def c4731t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3cff3033c3330f3803333cc30e0cc800e030403003c03cc0f040ce
noncomputable def c4731S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c4731t⟩
theorem c4731t_closed : every (GhostNGram.checkLocal c4731M c4731S 1) c4731t.values = true := by
  decide +kernel
noncomputable def c4731 : VerifiedNonhalting4 := ⟨c4731M,
  GhostNGram.check_neverHalts c4731M c4731S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4731t_closed)⟩
noncomputable def c4732M : Machine 4 := unpackMachine4 4904643297
noncomputable def c4732t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c03e33cc0c100c03cc3004332
noncomputable def c4732S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c4732t⟩
theorem c4732t_closed : every (GhostNGram.checkLocal c4732M c4732S 1) c4732t.values = true := by
  decide +kernel
noncomputable def c4732 : VerifiedNonhalting4 := ⟨c4732M,
  GhostNGram.check_neverHalts c4732M c4732S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4732t_closed)⟩
noncomputable def c4733M : Machine 4 := unpackMachine4 4917443297
noncomputable def c4733t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33c3cf33cc0fe0ff8ff30cc80c10f043f000c00f00f3003e
noncomputable def c4733S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c4733t⟩
theorem c4733t_closed : every (GhostNGram.checkLocal c4733M c4733S 1) c4733t.values = true := by
  decide +kernel
noncomputable def c4733 : VerifiedNonhalting4 := ⟨c4733M,
  GhostNGram.check_neverHalts c4733M c4733S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4733t_closed)⟩
noncomputable def c4734M : Machine 4 := unpackMachine4 4920643297
noncomputable def c4734t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xcf00f8cf303040300f30332
noncomputable def c4734S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c4734t⟩
theorem c4734t_closed : every (GhostNGram.checkLocal c4734M c4734S 1) c4734t.values = true := by
  decide +kernel
noncomputable def c4734 : VerifiedNonhalting4 := ⟨c4734M,
  GhostNGram.check_neverHalts c4734M c4734S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4734t_closed)⟩
noncomputable def c4735M : Machine 4 := unpackMachine4 4927043297
noncomputable def c4735t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cf3fcc0cf33cc3fe03cc3f300f83c10cc83cc00c03f003040fe
noncomputable def c4735S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c4735t⟩
theorem c4735t_closed : every (GhostNGram.checkLocal c4735M c4735S 1) c4735t.values = true := by
  decide +kernel
noncomputable def c4735 : VerifiedNonhalting4 := ⟨c4735M,
  GhostNGram.check_neverHalts c4735M c4735S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4735t_closed)⟩
noncomputable def c4736M : Machine 4 := unpackMachine4 15106251297
noncomputable def c4736tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x300cc0c330300c00033000c0033300f00c3c33030000c03030003c330f0
noncomputable def c4736tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x303c130f0700c1cff3000c100f070fcc33f30c3cc00f3303cc03f303fcc
noncomputable def c4736tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209100) c4736tll c4736tlr
noncomputable def c4736trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f32cfccb0f3230cc80f3233cc8c3cd00cc803cdc0334c0cdc0f370332
noncomputable def c4736trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x303ff30fff00ff300fc00ff00fff33f33cfcf30f3300cc30f30cfcc003f
noncomputable def c4736tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 51) c4736trl c4736trr
noncomputable def c4736t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 205) c4736tl c4736tr
noncomputable def c4736S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 5 3 2 0x330ccc00), c4736t⟩
theorem c4736tll_closed : every (GhostNGram.checkLocal c4736M c4736S 2) c4736tll.values = true := by
  decide +kernel
theorem c4736tlr_closed : every (GhostNGram.checkLocal c4736M c4736S 2) c4736tlr.values = true := by
  decide +kernel
theorem c4736tl_closed : every (GhostNGram.checkLocal c4736M c4736S 2) c4736tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209100) c4736tll c4736tlr (by decide +kernel) c4736tll_closed c4736tlr_closed
theorem c4736trl_closed : every (GhostNGram.checkLocal c4736M c4736S 2) c4736trl.values = true := by
  decide +kernel
theorem c4736trr_closed : every (GhostNGram.checkLocal c4736M c4736S 2) c4736trr.values = true := by
  decide +kernel
theorem c4736tr_closed : every (GhostNGram.checkLocal c4736M c4736S 2) c4736tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 51) c4736trl c4736trr (by decide +kernel) c4736trl_closed c4736trr_closed
theorem c4736t_closed : every (GhostNGram.checkLocal c4736M c4736S 2) c4736t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 205) c4736tl c4736tr (by decide +kernel) c4736tl_closed c4736tr_closed
noncomputable def c4736 : VerifiedNonhalting4 := ⟨c4736M,
  GhostNGram.check_neverHalts c4736M c4736S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4736t_closed)⟩
noncomputable def c4737M : Machine 4 := unpackMachine4 15106259297
noncomputable def c4737tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xd0f300010304c0c00c0c3033c00cc
noncomputable def c4737tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fccf300ff0330f340320cc8c33
noncomputable def c4737t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c4737tl c4737tr
noncomputable def c4737S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c4737t⟩
theorem c4737tl_closed : every (GhostNGram.checkLocal c4737M c4737S 1) c4737tl.values = true := by
  decide +kernel
theorem c4737tr_closed : every (GhostNGram.checkLocal c4737M c4737S 1) c4737tr.values = true := by
  decide +kernel
theorem c4737t_closed : every (GhostNGram.checkLocal c4737M c4737S 1) c4737t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c4737tl c4737tr (by decide +kernel) c4737tl_closed c4737tr_closed
noncomputable def c4737 : VerifiedNonhalting4 := ⟨c4737M,
  GhostNGram.check_neverHalts c4737M c4737S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4737t_closed)⟩
noncomputable def c4738M : Machine 4 := unpackMachine4 15106275297
noncomputable def c4738t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fc332c0cccf30f300c100c0cf030303cd
noncomputable def c4738S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c4738t⟩
theorem c4738t_closed : every (GhostNGram.checkLocal c4738M c4738S 1) c4738t.values = true := by
  decide +kernel
noncomputable def c4738 : VerifiedNonhalting4 := ⟨c4738M,
  GhostNGram.check_neverHalts c4738M c4738S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4738t_closed)⟩
noncomputable def c4739M : Machine 4 := unpackMachine4 15106291297
noncomputable def c4739tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcc10fc3003cc003043ff0000c00f300c3c0300c
noncomputable def c4739tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcff30fcccff3003fc30f303f340332300cc3cf3
noncomputable def c4739t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 973) c4739tl c4739tr
noncomputable def c4739S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 2 3 2 0xc0), c4739t⟩
theorem c4739tl_closed : every (GhostNGram.checkLocal c4739M c4739S 2) c4739tl.values = true := by
  decide +kernel
theorem c4739tr_closed : every (GhostNGram.checkLocal c4739M c4739S 2) c4739tr.values = true := by
  decide +kernel
theorem c4739t_closed : every (GhostNGram.checkLocal c4739M c4739S 2) c4739t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 973) c4739tl c4739tr (by decide +kernel) c4739tl_closed c4739tr_closed
noncomputable def c4739 : VerifiedNonhalting4 := ⟨c4739M,
  GhostNGram.check_neverHalts c4739M c4739S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4739t_closed)⟩
noncomputable def c4740M : Machine 4 := unpackMachine4 15106299297
noncomputable def c4740tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc10333003cc03c043ff0000c030f00cfc0300c
noncomputable def c4740tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3fc30f303cfcc03303f340c3200cc83f33
noncomputable def c4740t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 973) c4740tl c4740tr
noncomputable def c4740S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x3f3c3f00), (unpackWindows 2 3 2 0xc0), c4740t⟩
theorem c4740tl_closed : every (GhostNGram.checkLocal c4740M c4740S 2) c4740tl.values = true := by
  decide +kernel
theorem c4740tr_closed : every (GhostNGram.checkLocal c4740M c4740S 2) c4740tr.values = true := by
  decide +kernel
theorem c4740t_closed : every (GhostNGram.checkLocal c4740M c4740S 2) c4740t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 973) c4740tl c4740tr (by decide +kernel) c4740tl_closed c4740tr_closed
noncomputable def c4740 : VerifiedNonhalting4 := ⟨c4740M,
  GhostNGram.check_neverHalts c4740M c4740S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4740t_closed)⟩
noncomputable def c4741M : Machine 4 := unpackMachine4 15106307297
noncomputable def c4741tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30cd0f370c13f300c10334ccc0f30cf000c0c3030333cc
noncomputable def c4741tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ffcffc0ffffcf03fc3fccf3f3ccf320ccb332c0ccff3
noncomputable def c4741t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13261) c4741tl c4741tr
noncomputable def c4741S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c4741t⟩
theorem c4741tl_closed : every (GhostNGram.checkLocal c4741M c4741S 1) c4741tl.values = true := by
  decide +kernel
theorem c4741tr_closed : every (GhostNGram.checkLocal c4741M c4741S 1) c4741tr.values = true := by
  decide +kernel
theorem c4741t_closed : every (GhostNGram.checkLocal c4741M c4741S 1) c4741t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13261) c4741tl c4741tr (by decide +kernel) c4741tl_closed c4741tr_closed
noncomputable def c4741 : VerifiedNonhalting4 := ⟨c4741M,
  GhostNGram.check_neverHalts c4741M c4741S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4741t_closed)⟩
noncomputable def c4742M : Machine 4 := unpackMachine4 15106315297
noncomputable def c4742tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x52f3d3d4d00004f4f6d00000f6c687014b80096a8052edd3d4d014bcf4f50c000001c687014b800050c00000000600000374f180052edd3d4300003c71a1c
noncomputable def c4742tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x69ed201002804b757698bce739e80000000c80400069e3201baaed9ce7a298bb6739e8baae04b67a2eaba5b39e8a62e96ce7a2eabce739e8
noncomputable def c4742tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2767518812) c4742tll c4742tlr
noncomputable def c4742trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x3e9e3893000fa7b624c0003da4382a5d4000120c0038003893053139cf5740000064382a5d4d9cf57414c3673d5da5d539cf5740003c64382
noncomputable def c4742trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x25ba7d3002939e9f8c00a0003bc70029a78ef1c00a69edbc70530d9eaefe9754e7abbf052f39e9eae97525babbfa5d4d9eaefc14c4e7abbf
noncomputable def c4742tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 89043478443) c4742trl c4742trr
noncomputable def c4742t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2848945028445) c4742tl c4742tr
noncomputable def c4742S : GhostNGram.Certificate 4 := ⟨(unpackWindows 14 3 5 0x273d367a4b7539cdb39a5b39e9edd3f4f6812d0013a78c0018000), (unpackWindows 5 3 5 0x298052e00529750000), c4742t⟩
theorem c4742tll_closed : every (GhostNGram.checkLocal c4742M c4742S 2) c4742tll.values = true := by
  decide +kernel
theorem c4742tlr_closed : every (GhostNGram.checkLocal c4742M c4742S 2) c4742tlr.values = true := by
  decide +kernel
theorem c4742tl_closed : every (GhostNGram.checkLocal c4742M c4742S 2) c4742tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2767518812) c4742tll c4742tlr (by decide +kernel) c4742tll_closed c4742tlr_closed
theorem c4742trl_closed : every (GhostNGram.checkLocal c4742M c4742S 2) c4742trl.values = true := by
  decide +kernel
theorem c4742trr_closed : every (GhostNGram.checkLocal c4742M c4742S 2) c4742trr.values = true := by
  decide +kernel
theorem c4742tr_closed : every (GhostNGram.checkLocal c4742M c4742S 2) c4742tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 89043478443) c4742trl c4742trr (by decide +kernel) c4742trl_closed c4742trr_closed
theorem c4742t_closed : every (GhostNGram.checkLocal c4742M c4742S 2) c4742t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2848945028445) c4742tl c4742tr (by decide +kernel) c4742tl_closed c4742tr_closed
noncomputable def c4742 : VerifiedNonhalting4 := ⟨c4742M,
  GhostNGram.check_neverHalts c4742M c4742S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4742t_closed)⟩
noncomputable def c4743M : Machine 4 := unpackMachine4 15106331297
noncomputable def c4743tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30c103f73cc3f300c13030ccc00c0c3033c03cc
noncomputable def c4743tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffc3fccf3f3cf03fccc8f320ff73fd0ccb033
noncomputable def c4743t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c4743tl c4743tr
noncomputable def c4743S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c4743t⟩
theorem c4743tl_closed : every (GhostNGram.checkLocal c4743M c4743S 1) c4743tl.values = true := by
  decide +kernel
theorem c4743tr_closed : every (GhostNGram.checkLocal c4743M c4743S 1) c4743tr.values = true := by
  decide +kernel
theorem c4743t_closed : every (GhostNGram.checkLocal c4743M c4743S 1) c4743t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c4743tl c4743tr (by decide +kernel) c4743tl_closed c4743tr_closed
noncomputable def c4743 : VerifiedNonhalting4 := ⟨c4743M,
  GhostNGram.check_neverHalts c4743M c4743S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4743t_closed)⟩
noncomputable def c4744M : Machine 4 := unpackMachine4 15106355297
noncomputable def c4744t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3fc0ff33ff033fff433233cc3fd0f300c1303003033c3cf0f030ffd
noncomputable def c4744S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4744t⟩
theorem c4744t_closed : every (GhostNGram.checkLocal c4744M c4744S 1) c4744t.values = true := by
  decide +kernel
noncomputable def c4744 : VerifiedNonhalting4 := ⟨c4744M,
  GhostNGram.check_neverHalts c4744M c4744S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4744t_closed)⟩
noncomputable def c4745M : Machine 4 := unpackMachine4 15106371297
noncomputable def c4745tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33ff0ccfc00ff00ffc330f0000c330300c3c033f0
noncomputable def c4745tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33fccccf300fcc0ff3003cccc03030cccc33033cc
noncomputable def c4745tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12300) c4745tll c4745tlr
noncomputable def c4745trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc03333ff4033203cc8c3fd03f04c0fd00ff40ffd
noncomputable def c4745trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcfff00ffcc3ff03ffc00ff0cfcc3ff3300fcc0ff
noncomputable def c4745tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12531) c4745trl c4745trr
noncomputable def c4745t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 193) c4745tl c4745tr
noncomputable def c4745S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0xcc3300), c4745t⟩
theorem c4745tll_closed : every (GhostNGram.checkLocal c4745M c4745S 2) c4745tll.values = true := by
  decide +kernel
theorem c4745tlr_closed : every (GhostNGram.checkLocal c4745M c4745S 2) c4745tlr.values = true := by
  decide +kernel
theorem c4745tl_closed : every (GhostNGram.checkLocal c4745M c4745S 2) c4745tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12300) c4745tll c4745tlr (by decide +kernel) c4745tll_closed c4745tlr_closed
theorem c4745trl_closed : every (GhostNGram.checkLocal c4745M c4745S 2) c4745trl.values = true := by
  decide +kernel
theorem c4745trr_closed : every (GhostNGram.checkLocal c4745M c4745S 2) c4745trr.values = true := by
  decide +kernel
theorem c4745tr_closed : every (GhostNGram.checkLocal c4745M c4745S 2) c4745tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12531) c4745trl c4745trr (by decide +kernel) c4745trl_closed c4745trr_closed
theorem c4745t_closed : every (GhostNGram.checkLocal c4745M c4745S 2) c4745t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 193) c4745tl c4745tr (by decide +kernel) c4745tl_closed c4745tr_closed
noncomputable def c4745 : VerifiedNonhalting4 := ⟨c4745M,
  GhostNGram.check_neverHalts c4745M c4745S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4745t_closed)⟩
noncomputable def c4746M : Machine 4 := unpackMachine4 15106395297
noncomputable def c4746tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x374680097e0000111cec737468000c2405b60025ea016dbff150c000000006000003ff118005b600014300000073b1c
noncomputable def c4746tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x15ba012ffb5e73604be9f000000032010001f88c8076ad812fa7cdab8ffc79b15ce3ff1e6ce738ffc79b15cd812fa7c
noncomputable def c4746tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3141030321772) c4746tll c4746tlr
noncomputable def c4746trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x39ba00096bf000e000e64c003fe2399356e80025afedb50000483002c04bffb4000006438200011190e0a8dc0000483
noncomputable def c4746trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x25ff8dbdab697fe34d5cda5ff8d3e73697fe34c00b0003dcfdab897ff71d5ce25ffdc7e73897ff71c00b7e23dcf
noncomputable def c4746tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3141003115975) c4746trl c4746trr
noncomputable def c4746t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3966940413877) c4746tl c4746tr
noncomputable def c4746S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x97fdff8812f0013f88c0018000), (unpackWindows 13 3 5 0x739c5739b5739cdab9b05b7b56c00b737456e9ba36db50000), c4746t⟩
theorem c4746tll_closed : every (GhostNGram.checkLocal c4746M c4746S 2) c4746tll.values = true := by
  decide +kernel
theorem c4746tlr_closed : every (GhostNGram.checkLocal c4746M c4746S 2) c4746tlr.values = true := by
  decide +kernel
theorem c4746tl_closed : every (GhostNGram.checkLocal c4746M c4746S 2) c4746tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3141030321772) c4746tll c4746tlr (by decide +kernel) c4746tll_closed c4746tlr_closed
theorem c4746trl_closed : every (GhostNGram.checkLocal c4746M c4746S 2) c4746trl.values = true := by
  decide +kernel
theorem c4746trr_closed : every (GhostNGram.checkLocal c4746M c4746S 2) c4746trr.values = true := by
  decide +kernel
theorem c4746tr_closed : every (GhostNGram.checkLocal c4746M c4746S 2) c4746tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3141003115975) c4746trl c4746trr (by decide +kernel) c4746trl_closed c4746trr_closed
theorem c4746t_closed : every (GhostNGram.checkLocal c4746M c4746S 2) c4746t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3966940413877) c4746tl c4746tr (by decide +kernel) c4746tl_closed c4746tr_closed
noncomputable def c4746 : VerifiedNonhalting4 := ⟨c4746M,
  GhostNGram.check_neverHalts c4746M c4746S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4746t_closed)⟩
noncomputable def c4747M : Machine 4 := unpackMachine4 16386275297
noncomputable def c4747t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fc332c0cccf30304c0d00c0cf00f303cd
noncomputable def c4747S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c4747t⟩
theorem c4747t_closed : every (GhostNGram.checkLocal c4747M c4747S 1) c4747t.values = true := by
  decide +kernel
noncomputable def c4747 : VerifiedNonhalting4 := ⟨c4747M,
  GhostNGram.check_neverHalts c4747M c4747S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4747t_closed)⟩
noncomputable def c4748M : Machine 4 := unpackMachine4 16386291297
noncomputable def c4748tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0d0f300c10f0400c00c00f00fc030c
noncomputable def c4748tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff0fccff303fc0f33f3433200cccf3
noncomputable def c4748t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c4748tl c4748tr
noncomputable def c4748S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c4748t⟩
theorem c4748tl_closed : every (GhostNGram.checkLocal c4748M c4748S 1) c4748tl.values = true := by
  decide +kernel
theorem c4748tr_closed : every (GhostNGram.checkLocal c4748M c4748S 1) c4748tr.values = true := by
  decide +kernel
theorem c4748t_closed : every (GhostNGram.checkLocal c4748M c4748S 1) c4748t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c4748tl c4748tr (by decide +kernel) c4748tl_closed c4748tr_closed
noncomputable def c4748 : VerifiedNonhalting4 := ⟨c4748M,
  GhostNGram.check_neverHalts c4748M c4748S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4748t_closed)⟩
noncomputable def c4749M : Machine 4 := unpackMachine4 16386379297
noncomputable def c4749t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fc3ff33ccffd0cc8ff333f4c3d03f40c100c03cc0f043fd
noncomputable def c4749S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c4749t⟩
theorem c4749t_closed : every (GhostNGram.checkLocal c4749M c4749S 1) c4749t.values = true := by
  decide +kernel
noncomputable def c4749 : VerifiedNonhalting4 := ⟨c4749M,
  GhostNGram.check_neverHalts c4749M c4749S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4749t_closed)⟩
noncomputable def c4750M : Machine 4 := unpackMachine4 16386395297
noncomputable def c4750t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xff0cc8cf303040300f30c3d
noncomputable def c4750S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c4750t⟩
theorem c4750t_closed : every (GhostNGram.checkLocal c4750M c4750S 1) c4750t.values = true := by
  decide +kernel
noncomputable def c4750 : VerifiedNonhalting4 := ⟨c4750M,
  GhostNGram.check_neverHalts c4750M c4750S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4750t_closed)⟩
noncomputable def c4751M : Machine 4 := unpackMachine4 17669443297
noncomputable def c4751tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccc0330cc33330f000c303003c03f0
noncomputable def c4751tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x332cf04fc130c8cc13f300c1c3043c1
noncomputable def c4751tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13260) c4751tll c4751tlr
noncomputable def c4751trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf33f38033f0cf30e3cc8c0e0c38cce
noncomputable def c4751trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfff0ff0fff03f3fcfff300fc0ff
noncomputable def c4751tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15603) c4751trl c4751trr
noncomputable def c4751t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c4751tl c4751tr
noncomputable def c4751S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c4751t⟩
theorem c4751tll_closed : every (GhostNGram.checkLocal c4751M c4751S 1) c4751tll.values = true := by
  decide +kernel
theorem c4751tlr_closed : every (GhostNGram.checkLocal c4751M c4751S 1) c4751tlr.values = true := by
  decide +kernel
theorem c4751tl_closed : every (GhostNGram.checkLocal c4751M c4751S 1) c4751tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13260) c4751tll c4751tlr (by decide +kernel) c4751tll_closed c4751tlr_closed
theorem c4751trl_closed : every (GhostNGram.checkLocal c4751M c4751S 1) c4751trl.values = true := by
  decide +kernel
theorem c4751trr_closed : every (GhostNGram.checkLocal c4751M c4751S 1) c4751trr.values = true := by
  decide +kernel
theorem c4751tr_closed : every (GhostNGram.checkLocal c4751M c4751S 1) c4751tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15603) c4751trl c4751trr (by decide +kernel) c4751trl_closed c4751trr_closed
theorem c4751t_closed : every (GhostNGram.checkLocal c4751M c4751S 1) c4751t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c4751tl c4751tr (by decide +kernel) c4751tl_closed c4751tr_closed
noncomputable def c4751 : VerifiedNonhalting4 := ⟨c4751M,
  GhostNGram.check_neverHalts c4751M c4751S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4751t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part138
