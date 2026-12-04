import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part194
noncomputable def c2548M : Machine 4 := unpackMachine4 9038839217
noncomputable def c2548tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x30c7ccf0f0fc3cff0f0cc3cf30000c3c030f30c3c0f0
noncomputable def c2548tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30fd3ffc4303d0f0f4fcf10fcc400f13c3c4f3f1
noncomputable def c2548tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13105) c2548tll c2548tlr
noncomputable def c2548trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xff033c00cfc033cc0c33ce003c803f2033383fce
noncomputable def c2548trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcfcf3033ccccf30f3c0f0f3f03c030f3cc3cff0f
noncomputable def c2548tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61455) c2548trl c2548trr
noncomputable def c2548t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15613) c2548tl c2548tr
noncomputable def c2548S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c2548t⟩
theorem c2548tll_closed : every (GhostNGram.checkLocal c2548M c2548S 2) c2548tll.values = true := by
  decide +kernel
theorem c2548tlr_closed : every (GhostNGram.checkLocal c2548M c2548S 2) c2548tlr.values = true := by
  decide +kernel
theorem c2548tl_closed : every (GhostNGram.checkLocal c2548M c2548S 2) c2548tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13105) c2548tll c2548tlr (by decide +kernel) c2548tll_closed c2548tlr_closed
theorem c2548trl_closed : every (GhostNGram.checkLocal c2548M c2548S 2) c2548trl.values = true := by
  decide +kernel
theorem c2548trr_closed : every (GhostNGram.checkLocal c2548M c2548S 2) c2548trr.values = true := by
  decide +kernel
theorem c2548tr_closed : every (GhostNGram.checkLocal c2548M c2548S 2) c2548tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61455) c2548trl c2548trr (by decide +kernel) c2548trl_closed c2548trr_closed
theorem c2548t_closed : every (GhostNGram.checkLocal c2548M c2548S 2) c2548t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15613) c2548tl c2548tr (by decide +kernel) c2548tl_closed c2548tr_closed
noncomputable def c2548 : VerifiedNonhalting4 := ⟨c2548M,
  GhostNGram.check_neverHalts c2548M c2548S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2548t_closed)⟩
noncomputable def c2549M : Machine 4 := unpackMachine4 9051639217
noncomputable def c2549tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x30fd0c0f43c3d0ffc43cf10cfc4fff10c3c43f31003c7c3f0000c3c030f3fc0f0f1
noncomputable def c2549tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3c03cff0f3c00c0fce0ff38ff0300f380f0e033380f32030c8033200fc833ce
noncomputable def c2549t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15613) c2549tl c2549tr
noncomputable def c2549S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0xf0c0), c2549t⟩
theorem c2549tl_closed : every (GhostNGram.checkLocal c2549M c2549S 2) c2549tl.values = true := by
  decide +kernel
theorem c2549tr_closed : every (GhostNGram.checkLocal c2549M c2549S 2) c2549tr.values = true := by
  decide +kernel
theorem c2549t_closed : every (GhostNGram.checkLocal c2549M c2549S 2) c2549t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15613) c2549tl c2549tr (by decide +kernel) c2549tl_closed c2549tr_closed
noncomputable def c2549 : VerifiedNonhalting4 := ⟨c2549M,
  GhostNGram.check_neverHalts c2549M c2549S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2549t_closed)⟩
noncomputable def c2550M : Machine 4 := unpackMachine4 9054839217
noncomputable def c2550tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x303d0f0f4fcf1003c4f0f13ffc7c3f0f3fc3cc30000c3c030f3cc00c31
noncomputable def c2550tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c3cff0f3fc0cf00f3f03c3fce3c00c03f20f3f400f20cf38fc03
noncomputable def c2550t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12541) c2550tl c2550tr
noncomputable def c2550S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 3 3 2 0xf0c0), c2550t⟩
theorem c2550tl_closed : every (GhostNGram.checkLocal c2550M c2550S 2) c2550tl.values = true := by
  decide +kernel
theorem c2550tr_closed : every (GhostNGram.checkLocal c2550M c2550S 2) c2550tr.values = true := by
  decide +kernel
theorem c2550t_closed : every (GhostNGram.checkLocal c2550M c2550S 2) c2550t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12541) c2550tl c2550tr (by decide +kernel) c2550tl_closed c2550tr_closed
noncomputable def c2550 : VerifiedNonhalting4 := ⟨c2550M,
  GhostNGram.check_neverHalts c2550M c2550S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2550t_closed)⟩
noncomputable def c2551M : Machine 4 := unpackMachine4 9064439217
noncomputable def c2551t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c0ffffbc030ffbcfd0fc8ffef0f7cf130f40f100c303033c4cfd
noncomputable def c2551S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2551t⟩
theorem c2551t_closed : every (GhostNGram.checkLocal c2551M c2551S 1) c2551t.values = true := by
  decide +kernel
noncomputable def c2551 : VerifiedNonhalting4 := ⟨c2551M,
  GhostNGram.check_neverHalts c2551M c2551S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2551t_closed)⟩
noncomputable def c2552M : Machine 4 := unpackMachine4 9067639217
noncomputable def c2552tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfdf3c4c3df0f40f100c3030f0c4cf1
noncomputable def c2552tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0f3ffbffef00fcfe0fcbc3e33f83fe
noncomputable def c2552t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c2552tl c2552tr
noncomputable def c2552S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2552t⟩
theorem c2552tl_closed : every (GhostNGram.checkLocal c2552M c2552S 1) c2552tl.values = true := by
  decide +kernel
theorem c2552tr_closed : every (GhostNGram.checkLocal c2552M c2552S 1) c2552tr.values = true := by
  decide +kernel
theorem c2552t_closed : every (GhostNGram.checkLocal c2552M c2552S 1) c2552t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c2552tl c2552tr (by decide +kernel) c2552tl_closed c2552tr_closed
noncomputable def c2552 : VerifiedNonhalting4 := ⟨c2552M,
  GhostNGram.check_neverHalts c2552M c2552S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2552t_closed)⟩
noncomputable def c2553M : Machine 4 := unpackMachine4 9173239217
noncomputable def c2553tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30fdcc0f43c3dcf0f400f1000c0f330cc0c4303d
noncomputable def c2553tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf30f3c00cf3033c03c03f2cf3f7c032f03cbc0ce
noncomputable def c2553t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15613) c2553tl c2553tr
noncomputable def c2553S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 5 3 2 0xfcc3f00), c2553t⟩
theorem c2553tl_closed : every (GhostNGram.checkLocal c2553M c2553S 2) c2553tl.values = true := by
  decide +kernel
theorem c2553tr_closed : every (GhostNGram.checkLocal c2553M c2553S 2) c2553tr.values = true := by
  decide +kernel
theorem c2553t_closed : every (GhostNGram.checkLocal c2553M c2553S 2) c2553t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15613) c2553tl c2553tr (by decide +kernel) c2553tl_closed c2553tr_closed
noncomputable def c2553 : VerifiedNonhalting4 := ⟨c2553M,
  GhostNGram.check_neverHalts c2553M c2553S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2553t_closed)⟩
noncomputable def c2554M : Machine 4 := unpackMachine4 9205239217
noncomputable def c2554t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xf3cf3cf0cf00ff03fbc03200fc8f0030c3f4303d0fcf73031000c0f3f0003c43ffd
noncomputable def c2554S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0x3c3f00), c2554t⟩
theorem c2554t_closed : every (GhostNGram.checkLocal c2554M c2554S 2) c2554t.values = true := by
  decide +kernel
noncomputable def c2554 : VerifiedNonhalting4 := ⟨c2554M,
  GhostNGram.check_neverHalts c2554M c2554S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2554t_closed)⟩
noncomputable def c2555M : Machine 4 := unpackMachine4 9218039217
noncomputable def c2555t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c0fc00fc03ffcb3f23fc8003f3f7c3d33f70f100c00f130f43f2
noncomputable def c2555S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2555t⟩
theorem c2555t_closed : every (GhostNGram.checkLocal c2555M c2555S 1) c2555t.values = true := by
  decide +kernel
noncomputable def c2555 : VerifiedNonhalting4 := ⟨c2555M,
  GhostNGram.check_neverHalts c2555M c2555S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2555t_closed)⟩
noncomputable def c2556M : Machine 4 := unpackMachine4 9346039297
noncomputable def c2556t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf03fc03303f0030fc8003300c0fd00f4c3d303003030c000c03c4cfd
noncomputable def c2556S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2556t⟩
theorem c2556t_closed : every (GhostNGram.checkLocal c2556M c2556S 1) c2556t.values = true := by
  decide +kernel
noncomputable def c2556 : VerifiedNonhalting4 := ⟨c2556M,
  GhostNGram.check_neverHalts c2556M c2556S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2556t_closed)⟩
noncomputable def c2557M : Machine 4 := unpackMachine4 9346039337
noncomputable def c2557t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0f33f43f2f00c0f100c000c3030c3d
noncomputable def c2557S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2557t⟩
theorem c2557t_closed : every (GhostNGram.checkLocal c2557M c2557S 1) c2557t.values = true := by
  decide +kernel
noncomputable def c2557 : VerifiedNonhalting4 := ⟨c2557M,
  GhostNGram.check_neverHalts c2557M c2557S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2557t_closed)⟩
noncomputable def c2558M : Machine 4 := unpackMachine4 9346039357
noncomputable def c2558t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c03f03c3f233f40f2300c0f100f4c0c00c000c00c4c3d
noncomputable def c2558S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2558t⟩
theorem c2558t_closed : every (GhostNGram.checkLocal c2558M c2558S 1) c2558t.values = true := by
  decide +kernel
noncomputable def c2558 : VerifiedNonhalting4 := ⟨c2558M,
  GhostNGram.check_neverHalts c2558M c2558S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2558t_closed)⟩
noncomputable def c2559M : Machine 4 := unpackMachine4 9346039397
noncomputable def c2559t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff03c0f20fcbc0303c4c3d00c0c0c00c4cfd
noncomputable def c2559S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2559t⟩
theorem c2559t_closed : every (GhostNGram.checkLocal c2559M c2559S 1) c2559t.values = true := by
  decide +kernel
noncomputable def c2559 : VerifiedNonhalting4 := ⟨c2559M,
  GhostNGram.check_neverHalts c2559M c2559S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2559t_closed)⟩
noncomputable def c2560M : Machine 4 := unpackMachine4 9346039537
noncomputable def c2560tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f43f130f4f3d3cf00fc00c03f030f00f1
noncomputable def c2560tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcff03ff0ff33fcc30fcbc03fc0ffc3
noncomputable def c2560t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c2560tl c2560tr
noncomputable def c2560S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2560t⟩
theorem c2560tl_closed : every (GhostNGram.checkLocal c2560M c2560S 1) c2560tl.values = true := by
  decide +kernel
theorem c2560tr_closed : every (GhostNGram.checkLocal c2560M c2560S 1) c2560tr.values = true := by
  decide +kernel
theorem c2560t_closed : every (GhostNGram.checkLocal c2560M c2560S 1) c2560t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c2560tl c2560tr (by decide +kernel) c2560tl_closed c2560tr_closed
noncomputable def c2560 : VerifiedNonhalting4 := ⟨c2560M,
  GhostNGram.check_neverHalts c2560M c2560S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2560t_closed)⟩
noncomputable def c2561M : Machine 4 := unpackMachine4 9346039557
noncomputable def c2561t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc0ff03cc0333f43f2f00c03d30f4c3c00c003c03c40fd
noncomputable def c2561S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2561t⟩
theorem c2561t_closed : every (GhostNGram.checkLocal c2561M c2561S 1) c2561t.values = true := by
  decide +kernel
noncomputable def c2561 : VerifiedNonhalting4 := ⟨c2561M,
  GhostNGram.check_neverHalts c2561M c2561S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2561t_closed)⟩
noncomputable def c2562M : Machine 4 := unpackMachine4 9346039597
noncomputable def c2562t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x33fc0ffc3ff030fcbc03f30ccfd30f4f3d0cc403030f0f3c03c40f2
noncomputable def c2562S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2562t⟩
theorem c2562t_closed : every (GhostNGram.checkLocal c2562M c2562S 1) c2562t.values = true := by
  decide +kernel
noncomputable def c2562 : VerifiedNonhalting4 := ⟨c2562M,
  GhostNGram.check_neverHalts c2562M c2562S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2562t_closed)⟩
noncomputable def c2563M : Machine 4 := unpackMachine4 9538039217
noncomputable def c2563t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc0ff03fc030fc8c03003cc3d33f40f100c003100f40f2
noncomputable def c2563S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2563t⟩
theorem c2563t_closed : every (GhostNGram.checkLocal c2563M c2563S 1) c2563t.values = true := by
  decide +kernel
noncomputable def c2563 : VerifiedNonhalting4 := ⟨c2563M,
  GhostNGram.check_neverHalts c2563M c2563S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2563t_closed)⟩
noncomputable def c2564M : Machine 4 := unpackMachine4 9666039217
noncomputable def c2564t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf03fcfd0fcbc3330f7c3d00c3c3003c4cfd
noncomputable def c2564S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2564t⟩
theorem c2564t_closed : every (GhostNGram.checkLocal c2564M c2564S 1) c2564t.values = true := by
  decide +kernel
noncomputable def c2564 : VerifiedNonhalting4 := ⟨c2564M,
  GhostNGram.check_neverHalts c2564M c2564S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2564t_closed)⟩
noncomputable def c2565M : Machine 4 := unpackMachine4 9986039237
noncomputable def c2565t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf03fff2f0cf3f2f3f43f23fcbc3dc3c4c3df330030c030ccc03c4cfd
noncomputable def c2565S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2565t⟩
theorem c2565t_closed : every (GhostNGram.checkLocal c2565M c2565S 1) c2565t.values = true := by
  decide +kernel
noncomputable def c2565 : VerifiedNonhalting4 := ⟨c2565M,
  GhostNGram.check_neverHalts c2565M c2565S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2565t_closed)⟩
noncomputable def c2566M : Machine 4 := unpackMachine4 9986039337
noncomputable def c2566t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c0ffc3c3f2f0cff3303c4c3d00c030c3330cfd
noncomputable def c2566S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2566t⟩
theorem c2566t_closed : every (GhostNGram.checkLocal c2566M c2566S 1) c2566t.values = true := by
  decide +kernel
noncomputable def c2566 : VerifiedNonhalting4 := ⟨c2566M,
  GhostNGram.check_neverHalts c2566M c2566S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2566t_closed)⟩
noncomputable def c2567M : Machine 4 := unpackMachine4 9986039357
noncomputable def c2567tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfd3ff4c3d0cf4f3d3f3033100c0ccc0f300f1
noncomputable def c2567tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ccfff3fff3f03ff0f33cfcf30fcbc33fcccff3
noncomputable def c2567t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c2567tl c2567tr
noncomputable def c2567S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2567t⟩
theorem c2567tl_closed : every (GhostNGram.checkLocal c2567M c2567S 1) c2567tl.values = true := by
  decide +kernel
theorem c2567tr_closed : every (GhostNGram.checkLocal c2567M c2567S 1) c2567tr.values = true := by
  decide +kernel
theorem c2567t_closed : every (GhostNGram.checkLocal c2567M c2567S 1) c2567t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c2567tl c2567tr (by decide +kernel) c2567tl_closed c2567tr_closed
noncomputable def c2567 : VerifiedNonhalting4 := ⟨c2567M,
  GhostNGram.check_neverHalts c2567M c2567S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2567t_closed)⟩
noncomputable def c2568M : Machine 4 := unpackMachine4 9986039397
noncomputable def c2568tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c8f3d33f4ffd00c40f100c0ccc3f30c3d
noncomputable def c2568tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcf0c3ff0ff33fff3f0cff33f3cfc0f
noncomputable def c2568t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c2568tl c2568tr
noncomputable def c2568S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2568t⟩
theorem c2568tl_closed : every (GhostNGram.checkLocal c2568M c2568S 1) c2568tl.values = true := by
  decide +kernel
theorem c2568tr_closed : every (GhostNGram.checkLocal c2568M c2568S 1) c2568tr.values = true := by
  decide +kernel
theorem c2568t_closed : every (GhostNGram.checkLocal c2568M c2568S 1) c2568t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c2568tl c2568tr (by decide +kernel) c2568tl_closed c2568tr_closed
noncomputable def c2568 : VerifiedNonhalting4 := ⟨c2568M,
  GhostNGram.check_neverHalts c2568M c2568S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2568t_closed)⟩
noncomputable def c2569M : Machine 4 := unpackMachine4 9986039537
noncomputable def c2569tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3d03c43f130f43fc00c03f033f0ffc
noncomputable def c2569tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3fc0ff33fcf33ff43f2f0cfff3
noncomputable def c2569t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c2569tl c2569tr
noncomputable def c2569S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2569t⟩
theorem c2569tl_closed : every (GhostNGram.checkLocal c2569M c2569S 1) c2569tl.values = true := by
  decide +kernel
theorem c2569tr_closed : every (GhostNGram.checkLocal c2569M c2569S 1) c2569tr.values = true := by
  decide +kernel
theorem c2569t_closed : every (GhostNGram.checkLocal c2569M c2569S 1) c2569t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c2569tl c2569tr (by decide +kernel) c2569tl_closed c2569tr_closed
noncomputable def c2569 : VerifiedNonhalting4 := ⟨c2569M,
  GhostNGram.check_neverHalts c2569M c2569S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2569t_closed)⟩
noncomputable def c2570M : Machine 4 := unpackMachine4 9986039557
noncomputable def c2570tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfd0ff4c3d0cf4f3d3ff00f100c0cfc0ff03f1
noncomputable def c2570tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfcfff3fc0f333fccff3ccff30fcbc3333cfff3
noncomputable def c2570t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c2570tl c2570tr
noncomputable def c2570S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2570t⟩
theorem c2570tl_closed : every (GhostNGram.checkLocal c2570M c2570S 1) c2570tl.values = true := by
  decide +kernel
theorem c2570tr_closed : every (GhostNGram.checkLocal c2570M c2570S 1) c2570tr.values = true := by
  decide +kernel
theorem c2570t_closed : every (GhostNGram.checkLocal c2570M c2570S 1) c2570t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c2570tl c2570tr (by decide +kernel) c2570tl_closed c2570tr_closed
noncomputable def c2570 : VerifiedNonhalting4 := ⟨c2570M,
  GhostNGram.check_neverHalts c2570M c2570S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2570t_closed)⟩
noncomputable def c2571M : Machine 4 := unpackMachine4 9986039597
noncomputable def c2571tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c8f3d33f4ffd0cc40f100c0cfc3ff0c3d
noncomputable def c2571tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcffc3fccf0f3fff3f0cff33f3cfc0f
noncomputable def c2571t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c2571tl c2571tr
noncomputable def c2571S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2571t⟩
theorem c2571tl_closed : every (GhostNGram.checkLocal c2571M c2571S 1) c2571tl.values = true := by
  decide +kernel
theorem c2571tr_closed : every (GhostNGram.checkLocal c2571M c2571S 1) c2571tr.values = true := by
  decide +kernel
theorem c2571t_closed : every (GhostNGram.checkLocal c2571M c2571S 1) c2571t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c2571tl c2571tr (by decide +kernel) c2571tl_closed c2571tr_closed
noncomputable def c2571 : VerifiedNonhalting4 := ⟨c2571M,
  GhostNGram.check_neverHalts c2571M c2571S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2571t_closed)⟩
noncomputable def c2572M : Machine 4 := unpackMachine4 10178039217
noncomputable def c2572tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f2f0cccfd3ff40f230f433d00c033103c4f3d
noncomputable def c2572tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfcfff3cccff33c3cfffcfc0f33cfcf33fcff0f
noncomputable def c2572t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16179) c2572tl c2572tr
noncomputable def c2572S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2572t⟩
theorem c2572tl_closed : every (GhostNGram.checkLocal c2572M c2572S 1) c2572tl.values = true := by
  decide +kernel
theorem c2572tr_closed : every (GhostNGram.checkLocal c2572M c2572S 1) c2572tr.values = true := by
  decide +kernel
theorem c2572t_closed : every (GhostNGram.checkLocal c2572M c2572S 1) c2572t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16179) c2572tl c2572tr (by decide +kernel) c2572tl_closed c2572tr_closed
noncomputable def c2572 : VerifiedNonhalting4 := ⟨c2572M,
  GhostNGram.check_neverHalts c2572M c2572S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2572t_closed)⟩
noncomputable def c2573M : Machine 4 := unpackMachine4 10245239237
noncomputable def c2573t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cef03ccfd0fc8c0e03300f100c30300030cf1
noncomputable def c2573S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2573t⟩
theorem c2573t_closed : every (GhostNGram.checkLocal c2573M c2573S 1) c2573t.values = true := by
  decide +kernel
noncomputable def c2573 : VerifiedNonhalting4 := ⟨c2573M,
  GhostNGram.check_neverHalts c2573M c2573S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2573t_closed)⟩
noncomputable def c2574M : Machine 4 := unpackMachine4 10245239277
noncomputable def c2574t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cef03c3f20038c0e03c4cf100c30300330cfd
noncomputable def c2574S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2574t⟩
theorem c2574t_closed : every (GhostNGram.checkLocal c2574M c2574S 1) c2574t.values = true := by
  decide +kernel
noncomputable def c2574 : VerifiedNonhalting4 := ⟨c2574M,
  GhostNGram.check_neverHalts c2574M c2574S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2574t_closed)⟩
noncomputable def c2575M : Machine 4 := unpackMachine4 10245239337
noncomputable def c2575t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c0ffc3cc0e33f43f20f380cc03c433000c3030ccc0cf1
noncomputable def c2575S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2575t⟩
theorem c2575t_closed : every (GhostNGram.checkLocal c2575M c2575S 1) c2575t.values = true := by
  decide +kernel
noncomputable def c2575 : VerifiedNonhalting4 := ⟨c2575M,
  GhostNGram.check_neverHalts c2575M c2575S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2575t_closed)⟩
noncomputable def c2576M : Machine 4 := unpackMachine4 10245239377
noncomputable def c2576t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cef03c3320fc8c0e03c4cf100c30300330cfd
noncomputable def c2576S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2576t⟩
theorem c2576t_closed : every (GhostNGram.checkLocal c2576M c2576S 1) c2576t.values = true := by
  decide +kernel
noncomputable def c2576 : VerifiedNonhalting4 := ⟨c2576M,
  GhostNGram.check_neverHalts c2576M c2576S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2576t_closed)⟩
noncomputable def c2577M : Machine 4 := unpackMachine4 10245239437
noncomputable def c2577t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3bc0f33f43f230380fc03c7c3000c303030f0cf1
noncomputable def c2577S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2577t⟩
theorem c2577t_closed : every (GhostNGram.checkLocal c2577M c2577S 1) c2577t.values = true := by
  decide +kernel
noncomputable def c2577 : VerifiedNonhalting4 := ⟨c2577M,
  GhostNGram.check_neverHalts c2577M c2577S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2577t_closed)⟩
noncomputable def c2578M : Machine 4 := unpackMachine4 10245239477
noncomputable def c2578t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf03c3f230383ce03c4cf100c303003f0cfd
noncomputable def c2578S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2578t⟩
theorem c2578t_closed : every (GhostNGram.checkLocal c2578M c2578S 1) c2578t.values = true := by
  decide +kernel
noncomputable def c2578 : VerifiedNonhalting4 := ⟨c2578M,
  GhostNGram.check_neverHalts c2578M c2578S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2578t_closed)⟩
noncomputable def c2579M : Machine 4 := unpackMachine4 10245239497
noncomputable def c2579t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x303fc0f0038c0e0f38cf133f40fc00c303003c43f2
noncomputable def c2579S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2579t⟩
theorem c2579t_closed : every (GhostNGram.checkLocal c2579M c2579S 1) c2579t.values = true := by
  decide +kernel
noncomputable def c2579 : VerifiedNonhalting4 := ⟨c2579M,
  GhostNGram.check_neverHalts c2579M c2579S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2579t_closed)⟩
noncomputable def c2580M : Machine 4 := unpackMachine4 10245239537
noncomputable def c2580tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc43fc03c4cf10fc33f000c3030c3c00fc
noncomputable def c2580tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcf0f3bc0ff33cc0e33f4ffd0fc8f0e
noncomputable def c2580t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c2580tl c2580tr
noncomputable def c2580S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2580t⟩
theorem c2580tl_closed : every (GhostNGram.checkLocal c2580M c2580S 1) c2580tl.values = true := by
  decide +kernel
theorem c2580tr_closed : every (GhostNGram.checkLocal c2580M c2580S 1) c2580tr.values = true := by
  decide +kernel
theorem c2580t_closed : every (GhostNGram.checkLocal c2580M c2580S 1) c2580t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c2580tl c2580tr (by decide +kernel) c2580tl_closed c2580tr_closed
noncomputable def c2580 : VerifiedNonhalting4 := ⟨c2580M,
  GhostNGram.check_neverHalts c2580M c2580S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2580t_closed)⟩
noncomputable def c2581M : Machine 4 := unpackMachine4 10245239557
noncomputable def c2581tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f10ff00f133c73f000c3030c3c00fc
noncomputable def c2581tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcf0f3bc0ff33cc0e33f4ffd0fc8f0e
noncomputable def c2581t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c2581tl c2581tr
noncomputable def c2581S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2581t⟩
theorem c2581tl_closed : every (GhostNGram.checkLocal c2581M c2581S 1) c2581tl.values = true := by
  decide +kernel
theorem c2581tr_closed : every (GhostNGram.checkLocal c2581M c2581S 1) c2581tr.values = true := by
  decide +kernel
theorem c2581t_closed : every (GhostNGram.checkLocal c2581M c2581S 1) c2581t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c2581tl c2581tr (by decide +kernel) c2581tl_closed c2581tr_closed
noncomputable def c2581 : VerifiedNonhalting4 := ⟨c2581M,
  GhostNGram.check_neverHalts c2581M c2581S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2581t_closed)⟩
noncomputable def c2582M : Machine 4 := unpackMachine4 10245239577
noncomputable def c2582t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf03c3f230383ce03c4cf100c303003f0cfd
noncomputable def c2582S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2582t⟩
theorem c2582t_closed : every (GhostNGram.checkLocal c2582M c2582S 1) c2582t.values = true := by
  decide +kernel
noncomputable def c2582 : VerifiedNonhalting4 := ⟨c2582M,
  GhostNGram.check_neverHalts c2582M c2582S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2582t_closed)⟩
noncomputable def c2583M : Machine 4 := unpackMachine4 10312439217
noncomputable def c2583tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3cbcfd03cb0fdf0f40fd33f7cf1c3c4cf1c0c4030c0c003103c4c3d
noncomputable def c2583tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf03fc03303cfce0f3b3ceff38c0e003b00e3fcbcf20fcb3f2ffcbc0e
noncomputable def c2583t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c2583tl c2583tr
noncomputable def c2583S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2583t⟩
theorem c2583tl_closed : every (GhostNGram.checkLocal c2583M c2583S 1) c2583tl.values = true := by
  decide +kernel
theorem c2583tr_closed : every (GhostNGram.checkLocal c2583M c2583S 1) c2583tr.values = true := by
  decide +kernel
theorem c2583t_closed : every (GhostNGram.checkLocal c2583M c2583S 1) c2583t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c2583tl c2583tr (by decide +kernel) c2583tl_closed c2583tr_closed
noncomputable def c2583 : VerifiedNonhalting4 := ⟨c2583M,
  GhostNGram.check_neverHalts c2583M c2583S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2583t_closed)⟩
noncomputable def c2584M : Machine 4 := unpackMachine4 10952439217
noncomputable def c2584t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0cfc0f303bcf20fcbc0ef3f7c3d33f703100c3c3003c4cf2
noncomputable def c2584S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2584t⟩
theorem c2584t_closed : every (GhostNGram.checkLocal c2584M c2584S 1) c2584t.values = true := by
  decide +kernel
noncomputable def c2584 : VerifiedNonhalting4 := ⟨c2584M,
  GhostNGram.check_neverHalts c2584M c2584S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2584t_closed)⟩
noncomputable def c2585M : Machine 4 := unpackMachine4 10251639217
noncomputable def c2585tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f2f3f4032c0cb0f100c0c3103c4cfd
noncomputable def c2585tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03c0cec338c0e3fcbff2003bc0e
noncomputable def c2585t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c2585tl c2585tr
noncomputable def c2585S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2585t⟩
theorem c2585tl_closed : every (GhostNGram.checkLocal c2585M c2585S 1) c2585tl.values = true := by
  decide +kernel
theorem c2585tr_closed : every (GhostNGram.checkLocal c2585M c2585S 1) c2585tr.values = true := by
  decide +kernel
theorem c2585t_closed : every (GhostNGram.checkLocal c2585M c2585S 1) c2585t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c2585tl c2585tr (by decide +kernel) c2585tl_closed c2585tr_closed
noncomputable def c2585 : VerifiedNonhalting4 := ⟨c2585M,
  GhostNGram.check_neverHalts c2585M c2585S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2585t_closed)⟩
noncomputable def c2586M : Machine 4 := unpackMachine4 10318839217
noncomputable def c2586t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3003f03cc0e3fcbff2f03bcfd0fcb0f100c00f133f73f2
noncomputable def c2586S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2586t⟩
theorem c2586t_closed : every (GhostNGram.checkLocal c2586M c2586S 1) c2586t.values = true := by
  decide +kernel
noncomputable def c2586 : VerifiedNonhalting4 := ⟨c2586M,
  GhostNGram.check_neverHalts c2586M c2586S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2586t_closed)⟩
noncomputable def c2587M : Machine 4 := unpackMachine4 10638839217
noncomputable def c2587t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x303fc0f3038003c00ccfd0fc80f100c0c3003f400e
noncomputable def c2587S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2587t⟩
theorem c2587t_closed : every (GhostNGram.checkLocal c2587M c2587S 1) c2587t.values = true := by
  decide +kernel
noncomputable def c2587 : VerifiedNonhalting4 := ⟨c2587M,
  GhostNGram.check_neverHalts c2587M c2587S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2587t_closed)⟩
noncomputable def c2588M : Machine 4 := unpackMachine4 10958839217
noncomputable def c2588tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfc8cfdf3f43f2c3c40fd00c0c3003c70fd
noncomputable def c2588tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0f00cf033303cc0effc800ec03bc0e
noncomputable def c2588t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c2588tl c2588tr
noncomputable def c2588S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2588t⟩
theorem c2588tl_closed : every (GhostNGram.checkLocal c2588M c2588S 1) c2588tl.values = true := by
  decide +kernel
theorem c2588tr_closed : every (GhostNGram.checkLocal c2588M c2588S 1) c2588tr.values = true := by
  decide +kernel
theorem c2588t_closed : every (GhostNGram.checkLocal c2588M c2588S 1) c2588t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c2588tl c2588tr (by decide +kernel) c2588tl_closed c2588tr_closed
noncomputable def c2588 : VerifiedNonhalting4 := ⟨c2588M,
  GhostNGram.check_neverHalts c2588M c2588S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2588t_closed)⟩
noncomputable def c2589M : Machine 4 := unpackMachine4 11278839217
noncomputable def c2589tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f23038cfd0ff4ffd3fc00f100c0cf00fc03f1
noncomputable def c2589tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfcfff3fc0f333fccfc3cc3f33c3b03303cf3f3
noncomputable def c2589t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 782) c2589tl c2589tr
noncomputable def c2589S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2589t⟩
theorem c2589tl_closed : every (GhostNGram.checkLocal c2589M c2589S 1) c2589tl.values = true := by
  decide +kernel
theorem c2589tr_closed : every (GhostNGram.checkLocal c2589M c2589S 1) c2589tr.values = true := by
  decide +kernel
theorem c2589t_closed : every (GhostNGram.checkLocal c2589M c2589S 1) c2589t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 782) c2589tl c2589tr (by decide +kernel) c2589tl_closed c2589tr_closed
noncomputable def c2589 : VerifiedNonhalting4 := ⟨c2589M,
  GhostNGram.check_neverHalts c2589M c2589S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2589t_closed)⟩
noncomputable def c2590M : Machine 4 := unpackMachine4 10261239237
noncomputable def c2590t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3c0f0fc8c0e03c40300030cfd
noncomputable def c2590S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2590t⟩
theorem c2590t_closed : every (GhostNGram.checkLocal c2590M c2590S 1) c2590t.values = true := by
  decide +kernel
noncomputable def c2590 : VerifiedNonhalting4 := ⟨c2590M,
  GhostNGram.check_neverHalts c2590M c2590S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2590t_closed)⟩
noncomputable def c2591M : Machine 4 := unpackMachine4 10261239277
noncomputable def c2591tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ff4cf13fc4cfd30c4f3100c033000300f1
noncomputable def c2591tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3fc0ffc3fccf3c380ce0cc83f230383ce
noncomputable def c2591t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c2591tl c2591tr
noncomputable def c2591S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2591t⟩
theorem c2591tl_closed : every (GhostNGram.checkLocal c2591M c2591S 1) c2591tl.values = true := by
  decide +kernel
theorem c2591tr_closed : every (GhostNGram.checkLocal c2591M c2591S 1) c2591tr.values = true := by
  decide +kernel
theorem c2591t_closed : every (GhostNGram.checkLocal c2591M c2591S 1) c2591t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c2591tl c2591tr (by decide +kernel) c2591tl_closed c2591tr_closed
noncomputable def c2591 : VerifiedNonhalting4 := ⟨c2591M,
  GhostNGram.check_neverHalts c2591M c2591S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2591t_closed)⟩
noncomputable def c2592M : Machine 4 := unpackMachine4 10261239337
noncomputable def c2592t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3c0f0fc8c0e03c40300030cfd
noncomputable def c2592S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2592t⟩
theorem c2592t_closed : every (GhostNGram.checkLocal c2592M c2592S 1) c2592t.values = true := by
  decide +kernel
noncomputable def c2592 : VerifiedNonhalting4 := ⟨c2592M,
  GhostNGram.check_neverHalts c2592M c2592S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2592t_closed)⟩
noncomputable def c2593M : Machine 4 := unpackMachine4 10261239377
noncomputable def c2593t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c0ffc3cc0e00c83f20338f3103c400c00c033030c4cfd
noncomputable def c2593S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2593t⟩
theorem c2593t_closed : every (GhostNGram.checkLocal c2593M c2593S 1) c2593t.values = true := by
  decide +kernel
noncomputable def c2593 : VerifiedNonhalting4 := ⟨c2593M,
  GhostNGram.check_neverHalts c2593M c2593S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2593t_closed)⟩
noncomputable def c2594M : Machine 4 := unpackMachine4 10261239437
noncomputable def c2594t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0ff03c3f20038c0e03c40fd00c0c3000f0cfd
noncomputable def c2594S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2594t⟩
theorem c2594t_closed : every (GhostNGram.checkLocal c2594M c2594S 1) c2594t.values = true := by
  decide +kernel
noncomputable def c2594 : VerifiedNonhalting4 := ⟨c2594M,
  GhostNGram.check_neverHalts c2594M c2594S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2594t_closed)⟩
noncomputable def c2595M : Machine 4 := unpackMachine4 10261239457
noncomputable def c2595t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf03ff0f0fc8c0e0338f3103c403c00c033030c4cfd
noncomputable def c2595S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2595t⟩
theorem c2595t_closed : every (GhostNGram.checkLocal c2595M c2595S 1) c2595t.values = true := by
  decide +kernel
noncomputable def c2595 : VerifiedNonhalting4 := ⟨c2595M,
  GhostNGram.check_neverHalts c2595M c2595S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2595t_closed)⟩
noncomputable def c2596M : Machine 4 := unpackMachine4 10261239537
noncomputable def c2596t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf33ffcff03cc0e3c3bf0f3ff43f133f403c00c00f003c43f2
noncomputable def c2596S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2596t⟩
theorem c2596t_closed : every (GhostNGram.checkLocal c2596M c2596S 1) c2596t.values = true := by
  decide +kernel
noncomputable def c2596 : VerifiedNonhalting4 := ⟨c2596M,
  GhostNGram.check_neverHalts c2596M c2596S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2596t_closed)⟩
noncomputable def c2597M : Machine 4 := unpackMachine4 10261239557
noncomputable def c2597t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3c0f0fc8c0e03c403000f0cfd
noncomputable def c2597S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2597t⟩
theorem c2597t_closed : every (GhostNGram.checkLocal c2597M c2597S 1) c2597t.values = true := by
  decide +kernel
noncomputable def c2597 : VerifiedNonhalting4 := ⟨c2597M,
  GhostNGram.check_neverHalts c2597M c2597S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2597t_closed)⟩
noncomputable def c2598M : Machine 4 := unpackMachine4 10968439217
noncomputable def c2598t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0f0fc8c0e30cc03d00c3c3003c4cfd
noncomputable def c2598S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2598t⟩
theorem c2598t_closed : every (GhostNGram.checkLocal c2598M c2598S 1) c2598t.values = true := by
  decide +kernel
noncomputable def c2598 : VerifiedNonhalting4 := ⟨c2598M,
  GhostNGram.check_neverHalts c2598M c2598S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2598t_closed)⟩
noncomputable def c2599M : Machine 4 := unpackMachine4 10267639217
noncomputable def c2599tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc8cfd3ff403203c4cf100c0c313cc4ff1
noncomputable def c2599tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcff03ff0ff33c0ce0038c0e3c383ce
noncomputable def c2599t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c2599tl c2599tr
noncomputable def c2599S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2599t⟩
theorem c2599tl_closed : every (GhostNGram.checkLocal c2599M c2599S 1) c2599tl.values = true := by
  decide +kernel
theorem c2599tr_closed : every (GhostNGram.checkLocal c2599M c2599S 1) c2599tr.values = true := by
  decide +kernel
theorem c2599t_closed : every (GhostNGram.checkLocal c2599M c2599S 1) c2599t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c2599tl c2599tr (by decide +kernel) c2599tl_closed c2599tr_closed
noncomputable def c2599 : VerifiedNonhalting4 := ⟨c2599M,
  GhostNGram.check_neverHalts c2599M c2599S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2599t_closed)⟩
noncomputable def c2600M : Machine 4 := unpackMachine4 10334839217
noncomputable def c2600tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc83f133f4ffd30c4f3100c00f00fc00f1
noncomputable def c2600tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcff03ff0ff33c3033038f0e033800f
noncomputable def c2600t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c2600tl c2600tr
noncomputable def c2600S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2600t⟩
theorem c2600tl_closed : every (GhostNGram.checkLocal c2600M c2600S 1) c2600tl.values = true := by
  decide +kernel
theorem c2600tr_closed : every (GhostNGram.checkLocal c2600M c2600S 1) c2600tr.values = true := by
  decide +kernel
theorem c2600t_closed : every (GhostNGram.checkLocal c2600M c2600S 1) c2600t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c2600tl c2600tr (by decide +kernel) c2600tl_closed c2600tr_closed
noncomputable def c2600 : VerifiedNonhalting4 := ⟨c2600M,
  GhostNGram.check_neverHalts c2600M c2600S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2600t_closed)⟩
noncomputable def c2601M : Machine 4 := unpackMachine4 10654839217
noncomputable def c2601t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c0ffc3c30330380ce003ccfd00c8f3100c0c3103c43f2
noncomputable def c2601S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2601t⟩
theorem c2601t_closed : every (GhostNGram.checkLocal c2601M c2601S 1) c2601t.values = true := by
  decide +kernel
noncomputable def c2601 : VerifiedNonhalting4 := ⟨c2601M,
  GhostNGram.check_neverHalts c2601M c2601S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2601t_closed)⟩
noncomputable def c2602M : Machine 4 := unpackMachine4 10974839217
noncomputable def c2602tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc83f203f4cfd0ff4c313cc4f3000c0c3033c00f1
noncomputable def c2602tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f0f333cc0ff03cf0f00cc333303830e033800f
noncomputable def c2602t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 14) c2602tl c2602tr
noncomputable def c2602S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2602t⟩
theorem c2602tl_closed : every (GhostNGram.checkLocal c2602M c2602S 1) c2602tl.values = true := by
  decide +kernel
theorem c2602tr_closed : every (GhostNGram.checkLocal c2602M c2602S 1) c2602tr.values = true := by
  decide +kernel
theorem c2602t_closed : every (GhostNGram.checkLocal c2602M c2602S 1) c2602t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 14) c2602tl c2602tr (by decide +kernel) c2602tl_closed c2602tr_closed
noncomputable def c2602 : VerifiedNonhalting4 := ⟨c2602M,
  GhostNGram.check_neverHalts c2602M c2602S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2602t_closed)⟩
noncomputable def c2603M : Machine 4 := unpackMachine4 11294839217
noncomputable def c2603tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x320fc4cfd3ff4f3100c00f030c40f1
noncomputable def c2603tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcff03ff0ff33c3333038f0e033800f
noncomputable def c2603t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c2603tl c2603tr
noncomputable def c2603S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2603t⟩
theorem c2603tl_closed : every (GhostNGram.checkLocal c2603M c2603S 1) c2603tl.values = true := by
  decide +kernel
theorem c2603tr_closed : every (GhostNGram.checkLocal c2603M c2603S 1) c2603tr.values = true := by
  decide +kernel
theorem c2603t_closed : every (GhostNGram.checkLocal c2603M c2603S 1) c2603t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c2603tl c2603tr (by decide +kernel) c2603tl_closed c2603tr_closed
noncomputable def c2603 : VerifiedNonhalting4 := ⟨c2603M,
  GhostNGram.check_neverHalts c2603M c2603S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2603t_closed)⟩
noncomputable def c2604M : Machine 4 := unpackMachine4 10277239217
noncomputable def c2604t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3c0f0fc8c3e03c4030f0c0cfd
noncomputable def c2604S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2604t⟩
theorem c2604t_closed : every (GhostNGram.checkLocal c2604M c2604S 1) c2604t.values = true := by
  decide +kernel
noncomputable def c2604 : VerifiedNonhalting4 := ⟨c2604M,
  GhostNGram.check_neverHalts c2604M c2604S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2604t_closed)⟩
noncomputable def c2605M : Machine 4 := unpackMachine4 10344439217
noncomputable def c2605tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfdf3c7c3d33f40f100c3030f0c4cf1
noncomputable def c2605tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0f3ffbffef00fcfe30fbc3e33f83fe
noncomputable def c2605t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c2605tl c2605tr
noncomputable def c2605S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2605t⟩
theorem c2605tl_closed : every (GhostNGram.checkLocal c2605M c2605S 1) c2605tl.values = true := by
  decide +kernel
theorem c2605tr_closed : every (GhostNGram.checkLocal c2605M c2605S 1) c2605tr.values = true := by
  decide +kernel
theorem c2605t_closed : every (GhostNGram.checkLocal c2605M c2605S 1) c2605t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c2605tl c2605tr (by decide +kernel) c2605tl_closed c2605tr_closed
noncomputable def c2605 : VerifiedNonhalting4 := ⟨c2605M,
  GhostNGram.check_neverHalts c2605M c2605S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2605t_closed)⟩
noncomputable def c2606M : Machine 4 := unpackMachine4 10984439217
noncomputable def c2606t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0cfc0f33f8c3ef0fbcfef3f7c3d33f7c3100c3c3003c43f2
noncomputable def c2606S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2606t⟩
theorem c2606t_closed : every (GhostNGram.checkLocal c2606M c2606S 1) c2606t.values = true := by
  decide +kernel
noncomputable def c2606 : VerifiedNonhalting4 := ⟨c2606M,
  GhostNGram.check_neverHalts c2606M c2606S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2606t_closed)⟩
noncomputable def c2607M : Machine 4 := unpackMachine4 10283639217
noncomputable def c2607t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfef03cc3ef0f8cfe33f7c3200c3c3103c43f2
noncomputable def c2607S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2607t⟩
theorem c2607t_closed : every (GhostNGram.checkLocal c2607M c2607S 1) c2607t.values = true := by
  decide +kernel
noncomputable def c2607 : VerifiedNonhalting4 := ⟨c2607M,
  GhostNGram.check_neverHalts c2607M c2607S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2607t_closed)⟩
noncomputable def c2608M : Machine 4 := unpackMachine4 10990839217
noncomputable def c2608t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf03cc3ef0fbc3333f7cfd00c3c3003c43f2
noncomputable def c2608S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2608t⟩
theorem c2608t_closed : every (GhostNGram.checkLocal c2608M c2608S 1) c2608t.values = true := by
  decide +kernel
noncomputable def c2608 : VerifiedNonhalting4 := ⟨c2608M,
  GhostNGram.check_neverHalts c2608M c2608S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2608t_closed)⟩
noncomputable def c2609M : Machine 4 := unpackMachine4 10293239237
noncomputable def c2609t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03c3f230f80f100c000c0330cfd
noncomputable def c2609S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2609t⟩
theorem c2609t_closed : every (GhostNGram.checkLocal c2609M c2609S 1) c2609t.values = true := by
  decide +kernel
noncomputable def c2609 : VerifiedNonhalting4 := ⟨c2609M,
  GhostNGram.check_neverHalts c2609M c2609S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2609t_closed)⟩
noncomputable def c2610M : Machine 4 := unpackMachine4 10293239277
noncomputable def c2610t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff3ff0ff33cf3e30f833ef03c3f233f4ffd03c403003c00cc0fc403e
noncomputable def c2610S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2610t⟩
theorem c2610t_closed : every (GhostNGram.checkLocal c2610M c2610S 1) c2610t.values = true := by
  decide +kernel
noncomputable def c2610 : VerifiedNonhalting4 := ⟨c2610M,
  GhostNGram.check_neverHalts c2610M c2610S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2610t_closed)⟩
noncomputable def c2611M : Machine 4 := unpackMachine4 10293239297
noncomputable def c2611tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc83f133f4ffd30c4f3100c03f003300f1
noncomputable def c2611tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcf0c3ff0ff33c00f30f8f3e03fbc0f
noncomputable def c2611t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c2611tl c2611tr
noncomputable def c2611S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2611t⟩
theorem c2611tl_closed : every (GhostNGram.checkLocal c2611M c2611S 1) c2611tl.values = true := by
  decide +kernel
theorem c2611tr_closed : every (GhostNGram.checkLocal c2611M c2611S 1) c2611tr.values = true := by
  decide +kernel
theorem c2611t_closed : every (GhostNGram.checkLocal c2611M c2611S 1) c2611t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c2611tl c2611tr (by decide +kernel) c2611tl_closed c2611tr_closed
noncomputable def c2611 : VerifiedNonhalting4 := ⟨c2611M,
  GhostNGram.check_neverHalts c2611M c2611S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2611t_closed)⟩
noncomputable def c2612M : Machine 4 := unpackMachine4 10293239337
noncomputable def c2612t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f0f0fc8c3ef03c0f100c03300330cfd
noncomputable def c2612S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2612t⟩
theorem c2612t_closed : every (GhostNGram.checkLocal c2612M c2612S 1) c2612t.values = true := by
  decide +kernel
noncomputable def c2612 : VerifiedNonhalting4 := ⟨c2612M,
  GhostNGram.check_neverHalts c2612M c2612S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2612t_closed)⟩
noncomputable def c2613M : Machine 4 := unpackMachine4 10293239377
noncomputable def c2613tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xffd0fc4ff133f40f100c03f00330cf1
noncomputable def c2613tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3ff0ff33c3fe0fc8c3e3cfbc0f
noncomputable def c2613t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c2613tl c2613tr
noncomputable def c2613S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2613t⟩
theorem c2613tl_closed : every (GhostNGram.checkLocal c2613M c2613S 1) c2613tl.values = true := by
  decide +kernel
theorem c2613tr_closed : every (GhostNGram.checkLocal c2613M c2613S 1) c2613tr.values = true := by
  decide +kernel
theorem c2613t_closed : every (GhostNGram.checkLocal c2613M c2613S 1) c2613t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c2613tl c2613tr (by decide +kernel) c2613tl_closed c2613tr_closed
noncomputable def c2613 : VerifiedNonhalting4 := ⟨c2613M,
  GhostNGram.check_neverHalts c2613M c2613S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2613t_closed)⟩
noncomputable def c2614M : Machine 4 := unpackMachine4 10293239437
noncomputable def c2614t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0f33f43f230f80fc00c3c3030f00f1
noncomputable def c2614S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2614t⟩
theorem c2614t_closed : every (GhostNGram.checkLocal c2614M c2614S 1) c2614t.values = true := by
  decide +kernel
noncomputable def c2614 : VerifiedNonhalting4 := ⟨c2614M,
  GhostNGram.check_neverHalts c2614M c2614S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2614t_closed)⟩
noncomputable def c2615M : Machine 4 := unpackMachine4 10293239477
noncomputable def c2615t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3c0f0fc8c3e03c403003f0cfd
noncomputable def c2615S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2615t⟩
theorem c2615t_closed : every (GhostNGram.checkLocal c2615M c2615S 1) c2615t.values = true := by
  decide +kernel
noncomputable def c2615 : VerifiedNonhalting4 := ⟨c2615M,
  GhostNGram.check_neverHalts c2615M c2615S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2615t_closed)⟩
noncomputable def c2616M : Machine 4 := unpackMachine4 10293239497
noncomputable def c2616tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc8cfd3ff40f100c00f003f03f1
noncomputable def c2616tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3ff0ff33fc0f30f8f3e303cf0f
noncomputable def c2616t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c2616tl c2616tr
noncomputable def c2616S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2616t⟩
theorem c2616tl_closed : every (GhostNGram.checkLocal c2616M c2616S 1) c2616tl.values = true := by
  decide +kernel
theorem c2616tr_closed : every (GhostNGram.checkLocal c2616M c2616S 1) c2616tr.values = true := by
  decide +kernel
theorem c2616t_closed : every (GhostNGram.checkLocal c2616M c2616S 1) c2616t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c2616tl c2616tr (by decide +kernel) c2616tl_closed c2616tr_closed
noncomputable def c2616 : VerifiedNonhalting4 := ⟨c2616M,
  GhostNGram.check_neverHalts c2616M c2616S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2616t_closed)⟩
noncomputable def c2617M : Machine 4 := unpackMachine4 10293239537
noncomputable def c2617t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf33ffcff03cc3e3cfbf0f3ff43f133f40fc00c03f003c43f2
noncomputable def c2617S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2617t⟩
theorem c2617t_closed : every (GhostNGram.checkLocal c2617M c2617S 1) c2617t.values = true := by
  decide +kernel
noncomputable def c2617 : VerifiedNonhalting4 := ⟨c2617M,
  GhostNGram.check_neverHalts c2617M c2617S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2617t_closed)⟩
noncomputable def c2618M : Machine 4 := unpackMachine4 10293239557
noncomputable def c2618t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ccfff3fc0f30f8f3efc3ccfd3ff40f100c00fc0fc43f2
noncomputable def c2618S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2618t⟩
theorem c2618t_closed : every (GhostNGram.checkLocal c2618M c2618S 1) c2618t.values = true := by
  decide +kernel
noncomputable def c2618 : VerifiedNonhalting4 := ⟨c2618M,
  GhostNGram.check_neverHalts c2618M c2618S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2618t_closed)⟩
noncomputable def c2619M : Machine 4 := unpackMachine4 10293239577
noncomputable def c2619t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3c0f0fc8c3e03c403003f0cfd
noncomputable def c2619S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2619t⟩
theorem c2619t_closed : every (GhostNGram.checkLocal c2619M c2619S 1) c2619t.values = true := by
  decide +kernel
noncomputable def c2619 : VerifiedNonhalting4 := ⟨c2619M,
  GhostNGram.check_neverHalts c2619M c2619S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2619t_closed)⟩
noncomputable def c2620M : Machine 4 := unpackMachine4 10296439217
noncomputable def c2620t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0f00f8c3e303ccfd00c00f103f43f2
noncomputable def c2620S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2620t⟩
theorem c2620t_closed : every (GhostNGram.checkLocal c2620M c2620S 1) c2620t.values = true := by
  decide +kernel
noncomputable def c2620 : VerifiedNonhalting4 := ⟨c2620M,
  GhostNGram.check_neverHalts c2620M c2620S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2620t_closed)⟩
noncomputable def c2621M : Machine 4 := unpackMachine4 10299639217
noncomputable def c2621t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3c0f30f80fe33f403003c43f2
noncomputable def c2621S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2621t⟩
theorem c2621t_closed : every (GhostNGram.checkLocal c2621M c2621S 1) c2621t.values = true := by
  decide +kernel
noncomputable def c2621 : VerifiedNonhalting4 := ⟨c2621M,
  GhostNGram.check_neverHalts c2621M c2621S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2621t_closed)⟩
noncomputable def c2622M : Machine 4 := unpackMachine4 10686839217
noncomputable def c2622tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f233f4ffd0cc8cf100c033003c4ff1
noncomputable def c2622tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3c0cff33fc0f3cf83fe0f0ff0f
noncomputable def c2622t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c2622tl c2622tr
noncomputable def c2622S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2622t⟩
theorem c2622tl_closed : every (GhostNGram.checkLocal c2622M c2622S 1) c2622tl.values = true := by
  decide +kernel
theorem c2622tr_closed : every (GhostNGram.checkLocal c2622M c2622S 1) c2622tr.values = true := by
  decide +kernel
theorem c2622t_closed : every (GhostNGram.checkLocal c2622M c2622S 1) c2622t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c2622tl c2622tr (by decide +kernel) c2622tl_closed c2622tr_closed
noncomputable def c2622 : VerifiedNonhalting4 := ⟨c2622M,
  GhostNGram.check_neverHalts c2622M c2622S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2622t_closed)⟩
noncomputable def c2623M : Machine 4 := unpackMachine4 11326839217
noncomputable def c2623tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3323fc4cfd3ff4cf100c03f003c43f1
noncomputable def c2623tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcffc3c0cff33c3f330f8f3e0ffbc0f
noncomputable def c2623t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c2623tl c2623tr
noncomputable def c2623S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2623t⟩
theorem c2623tl_closed : every (GhostNGram.checkLocal c2623M c2623S 1) c2623tl.values = true := by
  decide +kernel
theorem c2623tr_closed : every (GhostNGram.checkLocal c2623M c2623S 1) c2623tr.values = true := by
  decide +kernel
theorem c2623t_closed : every (GhostNGram.checkLocal c2623M c2623S 1) c2623t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c2623tl c2623tr (by decide +kernel) c2623tl_closed c2623tr_closed
noncomputable def c2623 : VerifiedNonhalting4 := ⟨c2623M,
  GhostNGram.check_neverHalts c2623M c2623S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2623t_closed)⟩
noncomputable def c2624M : Machine 4 := unpackMachine4 11586039217
noncomputable def c2624t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03c00f303c3f200c00f133f4003
noncomputable def c2624S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2624t⟩
theorem c2624t_closed : every (GhostNGram.checkLocal c2624M c2624S 1) c2624t.values = true := by
  decide +kernel
noncomputable def c2624 : VerifiedNonhalting4 := ⟨c2624M,
  GhostNGram.check_neverHalts c2624M c2624S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2624t_closed)⟩
noncomputable def c2625M : Machine 4 := unpackMachine4 11733239217
noncomputable def c2625tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x320cc8ff133f4ffd3cc40f100c033030c4cf1
noncomputable def c2625tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3cf0ffc3fccf003cc0f03383ce000fc0f
noncomputable def c2625t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c2625tl c2625tr
noncomputable def c2625S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2625t⟩
theorem c2625tl_closed : every (GhostNGram.checkLocal c2625M c2625S 1) c2625tl.values = true := by
  decide +kernel
theorem c2625tr_closed : every (GhostNGram.checkLocal c2625M c2625S 1) c2625tr.values = true := by
  decide +kernel
theorem c2625t_closed : every (GhostNGram.checkLocal c2625M c2625S 1) c2625t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c2625tl c2625tr (by decide +kernel) c2625tl_closed c2625tr_closed
noncomputable def c2625 : VerifiedNonhalting4 := ⟨c2625M,
  GhostNGram.check_neverHalts c2625M c2625S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2625t_closed)⟩
noncomputable def c2626M : Machine 4 := unpackMachine4 11765239217
noncomputable def c2626tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffd00c83f13fc4cfd3cc40f100c03f030c4cf1
noncomputable def c2626tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ccfff3fc0f3c3ff0f000c00f0fc80fe0ff8c0f
noncomputable def c2626t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c2626tl c2626tr
noncomputable def c2626S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2626t⟩
theorem c2626tl_closed : every (GhostNGram.checkLocal c2626M c2626S 1) c2626tl.values = true := by
  decide +kernel
theorem c2626tr_closed : every (GhostNGram.checkLocal c2626M c2626S 1) c2626tr.values = true := by
  decide +kernel
theorem c2626t_closed : every (GhostNGram.checkLocal c2626M c2626S 1) c2626t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c2626tl c2626tr (by decide +kernel) c2626tl_closed c2626tr_closed
noncomputable def c2626 : VerifiedNonhalting4 := ⟨c2626M,
  GhostNGram.check_neverHalts c2626M c2626S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2626t_closed)⟩
noncomputable def c2627M : Machine 4 := unpackMachine4 11906039217
noncomputable def c2627t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03c00f303c3f200c00f133f4003
noncomputable def c2627S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2627t⟩
theorem c2627t_closed : every (GhostNGram.checkLocal c2627M c2627S 1) c2627t.values = true := by
  decide +kernel
noncomputable def c2627 : VerifiedNonhalting4 := ⟨c2627M,
  GhostNGram.check_neverHalts c2627M c2627S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2627t_closed)⟩
noncomputable def c2628M : Machine 4 := unpackMachine4 11970039217
noncomputable def c2628t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x303fc0f000fc03003ccfd03c80f100c003130f43f2
noncomputable def c2628S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2628t⟩
theorem c2628t_closed : every (GhostNGram.checkLocal c2628M c2628S 1) c2628t.values = true := by
  decide +kernel
noncomputable def c2628 : VerifiedNonhalting4 := ⟨c2628M,
  GhostNGram.check_neverHalts c2628M c2628S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2628t_closed)⟩
noncomputable def c2629M : Machine 4 := unpackMachine4 12053239217
noncomputable def c2629t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf03ff0f003c0ce000cc0f00c80f133f4c3100c03303cc43f2
noncomputable def c2629S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2629t⟩
theorem c2629t_closed : every (GhostNGram.checkLocal c2629M c2629S 1) c2629t.values = true := by
  decide +kernel
noncomputable def c2629 : VerifiedNonhalting4 := ⟨c2629M,
  GhostNGram.check_neverHalts c2629M c2629S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2629t_closed)⟩
noncomputable def c2630M : Machine 4 := unpackMachine4 12085239217
noncomputable def c2630tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x320fc4cfd3ff4f3100c03f030c40f1
noncomputable def c2630tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcf3c3ff0ff33cc0f03f8003003fc0f
noncomputable def c2630t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c2630tl c2630tr
noncomputable def c2630S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2630t⟩
theorem c2630tl_closed : every (GhostNGram.checkLocal c2630M c2630S 1) c2630tl.values = true := by
  decide +kernel
theorem c2630tr_closed : every (GhostNGram.checkLocal c2630M c2630S 1) c2630tr.values = true := by
  decide +kernel
theorem c2630t_closed : every (GhostNGram.checkLocal c2630M c2630S 1) c2630t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c2630tl c2630tr (by decide +kernel) c2630tl_closed c2630tr_closed
noncomputable def c2630 : VerifiedNonhalting4 := ⟨c2630M,
  GhostNGram.check_neverHalts c2630M c2630S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2630t_closed)⟩
noncomputable def c2631M : Machine 4 := unpackMachine4 12226039217
noncomputable def c2631t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf03c033003cc0f03f4cfd00c0c3003c43f2
noncomputable def c2631S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2631t⟩
theorem c2631t_closed : every (GhostNGram.checkLocal c2631M c2631S 1) c2631t.values = true := by
  decide +kernel
noncomputable def c2631 : VerifiedNonhalting4 := ⟨c2631M,
  GhostNGram.check_neverHalts c2631M c2631S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2631t_closed)⟩
noncomputable def c2632M : Machine 4 := unpackMachine4 12309239217
noncomputable def c2632t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c0ffc3c00f0338033303c0f133f4c3100c03303cc43f2
noncomputable def c2632S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2632t⟩
theorem c2632t_closed : every (GhostNGram.checkLocal c2632M c2632S 1) c2632t.values = true := by
  decide +kernel
noncomputable def c2632 : VerifiedNonhalting4 := ⟨c2632M,
  GhostNGram.check_neverHalts c2632M c2632S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2632t_closed)⟩
noncomputable def c2633M : Machine 4 := unpackMachine4 12341239217
noncomputable def c2633tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f20fc4cfd3ff4f3100c03f030c40f1
noncomputable def c2633tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3ff0ff33fc0f00cc00f303cf0f
noncomputable def c2633t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c2633tl c2633tr
noncomputable def c2633S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2633t⟩
theorem c2633tl_closed : every (GhostNGram.checkLocal c2633M c2633S 1) c2633tl.values = true := by
  decide +kernel
theorem c2633tr_closed : every (GhostNGram.checkLocal c2633M c2633S 1) c2633tr.values = true := by
  decide +kernel
theorem c2633t_closed : every (GhostNGram.checkLocal c2633M c2633S 1) c2633t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c2633tl c2633tr (by decide +kernel) c2633tl_closed c2633tr_closed
noncomputable def c2633 : VerifiedNonhalting4 := ⟨c2633M,
  GhostNGram.check_neverHalts c2633M c2633S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2633t_closed)⟩
noncomputable def c2634M : Machine 4 := unpackMachine4 12546039217
noncomputable def c2634t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fcffc3fccff03c00f303cf0f0fc8cfd3ff40f100c00f00fc4033
noncomputable def c2634S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2634t⟩
theorem c2634t_closed : every (GhostNGram.checkLocal c2634M c2634S 1) c2634t.values = true := by
  decide +kernel
noncomputable def c2634 : VerifiedNonhalting4 := ⟨c2634M,
  GhostNGram.check_neverHalts c2634M c2634S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2634t_closed)⟩
noncomputable def c2635M : Machine 4 := unpackMachine4 12610039217
noncomputable def c2635t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03c00f303c3f200c00f133f4033
noncomputable def c2635S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2635t⟩
theorem c2635t_closed : every (GhostNGram.checkLocal c2635M c2635S 1) c2635t.values = true := by
  decide +kernel
noncomputable def c2635 : VerifiedNonhalting4 := ⟨c2635M,
  GhostNGram.check_neverHalts c2635M c2635S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2635t_closed)⟩
noncomputable def c2636M : Machine 4 := unpackMachine4 14082039217
noncomputable def c2636t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3c3ff3f43f203c4030f0c0cfd
noncomputable def c2636S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2636t⟩
theorem c2636t_closed : every (GhostNGram.checkLocal c2636M c2636S 1) c2636t.values = true := by
  decide +kernel
noncomputable def c2636 : VerifiedNonhalting4 := ⟨c2636M,
  GhostNGram.check_neverHalts c2636M c2636S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2636t_closed)⟩
noncomputable def c2637M : Machine 4 := unpackMachine4 15365239237
noncomputable def c2637t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf33bc3fffcb3f23fc8ccef3f70f133f7c3100c300c03c43f2
noncomputable def c2637S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2637t⟩
theorem c2637t_closed : every (GhostNGram.checkLocal c2637M c2637S 1) c2637t.values = true := by
  decide +kernel
noncomputable def c2637 : VerifiedNonhalting4 := ⟨c2637M,
  GhostNGram.check_neverHalts c2637M c2637S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2637t_closed)⟩
noncomputable def c2638M : Machine 4 := unpackMachine4 15365239277
noncomputable def c2638tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfd03c70f133f4c3100c000cc033c31
noncomputable def c2638tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3fc338ccef33bff20fcb3f23fc80ce
noncomputable def c2638t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c2638tl c2638tr
noncomputable def c2638S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2638t⟩
theorem c2638tl_closed : every (GhostNGram.checkLocal c2638M c2638S 1) c2638tl.values = true := by
  decide +kernel
theorem c2638tr_closed : every (GhostNGram.checkLocal c2638M c2638S 1) c2638tr.values = true := by
  decide +kernel
theorem c2638t_closed : every (GhostNGram.checkLocal c2638M c2638S 1) c2638t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c2638tl c2638tr (by decide +kernel) c2638tl_closed c2638tr_closed
noncomputable def c2638 : VerifiedNonhalting4 := ⟨c2638M,
  GhostNGram.check_neverHalts c2638M c2638S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2638t_closed)⟩
noncomputable def c2639M : Machine 4 := unpackMachine4 15365239337
noncomputable def c2639t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30ffc3f333bcfd0fcbcce03f7c3103c7c3000c0c30c030cfd
noncomputable def c2639S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2639t⟩
theorem c2639t_closed : every (GhostNGram.checkLocal c2639M c2639S 1) c2639t.values = true := by
  decide +kernel
noncomputable def c2639 : VerifiedNonhalting4 := ⟨c2639M,
  GhostNGram.check_neverHalts c2639M c2639S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2639t_closed)⟩
noncomputable def c2640M : Machine 4 := unpackMachine4 15365239377
noncomputable def c2640t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ccef0ffc320fc8cce03c4cfd00c300cf0c4c32
noncomputable def c2640S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2640t⟩
theorem c2640t_closed : every (GhostNGram.checkLocal c2640M c2640S 1) c2640t.values = true := by
  decide +kernel
noncomputable def c2640 : VerifiedNonhalting4 := ⟨c2640M,
  GhostNGram.check_neverHalts c2640M c2640S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2640t_closed)⟩
noncomputable def c2641M : Machine 4 := unpackMachine4 15365239437
noncomputable def c2641tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfdc3c40fdc3f7c3100c0c30c0f00f1
noncomputable def c2641tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0ffcce30ffff20fcb3f23fc8cce
noncomputable def c2641t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c2641tl c2641tr
noncomputable def c2641S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2641t⟩
theorem c2641tl_closed : every (GhostNGram.checkLocal c2641M c2641S 1) c2641tl.values = true := by
  decide +kernel
theorem c2641tr_closed : every (GhostNGram.checkLocal c2641M c2641S 1) c2641tr.values = true := by
  decide +kernel
theorem c2641t_closed : every (GhostNGram.checkLocal c2641M c2641S 1) c2641t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c2641tl c2641tr (by decide +kernel) c2641tl_closed c2641tr_closed
noncomputable def c2641 : VerifiedNonhalting4 := ⟨c2641M,
  GhostNGram.check_neverHalts c2641M c2641S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2641t_closed)⟩
noncomputable def c2642M : Machine 4 := unpackMachine4 15365239457
noncomputable def c2642tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfd03c70f133f4c3100c003cc0f3c31
noncomputable def c2642tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0fcccef3380cecfc8ff2ffcb0ce
noncomputable def c2642t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c2642tl c2642tr
noncomputable def c2642S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2642t⟩
theorem c2642tl_closed : every (GhostNGram.checkLocal c2642M c2642S 1) c2642tl.values = true := by
  decide +kernel
theorem c2642tr_closed : every (GhostNGram.checkLocal c2642M c2642S 1) c2642tr.values = true := by
  decide +kernel
theorem c2642t_closed : every (GhostNGram.checkLocal c2642M c2642S 1) c2642t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c2642tl c2642tr (by decide +kernel) c2642tl_closed c2642tr_closed
noncomputable def c2642 : VerifiedNonhalting4 := ⟨c2642M,
  GhostNGram.check_neverHalts c2642M c2642S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2642t_closed)⟩
noncomputable def c2643M : Machine 4 := unpackMachine4 15365239477
noncomputable def c2643t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c3f333bcce3fc83f2cfcbff2f3f70f133f7c3100c303c03c4c32
noncomputable def c2643S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2643t⟩
theorem c2643t_closed : every (GhostNGram.checkLocal c2643M c2643S 1) c2643t.values = true := by
  decide +kernel
noncomputable def c2643 : VerifiedNonhalting4 := ⟨c2643M,
  GhostNGram.check_neverHalts c2643M c2643S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2643t_closed)⟩
noncomputable def c2644M : Machine 4 := unpackMachine4 15365239557
noncomputable def c2644tll : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 13 0x38bbe58c00e96f9632b7af96f74a6096f95b2b7802ef741ecbe5bdd2780bbe56ca602ef95b2980000b140000000c00d40000b141d400bbd927825be56c
noncomputable def c2644tlr : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 12 0xa6b96f6de6ba402dd819eb2ef6de69acbbdb799eb96f6de473402d9410072ef8d4401c00cd15a53000140400000c501000be55ce401ef9675d
noncomputable def c2644tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 56438555905) c2644tll c2644tlr
noncomputable def c2644trl : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 12 0x72d950daba401604e0009571c08002f8ce1e1cd005409a7aef969bda6bbe5a6f67ac02e9bdae9be5760401e5be3b1a6b00ba6f4000314702
noncomputable def c2644trr : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 12 0x1e796fae5eba65beb97ae90004cbc79cbbeb97ae92efae5c79ef6e0aeae9bdb82ba7ae575ea69eb2dd7a9a9acb75ea6a6b95d7a9873400090f
noncomputable def c2644tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 509045918) c2644trl c2644trr
noncomputable def c2644t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 32731913601) c2644tl c2644tr
noncomputable def c2644S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 2 6 0x96f2efbe500b003000), (unpackWindows 7 2 6 0xa6b9ebae91e71cd007000), c2644t⟩
theorem c2644tll_closed : every (GhostNGram.checkLocal c2644M c2644S 1) c2644tll.values = true := by
  decide +kernel
theorem c2644tlr_closed : every (GhostNGram.checkLocal c2644M c2644S 1) c2644tlr.values = true := by
  decide +kernel
theorem c2644tl_closed : every (GhostNGram.checkLocal c2644M c2644S 1) c2644tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 56438555905) c2644tll c2644tlr (by decide +kernel) c2644tll_closed c2644tlr_closed
theorem c2644trl_closed : every (GhostNGram.checkLocal c2644M c2644S 1) c2644trl.values = true := by
  decide +kernel
theorem c2644trr_closed : every (GhostNGram.checkLocal c2644M c2644S 1) c2644trr.values = true := by
  decide +kernel
theorem c2644tr_closed : every (GhostNGram.checkLocal c2644M c2644S 1) c2644tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 509045918) c2644trl c2644trr (by decide +kernel) c2644trl_closed c2644trr_closed
theorem c2644t_closed : every (GhostNGram.checkLocal c2644M c2644S 1) c2644t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 32731913601) c2644tl c2644tr (by decide +kernel) c2644tl_closed c2644tr_closed
noncomputable def c2644 : VerifiedNonhalting4 := ⟨c2644M,
  GhostNGram.check_neverHalts c2644M c2644S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2644t_closed)⟩
noncomputable def c2645M : Machine 4 := unpackMachine4 15432439217
noncomputable def c2645tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33f7cfdc0f40fdc3f70f133c7c3100c303003c7cf1
noncomputable def c2645tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30ffc3f3f3bfce300fcce0f3bff2cfc8ff2333b3ce
noncomputable def c2645t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c2645tl c2645tr
noncomputable def c2645S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2645t⟩
theorem c2645tl_closed : every (GhostNGram.checkLocal c2645M c2645S 1) c2645tl.values = true := by
  decide +kernel
theorem c2645tr_closed : every (GhostNGram.checkLocal c2645M c2645S 1) c2645tr.values = true := by
  decide +kernel
theorem c2645t_closed : every (GhostNGram.checkLocal c2645M c2645S 1) c2645t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c2645tl c2645tr (by decide +kernel) c2645tl_closed c2645tr_closed
noncomputable def c2645 : VerifiedNonhalting4 := ⟨c2645M,
  GhostNGram.check_neverHalts c2645M c2645S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2645t_closed)⟩
noncomputable def c2646M : Machine 4 := unpackMachine4 16072439217
noncomputable def c2646t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0ffcce30cfff2cfc8ff2333bcfdc0f4cfd03c4030f0c3c31c3c43f2
noncomputable def c2646S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2646t⟩
theorem c2646t_closed : every (GhostNGram.checkLocal c2646M c2646S 1) c2646t.values = true := by
  decide +kernel
noncomputable def c2646 : VerifiedNonhalting4 := ⟨c2646M,
  GhostNGram.check_neverHalts c2646M c2646S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2646t_closed)⟩
noncomputable def c2647M : Machine 4 := unpackMachine4 15371639217
noncomputable def c2647tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f233f7cfd00c80f100c0c31f0c70f1
noncomputable def c2647tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3fc338ccef33b00e3fcbff200380ce
noncomputable def c2647t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c2647tl c2647tr
noncomputable def c2647S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2647t⟩
theorem c2647tl_closed : every (GhostNGram.checkLocal c2647M c2647S 1) c2647tl.values = true := by
  decide +kernel
theorem c2647tr_closed : every (GhostNGram.checkLocal c2647M c2647S 1) c2647tr.values = true := by
  decide +kernel
theorem c2647t_closed : every (GhostNGram.checkLocal c2647M c2647S 1) c2647t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c2647tl c2647tr (by decide +kernel) c2647tl_closed c2647tr_closed
noncomputable def c2647 : VerifiedNonhalting4 := ⟨c2647M,
  GhostNGram.check_neverHalts c2647M c2647S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2647t_closed)⟩
noncomputable def c2648M : Machine 4 := unpackMachine4 15374839217
noncomputable def c2648tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f233f7cfd0fc80f100c0c31f0c70f1
noncomputable def c2648tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0fc03fc0fccceffc80cec33bcce
noncomputable def c2648t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c2648tl c2648tr
noncomputable def c2648S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2648t⟩
theorem c2648tl_closed : every (GhostNGram.checkLocal c2648M c2648S 1) c2648tl.values = true := by
  decide +kernel
theorem c2648tr_closed : every (GhostNGram.checkLocal c2648M c2648S 1) c2648tr.values = true := by
  decide +kernel
theorem c2648t_closed : every (GhostNGram.checkLocal c2648M c2648S 1) c2648t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c2648tl c2648tr (by decide +kernel) c2648tl_closed c2648tr_closed
noncomputable def c2648 : VerifiedNonhalting4 := ⟨c2648M,
  GhostNGram.check_neverHalts c2648M c2648S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2648t_closed)⟩
noncomputable def c2649M : Machine 4 := unpackMachine4 15381239237
noncomputable def c2649tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf1033c4330c0fc33f031333c0c3f0000c00f30303c0cff0
noncomputable def c2649tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf03f3fcfcf0ce03f38ffce0c3f43cfdfcfc43ff1fffc403f2
noncomputable def c2649t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13297) c2649tl c2649tr
noncomputable def c2649S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0xf0c0), c2649t⟩
theorem c2649tl_closed : every (GhostNGram.checkLocal c2649M c2649S 2) c2649tl.values = true := by
  decide +kernel
theorem c2649tr_closed : every (GhostNGram.checkLocal c2649M c2649S 2) c2649tr.values = true := by
  decide +kernel
theorem c2649t_closed : every (GhostNGram.checkLocal c2649M c2649S 2) c2649t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13297) c2649tl c2649tr (by decide +kernel) c2649tl_closed c2649tr_closed
noncomputable def c2649 : VerifiedNonhalting4 := ⟨c2649M,
  GhostNGram.check_neverHalts c2649M c2649S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2649t_closed)⟩
noncomputable def c2650M : Machine 4 := unpackMachine4 15381239257
noncomputable def c2650t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c3f333bcce3fcbcfd0fcbff2c3c7c3103c4f0c00c030cfc30cfd
noncomputable def c2650S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2650t⟩
theorem c2650t_closed : every (GhostNGram.checkLocal c2650M c2650S 1) c2650t.values = true := by
  decide +kernel
noncomputable def c2650 : VerifiedNonhalting4 := ⟨c2650M,
  GhostNGram.check_neverHalts c2650M c2650S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2650t_closed)⟩
noncomputable def c2651M : Machine 4 := unpackMachine4 15381239337
noncomputable def c2651tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xff3c7f3f1ffcc400f1fc3c7f031ff0c4330c000c00c0c0fc33f331
noncomputable def c2651tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf33f3fcfcffce3c0fcfc3f3c338fcce0c3f43cfd00fc8f3ce
noncomputable def c2651t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 262129) c2651tl c2651tr
noncomputable def c2651S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c2651t⟩
theorem c2651tl_closed : every (GhostNGram.checkLocal c2651M c2651S 2) c2651tl.values = true := by
  decide +kernel
theorem c2651tr_closed : every (GhostNGram.checkLocal c2651M c2651S 2) c2651tr.values = true := by
  decide +kernel
theorem c2651t_closed : every (GhostNGram.checkLocal c2651M c2651S 2) c2651t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 262129) c2651tl c2651tr (by decide +kernel) c2651tl_closed c2651tr_closed
noncomputable def c2651 : VerifiedNonhalting4 := ⟨c2651M,
  GhostNGram.check_neverHalts c2651M c2651S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2651t_closed)⟩
noncomputable def c2652M : Machine 4 := unpackMachine4 15381239377
noncomputable def c2652tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfcfc7fff1003c7f0f1ff3c7fc31fccc43f0c000c0330cfc0c7ff31
noncomputable def c2652tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf33f3fcfcffce3c0fcfc3f3c338fcce0f3f403f203038f3ce
noncomputable def c2652t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12541) c2652tl c2652tr
noncomputable def c2652S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c2652t⟩
theorem c2652tl_closed : every (GhostNGram.checkLocal c2652M c2652S 2) c2652tl.values = true := by
  decide +kernel
theorem c2652tr_closed : every (GhostNGram.checkLocal c2652M c2652S 2) c2652tr.values = true := by
  decide +kernel
theorem c2652t_closed : every (GhostNGram.checkLocal c2652M c2652S 2) c2652t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12541) c2652tl c2652tr (by decide +kernel) c2652tl_closed c2652tr_closed
noncomputable def c2652 : VerifiedNonhalting4 := ⟨c2652M,
  GhostNGram.check_neverHalts c2652M c2652S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2652t_closed)⟩
noncomputable def c2653M : Machine 4 := unpackMachine4 15381239397
noncomputable def c2653tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xff3c7f3f1003c7f0f1033c7f0310ccc4330c000c003300fc303f31
noncomputable def c2653tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf33f3fcfcffce3c0fc0c3f3c3380cce0c3f43cfd00fc8f3ce
noncomputable def c2653t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 262129) c2653tl c2653tr
noncomputable def c2653S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0xf0c0), c2653t⟩
theorem c2653tl_closed : every (GhostNGram.checkLocal c2653M c2653S 2) c2653tl.values = true := by
  decide +kernel
theorem c2653tr_closed : every (GhostNGram.checkLocal c2653M c2653S 2) c2653tr.values = true := by
  decide +kernel
theorem c2653t_closed : every (GhostNGram.checkLocal c2653M c2653S 2) c2653t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 262129) c2653tl c2653tr (by decide +kernel) c2653tl_closed c2653tr_closed
noncomputable def c2653 : VerifiedNonhalting4 := ⟨c2653M,
  GhostNGram.check_neverHalts c2653M c2653S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2653t_closed)⟩
noncomputable def c2654M : Machine 4 := unpackMachine4 15381239457
noncomputable def c2654tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf3f1fcfc4fcf13c3c40cf10cfc43f3cfc0c4333c000c00f3003cf000f1
noncomputable def c2654tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c0fcff3f03f383fce3ff3803f23c33830fd3ffc7fff10f3f433ce
noncomputable def c2654t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16369) c2654tl c2654tr
noncomputable def c2654S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0xf0c0), c2654t⟩
theorem c2654tl_closed : every (GhostNGram.checkLocal c2654M c2654S 2) c2654tl.values = true := by
  decide +kernel
theorem c2654tr_closed : every (GhostNGram.checkLocal c2654M c2654S 2) c2654tr.values = true := by
  decide +kernel
theorem c2654t_closed : every (GhostNGram.checkLocal c2654M c2654S 2) c2654t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16369) c2654tl c2654tr (by decide +kernel) c2654tl_closed c2654tr_closed
noncomputable def c2654 : VerifiedNonhalting4 := ⟨c2654M,
  GhostNGram.check_neverHalts c2654M c2654S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2654t_closed)⟩
noncomputable def c2655M : Machine 4 := unpackMachine4 15381239537
noncomputable def c2655tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x3bd378de2b0077c6f1ba401df5c46e9000046f199c000000006000005e33180000188cc600000171199c
noncomputable def c2655tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x3bd35ae22b12b696b88ac6ada5ae22b1ab6e2378ac6adb78de2b0ef4e2378ac4adb88de2b0ef496b88ac
noncomputable def c2655tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1286038845612) c2655tlll c2655tllr
noncomputable def c2655tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xe02e22f0003de378bc000f88de2f1e95d711bb46adb5ae22b1e95c6f1bb45b571bc6ed16d5d711bb4
noncomputable def c2655tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x4adb1bc5774ef497115cd3bd35c45734003c6637950000000ca040004663281000e000de54ef4c6f15cd
noncomputable def c2655tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1027705143937) c2655tlrl c2655tlrr
noncomputable def c2655tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1286030985388) c2655tll c2655tlr
noncomputable def c2655trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x6ada02d6b85ab68005ae14ada02d6b85ab6d7115dd4ada5c45775ab697115dd4adb5c457752b68005ae1
noncomputable def c2655trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x5b5602d70d80778005c267a5602d70d800000653826ada5ad6b852b6d6b5ae16adb5ad6b840004c65382
noncomputable def c2655trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1285963864801) c2655trll c2655trlr
noncomputable def c2655trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x5b575ae1b1d6d596b86c77a575ae1b1d6d580b86c75b5788ddb1de9580b86c77a565ae1b1d6d5de376c701df88cd23de95de376c701de000123d6d596b5c367a575ad70d96d5d6b5c3601df78cd23de95e2376c7
noncomputable def c2655tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2101739215926) c2655trl c2655trr
noncomputable def c2655t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1835770254813) c2655tl c2655tr
noncomputable def c2655S : GhostNGram.Certificate 4 := ⟨(unpackWindows 17 3 5 0x56b82d7002e311bde37ad6a5ad405ae233bc675c44b88c6f1000b198c0018000), (unpackWindows 8 3 5 0x1ded5b52b6adab7a5677a40038000), c2655t⟩
theorem c2655tlll_closed : every (GhostNGram.checkLocal c2655M c2655S 2) c2655tlll.values = true := by
  decide +kernel
theorem c2655tllr_closed : every (GhostNGram.checkLocal c2655M c2655S 2) c2655tllr.values = true := by
  decide +kernel
theorem c2655tll_closed : every (GhostNGram.checkLocal c2655M c2655S 2) c2655tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1286038845612) c2655tlll c2655tllr (by decide +kernel) c2655tlll_closed c2655tllr_closed
theorem c2655tlrl_closed : every (GhostNGram.checkLocal c2655M c2655S 2) c2655tlrl.values = true := by
  decide +kernel
theorem c2655tlrr_closed : every (GhostNGram.checkLocal c2655M c2655S 2) c2655tlrr.values = true := by
  decide +kernel
theorem c2655tlr_closed : every (GhostNGram.checkLocal c2655M c2655S 2) c2655tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1027705143937) c2655tlrl c2655tlrr (by decide +kernel) c2655tlrl_closed c2655tlrr_closed
theorem c2655tl_closed : every (GhostNGram.checkLocal c2655M c2655S 2) c2655tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1286030985388) c2655tll c2655tlr (by decide +kernel) c2655tll_closed c2655tlr_closed
theorem c2655trll_closed : every (GhostNGram.checkLocal c2655M c2655S 2) c2655trll.values = true := by
  decide +kernel
theorem c2655trlr_closed : every (GhostNGram.checkLocal c2655M c2655S 2) c2655trlr.values = true := by
  decide +kernel
theorem c2655trl_closed : every (GhostNGram.checkLocal c2655M c2655S 2) c2655trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1285963864801) c2655trll c2655trlr (by decide +kernel) c2655trll_closed c2655trlr_closed
theorem c2655trr_closed : every (GhostNGram.checkLocal c2655M c2655S 2) c2655trr.values = true := by
  decide +kernel
theorem c2655tr_closed : every (GhostNGram.checkLocal c2655M c2655S 2) c2655tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2101739215926) c2655trl c2655trr (by decide +kernel) c2655trl_closed c2655trr_closed
theorem c2655t_closed : every (GhostNGram.checkLocal c2655M c2655S 2) c2655t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1835770254813) c2655tl c2655tr (by decide +kernel) c2655tl_closed c2655tr_closed
noncomputable def c2655 : VerifiedNonhalting4 := ⟨c2655M,
  GhostNGram.check_neverHalts c2655M c2655S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2655t_closed)⟩
noncomputable def c2656M : Machine 4 := unpackMachine4 15381239557
noncomputable def c2656tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xfcfc4fff1ff3c40cf13f3c4f3f13c3c7f031003c40f3c000c0333c0fcf3f0f1
noncomputable def c2656tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xfcfcff3f0ccfcffce3c0fcf33f3cf38f0ce0cf383cfd0c3f40cfd00fc83fce
noncomputable def c2656t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 262129) c2656tl c2656tr
noncomputable def c2656S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0xf0c0), c2656t⟩
theorem c2656tl_closed : every (GhostNGram.checkLocal c2656M c2656S 2) c2656tl.values = true := by
  decide +kernel
theorem c2656tr_closed : every (GhostNGram.checkLocal c2656M c2656S 2) c2656tr.values = true := by
  decide +kernel
theorem c2656t_closed : every (GhostNGram.checkLocal c2656M c2656S 2) c2656t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 262129) c2656tl c2656tr (by decide +kernel) c2656tl_closed c2656tr_closed
noncomputable def c2656 : VerifiedNonhalting4 := ⟨c2656M,
  GhostNGram.check_neverHalts c2656M c2656S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2656t_closed)⟩
noncomputable def c2657M : Machine 4 := unpackMachine4 15381239577
noncomputable def c2657tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfcfc7f0f1033c7fcf10fcf3f031000c003300ccf000f1
noncomputable def c2657tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3fcfcffce3c0fcf33f3c3380cce0c3f43cfd00fc8f3ce
noncomputable def c2657t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 262129) c2657tl c2657tr
noncomputable def c2657S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0xf0c0), c2657t⟩
theorem c2657tl_closed : every (GhostNGram.checkLocal c2657M c2657S 2) c2657tl.values = true := by
  decide +kernel
theorem c2657tr_closed : every (GhostNGram.checkLocal c2657M c2657S 2) c2657tr.values = true := by
  decide +kernel
theorem c2657t_closed : every (GhostNGram.checkLocal c2657M c2657S 2) c2657t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 262129) c2657tl c2657tr (by decide +kernel) c2657tl_closed c2657tr_closed
noncomputable def c2657 : VerifiedNonhalting4 := ⟨c2657M,
  GhostNGram.check_neverHalts c2657M c2657S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2657t_closed)⟩
noncomputable def c2658M : Machine 4 := unpackMachine4 15387639217
noncomputable def c2658tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30f1fccc7ff31003c43c31000c03031fc0c7fc31
noncomputable def c2658tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf3f7fff10c3f7f3f10f3c7fcf10cfc43ff1
noncomputable def c2658tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258289) c2658tll c2658tlr
noncomputable def c2658trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c3383f0e003380c0e00cc80f3200fc8330e
noncomputable def c2658trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3fcfcfc3f3ccfcffce00f38f3ce03f38f03f
noncomputable def c2658tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64718) c2658trl c2658trr
noncomputable def c2658t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50) c2658tl c2658tr
noncomputable def c2658S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c2658t⟩
theorem c2658tll_closed : every (GhostNGram.checkLocal c2658M c2658S 2) c2658tll.values = true := by
  decide +kernel
theorem c2658tlr_closed : every (GhostNGram.checkLocal c2658M c2658S 2) c2658tlr.values = true := by
  decide +kernel
theorem c2658tl_closed : every (GhostNGram.checkLocal c2658M c2658S 2) c2658tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258289) c2658tll c2658tlr (by decide +kernel) c2658tll_closed c2658tlr_closed
theorem c2658trl_closed : every (GhostNGram.checkLocal c2658M c2658S 2) c2658trl.values = true := by
  decide +kernel
theorem c2658trr_closed : every (GhostNGram.checkLocal c2658M c2658S 2) c2658trr.values = true := by
  decide +kernel
theorem c2658tr_closed : every (GhostNGram.checkLocal c2658M c2658S 2) c2658tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64718) c2658trl c2658trr (by decide +kernel) c2658trl_closed c2658trr_closed
theorem c2658t_closed : every (GhostNGram.checkLocal c2658M c2658S 2) c2658t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50) c2658tl c2658tr (by decide +kernel) c2658tl_closed c2658tr_closed
noncomputable def c2658 : VerifiedNonhalting4 := ⟨c2658M,
  GhostNGram.check_neverHalts c2658M c2658S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2658t_closed)⟩
noncomputable def c2659M : Machine 4 := unpackMachine4 15454839217
noncomputable def c2659tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xffd33f7cfdffc43f13fc7c3d33c7c3103c40f000c30300fc3cf1
noncomputable def c2659tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3fffff3cffc3f0cfff3ff00cfceff3bcce0fc8cce0f38303
noncomputable def c2659t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c2659tl c2659tr
noncomputable def c2659S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2659t⟩
theorem c2659tl_closed : every (GhostNGram.checkLocal c2659M c2659S 1) c2659tl.values = true := by
  decide +kernel
theorem c2659tr_closed : every (GhostNGram.checkLocal c2659M c2659S 1) c2659tr.values = true := by
  decide +kernel
theorem c2659t_closed : every (GhostNGram.checkLocal c2659M c2659S 1) c2659t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c2659tl c2659tr (by decide +kernel) c2659tl_closed c2659tr_closed
noncomputable def c2659 : VerifiedNonhalting4 := ⟨c2659M,
  GhostNGram.check_neverHalts c2659M c2659S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2659t_closed)⟩
noncomputable def c2660M : Machine 4 := unpackMachine4 15774839217
noncomputable def c2660tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x30fd3ffc7fff1fcfc433f13cfc43ff13c3c7ff31003c7f031000c00c30ff0c4fcf1
noncomputable def c2660tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xfcfcff3f0ccfcf03f3f0fc0f3f3ff380fce0ff38fcce00fc8f0ce0cf380f03
noncomputable def c2660t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15613) c2660tl c2660tr
noncomputable def c2660S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 3 3 2 0xf0c0), c2660t⟩
theorem c2660tl_closed : every (GhostNGram.checkLocal c2660M c2660S 2) c2660tl.values = true := by
  decide +kernel
theorem c2660tr_closed : every (GhostNGram.checkLocal c2660M c2660S 2) c2660tr.values = true := by
  decide +kernel
theorem c2660t_closed : every (GhostNGram.checkLocal c2660M c2660S 2) c2660t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15613) c2660tl c2660tr (by decide +kernel) c2660tl_closed c2660tr_closed
noncomputable def c2660 : VerifiedNonhalting4 := ⟨c2660M,
  GhostNGram.check_neverHalts c2660M c2660S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2660t_closed)⟩
noncomputable def c2661M : Machine 4 := unpackMachine4 16094839217
noncomputable def c2661tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfff43fd3ff4cfdffc7c3df3f7cf103c4cf13fc0030f0c0cf0f0c4ff1
noncomputable def c2661tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ffff3fcffffcfc33f3cfccff0ccffcef0cc3ce333bcce3f3bc3f
noncomputable def c2661t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c2661tl c2661tr
noncomputable def c2661S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2661t⟩
theorem c2661tl_closed : every (GhostNGram.checkLocal c2661M c2661S 1) c2661tl.values = true := by
  decide +kernel
theorem c2661tr_closed : every (GhostNGram.checkLocal c2661M c2661S 1) c2661tr.values = true := by
  decide +kernel
theorem c2661t_closed : every (GhostNGram.checkLocal c2661M c2661S 1) c2661t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c2661tl c2661tr (by decide +kernel) c2661tl_closed c2661tr_closed
noncomputable def c2661 : VerifiedNonhalting4 := ⟨c2661M,
  GhostNGram.check_neverHalts c2661M c2661S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2661t_closed)⟩
noncomputable def c2662M : Machine 4 := unpackMachine4 15397239237
noncomputable def c2662tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3c4cfd03c70f133c4cccf33300c00c3030f033c31
noncomputable def c2662tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffef0fc3fecff8ffeffc8cfe0fcb3f23fcbcfe
noncomputable def c2662t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c2662tl c2662tr
noncomputable def c2662S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2662t⟩
theorem c2662tl_closed : every (GhostNGram.checkLocal c2662M c2662S 1) c2662tl.values = true := by
  decide +kernel
theorem c2662tr_closed : every (GhostNGram.checkLocal c2662M c2662S 1) c2662tr.values = true := by
  decide +kernel
theorem c2662t_closed : every (GhostNGram.checkLocal c2662M c2662S 1) c2662t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c2662tl c2662tr (by decide +kernel) c2662tl_closed c2662tr_closed
noncomputable def c2662 : VerifiedNonhalting4 := ⟨c2662M,
  GhostNGram.check_neverHalts c2662M c2662S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2662t_closed)⟩
noncomputable def c2663M : Machine 4 := unpackMachine4 15397239277
noncomputable def c2663tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfd03c70f133f4c3100c0c0cf033c31
noncomputable def c2663tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3fc3f8cfef3fbff20fcb3f23fc80fe
noncomputable def c2663t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c2663tl c2663tr
noncomputable def c2663S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2663t⟩
theorem c2663tl_closed : every (GhostNGram.checkLocal c2663M c2663S 1) c2663tl.values = true := by
  decide +kernel
theorem c2663tr_closed : every (GhostNGram.checkLocal c2663M c2663S 1) c2663tr.values = true := by
  decide +kernel
theorem c2663t_closed : every (GhostNGram.checkLocal c2663M c2663S 1) c2663t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c2663tl c2663tr (by decide +kernel) c2663tl_closed c2663tr_closed
noncomputable def c2663 : VerifiedNonhalting4 := ⟨c2663M,
  GhostNGram.check_neverHalts c2663M c2663S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2663t_closed)⟩
noncomputable def c2664M : Machine 4 := unpackMachine4 15397239337
noncomputable def c2664t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfef0fccfd0fc8cfef033c3100c000c30300f1
noncomputable def c2664S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2664t⟩
theorem c2664t_closed : every (GhostNGram.checkLocal c2664M c2664S 1) c2664t.values = true := by
  decide +kernel
noncomputable def c2664 : VerifiedNonhalting4 := ⟨c2664M,
  GhostNGram.check_neverHalts c2664M c2664S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2664t_closed)⟩
noncomputable def c2665M : Machine 4 := unpackMachine4 15397239377
noncomputable def c2665t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cfef0ffc3e0fc8c3e33f80f133f7c0c00c3c30f0c7cfd
noncomputable def c2665S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2665t⟩
theorem c2665t_closed : every (GhostNGram.checkLocal c2665M c2665S 1) c2665t.values = true := by
  decide +kernel
noncomputable def c2665 : VerifiedNonhalting4 := ⟨c2665M,
  GhostNGram.check_neverHalts c2665M c2665S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2665t_closed)⟩
noncomputable def c2666M : Machine 4 := unpackMachine4 15397239397
noncomputable def c2666t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0fccfef3f8c3f03c4cfd00c3c0cf0c43f2
noncomputable def c2666S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2666t⟩
theorem c2666t_closed : every (GhostNGram.checkLocal c2666M c2666S 1) c2666t.values = true := by
  decide +kernel
noncomputable def c2666 : VerifiedNonhalting4 := ⟨c2666M,
  GhostNGram.check_neverHalts c2666M c2666S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2666t_closed)⟩
noncomputable def c2667M : Machine 4 := unpackMachine4 15397239437
noncomputable def c2667t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfef0ffcfd0fc8cfef0c40f100c3c30f0f0cfd
noncomputable def c2667S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2667t⟩
theorem c2667t_closed : every (GhostNGram.checkLocal c2667M c2667S 1) c2667t.values = true := by
  decide +kernel
noncomputable def c2667 : VerifiedNonhalting4 := ⟨c2667M,
  GhostNGram.check_neverHalts c2667M c2667S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2667t_closed)⟩
noncomputable def c2668M : Machine 4 := unpackMachine4 15397239457
noncomputable def c2668t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3f0fc8cfef3f80f100c3c3cf0c4cfd
noncomputable def c2668S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2668t⟩
theorem c2668t_closed : every (GhostNGram.checkLocal c2668M c2668S 1) c2668t.values = true := by
  decide +kernel
noncomputable def c2668 : VerifiedNonhalting4 := ⟨c2668M,
  GhostNGram.check_neverHalts c2668M c2668S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2668t_closed)⟩
noncomputable def c2669M : Machine 4 := unpackMachine4 15397239477
noncomputable def c2669t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0fc3f233fbcfe03c4cfd00c3c3cf0c7c32
noncomputable def c2669S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2669t⟩
theorem c2669t_closed : every (GhostNGram.checkLocal c2669M c2669S 1) c2669t.values = true := by
  decide +kernel
noncomputable def c2669 : VerifiedNonhalting4 := ⟨c2669M,
  GhostNGram.check_neverHalts c2669M c2669S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2669t_closed)⟩
noncomputable def c2670M : Machine 4 := unpackMachine4 15397239537
noncomputable def c2670tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x12b6de799ac6adb79e66b1ab681f79ac01e33ccf2912b681f79ac3c5379e66b0f1d80007940000fbcea700006675180000000006000005e751806af60001e500004f33a9c
noncomputable def c2670tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x3c520000a05ab68000281000f99e67116d5800fbec01e2003efb2295cf33cb45b573ccf2d2295bef3cb44adb99e66b1ab6e6799ac5b56fbcf2d000381f79c4
noncomputable def c2670tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1036402530732) c2670tll c2670tlr
noncomputable def c2670trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x6adb3ccd79400000653824adafbcd795ab6bef35e54adb3ccd794f14cf335d54ada003d774003cea389500013a8ca0400380038953c52fbcd755ab6800f5dd
noncomputable def c2670trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x8a5799e5b3d6d5e6796cf5b5607ddb3e295de796cf5b5779e5b3c078e67548f5b560001afc078800048f01e200176996d58005db601e379d523e29581f76cf
noncomputable def c2670tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 88494978) c2670trl c2670trr
noncomputable def c2670t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 12929) c2670tl c2670tr
noncomputable def c2670S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x199e6f3c81f7cceb79d6799bef3001f3a8c0018000), (unpackWindows 8 3 5 0x1e2d5b52b6adab8a5678a40038000), c2670t⟩
theorem c2670tll_closed : every (GhostNGram.checkLocal c2670M c2670S 2) c2670tll.values = true := by
  decide +kernel
theorem c2670tlr_closed : every (GhostNGram.checkLocal c2670M c2670S 2) c2670tlr.values = true := by
  decide +kernel
theorem c2670tl_closed : every (GhostNGram.checkLocal c2670M c2670S 2) c2670tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1036402530732) c2670tll c2670tlr (by decide +kernel) c2670tll_closed c2670tlr_closed
theorem c2670trl_closed : every (GhostNGram.checkLocal c2670M c2670S 2) c2670trl.values = true := by
  decide +kernel
theorem c2670trr_closed : every (GhostNGram.checkLocal c2670M c2670S 2) c2670trr.values = true := by
  decide +kernel
theorem c2670tr_closed : every (GhostNGram.checkLocal c2670M c2670S 2) c2670tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 88494978) c2670trl c2670trr (by decide +kernel) c2670trl_closed c2670trr_closed
theorem c2670t_closed : every (GhostNGram.checkLocal c2670M c2670S 2) c2670t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 12929) c2670tl c2670tr (by decide +kernel) c2670tl_closed c2670tr_closed
noncomputable def c2670 : VerifiedNonhalting4 := ⟨c2670M,
  GhostNGram.check_neverHalts c2670M c2670S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2670t_closed)⟩
noncomputable def c2671M : Machine 4 := unpackMachine4 15397239557
noncomputable def c2671t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0fc3f233fbcfe03c4cfd00c3c3cf0c7cfd
noncomputable def c2671S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2671t⟩
theorem c2671t_closed : every (GhostNGram.checkLocal c2671M c2671S 1) c2671t.values = true := by
  decide +kernel
noncomputable def c2671 : VerifiedNonhalting4 := ⟨c2671M,
  GhostNGram.check_neverHalts c2671M c2671S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2671t_closed)⟩
noncomputable def c2672M : Machine 4 := unpackMachine4 15397239577
noncomputable def c2672t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3f0fc8cfef3f80f100c3c3cf0c4cfd
noncomputable def c2672S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2672t⟩
theorem c2672t_closed : every (GhostNGram.checkLocal c2672M c2672S 1) c2672t.values = true := by
  decide +kernel
noncomputable def c2672 : VerifiedNonhalting4 := ⟨c2672M,
  GhostNGram.check_neverHalts c2672M c2672S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2672t_closed)⟩
noncomputable def c2673M : Machine 4 := unpackMachine4 15464439217
noncomputable def c2673tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33f7cf1f0f40f100c3030f0c4cf1
noncomputable def c2673tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0ffffef00c3fe0fc8cfef3f8ffe
noncomputable def c2673t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c2673tl c2673tr
noncomputable def c2673S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2673t⟩
theorem c2673tl_closed : every (GhostNGram.checkLocal c2673M c2673S 1) c2673tl.values = true := by
  decide +kernel
theorem c2673tr_closed : every (GhostNGram.checkLocal c2673M c2673S 1) c2673tr.values = true := by
  decide +kernel
theorem c2673t_closed : every (GhostNGram.checkLocal c2673M c2673S 1) c2673t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c2673tl c2673tr (by decide +kernel) c2673tl_closed c2673tr_closed
noncomputable def c2673 : VerifiedNonhalting4 := ⟨c2673M,
  GhostNGram.check_neverHalts c2673M c2673S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2673t_closed)⟩
noncomputable def c2674M : Machine 4 := unpackMachine4 16104439217
noncomputable def c2674t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0cfc3f0fc8cfef3fbc3d33f7c3100c3c3003c7cfd
noncomputable def c2674S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2674t⟩
theorem c2674t_closed : every (GhostNGram.checkLocal c2674M c2674S 1) c2674t.values = true := by
  decide +kernel
noncomputable def c2674 : VerifiedNonhalting4 := ⟨c2674M,
  GhostNGram.check_neverHalts c2674M c2674S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2674t_closed)⟩
noncomputable def c2675M : Machine 4 := unpackMachine4 15403639217
noncomputable def c2675t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0ffc3e33fbcfe33f7c3200c3c3103c43f2
noncomputable def c2675S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2675t⟩
theorem c2675t_closed : every (GhostNGram.checkLocal c2675M c2675S 1) c2675t.values = true := by
  decide +kernel
noncomputable def c2675 : VerifiedNonhalting4 := ⟨c2675M,
  GhostNGram.check_neverHalts c2675M c2675S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2675t_closed)⟩
noncomputable def c2676M : Machine 4 := unpackMachine4 15406839217
noncomputable def c2676t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0fccfef3f8cfd00c3c3103c43f2
noncomputable def c2676S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2676t⟩
theorem c2676t_closed : every (GhostNGram.checkLocal c2676M c2676S 1) c2676t.values = true := by
  decide +kernel
noncomputable def c2676 : VerifiedNonhalting4 := ⟨c2676M,
  GhostNGram.check_neverHalts c2676M c2676S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2676t_closed)⟩
noncomputable def c2677M : Machine 4 := unpackMachine4 15413239237
noncomputable def c2677tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c4fccff33c31c3303cc00c000c03333cc
noncomputable def c2677tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3fffc8cfef3fb3f233f7cfd0fc8ff2
noncomputable def c2677t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c2677tl c2677tr
noncomputable def c2677S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2677t⟩
theorem c2677tl_closed : every (GhostNGram.checkLocal c2677M c2677S 1) c2677tl.values = true := by
  decide +kernel
theorem c2677tr_closed : every (GhostNGram.checkLocal c2677M c2677S 1) c2677tr.values = true := by
  decide +kernel
theorem c2677t_closed : every (GhostNGram.checkLocal c2677M c2677S 1) c2677t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c2677tl c2677tr (by decide +kernel) c2677tl_closed c2677tr_closed
noncomputable def c2677 : VerifiedNonhalting4 := ⟨c2677M,
  GhostNGram.check_neverHalts c2677M c2677S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2677t_closed)⟩
noncomputable def c2678M : Machine 4 := unpackMachine4 15413239257
noncomputable def c2678tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3f40f1c3c40fd3f33fcc00c03cccf33c31
noncomputable def c2678tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3f33fbcfe30fcff2f3f43f2cfcbff2
noncomputable def c2678t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c2678tl c2678tr
noncomputable def c2678S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2678t⟩
theorem c2678tl_closed : every (GhostNGram.checkLocal c2678M c2678S 1) c2678tl.values = true := by
  decide +kernel
theorem c2678tr_closed : every (GhostNGram.checkLocal c2678M c2678S 1) c2678tr.values = true := by
  decide +kernel
theorem c2678t_closed : every (GhostNGram.checkLocal c2678M c2678S 1) c2678t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c2678tl c2678tr (by decide +kernel) c2678tl_closed c2678tr_closed
noncomputable def c2678 : VerifiedNonhalting4 := ⟨c2678M,
  GhostNGram.check_neverHalts c2678M c2678S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2678t_closed)⟩
noncomputable def c2679M : Machine 4 := unpackMachine4 15413239277
noncomputable def c2679tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f0fd03ff430fdfc0c400f13c3f433cc3cf30f3f0000c033f0fcfc3f3cc
noncomputable def c2679tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3cffff3ff3c0fff03f0cfffc0fe3c3f803f23fff7fffd303fbf0fe
noncomputable def c2679t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16381) c2679tl c2679tr
noncomputable def c2679S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c2679t⟩
theorem c2679tl_closed : every (GhostNGram.checkLocal c2679M c2679S 2) c2679tl.values = true := by
  decide +kernel
theorem c2679tr_closed : every (GhostNGram.checkLocal c2679M c2679S 2) c2679tr.values = true := by
  decide +kernel
theorem c2679t_closed : every (GhostNGram.checkLocal c2679M c2679S 2) c2679t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16381) c2679tl c2679tr (by decide +kernel) c2679tl_closed c2679tr_closed
noncomputable def c2679 : VerifiedNonhalting4 := ⟨c2679M,
  GhostNGram.check_neverHalts c2679M c2679S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2679t_closed)⟩
noncomputable def c2680M : Machine 4 := unpackMachine4 15413239337
noncomputable def c2680tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfcfc7fc31ffcc400f10cf303fcc000c00c3003c33f031
noncomputable def c2680tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xff3f3fff8f03f3f0fcf0fe0c3f43cfd00fc8fcfe
noncomputable def c2680t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 262129) c2680tl c2680tr
noncomputable def c2680S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 3 3 2 0xf0c0), c2680t⟩
theorem c2680tl_closed : every (GhostNGram.checkLocal c2680M c2680S 2) c2680tl.values = true := by
  decide +kernel
theorem c2680tr_closed : every (GhostNGram.checkLocal c2680M c2680S 2) c2680tr.values = true := by
  decide +kernel
theorem c2680t_closed : every (GhostNGram.checkLocal c2680M c2680S 2) c2680t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 262129) c2680tl c2680tr (by decide +kernel) c2680tl_closed c2680tr_closed
noncomputable def c2680 : VerifiedNonhalting4 := ⟨c2680M,
  GhostNGram.check_neverHalts c2680M c2680S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2680t_closed)⟩
noncomputable def c2681M : Machine 4 := unpackMachine4 15413239397
noncomputable def c2681tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x32810000bb8ca04ed480002814d5f75de151f57dd778547d5e0000a0535780b78547d5e02de15000380b7834000000006000005d77180000f75de0d0ed4dd77854
noncomputable def c2681tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x135796ebadd7d5e5baeb75f578005add7d7375dd7053578005add3b525baeb74009dd775c13b7375dd70535c80b75c1000ebb8da5400980b75c17d7202dd70535cdd775c1
noncomputable def c2681tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 939538069) c2681tll c2681tlr
noncomputable def c2681trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x1a9aaeebbe6abeabbaef9aafa96ebbe60000bbaef39a9a96ebbe601dabbaef980768005ba6abea0016ef800000653824d5ebbaeb75f57aeebadd00017194e0800016ebbce
noncomputable def c2681trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x1a9aaef0cbfabeabbc32fda9a96f0cbf6a6b75ddebeafadd777afabea5bc32fc076aef0ca76a6a02ddebc00016f099f01db75dd23eafa80007970000bbc267eafa80b77af
noncomputable def c2681tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 31809602703) c2681trl c2681trr
noncomputable def c2681t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1019164408541) c2681tl c2681tr
noncomputable def c2681S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0xbaee02dd77596eb000abb8c0018000), (unpackWindows 8 3 5 0xabead4d5f57a6af01da76a40038000), c2681t⟩
theorem c2681tll_closed : every (GhostNGram.checkLocal c2681M c2681S 2) c2681tll.values = true := by
  decide +kernel
theorem c2681tlr_closed : every (GhostNGram.checkLocal c2681M c2681S 2) c2681tlr.values = true := by
  decide +kernel
theorem c2681tl_closed : every (GhostNGram.checkLocal c2681M c2681S 2) c2681tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 939538069) c2681tll c2681tlr (by decide +kernel) c2681tll_closed c2681tlr_closed
theorem c2681trl_closed : every (GhostNGram.checkLocal c2681M c2681S 2) c2681trl.values = true := by
  decide +kernel
theorem c2681trr_closed : every (GhostNGram.checkLocal c2681M c2681S 2) c2681trr.values = true := by
  decide +kernel
theorem c2681tr_closed : every (GhostNGram.checkLocal c2681M c2681S 2) c2681tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 31809602703) c2681trl c2681trr (by decide +kernel) c2681trl_closed c2681trr_closed
theorem c2681t_closed : every (GhostNGram.checkLocal c2681M c2681S 2) c2681t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1019164408541) c2681tl c2681tr (by decide +kernel) c2681tl_closed c2681tr_closed
noncomputable def c2681 : VerifiedNonhalting4 := ⟨c2681M,
  GhostNGram.check_neverHalts c2681M c2681S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2681t_closed)⟩
noncomputable def c2682M : Machine 4 := unpackMachine4 15413239437
noncomputable def c2682t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0fccfef3fbcfd03c4cfd0fcbffc0ff0ffc33f0030f0c3c3cf3f3c31
noncomputable def c2682S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2682t⟩
theorem c2682t_closed : every (GhostNGram.checkLocal c2682M c2682S 1) c2682t.values = true := by
  decide +kernel
noncomputable def c2682 : VerifiedNonhalting4 := ⟨c2682M,
  GhostNGram.check_neverHalts c2682M c2682S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2682t_closed)⟩
noncomputable def c2683M : Machine 4 := unpackMachine4 15413239457
noncomputable def c2683t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3fbc3ff3f43f233fbc3103c4ffc00c03fcfff0cfd
noncomputable def c2683S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2683t⟩
theorem c2683t_closed : every (GhostNGram.checkLocal c2683M c2683S 1) c2683t.values = true := by
  decide +kernel
noncomputable def c2683 : VerifiedNonhalting4 := ⟨c2683M,
  GhostNGram.check_neverHalts c2683M c2683S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2683t_closed)⟩
noncomputable def c2684M : Machine 4 := unpackMachine4 15413239477
noncomputable def c2684t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfef0fccfd0fc8cfefff3c3100c03fc3ff00f1
noncomputable def c2684S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2684t⟩
theorem c2684t_closed : every (GhostNGram.checkLocal c2684M c2684S 1) c2684t.values = true := by
  decide +kernel
noncomputable def c2684 : VerifiedNonhalting4 := ⟨c2684M,
  GhostNGram.check_neverHalts c2684M c2684S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2684t_closed)⟩
noncomputable def c2685M : Machine 4 := unpackMachine4 15413239537
noncomputable def c2685tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x4adbb9e66b1ab6ee799ac4adb99e66b1ab6e6799ac3bd3b9e66b00001773a9c01df3ccf2900006e7518000000000600000667518000013ccea70ef4e6799ac
noncomputable def c2685tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x328100013a8ca05ab680bb9dc3bd20000a05b788000281000f99e66f000380bb9bc5b573ccf2d1e959773cb45b565dcf2d12b680bb9dc
noncomputable def c2685tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2101798452404) c2685tll c2685tlr
noncomputable def c2685trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x6538200015194e09ab697735e54ada0016fb5ab68005bed4adb3ccd795ab6cf335e5000f3a8de54ef4cf335d53bd25dcd7552b697735e5
noncomputable def c2685trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x1e9580bb6cf5b5602edb3d6d5e6796cf7a57b9e5b3d6d5ee796cf01dfb9d523d6db80008975b6e0017718077800048f01df99d523de95e6796cf
noncomputable def c2685tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 32078060966) c2685trl c2685trr
noncomputable def c2685t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 939538325) c2685tl c2685tr
noncomputable def c2685S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x2ef73ce679dceb99d4bb9cf33000b3a8c0018000), (unpackWindows 9 3 5 0x2db701ded5b52b6adab7a5677a40038000), c2685t⟩
theorem c2685tll_closed : every (GhostNGram.checkLocal c2685M c2685S 2) c2685tll.values = true := by
  decide +kernel
theorem c2685tlr_closed : every (GhostNGram.checkLocal c2685M c2685S 2) c2685tlr.values = true := by
  decide +kernel
theorem c2685tl_closed : every (GhostNGram.checkLocal c2685M c2685S 2) c2685tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2101798452404) c2685tll c2685tlr (by decide +kernel) c2685tll_closed c2685tlr_closed
theorem c2685trl_closed : every (GhostNGram.checkLocal c2685M c2685S 2) c2685trl.values = true := by
  decide +kernel
theorem c2685trr_closed : every (GhostNGram.checkLocal c2685M c2685S 2) c2685trr.values = true := by
  decide +kernel
theorem c2685tr_closed : every (GhostNGram.checkLocal c2685M c2685S 2) c2685tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 32078060966) c2685trl c2685trr (by decide +kernel) c2685trl_closed c2685trr_closed
theorem c2685t_closed : every (GhostNGram.checkLocal c2685M c2685S 2) c2685t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 939538325) c2685tl c2685tr (by decide +kernel) c2685tl_closed c2685tr_closed
noncomputable def c2685 : VerifiedNonhalting4 := ⟨c2685M,
  GhostNGram.check_neverHalts c2685M c2685S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2685t_closed)⟩
noncomputable def c2686M : Machine 4 := unpackMachine4 15413239557
noncomputable def c2686tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3ff430fd3c3f7f0fdfcff3f031000c033fc3cff000f1
noncomputable def c2686tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfcffff03f0cffcf3ff3c3fbf0fe3fff7fffd00fc8f03f
noncomputable def c2686t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16381) c2686tl c2686tr
noncomputable def c2686S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c2686t⟩
theorem c2686tl_closed : every (GhostNGram.checkLocal c2686M c2686S 2) c2686tl.values = true := by
  decide +kernel
theorem c2686tr_closed : every (GhostNGram.checkLocal c2686M c2686S 2) c2686tr.values = true := by
  decide +kernel
theorem c2686t_closed : every (GhostNGram.checkLocal c2686M c2686S 2) c2686t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16381) c2686tl c2686tr (by decide +kernel) c2686tl_closed c2686tr_closed
noncomputable def c2686 : VerifiedNonhalting4 := ⟨c2686M,
  GhostNGram.check_neverHalts c2686M c2686S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2686t_closed)⟩
noncomputable def c2687M : Machine 4 := unpackMachine4 15413239577
noncomputable def c2687tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x3b520000a04ed4de378d44d5778de351755de378d4000f78de2d135580b78d4000000006000005e33180000e02de2d175580b78d4
noncomputable def c2687tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x135596f1add3b531bc6b353558005add5d560016b74003c6636950000000ca040004663281000e000da54ed496f1acd
noncomputable def c2687tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1604036067969) c2687tll c2687tlr
noncomputable def c2687trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xaaea5bc6eb80768005ba601db1bc6e99a9a96f1bae00013194e0800016f199e4d571bc6b75755c6f1add00000194e0800046f199e
noncomputable def c2687trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2abade375c76a6a02dd71eaba80b75c76a6b78dd71c076de3348faaeb1bc6ebaaba8005bbe01da000123eaba8000797
noncomputable def c2687tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1828254063534) c2687trl c2687trr
noncomputable def c2687t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1603523255005) c2687tl c2687tr
noncomputable def c2687S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x5e37016f78ce37896f1000b198c0018000), (unpackWindows 8 3 5 0xaaead4d4076aeab4d5676a40038000), c2687t⟩
theorem c2687tll_closed : every (GhostNGram.checkLocal c2687M c2687S 2) c2687tll.values = true := by
  decide +kernel
theorem c2687tlr_closed : every (GhostNGram.checkLocal c2687M c2687S 2) c2687tlr.values = true := by
  decide +kernel
theorem c2687tl_closed : every (GhostNGram.checkLocal c2687M c2687S 2) c2687tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1604036067969) c2687tll c2687tlr (by decide +kernel) c2687tll_closed c2687tlr_closed
theorem c2687trl_closed : every (GhostNGram.checkLocal c2687M c2687S 2) c2687trl.values = true := by
  decide +kernel
theorem c2687trr_closed : every (GhostNGram.checkLocal c2687M c2687S 2) c2687trr.values = true := by
  decide +kernel
theorem c2687tr_closed : every (GhostNGram.checkLocal c2687M c2687S 2) c2687tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1828254063534) c2687trl c2687trr (by decide +kernel) c2687trl_closed c2687trr_closed
theorem c2687t_closed : every (GhostNGram.checkLocal c2687M c2687S 2) c2687t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1603523255005) c2687tl c2687tr (by decide +kernel) c2687tl_closed c2687tr_closed
noncomputable def c2687 : VerifiedNonhalting4 := ⟨c2687M,
  GhostNGram.check_neverHalts c2687M c2687S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2687t_closed)⟩
noncomputable def c2688M : Machine 4 := unpackMachine4 15480439217
noncomputable def c2688tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xff4ffdf0f4cfdf3f4cf1f3c7c3100c303003c43f1
noncomputable def c2688tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fffffff0fccfff3fcffefffbcfe0fc8cfe0ffbc03
noncomputable def c2688t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c2688tl c2688tr
noncomputable def c2688S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2688t⟩
theorem c2688tl_closed : every (GhostNGram.checkLocal c2688M c2688S 1) c2688tl.values = true := by
  decide +kernel
theorem c2688tr_closed : every (GhostNGram.checkLocal c2688M c2688S 1) c2688tr.values = true := by
  decide +kernel
theorem c2688t_closed : every (GhostNGram.checkLocal c2688M c2688S 1) c2688t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c2688tl c2688tr (by decide +kernel) c2688tl_closed c2688tr_closed
noncomputable def c2688 : VerifiedNonhalting4 := ⟨c2688M,
  GhostNGram.check_neverHalts c2688M c2688S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2688t_closed)⟩
noncomputable def c2689M : Machine 4 := unpackMachine4 16120439217
noncomputable def c2689tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff4cfdf3f40f100c3c30f0c7c3d
noncomputable def c2689tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ffc3f33ffcfefff43f233fbc33
noncomputable def c2689t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c2689tl c2689tr
noncomputable def c2689S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2689t⟩
theorem c2689tl_closed : every (GhostNGram.checkLocal c2689M c2689S 1) c2689tl.values = true := by
  decide +kernel
theorem c2689tr_closed : every (GhostNGram.checkLocal c2689M c2689S 1) c2689tr.values = true := by
  decide +kernel
theorem c2689t_closed : every (GhostNGram.checkLocal c2689M c2689S 1) c2689t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c2689tl c2689tr (by decide +kernel) c2689tl_closed c2689tr_closed
noncomputable def c2689 : VerifiedNonhalting4 := ⟨c2689M,
  GhostNGram.check_neverHalts c2689M c2689S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2689t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part194
