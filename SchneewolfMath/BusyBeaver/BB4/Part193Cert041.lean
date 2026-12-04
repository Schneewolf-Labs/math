import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part193
noncomputable def c4423M : Machine 4 := unpackMachine4 7742711477
noncomputable def c4423tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xf0fcffcf030fc0fcf3f33c03cf0ff3c0ccf3f03c00cf00f30000c3f0303c0f0f33c
noncomputable def c4423tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3f0f20c3c8f0f2fc3f40cf13c3f7f032ffff3f3fc3fff3fcfc0f3f0fcfc3cff000f1
noncomputable def c4423tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258300) c4423tll c4423tlr
noncomputable def c4423trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3fcfeffcfbf0fefc0fbfff23c0f8ff3e0ffc8f3f2fcfc803f23f3cbfcf20cfc8fff2
noncomputable def c4423trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3ffcf0ff3cffcffcf3ffccf3cf3c0fcf0f33cf0cffc33ffffe3cffbf3fe0c33cfccf
noncomputable def c4423tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13310) c4423trl c4423trr
noncomputable def c4423t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15602) c4423tl c4423tr
noncomputable def c4423S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 4 3 2 0xfcf0c0), c4423t⟩
theorem c4423tll_closed : every (GhostNGram.checkLocal c4423M c4423S 2) c4423tll.values = true := by
  decide +kernel
theorem c4423tlr_closed : every (GhostNGram.checkLocal c4423M c4423S 2) c4423tlr.values = true := by
  decide +kernel
theorem c4423tl_closed : every (GhostNGram.checkLocal c4423M c4423S 2) c4423tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258300) c4423tll c4423tlr (by decide +kernel) c4423tll_closed c4423tlr_closed
theorem c4423trl_closed : every (GhostNGram.checkLocal c4423M c4423S 2) c4423trl.values = true := by
  decide +kernel
theorem c4423trr_closed : every (GhostNGram.checkLocal c4423M c4423S 2) c4423trr.values = true := by
  decide +kernel
theorem c4423tr_closed : every (GhostNGram.checkLocal c4423M c4423S 2) c4423tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13310) c4423trl c4423trr (by decide +kernel) c4423trl_closed c4423trr_closed
theorem c4423t_closed : every (GhostNGram.checkLocal c4423M c4423S 2) c4423t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15602) c4423tl c4423tr (by decide +kernel) c4423tl_closed c4423tr_closed
noncomputable def c4423 : VerifiedNonhalting4 := ⟨c4423M,
  GhostNGram.check_neverHalts c4423M c4423S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4423t_closed)⟩
noncomputable def c4424M : Machine 4 := unpackMachine4 7742719477
noncomputable def c4424tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf3ff0f0f3f3000c3c300cc3cf0
noncomputable def c4424tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3f40f133f4ffcfcf0cfcf3f3ffc
noncomputable def c4424tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3900) c4424tll c4424tlr
noncomputable def c4424trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffc83f23fc8cf2fff7c32fccbcf2
noncomputable def c4424trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3c3cf3f3cccffcfbcfefffbccf
noncomputable def c4424tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c4424trl c4424trr
noncomputable def c4424t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c4424tl c4424tr
noncomputable def c4424S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c4424t⟩
theorem c4424tll_closed : every (GhostNGram.checkLocal c4424M c4424S 1) c4424tll.values = true := by
  decide +kernel
theorem c4424tlr_closed : every (GhostNGram.checkLocal c4424M c4424S 1) c4424tlr.values = true := by
  decide +kernel
theorem c4424tl_closed : every (GhostNGram.checkLocal c4424M c4424S 1) c4424tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3900) c4424tll c4424tlr (by decide +kernel) c4424tll_closed c4424tlr_closed
theorem c4424trl_closed : every (GhostNGram.checkLocal c4424M c4424S 1) c4424trl.values = true := by
  decide +kernel
theorem c4424trr_closed : every (GhostNGram.checkLocal c4424M c4424S 1) c4424trr.values = true := by
  decide +kernel
theorem c4424tr_closed : every (GhostNGram.checkLocal c4424M c4424S 1) c4424tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c4424trl c4424trr (by decide +kernel) c4424trl_closed c4424trr_closed
theorem c4424t_closed : every (GhostNGram.checkLocal c4424M c4424S 1) c4424t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c4424tl c4424tr (by decide +kernel) c4424tl_closed c4424tr_closed
noncomputable def c4424 : VerifiedNonhalting4 := ⟨c4424M,
  GhostNGram.check_neverHalts c4424M c4424S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4424t_closed)⟩
noncomputable def c4425M : Machine 4 := unpackMachine4 9022575477
noncomputable def c4425t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333cfcff3f83f2f0fbffe0fc4ffc03c43f000c00f033f030d
noncomputable def c4425S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4425t⟩
theorem c4425t_closed : every (GhostNGram.checkLocal c4425M c4425S 1) c4425t.values = true := by
  decide +kernel
noncomputable def c4425 : VerifiedNonhalting4 := ⟨c4425M,
  GhostNGram.check_neverHalts c4425M c4425S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4425t_closed)⟩
noncomputable def c4426M : Machine 4 := unpackMachine4 9022583477
noncomputable def c4426t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xccf0fcbc3e03c403033f030d
noncomputable def c4426S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c4426t⟩
theorem c4426t_closed : every (GhostNGram.checkLocal c4426M c4426S 1) c4426t.values = true := by
  decide +kernel
noncomputable def c4426 : VerifiedNonhalting4 := ⟨c4426M,
  GhostNGram.check_neverHalts c4426M c4426S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4426t_closed)⟩
noncomputable def c4427M : Machine 4 := unpackMachine4 9022615477
noncomputable def c4427t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x333fc3efcf830d00c0cfc03c43f2
noncomputable def c4427S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c4427t⟩
theorem c4427t_closed : every (GhostNGram.checkLocal c4427M c4427S 1) c4427t.values = true := by
  decide +kernel
noncomputable def c4427 : VerifiedNonhalting4 := ⟨c4427M,
  GhostNGram.check_neverHalts c4427M c4427S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4427t_closed)⟩
noncomputable def c4428M : Machine 4 := unpackMachine4 9022623477
noncomputable def c4428tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3c30f3c3c3cf3cf000c3c30fcc3ff0
noncomputable def c4428tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30d0034c0df034031f3f0ffcfff00f1
noncomputable def c4428tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3324) c4428tll c4428tlr
noncomputable def c4428trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf2f0cbf3203c8fcdfc34ccdf337fcd
noncomputable def c4428trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcf333fccf3f3fcfeffcbc3efcfbffe
noncomputable def c4428tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c4428trl c4428trr
noncomputable def c4428t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3853) c4428tl c4428tr
noncomputable def c4428S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c4428t⟩
theorem c4428tll_closed : every (GhostNGram.checkLocal c4428M c4428S 1) c4428tll.values = true := by
  decide +kernel
theorem c4428tlr_closed : every (GhostNGram.checkLocal c4428M c4428S 1) c4428tlr.values = true := by
  decide +kernel
theorem c4428tl_closed : every (GhostNGram.checkLocal c4428M c4428S 1) c4428tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3324) c4428tll c4428tlr (by decide +kernel) c4428tll_closed c4428tlr_closed
theorem c4428trl_closed : every (GhostNGram.checkLocal c4428M c4428S 1) c4428trl.values = true := by
  decide +kernel
theorem c4428trr_closed : every (GhostNGram.checkLocal c4428M c4428S 1) c4428trr.values = true := by
  decide +kernel
theorem c4428tr_closed : every (GhostNGram.checkLocal c4428M c4428S 1) c4428tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c4428trl c4428trr (by decide +kernel) c4428trl_closed c4428trr_closed
theorem c4428t_closed : every (GhostNGram.checkLocal c4428M c4428S 1) c4428t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3853) c4428tl c4428tr (by decide +kernel) c4428tl_closed c4428tr_closed
noncomputable def c4428 : VerifiedNonhalting4 := ⟨c4428M,
  GhostNGram.check_neverHalts c4428M c4428S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4428t_closed)⟩
noncomputable def c4429M : Machine 4 := unpackMachine4 9022631477
noncomputable def c4429tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x334ffc03c430d33c0ff000c0c303cc0cfc
noncomputable def c4429tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcff3fbffe333fc3e00c83320fcbf3e
noncomputable def c4429t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c4429tl c4429tr
noncomputable def c4429S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4429t⟩
theorem c4429tl_closed : every (GhostNGram.checkLocal c4429M c4429S 1) c4429tl.values = true := by
  decide +kernel
theorem c4429tr_closed : every (GhostNGram.checkLocal c4429M c4429S 1) c4429tr.values = true := by
  decide +kernel
theorem c4429t_closed : every (GhostNGram.checkLocal c4429M c4429S 1) c4429t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c4429tl c4429tr (by decide +kernel) c4429tl_closed c4429tr_closed
noncomputable def c4429 : VerifiedNonhalting4 := ⟨c4429M,
  GhostNGram.check_neverHalts c4429M c4429S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4429t_closed)⟩
noncomputable def c4430M : Machine 4 := unpackMachine4 9022655477
noncomputable def c4430t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccf0ff43f2f0f80f100c0cf033f033d
noncomputable def c4430S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c4430t⟩
theorem c4430t_closed : every (GhostNGram.checkLocal c4430M c4430S 1) c4430t.values = true := by
  decide +kernel
noncomputable def c4430 : VerifiedNonhalting4 := ⟨c4430M,
  GhostNGram.check_neverHalts c4430M c4430S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4430t_closed)⟩
noncomputable def c4431M : Machine 4 := unpackMachine4 9022671477
noncomputable def c4431tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcf433d3cf4cfc00c3c30f0f00f1
noncomputable def c4431tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33fc3e333fcf2f3f7c3233c83f2
noncomputable def c4431t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c4431tl c4431tr
noncomputable def c4431S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4431t⟩
theorem c4431tl_closed : every (GhostNGram.checkLocal c4431M c4431S 1) c4431tl.values = true := by
  decide +kernel
theorem c4431tr_closed : every (GhostNGram.checkLocal c4431M c4431S 1) c4431tr.values = true := by
  decide +kernel
theorem c4431t_closed : every (GhostNGram.checkLocal c4431M c4431S 1) c4431t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c4431tl c4431tr (by decide +kernel) c4431tl_closed c4431tr_closed
noncomputable def c4431 : VerifiedNonhalting4 := ⟨c4431M,
  GhostNGram.check_neverHalts c4431M c4431S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4431t_closed)⟩
noncomputable def c4432M : Machine 4 := unpackMachine4 9022695477
noncomputable def c4432t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333cfcff3fbc3efcfbffe0cf40f10fc4cfc00c00f03ff03f2
noncomputable def c4432S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4432t⟩
theorem c4432t_closed : every (GhostNGram.checkLocal c4432M c4432S 1) c4432t.values = true := by
  decide +kernel
noncomputable def c4432 : VerifiedNonhalting4 := ⟨c4432M,
  GhostNGram.check_neverHalts c4432M c4432S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4432t_closed)⟩
noncomputable def c4433M : Machine 4 := unpackMachine4 9022703477
noncomputable def c4433t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x333fc3efcf833d00c0cfc03c43f2
noncomputable def c4433S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c4433t⟩
theorem c4433t_closed : every (GhostNGram.checkLocal c4433M c4433S 1) c4433t.values = true := by
  decide +kernel
noncomputable def c4433 : VerifiedNonhalting4 := ⟨c4433M,
  GhostNGram.check_neverHalts c4433M c4433S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4433t_closed)⟩
noncomputable def c4434M : Machine 4 := unpackMachine4 10494567477
noncomputable def c4434t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x333c33efcf80c30fc803e00c0cfc03c7c3e
noncomputable def c4434S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c4434t⟩
theorem c4434t_closed : every (GhostNGram.checkLocal c4434M c4434S 1) c4434t.values = true := by
  decide +kernel
noncomputable def c4434 : VerifiedNonhalting4 := ⟨c4434M,
  GhostNGram.check_neverHalts c4434M c4434S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4434t_closed)⟩
noncomputable def c4435M : Machine 4 := unpackMachine4 10686567477
noncomputable def c4435t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x333c33efcf80c303c43f200c033033f3c3e
noncomputable def c4435S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c4435t⟩
theorem c4435t_closed : every (GhostNGram.checkLocal c4435M c4435S 1) c4435t.values = true := by
  decide +kernel
noncomputable def c4435 : VerifiedNonhalting4 := ⟨c4435M,
  GhostNGram.check_neverHalts c4435M c4435S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4435t_closed)⟩
noncomputable def c4436M : Machine 4 := unpackMachine4 10878567477
noncomputable def c4436t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3333ff3e000c3030fcbc3e00c0cfc03c433e
noncomputable def c4436S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c4436t⟩
theorem c4436t_closed : every (GhostNGram.checkLocal c4436M c4436S 1) c4436t.values = true := by
  decide +kernel
noncomputable def c4436 : VerifiedNonhalting4 := ⟨c4436M,
  GhostNGram.check_neverHalts c4436M c4436S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4436t_closed)⟩
noncomputable def c4437M : Machine 4 := unpackMachine4 11198567477
noncomputable def c4437t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c3cccffcf80f3303c03ef0f80f100c0cfc0fc833e
noncomputable def c4437S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c4437t⟩
theorem c4437t_closed : every (GhostNGram.checkLocal c4437M c4437S 1) c4437t.values = true := by
  decide +kernel
noncomputable def c4437 : VerifiedNonhalting4 := ⟨c4437M,
  GhostNGram.check_neverHalts c4437M c4437S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4437t_closed)⟩
noncomputable def c4438M : Machine 4 := unpackMachine4 11326567477
noncomputable def c4438t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfcf03ccccff3f833efcfbffe0fc80f10fc4cfc00c03f03ff3c3e
noncomputable def c4438S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4438t⟩
theorem c4438t_closed : every (GhostNGram.checkLocal c4438M c4438S 1) c4438t.values = true := by
  decide +kernel
noncomputable def c4438 : VerifiedNonhalting4 := ⟨c4438M,
  GhostNGram.check_neverHalts c4438M c4438S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4438t_closed)⟩
noncomputable def c4439M : Machine 4 := unpackMachine4 11390567477
noncomputable def c4439t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333cfcffffbf3ef3f80f3f0f83f10fc8ffc00c0cfc03c433e
noncomputable def c4439S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4439t⟩
theorem c4439t_closed : every (GhostNGram.checkLocal c4439M c4439S 1) c4439t.values = true := by
  decide +kernel
noncomputable def c4439 : VerifiedNonhalting4 := ⟨c4439M,
  GhostNGram.check_neverHalts c4439M c4439S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4439t_closed)⟩
noncomputable def c4440M : Machine 4 := unpackMachine4 11454567477
noncomputable def c4440t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccf0cfbf3e03cc3f200c0cfc03c7c3e
noncomputable def c4440S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c4440t⟩
theorem c4440t_closed : every (GhostNGram.checkLocal c4440M c4440S 1) c4440t.values = true := by
  decide +kernel
noncomputable def c4440 : VerifiedNonhalting4 := ⟨c4440M,
  GhostNGram.check_neverHalts c4440M c4440S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4440t_closed)⟩
noncomputable def c4441M : Machine 4 := unpackMachine4 11518567477
noncomputable def c4441t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333cfcf03cfcfefff83f30cf83f2f0f8ffc00c0cfc03c7f3e
noncomputable def c4441S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4441t⟩
theorem c4441t_closed : every (GhostNGram.checkLocal c4441M c4441S 1) c4441t.values = true := by
  decide +kernel
noncomputable def c4441 : VerifiedNonhalting4 := ⟨c4441M,
  GhostNGram.check_neverHalts c4441M c4441S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4441t_closed)⟩
noncomputable def c4442M : Machine 4 := unpackMachine4 11646567477
noncomputable def c4442t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x333ff3e000c30f03c43f200c033033f3c3e
noncomputable def c4442S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c4442t⟩
theorem c4442t_closed : every (GhostNGram.checkLocal c4442M c4442S 1) c4442t.values = true := by
  decide +kernel
noncomputable def c4442 : VerifiedNonhalting4 := ⟨c4442M,
  GhostNGram.check_neverHalts c4442M c4442S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4442t_closed)⟩
noncomputable def c4443M : Machine 4 := unpackMachine4 11838567477
noncomputable def c4443t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3cccf0c0c0c3003fc3efcf80f100c0cfc0fc8003
noncomputable def c4443S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c4443t⟩
theorem c4443t_closed : every (GhostNGram.checkLocal c4443M c4443S 1) c4443t.values = true := by
  decide +kernel
noncomputable def c4443 : VerifiedNonhalting4 := ⟨c4443M,
  GhostNGram.check_neverHalts c4443M c4443S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4443t_closed)⟩
noncomputable def c4444M : Machine 4 := unpackMachine4 11966567477
noncomputable def c4444t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccffcf80030c3c3f200c0cfc03c7c3e
noncomputable def c4444S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c4444t⟩
theorem c4444t_closed : every (GhostNGram.checkLocal c4444M c4444S 1) c4444t.values = true := by
  decide +kernel
noncomputable def c4444 : VerifiedNonhalting4 := ⟨c4444M,
  GhostNGram.check_neverHalts c4444M c4444S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4444t_closed)⟩
noncomputable def c4445M : Machine 4 := unpackMachine4 12158567477
noncomputable def c4445t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccffcf80030c3c3f200c0cfc03c7c3e
noncomputable def c4445S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c4445t⟩
theorem c4445t_closed : every (GhostNGram.checkLocal c4445M c4445S 1) c4445t.values = true := by
  decide +kernel
noncomputable def c4445 : VerifiedNonhalting4 := ⟨c4445M,
  GhostNGram.check_neverHalts c4445M c4445S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4445t_closed)⟩
noncomputable def c4446M : Machine 4 := unpackMachine4 12478567477
noncomputable def c4446tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ccc03330cfc330fcbc3e00c0cfc03c7f3e
noncomputable def c4446tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccf3c3ff0f333fc0ff3cc00f303c30f
noncomputable def c4446t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16179) c4446tl c4446tr
noncomputable def c4446S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c4446t⟩
theorem c4446tl_closed : every (GhostNGram.checkLocal c4446M c4446S 1) c4446tl.values = true := by
  decide +kernel
theorem c4446tr_closed : every (GhostNGram.checkLocal c4446M c4446S 1) c4446tr.values = true := by
  decide +kernel
theorem c4446t_closed : every (GhostNGram.checkLocal c4446M c4446S 1) c4446t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16179) c4446tl c4446tr (by decide +kernel) c4446tl_closed c4446tr_closed
noncomputable def c4446 : VerifiedNonhalting4 := ⟨c4446M,
  GhostNGram.check_neverHalts c4446M c4446S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4446t_closed)⟩
noncomputable def c4447M : Machine 4 := unpackMachine4 12606567477
noncomputable def c4447t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfcf0c3cccffffbf3ef3f80330fc80f10fc4cfc00c00f03ff3c3e
noncomputable def c4447S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4447t⟩
theorem c4447t_closed : every (GhostNGram.checkLocal c4447M c4447S 1) c4447t.values = true := by
  decide +kernel
noncomputable def c4447 : VerifiedNonhalting4 := ⟨c4447M,
  GhostNGram.check_neverHalts c4447M c4447S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4447t_closed)⟩
noncomputable def c4448M : Machine 4 := unpackMachine4 12670567477
noncomputable def c4448t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccffcf80330c3c3f200c0cfc03c7c3e
noncomputable def c4448S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c4448t⟩
theorem c4448t_closed : every (GhostNGram.checkLocal c4448M c4448S 1) c4448t.values = true := by
  decide +kernel
noncomputable def c4448 : VerifiedNonhalting4 := ⟨c4448M,
  GhostNGram.check_neverHalts c4448M c4448S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4448t_closed)⟩
noncomputable def c4449M : Machine 4 := unpackMachine4 12798567477
noncomputable def c4449t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfcf0c3cccf03cfffe00cc3f3fcf83f2f0f8ffc00c0cfc03c7cfe
noncomputable def c4449S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4449t⟩
theorem c4449t_closed : every (GhostNGram.checkLocal c4449M c4449S 1) c4449t.values = true := by
  decide +kernel
noncomputable def c4449 : VerifiedNonhalting4 := ⟨c4449M,
  GhostNGram.check_neverHalts c4449M c4449S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4449t_closed)⟩
noncomputable def c4450M : Machine 4 := unpackMachine4 14142615477
noncomputable def c4450tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c7f3c33f033c00c3c30f0f0f3c
noncomputable def c4450tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ffc3e33ffcf2f337c3233c83f2
noncomputable def c4450t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c4450tl c4450tr
noncomputable def c4450S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4450t⟩
theorem c4450tl_closed : every (GhostNGram.checkLocal c4450M c4450S 1) c4450tl.values = true := by
  decide +kernel
theorem c4450tr_closed : every (GhostNGram.checkLocal c4450M c4450S 1) c4450tr.values = true := by
  decide +kernel
theorem c4450t_closed : every (GhostNGram.checkLocal c4450M c4450S 1) c4450t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c4450tl c4450tr (by decide +kernel) c4450tl_closed c4450tr_closed
noncomputable def c4450 : VerifiedNonhalting4 := ⟨c4450M,
  GhostNGram.check_neverHalts c4450M c4450S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4450t_closed)⟩
noncomputable def c4451M : Machine 4 := unpackMachine4 14142623477
noncomputable def c4451tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3c30f3c3c3cf3cf000c3c30fcc3ff0
noncomputable def c4451tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30d0034c0df034031f3f0ffcfff00f1
noncomputable def c4451tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3324) c4451tll c4451tlr
noncomputable def c4451trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf2f0cbf3203c8fcdfc34ccdf337fcd
noncomputable def c4451trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff33ffcff3fffcfeffcbc3efcfbffe
noncomputable def c4451tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c4451trl c4451trr
noncomputable def c4451t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3853) c4451tl c4451tr
noncomputable def c4451S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c4451t⟩
theorem c4451tll_closed : every (GhostNGram.checkLocal c4451M c4451S 1) c4451tll.values = true := by
  decide +kernel
theorem c4451tlr_closed : every (GhostNGram.checkLocal c4451M c4451S 1) c4451tlr.values = true := by
  decide +kernel
theorem c4451tl_closed : every (GhostNGram.checkLocal c4451M c4451S 1) c4451tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3324) c4451tll c4451tlr (by decide +kernel) c4451tll_closed c4451tlr_closed
theorem c4451trl_closed : every (GhostNGram.checkLocal c4451M c4451S 1) c4451trl.values = true := by
  decide +kernel
theorem c4451trr_closed : every (GhostNGram.checkLocal c4451M c4451S 1) c4451trr.values = true := by
  decide +kernel
theorem c4451tr_closed : every (GhostNGram.checkLocal c4451M c4451S 1) c4451tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c4451trl c4451trr (by decide +kernel) c4451trl_closed c4451trr_closed
theorem c4451t_closed : every (GhostNGram.checkLocal c4451M c4451S 1) c4451t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3853) c4451tl c4451tr (by decide +kernel) c4451tl_closed c4451tr_closed
noncomputable def c4451 : VerifiedNonhalting4 := ⟨c4451M,
  GhostNGram.check_neverHalts c4451M c4451S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4451t_closed)⟩
noncomputable def c4452M : Machine 4 := unpackMachine4 14142631477
noncomputable def c4452tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfc337f0320c3f000f13c334333c3ccf0f03c000c3f030fc0f3f33c
noncomputable def c4452tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xfcffff3fc30ff033fc3cff0ccf8f33efc3c803f23c0fbf33e
noncomputable def c4452t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61682) c4452tl c4452tr
noncomputable def c4452S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xfcf0c0), c4452t⟩
theorem c4452tl_closed : every (GhostNGram.checkLocal c4452M c4452S 2) c4452tl.values = true := by
  decide +kernel
theorem c4452tr_closed : every (GhostNGram.checkLocal c4452M c4452S 2) c4452tr.values = true := by
  decide +kernel
theorem c4452t_closed : every (GhostNGram.checkLocal c4452M c4452S 2) c4452t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61682) c4452tl c4452tr (by decide +kernel) c4452tl_closed c4452tr_closed
noncomputable def c4452 : VerifiedNonhalting4 := ⟨c4452M,
  GhostNGram.check_neverHalts c4452M c4452S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4452t_closed)⟩
noncomputable def c4453M : Machine 4 := unpackMachine4 14142663477
noncomputable def c4453tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3f40f1f0f4cfd33f3cfc00c3c30f0f3c31
noncomputable def c4453tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3fc3ff3fffcfe0fcbc3e33f8cff
noncomputable def c4453t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c4453tl c4453tr
noncomputable def c4453S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4453t⟩
theorem c4453tl_closed : every (GhostNGram.checkLocal c4453M c4453S 1) c4453tl.values = true := by
  decide +kernel
theorem c4453tr_closed : every (GhostNGram.checkLocal c4453M c4453S 1) c4453tr.values = true := by
  decide +kernel
theorem c4453t_closed : every (GhostNGram.checkLocal c4453M c4453S 1) c4453t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c4453tl c4453tr (by decide +kernel) c4453tl_closed c4453tr_closed
noncomputable def c4453 : VerifiedNonhalting4 := ⟨c4453M,
  GhostNGram.check_neverHalts c4453M c4453S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4453t_closed)⟩
noncomputable def c4454M : Machine 4 := unpackMachine4 14142695477
noncomputable def c4454tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f4ffcfff00f133f3cfc00c3c30f0f03fc
noncomputable def c4454tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffcff0ffcfff33fbcfef0c83f2f0f8cff
noncomputable def c4454t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c4454tl c4454tr
noncomputable def c4454S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4454t⟩
theorem c4454tl_closed : every (GhostNGram.checkLocal c4454M c4454S 1) c4454tl.values = true := by
  decide +kernel
theorem c4454tr_closed : every (GhostNGram.checkLocal c4454M c4454S 1) c4454tr.values = true := by
  decide +kernel
theorem c4454t_closed : every (GhostNGram.checkLocal c4454M c4454S 1) c4454t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c4454tl c4454tr (by decide +kernel) c4454tl_closed c4454tr_closed
noncomputable def c4454 : VerifiedNonhalting4 := ⟨c4454M,
  GhostNGram.check_neverHalts c4454M c4454S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4454t_closed)⟩
noncomputable def c4455M : Machine 4 := unpackMachine4 14142703477
noncomputable def c4455tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfdf3f7ffc03c43f133f3cfc00c3c30f0f0ffc
noncomputable def c4455tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfffffffffe33ffcff0fcbc3e3ff7ffdf0cbcfe
noncomputable def c4455t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c4455tl c4455tr
noncomputable def c4455S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c4455t⟩
theorem c4455tl_closed : every (GhostNGram.checkLocal c4455M c4455S 1) c4455tl.values = true := by
  decide +kernel
theorem c4455tr_closed : every (GhostNGram.checkLocal c4455M c4455S 1) c4455tr.values = true := by
  decide +kernel
theorem c4455t_closed : every (GhostNGram.checkLocal c4455M c4455S 1) c4455t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c4455tl c4455tr (by decide +kernel) c4455tl_closed c4455tr_closed
noncomputable def c4455 : VerifiedNonhalting4 := ⟨c4455M,
  GhostNGram.check_neverHalts c4455M c4455S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4455t_closed)⟩
noncomputable def c4456M : Machine 4 := unpackMachine4 14142711477
noncomputable def c4456tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3c0fbf03200fc8f0fdfcff000f1fc3f433fc3c3f3f0fcfc0f00030fc0c0f03c0c3f0f3fc
noncomputable def c4456tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3ffff0fffcfffffcffc33ff3cffc0fff3c3fff3fe0c3fc33fe3c3fbf0fe3cffbf0ff
noncomputable def c4456t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258110) c4456tl c4456tr
noncomputable def c4456S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c4456t⟩
theorem c4456tl_closed : every (GhostNGram.checkLocal c4456M c4456S 2) c4456tl.values = true := by
  decide +kernel
theorem c4456tr_closed : every (GhostNGram.checkLocal c4456M c4456S 2) c4456tr.values = true := by
  decide +kernel
theorem c4456t_closed : every (GhostNGram.checkLocal c4456M c4456S 2) c4456t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258110) c4456tl c4456tr (by decide +kernel) c4456tl_closed c4456tr_closed
noncomputable def c4456 : VerifiedNonhalting4 := ⟨c4456M,
  GhostNGram.check_neverHalts c4456M c4456S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4456t_closed)⟩
noncomputable def c4457M : Machine 4 := unpackMachine4 14142719477
noncomputable def c4457t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfffc3ff3ffccff0fcbc3ef3ffcfd03c4cfd33f0030f0c3c3cf3f3c32
noncomputable def c4457S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4457t⟩
theorem c4457t_closed : every (GhostNGram.checkLocal c4457M c4457S 1) c4457t.values = true := by
  decide +kernel
noncomputable def c4457 : VerifiedNonhalting4 := ⟨c4457M,
  GhostNGram.check_neverHalts c4457M c4457S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4457t_closed)⟩
noncomputable def c4458M : Machine 4 := unpackMachine4 15422615477
noncomputable def c4458tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf13cf3f3c33f3c3c00c3c3030f033c
noncomputable def c4458tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cff0fcbc3e33fccf23337ccdf0cbcf2
noncomputable def c4458t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15373) c4458tl c4458tr
noncomputable def c4458S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4458t⟩
theorem c4458tl_closed : every (GhostNGram.checkLocal c4458M c4458S 1) c4458tl.values = true := by
  decide +kernel
theorem c4458tr_closed : every (GhostNGram.checkLocal c4458M c4458S 1) c4458tr.values = true := by
  decide +kernel
theorem c4458t_closed : every (GhostNGram.checkLocal c4458M c4458S 1) c4458t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15373) c4458tl c4458tr (by decide +kernel) c4458tl_closed c4458tr_closed
noncomputable def c4458 : VerifiedNonhalting4 := ⟨c4458M,
  GhostNGram.check_neverHalts c4458M c4458S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4458t_closed)⟩
noncomputable def c4459M : Machine 4 := unpackMachine4 15422623477
noncomputable def c4459tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3c30f3c3c3cf3cf000c3c30fcc3ff0
noncomputable def c4459tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30d0034c0df034031f3f0ffcfff00f1
noncomputable def c4459tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3324) c4459tll c4459tlr
noncomputable def c4459trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf2f0cbf3203c8fcdfc34ccdf337fcd
noncomputable def c4459trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff33ffcff3fffcfeffcbc3efcfbffe
noncomputable def c4459tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c4459trl c4459trr
noncomputable def c4459t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3853) c4459tl c4459tr
noncomputable def c4459S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c4459t⟩
theorem c4459tll_closed : every (GhostNGram.checkLocal c4459M c4459S 1) c4459tll.values = true := by
  decide +kernel
theorem c4459tlr_closed : every (GhostNGram.checkLocal c4459M c4459S 1) c4459tlr.values = true := by
  decide +kernel
theorem c4459tl_closed : every (GhostNGram.checkLocal c4459M c4459S 1) c4459tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3324) c4459tll c4459tlr (by decide +kernel) c4459tll_closed c4459tlr_closed
theorem c4459trl_closed : every (GhostNGram.checkLocal c4459M c4459S 1) c4459trl.values = true := by
  decide +kernel
theorem c4459trr_closed : every (GhostNGram.checkLocal c4459M c4459S 1) c4459trr.values = true := by
  decide +kernel
theorem c4459tr_closed : every (GhostNGram.checkLocal c4459M c4459S 1) c4459tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c4459trl c4459trr (by decide +kernel) c4459trl_closed c4459trr_closed
theorem c4459t_closed : every (GhostNGram.checkLocal c4459M c4459S 1) c4459t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3853) c4459tl c4459tr (by decide +kernel) c4459tl_closed c4459tr_closed
noncomputable def c4459 : VerifiedNonhalting4 := ⟨c4459M,
  GhostNGram.check_neverHalts c4459M c4459S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4459t_closed)⟩
noncomputable def c4460M : Machine 4 := unpackMachine4 15422663477
noncomputable def c4460t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfffc3ff3ffccff33fbcfef3fc3f233f7cfd03c403033f3c31f0f7c3e
noncomputable def c4460S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4460t⟩
theorem c4460t_closed : every (GhostNGram.checkLocal c4460M c4460S 1) c4460t.values = true := by
  decide +kernel
noncomputable def c4460 : VerifiedNonhalting4 := ⟨c4460M,
  GhostNGram.check_neverHalts c4460M c4460S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4460t_closed)⟩
noncomputable def c4461M : Machine 4 := unpackMachine4 15422695477
noncomputable def c4461t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xcff0fcbc3e03c403033f3c3d
noncomputable def c4461S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c4461t⟩
theorem c4461t_closed : every (GhostNGram.checkLocal c4461M c4461S 1) c4461t.values = true := by
  decide +kernel
noncomputable def c4461 : VerifiedNonhalting4 := ⟨c4461M,
  GhostNGram.check_neverHalts c4461M c4461S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4461t_closed)⟩
noncomputable def c4462M : Machine 4 := unpackMachine4 15422703477
noncomputable def c4462tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3f7c3d33f40f100c0cfc3ff03f1
noncomputable def c4462tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fffffe33ffc3e3ff7ffd0fcbcfe
noncomputable def c4462t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c4462tl c4462tr
noncomputable def c4462S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4462t⟩
theorem c4462tl_closed : every (GhostNGram.checkLocal c4462M c4462S 1) c4462tl.values = true := by
  decide +kernel
theorem c4462tr_closed : every (GhostNGram.checkLocal c4462M c4462S 1) c4462tr.values = true := by
  decide +kernel
theorem c4462t_closed : every (GhostNGram.checkLocal c4462M c4462S 1) c4462t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c4462tl c4462tr (by decide +kernel) c4462tl_closed c4462tr_closed
noncomputable def c4462 : VerifiedNonhalting4 := ⟨c4462M,
  GhostNGram.check_neverHalts c4462M c4462S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4462t_closed)⟩
noncomputable def c4463M : Machine 4 := unpackMachine4 15422719477
noncomputable def c4463t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xcff0fcbc3e03c403033f3c3d
noncomputable def c4463S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c4463t⟩
theorem c4463t_closed : every (GhostNGram.checkLocal c4463M c4463S 1) c4463t.values = true := by
  decide +kernel
noncomputable def c4463 : VerifiedNonhalting4 := ⟨c4463M,
  GhostNGram.check_neverHalts c4463M c4463S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4463t_closed)⟩
noncomputable def c4464M : Machine 4 := unpackMachine4 16702567477
noncomputable def c4464t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 6 0xf0f8cff03c403033f03f2
noncomputable def c4464S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c4464t⟩
theorem c4464t_closed : every (GhostNGram.checkLocal c4464M c4464S 1) c4464t.values = true := by
  decide +kernel
noncomputable def c4464 : VerifiedNonhalting4 := ⟨c4464M,
  GhostNGram.check_neverHalts c4464M c4464S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4464t_closed)⟩
noncomputable def c4465M : Machine 4 := unpackMachine4 18046567477
noncomputable def c4465tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c3e33f83f233c7cf130f83fc3ff00fc00c303033f00f1
noncomputable def c4465tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfffffffcff03fccff0ffc3c330ffffe0ff8ffef00fc3f
noncomputable def c4465t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15614) c4465tl c4465tr
noncomputable def c4465S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c4465t⟩
theorem c4465tl_closed : every (GhostNGram.checkLocal c4465M c4465S 1) c4465tl.values = true := by
  decide +kernel
theorem c4465tr_closed : every (GhostNGram.checkLocal c4465M c4465S 1) c4465tr.values = true := by
  decide +kernel
theorem c4465t_closed : every (GhostNGram.checkLocal c4465M c4465S 1) c4465t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15614) c4465tl c4465tr (by decide +kernel) c4465tl_closed c4465tr_closed
noncomputable def c4465 : VerifiedNonhalting4 := ⟨c4465M,
  GhostNGram.check_neverHalts c4465M c4465S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4465t_closed)⟩
noncomputable def c4466M : Machine 4 := unpackMachine4 18238567477
noncomputable def c4466t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3ffc3f33ff003f0f8003f00cff20fcb3f203c403033f3cfcc3c7ff2
noncomputable def c4466S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4466t⟩
theorem c4466t_closed : every (GhostNGram.checkLocal c4466M c4466S 1) c4466t.values = true := by
  decide +kernel
noncomputable def c4466 : VerifiedNonhalting4 := ⟨c4466M,
  GhostNGram.check_neverHalts c4466M c4466S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4466t_closed)⟩
noncomputable def c4467M : Machine 4 := unpackMachine4 18494567477
noncomputable def c4467t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ffcff30ffc3f03fcc3ef0f80f100c0cfc0fcbc03
noncomputable def c4467S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4467t⟩
theorem c4467t_closed : every (GhostNGram.checkLocal c4467M c4467S 1) c4467t.values = true := by
  decide +kernel
noncomputable def c4467 : VerifiedNonhalting4 := ⟨c4467M,
  GhostNGram.check_neverHalts c4467M c4467S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4467t_closed)⟩
noncomputable def c4468M : Machine 4 := unpackMachine4 18558567477
noncomputable def c4468t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3fcc3ff0fccff0fcbc3e00c0cfc03c7c03
noncomputable def c4468S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4468t⟩
theorem c4468t_closed : every (GhostNGram.checkLocal c4468M c4468S 1) c4468t.values = true := by
  decide +kernel
noncomputable def c4468 : VerifiedNonhalting4 := ⟨c4468M,
  GhostNGram.check_neverHalts c4468M c4468S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4468t_closed)⟩
noncomputable def c4469M : Machine 4 := unpackMachine4 18750567477
noncomputable def c4469t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fff0ffcfff33ffc33f0ffcff33f83f2f0fbc3100c0cfc03c7cfe
noncomputable def c4469S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4469t⟩
theorem c4469t_closed : every (GhostNGram.checkLocal c4469M c4469S 1) c4469t.values = true := by
  decide +kernel
noncomputable def c4469 : VerifiedNonhalting4 := ⟨c4469M,
  GhostNGram.check_neverHalts c4469M c4469S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4469t_closed)⟩
noncomputable def c4470M : Machine 4 := unpackMachine4 18878567477
noncomputable def c4470t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfff0cfc3f33fc3f200c0cfc03c7c3e
noncomputable def c4470S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4470t⟩
theorem c4470t_closed : every (GhostNGram.checkLocal c4470M c4470S 1) c4470t.values = true := by
  decide +kernel
noncomputable def c4470 : VerifiedNonhalting4 := ⟨c4470M,
  GhostNGram.check_neverHalts c4470M c4470S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4470t_closed)⟩
noncomputable def c4471M : Machine 4 := unpackMachine4 19006567477
noncomputable def c4471t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3ffc33f0fccff03c43f200c0cfcf3f3c3e
noncomputable def c4471S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4471t⟩
theorem c4471t_closed : every (GhostNGram.checkLocal c4471M c4471S 1) c4471t.values = true := by
  decide +kernel
noncomputable def c4471 : VerifiedNonhalting4 := ⟨c4471M,
  GhostNGram.check_neverHalts c4471M c4471S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4471t_closed)⟩
noncomputable def c4472M : Machine 4 := unpackMachine4 19134567477
noncomputable def c4472t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fffffff3ffc3f33fc3fff3fbc3e33f80f100c0cfc0fcbc33
noncomputable def c4472S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4472t⟩
theorem c4472t_closed : every (GhostNGram.checkLocal c4472M c4472S 1) c4472t.values = true := by
  decide +kernel
noncomputable def c4472 : VerifiedNonhalting4 := ⟨c4472M,
  GhostNGram.check_neverHalts c4472M c4472S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4472t_closed)⟩
noncomputable def c4473M : Machine 4 := unpackMachine4 19198567477
noncomputable def c4473t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfff0cfc3f33fc3f200c0cfc03c7c3e
noncomputable def c4473S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4473t⟩
theorem c4473t_closed : every (GhostNGram.checkLocal c4473M c4473S 1) c4473t.values = true := by
  decide +kernel
noncomputable def c4473 : VerifiedNonhalting4 := ⟨c4473M,
  GhostNGram.check_neverHalts c4473M c4473S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4473t_closed)⟩
noncomputable def c4474M : Machine 4 := unpackMachine4 20542567477
noncomputable def c4474t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ffccff0ffcffe33fbcfefff83f203c43f10ff00300fc0cfc3ff3c3e
noncomputable def c4474S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4474t⟩
theorem c4474t_closed : every (GhostNGram.checkLocal c4474M c4474S 1) c4474t.values = true := by
  decide +kernel
noncomputable def c4474 : VerifiedNonhalting4 := ⟨c4474M,
  GhostNGram.check_neverHalts c4474M c4474S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4474t_closed)⟩
noncomputable def c4475M : Machine 4 := unpackMachine4 21822575477
noncomputable def c4475tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f203c43f10f343fc00c00fc33f0ffc
noncomputable def c4475tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfff03fccff0ffcffef0f8cfef3fbffe
noncomputable def c4475t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c4475tl c4475tr
noncomputable def c4475S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4475t⟩
theorem c4475tl_closed : every (GhostNGram.checkLocal c4475M c4475S 1) c4475tl.values = true := by
  decide +kernel
theorem c4475tr_closed : every (GhostNGram.checkLocal c4475M c4475S 1) c4475tr.values = true := by
  decide +kernel
theorem c4475t_closed : every (GhostNGram.checkLocal c4475M c4475S 1) c4475t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c4475tl c4475tr (by decide +kernel) c4475tl_closed c4475tr_closed
noncomputable def c4475 : VerifiedNonhalting4 := ⟨c4475M,
  GhostNGram.check_neverHalts c4475M c4475S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4475t_closed)⟩
noncomputable def c4476M : Machine 4 := unpackMachine4 21822583477
noncomputable def c4476tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3337ccd033400dc0370cd03c7cfc00c4c3c00c3c3033f30f1
noncomputable def c4476tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfff3ffff2cfc8ff2f0f80f2c3cbfcdcf34fcdf0c83f2
noncomputable def c4476t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c4476tl c4476tr
noncomputable def c4476S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4476t⟩
theorem c4476tl_closed : every (GhostNGram.checkLocal c4476M c4476S 1) c4476tl.values = true := by
  decide +kernel
theorem c4476tr_closed : every (GhostNGram.checkLocal c4476M c4476S 1) c4476tr.values = true := by
  decide +kernel
theorem c4476t_closed : every (GhostNGram.checkLocal c4476M c4476S 1) c4476t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c4476tl c4476tr (by decide +kernel) c4476tl_closed c4476tr_closed
noncomputable def c4476 : VerifiedNonhalting4 := ⟨c4476M,
  GhostNGram.check_neverHalts c4476M c4476S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4476t_closed)⟩
noncomputable def c4477M : Machine 4 := unpackMachine4 21822599477
noncomputable def c4477t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xffcfff03ffcfefff8cff0fc83f10f34ffc00c0cfc03c7c3e
noncomputable def c4477S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4477t⟩
theorem c4477t_closed : every (GhostNGram.checkLocal c4477M c4477S 1) c4477t.values = true := by
  decide +kernel
noncomputable def c4477 : VerifiedNonhalting4 := ⟨c4477M,
  GhostNGram.check_neverHalts c4477M c4477S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4477t_closed)⟩
noncomputable def c4478M : Machine 4 := unpackMachine4 21822615477
noncomputable def c4478t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcff3fffcfef0fbf3efff80f10f34cfc00c03303ff03f2
noncomputable def c4478S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4478t⟩
theorem c4478t_closed : every (GhostNGram.checkLocal c4478M c4478S 1) c4478t.values = true := by
  decide +kernel
noncomputable def c4478 : VerifiedNonhalting4 := ⟨c4478M,
  GhostNGram.check_neverHalts c4478M c4478S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4478t_closed)⟩
noncomputable def c4479M : Machine 4 := unpackMachine4 21822623477
noncomputable def c4479tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f3c3c3cf3f3cf3c3ff000c3c30fcc0c3c
noncomputable def c4479tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30d0034c0df0343313ff3ffc00c40f1
noncomputable def c4479tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15612) c4479tll c4479tlr
noncomputable def c4479trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3cbc32fcc80f20f34fcdfc34ccdf337fcd
noncomputable def c4479trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff33ffcff3fffcfeffcbc3efcfbffe
noncomputable def c4479tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c4479trl c4479trr
noncomputable def c4479t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3853) c4479tl c4479tr
noncomputable def c4479S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c4479t⟩
theorem c4479tll_closed : every (GhostNGram.checkLocal c4479M c4479S 1) c4479tll.values = true := by
  decide +kernel
theorem c4479tlr_closed : every (GhostNGram.checkLocal c4479M c4479S 1) c4479tlr.values = true := by
  decide +kernel
theorem c4479tl_closed : every (GhostNGram.checkLocal c4479M c4479S 1) c4479tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15612) c4479tll c4479tlr (by decide +kernel) c4479tll_closed c4479tlr_closed
theorem c4479trl_closed : every (GhostNGram.checkLocal c4479M c4479S 1) c4479trl.values = true := by
  decide +kernel
theorem c4479trr_closed : every (GhostNGram.checkLocal c4479M c4479S 1) c4479trr.values = true := by
  decide +kernel
theorem c4479tr_closed : every (GhostNGram.checkLocal c4479M c4479S 1) c4479tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c4479trl c4479trr (by decide +kernel) c4479trl_closed c4479trr_closed
theorem c4479t_closed : every (GhostNGram.checkLocal c4479M c4479S 1) c4479t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3853) c4479tl c4479tr (by decide +kernel) c4479tl_closed c4479tr_closed
noncomputable def c4479 : VerifiedNonhalting4 := ⟨c4479M,
  GhostNGram.check_neverHalts c4479M c4479S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4479t_closed)⟩
noncomputable def c4480M : Machine 4 := unpackMachine4 21822631477
noncomputable def c4480t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33fcffff3f83f2f0fbffe0f34ffc03c4ff000c0cf033f0332
noncomputable def c4480S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4480t⟩
theorem c4480t_closed : every (GhostNGram.checkLocal c4480M c4480S 1) c4480t.values = true := by
  decide +kernel
noncomputable def c4480 : VerifiedNonhalting4 := ⟨c4480M,
  GhostNGram.check_neverHalts c4480M c4480S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4480t_closed)⟩
noncomputable def c4481M : Machine 4 := unpackMachine4 21822655477
noncomputable def c4481t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xcff0fcbc3e03c403033f03fd
noncomputable def c4481S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c4481t⟩
theorem c4481t_closed : every (GhostNGram.checkLocal c4481M c4481S 1) c4481t.values = true := by
  decide +kernel
noncomputable def c4481 : VerifiedNonhalting4 := ⟨c4481M,
  GhostNGram.check_neverHalts c4481M c4481S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4481t_closed)⟩
noncomputable def c4482M : Machine 4 := unpackMachine4 21822663477
noncomputable def c4482tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fd3ff7c3d33f7cfdf0c40f100c0cfc3ff03f1
noncomputable def c4482tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffcff0ffcffff3fbffe0fcbc3e33f8cff
noncomputable def c4482t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c4482tl c4482tr
noncomputable def c4482S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c4482t⟩
theorem c4482tl_closed : every (GhostNGram.checkLocal c4482M c4482S 1) c4482tl.values = true := by
  decide +kernel
theorem c4482tr_closed : every (GhostNGram.checkLocal c4482M c4482S 1) c4482tr.values = true := by
  decide +kernel
theorem c4482t_closed : every (GhostNGram.checkLocal c4482M c4482S 1) c4482t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c4482tl c4482tr (by decide +kernel) c4482tl_closed c4482tr_closed
noncomputable def c4482 : VerifiedNonhalting4 := ⟨c4482M,
  GhostNGram.check_neverHalts c4482M c4482S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4482t_closed)⟩
noncomputable def c4483M : Machine 4 := unpackMachine4 21822671477
noncomputable def c4483t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfff33fc3ff3ff8cfef3fbffe0fc83f10ff4ffc00c0cfc03c7c3e
noncomputable def c4483S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4483t⟩
theorem c4483t_closed : every (GhostNGram.checkLocal c4483M c4483S 1) c4483t.values = true := by
  decide +kernel
noncomputable def c4483 : VerifiedNonhalting4 := ⟨c4483M,
  GhostNGram.check_neverHalts c4483M c4483S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4483t_closed)⟩
noncomputable def c4484M : Machine 4 := unpackMachine4 21822679477
noncomputable def c4484t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xcff0fcbc3e03c403033f03fd
noncomputable def c4484S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c4484t⟩
theorem c4484t_closed : every (GhostNGram.checkLocal c4484M c4484S 1) c4484t.values = true := by
  decide +kernel
noncomputable def c4484 : VerifiedNonhalting4 := ⟨c4484M,
  GhostNGram.check_neverHalts c4484M c4484S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4484t_closed)⟩
noncomputable def c4485M : Machine 4 := unpackMachine4 21822695477
noncomputable def c4485t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcff3fffcfe0fcbc3efff80f10fc4cfc00c03f03ff03fd
noncomputable def c4485S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4485t⟩
theorem c4485t_closed : every (GhostNGram.checkLocal c4485M c4485S 1) c4485t.values = true := by
  decide +kernel
noncomputable def c4485 : VerifiedNonhalting4 := ⟨c4485M,
  GhostNGram.check_neverHalts c4485M c4485S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4485t_closed)⟩
noncomputable def c4486M : Machine 4 := unpackMachine4 21822703477
noncomputable def c4486t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33fcffff0fbcfefff83f10ff4ffc00c0cfc03c43f2
noncomputable def c4486S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4486t⟩
theorem c4486t_closed : every (GhostNGram.checkLocal c4486M c4486S 1) c4486t.values = true := by
  decide +kernel
noncomputable def c4486 : VerifiedNonhalting4 := ⟨c4486M,
  GhostNGram.check_neverHalts c4486M c4486S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4486t_closed)⟩
noncomputable def c4487M : Machine 4 := unpackMachine4 21822711477
noncomputable def c4487t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcff3fffc3ef3fbffe03c43fd00c0cfc3ff03f2
noncomputable def c4487S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4487t⟩
theorem c4487t_closed : every (GhostNGram.checkLocal c4487M c4487S 1) c4487t.values = true := by
  decide +kernel
noncomputable def c4487 : VerifiedNonhalting4 := ⟨c4487M,
  GhostNGram.check_neverHalts c4487M c4487S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4487t_closed)⟩
noncomputable def c4488M : Machine 4 := unpackMachine4 23166567477
noncomputable def c4488tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3e03c43f230f83fc00c00fc33f0ffc
noncomputable def c4488tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfff03fccff0fffffef3f83fe3ff83c3
noncomputable def c4488t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c4488tl c4488tr
noncomputable def c4488S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4488t⟩
theorem c4488tl_closed : every (GhostNGram.checkLocal c4488M c4488S 1) c4488tl.values = true := by
  decide +kernel
theorem c4488tr_closed : every (GhostNGram.checkLocal c4488M c4488S 1) c4488tr.values = true := by
  decide +kernel
theorem c4488t_closed : every (GhostNGram.checkLocal c4488M c4488S 1) c4488t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c4488tl c4488tr (by decide +kernel) c4488tl_closed c4488tr_closed
noncomputable def c4488 : VerifiedNonhalting4 := ⟨c4488M,
  GhostNGram.check_neverHalts c4488M c4488S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4488t_closed)⟩
noncomputable def c4489M : Machine 4 := unpackMachine4 23294567477
noncomputable def c4489t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcff3fffffef3f83fe0f0c3f2f0f8ffc00c0cfc03c40fe
noncomputable def c4489S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4489t⟩
theorem c4489t_closed : every (GhostNGram.checkLocal c4489M c4489S 1) c4489t.values = true := by
  decide +kernel
noncomputable def c4489 : VerifiedNonhalting4 := ⟨c4489M,
  GhostNGram.check_neverHalts c4489M c4489S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4489t_closed)⟩
noncomputable def c4490M : Machine 4 := unpackMachine4 23358567477
noncomputable def c4490t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xffcfff03ffffe0f0ccfff3f83f2f0f8ffc00c0cfc03c43fe
noncomputable def c4490S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4490t⟩
theorem c4490t_closed : every (GhostNGram.checkLocal c4490M c4490S 1) c4490t.values = true := by
  decide +kernel
noncomputable def c4490 : VerifiedNonhalting4 := ⟨c4490M,
  GhostNGram.check_neverHalts c4490M c4490S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4490t_closed)⟩
noncomputable def c4491M : Machine 4 := unpackMachine4 23486567477
noncomputable def c4491t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33fcffffffbcfe0ff83c3f0f80f10fc8cfc00c03303ff3f3e
noncomputable def c4491S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4491t⟩
theorem c4491t_closed : every (GhostNGram.checkLocal c4491M c4491S 1) c4491t.values = true := by
  decide +kernel
noncomputable def c4491 : VerifiedNonhalting4 := ⟨c4491M,
  GhostNGram.check_neverHalts c4491M c4491S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4491t_closed)⟩
noncomputable def c4492M : Machine 4 := unpackMachine4 23550567477
noncomputable def c4492tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf31fcff03ffcffff3f0fc000c03f3c0c3f033fc
noncomputable def c4492tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f0fe3c0fbf03e3c3f80ff2033c803f23cfc8fff2
noncomputable def c4492tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c4492tll c4492tlr
noncomputable def c4492trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30ff3fffbfffe03f0c0ffe0cff8f3fefcff83ffe
noncomputable def c4492trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xffffc3fff3fffff3fffc3fc33ff3cffc0fff
noncomputable def c4492tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61695) c4492trl c4492trr
noncomputable def c4492t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1022) c4492tl c4492tr
noncomputable def c4492S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x3f3c3f00), (unpackWindows 4 3 2 0xfcf0c0), c4492t⟩
theorem c4492tll_closed : every (GhostNGram.checkLocal c4492M c4492S 2) c4492tll.values = true := by
  decide +kernel
theorem c4492tlr_closed : every (GhostNGram.checkLocal c4492M c4492S 2) c4492tlr.values = true := by
  decide +kernel
theorem c4492tl_closed : every (GhostNGram.checkLocal c4492M c4492S 2) c4492tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c4492tll c4492tlr (by decide +kernel) c4492tll_closed c4492tlr_closed
theorem c4492trl_closed : every (GhostNGram.checkLocal c4492M c4492S 2) c4492trl.values = true := by
  decide +kernel
theorem c4492trr_closed : every (GhostNGram.checkLocal c4492M c4492S 2) c4492trr.values = true := by
  decide +kernel
theorem c4492tr_closed : every (GhostNGram.checkLocal c4492M c4492S 2) c4492tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61695) c4492trl c4492trr (by decide +kernel) c4492trl_closed c4492trr_closed
theorem c4492t_closed : every (GhostNGram.checkLocal c4492M c4492S 2) c4492t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1022) c4492tl c4492tr (by decide +kernel) c4492tl_closed c4492tr_closed
noncomputable def c4492 : VerifiedNonhalting4 := ⟨c4492M,
  GhostNGram.check_neverHalts c4492M c4492S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4492t_closed)⟩
noncomputable def c4493M : Machine 4 := unpackMachine4 23678567477
noncomputable def c4493t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfff0f0ccff000c3fefff8303fcf83f2f0f8ffc00c0cfc03c7cfe
noncomputable def c4493S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4493t⟩
theorem c4493t_closed : every (GhostNGram.checkLocal c4493M c4493S 1) c4493t.values = true := by
  decide +kernel
noncomputable def c4493 : VerifiedNonhalting4 := ⟨c4493M,
  GhostNGram.check_neverHalts c4493M c4493S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4493t_closed)⟩
noncomputable def c4494M : Machine 4 := unpackMachine4 23806567477
noncomputable def c4494t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33fcfff0ffbffe0fcc3f2f0f8ffc00c0cfc03c7cfe
noncomputable def c4494S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4494t⟩
theorem c4494t_closed : every (GhostNGram.checkLocal c4494M c4494S 1) c4494t.values = true := by
  decide +kernel
noncomputable def c4494 : VerifiedNonhalting4 := ⟨c4494M,
  GhostNGram.check_neverHalts c4494M c4494S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4494t_closed)⟩
noncomputable def c4495M : Machine 4 := unpackMachine4 23934567477
noncomputable def c4495t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfff33fc3fffff83fe3ff83f333f83f2f0f8ffc00c0cfc03c7cfe
noncomputable def c4495S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4495t⟩
theorem c4495t_closed : every (GhostNGram.checkLocal c4495M c4495S 1) c4495t.values = true := by
  decide +kernel
noncomputable def c4495 : VerifiedNonhalting4 := ⟨c4495M,
  GhostNGram.check_neverHalts c4495M c4495S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4495t_closed)⟩
noncomputable def c4496M : Machine 4 := unpackMachine4 23998567477
noncomputable def c4496t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33fcfff0ffbffe0fcc3f2f0f8ffc00c0cfc03c7cfe
noncomputable def c4496S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4496t⟩
theorem c4496t_closed : every (GhostNGram.checkLocal c4496M c4496S 1) c4496t.values = true := by
  decide +kernel
noncomputable def c4496 : VerifiedNonhalting4 := ⟨c4496M,
  GhostNGram.check_neverHalts c4496M c4496S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4496t_closed)⟩
noncomputable def c4497M : Machine 4 := unpackMachine4 24126567477
noncomputable def c4497t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33fcffffffbcfe0ff83f30fc80f10fc4cfc00c03f03ff3c3e
noncomputable def c4497S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4497t⟩
theorem c4497t_closed : every (GhostNGram.checkLocal c4497M c4497S 1) c4497t.values = true := by
  decide +kernel
noncomputable def c4497 : VerifiedNonhalting4 := ⟨c4497M,
  GhostNGram.check_neverHalts c4497M c4497S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4497t_closed)⟩
noncomputable def c4498M : Machine 4 := unpackMachine4 24190567477
noncomputable def c4498t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcff3fffffef3f83fe0fcc3f10fc8ffc00c0cfc03c7c3e
noncomputable def c4498S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4498t⟩
theorem c4498t_closed : every (GhostNGram.checkLocal c4498M c4498S 1) c4498t.values = true := by
  decide +kernel
noncomputable def c4498 : VerifiedNonhalting4 := ⟨c4498M,
  GhostNGram.check_neverHalts c4498M c4498S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4498t_closed)⟩
noncomputable def c4499M : Machine 4 := unpackMachine4 24254567477
noncomputable def c4499t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33fcfff0ffbffe0fcc3f2f0f8ffc00c0cfc03c7cfe
noncomputable def c4499S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4499t⟩
theorem c4499t_closed : every (GhostNGram.checkLocal c4499M c4499S 1) c4499t.values = true := by
  decide +kernel
noncomputable def c4499 : VerifiedNonhalting4 := ⟨c4499M,
  GhostNGram.check_neverHalts c4499M c4499S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4499t_closed)⟩
noncomputable def c4500M : Machine 4 := unpackMachine4 24318567477
noncomputable def c4500t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33fcfff0ffbffe0fcc3f2f0f8ffc00c0cfc03c7cfe
noncomputable def c4500S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4500t⟩
theorem c4500t_closed : every (GhostNGram.checkLocal c4500M c4500S 1) c4500t.values = true := by
  decide +kernel
noncomputable def c4500 : VerifiedNonhalting4 := ⟨c4500M,
  GhostNGram.check_neverHalts c4500M c4500S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4500t_closed)⟩
noncomputable def c4501M : Machine 4 := unpackMachine4 24446567477
noncomputable def c4501tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3e03c43f230f83fc00c00fc33f0ffc
noncomputable def c4501tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffccff0ffc3c3f3f8ffefff80ff
noncomputable def c4501t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c4501tl c4501tr
noncomputable def c4501S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4501t⟩
theorem c4501tl_closed : every (GhostNGram.checkLocal c4501M c4501S 1) c4501tl.values = true := by
  decide +kernel
theorem c4501tr_closed : every (GhostNGram.checkLocal c4501M c4501S 1) c4501tr.values = true := by
  decide +kernel
theorem c4501t_closed : every (GhostNGram.checkLocal c4501M c4501S 1) c4501t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c4501tl c4501tr (by decide +kernel) c4501tl_closed c4501tr_closed
noncomputable def c4501 : VerifiedNonhalting4 := ⟨c4501M,
  GhostNGram.check_neverHalts c4501M c4501S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4501t_closed)⟩
noncomputable def c4502M : Machine 4 := unpackMachine4 24574567477
noncomputable def c4502t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xffcfff0f0c3fefff8cff03f83f2f0f8ffc00c0cfc03c7cfe
noncomputable def c4502S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4502t⟩
theorem c4502t_closed : every (GhostNGram.checkLocal c4502M c4502S 1) c4502t.values = true := by
  decide +kernel
noncomputable def c4502 : VerifiedNonhalting4 := ⟨c4502M,
  GhostNGram.check_neverHalts c4502M c4502S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4502t_closed)⟩
noncomputable def c4503M : Machine 4 := unpackMachine4 24638567477
noncomputable def c4503t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ff3ffc0fffff83c333fc3f2f0f8ffc00c0cfc03c7cfe
noncomputable def c4503S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4503t⟩
theorem c4503t_closed : every (GhostNGram.checkLocal c4503M c4503S 1) c4503t.values = true := by
  decide +kernel
noncomputable def c4503 : VerifiedNonhalting4 := ⟨c4503M,
  GhostNGram.check_neverHalts c4503M c4503S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4503t_closed)⟩
noncomputable def c4504M : Machine 4 := unpackMachine4 24766567477
noncomputable def c4504t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xffcfff0f0fcfefff8cfff0f80f10fc8cfc00c03303ff3f3e
noncomputable def c4504S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4504t⟩
theorem c4504t_closed : every (GhostNGram.checkLocal c4504M c4504S 1) c4504t.values = true := by
  decide +kernel
noncomputable def c4504 : VerifiedNonhalting4 := ⟨c4504M,
  GhostNGram.check_neverHalts c4504M c4504S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4504t_closed)⟩
noncomputable def c4505M : Machine 4 := unpackMachine4 24830567477
noncomputable def c4505tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3c0fbf03e3cfc80cf200fc8fff203cc7f3fcffff030fc000c03f3cfc3f000f1
noncomputable def c4505tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3ffffffff03ffcf3fffcffc3fff00ffcf0fffc3fc0fc3fcffbfffe0c3fc33ff
noncomputable def c4505t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258302) c4505tl c4505tr
noncomputable def c4505S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x3f3c3f00), (unpackWindows 4 3 2 0xfcf0c0), c4505t⟩
theorem c4505tl_closed : every (GhostNGram.checkLocal c4505M c4505S 2) c4505tl.values = true := by
  decide +kernel
theorem c4505tr_closed : every (GhostNGram.checkLocal c4505M c4505S 2) c4505tr.values = true := by
  decide +kernel
theorem c4505t_closed : every (GhostNGram.checkLocal c4505M c4505S 2) c4505t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258302) c4505tl c4505tr (by decide +kernel) c4505tl_closed c4505tr_closed
noncomputable def c4505 : VerifiedNonhalting4 := ⟨c4505M,
  GhostNGram.check_neverHalts c4505M c4505S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4505t_closed)⟩
noncomputable def c4506M : Machine 4 := unpackMachine4 24958567477
noncomputable def c4506t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfff33fc3ff0c0fffe000c3c3fcf83f2f0f8ffc00c0cfc03c7cfe
noncomputable def c4506S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4506t⟩
theorem c4506t_closed : every (GhostNGram.checkLocal c4506M c4506S 1) c4506t.values = true := by
  decide +kernel
noncomputable def c4506 : VerifiedNonhalting4 := ⟨c4506M,
  GhostNGram.check_neverHalts c4506M c4506S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4506t_closed)⟩
noncomputable def c4507M : Machine 4 := unpackMachine4 25086567477
noncomputable def c4507t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xffcffffff83f333fc3f2f0f8ffc00c0cfc03c7cfe
noncomputable def c4507S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4507t⟩
theorem c4507t_closed : every (GhostNGram.checkLocal c4507M c4507S 1) c4507t.values = true := by
  decide +kernel
noncomputable def c4507 : VerifiedNonhalting4 := ⟨c4507M,
  GhostNGram.check_neverHalts c4507M c4507S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4507t_closed)⟩
noncomputable def c4508M : Machine 4 := unpackMachine4 25214567477
noncomputable def c4508t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xffcfff0fccffefff8cff33f83f2f0f8ffc00c0cfc03c7cfe
noncomputable def c4508S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4508t⟩
theorem c4508t_closed : every (GhostNGram.checkLocal c4508M c4508S 1) c4508t.values = true := by
  decide +kernel
noncomputable def c4508 : VerifiedNonhalting4 := ⟨c4508M,
  GhostNGram.check_neverHalts c4508M c4508S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4508t_closed)⟩
noncomputable def c4509M : Machine 4 := unpackMachine4 25278567477
noncomputable def c4509t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xffcffffff83f333fc3f2f0f8ffc00c0cfc03c7cfe
noncomputable def c4509S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4509t⟩
theorem c4509t_closed : every (GhostNGram.checkLocal c4509M c4509S 1) c4509t.values = true := by
  decide +kernel
noncomputable def c4509 : VerifiedNonhalting4 := ⟨c4509M,
  GhostNGram.check_neverHalts c4509M c4509S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4509t_closed)⟩
noncomputable def c4510M : Machine 4 := unpackMachine4 25406567477
noncomputable def c4510t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xffcfff0fcfcfefff8cff0fc80f10fc4cfc00c03f03ff3c3e
noncomputable def c4510S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4510t⟩
theorem c4510t_closed : every (GhostNGram.checkLocal c4510M c4510S 1) c4510t.values = true := by
  decide +kernel
noncomputable def c4510 : VerifiedNonhalting4 := ⟨c4510M,
  GhostNGram.check_neverHalts c4510M c4510S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4510t_closed)⟩
noncomputable def c4511M : Machine 4 := unpackMachine4 25470567477
noncomputable def c4511t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ff3ffc3f3f3fbffe33fc3f10fc8ffc00c0cfc03c7c3e
noncomputable def c4511S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4511t⟩
theorem c4511t_closed : every (GhostNGram.checkLocal c4511M c4511S 1) c4511t.values = true := by
  decide +kernel
noncomputable def c4511 : VerifiedNonhalting4 := ⟨c4511M,
  GhostNGram.check_neverHalts c4511M c4511S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4511t_closed)⟩
noncomputable def c4512M : Machine 4 := unpackMachine4 25534567477
noncomputable def c4512t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xffcffffff83f333fc3f2f0f8ffc00c0cfc03c7cfe
noncomputable def c4512S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4512t⟩
theorem c4512t_closed : every (GhostNGram.checkLocal c4512M c4512S 1) c4512t.values = true := by
  decide +kernel
noncomputable def c4512 : VerifiedNonhalting4 := ⟨c4512M,
  GhostNGram.check_neverHalts c4512M c4512S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4512t_closed)⟩
noncomputable def c4513M : Machine 4 := unpackMachine4 25598567477
noncomputable def c4513t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xffcffffff83f333fc3f2f0f8ffc00c0cfc03c7cfe
noncomputable def c4513S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4513t⟩
theorem c4513t_closed : every (GhostNGram.checkLocal c4513M c4513S 1) c4513t.values = true := by
  decide +kernel
noncomputable def c4513 : VerifiedNonhalting4 := ⟨c4513M,
  GhostNGram.check_neverHalts c4513M c4513S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4513t_closed)⟩
noncomputable def c4514M : Machine 4 := unpackMachine4 1284967497
noncomputable def c4514tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3c40f1c3c4cf1c3f0cfc00c303003f3cfc
noncomputable def c4514tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0f3f3bfce303c3cecfc8ff2ffcb3ce
noncomputable def c4514t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c4514tl c4514tr
noncomputable def c4514S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4514t⟩
theorem c4514tl_closed : every (GhostNGram.checkLocal c4514M c4514S 1) c4514tl.values = true := by
  decide +kernel
theorem c4514tr_closed : every (GhostNGram.checkLocal c4514M c4514S 1) c4514tr.values = true := by
  decide +kernel
theorem c4514t_closed : every (GhostNGram.checkLocal c4514M c4514S 1) c4514t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c4514tl c4514tr (by decide +kernel) c4514tl_closed c4514tr_closed
noncomputable def c4514 : VerifiedNonhalting4 := ⟨c4514M,
  GhostNGram.check_neverHalts c4514M c4514S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4514t_closed)⟩
noncomputable def c4515M : Machine 4 := unpackMachine4 1288199497
noncomputable def c4515tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc334cf1f3c40cdf3f00f100c303033f30f1
noncomputable def c4515tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0f3f3bfce003c3cecfc8ff2ffcb3ce
noncomputable def c4515t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c4515tl c4515tr
noncomputable def c4515S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4515t⟩
theorem c4515tl_closed : every (GhostNGram.checkLocal c4515M c4515S 1) c4515tl.values = true := by
  decide +kernel
theorem c4515tr_closed : every (GhostNGram.checkLocal c4515M c4515S 1) c4515tr.values = true := by
  decide +kernel
theorem c4515t_closed : every (GhostNGram.checkLocal c4515M c4515S 1) c4515t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c4515tl c4515tr (by decide +kernel) c4515tl_closed c4515tr_closed
noncomputable def c4515 : VerifiedNonhalting4 := ⟨c4515M,
  GhostNGram.check_neverHalts c4515M c4515S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4515t_closed)⟩
noncomputable def c4516M : Machine 4 := unpackMachine4 1288215497
noncomputable def c4516tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf13c3c430fcf0fc3cff00f3f03f30f03c00330000c3c0300ccc3ccf0
noncomputable def c4516tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf30f3fc3c3fce00fc833ce3c03ccccd30f34c0cd3cfc4fff103334cfcd
noncomputable def c4516t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3313) c4516tl c4516tr
noncomputable def c4516S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0xf0c0), c4516t⟩
theorem c4516tl_closed : every (GhostNGram.checkLocal c4516M c4516S 2) c4516tl.values = true := by
  decide +kernel
theorem c4516tr_closed : every (GhostNGram.checkLocal c4516M c4516S 2) c4516tr.values = true := by
  decide +kernel
theorem c4516t_closed : every (GhostNGram.checkLocal c4516M c4516S 2) c4516t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3313) c4516tl c4516tr (by decide +kernel) c4516tl_closed c4516tr_closed
noncomputable def c4516 : VerifiedNonhalting4 := ⟨c4516M,
  GhostNGram.check_neverHalts c4516M c4516S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4516t_closed)⟩
noncomputable def c4517M : Machine 4 := unpackMachine4 1288263497
noncomputable def c4517tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30f40fd00f4cf1f3c703d03c4c31f0c4cfc00c3030f3f30f1
noncomputable def c4517tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3fcef03f3cef3383ce3f380cec338ff20fcb3f2ffc8cce
noncomputable def c4517t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c4517tl c4517tr
noncomputable def c4517S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4517t⟩
theorem c4517tl_closed : every (GhostNGram.checkLocal c4517M c4517S 1) c4517tl.values = true := by
  decide +kernel
theorem c4517tr_closed : every (GhostNGram.checkLocal c4517M c4517S 1) c4517tr.values = true := by
  decide +kernel
theorem c4517t_closed : every (GhostNGram.checkLocal c4517M c4517S 1) c4517t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c4517tl c4517tr (by decide +kernel) c4517tl_closed c4517tr_closed
noncomputable def c4517 : VerifiedNonhalting4 := ⟨c4517M,
  GhostNGram.check_neverHalts c4517M c4517S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4517t_closed)⟩
noncomputable def c4518M : Machine 4 := unpackMachine4 1288279497
noncomputable def c4518tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3f4cf1f3c40fdf3f00f100c303033f30f1
noncomputable def c4518tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0f3f3bfce303c3cecfc8ff2ffcb3ce
noncomputable def c4518t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c4518tl c4518tr
noncomputable def c4518S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4518t⟩
theorem c4518tl_closed : every (GhostNGram.checkLocal c4518M c4518S 1) c4518tl.values = true := by
  decide +kernel
theorem c4518tr_closed : every (GhostNGram.checkLocal c4518M c4518S 1) c4518tr.values = true := by
  decide +kernel
theorem c4518t_closed : every (GhostNGram.checkLocal c4518M c4518S 1) c4518t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c4518tl c4518tr (by decide +kernel) c4518tl_closed c4518tr_closed
noncomputable def c4518 : VerifiedNonhalting4 := ⟨c4518M,
  GhostNGram.check_neverHalts c4518M c4518S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4518t_closed)⟩
noncomputable def c4519M : Machine 4 := unpackMachine4 1288295497
noncomputable def c4519tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x11143eafaa84450000e2f0003beafaa83b5001beaa1114006faa83b50fabeaa00038003694000f598da51114000018000000000600ed400001800000facc600003806faa8
noncomputable def c4519tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x1a888df5ba18a2237d6e862888003ba101da000ee85a888003ba101da37d6e840005663281000037d6674ed455f58cc445157d62f0ed40df58cc0000000ca0400055f599d
noncomputable def c4519tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1173614450876) c4519tll c4519tlr
noncomputable def c4519trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x6538200013194e09a8555f57dd8a1437d5f7407555f57dd8a1557d5f7628500037dd01d437d5f7407500037dd6a2357d6e86288d5f5ba16a14000df75a850df57dd
noncomputable def c4519trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x6a22fabd15e288beaf45701dafacd03da88806f4578a2201bd15d1143eb754601da000103d1140077546000efadd4d8ed400775463b50fadd51a288800040f
noncomputable def c4519tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 940012854) c4519trl c4519trr
noncomputable def c4519t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 31899736993) c4519tl c4519tr
noncomputable def c4519S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0xabea37d5f59beaf00df598c0018000), (unpackWindows 7 3 5 0x11445a8880ed445076a00038000), c4519t⟩
theorem c4519tll_closed : every (GhostNGram.checkLocal c4519M c4519S 2) c4519tll.values = true := by
  decide +kernel
theorem c4519tlr_closed : every (GhostNGram.checkLocal c4519M c4519S 2) c4519tlr.values = true := by
  decide +kernel
theorem c4519tl_closed : every (GhostNGram.checkLocal c4519M c4519S 2) c4519tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1173614450876) c4519tll c4519tlr (by decide +kernel) c4519tll_closed c4519tlr_closed
theorem c4519trl_closed : every (GhostNGram.checkLocal c4519M c4519S 2) c4519trl.values = true := by
  decide +kernel
theorem c4519trr_closed : every (GhostNGram.checkLocal c4519M c4519S 2) c4519trr.values = true := by
  decide +kernel
theorem c4519tr_closed : every (GhostNGram.checkLocal c4519M c4519S 2) c4519tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 940012854) c4519trl c4519trr (by decide +kernel) c4519trl_closed c4519trr_closed
theorem c4519t_closed : every (GhostNGram.checkLocal c4519M c4519S 2) c4519t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 31899736993) c4519tl c4519tr (by decide +kernel) c4519tl_closed c4519tr_closed
noncomputable def c4519 : VerifiedNonhalting4 := ⟨c4519M,
  GhostNGram.check_neverHalts c4519M c4519S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4519t_closed)⟩
noncomputable def c4520M : Machine 4 := unpackMachine4 1288311497
noncomputable def c4520t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf03cfceff3bff20fc8ff20f380fd33c7cf1f3f0030c0c0cfc03c70fd
noncomputable def c4520S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4520t⟩
theorem c4520t_closed : every (GhostNGram.checkLocal c4520M c4520S 1) c4520t.values = true := by
  decide +kernel
noncomputable def c4520 : VerifiedNonhalting4 := ⟨c4520M,
  GhostNGram.check_neverHalts c4520M c4520S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4520t_closed)⟩
noncomputable def c4521M : Machine 4 := unpackMachine4 1291391497
noncomputable def c4521tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc33403233c7cf10337cfc03c4c3000c303033f30f1
noncomputable def c4521tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fcef03c3cecf38fce00380cecfc8ff2ffcb0ce
noncomputable def c4521t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c4521tl c4521tr
noncomputable def c4521S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4521t⟩
theorem c4521tl_closed : every (GhostNGram.checkLocal c4521M c4521S 1) c4521tl.values = true := by
  decide +kernel
theorem c4521tr_closed : every (GhostNGram.checkLocal c4521M c4521S 1) c4521tr.values = true := by
  decide +kernel
theorem c4521t_closed : every (GhostNGram.checkLocal c4521M c4521S 1) c4521t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c4521tl c4521tr (by decide +kernel) c4521tl_closed c4521tr_closed
noncomputable def c4521 : VerifiedNonhalting4 := ⟨c4521M,
  GhostNGram.check_neverHalts c4521M c4521S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4521t_closed)⟩
noncomputable def c4522M : Machine 4 := unpackMachine4 1291399497
noncomputable def c4522tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc33403233c7cf10337cfc03c4c3000c303033f30f1
noncomputable def c4522tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fc0fcf38fceff380cec33bff2cfc8ff200383ce
noncomputable def c4522t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c4522tl c4522tr
noncomputable def c4522S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4522t⟩
theorem c4522tl_closed : every (GhostNGram.checkLocal c4522M c4522S 1) c4522tl.values = true := by
  decide +kernel
theorem c4522tr_closed : every (GhostNGram.checkLocal c4522M c4522S 1) c4522tr.values = true := by
  decide +kernel
theorem c4522t_closed : every (GhostNGram.checkLocal c4522M c4522S 1) c4522t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c4522tl c4522tr (by decide +kernel) c4522tl_closed c4522tr_closed
noncomputable def c4522 : VerifiedNonhalting4 := ⟨c4522M,
  GhostNGram.check_neverHalts c4522M c4522S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4522t_closed)⟩
noncomputable def c4523M : Machine 4 := unpackMachine4 1291415497
noncomputable def c4523tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x37bd8e977e43ef63a5df919bd8e977e43b363a5df936f500039d001f63a5df936cd8e977e43b2001d2e800038003794641001d2e8208380001800000000060108380001803bd400006036c80074ba0
noncomputable def c4523tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x82100000e09904000038266d83a5f3040760e97cc13ed83a5f3077b60e97cc166de01cfaa40778003ea93ede01cfaa4ec80e97ca18210000e8759040003a1ddb203a5f2877b78073ea9
noncomputable def c4523tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 12929) c4523tll c4523tlr
noncomputable def c4523trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xdb3639f58f8fbd8e7d63e01f639f58fb7bdd2f9db2000e01f58f8ecd8e7d63e3ef74be76c8ecdd2f9db2db374be76c8003d2f9db264100001038ec8000040e01f74be76c99bdd2f9db2
noncomputable def c4523trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x66de01d157f7b7807455f01de000143d9b60073876ded801ce1d8fb7807455f01d8000e1db7b652f9dc2db20000d138fb652f9dc2def639f58f807652f9dc266d94be7708fb60073876
noncomputable def c4523tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1768870630974) c4523trl c4523trr
noncomputable def c4523t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 414594) c4523tl c4523tr
noncomputable def c4523S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0xe9700e801cc0018000), (unpackWindows 20 3 5 0xdef6cdecfbded9b3b3603ef6c81d90dedecdbcfb780efded8cdb0fb600ec641104200038000), c4523t⟩
theorem c4523tll_closed : every (GhostNGram.checkLocal c4523M c4523S 2) c4523tll.values = true := by
  decide +kernel
theorem c4523tlr_closed : every (GhostNGram.checkLocal c4523M c4523S 2) c4523tlr.values = true := by
  decide +kernel
theorem c4523tl_closed : every (GhostNGram.checkLocal c4523M c4523S 2) c4523tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 12929) c4523tll c4523tlr (by decide +kernel) c4523tll_closed c4523tlr_closed
theorem c4523trl_closed : every (GhostNGram.checkLocal c4523M c4523S 2) c4523trl.values = true := by
  decide +kernel
theorem c4523trr_closed : every (GhostNGram.checkLocal c4523M c4523S 2) c4523trr.values = true := by
  decide +kernel
theorem c4523tr_closed : every (GhostNGram.checkLocal c4523M c4523S 2) c4523tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1768870630974) c4523trl c4523trr (by decide +kernel) c4523trl_closed c4523trr_closed
theorem c4523t_closed : every (GhostNGram.checkLocal c4523M c4523S 2) c4523t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 414594) c4523tl c4523tr (by decide +kernel) c4523tl_closed c4523tr_closed
noncomputable def c4523 : VerifiedNonhalting4 := ⟨c4523M,
  GhostNGram.check_neverHalts c4523M c4523S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4523t_closed)⟩
noncomputable def c4524M : Machine 4 := unpackMachine4 1291463497
noncomputable def c4524tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc3f403230f4cf1f3c40fd03c7cfcf0c4c3000c303033f30f1
noncomputable def c4524tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xff3bc0fcf3bcce0f38fcec33b00e033bff2cfc8ff20038cce
noncomputable def c4524t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c4524tl c4524tr
noncomputable def c4524S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4524t⟩
theorem c4524tl_closed : every (GhostNGram.checkLocal c4524M c4524S 1) c4524tl.values = true := by
  decide +kernel
theorem c4524tr_closed : every (GhostNGram.checkLocal c4524M c4524S 1) c4524tr.values = true := by
  decide +kernel
theorem c4524t_closed : every (GhostNGram.checkLocal c4524M c4524S 1) c4524t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c4524tl c4524tr (by decide +kernel) c4524tl_closed c4524tr_closed
noncomputable def c4524 : VerifiedNonhalting4 := ⟨c4524M,
  GhostNGram.check_neverHalts c4524M c4524S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4524t_closed)⟩
noncomputable def c4525M : Machine 4 := unpackMachine4 1291471497
noncomputable def c4525tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x32c0c80fd33c7cf1c3f7cfc03c4c3000c303033f30f1
noncomputable def c4525tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xff3bc0f0f3b3ce3f38c0e033bff2cfc8ff2003b0ce
noncomputable def c4525t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c4525tl c4525tr
noncomputable def c4525S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4525t⟩
theorem c4525tl_closed : every (GhostNGram.checkLocal c4525M c4525S 1) c4525tl.values = true := by
  decide +kernel
theorem c4525tr_closed : every (GhostNGram.checkLocal c4525M c4525S 1) c4525tr.values = true := by
  decide +kernel
theorem c4525t_closed : every (GhostNGram.checkLocal c4525M c4525S 1) c4525t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c4525tl c4525tr (by decide +kernel) c4525tl_closed c4525tr_closed
noncomputable def c4525 : VerifiedNonhalting4 := ⟨c4525M,
  GhostNGram.check_neverHalts c4525M c4525S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4525t_closed)⟩
noncomputable def c4526M : Machine 4 := unpackMachine4 1291479497
noncomputable def c4526tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3f403233c7cf103f7cfc03c4c3000c303033f30f1
noncomputable def c4526tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x303fc0fcf38fceff380cec33bff2cfc8ff200383ce
noncomputable def c4526t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c4526tl c4526tr
noncomputable def c4526S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4526t⟩
theorem c4526tl_closed : every (GhostNGram.checkLocal c4526M c4526S 1) c4526tl.values = true := by
  decide +kernel
theorem c4526tr_closed : every (GhostNGram.checkLocal c4526M c4526S 1) c4526tr.values = true := by
  decide +kernel
theorem c4526t_closed : every (GhostNGram.checkLocal c4526M c4526S 1) c4526t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c4526tl c4526tr (by decide +kernel) c4526tl_closed c4526tr_closed
noncomputable def c4526 : VerifiedNonhalting4 := ⟨c4526M,
  GhostNGram.check_neverHalts c4526M c4526S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4526t_closed)⟩
noncomputable def c4527M : Machine 4 := unpackMachine4 1291495497
noncomputable def c4527tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x760eb7cc101de000faa5ea98003ea90000000ca0407d8eb77e47ab63addf919040003a9d532001d6e8000380037943b2001d6e80ef5000018000000000602083800018054d400006036f500039d4
noncomputable def c4527tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x3ede01d557d5b7807555f01de000143c07600038767a98000e1d9ea9800050f000e01f58f8003d6f9db2dbd55be76c8ec8000040e64100000e0800000653825320000103b6f5007d64e
noncomputable def c4527t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2106160020673) c4527tl c4527tr
noncomputable def c4527S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x1d6e01d40018000), (unpackWindows 14 3 5 0x1ead80fb7aa6a640ec82b6f3ede03bdea600ecdbd4c8200038000), c4527t⟩
theorem c4527tl_closed : every (GhostNGram.checkLocal c4527M c4527S 2) c4527tl.values = true := by
  decide +kernel
theorem c4527tr_closed : every (GhostNGram.checkLocal c4527M c4527S 2) c4527tr.values = true := by
  decide +kernel
theorem c4527t_closed : every (GhostNGram.checkLocal c4527M c4527S 2) c4527t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2106160020673) c4527tl c4527tr (by decide +kernel) c4527tl_closed c4527tr_closed
noncomputable def c4527 : VerifiedNonhalting4 := ⟨c4527M,
  GhostNGram.check_neverHalts c4527M c4527S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4527t_closed)⟩
noncomputable def c4528M : Machine 4 := unpackMachine4 1291511497
noncomputable def c4528tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3f403233c7cf103f7cfc03c4c3000c303033f30f1
noncomputable def c4528tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fcef03c3cecf38fce00380cecfc8ff2ffcb0ce
noncomputable def c4528t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c4528tl c4528tr
noncomputable def c4528S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4528t⟩
theorem c4528tl_closed : every (GhostNGram.checkLocal c4528M c4528S 1) c4528tl.values = true := by
  decide +kernel
theorem c4528tr_closed : every (GhostNGram.checkLocal c4528M c4528S 1) c4528tr.values = true := by
  decide +kernel
theorem c4528t_closed : every (GhostNGram.checkLocal c4528M c4528S 1) c4528t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c4528tl c4528tr (by decide +kernel) c4528tl_closed c4528tr_closed
noncomputable def c4528 : VerifiedNonhalting4 := ⟨c4528M,
  GhostNGram.check_neverHalts c4528M c4528S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4528t_closed)⟩
noncomputable def c4529M : Machine 4 := unpackMachine4 1422567497
noncomputable def c4529tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcf2f3c8cf103c70f1f3c4cfcf3f003c00c3030f0f3031
noncomputable def c4529tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33f0cf300fc03f03f3ce3f3bff2cfc8ff20f3bfce
noncomputable def c4529t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c4529tl c4529tr
noncomputable def c4529S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4529t⟩
theorem c4529tl_closed : every (GhostNGram.checkLocal c4529M c4529S 1) c4529tl.values = true := by
  decide +kernel
theorem c4529tr_closed : every (GhostNGram.checkLocal c4529M c4529S 1) c4529tr.values = true := by
  decide +kernel
theorem c4529t_closed : every (GhostNGram.checkLocal c4529M c4529S 1) c4529t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c4529tl c4529tr (by decide +kernel) c4529tl_closed c4529tr_closed
noncomputable def c4529 : VerifiedNonhalting4 := ⟨c4529M,
  GhostNGram.check_neverHalts c4529M c4529S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4529t_closed)⟩
noncomputable def c4530M : Machine 4 := unpackMachine4 2062567497
noncomputable def c4530tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfcb3f2c3c4cf1f3c7cfcf0c403c00c303033f00f1
noncomputable def c4530tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33f0cf30cf00ff03f3ce3f3bcceffc8cce0f3bfce
noncomputable def c4530t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c4530tl c4530tr
noncomputable def c4530S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4530t⟩
theorem c4530tl_closed : every (GhostNGram.checkLocal c4530M c4530S 1) c4530tl.values = true := by
  decide +kernel
theorem c4530tr_closed : every (GhostNGram.checkLocal c4530M c4530S 1) c4530tr.values = true := by
  decide +kernel
theorem c4530t_closed : every (GhostNGram.checkLocal c4530M c4530S 1) c4530t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c4530tl c4530tr (by decide +kernel) c4530tl_closed c4530tr_closed
noncomputable def c4530 : VerifiedNonhalting4 := ⟨c4530M,
  GhostNGram.check_neverHalts c4530M c4530S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4530t_closed)⟩
noncomputable def c4531M : Machine 4 := unpackMachine4 1556967497
noncomputable def c4531tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c3c403f2cc3f000f1c03c70f3c33cf3003c000c3c03003cf030fc
noncomputable def c4531tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf00f3033c30030cf0f33c30000f000330fc833ceccf38c003
noncomputable def c4531t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197618) c4531tl c4531tr
noncomputable def c4531S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0x3f30ccc00), c4531t⟩
theorem c4531tl_closed : every (GhostNGram.checkLocal c4531M c4531S 2) c4531tl.values = true := by
  decide +kernel
theorem c4531tr_closed : every (GhostNGram.checkLocal c4531M c4531S 2) c4531tr.values = true := by
  decide +kernel
theorem c4531t_closed : every (GhostNGram.checkLocal c4531M c4531S 2) c4531t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197618) c4531tl c4531tr (by decide +kernel) c4531tl_closed c4531tr_closed
noncomputable def c4531 : VerifiedNonhalting4 := ⟨c4531M,
  GhostNGram.check_neverHalts c4531M c4531S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4531t_closed)⟩
noncomputable def c4532M : Machine 4 := unpackMachine4 1684967497
noncomputable def c4532t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c03c03f20cf3833c30c3f000f1000c3c03003cf0f0f1
noncomputable def c4532S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0xf0c0), c4532t⟩
theorem c4532t_closed : every (GhostNGram.checkLocal c4532M c4532S 2) c4532t.values = true := by
  decide +kernel
noncomputable def c4532 : VerifiedNonhalting4 := ⟨c4532M,
  GhostNGram.check_neverHalts c4532M c4532S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4532t_closed)⟩
noncomputable def c4533M : Machine 4 := unpackMachine4 1812967497
noncomputable def c4533tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3cfc003c7cff003cf030fcf30c3cf30000c3c030030c3c3f0
noncomputable def c4533tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xfc0f3fc3c33c30ff0cf00f03c3833ce3f3c4fff100fc83fce
noncomputable def c4533t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61681) c4533tl c4533tr
noncomputable def c4533S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 3 3 2 0xf0c0), c4533t⟩
theorem c4533tl_closed : every (GhostNGram.checkLocal c4533M c4533S 2) c4533tl.values = true := by
  decide +kernel
theorem c4533tr_closed : every (GhostNGram.checkLocal c4533M c4533S 2) c4533tr.values = true := by
  decide +kernel
theorem c4533t_closed : every (GhostNGram.checkLocal c4533M c4533S 2) c4533t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61681) c4533tl c4533tr (by decide +kernel) c4533tl_closed c4533tr_closed
noncomputable def c4533 : VerifiedNonhalting4 := ⟨c4533M,
  GhostNGram.check_neverHalts c4533M c4533S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4533t_closed)⟩
noncomputable def c4534M : Machine 4 := unpackMachine4 2004967497
noncomputable def c4534tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c430fc3c3f3f0fc0fcf0ff3c000c3c03003cf3ff3c
noncomputable def c4534tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc03cf3f3fcfccf00f3cf3bf3cefc3c403f20cf3833f3
noncomputable def c4534t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61681) c4534tl c4534tr
noncomputable def c4534S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c4534t⟩
theorem c4534tl_closed : every (GhostNGram.checkLocal c4534M c4534S 2) c4534tl.values = true := by
  decide +kernel
theorem c4534tr_closed : every (GhostNGram.checkLocal c4534M c4534S 2) c4534tr.values = true := by
  decide +kernel
theorem c4534t_closed : every (GhostNGram.checkLocal c4534M c4534S 2) c4534t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61681) c4534tl c4534tr (by decide +kernel) c4534tl_closed c4534tr_closed
noncomputable def c4534 : VerifiedNonhalting4 := ⟨c4534M,
  GhostNGram.check_neverHalts c4534M c4534S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4534t_closed)⟩
noncomputable def c4535M : Machine 4 := unpackMachine4 2196967497
noncomputable def c4535tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xfc3c403f2003c7ff3c0c3f0f0f1cfcf3cf3c0fcf3c03c000c3c03003cf0ff3c
noncomputable def c4535tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf0cffc33ff3f3ccfccf3f33c03cf033fc0cff3ceccf38f3cecc0cc33f3
noncomputable def c4535t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13262) c4535tl c4535tr
noncomputable def c4535S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0xfcfcc3f00), c4535t⟩
theorem c4535tl_closed : every (GhostNGram.checkLocal c4535M c4535S 2) c4535tl.values = true := by
  decide +kernel
theorem c4535tr_closed : every (GhostNGram.checkLocal c4535M c4535S 2) c4535tr.values = true := by
  decide +kernel
theorem c4535t_closed : every (GhostNGram.checkLocal c4535M c4535S 2) c4535t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13262) c4535tl c4535tr (by decide +kernel) c4535tl_closed c4535tr_closed
noncomputable def c4535 : VerifiedNonhalting4 := ⟨c4535M,
  GhostNGram.check_neverHalts c4535M c4535S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4535t_closed)⟩
noncomputable def c4536M : Machine 4 := unpackMachine4 2452967497
noncomputable def c4536tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c3c430fc0f3f000f1f0fc3cff0000c3c03003cc00f3c
noncomputable def c4536tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xff0f0cfcc3ff33c03c0fce3ffc403f20cf383fce
noncomputable def c4536t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3313) c4536tl c4536tr
noncomputable def c4536S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0xf0c0), c4536t⟩
theorem c4536tl_closed : every (GhostNGram.checkLocal c4536M c4536S 2) c4536tl.values = true := by
  decide +kernel
theorem c4536tr_closed : every (GhostNGram.checkLocal c4536M c4536S 2) c4536tr.values = true := by
  decide +kernel
theorem c4536t_closed : every (GhostNGram.checkLocal c4536M c4536S 2) c4536t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3313) c4536tl c4536tr (by decide +kernel) c4536tl_closed c4536tr_closed
noncomputable def c4536 : VerifiedNonhalting4 := ⟨c4536M,
  GhostNGram.check_neverHalts c4536M c4536S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4536t_closed)⟩
noncomputable def c4537M : Machine 4 := unpackMachine4 2516967497
noncomputable def c4537tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfcb00f13c3c703fccc3f003fc003c4cf3c03cf30f3cc00f00030f00c0003c300f030fc
noncomputable def c4537tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xcfcf03f3f0fcf3033c00cfc033c30cfccfcf30330cfcf33ce30fc833ce0c0ccf00f
noncomputable def c4537t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197618) c4537tl c4537tr
noncomputable def c4537S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0x3f30ccc00), c4537t⟩
theorem c4537tl_closed : every (GhostNGram.checkLocal c4537M c4537S 2) c4537tl.values = true := by
  decide +kernel
theorem c4537tr_closed : every (GhostNGram.checkLocal c4537M c4537S 2) c4537tr.values = true := by
  decide +kernel
theorem c4537t_closed : every (GhostNGram.checkLocal c4537M c4537S 2) c4537t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197618) c4537tl c4537tr (by decide +kernel) c4537tl_closed c4537tr_closed
noncomputable def c4537 : VerifiedNonhalting4 := ⟨c4537M,
  GhostNGram.check_neverHalts c4537M c4537S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4537t_closed)⟩
noncomputable def c4538M : Machine 4 := unpackMachine4 1304191497
noncomputable def c4538t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf00f03c3403f20cf3800f1000c3c0300c3f0f0f1
noncomputable def c4538S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0xf0c0), c4538t⟩
theorem c4538t_closed : every (GhostNGram.checkLocal c4538M c4538S 2) c4538t.values = true := by
  decide +kernel
noncomputable def c4538 : VerifiedNonhalting4 := ⟨c4538M,
  GhostNGram.check_neverHalts c4538M c4538S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4538t_closed)⟩
noncomputable def c4539M : Machine 4 := unpackMachine4 1304215497
noncomputable def c4539tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c7cff00c3f03cfcf30c3cf30000c3c030030c3c3f0
noncomputable def c4539tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xff0f0ff38f00f3f03c03f23f3c4fff103c3433ce
noncomputable def c4539t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61681) c4539tl c4539tr
noncomputable def c4539S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 3 3 2 0xf0c0), c4539t⟩
theorem c4539tl_closed : every (GhostNGram.checkLocal c4539M c4539S 2) c4539tl.values = true := by
  decide +kernel
theorem c4539tr_closed : every (GhostNGram.checkLocal c4539M c4539S 2) c4539tr.values = true := by
  decide +kernel
theorem c4539t_closed : every (GhostNGram.checkLocal c4539M c4539S 2) c4539t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61681) c4539tl c4539tr (by decide +kernel) c4539tl_closed c4539tr_closed
noncomputable def c4539 : VerifiedNonhalting4 := ⟨c4539M,
  GhostNGram.check_neverHalts c4539M c4539S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4539t_closed)⟩
noncomputable def c4540M : Machine 4 := unpackMachine4 1304231497
noncomputable def c4540tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf13c3c430fcf3fc03ff00f3f03cf0f0fc03f30000c3c0300c3c033f0
noncomputable def c4540tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c03cff0f00fc833ce0ff380c3200cc803cd03c340ccd03f340f32
noncomputable def c4540t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65521) c4540tl c4540tr
noncomputable def c4540S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0xf0c0), c4540t⟩
theorem c4540tl_closed : every (GhostNGram.checkLocal c4540M c4540S 2) c4540tl.values = true := by
  decide +kernel
theorem c4540tr_closed : every (GhostNGram.checkLocal c4540M c4540S 2) c4540tr.values = true := by
  decide +kernel
theorem c4540t_closed : every (GhostNGram.checkLocal c4540M c4540S 2) c4540t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65521) c4540tl c4540tr (by decide +kernel) c4540tl_closed c4540tr_closed
noncomputable def c4540 : VerifiedNonhalting4 := ⟨c4540M,
  GhostNGram.check_neverHalts c4540M c4540S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4540t_closed)⟩
noncomputable def c4541M : Machine 4 := unpackMachine4 1304271497
noncomputable def c4541tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfcf4f0f1fc3c40f3d3c3f3f0fc000c3c0300c3f000f1
noncomputable def c4541tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc03cf3cefcf38f00f3cfcbf3f2ffcf403f20cfc833ce
noncomputable def c4541t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65341) c4541tl c4541tr
noncomputable def c4541S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c4541t⟩
theorem c4541tl_closed : every (GhostNGram.checkLocal c4541M c4541S 2) c4541tl.values = true := by
  decide +kernel
theorem c4541tr_closed : every (GhostNGram.checkLocal c4541M c4541S 2) c4541tr.values = true := by
  decide +kernel
theorem c4541t_closed : every (GhostNGram.checkLocal c4541M c4541S 2) c4541t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65341) c4541tl c4541tr (by decide +kernel) c4541tl_closed c4541tr_closed
noncomputable def c4541 : VerifiedNonhalting4 := ⟨c4541M,
  GhostNGram.check_neverHalts c4541M c4541S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4541t_closed)⟩
noncomputable def c4542M : Machine 4 := unpackMachine4 1304303497
noncomputable def c4542t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3fc3c3fce3c03c03f23ffc40f3d0cf38f0f10f3f000f1f3fc00030f00c3c3f00c3f00cf1
noncomputable def c4542S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0xf0c0), c4542t⟩
theorem c4542t_closed : every (GhostNGram.checkLocal c4542M c4542S 2) c4542t.values = true := by
  decide +kernel
noncomputable def c4542 : VerifiedNonhalting4 := ⟨c4542M,
  GhostNGram.check_neverHalts c4542M c4542S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4542t_closed)⟩
noncomputable def c4543M : Machine 4 := unpackMachine4 1307391497
noncomputable def c4543t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcf38f00f030c803f203c3800f13c3c43f30000c3c0300c3f00ccd
noncomputable def c4543S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0x3c3f00), (unpackWindows 3 3 2 0xf0c0), c4543t⟩
theorem c4543t_closed : every (GhostNGram.checkLocal c4543M c4543S 2) c4543t.values = true := by
  decide +kernel
noncomputable def c4543 : VerifiedNonhalting4 := ⟨c4543M,
  GhostNGram.check_neverHalts c4543M c4543S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4543t_closed)⟩
noncomputable def c4544M : Machine 4 := unpackMachine4 1307399497
noncomputable def c4544tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x7b50000db71b0c8077aa8843201deaa00038eeaac8000e000da501040077aa800000000600ed4000018043500000601edc8077aa8
noncomputable def c4544tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x7b603bd61960868003ba100203bd6e840f68ef5865000175560740768003ba18410000db700078ef56dc0000000ca05a868003ba1
noncomputable def c4544tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1856499627740) c4544tll c4544tlr
noncomputable def c4544trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x7b5001dd4d9b080eeaca284203bab288003807753600003baa4780f68eeaca284203bd6194000006538200017548e09ed80eeaca2
noncomputable def c4544trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x842001dd15c0f680774577b6001dd15db0800774576a1a000103e086800040f841001dd4d80005eb77c201da000103c0080eea457
noncomputable def c4544tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1856500102454) c4544trl c4544trr
noncomputable def c4544t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1857589041253) c4544tl c4544tr
noncomputable def c4544S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x771dea3ba80018000), (unpackWindows 14 3 5 0x210836107b60004000781ed821ad434076c2086c10f6a00038000), c4544t⟩
theorem c4544tll_closed : every (GhostNGram.checkLocal c4544M c4544S 2) c4544tll.values = true := by
  decide +kernel
theorem c4544tlr_closed : every (GhostNGram.checkLocal c4544M c4544S 2) c4544tlr.values = true := by
  decide +kernel
theorem c4544tl_closed : every (GhostNGram.checkLocal c4544M c4544S 2) c4544tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1856499627740) c4544tll c4544tlr (by decide +kernel) c4544tll_closed c4544tlr_closed
theorem c4544trl_closed : every (GhostNGram.checkLocal c4544M c4544S 2) c4544trl.values = true := by
  decide +kernel
theorem c4544trr_closed : every (GhostNGram.checkLocal c4544M c4544S 2) c4544trr.values = true := by
  decide +kernel
theorem c4544tr_closed : every (GhostNGram.checkLocal c4544M c4544S 2) c4544tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1856500102454) c4544trl c4544trr (by decide +kernel) c4544trl_closed c4544trr_closed
theorem c4544t_closed : every (GhostNGram.checkLocal c4544M c4544S 2) c4544t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1857589041253) c4544tl c4544tr (by decide +kernel) c4544tl_closed c4544tr_closed
noncomputable def c4544 : VerifiedNonhalting4 := ⟨c4544M,
  GhostNGram.check_neverHalts c4544M c4544S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4544t_closed)⟩
noncomputable def c4545M : Machine 4 := unpackMachine4 1307415497
noncomputable def c4545tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf3f000f1f0fc3cff00c3f03f30f03c00330000c3c0300ccc3ccf0
noncomputable def c4545tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3cc3cff0f0cf383fce3c03c0c3200fc8fff1033c4f3f1033340f0e
noncomputable def c4545t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61681) c4545tl c4545tr
noncomputable def c4545S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0xf0c0), c4545t⟩
theorem c4545tl_closed : every (GhostNGram.checkLocal c4545M c4545S 2) c4545tl.values = true := by
  decide +kernel
theorem c4545tr_closed : every (GhostNGram.checkLocal c4545M c4545S 2) c4545tr.values = true := by
  decide +kernel
theorem c4545t_closed : every (GhostNGram.checkLocal c4545M c4545S 2) c4545t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61681) c4545tl c4545tr (by decide +kernel) c4545tl_closed c4545tr_closed
noncomputable def c4545 : VerifiedNonhalting4 := ⟨c4545M,
  GhostNGram.check_neverHalts c4545M c4545S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4545t_closed)⟩
noncomputable def c4546M : Machine 4 := unpackMachine4 1307431497
noncomputable def c4546tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf13c3c430fcf3fc03ff00f3f03cf0f0fc03f30000c3c0300c3c033f0
noncomputable def c4546tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c03cff0f03c3833ce0ff38033203cc80fcd0333403cd030c803f2
noncomputable def c4546t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65521) c4546tl c4546tr
noncomputable def c4546S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0xf0c0), c4546t⟩
theorem c4546tl_closed : every (GhostNGram.checkLocal c4546M c4546S 2) c4546tl.values = true := by
  decide +kernel
theorem c4546tr_closed : every (GhostNGram.checkLocal c4546M c4546S 2) c4546tr.values = true := by
  decide +kernel
theorem c4546t_closed : every (GhostNGram.checkLocal c4546M c4546S 2) c4546t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65521) c4546tl c4546tr (by decide +kernel) c4546tl_closed c4546tr_closed
noncomputable def c4546 : VerifiedNonhalting4 := ⟨c4546M,
  GhostNGram.check_neverHalts c4546M c4546S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4546t_closed)⟩
noncomputable def c4547M : Machine 4 := unpackMachine4 1307463497
noncomputable def c4547t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3c03c33ce0ff3803f2033f40c3203c38fff13c3c4f3f10c3f00030f00c03f30003c43f3d
noncomputable def c4547S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x3f3c3f00), (unpackWindows 3 3 2 0xf0c0), c4547t⟩
theorem c4547t_closed : every (GhostNGram.checkLocal c4547M c4547S 2) c4547t.values = true := by
  decide +kernel
noncomputable def c4547 : VerifiedNonhalting4 := ⟨c4547M,
  GhostNGram.check_neverHalts c4547M c4547S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4547t_closed)⟩
noncomputable def c4548M : Machine 4 := unpackMachine4 1307471497
noncomputable def c4548tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xfff13c3c4fcf10f3f3cff00c3f000f10fcc03c30f3cc03030000c3c030f30c3c3f0
noncomputable def c4548tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xff0f3c03cfc0f0cf380f0e0fc383fce03038000e0c0380c32033f4003200fc83c0e
noncomputable def c4548t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 253) c4548tl c4548tr
noncomputable def c4548S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 3 3 2 0xf0c0), c4548t⟩
theorem c4548tl_closed : every (GhostNGram.checkLocal c4548M c4548S 2) c4548tl.values = true := by
  decide +kernel
theorem c4548tr_closed : every (GhostNGram.checkLocal c4548M c4548S 2) c4548tr.values = true := by
  decide +kernel
theorem c4548t_closed : every (GhostNGram.checkLocal c4548M c4548S 2) c4548t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 253) c4548tl c4548tr (by decide +kernel) c4548tl_closed c4548tr_closed
noncomputable def c4548 : VerifiedNonhalting4 := ⟨c4548M,
  GhostNGram.check_neverHalts c4548M c4548S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4548t_closed)⟩
noncomputable def c4549M : Machine 4 := unpackMachine4 1307479497
noncomputable def c4549tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x6c50000db7231400036dc000e3baab2231c8077aa8000f7adeae10d400036dc047201deaa01140077aa8437201deaa10d4000018000000000600ed40000180000e000da51b1c8077aa8
noncomputable def c4549tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x1188ef58e56c623bd63940088ef58e56a1a3bd63962868ef58e543623bd6395a868003ba18a1a000ee8400056f589d0000000ca040005d5589d01da000ee840088ef5ba1
noncomputable def c4549tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 74103871196) c4549tll c4549tlr
noncomputable def c4549trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x38077536435001dd4d9b188eeaca243623bab2881188eeaca28c623bab289a868eeaca28a1a3bab2880005d5238200000194e0800056ee38200003baa4780088eeaca2
noncomputable def c4549trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x2318807745700237add15c11880774578a1a01dd15d0d880774576c6201dd15da86800040f8a1a000103c0005eb77466c5001dd4da314007753601da000103c0088eea457
noncomputable def c4549tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 74088674614) c4549trl c4549trr
noncomputable def c4549t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2411774040293) c4549tl c4549tr
noncomputable def c4549S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x2f5b80771dea3ba80018000), (unpackWindows 14 3 5 0x2318b631046286c4008c50d6a1a03b63143628045086a00038000), c4549t⟩
theorem c4549tll_closed : every (GhostNGram.checkLocal c4549M c4549S 2) c4549tll.values = true := by
  decide +kernel
theorem c4549tlr_closed : every (GhostNGram.checkLocal c4549M c4549S 2) c4549tlr.values = true := by
  decide +kernel
theorem c4549tl_closed : every (GhostNGram.checkLocal c4549M c4549S 2) c4549tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 74103871196) c4549tll c4549tlr (by decide +kernel) c4549tll_closed c4549tlr_closed
theorem c4549trl_closed : every (GhostNGram.checkLocal c4549M c4549S 2) c4549trl.values = true := by
  decide +kernel
theorem c4549trr_closed : every (GhostNGram.checkLocal c4549M c4549S 2) c4549trr.values = true := by
  decide +kernel
theorem c4549tr_closed : every (GhostNGram.checkLocal c4549M c4549S 2) c4549tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 74088674614) c4549trl c4549trr (by decide +kernel) c4549trl_closed c4549trr_closed
theorem c4549t_closed : every (GhostNGram.checkLocal c4549M c4549S 2) c4549t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2411774040293) c4549tl c4549tr (by decide +kernel) c4549tl_closed c4549tr_closed
noncomputable def c4549 : VerifiedNonhalting4 := ⟨c4549M,
  GhostNGram.check_neverHalts c4549M c4549S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4549t_closed)⟩
noncomputable def c4550M : Machine 4 := unpackMachine4 1307511497
noncomputable def c4550tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf0f10c3f03cfc003c7c3f0000c3c0300fcc3cff0
noncomputable def c4550tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3fc3c3fce3c03c0f0e033f40c3200fc833ce
noncomputable def c4550t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65521) c4550tl c4550tr
noncomputable def c4550S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0xf0c0), c4550t⟩
theorem c4550tl_closed : every (GhostNGram.checkLocal c4550M c4550S 2) c4550tl.values = true := by
  decide +kernel
theorem c4550tr_closed : every (GhostNGram.checkLocal c4550M c4550S 2) c4550tr.values = true := by
  decide +kernel
theorem c4550t_closed : every (GhostNGram.checkLocal c4550M c4550S 2) c4550t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65521) c4550tl c4550tr (by decide +kernel) c4550tl_closed c4550tr_closed
noncomputable def c4550 : VerifiedNonhalting4 := ⟨c4550M,
  GhostNGram.check_neverHalts c4550M c4550S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4550t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part193
