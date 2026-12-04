import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part177
noncomputable def c737M : Machine 4 := unpackMachine4 8555045297
noncomputable def c737t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0f30f8033003cc0200c000c03c7c02
noncomputable def c737S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c737t⟩
theorem c737t_closed : every (GhostNGram.checkLocal c737M c737S 1) c737t.values = true := by
  decide +kernel
noncomputable def c737 : VerifiedNonhalting4 := ⟨c737M,
  GhostNGram.check_neverHalts c737M c737S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c737t_closed)⟩
noncomputable def c738M : Machine 4 := unpackMachine4 8619045297
noncomputable def c738t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c0ff0ccc0fc0ccc3e00ccc33c3c7c0c03c700c00c000c3033c02
noncomputable def c738S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c738t⟩
theorem c738t_closed : every (GhostNGram.checkLocal c738M c738S 1) c738t.values = true := by
  decide +kernel
noncomputable def c738 : VerifiedNonhalting4 := ⟨c738M,
  GhostNGram.check_neverHalts c738M c738S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c738t_closed)⟩
noncomputable def c739M : Machine 4 := unpackMachine4 8811045297
noncomputable def c739t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc0f30f803303c40300033c02
noncomputable def c739S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c739t⟩
theorem c739t_closed : every (GhostNGram.checkLocal c739M c739S 1) c739t.values = true := by
  decide +kernel
noncomputable def c739 : VerifiedNonhalting4 := ⟨c739M,
  GhostNGram.check_neverHalts c739M c739S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c739t_closed)⟩
noncomputable def c740M : Machine 4 := unpackMachine4 8875045297
noncomputable def c740t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc0f3c3c03330f8f3e0ccff0203080f100c000cf00bcc2
noncomputable def c740S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c740t⟩
theorem c740t_closed : every (GhostNGram.checkLocal c740M c740S 1) c740t.values = true := by
  decide +kernel
noncomputable def c740 : VerifiedNonhalting4 := ⟨c740M,
  GhostNGram.check_neverHalts c740M c740S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c740t_closed)⟩
noncomputable def c741M : Machine 4 := unpackMachine4 8939045297
noncomputable def c741t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0f00cc0f30fcfc0200c000c03c4c3e
noncomputable def c741S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c741t⟩
theorem c741t_closed : every (GhostNGram.checkLocal c741M c741S 1) c741t.values = true := by
  decide +kernel
noncomputable def c741 : VerifiedNonhalting4 := ⟨c741M,
  GhostNGram.check_neverHalts c741M c741S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c741t_closed)⟩
noncomputable def c742M : Machine 4 := unpackMachine4 7723045337
noncomputable def c742t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 6 0x30f8c0f03c40300033c02
noncomputable def c742S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c742t⟩
theorem c742t_closed : every (GhostNGram.checkLocal c742M c742S 1) c742t.values = true := by
  decide +kernel
noncomputable def c742 : VerifiedNonhalting4 := ⟨c742M,
  GhostNGram.check_neverHalts c742M c742S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c742t_closed)⟩
noncomputable def c743M : Machine 4 := unpackMachine4 7723045357
noncomputable def c743t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0ff008c3e003c0f100c000c00c4c02
noncomputable def c743S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c743t⟩
theorem c743t_closed : every (GhostNGram.checkLocal c743M c743S 1) c743t.values = true := by
  decide +kernel
noncomputable def c743 : VerifiedNonhalting4 := ⟨c743M,
  GhostNGram.check_neverHalts c743M c743S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c743t_closed)⟩
noncomputable def c744M : Machine 4 := unpackMachine4 7787045377
noncomputable def c744t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303cc3e000c00200c000c03c7c02
noncomputable def c744S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c744t⟩
theorem c744t_closed : every (GhostNGram.checkLocal c744M c744S 1) c744t.values = true := by
  decide +kernel
noncomputable def c744 : VerifiedNonhalting4 := ⟨c744M,
  GhostNGram.check_neverHalts c744M c744S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c744t_closed)⟩
noncomputable def c745M : Machine 4 := unpackMachine4 7851045377
noncomputable def c745t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf303fc0230f800303c400200c000c00c4c02
noncomputable def c745S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c745t⟩
theorem c745t_closed : every (GhostNGram.checkLocal c745M c745S 1) c745t.values = true := by
  decide +kernel
noncomputable def c745 : VerifiedNonhalting4 := ⟨c745M,
  GhostNGram.check_neverHalts c745M c745S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c745t_closed)⟩
noncomputable def c746M : Machine 4 := unpackMachine4 7915045377
noncomputable def c746t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303cc3e000c00200c000c03c7c02
noncomputable def c746S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c746t⟩
theorem c746t_closed : every (GhostNGram.checkLocal c746M c746S 1) c746t.values = true := by
  decide +kernel
noncomputable def c746 : VerifiedNonhalting4 := ⟨c746M,
  GhostNGram.check_neverHalts c746M c746S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c746t_closed)⟩
noncomputable def c747M : Machine 4 := unpackMachine4 7979045377
noncomputable def c747t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303cc3e000c00200c000c03c7c02
noncomputable def c747S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c747t⟩
theorem c747t_closed : every (GhostNGram.checkLocal c747M c747S 1) c747t.values = true := by
  decide +kernel
noncomputable def c747 : VerifiedNonhalting4 := ⟨c747M,
  GhostNGram.check_neverHalts c747M c747S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c747t_closed)⟩
noncomputable def c748M : Machine 4 := unpackMachine4 8107045377
noncomputable def c748t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303cc3e000c00200c000c03c7c02
noncomputable def c748S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c748t⟩
theorem c748t_closed : every (GhostNGram.checkLocal c748M c748S 1) c748t.values = true := by
  decide +kernel
noncomputable def c748 : VerifiedNonhalting4 := ⟨c748M,
  GhostNGram.check_neverHalts c748M c748S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c748t_closed)⟩
noncomputable def c749M : Machine 4 := unpackMachine4 8171045377
noncomputable def c749t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf303fc0230f800303c400200c000c00c4c02
noncomputable def c749S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c749t⟩
theorem c749t_closed : every (GhostNGram.checkLocal c749M c749S 1) c749t.values = true := by
  decide +kernel
noncomputable def c749 : VerifiedNonhalting4 := ⟨c749M,
  GhostNGram.check_neverHalts c749M c749S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c749t_closed)⟩
noncomputable def c750M : Machine 4 := unpackMachine4 8235045377
noncomputable def c750t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303cc3e000c00200c000c03c7c02
noncomputable def c750S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c750t⟩
theorem c750t_closed : every (GhostNGram.checkLocal c750M c750S 1) c750t.values = true := by
  decide +kernel
noncomputable def c750 : VerifiedNonhalting4 := ⟨c750M,
  GhostNGram.check_neverHalts c750M c750S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c750t_closed)⟩
noncomputable def c751M : Machine 4 := unpackMachine4 8299045377
noncomputable def c751t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303cc3e000c00200c000c03c7c02
noncomputable def c751S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c751t⟩
theorem c751t_closed : every (GhostNGram.checkLocal c751M c751S 1) c751t.values = true := by
  decide +kernel
noncomputable def c751 : VerifiedNonhalting4 := ⟨c751M,
  GhostNGram.check_neverHalts c751M c751S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c751t_closed)⟩
noncomputable def c752M : Machine 4 := unpackMachine4 8491045377
noncomputable def c752t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0ff008c3e00cc0f100c000c30c4002
noncomputable def c752S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c752t⟩
theorem c752t_closed : every (GhostNGram.checkLocal c752M c752S 1) c752t.values = true := by
  decide +kernel
noncomputable def c752 : VerifiedNonhalting4 := ⟨c752M,
  GhostNGram.check_neverHalts c752M c752S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c752t_closed)⟩
noncomputable def c753M : Machine 4 := unpackMachine4 8555045377
noncomputable def c753t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303cc3e00cc00f0008c0200c000c03c7c02
noncomputable def c753S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c753t⟩
theorem c753t_closed : every (GhostNGram.checkLocal c753M c753S 1) c753t.values = true := by
  decide +kernel
noncomputable def c753 : VerifiedNonhalting4 := ⟨c753M,
  GhostNGram.check_neverHalts c753M c753S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c753t_closed)⟩
noncomputable def c754M : Machine 4 := unpackMachine4 8619045377
noncomputable def c754tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf008002300bc0c00c000c30300f1
noncomputable def c754tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03c00f303cc3330fbc3e00cfc33
noncomputable def c754t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c754tl c754tr
noncomputable def c754S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c754t⟩
theorem c754tl_closed : every (GhostNGram.checkLocal c754M c754S 1) c754tl.values = true := by
  decide +kernel
theorem c754tr_closed : every (GhostNGram.checkLocal c754M c754S 1) c754tr.values = true := by
  decide +kernel
theorem c754t_closed : every (GhostNGram.checkLocal c754M c754S 1) c754t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c754tl c754tr (by decide +kernel) c754tl_closed c754tr_closed
noncomputable def c754 : VerifiedNonhalting4 := ⟨c754M,
  GhostNGram.check_neverHalts c754M c754S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c754t_closed)⟩
noncomputable def c755M : Machine 4 := unpackMachine4 8747045377
noncomputable def c755tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0203c43f10008c0c00c00f00033c0c
noncomputable def c755tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03c00f303ccfe00f8c3ef0f8033
noncomputable def c755t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c755tl c755tr
noncomputable def c755S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c755t⟩
theorem c755tl_closed : every (GhostNGram.checkLocal c755M c755S 1) c755tl.values = true := by
  decide +kernel
theorem c755tr_closed : every (GhostNGram.checkLocal c755M c755S 1) c755tr.values = true := by
  decide +kernel
theorem c755t_closed : every (GhostNGram.checkLocal c755M c755S 1) c755t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c755tl c755tr (by decide +kernel) c755tl_closed c755tr_closed
noncomputable def c755 : VerifiedNonhalting4 := ⟨c755M,
  GhostNGram.check_neverHalts c755M c755S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c755t_closed)⟩
noncomputable def c756M : Machine 4 := unpackMachine4 8811045377
noncomputable def c756t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303cc3e00cc00200c000c03c7c02
noncomputable def c756S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c756t⟩
theorem c756t_closed : every (GhostNGram.checkLocal c756M c756S 1) c756t.values = true := by
  decide +kernel
noncomputable def c756 : VerifiedNonhalting4 := ⟨c756M,
  GhostNGram.check_neverHalts c756M c756S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c756t_closed)⟩
noncomputable def c757M : Machine 4 := unpackMachine4 8875045377
noncomputable def c757t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x303cf0f00ccc3e3cf8333030bc02fc080f100c000c000bcc2
noncomputable def c757S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c757t⟩
theorem c757t_closed : every (GhostNGram.checkLocal c757M c757S 1) c757t.values = true := by
  decide +kernel
noncomputable def c757 : VerifiedNonhalting4 := ⟨c757M,
  GhostNGram.check_neverHalts c757M c757S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c757t_closed)⟩
noncomputable def c758M : Machine 4 := unpackMachine4 8939045377
noncomputable def c758t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303c03303cc3f3000bc0200c000c03c4c3e
noncomputable def c758S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c758t⟩
theorem c758t_closed : every (GhostNGram.checkLocal c758M c758S 1) c758t.values = true := by
  decide +kernel
noncomputable def c758 : VerifiedNonhalting4 := ⟨c758M,
  GhostNGram.check_neverHalts c758M c758S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c758t_closed)⟩
noncomputable def c759M : Machine 4 := unpackMachine4 7787045397
noncomputable def c759t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc0f30f800303c40300033c02
noncomputable def c759S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c759t⟩
theorem c759t_closed : every (GhostNGram.checkLocal c759M c759S 1) c759t.values = true := by
  decide +kernel
noncomputable def c759 : VerifiedNonhalting4 := ⟨c759M,
  GhostNGram.check_neverHalts c759M c759S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c759t_closed)⟩
noncomputable def c760M : Machine 4 := unpackMachine4 7851045397
noncomputable def c760t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303cc3e000c00f03c4c0200c000c00c7c02
noncomputable def c760S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c760t⟩
theorem c760t_closed : every (GhostNGram.checkLocal c760M c760S 1) c760t.values = true := by
  decide +kernel
noncomputable def c760 : VerifiedNonhalting4 := ⟨c760M,
  GhostNGram.check_neverHalts c760M c760S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c760t_closed)⟩
noncomputable def c761M : Machine 4 := unpackMachine4 7915045397
noncomputable def c761t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303cc3e000c00200c000c03c7c02
noncomputable def c761S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c761t⟩
theorem c761t_closed : every (GhostNGram.checkLocal c761M c761S 1) c761t.values = true := by
  decide +kernel
noncomputable def c761 : VerifiedNonhalting4 := ⟨c761M,
  GhostNGram.check_neverHalts c761M c761S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c761t_closed)⟩
noncomputable def c762M : Machine 4 := unpackMachine4 7979045397
noncomputable def c762t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc0f30f800303c40300033c02
noncomputable def c762S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c762t⟩
theorem c762t_closed : every (GhostNGram.checkLocal c762M c762S 1) c762t.values = true := by
  decide +kernel
noncomputable def c762 : VerifiedNonhalting4 := ⟨c762M,
  GhostNGram.check_neverHalts c762M c762S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c762t_closed)⟩
noncomputable def c763M : Machine 4 := unpackMachine4 8107045397
noncomputable def c763t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc0f30f800303c40300033c02
noncomputable def c763S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c763t⟩
theorem c763t_closed : every (GhostNGram.checkLocal c763M c763S 1) c763t.values = true := by
  decide +kernel
noncomputable def c763 : VerifiedNonhalting4 := ⟨c763M,
  GhostNGram.check_neverHalts c763M c763S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c763t_closed)⟩
noncomputable def c764M : Machine 4 := unpackMachine4 8171045397
noncomputable def c764t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303cc3e000c00f03c4c0200c000c00c7c02
noncomputable def c764S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c764t⟩
theorem c764t_closed : every (GhostNGram.checkLocal c764M c764S 1) c764t.values = true := by
  decide +kernel
noncomputable def c764 : VerifiedNonhalting4 := ⟨c764M,
  GhostNGram.check_neverHalts c764M c764S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c764t_closed)⟩
noncomputable def c765M : Machine 4 := unpackMachine4 8235045397
noncomputable def c765t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303cc3e000c00200c000c03c7c02
noncomputable def c765S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c765t⟩
theorem c765t_closed : every (GhostNGram.checkLocal c765M c765S 1) c765t.values = true := by
  decide +kernel
noncomputable def c765 : VerifiedNonhalting4 := ⟨c765M,
  GhostNGram.check_neverHalts c765M c765S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c765t_closed)⟩
noncomputable def c766M : Machine 4 := unpackMachine4 8299045397
noncomputable def c766t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc0f30f800303c40300033c02
noncomputable def c766S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c766t⟩
theorem c766t_closed : every (GhostNGram.checkLocal c766M c766S 1) c766t.values = true := by
  decide +kernel
noncomputable def c766 : VerifiedNonhalting4 := ⟨c766M,
  GhostNGram.check_neverHalts c766M c766S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c766t_closed)⟩
noncomputable def c767M : Machine 4 := unpackMachine4 8491045397
noncomputable def c767t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303cc3e00cc0f100c000c30c7c02
noncomputable def c767S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c767t⟩
theorem c767t_closed : every (GhostNGram.checkLocal c767M c767S 1) c767t.values = true := by
  decide +kernel
noncomputable def c767 : VerifiedNonhalting4 := ⟨c767M,
  GhostNGram.check_neverHalts c767M c767S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c767t_closed)⟩
noncomputable def c768M : Machine 4 := unpackMachine4 8555045397
noncomputable def c768t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0f30f8033003cc0200c000c03c7c02
noncomputable def c768S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c768t⟩
theorem c768t_closed : every (GhostNGram.checkLocal c768M c768S 1) c768t.values = true := by
  decide +kernel
noncomputable def c768 : VerifiedNonhalting4 := ⟨c768M,
  GhostNGram.check_neverHalts c768M c768S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c768t_closed)⟩
noncomputable def c769M : Machine 4 := unpackMachine4 8619045397
noncomputable def c769t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc0ff03fc3300ccc33003c0f1f008c0c00c000cf030c3e
noncomputable def c769S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c769t⟩
theorem c769t_closed : every (GhostNGram.checkLocal c769M c769S 1) c769t.values = true := by
  decide +kernel
noncomputable def c769 : VerifiedNonhalting4 := ⟨c769M,
  GhostNGram.check_neverHalts c769M c769S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c769t_closed)⟩
noncomputable def c770M : Machine 4 := unpackMachine4 8747045397
noncomputable def c770t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c0f003cc0f33f8c3ef0f80330fc7c0c03c400c00c00f03033c02
noncomputable def c770S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c770t⟩
theorem c770t_closed : every (GhostNGram.checkLocal c770M c770S 1) c770t.values = true := by
  decide +kernel
noncomputable def c770 : VerifiedNonhalting4 := ⟨c770M,
  GhostNGram.check_neverHalts c770M c770S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c770t_closed)⟩
noncomputable def c771M : Machine 4 := unpackMachine4 8811045397
noncomputable def c771t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc0f30f803303c40300033c02
noncomputable def c771S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c771t⟩
theorem c771t_closed : every (GhostNGram.checkLocal c771M c771S 1) c771t.values = true := by
  decide +kernel
noncomputable def c771 : VerifiedNonhalting4 := ⟨c771M,
  GhostNGram.check_neverHalts c771M c771S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c771t_closed)⟩
noncomputable def c772M : Machine 4 := unpackMachine4 8875045397
noncomputable def c772t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc0f3c3c03330f8f3e0ccff0203080f100c000cf00bcc2
noncomputable def c772S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c772t⟩
theorem c772t_closed : every (GhostNGram.checkLocal c772M c772S 1) c772t.values = true := by
  decide +kernel
noncomputable def c772 : VerifiedNonhalting4 := ⟨c772M,
  GhostNGram.check_neverHalts c772M c772S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c772t_closed)⟩
noncomputable def c773M : Machine 4 := unpackMachine4 8939045397
noncomputable def c773t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0f00cc0f30fcfc0200c000c03c4c3e
noncomputable def c773S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c773t⟩
theorem c773t_closed : every (GhostNGram.checkLocal c773M c773S 1) c773t.values = true := by
  decide +kernel
noncomputable def c773 : VerifiedNonhalting4 := ⟨c773M,
  GhostNGram.check_neverHalts c773M c773S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c773t_closed)⟩
noncomputable def c774M : Machine 4 := unpackMachine4 7723045457
noncomputable def c774t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc0ff008c3e30c403000f00f1
noncomputable def c774S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c774t⟩
theorem c774t_closed : every (GhostNGram.checkLocal c774M c774S 1) c774t.values = true := by
  decide +kernel
noncomputable def c774 : VerifiedNonhalting4 := ⟨c774M,
  GhostNGram.check_neverHalts c774M c774S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c774t_closed)⟩
noncomputable def c775M : Machine 4 := unpackMachine4 7723045477
noncomputable def c775t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303cc3e003cc0200c003c03c7c02
noncomputable def c775S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c775t⟩
theorem c775t_closed : every (GhostNGram.checkLocal c775M c775S 1) c775t.values = true := by
  decide +kernel
noncomputable def c775 : VerifiedNonhalting4 := ⟨c775M,
  GhostNGram.check_neverHalts c775M c775S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c775t_closed)⟩
noncomputable def c776M : Machine 4 := unpackMachine4 7787045497
noncomputable def c776t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c0ff00cc0ff0fbc0230f8c0333c7c3c03c403c00c303030f3cf1
noncomputable def c776S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c776t⟩
theorem c776t_closed : every (GhostNGram.checkLocal c776M c776S 1) c776t.values = true := by
  decide +kernel
noncomputable def c776 : VerifiedNonhalting4 := ⟨c776M,
  GhostNGram.check_neverHalts c776M c776S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c776t_closed)⟩
noncomputable def c777M : Machine 4 := unpackMachine4 7915045497
noncomputable def c777t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303cc3e300f00200c003c03c7c02
noncomputable def c777S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c777t⟩
theorem c777t_closed : every (GhostNGram.checkLocal c777M c777S 1) c777t.values = true := by
  decide +kernel
noncomputable def c777 : VerifiedNonhalting4 := ⟨c777M,
  GhostNGram.check_neverHalts c777M c777S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c777t_closed)⟩
noncomputable def c778M : Machine 4 := unpackMachine4 7979045497
noncomputable def c778t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc03303cc3e000f00303c70f100c003cc0f3c02
noncomputable def c778S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c778t⟩
theorem c778t_closed : every (GhostNGram.checkLocal c778M c778S 1) c778t.values = true := by
  decide +kernel
noncomputable def c778 : VerifiedNonhalting4 := ⟨c778M,
  GhostNGram.check_neverHalts c778M c778S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c778t_closed)⟩
noncomputable def c779M : Machine 4 := unpackMachine4 8107045497
noncomputable def c779t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc0f30f8c0303c403000f3c02
noncomputable def c779S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c779t⟩
theorem c779t_closed : every (GhostNGram.checkLocal c779M c779S 1) c779t.values = true := by
  decide +kernel
noncomputable def c779 : VerifiedNonhalting4 := ⟨c779M,
  GhostNGram.check_neverHalts c779M c779S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c779t_closed)⟩
noncomputable def c780M : Machine 4 := unpackMachine4 8235045497
noncomputable def c780t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303cc3e300c00f300bc0200c003c03c403e
noncomputable def c780S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c780t⟩
theorem c780t_closed : every (GhostNGram.checkLocal c780M c780S 1) c780t.values = true := by
  decide +kernel
noncomputable def c780 : VerifiedNonhalting4 := ⟨c780M,
  GhostNGram.check_neverHalts c780M c780S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c780t_closed)⟩
noncomputable def c781M : Machine 4 := unpackMachine4 8299045497
noncomputable def c781t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303cc03003fc0200c003c03c4c3e
noncomputable def c781S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c781t⟩
theorem c781t_closed : every (GhostNGram.checkLocal c781M c781S 1) c781t.values = true := by
  decide +kernel
noncomputable def c781 : VerifiedNonhalting4 := ⟨c781M,
  GhostNGram.check_neverHalts c781M c781S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c781t_closed)⟩
noncomputable def c782M : Machine 4 := unpackMachine4 8491045497
noncomputable def c782t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x303fc0f30f8c33f0cfc3103c4c3c00c003cf0f3c02
noncomputable def c782S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c782t⟩
theorem c782t_closed : every (GhostNGram.checkLocal c782M c782S 1) c782t.values = true := by
  decide +kernel
noncomputable def c782 : VerifiedNonhalting4 := ⟨c782M,
  GhostNGram.check_neverHalts c782M c782S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c782t_closed)⟩
noncomputable def c783M : Machine 4 := unpackMachine4 8555045497
noncomputable def c783t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc0f30f8c3303c403000f3c02
noncomputable def c783S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c783t⟩
theorem c783t_closed : every (GhostNGram.checkLocal c783M c783S 1) c783t.values = true := by
  decide +kernel
noncomputable def c783 : VerifiedNonhalting4 := ⟨c783M,
  GhostNGram.check_neverHalts c783M c783S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c783t_closed)⟩
noncomputable def c784M : Machine 4 := unpackMachine4 8619045497
noncomputable def c784t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0ff03cc3e30cfc33f0f00f100c003c30f3c02
noncomputable def c784S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c784t⟩
theorem c784t_closed : every (GhostNGram.checkLocal c784M c784S 1) c784t.values = true := by
  decide +kernel
noncomputable def c784 : VerifiedNonhalting4 := ⟨c784M,
  GhostNGram.check_neverHalts c784M c784S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c784t_closed)⟩
noncomputable def c785M : Machine 4 := unpackMachine4 8747045497
noncomputable def c785t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303cc3e30cc0f100c003c03f3c02
noncomputable def c785S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c785t⟩
theorem c785t_closed : every (GhostNGram.checkLocal c785M c785S 1) c785t.values = true := by
  decide +kernel
noncomputable def c785 : VerifiedNonhalting4 := ⟨c785M,
  GhostNGram.check_neverHalts c785M c785S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c785t_closed)⟩
noncomputable def c786M : Machine 4 := unpackMachine4 8875045497
noncomputable def c786t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303c0fe30cfc0200c003c03c4c3e
noncomputable def c786S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c786t⟩
theorem c786t_closed : every (GhostNGram.checkLocal c786M c786S 1) c786t.values = true := by
  decide +kernel
noncomputable def c786 : VerifiedNonhalting4 := ⟨c786M,
  GhostNGram.check_neverHalts c786M c786S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c786t_closed)⟩
noncomputable def c787M : Machine 4 := unpackMachine4 8939045497
noncomputable def c787t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3c3c0cf3cccf3e30ccc0ff30bc02fc0803c00c033003c4c3e
noncomputable def c787S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c787t⟩
theorem c787t_closed : every (GhostNGram.checkLocal c787M c787S 1) c787t.values = true := by
  decide +kernel
noncomputable def c787 : VerifiedNonhalting4 := ⟨c787M,
  GhostNGram.check_neverHalts c787M c787S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c787t_closed)⟩
noncomputable def c788M : Machine 4 := unpackMachine4 7723045537
noncomputable def c788tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fc3ff00fc33f3cfc00f0c3c00c00f00fc3c3c
noncomputable def c788tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0ff03fcfe3ffbffe30fbc3e03c43f1f008cfe
noncomputable def c788t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c788tl c788tr
noncomputable def c788S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c788t⟩
theorem c788tl_closed : every (GhostNGram.checkLocal c788M c788S 1) c788tl.values = true := by
  decide +kernel
theorem c788tr_closed : every (GhostNGram.checkLocal c788M c788S 1) c788tr.values = true := by
  decide +kernel
theorem c788t_closed : every (GhostNGram.checkLocal c788M c788S 1) c788t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c788tl c788tr (by decide +kernel) c788tl_closed c788tr_closed
noncomputable def c788 : VerifiedNonhalting4 := ⟨c788M,
  GhostNGram.check_neverHalts c788M c788S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c788t_closed)⟩
noncomputable def c789M : Machine 4 := unpackMachine4 7723045557
noncomputable def c789t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 6 0x30f8c0f03c403000f3c02
noncomputable def c789S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c789t⟩
theorem c789t_closed : every (GhostNGram.checkLocal c789M c789S 1) c789t.values = true := by
  decide +kernel
noncomputable def c789 : VerifiedNonhalting4 := ⟨c789M,
  GhostNGram.check_neverHalts c789M c789S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c789t_closed)⟩
noncomputable def c790M : Machine 4 := unpackMachine4 7787045577
noncomputable def c790tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0080f10fc4c3c00c00f000f3c3c
noncomputable def c790tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03c303303ccfe30fbc3e03fbcfe
noncomputable def c790t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c790tl c790tr
noncomputable def c790S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c790t⟩
theorem c790tl_closed : every (GhostNGram.checkLocal c790M c790S 1) c790tl.values = true := by
  decide +kernel
theorem c790tr_closed : every (GhostNGram.checkLocal c790M c790S 1) c790tr.values = true := by
  decide +kernel
theorem c790t_closed : every (GhostNGram.checkLocal c790M c790S 1) c790t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c790tl c790tr (by decide +kernel) c790tl_closed c790tr_closed
noncomputable def c790 : VerifiedNonhalting4 := ⟨c790M,
  GhostNGram.check_neverHalts c790M c790S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c790t_closed)⟩
noncomputable def c791M : Machine 4 := unpackMachine4 7851045577
noncomputable def c791t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303cc3e0c0fc0200c003c03c40c2
noncomputable def c791S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c791t⟩
theorem c791t_closed : every (GhostNGram.checkLocal c791M c791S 1) c791t.values = true := by
  decide +kernel
noncomputable def c791 : VerifiedNonhalting4 := ⟨c791M,
  GhostNGram.check_neverHalts c791M c791S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c791t_closed)⟩
noncomputable def c792M : Machine 4 := unpackMachine4 7915045577
noncomputable def c792t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303cc3e0c0fc0200c003c03c40c2
noncomputable def c792S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c792t⟩
theorem c792t_closed : every (GhostNGram.checkLocal c792M c792S 1) c792t.values = true := by
  decide +kernel
noncomputable def c792 : VerifiedNonhalting4 := ⟨c792M,
  GhostNGram.check_neverHalts c792M c792S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c792t_closed)⟩
noncomputable def c793M : Machine 4 := unpackMachine4 7979045577
noncomputable def c793t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303c303030c00ff0080c200c003c03c4c3e
noncomputable def c793S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c793t⟩
theorem c793t_closed : every (GhostNGram.checkLocal c793M c793S 1) c793t.values = true := by
  decide +kernel
noncomputable def c793 : VerifiedNonhalting4 := ⟨c793M,
  GhostNGram.check_neverHalts c793M c793S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c793t_closed)⟩
noncomputable def c794M : Machine 4 := unpackMachine4 8107045577
noncomputable def c794t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x303cf0f30f8f3e0c0ff0203080f100c003cf00bcc2
noncomputable def c794S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c794t⟩
theorem c794t_closed : every (GhostNGram.checkLocal c794M c794S 1) c794t.values = true := by
  decide +kernel
noncomputable def c794 : VerifiedNonhalting4 := ⟨c794M,
  GhostNGram.check_neverHalts c794M c794S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c794t_closed)⟩
noncomputable def c795M : Machine 4 := unpackMachine4 8171045577
noncomputable def c795t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3c3c00f303cf3ef308c3e0c0ff02f008f0203c403000f003130080c2
noncomputable def c795S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c795t⟩
theorem c795t_closed : every (GhostNGram.checkLocal c795M c795S 1) c795t.values = true := by
  decide +kernel
noncomputable def c795 : VerifiedNonhalting4 := ⟨c795M,
  GhostNGram.check_neverHalts c795M c795S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c795t_closed)⟩
noncomputable def c796M : Machine 4 := unpackMachine4 8235045577
noncomputable def c796t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x303cf0f000cc3e3cf8303030bc02fc080f100c003c000bcc2
noncomputable def c796S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c796t⟩
theorem c796t_closed : every (GhostNGram.checkLocal c796M c796S 1) c796t.values = true := by
  decide +kernel
noncomputable def c796 : VerifiedNonhalting4 := ⟨c796M,
  GhostNGram.check_neverHalts c796M c796S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c796t_closed)⟩
noncomputable def c797M : Machine 4 := unpackMachine4 8299045577
noncomputable def c797t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc0f3c3c00330f8f3e0c0ff0203080f100c003cf00bcc2
noncomputable def c797S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c797t⟩
theorem c797t_closed : every (GhostNGram.checkLocal c797M c797S 1) c797t.values = true := by
  decide +kernel
noncomputable def c797 : VerifiedNonhalting4 := ⟨c797M,
  GhostNGram.check_neverHalts c797M c797S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c797t_closed)⟩
noncomputable def c798M : Machine 4 := unpackMachine4 8491045577
noncomputable def c798t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf03c333303ccfef0f80fef3f80c233c7c02f0f003000f0c3c03c4c3e
noncomputable def c798S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c798t⟩
theorem c798t_closed : every (GhostNGram.checkLocal c798M c798S 1) c798t.values = true := by
  decide +kernel
noncomputable def c798 : VerifiedNonhalting4 := ⟨c798M,
  GhostNGram.check_neverHalts c798M c798S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c798t_closed)⟩
noncomputable def c799M : Machine 4 := unpackMachine4 8555045577
noncomputable def c799t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc3cf0f0cccc3e3cf8c0f330bf0203080f100c003cf00bcc2
noncomputable def c799S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c799t⟩
theorem c799t_closed : every (GhostNGram.checkLocal c799M c799S 1) c799t.values = true := by
  decide +kernel
noncomputable def c799 : VerifiedNonhalting4 := ⟨c799M,
  GhostNGram.check_neverHalts c799M c799S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c799t_closed)⟩
noncomputable def c800M : Machine 4 := unpackMachine4 8619045577
noncomputable def c800t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x303fc0f03f833333cfc020308c3c00c003c03c4c3e
noncomputable def c800S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c800t⟩
theorem c800t_closed : every (GhostNGram.checkLocal c800M c800S 1) c800t.values = true := by
  decide +kernel
noncomputable def c800 : VerifiedNonhalting4 := ⟨c800M,
  GhostNGram.check_neverHalts c800M c800S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c800t_closed)⟩
noncomputable def c801M : Machine 4 := unpackMachine4 8747045577
noncomputable def c801tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc2f3083f1f00bf0230f3c3c00c00f000f00f1
noncomputable def c801tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf0ffc3c333303fc0f03f8cfef0f8f3efcfbcfe
noncomputable def c801t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c801tl c801tr
noncomputable def c801S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c801t⟩
theorem c801tl_closed : every (GhostNGram.checkLocal c801M c801S 1) c801tl.values = true := by
  decide +kernel
theorem c801tr_closed : every (GhostNGram.checkLocal c801M c801S 1) c801tr.values = true := by
  decide +kernel
theorem c801t_closed : every (GhostNGram.checkLocal c801M c801S 1) c801t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c801tl c801tr (by decide +kernel) c801tl_closed c801tr_closed
noncomputable def c801 : VerifiedNonhalting4 := ⟨c801M,
  GhostNGram.check_neverHalts c801M c801S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c801t_closed)⟩
noncomputable def c802M : Machine 4 := unpackMachine4 8811045577
noncomputable def c802t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x303cf0f30f8f3e0ccff0203080f100c003cf00bcc2
noncomputable def c802S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c802t⟩
theorem c802t_closed : every (GhostNGram.checkLocal c802M c802S 1) c802t.values = true := by
  decide +kernel
noncomputable def c802 : VerifiedNonhalting4 := ⟨c802M,
  GhostNGram.check_neverHalts c802M c802S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c802t_closed)⟩
noncomputable def c803M : Machine 4 := unpackMachine4 8875045577
noncomputable def c803t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x303cf0f30f8f3e0ccff0203080f100c003cf00bcc2
noncomputable def c803S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c803t⟩
theorem c803t_closed : every (GhostNGram.checkLocal c803M c803S 1) c803t.values = true := by
  decide +kernel
noncomputable def c803 : VerifiedNonhalting4 := ⟨c803M,
  GhostNGram.check_neverHalts c803M c803S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c803t_closed)⟩
noncomputable def c804M : Machine 4 := unpackMachine4 8939045577
noncomputable def c804t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf0f0fccc0f0cccc3e3cf80f3f30bf0203080f100c003cf00bfc2
noncomputable def c804S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c804t⟩
theorem c804t_closed : every (GhostNGram.checkLocal c804M c804S 1) c804t.values = true := by
  decide +kernel
noncomputable def c804 : VerifiedNonhalting4 := ⟨c804M,
  GhostNGram.check_neverHalts c804M c804S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c804t_closed)⟩
noncomputable def c805M : Machine 4 := unpackMachine4 7787045597
noncomputable def c805t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc0f30f80c303c403000f3c02
noncomputable def c805S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c805t⟩
theorem c805t_closed : every (GhostNGram.checkLocal c805M c805S 1) c805t.values = true := by
  decide +kernel
noncomputable def c805 : VerifiedNonhalting4 := ⟨c805M,
  GhostNGram.check_neverHalts c805M c805S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c805t_closed)⟩
noncomputable def c806M : Machine 4 := unpackMachine4 7915045597
noncomputable def c806t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303cc3e030c00f300bc0200c003c03c403e
noncomputable def c806S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c806t⟩
theorem c806t_closed : every (GhostNGram.checkLocal c806M c806S 1) c806t.values = true := by
  decide +kernel
noncomputable def c806 : VerifiedNonhalting4 := ⟨c806M,
  GhostNGram.check_neverHalts c806M c806S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c806t_closed)⟩
noncomputable def c807M : Machine 4 := unpackMachine4 7979045597
noncomputable def c807t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303c0c3003fc0200c003c03c4c3e
noncomputable def c807S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c807t⟩
theorem c807t_closed : every (GhostNGram.checkLocal c807M c807S 1) c807t.values = true := by
  decide +kernel
noncomputable def c807 : VerifiedNonhalting4 := ⟨c807M,
  GhostNGram.check_neverHalts c807M c807S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c807t_closed)⟩
noncomputable def c808M : Machine 4 := unpackMachine4 8107045597
noncomputable def c808t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x303cf0f30f8f3e030fc02fc0803c00c033003c7cc2
noncomputable def c808S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c808t⟩
theorem c808t_closed : every (GhostNGram.checkLocal c808M c808S 1) c808t.values = true := by
  decide +kernel
noncomputable def c808 : VerifiedNonhalting4 := ⟨c808M,
  GhostNGram.check_neverHalts c808M c808S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c808t_closed)⟩
noncomputable def c809M : Machine 4 := unpackMachine4 8171045597
noncomputable def c809t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc3cf0f030cc3e3cf8c0f330bc02fc0833100c003c03c7cc2
noncomputable def c809S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c809t⟩
theorem c809t_closed : every (GhostNGram.checkLocal c809M c809S 1) c809t.values = true := by
  decide +kernel
noncomputable def c809 : VerifiedNonhalting4 := ⟨c809M,
  GhostNGram.check_neverHalts c809M c809S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c809t_closed)⟩
noncomputable def c810M : Machine 4 := unpackMachine4 8235045597
noncomputable def c810t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x303cf0f000cc3e3cf80c3fc0bc020c080f100c003c000bcc2
noncomputable def c810S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c810t⟩
theorem c810t_closed : every (GhostNGram.checkLocal c810M c810S 1) c810t.values = true := by
  decide +kernel
noncomputable def c810 : VerifiedNonhalting4 := ⟨c810M,
  GhostNGram.check_neverHalts c810M c810S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c810t_closed)⟩
noncomputable def c811M : Machine 4 := unpackMachine4 8299045597
noncomputable def c811t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc0f3c3c3033cf8003030ff02f3080f100c003cf008c3e
noncomputable def c811S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c811t⟩
theorem c811t_closed : every (GhostNGram.checkLocal c811M c811S 1) c811t.values = true := by
  decide +kernel
noncomputable def c811 : VerifiedNonhalting4 := ⟨c811M,
  GhostNGram.check_neverHalts c811M c811S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c811t_closed)⟩
noncomputable def c812M : Machine 4 := unpackMachine4 8427045597
noncomputable def c812t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcf303cf0f3cfbcc230f80f3f008f3c03c403c00c033030f3f02
noncomputable def c812S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c812t⟩
theorem c812t_closed : every (GhostNGram.checkLocal c812M c812S 1) c812t.values = true := by
  decide +kernel
noncomputable def c812 : VerifiedNonhalting4 := ⟨c812M,
  GhostNGram.check_neverHalts c812M c812S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c812t_closed)⟩
noncomputable def c813M : Machine 4 := unpackMachine4 8555045597
noncomputable def c813t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc0f30f80f303c403000f3c02
noncomputable def c813S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c813t⟩
theorem c813t_closed : every (GhostNGram.checkLocal c813M c813S 1) c813t.values = true := by
  decide +kernel
noncomputable def c813 : VerifiedNonhalting4 := ⟨c813M,
  GhostNGram.check_neverHalts c813M c813S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c813t_closed)⟩
noncomputable def c814M : Machine 4 := unpackMachine4 8619045597
noncomputable def c814t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc0f30f80f303c403000f3c02
noncomputable def c814S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c814t⟩
theorem c814t_closed : every (GhostNGram.checkLocal c814M c814S 1) c814t.values = true := by
  decide +kernel
noncomputable def c814 : VerifiedNonhalting4 := ⟨c814M,
  GhostNGram.check_neverHalts c814M c814S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c814t_closed)⟩
noncomputable def c815M : Machine 4 := unpackMachine4 8747045597
noncomputable def c815tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fc2fc0bcc20fc7f3c03c7c020cf0c3cf0f03f000c033000f0f3c
noncomputable def c815tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ccf033cccf3c3cc0ff03ff0ffffbcfe3ffbf3ef0f8f3e33f80f3
noncomputable def c815t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c815tl c815tr
noncomputable def c815S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c815t⟩
theorem c815tl_closed : every (GhostNGram.checkLocal c815M c815S 1) c815tl.values = true := by
  decide +kernel
theorem c815tr_closed : every (GhostNGram.checkLocal c815M c815S 1) c815tr.values = true := by
  decide +kernel
theorem c815t_closed : every (GhostNGram.checkLocal c815M c815S 1) c815t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c815tl c815tr (by decide +kernel) c815tl_closed c815tr_closed
noncomputable def c815 : VerifiedNonhalting4 := ⟨c815M,
  GhostNGram.check_neverHalts c815M c815S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c815t_closed)⟩
noncomputable def c816M : Machine 4 := unpackMachine4 8811045597
noncomputable def c816tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f02f3083f1fcf00f1f00bc3c0cf003c00c033030f0f3c
noncomputable def c816tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333fccf3c3ff0f033c0f3303ff3ef0f8f3e33fbc0f
noncomputable def c816t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c816tl c816tr
noncomputable def c816S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c816t⟩
theorem c816tl_closed : every (GhostNGram.checkLocal c816M c816S 1) c816tl.values = true := by
  decide +kernel
theorem c816tr_closed : every (GhostNGram.checkLocal c816M c816S 1) c816tr.values = true := by
  decide +kernel
theorem c816t_closed : every (GhostNGram.checkLocal c816M c816S 1) c816t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c816tl c816tr (by decide +kernel) c816tl_closed c816tr_closed
noncomputable def c816 : VerifiedNonhalting4 := ⟨c816M,
  GhostNGram.check_neverHalts c816M c816S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c816t_closed)⟩
noncomputable def c817M : Machine 4 := unpackMachine4 8875045597
noncomputable def c817t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf0f03ccc0f3cfbfc230f8333f30bf0203080f100c003cf0083c2
noncomputable def c817S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c817t⟩
theorem c817t_closed : every (GhostNGram.checkLocal c817M c817S 1) c817t.values = true := by
  decide +kernel
noncomputable def c817 : VerifiedNonhalting4 := ⟨c817M,
  GhostNGram.check_neverHalts c817M c817S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c817t_closed)⟩
noncomputable def c818M : Machine 4 := unpackMachine4 8939045597
noncomputable def c818t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303c0f30fcfc0200c003c03c4c3e
noncomputable def c818S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c818t⟩
theorem c818t_closed : every (GhostNGram.checkLocal c818M c818S 1) c818t.values = true := by
  decide +kernel
noncomputable def c818 : VerifiedNonhalting4 := ⟨c818M,
  GhostNGram.check_neverHalts c818M c818S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c818t_closed)⟩
noncomputable def c819M : Machine 4 := unpackMachine4 9387069217
noncomputable def c819t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303cc3e000c00200c00f10037c02
noncomputable def c819S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c819t⟩
theorem c819t_closed : every (GhostNGram.checkLocal c819M c819S 1) c819t.values = true := by
  decide +kernel
noncomputable def c819 : VerifiedNonhalting4 := ⟨c819M,
  GhostNGram.check_neverHalts c819M c819S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c819t_closed)⟩
noncomputable def c820M : Machine 4 := unpackMachine4 9003093217
noncomputable def c820t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 6 0x30f8c0f003403003c7c02
noncomputable def c820S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c820t⟩
theorem c820t_closed : every (GhostNGram.checkLocal c820M c820S 1) c820t.values = true := by
  decide +kernel
noncomputable def c820 : VerifiedNonhalting4 := ⟨c820M,
  GhostNGram.check_neverHalts c820M c820S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c820t_closed)⟩
noncomputable def c821M : Machine 4 := unpackMachine4 9387109217
noncomputable def c821t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303cc3e000c00200c00f10037c02
noncomputable def c821S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c821t⟩
theorem c821t_closed : every (GhostNGram.checkLocal c821M c821S 1) c821t.values = true := by
  decide +kernel
noncomputable def c821 : VerifiedNonhalting4 := ⟨c821M,
  GhostNGram.check_neverHalts c821M c821S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c821t_closed)⟩
noncomputable def c822M : Machine 4 := unpackMachine4 10027109217
noncomputable def c822tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x20034c0df0340f100c00f000c43f1
noncomputable def c822tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0f00cc00f303fc3ef00803e30f8cfe
noncomputable def c822t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c822tl c822tr
noncomputable def c822S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c822t⟩
theorem c822tl_closed : every (GhostNGram.checkLocal c822M c822S 1) c822tl.values = true := by
  decide +kernel
theorem c822tr_closed : every (GhostNGram.checkLocal c822M c822S 1) c822tr.values = true := by
  decide +kernel
theorem c822t_closed : every (GhostNGram.checkLocal c822M c822S 1) c822t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c822tl c822tr (by decide +kernel) c822tl_closed c822tr_closed
noncomputable def c822 : VerifiedNonhalting4 := ⟨c822M,
  GhostNGram.check_neverHalts c822M c822S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c822t_closed)⟩
noncomputable def c823M : Machine 4 := unpackMachine4 9387117217
noncomputable def c823t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc0f30f8003003403003c7c02
noncomputable def c823S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c823t⟩
theorem c823t_closed : every (GhostNGram.checkLocal c823M c823S 1) c823t.values = true := by
  decide +kernel
noncomputable def c823 : VerifiedNonhalting4 := ⟨c823M,
  GhostNGram.check_neverHalts c823M c823S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c823t_closed)⟩
noncomputable def c824M : Machine 4 := unpackMachine4 10027117217
noncomputable def c824tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03400d30340f100c00f000c43f1
noncomputable def c824tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03c00f303ccfef008c3ef0f8033
noncomputable def c824t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c824tl c824tr
noncomputable def c824S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c824t⟩
theorem c824tl_closed : every (GhostNGram.checkLocal c824M c824S 1) c824tl.values = true := by
  decide +kernel
theorem c824tr_closed : every (GhostNGram.checkLocal c824M c824S 1) c824tr.values = true := by
  decide +kernel
theorem c824t_closed : every (GhostNGram.checkLocal c824M c824S 1) c824t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c824tl c824tr (by decide +kernel) c824tl_closed c824tr_closed
noncomputable def c824 : VerifiedNonhalting4 := ⟨c824M,
  GhostNGram.check_neverHalts c824M c824S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c824t_closed)⟩
noncomputable def c825M : Machine 4 := unpackMachine4 9387189217
noncomputable def c825t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x303cf0f30f8f3e0c0ff02030803d00c00f1f00bcc2
noncomputable def c825S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c825t⟩
theorem c825t_closed : every (GhostNGram.checkLocal c825M c825S 1) c825t.values = true := by
  decide +kernel
noncomputable def c825 : VerifiedNonhalting4 := ⟨c825M,
  GhostNGram.check_neverHalts c825M c825S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c825t_closed)⟩
noncomputable def c826M : Machine 4 := unpackMachine4 10027189217
noncomputable def c826tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc2f30bc3df00bf020fc403d00c00f003c4c3d
noncomputable def c826tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf0ffc3c333303fc0f03f8cfef0f8f3efcfbcfe
noncomputable def c826t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c826tl c826tr
noncomputable def c826S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c826t⟩
theorem c826tl_closed : every (GhostNGram.checkLocal c826M c826S 1) c826tl.values = true := by
  decide +kernel
theorem c826tr_closed : every (GhostNGram.checkLocal c826M c826S 1) c826tr.values = true := by
  decide +kernel
theorem c826t_closed : every (GhostNGram.checkLocal c826M c826S 1) c826t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c826tl c826tr (by decide +kernel) c826tl_closed c826tr_closed
noncomputable def c826 : VerifiedNonhalting4 := ⟨c826M,
  GhostNGram.check_neverHalts c826M c826S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c826t_closed)⟩
noncomputable def c827M : Machine 4 := unpackMachine4 9387197217
noncomputable def c827t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x303cf0f30f8f3e030fc02fc080f100c033000f7cc2
noncomputable def c827S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c827t⟩
theorem c827t_closed : every (GhostNGram.checkLocal c827M c827S 1) c827t.values = true := by
  decide +kernel
noncomputable def c827 : VerifiedNonhalting4 := ⟨c827M,
  GhostNGram.check_neverHalts c827M c827S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c827t_closed)⟩
noncomputable def c828M : Machine 4 := unpackMachine4 10027197217
noncomputable def c828tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3d0fc403d30f433100c03f000c40f1
noncomputable def c828tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfc2fc08cc2f30bc023cf7f3d3008f02
noncomputable def c828tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c828tll c828tlr
noncomputable def c828trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3f3f8ffefffbf3e30fbc3e3cf8cfe
noncomputable def c828trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33c0cf333cf0f303fc0f0c3ff0f
noncomputable def c828tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15) c828trl c828trr
noncomputable def c828t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16322) c828tl c828tr
noncomputable def c828S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c828t⟩
theorem c828tll_closed : every (GhostNGram.checkLocal c828M c828S 1) c828tll.values = true := by
  decide +kernel
theorem c828tlr_closed : every (GhostNGram.checkLocal c828M c828S 1) c828tlr.values = true := by
  decide +kernel
theorem c828tl_closed : every (GhostNGram.checkLocal c828M c828S 1) c828tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c828tll c828tlr (by decide +kernel) c828tll_closed c828tlr_closed
theorem c828trl_closed : every (GhostNGram.checkLocal c828M c828S 1) c828trl.values = true := by
  decide +kernel
theorem c828trr_closed : every (GhostNGram.checkLocal c828M c828S 1) c828trr.values = true := by
  decide +kernel
theorem c828tr_closed : every (GhostNGram.checkLocal c828M c828S 1) c828tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15) c828trl c828trr (by decide +kernel) c828trl_closed c828trr_closed
theorem c828t_closed : every (GhostNGram.checkLocal c828M c828S 1) c828t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16322) c828tl c828tr (by decide +kernel) c828tl_closed c828tr_closed
noncomputable def c828 : VerifiedNonhalting4 := ⟨c828M,
  GhostNGram.check_neverHalts c828M c828S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c828t_closed)⟩
noncomputable def c829M : Machine 4 := unpackMachine4 10667045217
noncomputable def c829t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303cc3e000c00f300bc0200c00f1000803e
noncomputable def c829S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c829t⟩
theorem c829t_closed : every (GhostNGram.checkLocal c829M c829S 1) c829t.values = true := by
  decide +kernel
noncomputable def c829 : VerifiedNonhalting4 := ⟨c829M,
  GhostNGram.check_neverHalts c829M c829S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c829t_closed)⟩
noncomputable def c830M : Machine 4 := unpackMachine4 10731045217
noncomputable def c830t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf303c03e30f80030008c0200c003103c7c02
noncomputable def c830S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c830t⟩
theorem c830t_closed : every (GhostNGram.checkLocal c830M c830S 1) c830t.values = true := by
  decide +kernel
noncomputable def c830 : VerifiedNonhalting4 := ⟨c830M,
  GhostNGram.check_neverHalts c830M c830S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c830t_closed)⟩
noncomputable def c831M : Machine 4 := unpackMachine4 10987093217
noncomputable def c831tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0203340023008f3000c0c300cc00f1
noncomputable def c831tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf0f00cc00f303cc3efc0bcc200f8f3e
noncomputable def c831t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3842) c831tl c831tr
noncomputable def c831S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c831t⟩
theorem c831tl_closed : every (GhostNGram.checkLocal c831M c831S 1) c831tl.values = true := by
  decide +kernel
theorem c831tr_closed : every (GhostNGram.checkLocal c831M c831S 1) c831tr.values = true := by
  decide +kernel
theorem c831t_closed : every (GhostNGram.checkLocal c831M c831S 1) c831t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3842) c831tl c831tr (by decide +kernel) c831tl_closed c831tr_closed
noncomputable def c831 : VerifiedNonhalting4 := ⟨c831M,
  GhostNGram.check_neverHalts c831M c831S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c831t_closed)⟩
noncomputable def c832M : Machine 4 := unpackMachine4 10987173217
noncomputable def c832tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf8002300bc0203c43f100c0c300fc00fd
noncomputable def c832tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0f00cc00f303cffef0f8cfef3fbffe
noncomputable def c832t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c832tl c832tr
noncomputable def c832S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c832t⟩
theorem c832tl_closed : every (GhostNGram.checkLocal c832M c832S 1) c832tl.values = true := by
  decide +kernel
theorem c832tr_closed : every (GhostNGram.checkLocal c832M c832S 1) c832tr.values = true := by
  decide +kernel
theorem c832t_closed : every (GhostNGram.checkLocal c832M c832S 1) c832t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c832tl c832tr (by decide +kernel) c832tl_closed c832tr_closed
noncomputable def c832 : VerifiedNonhalting4 := ⟨c832M,
  GhostNGram.check_neverHalts c832M c832S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c832t_closed)⟩
noncomputable def c833M : Machine 4 := unpackMachine4 11307045217
noncomputable def c833t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c0f003cc0f33f8c3ef0f8033f00800230080f100c00f00fc403e
noncomputable def c833S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c833t⟩
theorem c833t_closed : every (GhostNGram.checkLocal c833M c833S 1) c833t.values = true := by
  decide +kernel
noncomputable def c833 : VerifiedNonhalting4 := ⟨c833M,
  GhostNGram.check_neverHalts c833M c833S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c833t_closed)⟩
noncomputable def c834M : Machine 4 := unpackMachine4 11371045217
noncomputable def c834t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303cc3e00cc00f300bc0200c00f1000803e
noncomputable def c834S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c834t⟩
theorem c834t_closed : every (GhostNGram.checkLocal c834M c834S 1) c834t.values = true := by
  decide +kernel
noncomputable def c834 : VerifiedNonhalting4 := ⟨c834M,
  GhostNGram.check_neverHalts c834M c834S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c834t_closed)⟩
noncomputable def c835M : Machine 4 := unpackMachine4 11947045217
noncomputable def c835t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc0f000c00ff00803003c4c3e
noncomputable def c835S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c835t⟩
theorem c835t_closed : every (GhostNGram.checkLocal c835M c835S 1) c835t.values = true := by
  decide +kernel
noncomputable def c835 : VerifiedNonhalting4 := ⟨c835M,
  GhostNGram.check_neverHalts c835M c835S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c835t_closed)⟩
noncomputable def c836M : Machine 4 := unpackMachine4 12011045217
noncomputable def c836t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0f30f8003003cc0200c003103c7c02
noncomputable def c836S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c836t⟩
theorem c836t_closed : every (GhostNGram.checkLocal c836M c836S 1) c836t.values = true := by
  decide +kernel
noncomputable def c836 : VerifiedNonhalting4 := ⟨c836M,
  GhostNGram.check_neverHalts c836M c836S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c836t_closed)⟩
noncomputable def c837M : Machine 4 := unpackMachine4 12267093217
noncomputable def c837t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf0f003cc0f3cfbcc230f8033f0080f1033433000c0c303cc3f02
noncomputable def c837S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c837t⟩
theorem c837t_closed : every (GhostNGram.checkLocal c837M c837S 1) c837t.values = true := by
  decide +kernel
noncomputable def c837 : VerifiedNonhalting4 := ⟨c837M,
  GhostNGram.check_neverHalts c837M c837S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c837t_closed)⟩
noncomputable def c838M : Machine 4 := unpackMachine4 12267173217
noncomputable def c838tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30f80fdf0080f100c0c300fc03f1
noncomputable def c838tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03c00f303fffe33fbcfe3ff8033
noncomputable def c838t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c838tl c838tr
noncomputable def c838S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c838t⟩
theorem c838tl_closed : every (GhostNGram.checkLocal c838M c838S 1) c838tl.values = true := by
  decide +kernel
theorem c838tr_closed : every (GhostNGram.checkLocal c838M c838S 1) c838tr.values = true := by
  decide +kernel
theorem c838t_closed : every (GhostNGram.checkLocal c838M c838S 1) c838t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c838tl c838tr (by decide +kernel) c838tl_closed c838tr_closed
noncomputable def c838 : VerifiedNonhalting4 := ⟨c838M,
  GhostNGram.check_neverHalts c838M c838S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c838t_closed)⟩
noncomputable def c839M : Machine 4 := unpackMachine4 12587045217
noncomputable def c839t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x303fc0f33f8033003fc0230f80f100c00f00fc7c3e
noncomputable def c839S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c839t⟩
theorem c839t_closed : every (GhostNGram.checkLocal c839M c839S 1) c839t.values = true := by
  decide +kernel
noncomputable def c839 : VerifiedNonhalting4 := ⟨c839M,
  GhostNGram.check_neverHalts c839M c839S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c839t_closed)⟩
noncomputable def c840M : Machine 4 := unpackMachine4 12651045217
noncomputable def c840t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc0f00cc00ff00803003c4c3e
noncomputable def c840S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c840t⟩
theorem c840t_closed : every (GhostNGram.checkLocal c840M c840S 1) c840t.values = true := by
  decide +kernel
noncomputable def c840 : VerifiedNonhalting4 := ⟨c840M,
  GhostNGram.check_neverHalts c840M c840S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c840t_closed)⟩
noncomputable def c841M : Machine 4 := unpackMachine4 14507109217
noncomputable def c841tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f37c0203c4ccd0f37cf03fc3f3000c3c3033c3ff0
noncomputable def c841tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcfcf3f3cf800330fffc230fbcc2fc08cc23f0833e
noncomputable def c841t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 770) c841tl c841tr
noncomputable def c841S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c841t⟩
theorem c841tl_closed : every (GhostNGram.checkLocal c841M c841S 1) c841tl.values = true := by
  decide +kernel
theorem c841tr_closed : every (GhostNGram.checkLocal c841M c841S 1) c841tr.values = true := by
  decide +kernel
theorem c841t_closed : every (GhostNGram.checkLocal c841M c841S 1) c841t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 770) c841tl c841tr (by decide +kernel) c841tl_closed c841tr_closed
noncomputable def c841 : VerifiedNonhalting4 := ⟨c841M,
  GhostNGram.check_neverHalts c841M c841S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c841t_closed)⟩
noncomputable def c842M : Machine 4 := unpackMachine4 15147109217
noncomputable def c842tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf1f3c0ff0ffc00f000c3c30fcc0cf0
noncomputable def c842tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc0bc020c08fcd3337ccd0f37fcd
noncomputable def c842tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c842tll c842tlr
noncomputable def c842trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfe0cf8f3efcf8c3ef308fc2ff0bc3e
noncomputable def c842trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcfc33f3cfcc3f3ffbffe00cfc3f
noncomputable def c842tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15614) c842trl c842trr
noncomputable def c842t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3266) c842tl c842tr
noncomputable def c842S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c842t⟩
theorem c842tll_closed : every (GhostNGram.checkLocal c842M c842S 1) c842tll.values = true := by
  decide +kernel
theorem c842tlr_closed : every (GhostNGram.checkLocal c842M c842S 1) c842tlr.values = true := by
  decide +kernel
theorem c842tl_closed : every (GhostNGram.checkLocal c842M c842S 1) c842tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c842tll c842tlr (by decide +kernel) c842tll_closed c842tlr_closed
theorem c842trl_closed : every (GhostNGram.checkLocal c842M c842S 1) c842trl.values = true := by
  decide +kernel
theorem c842trr_closed : every (GhostNGram.checkLocal c842M c842S 1) c842trr.values = true := by
  decide +kernel
theorem c842tr_closed : every (GhostNGram.checkLocal c842M c842S 1) c842tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15614) c842trl c842trr (by decide +kernel) c842trl_closed c842trr_closed
theorem c842t_closed : every (GhostNGram.checkLocal c842M c842S 1) c842t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3266) c842tl c842tr (by decide +kernel) c842tl_closed c842tr_closed
noncomputable def c842 : VerifiedNonhalting4 := ⟨c842M,
  GhostNGram.check_neverHalts c842M c842S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c842t_closed)⟩
noncomputable def c843M : Machine 4 := unpackMachine4 15339109217
noncomputable def c843tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c020c083cd03c4ccd3f37cf03fc3f3000c3c3033c3ff0
noncomputable def c843tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33f3cfc3f300cc0f330fcc3e0cf8fc2330bcc2ff08f3e
noncomputable def c843t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16130) c843tl c843tr
noncomputable def c843S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c843t⟩
theorem c843tl_closed : every (GhostNGram.checkLocal c843M c843S 1) c843tl.values = true := by
  decide +kernel
theorem c843tr_closed : every (GhostNGram.checkLocal c843M c843S 1) c843tr.values = true := by
  decide +kernel
theorem c843t_closed : every (GhostNGram.checkLocal c843M c843S 1) c843t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16130) c843tl c843tr (by decide +kernel) c843tl_closed c843tr_closed
noncomputable def c843 : VerifiedNonhalting4 := ⟨c843M,
  GhostNGram.check_neverHalts c843M c843S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c843t_closed)⟩
noncomputable def c844M : Machine 4 := unpackMachine4 14507117217
noncomputable def c844tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf37ff003c4ccd33c3cf000c3c30fcc0ff0
noncomputable def c844tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cfc30330fc33fff08c3ef00bf02f308f3e
noncomputable def c844t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c844tl c844tr
noncomputable def c844S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c844t⟩
theorem c844tl_closed : every (GhostNGram.checkLocal c844M c844S 1) c844tl.values = true := by
  decide +kernel
theorem c844tr_closed : every (GhostNGram.checkLocal c844M c844S 1) c844tr.values = true := by
  decide +kernel
theorem c844t_closed : every (GhostNGram.checkLocal c844M c844S 1) c844t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c844tl c844tr (by decide +kernel) c844tl_closed c844tr_closed
noncomputable def c844 : VerifiedNonhalting4 := ⟨c844M,
  GhostNGram.check_neverHalts c844M c844S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c844t_closed)⟩
noncomputable def c845M : Machine 4 := unpackMachine4 15147117217
noncomputable def c845tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf008fcdff37ccd0fc4ccd0f37ff0f3c0ff003c0030f0c3f3033c00f1
noncomputable def c845tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcfc33f3cfcc3ffff8333f0ffcfefcf8cfef0fbcc2ff08c3e3cf8ffe
noncomputable def c845t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16130) c845tl c845tr
noncomputable def c845S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c845t⟩
theorem c845tl_closed : every (GhostNGram.checkLocal c845M c845S 1) c845tl.values = true := by
  decide +kernel
theorem c845tr_closed : every (GhostNGram.checkLocal c845M c845S 1) c845tr.values = true := by
  decide +kernel
theorem c845t_closed : every (GhostNGram.checkLocal c845M c845S 1) c845t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16130) c845tl c845tr (by decide +kernel) c845tl_closed c845tr_closed
noncomputable def c845 : VerifiedNonhalting4 := ⟨c845M,
  GhostNGram.check_neverHalts c845M c845S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c845t_closed)⟩
noncomputable def c846M : Machine 4 := unpackMachine4 15339117217
noncomputable def c846tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cd3f37ff003c4ccd33c3cf000c3c30fcc0ff0
noncomputable def c846tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33f3cfc0f30fccc3f30f8f3efc0bcc2ff08333
noncomputable def c846t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c846tl c846tr
noncomputable def c846S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c846t⟩
theorem c846tl_closed : every (GhostNGram.checkLocal c846M c846S 1) c846tl.values = true := by
  decide +kernel
theorem c846tr_closed : every (GhostNGram.checkLocal c846M c846S 1) c846tr.values = true := by
  decide +kernel
theorem c846t_closed : every (GhostNGram.checkLocal c846M c846S 1) c846t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c846tl c846tr (by decide +kernel) c846tl_closed c846tr_closed
noncomputable def c846 : VerifiedNonhalting4 := ⟨c846M,
  GhostNGram.check_neverHalts c846M c846S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c846t_closed)⟩
noncomputable def c847M : Machine 4 := unpackMachine4 14123189217
noncomputable def c847t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c3ffff8c3f0ff8cfef3f8ffe30fbcfdf0080f100c3c3033f7c3e
noncomputable def c847S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c847t⟩
theorem c847t_closed : every (GhostNGram.checkLocal c847M c847S 1) c847t.values = true := by
  decide +kernel
noncomputable def c847 : VerifiedNonhalting4 := ⟨c847M,
  GhostNGram.check_neverHalts c847M c847S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c847t_closed)⟩
noncomputable def c848M : Machine 4 := unpackMachine4 14123197237
noncomputable def c848t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfff3fff008c3e30fc0f1c3c700c00c3c303330cfd
noncomputable def c848S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c848t⟩
theorem c848t_closed : every (GhostNGram.checkLocal c848M c848S 1) c848t.values = true := by
  decide +kernel
noncomputable def c848 : VerifiedNonhalting4 := ⟨c848M,
  GhostNGram.check_neverHalts c848M c848S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c848t_closed)⟩
noncomputable def c849M : Machine 4 := unpackMachine4 14123197337
noncomputable def c849tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f4ccc3f300f1f3c3ff000c3c30fcc030c
noncomputable def c849tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff3cf8c3f3cfffc2f00bf02f308c3e
noncomputable def c849t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c849tl c849tr
noncomputable def c849S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c849t⟩
theorem c849tl_closed : every (GhostNGram.checkLocal c849M c849S 1) c849tl.values = true := by
  decide +kernel
theorem c849tr_closed : every (GhostNGram.checkLocal c849M c849S 1) c849tr.values = true := by
  decide +kernel
theorem c849t_closed : every (GhostNGram.checkLocal c849M c849S 1) c849t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c849tl c849tr (by decide +kernel) c849tl_closed c849tr_closed
noncomputable def c849 : VerifiedNonhalting4 := ⟨c849M,
  GhostNGram.check_neverHalts c849M c849S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c849t_closed)⟩
noncomputable def c850M : Machine 4 := unpackMachine4 14123197437
noncomputable def c850t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fff0ffcfff30ffc0230fbc3f33f7cfc03c7c3c00c3c3033f3cfd
noncomputable def c850S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c850t⟩
theorem c850t_closed : every (GhostNGram.checkLocal c850M c850S 1) c850t.values = true := by
  decide +kernel
noncomputable def c850 : VerifiedNonhalting4 := ⟨c850M,
  GhostNGram.check_neverHalts c850M c850S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c850t_closed)⟩
noncomputable def c851M : Machine 4 := unpackMachine4 14123197457
noncomputable def c851tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfdf0c40f1f0f4cfc00c3c30f0f3cfc
noncomputable def c851tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3fc3ff3fffc3ff008c3e30fccff
noncomputable def c851t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c851tl c851tr
noncomputable def c851S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c851t⟩
theorem c851tl_closed : every (GhostNGram.checkLocal c851M c851S 1) c851tl.values = true := by
  decide +kernel
theorem c851tr_closed : every (GhostNGram.checkLocal c851M c851S 1) c851tr.values = true := by
  decide +kernel
theorem c851t_closed : every (GhostNGram.checkLocal c851M c851S 1) c851t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c851tl c851tr (by decide +kernel) c851tl_closed c851tr_closed
noncomputable def c851 : VerifiedNonhalting4 := ⟨c851M,
  GhostNGram.check_neverHalts c851M c851S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c851t_closed)⟩
noncomputable def c852M : Machine 4 := unpackMachine4 14123197477
noncomputable def c852t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fff0ffcfff30fcc3ef0fbc3ff3f40f133f4cfc00c3c30f3f3c02
noncomputable def c852S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c852t⟩
theorem c852t_closed : every (GhostNGram.checkLocal c852M c852S 1) c852t.values = true := by
  decide +kernel
noncomputable def c852 : VerifiedNonhalting4 := ⟨c852M,
  GhostNGram.check_neverHalts c852M c852S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c852t_closed)⟩
noncomputable def c853M : Machine 4 := unpackMachine4 14123197497
noncomputable def c853t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fffffff0fcc3e30fc3fff3f40f133f4cfc00c3c30f3f3c02
noncomputable def c853S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c853t⟩
theorem c853t_closed : every (GhostNGram.checkLocal c853M c853S 1) c853t.values = true := by
  decide +kernel
noncomputable def c853 : VerifiedNonhalting4 := ⟨c853M,
  GhostNGram.check_neverHalts c853M c853S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c853t_closed)⟩
noncomputable def c854M : Machine 4 := unpackMachine4 14123197537
noncomputable def c854tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33f7cfdfff00f10fc7cfc0ff03f000c3c3033f0ffc
noncomputable def c854tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffcc3ff0fc3fff3f8ffe30fbc3e33fbffe
noncomputable def c854t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c854tl c854tr
noncomputable def c854S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c854t⟩
theorem c854tl_closed : every (GhostNGram.checkLocal c854M c854S 1) c854tl.values = true := by
  decide +kernel
theorem c854tr_closed : every (GhostNGram.checkLocal c854M c854S 1) c854tr.values = true := by
  decide +kernel
theorem c854t_closed : every (GhostNGram.checkLocal c854M c854S 1) c854t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c854tl c854tr (by decide +kernel) c854tl_closed c854tr_closed
noncomputable def c854 : VerifiedNonhalting4 := ⟨c854M,
  GhostNGram.check_neverHalts c854M c854S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c854t_closed)⟩
noncomputable def c855M : Machine 4 := unpackMachine4 14123197577
noncomputable def c855tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0fbcfdf008c3ef3f00f100c3c3033f0cfd
noncomputable def c855tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff0fc3ff3fffffef3f83fe3ff8c3f
noncomputable def c855t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c855tl c855tr
noncomputable def c855S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c855t⟩
theorem c855tl_closed : every (GhostNGram.checkLocal c855M c855S 1) c855tl.values = true := by
  decide +kernel
theorem c855tr_closed : every (GhostNGram.checkLocal c855M c855S 1) c855tr.values = true := by
  decide +kernel
theorem c855t_closed : every (GhostNGram.checkLocal c855M c855S 1) c855t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c855tl c855tr (by decide +kernel) c855tl_closed c855tr_closed
noncomputable def c855 : VerifiedNonhalting4 := ⟨c855M,
  GhostNGram.check_neverHalts c855M c855S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c855t_closed)⟩
noncomputable def c856M : Machine 4 := unpackMachine4 14123197597
noncomputable def c856t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff008c3e30fc0f100c3c3033f0cfd
noncomputable def c856S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c856t⟩
theorem c856t_closed : every (GhostNGram.checkLocal c856M c856S 1) c856t.values = true := by
  decide +kernel
noncomputable def c856 : VerifiedNonhalting4 := ⟨c856M,
  GhostNGram.check_neverHalts c856M c856S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c856t_closed)⟩
noncomputable def c857M : Machine 4 := unpackMachine4 18347045277
noncomputable def c857t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf00cc3f30f8003300c002c008c0c00c000c03c7c02
noncomputable def c857S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c857t⟩
theorem c857t_closed : every (GhostNGram.checkLocal c857M c857S 1) c857t.values = true := by
  decide +kernel
noncomputable def c857 : VerifiedNonhalting4 := ⟨c857M,
  GhostNGram.check_neverHalts c857M c857S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c857t_closed)⟩
noncomputable def c858M : Machine 4 := unpackMachine4 18347045337
noncomputable def c858t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fcc3ef00c0f100c000c3033c02
noncomputable def c858S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c858t⟩
theorem c858t_closed : every (GhostNGram.checkLocal c858M c858S 1) c858t.values = true := by
  decide +kernel
noncomputable def c858 : VerifiedNonhalting4 := ⟨c858M,
  GhostNGram.check_neverHalts c858M c858S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c858t_closed)⟩
noncomputable def c859M : Machine 4 := unpackMachine4 18347045377
noncomputable def c859t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfcc3f300cc3e000fc03f0080023008c0c00c000c03c403e
noncomputable def c859S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c859t⟩
theorem c859t_closed : every (GhostNGram.checkLocal c859M c859S 1) c859t.values = true := by
  decide +kernel
noncomputable def c859 : VerifiedNonhalting4 := ⟨c859M,
  GhostNGram.check_neverHalts c859M c859S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c859t_closed)⟩
noncomputable def c860M : Machine 4 := unpackMachine4 18347045397
noncomputable def c860t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f30fc003300fc0303c7c0200c000c3030c3e
noncomputable def c860S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c860t⟩
theorem c860t_closed : every (GhostNGram.checkLocal c860M c860S 1) c860t.values = true := by
  decide +kernel
noncomputable def c860 : VerifiedNonhalting4 := ⟨c860M,
  GhostNGram.check_neverHalts c860M c860S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c860t_closed)⟩
noncomputable def c861M : Machine 4 := unpackMachine4 18347045537
noncomputable def c861tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffc03c7cfc0ff0ffcf0f00fc00c03f030f0cfc
noncomputable def c861tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0ffffef00cc3f33fbcfef008c3ef0f8ffe
noncomputable def c861t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c861tl c861tr
noncomputable def c861S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c861t⟩
theorem c861tl_closed : every (GhostNGram.checkLocal c861M c861S 1) c861tl.values = true := by
  decide +kernel
theorem c861tr_closed : every (GhostNGram.checkLocal c861M c861S 1) c861tr.values = true := by
  decide +kernel
theorem c861t_closed : every (GhostNGram.checkLocal c861M c861S 1) c861t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c861tl c861tr (by decide +kernel) c861tl_closed c861tr_closed
noncomputable def c861 : VerifiedNonhalting4 := ⟨c861M,
  GhostNGram.check_neverHalts c861M c861S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c861t_closed)⟩
noncomputable def c862M : Machine 4 := unpackMachine4 18347045577
noncomputable def c862t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fc0fef00fc0200c0c3c03c4c3e
noncomputable def c862S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c862t⟩
theorem c862t_closed : every (GhostNGram.checkLocal c862M c862S 1) c862t.values = true := by
  decide +kernel
noncomputable def c862 : VerifiedNonhalting4 := ⟨c862M,
  GhostNGram.check_neverHalts c862M c862S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c862t_closed)⟩
noncomputable def c863M : Machine 4 := unpackMachine4 18347045597
noncomputable def c863t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffc0330ffc0200c0c3c03c4c3e
noncomputable def c863S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c863t⟩
theorem c863t_closed : every (GhostNGram.checkLocal c863M c863S 1) c863t.values = true := by
  decide +kernel
noncomputable def c863 : VerifiedNonhalting4 := ⟨c863M,
  GhostNGram.check_neverHalts c863M c863S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c863t_closed)⟩
noncomputable def c864M : Machine 4 := unpackMachine4 18667101217
noncomputable def c864tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xfcf0ff3c0f0f03fcc3ff30fc3c3fc303ccc3f030000c0f0303f0c3f330
noncomputable def c864tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x30cd3c3340f0d00c34330d0fc340c31003c7fff0fcfc0fff0000c40c0d
noncomputable def c864tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62448) c864tll c864tlr
noncomputable def c864trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f023fc0833020f008fc023cc08ffcd0c008f3cd3f33433cd0ff34f002
noncomputable def c864trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc3f0f0fc003f0fcccff330c0fcfc330ccccf0330f0f830330f0ccf333
noncomputable def c864tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12350) c864trl c864trr
noncomputable def c864t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15565) c864tl c864tr
noncomputable def c864S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c864t⟩
theorem c864tll_closed : every (GhostNGram.checkLocal c864M c864S 2) c864tll.values = true := by
  decide +kernel
theorem c864tlr_closed : every (GhostNGram.checkLocal c864M c864S 2) c864tlr.values = true := by
  decide +kernel
theorem c864tl_closed : every (GhostNGram.checkLocal c864M c864S 2) c864tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62448) c864tll c864tlr (by decide +kernel) c864tll_closed c864tlr_closed
theorem c864trl_closed : every (GhostNGram.checkLocal c864M c864S 2) c864trl.values = true := by
  decide +kernel
theorem c864trr_closed : every (GhostNGram.checkLocal c864M c864S 2) c864trr.values = true := by
  decide +kernel
theorem c864tr_closed : every (GhostNGram.checkLocal c864M c864S 2) c864tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12350) c864trl c864trr (by decide +kernel) c864trl_closed c864trr_closed
theorem c864t_closed : every (GhostNGram.checkLocal c864M c864S 2) c864t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15565) c864tl c864tr (by decide +kernel) c864tl_closed c864tr_closed
noncomputable def c864 : VerifiedNonhalting4 := ⟨c864M,
  GhostNGram.check_neverHalts c864M c864S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c864t_closed)⟩
noncomputable def c865M : Machine 4 := unpackMachine4 18667181217
noncomputable def c865tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffdf3f43fd3ff43f100c3c3003c4cfd
noncomputable def c865tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3ffffbc3330ffcfe30fbc3e33f8ffe
noncomputable def c865t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c865tl c865tr
noncomputable def c865S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c865t⟩
theorem c865tl_closed : every (GhostNGram.checkLocal c865M c865S 1) c865tl.values = true := by
  decide +kernel
theorem c865tr_closed : every (GhostNGram.checkLocal c865M c865S 1) c865tr.values = true := by
  decide +kernel
theorem c865t_closed : every (GhostNGram.checkLocal c865M c865S 1) c865t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c865tl c865tr (by decide +kernel) c865tl_closed c865tr_closed
noncomputable def c865 : VerifiedNonhalting4 := ⟨c865M,
  GhostNGram.check_neverHalts c865M c865S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c865t_closed)⟩
noncomputable def c866M : Machine 4 := unpackMachine4 18667189217
noncomputable def c866t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0ffc3330fcffef3f83fefffbc3ef008c3e33f4030f0c00f1f3f4cfe
noncomputable def c866S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c866t⟩
theorem c866t_closed : every (GhostNGram.checkLocal c866M c866S 1) c866t.values = true := by
  decide +kernel
noncomputable def c866 : VerifiedNonhalting4 := ⟨c866M,
  GhostNGram.check_neverHalts c866M c866S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c866t_closed)⟩
noncomputable def c867M : Machine 4 := unpackMachine4 18667197217
noncomputable def c867t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fff0ffcfff33fcc3ff0ffcff30fbcfdf0080f100c3c3033f7c33
noncomputable def c867S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c867t⟩
theorem c867t_closed : every (GhostNGram.checkLocal c867M c867S 1) c867t.values = true := by
  decide +kernel
noncomputable def c867 : VerifiedNonhalting4 := ⟨c867M,
  GhostNGram.check_neverHalts c867M c867S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c867t_closed)⟩
noncomputable def c868M : Machine 4 := unpackMachine4 18987045337
noncomputable def c868tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf30bc02fc08fcc00c030c33300f1
noncomputable def c868tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cffff330fff3330f8f3ef0cfcf3
noncomputable def c868t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16322) c868tl c868tr
noncomputable def c868S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c868t⟩
theorem c868tl_closed : every (GhostNGram.checkLocal c868M c868S 1) c868tl.values = true := by
  decide +kernel
theorem c868tr_closed : every (GhostNGram.checkLocal c868M c868S 1) c868tr.values = true := by
  decide +kernel
theorem c868t_closed : every (GhostNGram.checkLocal c868M c868S 1) c868t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16322) c868tl c868tr (by decide +kernel) c868tl_closed c868tr_closed
noncomputable def c868 : VerifiedNonhalting4 := ⟨c868M,
  GhostNGram.check_neverHalts c868M c868S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c868t_closed)⟩
noncomputable def c869M : Machine 4 := unpackMachine4 18987045377
noncomputable def c869tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f13f33fcc03c7ccc00c00f033303cc
noncomputable def c869tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0fbfc230fbcc20c0bf023308fc2
noncomputable def c869tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c869tll c869tlr
noncomputable def c869trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f33fff8033f0cfcfe3cfbf3e33f8ffe
noncomputable def c869trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcfc33f3cfcc3ff3ccff3ffcfc3f
noncomputable def c869tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3315) c869trl c869trr
noncomputable def c869t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 830) c869tl c869tr
noncomputable def c869S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c869t⟩
theorem c869tll_closed : every (GhostNGram.checkLocal c869M c869S 1) c869tll.values = true := by
  decide +kernel
theorem c869tlr_closed : every (GhostNGram.checkLocal c869M c869S 1) c869tlr.values = true := by
  decide +kernel
theorem c869tl_closed : every (GhostNGram.checkLocal c869M c869S 1) c869tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c869tll c869tlr (by decide +kernel) c869tll_closed c869tlr_closed
theorem c869trl_closed : every (GhostNGram.checkLocal c869M c869S 1) c869trl.values = true := by
  decide +kernel
theorem c869trr_closed : every (GhostNGram.checkLocal c869M c869S 1) c869trr.values = true := by
  decide +kernel
theorem c869tr_closed : every (GhostNGram.checkLocal c869M c869S 1) c869tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3315) c869trl c869trr (by decide +kernel) c869trl_closed c869trr_closed
theorem c869t_closed : every (GhostNGram.checkLocal c869M c869S 1) c869t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 830) c869tl c869tr (by decide +kernel) c869tl_closed c869tr_closed
noncomputable def c869 : VerifiedNonhalting4 := ⟨c869M,
  GhostNGram.check_neverHalts c869M c869S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c869t_closed)⟩
noncomputable def c870M : Machine 4 := unpackMachine4 18987045397
noncomputable def c870tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3cf8c3ef0fbcc2f00bf02ff080f13f33fccf33003003c0ccc0f303f1
noncomputable def c870tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcfc33f3cfcc3f3fcfff3f0fccf30ccff33fff8cfef3f8ffef0cfcf3
noncomputable def c870t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16190) c870tl c870tr
noncomputable def c870S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c870t⟩
theorem c870tl_closed : every (GhostNGram.checkLocal c870M c870S 1) c870tl.values = true := by
  decide +kernel
theorem c870tr_closed : every (GhostNGram.checkLocal c870M c870S 1) c870tr.values = true := by
  decide +kernel
theorem c870t_closed : every (GhostNGram.checkLocal c870M c870S 1) c870t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16190) c870tl c870tr (by decide +kernel) c870tl_closed c870tr_closed
noncomputable def c870 : VerifiedNonhalting4 := ⟨c870M,
  GhostNGram.check_neverHalts c870M c870S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c870t_closed)⟩
noncomputable def c871M : Machine 4 := unpackMachine4 18987045537
noncomputable def c871tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f13ff3ffc03c7cfc00c03f033f03fc
noncomputable def c871tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3ffffbc3330ffcfe30fbc3e33f8ffe
noncomputable def c871t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c871tl c871tr
noncomputable def c871S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c871t⟩
theorem c871tl_closed : every (GhostNGram.checkLocal c871M c871S 1) c871tl.values = true := by
  decide +kernel
theorem c871tr_closed : every (GhostNGram.checkLocal c871M c871S 1) c871tr.values = true := by
  decide +kernel
theorem c871t_closed : every (GhostNGram.checkLocal c871M c871S 1) c871t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c871tl c871tr (by decide +kernel) c871tl_closed c871tr_closed
noncomputable def c871 : VerifiedNonhalting4 := ⟨c871M,
  GhostNGram.check_neverHalts c871M c871S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c871t_closed)⟩
noncomputable def c872M : Machine 4 := unpackMachine4 18987045577
noncomputable def c872t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c3ff0ccc3f3ffbcfe0ffbffef0fbc0230fbcfc00c0cfc03c4cfe
noncomputable def c872S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c872t⟩
theorem c872t_closed : every (GhostNGram.checkLocal c872M c872S 1) c872t.values = true := by
  decide +kernel
noncomputable def c872 : VerifiedNonhalting4 := ⟨c872M,
  GhostNGram.check_neverHalts c872M c872S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c872t_closed)⟩
noncomputable def c873M : Machine 4 := unpackMachine4 18987045597
noncomputable def c873t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fffffff3ffc3f33fc3fff0cfc0230fbcfc00c0cfc03c4c3f
noncomputable def c873S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c873t⟩
theorem c873t_closed : every (GhostNGram.checkLocal c873M c873S 1) c873t.values = true := by
  decide +kernel
noncomputable def c873 : VerifiedNonhalting4 := ⟨c873M,
  GhostNGram.check_neverHalts c873M c873S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c873t_closed)⟩
noncomputable def c874M : Machine 4 := unpackMachine4 20523045237
noncomputable def c874t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc3ff008c3e033003000300f1
noncomputable def c874S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c874t⟩
theorem c874t_closed : every (GhostNGram.checkLocal c874M c874S 1) c874t.values = true := by
  decide +kernel
noncomputable def c874 : VerifiedNonhalting4 := ⟨c874M,
  GhostNGram.check_neverHalts c874M c874S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c874t_closed)⟩
noncomputable def c875M : Machine 4 := unpackMachine4 20523053277
noncomputable def c875tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff1cfc4ff1c3c7ccc03c43f1c333cf003330f000c00f033c0ccc
noncomputable def c875tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c3fc0fcc3ff3fbc3e33f803fc0fbc0200fbfcdcf34fcd3008c3e
noncomputable def c875t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c875tl c875tr
noncomputable def c875S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c875t⟩
theorem c875tl_closed : every (GhostNGram.checkLocal c875M c875S 1) c875tl.values = true := by
  decide +kernel
theorem c875tr_closed : every (GhostNGram.checkLocal c875M c875S 1) c875tr.values = true := by
  decide +kernel
theorem c875t_closed : every (GhostNGram.checkLocal c875M c875S 1) c875t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c875tl c875tr (by decide +kernel) c875tl_closed c875tr_closed
noncomputable def c875 : VerifiedNonhalting4 := ⟨c875M,
  GhostNGram.check_neverHalts c875M c875S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c875t_closed)⟩
noncomputable def c876M : Machine 4 := unpackMachine4 20523093277
noncomputable def c876tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf33000cc0c3300ccc0c3c00cf0000c00f30003c03cf0
noncomputable def c876tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x333c23c00bf0020cf083002033c403f100f373002
noncomputable def c876tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c876tll c876tlr
noncomputable def c876trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xff3e03cf8cf3e0fcf8303efcf08003e300f8f03e
noncomputable def c876trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xff3f03cfccf3f0fcfc303f0f3f8003f300fcf03f
noncomputable def c876tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12542) c876trl c876trr
noncomputable def c876t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62402) c876tl c876tr
noncomputable def c876S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xfcc3f00), (unpackWindows 4 3 2 0x3c3300), c876t⟩
theorem c876tll_closed : every (GhostNGram.checkLocal c876M c876S 2) c876tll.values = true := by
  decide +kernel
theorem c876tlr_closed : every (GhostNGram.checkLocal c876M c876S 2) c876tlr.values = true := by
  decide +kernel
theorem c876tl_closed : every (GhostNGram.checkLocal c876M c876S 2) c876tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c876tll c876tlr (by decide +kernel) c876tll_closed c876tlr_closed
theorem c876trl_closed : every (GhostNGram.checkLocal c876M c876S 2) c876trl.values = true := by
  decide +kernel
theorem c876trr_closed : every (GhostNGram.checkLocal c876M c876S 2) c876trr.values = true := by
  decide +kernel
theorem c876tr_closed : every (GhostNGram.checkLocal c876M c876S 2) c876tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12542) c876trl c876trr (by decide +kernel) c876trl_closed c876trr_closed
theorem c876t_closed : every (GhostNGram.checkLocal c876M c876S 2) c876t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62402) c876tl c876tr (by decide +kernel) c876tl_closed c876tr_closed
noncomputable def c876 : VerifiedNonhalting4 := ⟨c876M,
  GhostNGram.check_neverHalts c876M c876S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c876t_closed)⟩
noncomputable def c877M : Machine 4 := unpackMachine4 20523133277
noncomputable def c877tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff1cfc4ff1c3c7ccc03c43f1c333cf003330f000c00f033c0ccc
noncomputable def c877tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c3fc0fcc3ff3fbc3e33f803fc0fbc0200fbffdcff4ffd3008c3e
noncomputable def c877t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c877tl c877tr
noncomputable def c877S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c877t⟩
theorem c877tl_closed : every (GhostNGram.checkLocal c877M c877S 1) c877tl.values = true := by
  decide +kernel
theorem c877tr_closed : every (GhostNGram.checkLocal c877M c877S 1) c877tr.values = true := by
  decide +kernel
theorem c877t_closed : every (GhostNGram.checkLocal c877M c877S 1) c877t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c877tl c877tr (by decide +kernel) c877tl_closed c877tr_closed
noncomputable def c877 : VerifiedNonhalting4 := ⟨c877M,
  GhostNGram.check_neverHalts c877M c877S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c877t_closed)⟩
noncomputable def c878M : Machine 4 := unpackMachine4 20523053297
noncomputable def c878tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcfc4ff1c3c7ccc03c43f1c333cf003330f000c00f033c0ccc
noncomputable def c878tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3ff0fc03f33fbcfec0ffc0230f8fcd0f373cdff37c3e
noncomputable def c878t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c878tl c878tr
noncomputable def c878S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c878t⟩
theorem c878tl_closed : every (GhostNGram.checkLocal c878M c878S 1) c878tl.values = true := by
  decide +kernel
theorem c878tr_closed : every (GhostNGram.checkLocal c878M c878S 1) c878tr.values = true := by
  decide +kernel
theorem c878t_closed : every (GhostNGram.checkLocal c878M c878S 1) c878t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c878tl c878tr (by decide +kernel) c878tl_closed c878tr_closed
noncomputable def c878 : VerifiedNonhalting4 := ⟨c878M,
  GhostNGram.check_neverHalts c878M c878S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c878t_closed)⟩
noncomputable def c879M : Machine 4 := unpackMachine4 20523093297
noncomputable def c879tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfc00803cd3c0080cf10f33000f100fc430cc0f3c000cc0c3c0003003cc000f0033c00ccc
noncomputable def c879tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xff3f33cfc3f3f3c0fcc03f0c0fc0f3f0f3f8ff3e0c3f8f03efcf08303e0fcf8003f
noncomputable def c879t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62402) c879tl c879tr
noncomputable def c879S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xfcc3f00), (unpackWindows 3 3 2 0xf0c0), c879t⟩
theorem c879tl_closed : every (GhostNGram.checkLocal c879M c879S 2) c879tl.values = true := by
  decide +kernel
theorem c879tr_closed : every (GhostNGram.checkLocal c879M c879S 2) c879tr.values = true := by
  decide +kernel
theorem c879t_closed : every (GhostNGram.checkLocal c879M c879S 2) c879t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62402) c879tl c879tr (by decide +kernel) c879tl_closed c879tr_closed
noncomputable def c879 : VerifiedNonhalting4 := ⟨c879M,
  GhostNGram.check_neverHalts c879M c879S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c879t_closed)⟩
noncomputable def c880M : Machine 4 := unpackMachine4 20523133297
noncomputable def c880tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff7ccc03c43f1f3c00cc00c00f033c0ccc
noncomputable def c880tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3f00ff03f30ffc3efff7c0230f8cfe
noncomputable def c880t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c880tl c880tr
noncomputable def c880S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c880t⟩
theorem c880tl_closed : every (GhostNGram.checkLocal c880M c880S 1) c880tl.values = true := by
  decide +kernel
theorem c880tr_closed : every (GhostNGram.checkLocal c880M c880S 1) c880tr.values = true := by
  decide +kernel
theorem c880t_closed : every (GhostNGram.checkLocal c880M c880S 1) c880t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c880tl c880tr (by decide +kernel) c880tl_closed c880tr_closed
noncomputable def c880 : VerifiedNonhalting4 := ⟨c880M,
  GhostNGram.check_neverHalts c880M c880S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c880t_closed)⟩
noncomputable def c881M : Machine 4 := unpackMachine4 20523045337
noncomputable def c881t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3f3cffcc230f8f3e03c7c0200c03300333f02
noncomputable def c881S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c881t⟩
theorem c881t_closed : every (GhostNGram.checkLocal c881M c881S 1) c881t.values = true := by
  decide +kernel
noncomputable def c881 : VerifiedNonhalting4 := ⟨c881M,
  GhostNGram.check_neverHalts c881M c881S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c881t_closed)⟩
noncomputable def c882M : Machine 4 := unpackMachine4 20587045377
noncomputable def c882t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3f3cfcf3ef308c3e000fc020c080cc00c033003c7f02
noncomputable def c882S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c882t⟩
theorem c882t_closed : every (GhostNGram.checkLocal c882M c882S 1) c882t.values = true := by
  decide +kernel
noncomputable def c882 : VerifiedNonhalting4 := ⟨c882M,
  GhostNGram.check_neverHalts c882M c882S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c882t_closed)⟩
noncomputable def c883M : Machine 4 := unpackMachine4 20651045377
noncomputable def c883tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3c0bf02f0083f130083020cc7ccc00c40cc00c00f033300f1
noncomputable def c883tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cfff3ff0fc03f30fc33f33f8f3efcfbc3ef308c3e0cf8003
noncomputable def c883t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3266) c883tl c883tr
noncomputable def c883S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c883t⟩
theorem c883tl_closed : every (GhostNGram.checkLocal c883M c883S 1) c883tl.values = true := by
  decide +kernel
theorem c883tr_closed : every (GhostNGram.checkLocal c883M c883S 1) c883tr.values = true := by
  decide +kernel
theorem c883t_closed : every (GhostNGram.checkLocal c883M c883S 1) c883t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3266) c883tl c883tr (by decide +kernel) c883tl_closed c883tr_closed
noncomputable def c883 : VerifiedNonhalting4 := ⟨c883M,
  GhostNGram.check_neverHalts c883M c883S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c883t_closed)⟩
noncomputable def c884M : Machine 4 := unpackMachine4 20715045377
noncomputable def c884t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3f3cfcf3ef308c3e000fc020c080f100c00cc000bf02
noncomputable def c884S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c884t⟩
theorem c884t_closed : every (GhostNGram.checkLocal c884M c884S 1) c884t.values = true := by
  decide +kernel
noncomputable def c884 : VerifiedNonhalting4 := ⟨c884M,
  GhostNGram.check_neverHalts c884M c884S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c884t_closed)⟩
noncomputable def c885M : Machine 4 := unpackMachine4 20779045377
noncomputable def c885tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cc230fbf02f008302330bccc03c40cc00c00f033303f1
noncomputable def c885tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf3ffcffc3f00fcc3f0cfc0030c0ff3e0cf8f3e33f80c3
noncomputable def c885t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c885tl c885tr
noncomputable def c885S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c885t⟩
theorem c885tl_closed : every (GhostNGram.checkLocal c885M c885S 1) c885tl.values = true := by
  decide +kernel
theorem c885tr_closed : every (GhostNGram.checkLocal c885M c885S 1) c885tr.values = true := by
  decide +kernel
theorem c885t_closed : every (GhostNGram.checkLocal c885M c885S 1) c885t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c885tl c885tr (by decide +kernel) c885tl_closed c885tr_closed
noncomputable def c885 : VerifiedNonhalting4 := ⟨c885M,
  GhostNGram.check_neverHalts c885M c885S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c885t_closed)⟩
noncomputable def c886M : Machine 4 := unpackMachine4 20907045377
noncomputable def c886t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30fcf3f30f8f3e000c302fc080f100c00ccf00bcc2
noncomputable def c886S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c886t⟩
theorem c886t_closed : every (GhostNGram.checkLocal c886M c886S 1) c886t.values = true := by
  decide +kernel
noncomputable def c886 : VerifiedNonhalting4 := ⟨c886M,
  GhostNGram.check_neverHalts c886M c886S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c886t_closed)⟩
noncomputable def c887M : Machine 4 := unpackMachine4 20971045377
noncomputable def c887tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfc08cc20c08c02f008f0203c7ccc00c40cc00c00f033303f1
noncomputable def c887tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf3ffcffc3f00fcc3f0cfff3e33f833e30fbc3e3cf8003
noncomputable def c887t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15554) c887tl c887tr
noncomputable def c887S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c887t⟩
theorem c887tl_closed : every (GhostNGram.checkLocal c887M c887S 1) c887tl.values = true := by
  decide +kernel
theorem c887tr_closed : every (GhostNGram.checkLocal c887M c887S 1) c887tr.values = true := by
  decide +kernel
theorem c887t_closed : every (GhostNGram.checkLocal c887M c887S 1) c887t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15554) c887tl c887tr (by decide +kernel) c887tl_closed c887tr_closed
noncomputable def c887 : VerifiedNonhalting4 := ⟨c887M,
  GhostNGram.check_neverHalts c887M c887S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c887t_closed)⟩
noncomputable def c888M : Machine 4 := unpackMachine4 21035045377
noncomputable def c888t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3f3cfcf3ef308c3e000fc020c080f100c00cc000bf02
noncomputable def c888S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c888t⟩
theorem c888t_closed : every (GhostNGram.checkLocal c888M c888S 1) c888t.values = true := by
  decide +kernel
noncomputable def c888 : VerifiedNonhalting4 := ⟨c888M,
  GhostNGram.check_neverHalts c888M c888S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c888t_closed)⟩
noncomputable def c889M : Machine 4 := unpackMachine4 21099045377
noncomputable def c889t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30fcf3f30f8f3e000c302fc080f100c00ccf00bcc2
noncomputable def c889S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c889t⟩
theorem c889t_closed : every (GhostNGram.checkLocal c889M c889S 1) c889t.values = true := by
  decide +kernel
noncomputable def c889 : VerifiedNonhalting4 := ⟨c889M,
  GhostNGram.check_neverHalts c889M c889S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c889t_closed)⟩
noncomputable def c890M : Machine 4 := unpackMachine4 21291045377
noncomputable def c890t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30fcf3f3cfbcc230f80330c080f1f008c3100c00cc3cc7f02
noncomputable def c890S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c890t⟩
theorem c890t_closed : every (GhostNGram.checkLocal c890M c890S 1) c890t.values = true := by
  decide +kernel
noncomputable def c890 : VerifiedNonhalting4 := ⟨c890M,
  GhostNGram.check_neverHalts c890M c890S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c890t_closed)⟩
noncomputable def c891M : Machine 4 := unpackMachine4 21355045377
noncomputable def c891tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f023308302300bc023c0bccc03c40cc00c00f033303f1
noncomputable def c891tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf3ffcffc3f00fcc3f0cfff3e33f833e30fbc3e3cf8033
noncomputable def c891t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15554) c891tl c891tr
noncomputable def c891S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c891t⟩
theorem c891tl_closed : every (GhostNGram.checkLocal c891M c891S 1) c891tl.values = true := by
  decide +kernel
theorem c891tr_closed : every (GhostNGram.checkLocal c891M c891S 1) c891tr.values = true := by
  decide +kernel
theorem c891t_closed : every (GhostNGram.checkLocal c891M c891S 1) c891t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15554) c891tl c891tr (by decide +kernel) c891tl_closed c891tr_closed
noncomputable def c891 : VerifiedNonhalting4 := ⟨c891M,
  GhostNGram.check_neverHalts c891M c891S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c891t_closed)⟩
noncomputable def c892M : Machine 4 := unpackMachine4 21419045377
noncomputable def c892tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30fbc3e3308302fc0bcc20fc7ccc03c40cc00c00f03333c02
noncomputable def c892tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cfff3ff0ffcf330fc33f3cccc33f0cccfe3cfbf3e00cff33
noncomputable def c892t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 830) c892tl c892tr
noncomputable def c892S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c892t⟩
theorem c892tl_closed : every (GhostNGram.checkLocal c892M c892S 1) c892tl.values = true := by
  decide +kernel
theorem c892tr_closed : every (GhostNGram.checkLocal c892M c892S 1) c892tr.values = true := by
  decide +kernel
theorem c892t_closed : every (GhostNGram.checkLocal c892M c892S 1) c892t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 830) c892tl c892tr (by decide +kernel) c892tl_closed c892tr_closed
noncomputable def c892 : VerifiedNonhalting4 := ⟨c892M,
  GhostNGram.check_neverHalts c892M c892S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c892t_closed)⟩
noncomputable def c893M : Machine 4 := unpackMachine4 21547045377
noncomputable def c893tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x330bcc2f008302fc0bccc03c40cc00c00f033303f1
noncomputable def c893tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3ffcfcc3ff0fc33ffcf8cfef0f833e3cf8033
noncomputable def c893t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c893tl c893tr
noncomputable def c893S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c893t⟩
theorem c893tl_closed : every (GhostNGram.checkLocal c893M c893S 1) c893tl.values = true := by
  decide +kernel
theorem c893tr_closed : every (GhostNGram.checkLocal c893M c893S 1) c893tr.values = true := by
  decide +kernel
theorem c893t_closed : every (GhostNGram.checkLocal c893M c893S 1) c893t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c893tl c893tr (by decide +kernel) c893tl_closed c893tr_closed
noncomputable def c893 : VerifiedNonhalting4 := ⟨c893M,
  GhostNGram.check_neverHalts c893M c893S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c893t_closed)⟩
noncomputable def c894M : Machine 4 := unpackMachine4 21611045377
noncomputable def c894t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30fcf3f30f8f3e00cc302fc080f100c00ccf00bcc2
noncomputable def c894S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c894t⟩
theorem c894t_closed : every (GhostNGram.checkLocal c894M c894S 1) c894t.values = true := by
  decide +kernel
noncomputable def c894 : VerifiedNonhalting4 := ⟨c894M,
  GhostNGram.check_neverHalts c894M c894S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c894t_closed)⟩
noncomputable def c895M : Machine 4 := unpackMachine4 21675045377
noncomputable def c895t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30fcf3f00ccc3e3cf83330308302fc080f100c00ccf00bcc2
noncomputable def c895S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c895t⟩
theorem c895t_closed : every (GhostNGram.checkLocal c895M c895S 1) c895t.values = true := by
  decide +kernel
noncomputable def c895 : VerifiedNonhalting4 := ⟨c895M,
  GhostNGram.check_neverHalts c895M c895S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c895t_closed)⟩
noncomputable def c896M : Machine 4 := unpackMachine4 21739045377
noncomputable def c896t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf3f0fccc3f00ccc3e3cf80f3f308302fc080f100c00ccf00bfc2
noncomputable def c896S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c896t⟩
theorem c896t_closed : every (GhostNGram.checkLocal c896M c896S 1) c896t.values = true := by
  decide +kernel
noncomputable def c896 : VerifiedNonhalting4 := ⟨c896M,
  GhostNGram.check_neverHalts c896M c896S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c896t_closed)⟩
noncomputable def c897M : Machine 4 := unpackMachine4 20587045397
noncomputable def c897tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3083f1f00bf023333ccc00c00f003300f1
noncomputable def c897tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcffc3f0cfcf3f33f8303f0f8f3efcf8c3f
noncomputable def c897t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c897tl c897tr
noncomputable def c897S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c897t⟩
theorem c897tl_closed : every (GhostNGram.checkLocal c897M c897S 1) c897tl.values = true := by
  decide +kernel
theorem c897tr_closed : every (GhostNGram.checkLocal c897M c897S 1) c897tr.values = true := by
  decide +kernel
theorem c897t_closed : every (GhostNGram.checkLocal c897M c897S 1) c897t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c897tl c897tr (by decide +kernel) c897tl_closed c897tr_closed
noncomputable def c897 : VerifiedNonhalting4 := ⟨c897M,
  GhostNGram.check_neverHalts c897M c897S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c897t_closed)⟩
noncomputable def c898M : Machine 4 := unpackMachine4 20651045397
noncomputable def c898t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc3f30f830303c40300333c02
noncomputable def c898S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c898t⟩
theorem c898t_closed : every (GhostNGram.checkLocal c898M c898S 1) c898t.values = true := by
  decide +kernel
noncomputable def c898 : VerifiedNonhalting4 := ⟨c898M,
  GhostNGram.check_neverHalts c898M c898S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c898t_closed)⟩
noncomputable def c899M : Machine 4 := unpackMachine4 20715045397
noncomputable def c899t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fcc3e0c0fc0200c00cc03c40c2
noncomputable def c899S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c899t⟩
theorem c899t_closed : every (GhostNGram.checkLocal c899M c899S 1) c899t.values = true := by
  decide +kernel
noncomputable def c899 : VerifiedNonhalting4 := ⟨c899M,
  GhostNGram.check_neverHalts c899M c899S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c899t_closed)⟩
noncomputable def c900M : Machine 4 := unpackMachine4 20779045397
noncomputable def c900tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cc230f83f1f00bf023333ccc00c00f003300f1
noncomputable def c900tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3ffcfcc3ff0fc33f0c0c0c33cfbf3e33f803f
noncomputable def c900t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c900tl c900tr
noncomputable def c900S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c900t⟩
theorem c900tl_closed : every (GhostNGram.checkLocal c900M c900S 1) c900tl.values = true := by
  decide +kernel
theorem c900tr_closed : every (GhostNGram.checkLocal c900M c900S 1) c900tr.values = true := by
  decide +kernel
theorem c900t_closed : every (GhostNGram.checkLocal c900M c900S 1) c900t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c900tl c900tr (by decide +kernel) c900tl_closed c900tr_closed
noncomputable def c900 : VerifiedNonhalting4 := ⟨c900M,
  GhostNGram.check_neverHalts c900M c900S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c900t_closed)⟩
noncomputable def c901M : Machine 4 := unpackMachine4 20907045397
noncomputable def c901t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3f3cfcc3e3cf8303f00bf0200c00cc03c7cc2
noncomputable def c901S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c901t⟩
theorem c901t_closed : every (GhostNGram.checkLocal c901M c901S 1) c901t.values = true := by
  decide +kernel
noncomputable def c901 : VerifiedNonhalting4 := ⟨c901M,
  GhostNGram.check_neverHalts c901M c901S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c901t_closed)⟩
noncomputable def c902M : Machine 4 := unpackMachine4 20971045397
noncomputable def c902tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c0bf020fc4c02f00bccc00c40cc00c00f033300f1
noncomputable def c902tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cfff3f30ffc3f0cfccfe0c0cf3e30fbc3efcf803f
noncomputable def c902t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15554) c902tl c902tr
noncomputable def c902S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c902t⟩
theorem c902tl_closed : every (GhostNGram.checkLocal c902M c902S 1) c902tl.values = true := by
  decide +kernel
theorem c902tr_closed : every (GhostNGram.checkLocal c902M c902S 1) c902tr.values = true := by
  decide +kernel
theorem c902t_closed : every (GhostNGram.checkLocal c902M c902S 1) c902t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15554) c902tl c902tr (by decide +kernel) c902tl_closed c902tr_closed
noncomputable def c902 : VerifiedNonhalting4 := ⟨c902M,
  GhostNGram.check_neverHalts c902M c902S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c902t_closed)⟩
noncomputable def c903M : Machine 4 := unpackMachine4 21035045397
noncomputable def c903t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3f3cfc00330f8f3e0c0fc02fc080f100c00cc000bcc2
noncomputable def c903S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c903t⟩
theorem c903t_closed : every (GhostNGram.checkLocal c903M c903S 1) c903t.values = true := by
  decide +kernel
noncomputable def c903 : VerifiedNonhalting4 := ⟨c903M,
  GhostNGram.check_neverHalts c903M c903S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c903t_closed)⟩
noncomputable def c904M : Machine 4 := unpackMachine4 21099045397
noncomputable def c904t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30fcf3f3cf80030c0ff02f3080f100c00ccf008c3e
noncomputable def c904S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c904t⟩
theorem c904t_closed : every (GhostNGram.checkLocal c904M c904S 1) c904t.values = true := by
  decide +kernel
noncomputable def c904 : VerifiedNonhalting4 := ⟨c904M,
  GhostNGram.check_neverHalts c904M c904S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c904t_closed)⟩
noncomputable def c905M : Machine 4 := unpackMachine4 21291045397
noncomputable def c905tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f02f308cf10fc7c023333ccc00c00f003300f1
noncomputable def c905tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcffc3f0cfcf3f33f8333f0f8f3efcf8c3f
noncomputable def c905t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c905tl c905tr
noncomputable def c905S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c905t⟩
theorem c905tl_closed : every (GhostNGram.checkLocal c905M c905S 1) c905tl.values = true := by
  decide +kernel
theorem c905tr_closed : every (GhostNGram.checkLocal c905M c905S 1) c905tr.values = true := by
  decide +kernel
theorem c905t_closed : every (GhostNGram.checkLocal c905M c905S 1) c905t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c905tl c905tr (by decide +kernel) c905tl_closed c905tr_closed
noncomputable def c905 : VerifiedNonhalting4 := ⟨c905M,
  GhostNGram.check_neverHalts c905M c905S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c905t_closed)⟩
noncomputable def c906M : Machine 4 := unpackMachine4 21355045397
noncomputable def c906tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcc2f3083f1f00bf023333ccc00c00f003300f1
noncomputable def c906tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcffc3f0cfcf3f33f8333f0f8f3efcf8c3f
noncomputable def c906t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c906tl c906tr
noncomputable def c906S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c906t⟩
theorem c906tl_closed : every (GhostNGram.checkLocal c906M c906S 1) c906tl.values = true := by
  decide +kernel
theorem c906tr_closed : every (GhostNGram.checkLocal c906M c906S 1) c906tr.values = true := by
  decide +kernel
theorem c906t_closed : every (GhostNGram.checkLocal c906M c906S 1) c906t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c906tl c906tr (by decide +kernel) c906tl_closed c906tr_closed
noncomputable def c906 : VerifiedNonhalting4 := ⟨c906M,
  GhostNGram.check_neverHalts c906M c906S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c906t_closed)⟩
noncomputable def c907M : Machine 4 := unpackMachine4 21419045397
noncomputable def c907tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cc230f83f1f00bf023333ccc00c00f003300f1
noncomputable def c907tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcffc3f0cfcf3f0ccccf33cfbf3e33f8c3f
noncomputable def c907t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c907tl c907tr
noncomputable def c907S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c907t⟩
theorem c907tl_closed : every (GhostNGram.checkLocal c907M c907S 1) c907tl.values = true := by
  decide +kernel
theorem c907tr_closed : every (GhostNGram.checkLocal c907M c907S 1) c907tr.values = true := by
  decide +kernel
theorem c907t_closed : every (GhostNGram.checkLocal c907M c907S 1) c907t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c907tl c907tr (by decide +kernel) c907tl_closed c907tr_closed
noncomputable def c907 : VerifiedNonhalting4 := ⟨c907M,
  GhostNGram.check_neverHalts c907M c907S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c907t_closed)⟩
noncomputable def c908M : Machine 4 := unpackMachine4 21547045397
noncomputable def c908tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3083f1f00bf023333ccc00c00f003300f1
noncomputable def c908tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcffc3f0cfcf3f33f8333f0f8f3efcf8c3f
noncomputable def c908t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c908tl c908tr
noncomputable def c908S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c908t⟩
theorem c908tl_closed : every (GhostNGram.checkLocal c908M c908S 1) c908tl.values = true := by
  decide +kernel
theorem c908tr_closed : every (GhostNGram.checkLocal c908M c908S 1) c908tr.values = true := by
  decide +kernel
theorem c908t_closed : every (GhostNGram.checkLocal c908M c908S 1) c908t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c908tl c908tr (by decide +kernel) c908tl_closed c908tr_closed
noncomputable def c908 : VerifiedNonhalting4 := ⟨c908M,
  GhostNGram.check_neverHalts c908M c908S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c908t_closed)⟩
noncomputable def c909M : Machine 4 := unpackMachine4 21611045397
noncomputable def c909t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3f3cfcc3e3cf8333f00bf0200c00cc03c7cc2
noncomputable def c909S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c909t⟩
theorem c909t_closed : every (GhostNGram.checkLocal c909M c909S 1) c909t.values = true := by
  decide +kernel
noncomputable def c909 : VerifiedNonhalting4 := ⟨c909M,
  GhostNGram.check_neverHalts c909M c909S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c909t_closed)⟩
noncomputable def c910M : Machine 4 := unpackMachine4 21675045397
noncomputable def c910t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30fcf3f30f8f3e0ccff0203080f100c00ccf00bcc2
noncomputable def c910S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c910t⟩
theorem c910t_closed : every (GhostNGram.checkLocal c910M c910S 1) c910t.values = true := by
  decide +kernel
noncomputable def c910 : VerifiedNonhalting4 := ⟨c910M,
  GhostNGram.check_neverHalts c910M c910S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c910t_closed)⟩
noncomputable def c911M : Machine 4 := unpackMachine4 21739045397
noncomputable def c911t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30fcf3f03ccf3e0ccc3f3ff0bf02f3080f100c00ccf008c3e
noncomputable def c911S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c911t⟩
theorem c911t_closed : every (GhostNGram.checkLocal c911M c911S 1) c911t.values = true := by
  decide +kernel
noncomputable def c911 : VerifiedNonhalting4 := ⟨c911M,
  GhostNGram.check_neverHalts c911M c911S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c911t_closed)⟩
noncomputable def c912M : Machine 4 := unpackMachine4 20523109437
noncomputable def c912tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3cffc0c3cf0f00f000c3c30fcc3cf0
noncomputable def c912tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcd3337ccd3f340f103f0cfcf3f03f1
noncomputable def c912tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16188) c912tll c912tlr
noncomputable def c912trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3e30fbc3e0cf8fc2fc08cc2f30bfc2
noncomputable def c912trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3ff0fc33f3cffffe33fbcfe3ff8c3f
noncomputable def c912tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16190) c912trl c912trr
noncomputable def c912t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c912tl c912tr
noncomputable def c912S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c912t⟩
theorem c912tll_closed : every (GhostNGram.checkLocal c912M c912S 1) c912tll.values = true := by
  decide +kernel
theorem c912tlr_closed : every (GhostNGram.checkLocal c912M c912S 1) c912tlr.values = true := by
  decide +kernel
theorem c912tl_closed : every (GhostNGram.checkLocal c912M c912S 1) c912tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16188) c912tll c912tlr (by decide +kernel) c912tll_closed c912tlr_closed
theorem c912trl_closed : every (GhostNGram.checkLocal c912M c912S 1) c912trl.values = true := by
  decide +kernel
theorem c912trr_closed : every (GhostNGram.checkLocal c912M c912S 1) c912trr.values = true := by
  decide +kernel
theorem c912tr_closed : every (GhostNGram.checkLocal c912M c912S 1) c912tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16190) c912trl c912trr (by decide +kernel) c912trl_closed c912trr_closed
theorem c912t_closed : every (GhostNGram.checkLocal c912M c912S 1) c912t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c912tl c912tr (by decide +kernel) c912tl_closed c912tr_closed
noncomputable def c912 : VerifiedNonhalting4 := ⟨c912M,
  GhostNGram.check_neverHalts c912M c912S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c912t_closed)⟩
noncomputable def c913M : Machine 4 := unpackMachine4 20523117437
noncomputable def c913tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3cffc0c3cf0f00f000c3c30fcc3cf0
noncomputable def c913tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f34ccdf3340f103f0cfcf3f03f1
noncomputable def c913tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16188) c913tll c913tlr
noncomputable def c913trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcfbc3e3cfbfc2f00bf02f308c3e
noncomputable def c913trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcfc33f3cfcc3ff3f8ffefffbc3f
noncomputable def c913tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c913trl c913trr
noncomputable def c913t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16333) c913tl c913tr
noncomputable def c913S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c913t⟩
theorem c913tll_closed : every (GhostNGram.checkLocal c913M c913S 1) c913tll.values = true := by
  decide +kernel
theorem c913tlr_closed : every (GhostNGram.checkLocal c913M c913S 1) c913tlr.values = true := by
  decide +kernel
theorem c913tl_closed : every (GhostNGram.checkLocal c913M c913S 1) c913tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16188) c913tll c913tlr (by decide +kernel) c913tll_closed c913tlr_closed
theorem c913trl_closed : every (GhostNGram.checkLocal c913M c913S 1) c913trl.values = true := by
  decide +kernel
theorem c913trr_closed : every (GhostNGram.checkLocal c913M c913S 1) c913trr.values = true := by
  decide +kernel
theorem c913tr_closed : every (GhostNGram.checkLocal c913M c913S 1) c913tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c913trl c913trr (by decide +kernel) c913trl_closed c913trr_closed
theorem c913t_closed : every (GhostNGram.checkLocal c913M c913S 1) c913t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16333) c913tl c913tr (by decide +kernel) c913tl_closed c913tr_closed
noncomputable def c913 : VerifiedNonhalting4 := ⟨c913M,
  GhostNGram.check_neverHalts c913M c913S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c913t_closed)⟩
noncomputable def c914M : Machine 4 := unpackMachine4 20523189437
noncomputable def c914tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3f7cfc03c4cfdf0f00fc00c3c3030f0cfc
noncomputable def c914tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3f3ffbffe30ffcfe30fbc3e33f83fe
noncomputable def c914t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c914tl c914tr
noncomputable def c914S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c914t⟩
theorem c914tl_closed : every (GhostNGram.checkLocal c914M c914S 1) c914tl.values = true := by
  decide +kernel
theorem c914tr_closed : every (GhostNGram.checkLocal c914M c914S 1) c914tr.values = true := by
  decide +kernel
theorem c914t_closed : every (GhostNGram.checkLocal c914M c914S 1) c914t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c914tl c914tr (by decide +kernel) c914tl_closed c914tr_closed
noncomputable def c914 : VerifiedNonhalting4 := ⟨c914M,
  GhostNGram.check_neverHalts c914M c914S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c914t_closed)⟩
noncomputable def c915M : Machine 4 := unpackMachine4 20523197437
noncomputable def c915tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf10fc4ffcf3f03fcfff3c3c03f03f000c3c3030f0cfc
noncomputable def c915tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfffffffc3ffff8c3f0ffccfef3f8c3ef3f7c02f0f8ffe
noncomputable def c915t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c915tl c915tr
noncomputable def c915S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c915t⟩
theorem c915tl_closed : every (GhostNGram.checkLocal c915M c915S 1) c915tl.values = true := by
  decide +kernel
theorem c915tr_closed : every (GhostNGram.checkLocal c915M c915S 1) c915tr.values = true := by
  decide +kernel
theorem c915t_closed : every (GhostNGram.checkLocal c915M c915S 1) c915t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c915tl c915tr (by decide +kernel) c915tl_closed c915tr_closed
noncomputable def c915 : VerifiedNonhalting4 := ⟨c915M,
  GhostNGram.check_neverHalts c915M c915S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c915t_closed)⟩
noncomputable def c916M : Machine 4 := unpackMachine4 20523109457
noncomputable def c916tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0d03c43f13034cfc00c00f003f3cfc
noncomputable def c916tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0fc03f30ffc3ef00803e30f8cfe
noncomputable def c916t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c916tl c916tr
noncomputable def c916S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c916t⟩
theorem c916tl_closed : every (GhostNGram.checkLocal c916M c916S 1) c916tl.values = true := by
  decide +kernel
theorem c916tr_closed : every (GhostNGram.checkLocal c916M c916S 1) c916tr.values = true := by
  decide +kernel
theorem c916t_closed : every (GhostNGram.checkLocal c916M c916S 1) c916t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c916tl c916tr (by decide +kernel) c916tl_closed c916tr_closed
noncomputable def c916 : VerifiedNonhalting4 := ⟨c916M,
  GhostNGram.check_neverHalts c916M c916S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c916t_closed)⟩
noncomputable def c917M : Machine 4 := unpackMachine4 20523117457
noncomputable def c917t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0fc03f30ffc3ef008c3e33f8c0d03c43f133f003003c00fcf3f3c0d
noncomputable def c917S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c917t⟩
theorem c917t_closed : every (GhostNGram.checkLocal c917M c917S 1) c917t.values = true := by
  decide +kernel
noncomputable def c917 : VerifiedNonhalting4 := ⟨c917M,
  GhostNGram.check_neverHalts c917M c917S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c917t_closed)⟩
noncomputable def c918M : Machine 4 := unpackMachine4 20523189457
noncomputable def c918t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fcc3e03f8c3d00c00fc03c7c02
noncomputable def c918S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c918t⟩
theorem c918t_closed : every (GhostNGram.checkLocal c918M c918S 1) c918t.values = true := by
  decide +kernel
noncomputable def c918 : VerifiedNonhalting4 := ⟨c918M,
  GhostNGram.check_neverHalts c918M c918S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c918t_closed)⟩
noncomputable def c919M : Machine 4 := unpackMachine4 20523197457
noncomputable def c919tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xffd33f7cfd30f40f10fc7c3d3ff3cfc0ff00fc00c03f033f3ffc
noncomputable def c919tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fff0ffcfff33ffc3f03ffcfffffbcfe3ffbc3ef008c3e33f8c3f
noncomputable def c919t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c919tl c919tr
noncomputable def c919S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c919t⟩
theorem c919tl_closed : every (GhostNGram.checkLocal c919M c919S 1) c919tl.values = true := by
  decide +kernel
theorem c919tr_closed : every (GhostNGram.checkLocal c919M c919S 1) c919tr.values = true := by
  decide +kernel
theorem c919t_closed : every (GhostNGram.checkLocal c919M c919S 1) c919t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c919tl c919tr (by decide +kernel) c919tl_closed c919tr_closed
noncomputable def c919 : VerifiedNonhalting4 := ⟨c919M,
  GhostNGram.check_neverHalts c919M c919S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c919t_closed)⟩
noncomputable def c920M : Machine 4 := unpackMachine4 20523045477
noncomputable def c920t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 6 0x30f8c3f03c403003f3c02
noncomputable def c920S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c920t⟩
theorem c920t_closed : every (GhostNGram.checkLocal c920M c920S 1) c920t.values = true := by
  decide +kernel
noncomputable def c920 : VerifiedNonhalting4 := ⟨c920M,
  GhostNGram.check_neverHalts c920M c920S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c920t_closed)⟩
noncomputable def c921M : Machine 4 := unpackMachine4 20523045497
noncomputable def c921t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 6 0x30f8c3f03c403003f3c02
noncomputable def c921S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c921t⟩
theorem c921t_closed : every (GhostNGram.checkLocal c921M c921S 1) c921t.values = true := by
  decide +kernel
noncomputable def c921 : VerifiedNonhalting4 := ⟨c921M,
  GhostNGram.check_neverHalts c921M c921S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c921t_closed)⟩
noncomputable def c922M : Machine 4 := unpackMachine4 20523045537
noncomputable def c922tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf10ff0ffcfff0cfc00c03f003f3cfc
noncomputable def c922tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3f3ffbffe30fccfef008c3ef0fbcfe
noncomputable def c922t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c922tl c922tr
noncomputable def c922S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c922t⟩
theorem c922tl_closed : every (GhostNGram.checkLocal c922M c922S 1) c922tl.values = true := by
  decide +kernel
theorem c922tr_closed : every (GhostNGram.checkLocal c922M c922S 1) c922tr.values = true := by
  decide +kernel
theorem c922t_closed : every (GhostNGram.checkLocal c922M c922S 1) c922t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c922tl c922tr (by decide +kernel) c922tl_closed c922tr_closed
noncomputable def c922 : VerifiedNonhalting4 := ⟨c922M,
  GhostNGram.check_neverHalts c922M c922S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c922t_closed)⟩
noncomputable def c923M : Machine 4 := unpackMachine4 20587045577
noncomputable def c923tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf080f10fc7c0203f0cfc00c00f00fc3cfc
noncomputable def c923tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3ffff830330fc3fef0f8cfef3f8ffe
noncomputable def c923t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c923tl c923tr
noncomputable def c923S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c923t⟩
theorem c923tl_closed : every (GhostNGram.checkLocal c923M c923S 1) c923tl.values = true := by
  decide +kernel
theorem c923tr_closed : every (GhostNGram.checkLocal c923M c923S 1) c923tr.values = true := by
  decide +kernel
theorem c923t_closed : every (GhostNGram.checkLocal c923M c923S 1) c923t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c923tl c923tr (by decide +kernel) c923tl_closed c923tr_closed
noncomputable def c923 : VerifiedNonhalting4 := ⟨c923M,
  GhostNGram.check_neverHalts c923M c923S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c923t_closed)⟩
noncomputable def c924M : Machine 4 := unpackMachine4 20651045577
noncomputable def c924tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3e0fc7c020f0bcfc00c00fc33f00f1
noncomputable def c924tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0fc30330fcffe33fbcfe0ffbffe
noncomputable def c924t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c924tl c924tr
noncomputable def c924S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c924t⟩
theorem c924tl_closed : every (GhostNGram.checkLocal c924M c924S 1) c924tl.values = true := by
  decide +kernel
theorem c924tr_closed : every (GhostNGram.checkLocal c924M c924S 1) c924tr.values = true := by
  decide +kernel
theorem c924t_closed : every (GhostNGram.checkLocal c924M c924S 1) c924t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c924tl c924tr (by decide +kernel) c924tl_closed c924tr_closed
noncomputable def c924 : VerifiedNonhalting4 := ⟨c924M,
  GhostNGram.check_neverHalts c924M c924S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c924t_closed)⟩
noncomputable def c925M : Machine 4 := unpackMachine4 20715045577
noncomputable def c925t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3f0f08c3e0c0fc0200c00fc03c40c2
noncomputable def c925S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c925t⟩
theorem c925t_closed : every (GhostNGram.checkLocal c925M c925S 1) c925t.values = true := by
  decide +kernel
noncomputable def c925 : VerifiedNonhalting4 := ⟨c925M,
  GhostNGram.check_neverHalts c925M c925S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c925t_closed)⟩
noncomputable def c926M : Machine 4 := unpackMachine4 20779045577
noncomputable def c926tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30fbc3e0fc7c020f08cfcf3f03f000c00f003f00f1
noncomputable def c926tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fc3ff00fcc3ff0fc303030cffef3f83fefff83c3
noncomputable def c926t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c926tl c926tr
noncomputable def c926S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c926t⟩
theorem c926tl_closed : every (GhostNGram.checkLocal c926M c926S 1) c926tl.values = true := by
  decide +kernel
theorem c926tr_closed : every (GhostNGram.checkLocal c926M c926S 1) c926tr.values = true := by
  decide +kernel
theorem c926t_closed : every (GhostNGram.checkLocal c926M c926S 1) c926t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c926tl c926tr (by decide +kernel) c926tl_closed c926tr_closed
noncomputable def c926 : VerifiedNonhalting4 := ⟨c926M,
  GhostNGram.check_neverHalts c926M c926S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c926t_closed)⟩
noncomputable def c927M : Machine 4 := unpackMachine4 20907045577
noncomputable def c927t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3f3cfcf3eff08c3e0c0ff02f3080f100c00fcf0083c2
noncomputable def c927S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c927t⟩
theorem c927t_closed : every (GhostNGram.checkLocal c927M c927S 1) c927t.values = true := by
  decide +kernel
noncomputable def c927 : VerifiedNonhalting4 := ⟨c927M,
  GhostNGram.check_neverHalts c927M c927S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c927t_closed)⟩
noncomputable def c928M : Machine 4 := unpackMachine4 20971045577
noncomputable def c928tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fc2f3083c23c08c02f00bf0203c7cfc00c40fc00c00f033f03f1
noncomputable def c928tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cfff3f30fc30300ffc3f3ffbcfe0ffbf3ef0f8f3e33fbffe
noncomputable def c928t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c928tl c928tr
noncomputable def c928S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c928t⟩
theorem c928tl_closed : every (GhostNGram.checkLocal c928M c928S 1) c928tl.values = true := by
  decide +kernel
theorem c928tr_closed : every (GhostNGram.checkLocal c928M c928S 1) c928tr.values = true := by
  decide +kernel
theorem c928t_closed : every (GhostNGram.checkLocal c928M c928S 1) c928t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c928tl c928tr (by decide +kernel) c928tl_closed c928tr_closed
noncomputable def c928 : VerifiedNonhalting4 := ⟨c928M,
  GhostNGram.check_neverHalts c928M c928S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c928t_closed)⟩
noncomputable def c929M : Machine 4 := unpackMachine4 21035045577
noncomputable def c929t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf3f0c0cc3f3cfbfc230f8003f30bc02fc080f100c00fc00083c2
noncomputable def c929S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c929t⟩
theorem c929t_closed : every (GhostNGram.checkLocal c929M c929S 1) c929t.values = true := by
  decide +kernel
noncomputable def c929 : VerifiedNonhalting4 := ⟨c929M,
  GhostNGram.check_neverHalts c929M c929S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c929t_closed)⟩
noncomputable def c930M : Machine 4 := unpackMachine4 21099045577
noncomputable def c930t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30fcf3f000cc3e3cf83030f0bf02f3080f100c00fcf00bfc2
noncomputable def c930S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c930t⟩
theorem c930t_closed : every (GhostNGram.checkLocal c930M c930S 1) c930t.values = true := by
  decide +kernel
noncomputable def c930 : VerifiedNonhalting4 := ⟨c930M,
  GhostNGram.check_neverHalts c930M c930S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c930t_closed)⟩
noncomputable def c931M : Machine 4 := unpackMachine4 21291045577
noncomputable def c931tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c233c4ff1f00bcfc00c00fc33f00f1
noncomputable def c931tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3ffff833330fc3fef0f8cfef3f8ffe
noncomputable def c931t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c931tl c931tr
noncomputable def c931S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c931t⟩
theorem c931tl_closed : every (GhostNGram.checkLocal c931M c931S 1) c931tl.values = true := by
  decide +kernel
theorem c931tr_closed : every (GhostNGram.checkLocal c931M c931S 1) c931tr.values = true := by
  decide +kernel
theorem c931t_closed : every (GhostNGram.checkLocal c931M c931S 1) c931t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c931tl c931tr (by decide +kernel) c931tl_closed c931tr_closed
noncomputable def c931 : VerifiedNonhalting4 := ⟨c931M,
  GhostNGram.check_neverHalts c931M c931S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c931t_closed)⟩
noncomputable def c932M : Machine 4 := unpackMachine4 21355045577
noncomputable def c932tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f0bfc2f30bf0233083c20fc7cfc03c40fc00c00f033f3c02
noncomputable def c932tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cfff3ff0fc33330fc33f3ffbcfe0ffbf3ef0f8f3e33fbffe
noncomputable def c932t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c932tl c932tr
noncomputable def c932S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c932t⟩
theorem c932tl_closed : every (GhostNGram.checkLocal c932M c932S 1) c932tl.values = true := by
  decide +kernel
theorem c932tr_closed : every (GhostNGram.checkLocal c932M c932S 1) c932tr.values = true := by
  decide +kernel
theorem c932t_closed : every (GhostNGram.checkLocal c932M c932S 1) c932t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c932tl c932tr (by decide +kernel) c932tl_closed c932tr_closed
noncomputable def c932 : VerifiedNonhalting4 := ⟨c932M,
  GhostNGram.check_neverHalts c932M c932S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c932t_closed)⟩
noncomputable def c933M : Machine 4 := unpackMachine4 21419045577
noncomputable def c933tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3ef0f80f1f0083c2f3f0ffc00c00fc33f3ffc
noncomputable def c933tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfffffcff330ffc3ffff8333f3f83fe3ff8cf3
noncomputable def c933t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c933tl c933tr
noncomputable def c933S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c933t⟩
theorem c933tl_closed : every (GhostNGram.checkLocal c933M c933S 1) c933tl.values = true := by
  decide +kernel
theorem c933tr_closed : every (GhostNGram.checkLocal c933M c933S 1) c933tr.values = true := by
  decide +kernel
theorem c933t_closed : every (GhostNGram.checkLocal c933M c933S 1) c933t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c933tl c933tr (by decide +kernel) c933tl_closed c933tr_closed
noncomputable def c933 : VerifiedNonhalting4 := ⟨c933M,
  GhostNGram.check_neverHalts c933M c933S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c933t_closed)⟩
noncomputable def c934M : Machine 4 := unpackMachine4 21547045577
noncomputable def c934tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3fc230fbcc2f00bf020f0bcfc03c40fc00c00f033f03f1
noncomputable def c934tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cfff3f0cccc3ff0fc3fe3ff8cfe3cfbf3ef3fbffe
noncomputable def c934t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c934tl c934tr
noncomputable def c934S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c934t⟩
theorem c934tl_closed : every (GhostNGram.checkLocal c934M c934S 1) c934tl.values = true := by
  decide +kernel
theorem c934tr_closed : every (GhostNGram.checkLocal c934M c934S 1) c934tr.values = true := by
  decide +kernel
theorem c934t_closed : every (GhostNGram.checkLocal c934M c934S 1) c934t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c934tl c934tr (by decide +kernel) c934tl_closed c934tr_closed
noncomputable def c934 : VerifiedNonhalting4 := ⟨c934M,
  GhostNGram.check_neverHalts c934M c934S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c934t_closed)⟩
noncomputable def c935M : Machine 4 := unpackMachine4 21611045577
noncomputable def c935t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3f3cfcf3eff08c3e0ccff02f3080f100c00fcf0083c2
noncomputable def c935S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c935t⟩
theorem c935t_closed : every (GhostNGram.checkLocal c935M c935S 1) c935t.values = true := by
  decide +kernel
noncomputable def c935 : VerifiedNonhalting4 := ⟨c935M,
  GhostNGram.check_neverHalts c935M c935S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c935t_closed)⟩
noncomputable def c936M : Machine 4 := unpackMachine4 21675045577
noncomputable def c936t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30fcf3f3cfbfc230f8333f30bf0203080f100c00fcf0083c2
noncomputable def c936S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c936t⟩
theorem c936t_closed : every (GhostNGram.checkLocal c936M c936S 1) c936t.values = true := by
  decide +kernel
noncomputable def c936 : VerifiedNonhalting4 := ⟨c936M,
  GhostNGram.check_neverHalts c936M c936S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c936t_closed)⟩
noncomputable def c937M : Machine 4 := unpackMachine4 21739045577
noncomputable def c937t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf3f0fccc3f0cccc3e3cf80f30f0bf02f3080f100c00fcf00bfc2
noncomputable def c937S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c937t⟩
theorem c937t_closed : every (GhostNGram.checkLocal c937M c937S 1) c937t.values = true := by
  decide +kernel
noncomputable def c937 : VerifiedNonhalting4 := ⟨c937M,
  GhostNGram.check_neverHalts c937M c937S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c937t_closed)⟩
noncomputable def c938M : Machine 4 := unpackMachine4 20587045597
noncomputable def c938t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc3f30f83c303c403003f3c02
noncomputable def c938S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c938t⟩
theorem c938t_closed : every (GhostNGram.checkLocal c938M c938S 1) c938t.values = true := by
  decide +kernel
noncomputable def c938 : VerifiedNonhalting4 := ⟨c938M,
  GhostNGram.check_neverHalts c938M c938S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c938t_closed)⟩
noncomputable def c939M : Machine 4 := unpackMachine4 20715045597
noncomputable def c939t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fc0fe0f0fc0200c00fc03c4c3e
noncomputable def c939S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c939t⟩
theorem c939t_closed : every (GhostNGram.checkLocal c939M c939S 1) c939t.values = true := by
  decide +kernel
noncomputable def c939 : VerifiedNonhalting4 := ⟨c939M,
  GhostNGram.check_neverHalts c939M c939S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c939t_closed)⟩
noncomputable def c940M : Machine 4 := unpackMachine4 20779045597
noncomputable def c940tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf008c3efff00f10fc7cfc0ff00fc00c03f033f0ffc
noncomputable def c940tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfffffffc3f03fc3fffff83c333fbcfe3ff8c3f
noncomputable def c940t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c940tl c940tr
noncomputable def c940S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c940t⟩
theorem c940tl_closed : every (GhostNGram.checkLocal c940M c940S 1) c940tl.values = true := by
  decide +kernel
theorem c940tr_closed : every (GhostNGram.checkLocal c940M c940S 1) c940tr.values = true := by
  decide +kernel
theorem c940t_closed : every (GhostNGram.checkLocal c940M c940S 1) c940t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c940tl c940tr (by decide +kernel) c940tl_closed c940tr_closed
noncomputable def c940 : VerifiedNonhalting4 := ⟨c940M,
  GhostNGram.check_neverHalts c940M c940S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c940t_closed)⟩
noncomputable def c941M : Machine 4 := unpackMachine4 20907045597
noncomputable def c941t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3f3cfcf3eff08c3e0f0fc02fc080fc00c033003c7cc2
noncomputable def c941S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c941t⟩
theorem c941t_closed : every (GhostNGram.checkLocal c941M c941S 1) c941t.values = true := by
  decide +kernel
noncomputable def c941 : VerifiedNonhalting4 := ⟨c941M,
  GhostNGram.check_neverHalts c941M c941S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c941t_closed)⟩
noncomputable def c942M : Machine 4 := unpackMachine4 20971045597
noncomputable def c942tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ff3cfc0ff00fc00c00f00fc0cfc
noncomputable def c942tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f08cc2f30bc020cc40f10fc7f02
noncomputable def c942tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c942tll c942tlr
noncomputable def c942trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffbcfe3ffbf3e30fbc3e3cf8cfe
noncomputable def c942trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffcf3f30ffc3f0cfff3f
noncomputable def c942tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 963) c942trl c942trr
noncomputable def c942t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16322) c942tl c942tr
noncomputable def c942S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c942t⟩
theorem c942tll_closed : every (GhostNGram.checkLocal c942M c942S 1) c942tll.values = true := by
  decide +kernel
theorem c942tlr_closed : every (GhostNGram.checkLocal c942M c942S 1) c942tlr.values = true := by
  decide +kernel
theorem c942tl_closed : every (GhostNGram.checkLocal c942M c942S 1) c942tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c942tll c942tlr (by decide +kernel) c942tll_closed c942tlr_closed
theorem c942trl_closed : every (GhostNGram.checkLocal c942M c942S 1) c942trl.values = true := by
  decide +kernel
theorem c942trr_closed : every (GhostNGram.checkLocal c942M c942S 1) c942trr.values = true := by
  decide +kernel
theorem c942tr_closed : every (GhostNGram.checkLocal c942M c942S 1) c942tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 963) c942trl c942trr (by decide +kernel) c942trl_closed c942trr_closed
theorem c942t_closed : every (GhostNGram.checkLocal c942M c942S 1) c942t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16322) c942tl c942tr (by decide +kernel) c942tl_closed c942tr_closed
noncomputable def c942 : VerifiedNonhalting4 := ⟨c942M,
  GhostNGram.check_neverHalts c942M c942S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c942t_closed)⟩
noncomputable def c943M : Machine 4 := unpackMachine4 21035045597
noncomputable def c943t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf3f0f0cc3f3cfbfc230f8003fc0bc020c080f100c00fc000bcc2
noncomputable def c943S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c943t⟩
theorem c943t_closed : every (GhostNGram.checkLocal c943M c943S 1) c943t.values = true := by
  decide +kernel
noncomputable def c943 : VerifiedNonhalting4 := ⟨c943M,
  GhostNGram.check_neverHalts c943M c943S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c943t_closed)⟩
noncomputable def c944M : Machine 4 := unpackMachine4 21099045597
noncomputable def c944t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30fcf3f0c0cf3e000c3c3ff0bf02f3080f100c00fcf008c3e
noncomputable def c944S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c944t⟩
theorem c944t_closed : every (GhostNGram.checkLocal c944M c944S 1) c944t.values = true := by
  decide +kernel
noncomputable def c944 : VerifiedNonhalting4 := ⟨c944M,
  GhostNGram.check_neverHalts c944M c944S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c944t_closed)⟩
noncomputable def c945M : Machine 4 := unpackMachine4 21227045597
noncomputable def c945tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f1f008ffcfff00f133f3cfc00c03f003f03fc
noncomputable def c945tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffcc3ff0fc3ff3ffbffef0f8cfef3f83f3
noncomputable def c945t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c945tl c945tr
noncomputable def c945S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c945t⟩
theorem c945tl_closed : every (GhostNGram.checkLocal c945M c945S 1) c945tl.values = true := by
  decide +kernel
theorem c945tr_closed : every (GhostNGram.checkLocal c945M c945S 1) c945tr.values = true := by
  decide +kernel
theorem c945t_closed : every (GhostNGram.checkLocal c945M c945S 1) c945t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c945tl c945tr (by decide +kernel) c945tl_closed c945tr_closed
noncomputable def c945 : VerifiedNonhalting4 := ⟨c945M,
  GhostNGram.check_neverHalts c945M c945S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c945t_closed)⟩
noncomputable def c946M : Machine 4 := unpackMachine4 21355045597
noncomputable def c946tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f1f008ffcfff00f133f3cfc00c03f003f03fc
noncomputable def c946tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffcc3ff0fc3ff3ffbffef0f8cfef3f83f3
noncomputable def c946t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c946tl c946tr
noncomputable def c946S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c946t⟩
theorem c946tl_closed : every (GhostNGram.checkLocal c946M c946S 1) c946tl.values = true := by
  decide +kernel
theorem c946tr_closed : every (GhostNGram.checkLocal c946M c946S 1) c946tr.values = true := by
  decide +kernel
theorem c946t_closed : every (GhostNGram.checkLocal c946M c946S 1) c946t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c946tl c946tr (by decide +kernel) c946tl_closed c946tr_closed
noncomputable def c946 : VerifiedNonhalting4 := ⟨c946M,
  GhostNGram.check_neverHalts c946M c946S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c946t_closed)⟩
noncomputable def c947M : Machine 4 := unpackMachine4 21419045597
noncomputable def c947t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ffc3f330fccff03c7c0200c00fc0ff0c3e
noncomputable def c947S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c947t⟩
theorem c947t_closed : every (GhostNGram.checkLocal c947M c947S 1) c947t.values = true := by
  decide +kernel
noncomputable def c947 : VerifiedNonhalting4 := ⟨c947M,
  GhostNGram.check_neverHalts c947M c947S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c947t_closed)⟩
noncomputable def c948M : Machine 4 := unpackMachine4 21547045597
noncomputable def c948tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f1f008ffcfff00f133f3cfc00c03f003f03fc
noncomputable def c948tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffcc3ff0fc3ff3ffbffef0f8cfef3f83f3
noncomputable def c948t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c948tl c948tr
noncomputable def c948S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c948t⟩
theorem c948tl_closed : every (GhostNGram.checkLocal c948M c948S 1) c948tl.values = true := by
  decide +kernel
theorem c948tr_closed : every (GhostNGram.checkLocal c948M c948S 1) c948tr.values = true := by
  decide +kernel
theorem c948t_closed : every (GhostNGram.checkLocal c948M c948S 1) c948t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c948tl c948tr (by decide +kernel) c948tl_closed c948tr_closed
noncomputable def c948 : VerifiedNonhalting4 := ⟨c948M,
  GhostNGram.check_neverHalts c948M c948S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c948t_closed)⟩
noncomputable def c949M : Machine 4 := unpackMachine4 21611045597
noncomputable def c949tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f1f008ffcfff00f133f3cfc00c03f003f03fc
noncomputable def c949tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffcc3ff0fc3ff3ffbffef0f8cfef3f83f3
noncomputable def c949t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c949tl c949tr
noncomputable def c949S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c949t⟩
theorem c949tl_closed : every (GhostNGram.checkLocal c949M c949S 1) c949tl.values = true := by
  decide +kernel
theorem c949tr_closed : every (GhostNGram.checkLocal c949M c949S 1) c949tr.values = true := by
  decide +kernel
theorem c949t_closed : every (GhostNGram.checkLocal c949M c949S 1) c949t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c949tl c949tr (by decide +kernel) c949tl_closed c949tr_closed
noncomputable def c949 : VerifiedNonhalting4 := ⟨c949M,
  GhostNGram.check_neverHalts c949M c949S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c949t_closed)⟩
noncomputable def c950M : Machine 4 := unpackMachine4 21675045597
noncomputable def c950t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf3f0fccc3f3cfbfc230f8333f30bf0203080f100c00fcf0083c2
noncomputable def c950S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c950t⟩
theorem c950t_closed : every (GhostNGram.checkLocal c950M c950S 1) c950t.values = true := by
  decide +kernel
noncomputable def c950 : VerifiedNonhalting4 := ⟨c950M,
  GhostNGram.check_neverHalts c950M c950S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c950t_closed)⟩
noncomputable def c951M : Machine 4 := unpackMachine4 21739045597
noncomputable def c951t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc3f30f83f303c403003f3c02
noncomputable def c951S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c951t⟩
theorem c951t_closed : every (GhostNGram.checkLocal c951M c951S 1) c951t.values = true := by
  decide +kernel
noncomputable def c951 : VerifiedNonhalting4 := ⟨c951M,
  GhostNGram.check_neverHalts c951M c951S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c951t_closed)⟩
noncomputable def c952M : Machine 4 := unpackMachine4 21803093217
noncomputable def c952t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3f3cffcc230f8f3e0337c0200c033003c7f02
noncomputable def c952S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c952t⟩
theorem c952t_closed : every (GhostNGram.checkLocal c952M c952S 1) c952t.values = true := by
  decide +kernel
noncomputable def c952 : VerifiedNonhalting4 := ⟨c952M,
  GhostNGram.check_neverHalts c952M c952S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c952t_closed)⟩
noncomputable def c953M : Machine 4 := unpackMachine4 22187109217
noncomputable def c953t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30fcf3f30f8f3e000c302fc080cd00c00f1f00bcc2
noncomputable def c953S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c953t⟩
theorem c953t_closed : every (GhostNGram.checkLocal c953M c953S 1) c953t.values = true := by
  decide +kernel
noncomputable def c953 : VerifiedNonhalting4 := ⟨c953M,
  GhostNGram.check_neverHalts c953M c953S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c953t_closed)⟩
noncomputable def c954M : Machine 4 := unpackMachine4 22827109217
noncomputable def c954tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x330bcc2f008302fc080cd33340f100c00f00fc7ccd
noncomputable def c954tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3ffcfcc3ff0fc33ffcf8cfef0f833e3cf8033
noncomputable def c954t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c954tl c954tr
noncomputable def c954S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c954t⟩
theorem c954tl_closed : every (GhostNGram.checkLocal c954M c954S 1) c954tl.values = true := by
  decide +kernel
theorem c954tr_closed : every (GhostNGram.checkLocal c954M c954S 1) c954tr.values = true := by
  decide +kernel
theorem c954t_closed : every (GhostNGram.checkLocal c954M c954S 1) c954t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c954tl c954tr (by decide +kernel) c954tl_closed c954tr_closed
noncomputable def c954 : VerifiedNonhalting4 := ⟨c954M,
  GhostNGram.check_neverHalts c954M c954S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c954t_closed)⟩
noncomputable def c955M : Machine 4 := unpackMachine4 22187117217
noncomputable def c955t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3f3cfcc3e3cf8303f00bf0200c00f10337cc2
noncomputable def c955S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c955t⟩
theorem c955t_closed : every (GhostNGram.checkLocal c955M c955S 1) c955t.values = true := by
  decide +kernel
noncomputable def c955 : VerifiedNonhalting4 := ⟨c955M,
  GhostNGram.check_neverHalts c955M c955S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c955t_closed)⟩
noncomputable def c956M : Machine 4 := unpackMachine4 22827117217
noncomputable def c956tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf30bccdf00bf020fc40cd00c00f003c4ccd
noncomputable def c956tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcffc3f0cfcf3f33f8333f0f8f3efcf8c3f
noncomputable def c956t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c956tl c956tr
noncomputable def c956S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c956t⟩
theorem c956tl_closed : every (GhostNGram.checkLocal c956M c956S 1) c956tl.values = true := by
  decide +kernel
theorem c956tr_closed : every (GhostNGram.checkLocal c956M c956S 1) c956tr.values = true := by
  decide +kernel
theorem c956t_closed : every (GhostNGram.checkLocal c956M c956S 1) c956t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c956tl c956tr (by decide +kernel) c956tl_closed c956tr_closed
noncomputable def c956 : VerifiedNonhalting4 := ⟨c956M,
  GhostNGram.check_neverHalts c956M c956S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c956t_closed)⟩
noncomputable def c957M : Machine 4 := unpackMachine4 21803173377
noncomputable def c957tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x19bd1e580029b2d48e000b2cb5238054800030201520966f14054de59bc5000a000123800000d96950001968ca040005d59281000b2cde890000000018000006cb46000004b2d1800000000ca040005e59695
noncomputable def c957tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x2a639bcb3bca988012cef000b9bcb3bc0028006ca72a62004b798a98e6f2de600019bab2fca988006de64c772cde528007cb37552015379662d805dcb3792a015203662d805482598b64c760002528002e6eade6
noncomputable def c957t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1313588906266) c957tl c957tr
noncomputable def c957S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x1796412c80d9966f9bc80094b2d365b9ba80030000), (unpackWindows 4 3 5 0x2a6202a40028000), c957t⟩
theorem c957tl_closed : every (GhostNGram.checkLocal c957M c957S 2) c957tl.values = true := by
  decide +kernel
theorem c957tr_closed : every (GhostNGram.checkLocal c957M c957S 2) c957tr.values = true := by
  decide +kernel
theorem c957t_closed : every (GhostNGram.checkLocal c957M c957S 2) c957t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1313588906266) c957tl c957tr (by decide +kernel) c957tl_closed c957tr_closed
noncomputable def c957 : VerifiedNonhalting4 := ⟨c957M,
  GhostNGram.check_neverHalts c957M c957S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c957t_closed)⟩
noncomputable def c958M : Machine 4 := unpackMachine4 21803173397
noncomputable def c958tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xa00012380029b2d48e01537966f140005d5969501520966f14054800030200017a3ca0400000032810001968ca040002b2d180000000006000001b2d180000b2cde89000000d9695
noncomputable def c958tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0xa988012cef2a639bcb3bc0028006ca72a639bab79800066f4797000b9bab3bc002e6f4dbe01772cdd54805480d98b64c76000246931dcb3792a015375662d8a988006de6
noncomputable def c958t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 716362894) c958tl c958tr
noncomputable def c958S : GhostNGram.Certificate 4 := ⟨(unpackWindows 13 3 5 0x5e5904b3756406ccb37cde99bc80092b2d365b9ba80030000), (unpackWindows 4 3 5 0x2a6202a40028000), c958t⟩
theorem c958tl_closed : every (GhostNGram.checkLocal c958M c958S 2) c958tl.values = true := by
  decide +kernel
theorem c958tr_closed : every (GhostNGram.checkLocal c958M c958S 2) c958tr.values = true := by
  decide +kernel
theorem c958t_closed : every (GhostNGram.checkLocal c958M c958S 2) c958t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 716362894) c958tl c958tr (by decide +kernel) c958tl_closed c958tr_closed
noncomputable def c958 : VerifiedNonhalting4 := ⟨c958M,
  GhostNGram.check_neverHalts c958M c958S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c958t_closed)⟩
noncomputable def c959M : Machine 4 := unpackMachine4 21803173577
noncomputable def c959tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x6ef5796000a00012380029b6d48e0656096ef14054825bbc503d6096ef1405480003020001b68ca0400ccb77aac0000000ca04002cb77aa4000000006000001b6d180001f2ddeab000000db695
noncomputable def c959tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x32b88012df72a62004b7ddeb88012df7cae2004bbb8a988006eee7ae2004bbb80028006da70656096e37800ccb775d603d6096e37971e800094a0152036e2d80006ef5cbe001f2ddd7580006ef5ce6
noncomputable def c959t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1313857341722) c959tl c959tr
noncomputable def c959S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x96c06dcb7700246db40030000), (unpackWindows 10 3 5 0xce5717ae254c4007832b03d602a40028000), c959t⟩
theorem c959tl_closed : every (GhostNGram.checkLocal c959M c959S 2) c959tl.values = true := by
  decide +kernel
theorem c959tr_closed : every (GhostNGram.checkLocal c959M c959S 2) c959tr.values = true := by
  decide +kernel
theorem c959t_closed : every (GhostNGram.checkLocal c959M c959S 2) c959t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1313857341722) c959tl c959tr (by decide +kernel) c959tl_closed c959tr_closed
noncomputable def c959 : VerifiedNonhalting4 := ⟨c959M,
  GhostNGram.check_neverHalts c959M c959S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c959t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part177
