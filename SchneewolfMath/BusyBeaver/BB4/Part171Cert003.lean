import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part171
noncomputable def c575M : Machine 4 := unpackMachine4 6292645457
noncomputable def c575tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf08fc20308cc2f3080f1f008c3100c003c3cc7f02
noncomputable def c575tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3cf0f0fcf3f3303f33303cf0333038f0e0ccf0f3
noncomputable def c575t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16322) c575tl c575tr
noncomputable def c575S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c575t⟩
theorem c575tl_closed : every (GhostNGram.checkLocal c575M c575S 1) c575tl.values = true := by
  decide +kernel
theorem c575tr_closed : every (GhostNGram.checkLocal c575M c575S 1) c575tr.values = true := by
  decide +kernel
theorem c575t_closed : every (GhostNGram.checkLocal c575M c575S 1) c575t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16322) c575tl c575tr (by decide +kernel) c575tl_closed c575tr_closed
noncomputable def c575 : VerifiedNonhalting4 := ⟨c575M,
  GhostNGram.check_neverHalts c575M c575S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c575t_closed)⟩
noncomputable def c576M : Machine 4 := unpackMachine4 7700645457
noncomputable def c576t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc0ff008c0e30c403000f00f1
noncomputable def c576S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c576t⟩
theorem c576t_closed : every (GhostNGram.checkLocal c576M c576S 1) c576t.values = true := by
  decide +kernel
noncomputable def c576 : VerifiedNonhalting4 := ⟨c576M,
  GhostNGram.check_neverHalts c576M c576S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c576t_closed)⟩
noncomputable def c577M : Machine 4 := unpackMachine4 10260645457
noncomputable def c577t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303c00e30380f100c003c30c7c02
noncomputable def c577S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c577t⟩
theorem c577t_closed : every (GhostNGram.checkLocal c577M c577S 1) c577t.values = true := by
  decide +kernel
noncomputable def c577 : VerifiedNonhalting4 := ⟨c577M,
  GhostNGram.check_neverHalts c577M c577S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c577t_closed)⟩
noncomputable def c578M : Machine 4 := unpackMachine4 11924645457
noncomputable def c578t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0f3038003003c0f100c003c30c7c02
noncomputable def c578S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c578t⟩
theorem c578t_closed : every (GhostNGram.checkLocal c578M c578S 1) c578t.values = true := by
  decide +kernel
noncomputable def c578 : VerifiedNonhalting4 := ⟨c578M,
  GhostNGram.check_neverHalts c578M c578S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c578t_closed)⟩
noncomputable def c579M : Machine 4 := unpackMachine4 11988645457
noncomputable def c579t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf303fc02303800330c40f100c003c00c4c02
noncomputable def c579S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c579t⟩
theorem c579t_closed : every (GhostNGram.checkLocal c579M c579S 1) c579t.values = true := by
  decide +kernel
noncomputable def c579 : VerifiedNonhalting4 := ⟨c579M,
  GhostNGram.check_neverHalts c579M c579S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c579t_closed)⟩
noncomputable def c580M : Machine 4 := unpackMachine4 12052645457
noncomputable def c580t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303cc0e000c00f03c400200c003c30c7c02
noncomputable def c580S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c580t⟩
theorem c580t_closed : every (GhostNGram.checkLocal c580M c580S 1) c580t.values = true := by
  decide +kernel
noncomputable def c580 : VerifiedNonhalting4 := ⟨c580M,
  GhostNGram.check_neverHalts c580M c580S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c580t_closed)⟩
noncomputable def c581M : Machine 4 := unpackMachine4 12564645457
noncomputable def c581tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf10cf0c31f0c4c3c00c00f000f3c3c
noncomputable def c581tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0f00cc00f303fc0e0fc7c023038cce
noncomputable def c581t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3313) c581tl c581tr
noncomputable def c581S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c581t⟩
theorem c581tl_closed : every (GhostNGram.checkLocal c581M c581S 1) c581tl.values = true := by
  decide +kernel
theorem c581tr_closed : every (GhostNGram.checkLocal c581M c581S 1) c581tr.values = true := by
  decide +kernel
theorem c581t_closed : every (GhostNGram.checkLocal c581M c581S 1) c581t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3313) c581tl c581tr (by decide +kernel) c581tl_closed c581tr_closed
noncomputable def c581 : VerifiedNonhalting4 := ⟨c581M,
  GhostNGram.check_neverHalts c581M c581S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c581t_closed)⟩
noncomputable def c582M : Machine 4 := unpackMachine4 12628645457
noncomputable def c582t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0f3038033003c0f100c003c30c7c02
noncomputable def c582S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c582t⟩
theorem c582t_closed : every (GhostNGram.checkLocal c582M c582S 1) c582t.values = true := by
  decide +kernel
noncomputable def c582 : VerifiedNonhalting4 := ⟨c582M,
  GhostNGram.check_neverHalts c582M c582S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c582t_closed)⟩
noncomputable def c583M : Machine 4 := unpackMachine4 12692645457
noncomputable def c583t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3c3c00f303c0333038f0e0ccc0c2f00bf023cc403000f0c3103c7cc2
noncomputable def c583S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c583t⟩
theorem c583t_closed : every (GhostNGram.checkLocal c583M c583S 1) c583t.values = true := by
  decide +kernel
noncomputable def c583 : VerifiedNonhalting4 := ⟨c583M,
  GhostNGram.check_neverHalts c583M c583S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c583t_closed)⟩
noncomputable def c584M : Machine 4 := unpackMachine4 14100709457
noncomputable def c584tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3334c313cc40f1f3c3ff000c3c30fcc003c
noncomputable def c584tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3f0c38f0e30fffc2f00bf02f308c0e
noncomputable def c584t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c584tl c584tr
noncomputable def c584S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c584t⟩
theorem c584tl_closed : every (GhostNGram.checkLocal c584M c584S 1) c584tl.values = true := by
  decide +kernel
theorem c584tr_closed : every (GhostNGram.checkLocal c584M c584S 1) c584tr.values = true := by
  decide +kernel
theorem c584t_closed : every (GhostNGram.checkLocal c584M c584S 1) c584t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c584tl c584tr (by decide +kernel) c584tl_closed c584tr_closed
noncomputable def c584 : VerifiedNonhalting4 := ⟨c584M,
  GhostNGram.check_neverHalts c584M c584S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c584t_closed)⟩
noncomputable def c585M : Machine 4 := unpackMachine4 14100789457
noncomputable def c585tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c403c30c4f31fcc3cf000c3c300cc3ff0
noncomputable def c585tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cfcf0e0f38c3ff30bfc23ff7c02fc08c0e
noncomputable def c585t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c585tl c585tr
noncomputable def c585S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c585t⟩
theorem c585tl_closed : every (GhostNGram.checkLocal c585M c585S 1) c585tl.values = true := by
  decide +kernel
theorem c585tr_closed : every (GhostNGram.checkLocal c585M c585S 1) c585tr.values = true := by
  decide +kernel
theorem c585t_closed : every (GhostNGram.checkLocal c585M c585S 1) c585t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c585tl c585tr (by decide +kernel) c585tl_closed c585tr_closed
noncomputable def c585 : VerifiedNonhalting4 := ⟨c585M,
  GhostNGram.check_neverHalts c585M c585S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c585t_closed)⟩
noncomputable def c586M : Machine 4 := unpackMachine4 14100797457
noncomputable def c586tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0f4c31f0c40f1f0f0cfc00c3c3000f3cfc
noncomputable def c586tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffcff0ffcfff30ffc3ff3f7c023038cff
noncomputable def c586t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c586tl c586tr
noncomputable def c586S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c586t⟩
theorem c586tl_closed : every (GhostNGram.checkLocal c586M c586S 1) c586tl.values = true := by
  decide +kernel
theorem c586tr_closed : every (GhostNGram.checkLocal c586M c586S 1) c586tr.values = true := by
  decide +kernel
theorem c586t_closed : every (GhostNGram.checkLocal c586M c586S 1) c586t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c586tl c586tr (by decide +kernel) c586tl_closed c586tr_closed
noncomputable def c586 : VerifiedNonhalting4 := ⟨c586M,
  GhostNGram.check_neverHalts c586M c586S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c586t_closed)⟩
noncomputable def c587M : Machine 4 := unpackMachine4 18452645457
noncomputable def c587t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fcc0ef00c0f100c003c30c7c02
noncomputable def c587S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c587t⟩
theorem c587t_closed : every (GhostNGram.checkLocal c587M c587S 1) c587t.values = true := by
  decide +kernel
noncomputable def c587 : VerifiedNonhalting4 := ⟨c587M,
  GhostNGram.check_neverHalts c587M c587S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c587t_closed)⟩
noncomputable def c588M : Machine 4 := unpackMachine4 19092645457
noncomputable def c588tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c7f3c30c7c31f0f033c00c003c30f0f3c
noncomputable def c588tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3ff33bc3330ffc0ef3c7c023038cce
noncomputable def c588t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3313) c588tl c588tr
noncomputable def c588S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c588t⟩
theorem c588tl_closed : every (GhostNGram.checkLocal c588M c588S 1) c588tl.values = true := by
  decide +kernel
theorem c588tr_closed : every (GhostNGram.checkLocal c588M c588S 1) c588tr.values = true := by
  decide +kernel
theorem c588t_closed : every (GhostNGram.checkLocal c588M c588S 1) c588t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3313) c588tl c588tr (by decide +kernel) c588tl_closed c588tr_closed
noncomputable def c588 : VerifiedNonhalting4 := ⟨c588M,
  GhostNGram.check_neverHalts c588M c588S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c588t_closed)⟩
noncomputable def c589M : Machine 4 := unpackMachine4 20500709457
noncomputable def c589t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30ffc020038c0e30c40f100c003c03f0c0d
noncomputable def c589S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c589t⟩
theorem c589t_closed : every (GhostNGram.checkLocal c589M c589S 1) c589t.values = true := by
  decide +kernel
noncomputable def c589 : VerifiedNonhalting4 := ⟨c589M,
  GhostNGram.check_neverHalts c589M c589S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c589t_closed)⟩
noncomputable def c590M : Machine 4 := unpackMachine4 20500717457
noncomputable def c590tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc31f0c40fc33f3cfc30f3c3c00c00f000f033c
noncomputable def c590tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3ff0ffc0e333803ff037c0233c43f13034c0e
noncomputable def c590t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c590tl c590tr
noncomputable def c590S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c590t⟩
theorem c590tl_closed : every (GhostNGram.checkLocal c590M c590S 1) c590tl.values = true := by
  decide +kernel
theorem c590tr_closed : every (GhostNGram.checkLocal c590M c590S 1) c590tr.values = true := by
  decide +kernel
theorem c590t_closed : every (GhostNGram.checkLocal c590M c590S 1) c590t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c590tl c590tr (by decide +kernel) c590tl_closed c590tr_closed
noncomputable def c590 : VerifiedNonhalting4 := ⟨c590M,
  GhostNGram.check_neverHalts c590M c590S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c590t_closed)⟩
noncomputable def c591M : Machine 4 := unpackMachine4 20500789457
noncomputable def c591tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30f4f3103c40fc00c033000f0c31
noncomputable def c591tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cfc0ce30fcc0ef00bf02f308f0e
noncomputable def c591t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3901) c591tl c591tr
noncomputable def c591S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c591t⟩
theorem c591tl_closed : every (GhostNGram.checkLocal c591M c591S 1) c591tl.values = true := by
  decide +kernel
theorem c591tr_closed : every (GhostNGram.checkLocal c591M c591S 1) c591tr.values = true := by
  decide +kernel
theorem c591t_closed : every (GhostNGram.checkLocal c591M c591S 1) c591t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3901) c591tl c591tr (by decide +kernel) c591tl_closed c591tr_closed
noncomputable def c591 : VerifiedNonhalting4 := ⟨c591M,
  GhostNGram.check_neverHalts c591M c591S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c591t_closed)⟩
noncomputable def c592M : Machine 4 := unpackMachine4 20500797457
noncomputable def c592tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f0f3cfcf00fc30f3c3c00c03f000f033c
noncomputable def c592tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fc4cf1f3c43f130c7c310ff0ffcfff00f1
noncomputable def c592tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15612) c592tll c592tlr
noncomputable def c592trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x333bc02303bc0ef3f4ffd30f7c3d33f7ffd
noncomputable def c592trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffcff0ffcffff0fc0ff3f3bfce30fccff
noncomputable def c592tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15566) c592trl c592trr
noncomputable def c592t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c592tl c592tr
noncomputable def c592S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c592t⟩
theorem c592tll_closed : every (GhostNGram.checkLocal c592M c592S 1) c592tll.values = true := by
  decide +kernel
theorem c592tlr_closed : every (GhostNGram.checkLocal c592M c592S 1) c592tlr.values = true := by
  decide +kernel
theorem c592tl_closed : every (GhostNGram.checkLocal c592M c592S 1) c592tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15612) c592tll c592tlr (by decide +kernel) c592tll_closed c592tlr_closed
theorem c592trl_closed : every (GhostNGram.checkLocal c592M c592S 1) c592trl.values = true := by
  decide +kernel
theorem c592trr_closed : every (GhostNGram.checkLocal c592M c592S 1) c592trr.values = true := by
  decide +kernel
theorem c592tr_closed : every (GhostNGram.checkLocal c592M c592S 1) c592tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15566) c592trl c592trr (by decide +kernel) c592trl_closed c592trr_closed
theorem c592t_closed : every (GhostNGram.checkLocal c592M c592S 1) c592t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c592tl c592tr (by decide +kernel) c592tl_closed c592tr_closed
noncomputable def c592 : VerifiedNonhalting4 := ⟨c592M,
  GhostNGram.check_neverHalts c592M c592S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c592t_closed)⟩
noncomputable def c593M : Machine 4 := unpackMachine4 23060645457
noncomputable def c593t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30fcf3f3c3bcc230380cef008f3103c403c00c033030c7f02
noncomputable def c593S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c593t⟩
theorem c593t_closed : every (GhostNGram.checkLocal c593M c593S 1) c593t.values = true := by
  decide +kernel
noncomputable def c593 : VerifiedNonhalting4 := ⟨c593M,
  GhostNGram.check_neverHalts c593M c593S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c593t_closed)⟩
noncomputable def c594M : Machine 4 := unpackMachine4 24532645457
noncomputable def c594t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3fcc3f3cfc0ce3038f0e0f0ff0203c7c0230c40300cc003c3cc7cc2
noncomputable def c594S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c594t⟩
theorem c594t_closed : every (GhostNGram.checkLocal c594M c594S 1) c594t.values = true := by
  decide +kernel
noncomputable def c594 : VerifiedNonhalting4 := ⟨c594M,
  GhostNGram.check_neverHalts c594M c594S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c594t_closed)⟩
noncomputable def c595M : Machine 4 := unpackMachine4 24724645457
noncomputable def c595t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3fcc3f3cfcf0eff08c0e0f0ff0203c7c0230c40300cc003c3cc7cc2
noncomputable def c595S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c595t⟩
theorem c595t_closed : every (GhostNGram.checkLocal c595M c595S 1) c595t.values = true := by
  decide +kernel
noncomputable def c595 : VerifiedNonhalting4 := ⟨c595M,
  GhostNGram.check_neverHalts c595M c595S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c595t_closed)⟩
noncomputable def c596M : Machine 4 := unpackMachine4 24788645457
noncomputable def c596tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf30bc02fc08cc20cc4f3100c003c30c40f1
noncomputable def c596tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff30fc33f3cfc0c3ff08c0e3c383c3
noncomputable def c596t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4034) c596tl c596tr
noncomputable def c596S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c596t⟩
theorem c596tl_closed : every (GhostNGram.checkLocal c596M c596S 1) c596tl.values = true := by
  decide +kernel
theorem c596tr_closed : every (GhostNGram.checkLocal c596M c596S 1) c596tr.values = true := by
  decide +kernel
theorem c596t_closed : every (GhostNGram.checkLocal c596M c596S 1) c596t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4034) c596tl c596tr (by decide +kernel) c596tl_closed c596tr_closed
noncomputable def c596 : VerifiedNonhalting4 := ⟨c596M,
  GhostNGram.check_neverHalts c596M c596S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c596t_closed)⟩
noncomputable def c597M : Machine 4 := unpackMachine4 24852645457
noncomputable def c597tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f02000bc020c08f3100c003c30c40f1
noncomputable def c597tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcc3f3cfc003ff08c0e3c383c3
noncomputable def c597t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15554) c597tl c597tr
noncomputable def c597S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c597t⟩
theorem c597tl_closed : every (GhostNGram.checkLocal c597M c597S 1) c597tl.values = true := by
  decide +kernel
theorem c597tr_closed : every (GhostNGram.checkLocal c597M c597S 1) c597tr.values = true := by
  decide +kernel
theorem c597t_closed : every (GhostNGram.checkLocal c597M c597S 1) c597t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15554) c597tl c597tr (by decide +kernel) c597tl_closed c597tr_closed
noncomputable def c597 : VerifiedNonhalting4 := ⟨c597M,
  GhostNGram.check_neverHalts c597M c597S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c597t_closed)⟩
noncomputable def c598M : Machine 4 := unpackMachine4 25364645457
noncomputable def c598tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffc43f13fc4cf1f0c40f1f3c7f3c0cf0f3c30f00300fc003cf0f0c31
noncomputable def c598tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fff0ffcfff33ffc3f03ffcff0fccfceff38cce303bc0ef338c3f
noncomputable def c598t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c598tl c598tr
noncomputable def c598S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c598t⟩
theorem c598tl_closed : every (GhostNGram.checkLocal c598M c598S 1) c598tl.values = true := by
  decide +kernel
theorem c598tr_closed : every (GhostNGram.checkLocal c598M c598S 1) c598tr.values = true := by
  decide +kernel
theorem c598t_closed : every (GhostNGram.checkLocal c598M c598S 1) c598t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c598tl c598tr (by decide +kernel) c598tl_closed c598tr_closed
noncomputable def c598 : VerifiedNonhalting4 := ⟨c598M,
  GhostNGram.check_neverHalts c598M c598S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c598t_closed)⟩
noncomputable def c599M : Machine 4 := unpackMachine4 25428645457
noncomputable def c599tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff10fc4ff133c7c3103c7cf1fcf033c3cf0c3c00c003cf0f0c31
noncomputable def c599tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fff0ffcfff33ffc3f03ffcff0fccfceff38cce303bc0ef338c3f
noncomputable def c599t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c599tl c599tr
noncomputable def c599S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c599t⟩
theorem c599tl_closed : every (GhostNGram.checkLocal c599M c599S 1) c599tl.values = true := by
  decide +kernel
theorem c599tr_closed : every (GhostNGram.checkLocal c599M c599S 1) c599tr.values = true := by
  decide +kernel
theorem c599t_closed : every (GhostNGram.checkLocal c599M c599S 1) c599t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c599tl c599tr (by decide +kernel) c599tl_closed c599tr_closed
noncomputable def c599 : VerifiedNonhalting4 := ⟨c599M,
  GhostNGram.check_neverHalts c599M c599S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c599t_closed)⟩
noncomputable def c600M : Machine 4 := unpackMachine4 25492645457
noncomputable def c600tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cc2f00bf020308f3100c003c30c40f1
noncomputable def c600tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcc3f3cfc333ff08c0e3c383f3
noncomputable def c600t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c600tl c600tr
noncomputable def c600S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c600t⟩
theorem c600tl_closed : every (GhostNGram.checkLocal c600M c600S 1) c600tl.values = true := by
  decide +kernel
theorem c600tr_closed : every (GhostNGram.checkLocal c600M c600S 1) c600tr.values = true := by
  decide +kernel
theorem c600t_closed : every (GhostNGram.checkLocal c600M c600S 1) c600t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c600tl c600tr (by decide +kernel) c600tl_closed c600tr_closed
noncomputable def c600 : VerifiedNonhalting4 := ⟨c600M,
  GhostNGram.check_neverHalts c600M c600S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c600t_closed)⟩
noncomputable def c601M : Machine 4 := unpackMachine4 20500997457
noncomputable def c601tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3c3fc3ff000f3cf000c3c3033c03f0
noncomputable def c601tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f103c4cf1f3c4c310cf0f3cfcf3c31
noncomputable def c601tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15420) c601tll c601tlr
noncomputable def c601trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0eff37c3230383cdffc4ccdf334fcd
noncomputable def c601trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfff0ff0fff03ff338fceff380ff
noncomputable def c601tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3278) c601trl c601trr
noncomputable def c601t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c601tl c601tr
noncomputable def c601S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c601t⟩
theorem c601tll_closed : every (GhostNGram.checkLocal c601M c601S 1) c601tll.values = true := by
  decide +kernel
theorem c601tlr_closed : every (GhostNGram.checkLocal c601M c601S 1) c601tlr.values = true := by
  decide +kernel
theorem c601tl_closed : every (GhostNGram.checkLocal c601M c601S 1) c601tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15420) c601tll c601tlr (by decide +kernel) c601tll_closed c601tlr_closed
theorem c601trl_closed : every (GhostNGram.checkLocal c601M c601S 1) c601trl.values = true := by
  decide +kernel
theorem c601trr_closed : every (GhostNGram.checkLocal c601M c601S 1) c601trr.values = true := by
  decide +kernel
theorem c601tr_closed : every (GhostNGram.checkLocal c601M c601S 1) c601tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3278) c601trl c601trr (by decide +kernel) c601trl_closed c601trr_closed
theorem c601t_closed : every (GhostNGram.checkLocal c601M c601S 1) c601t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c601tl c601tr (by decide +kernel) c601tl_closed c601tr_closed
noncomputable def c601 : VerifiedNonhalting4 := ⟨c601M,
  GhostNGram.check_neverHalts c601M c601S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c601t_closed)⟩
noncomputable def c602M : Machine 4 := unpackMachine4 1301037457
noncomputable def c602tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3c4cf130c4f3cfcf3c31f0f003c30f00f000c3c30c3c033c
noncomputable def c602tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf0ffc3fccef038cce0c3fccdf0cbff10fc4ff13334c0e
noncomputable def c602t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c602tl c602tr
noncomputable def c602S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c602t⟩
theorem c602tl_closed : every (GhostNGram.checkLocal c602M c602S 1) c602tl.values = true := by
  decide +kernel
theorem c602tr_closed : every (GhostNGram.checkLocal c602M c602S 1) c602tr.values = true := by
  decide +kernel
theorem c602t_closed : every (GhostNGram.checkLocal c602M c602S 1) c602t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c602tl c602tr (by decide +kernel) c602tl_closed c602tr_closed
noncomputable def c602 : VerifiedNonhalting4 := ⟨c602M,
  GhostNGram.check_neverHalts c602M c602S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c602t_closed)⟩
noncomputable def c603M : Machine 4 := unpackMachine4 2581037457
noncomputable def c603t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f0fcc3cf0f303bccdf0c830fc3c4c3103c403c00c3c30c0f0ccd
noncomputable def c603S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c603t⟩
theorem c603t_closed : every (GhostNGram.checkLocal c603M c603S 1) c603t.values = true := by
  decide +kernel
noncomputable def c603 : VerifiedNonhalting4 := ⟨c603M,
  GhostNGram.check_neverHalts c603M c603S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c603t_closed)⟩
noncomputable def c604M : Machine 4 := unpackMachine4 3861037457
noncomputable def c604tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f130c7c3103c703c00c3c3000f0c3c
noncomputable def c604tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f0f0c3f30f3c3f0f2f337c3203c8c0e
noncomputable def c604t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c604tl c604tr
noncomputable def c604S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c604t⟩
theorem c604tl_closed : every (GhostNGram.checkLocal c604M c604S 1) c604tl.values = true := by
  decide +kernel
theorem c604tr_closed : every (GhostNGram.checkLocal c604M c604S 1) c604tr.values = true := by
  decide +kernel
theorem c604t_closed : every (GhostNGram.checkLocal c604M c604S 1) c604t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c604tl c604tr (by decide +kernel) c604tl_closed c604tr_closed
noncomputable def c604 : VerifiedNonhalting4 := ⟨c604M,
  GhostNGram.check_neverHalts c604M c604S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c604t_closed)⟩
noncomputable def c605M : Machine 4 := unpackMachine4 7701037457
noncomputable def c605tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcf0c3cf0f0f3cf3c3ff000c3c30fcc003c
noncomputable def c605tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0d03c7cf1ffc4f31fff0c31f0c7f31
noncomputable def c605tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15612) c605tll c605tlr
noncomputable def c605trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0efccbcf2ffcbfcd3337ccd3f37c32
noncomputable def c605trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f0ff03c30f3c3ffce3c3bf0ef338c0f
noncomputable def c605tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15374) c605trl c605trr
noncomputable def c605t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16141) c605tl c605tr
noncomputable def c605S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c605t⟩
theorem c605tll_closed : every (GhostNGram.checkLocal c605M c605S 1) c605tll.values = true := by
  decide +kernel
theorem c605tlr_closed : every (GhostNGram.checkLocal c605M c605S 1) c605tlr.values = true := by
  decide +kernel
theorem c605tl_closed : every (GhostNGram.checkLocal c605M c605S 1) c605tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15612) c605tll c605tlr (by decide +kernel) c605tll_closed c605tlr_closed
theorem c605trl_closed : every (GhostNGram.checkLocal c605M c605S 1) c605trl.values = true := by
  decide +kernel
theorem c605trr_closed : every (GhostNGram.checkLocal c605M c605S 1) c605trr.values = true := by
  decide +kernel
theorem c605tr_closed : every (GhostNGram.checkLocal c605M c605S 1) c605tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15374) c605trl c605trr (by decide +kernel) c605trl_closed c605trr_closed
theorem c605t_closed : every (GhostNGram.checkLocal c605M c605S 1) c605t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16141) c605tl c605tr (by decide +kernel) c605tl_closed c605tr_closed
noncomputable def c605 : VerifiedNonhalting4 := ⟨c605M,
  GhostNGram.check_neverHalts c605M c605S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c605t_closed)⟩
noncomputable def c606M : Machine 4 := unpackMachine4 10261037457
noncomputable def c606tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3c31003c4003cfcfc3fff00c0c7ff30fc3c3fc30000c3f030fccc3fcf0
noncomputable def c606tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcc3c3f0f0c0380c0e0f038fc323ccc8ffcd3f334f3cd3c0c8ff32
noncomputable def c606t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61645) c606tl c606tr
noncomputable def c606S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c606t⟩
theorem c606tl_closed : every (GhostNGram.checkLocal c606M c606S 2) c606tl.values = true := by
  decide +kernel
theorem c606tr_closed : every (GhostNGram.checkLocal c606M c606S 2) c606tr.values = true := by
  decide +kernel
theorem c606t_closed : every (GhostNGram.checkLocal c606M c606S 2) c606t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61645) c606tl c606tr (by decide +kernel) c606tl_closed c606tr_closed
noncomputable def c606 : VerifiedNonhalting4 := ⟨c606M,
  GhostNGram.check_neverHalts c606M c606S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c606t_closed)⟩
noncomputable def c607M : Machine 4 := unpackMachine4 15381037457
noncomputable def c607tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf130c7c3103c4c3c00c3c3000f3c3c
noncomputable def c607tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcfc33f3cfcc0e3337ccdf0cbc0e
noncomputable def c607t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c607tl c607tr
noncomputable def c607S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c607t⟩
theorem c607tl_closed : every (GhostNGram.checkLocal c607M c607S 1) c607tl.values = true := by
  decide +kernel
theorem c607tr_closed : every (GhostNGram.checkLocal c607M c607S 1) c607tr.values = true := by
  decide +kernel
theorem c607t_closed : every (GhostNGram.checkLocal c607M c607S 1) c607t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c607tl c607tr (by decide +kernel) c607tl_closed c607tr_closed
noncomputable def c607 : VerifiedNonhalting4 := ⟨c607M,
  GhostNGram.check_neverHalts c607M c607S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c607t_closed)⟩
noncomputable def c608M : Machine 4 := unpackMachine4 16661037457
noncomputable def c608t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcfc33f3cffcf2f0c8cf23038ccdf0c40f1f0f0030f0c003c30c7ccd
noncomputable def c608S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c608t⟩
theorem c608t_closed : every (GhostNGram.checkLocal c608M c608S 1) c608t.values = true := by
  decide +kernel
noncomputable def c608 : VerifiedNonhalting4 := ⟨c608M,
  GhostNGram.check_neverHalts c608M c608S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c608t_closed)⟩
noncomputable def c609M : Machine 4 := unpackMachine4 20501037457
noncomputable def c609tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f3c03f033c30f3c3c3cf3cf0ffc3f3000c3c3003c003c
noncomputable def c609tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fc7ff133c7cf10fc4f31fcc4c31f3f3ffcf0c40f1
noncomputable def c609tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3324) c609tll c609tlr
noncomputable def c609trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xffc8c0ef0cbf32f3cbccd3f37f0df034f0d3337fcd
noncomputable def c609trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cfff3f30ffc3f0cfcfceff38cce3c3bf0ef33803f
noncomputable def c609tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15374) c609trl c609trr
noncomputable def c609t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c609tl c609tr
noncomputable def c609S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c609t⟩
theorem c609tll_closed : every (GhostNGram.checkLocal c609M c609S 1) c609tll.values = true := by
  decide +kernel
theorem c609tlr_closed : every (GhostNGram.checkLocal c609M c609S 1) c609tlr.values = true := by
  decide +kernel
theorem c609tl_closed : every (GhostNGram.checkLocal c609M c609S 1) c609tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3324) c609tll c609tlr (by decide +kernel) c609tll_closed c609tlr_closed
theorem c609trl_closed : every (GhostNGram.checkLocal c609M c609S 1) c609trl.values = true := by
  decide +kernel
theorem c609trr_closed : every (GhostNGram.checkLocal c609M c609S 1) c609trr.values = true := by
  decide +kernel
theorem c609tr_closed : every (GhostNGram.checkLocal c609M c609S 1) c609tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15374) c609trl c609trr (by decide +kernel) c609trl_closed c609trr_closed
theorem c609t_closed : every (GhostNGram.checkLocal c609M c609S 1) c609t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c609tl c609tr (by decide +kernel) c609tl_closed c609tr_closed
noncomputable def c609 : VerifiedNonhalting4 := ⟨c609M,
  GhostNGram.check_neverHalts c609M c609S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c609t_closed)⟩
noncomputable def c610M : Machine 4 := unpackMachine4 23061037457
noncomputable def c610tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33c3cf003c30f3c3cfcc3cf000c3c300cc3ff0
noncomputable def c610tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff1ffc40f133c7cf1f0c4f31f3f3ffc30c7f31
noncomputable def c610tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16188) c610tll c610tlr
noncomputable def c610trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ff2303bf3203cbcf23f37fcdfc34ccdf337c32
noncomputable def c610trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3ffcfcc3ff0fc33f333bcce3c3bf0e033bfce
noncomputable def c610tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15374) c610trl c610trr
noncomputable def c610t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15373) c610tl c610tr
noncomputable def c610S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c610t⟩
theorem c610tll_closed : every (GhostNGram.checkLocal c610M c610S 1) c610tll.values = true := by
  decide +kernel
theorem c610tlr_closed : every (GhostNGram.checkLocal c610M c610S 1) c610tlr.values = true := by
  decide +kernel
theorem c610tl_closed : every (GhostNGram.checkLocal c610M c610S 1) c610tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16188) c610tll c610tlr (by decide +kernel) c610tll_closed c610tlr_closed
theorem c610trl_closed : every (GhostNGram.checkLocal c610M c610S 1) c610trl.values = true := by
  decide +kernel
theorem c610trr_closed : every (GhostNGram.checkLocal c610M c610S 1) c610trr.values = true := by
  decide +kernel
theorem c610tr_closed : every (GhostNGram.checkLocal c610M c610S 1) c610tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15374) c610trl c610trr (by decide +kernel) c610trl_closed c610trr_closed
theorem c610t_closed : every (GhostNGram.checkLocal c610M c610S 1) c610t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15373) c610tl c610tr (by decide +kernel) c610tl_closed c610tr_closed
noncomputable def c610 : VerifiedNonhalting4 := ⟨c610M,
  GhostNGram.check_neverHalts c610M c610S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c610t_closed)⟩
noncomputable def c611M : Machine 4 := unpackMachine4 23061077457
noncomputable def c611tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0c4f3cfcf0c3130f3c3c00c3c3000f033c
noncomputable def c611tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0ffc0e333bccef3f7c3233c7cf133f4c0e
noncomputable def c611t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c611tl c611tr
noncomputable def c611S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c611t⟩
theorem c611tl_closed : every (GhostNGram.checkLocal c611M c611S 1) c611tl.values = true := by
  decide +kernel
theorem c611tr_closed : every (GhostNGram.checkLocal c611M c611S 1) c611tr.values = true := by
  decide +kernel
theorem c611t_closed : every (GhostNGram.checkLocal c611M c611S 1) c611t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c611tl c611tr (by decide +kernel) c611tl_closed c611tr_closed
noncomputable def c611 : VerifiedNonhalting4 := ⟨c611M,
  GhostNGram.check_neverHalts c611M c611S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c611t_closed)⟩
noncomputable def c612M : Machine 4 := unpackMachine4 1301117457
noncomputable def c612tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30f4c3103c70f1c0f00fc00c3c3000f30fc
noncomputable def c612tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcf0f3f3cf3f3c0cff3f7c32303b0cf
noncomputable def c612t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c612tl c612tr
noncomputable def c612S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c612t⟩
theorem c612tl_closed : every (GhostNGram.checkLocal c612M c612S 1) c612tl.values = true := by
  decide +kernel
theorem c612tr_closed : every (GhostNGram.checkLocal c612M c612S 1) c612tr.values = true := by
  decide +kernel
theorem c612t_closed : every (GhostNGram.checkLocal c612M c612S 1) c612t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c612tl c612tr (by decide +kernel) c612tl_closed c612tr_closed
noncomputable def c612 : VerifiedNonhalting4 := ⟨c612M,
  GhostNGram.check_neverHalts c612M c612S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c612t_closed)⟩
noncomputable def c613M : Machine 4 := unpackMachine4 7701117457
noncomputable def c613tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33c3cf003c30f3c3cfcc3cf000c3c300cc3ff0
noncomputable def c613tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fc40f133c7cf1f0c4f31f3f3ffc30c7f31
noncomputable def c613tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16188) c613tll c613tlr
noncomputable def c613trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffcbc32fccbcf2f3f4ffdf0f7f3d33f7ffd
noncomputable def c613trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3fccf0f3cfcff33bfcef038f0efc38ccf
noncomputable def c613tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c613trl c613trr
noncomputable def c613t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c613tl c613tr
noncomputable def c613S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c613t⟩
theorem c613tll_closed : every (GhostNGram.checkLocal c613M c613S 1) c613tll.values = true := by
  decide +kernel
theorem c613tlr_closed : every (GhostNGram.checkLocal c613M c613S 1) c613tlr.values = true := by
  decide +kernel
theorem c613tl_closed : every (GhostNGram.checkLocal c613M c613S 1) c613tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16188) c613tll c613tlr (by decide +kernel) c613tll_closed c613tlr_closed
theorem c613trl_closed : every (GhostNGram.checkLocal c613M c613S 1) c613trl.values = true := by
  decide +kernel
theorem c613trr_closed : every (GhostNGram.checkLocal c613M c613S 1) c613trr.values = true := by
  decide +kernel
theorem c613tr_closed : every (GhostNGram.checkLocal c613M c613S 1) c613tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c613trl c613trr (by decide +kernel) c613trl_closed c613trr_closed
theorem c613t_closed : every (GhostNGram.checkLocal c613M c613S 1) c613t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c613tl c613tr (by decide +kernel) c613tl_closed c613tr_closed
noncomputable def c613 : VerifiedNonhalting4 := ⟨c613M,
  GhostNGram.check_neverHalts c613M c613S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c613t_closed)⟩
noncomputable def c614M : Machine 4 := unpackMachine4 10261117457
noncomputable def c614tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3c31003c7fff0000f03031ff0c3ff30000c3f030030c3f3f0
noncomputable def c614tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xff3c3c0e03c3833cf3f0c8ff323f3f4fffd3c0c8300e
noncomputable def c614t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61693) c614tl c614tr
noncomputable def c614S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 3 3 2 0xf0c0), c614t⟩
theorem c614tl_closed : every (GhostNGram.checkLocal c614M c614S 2) c614tl.values = true := by
  decide +kernel
theorem c614tr_closed : every (GhostNGram.checkLocal c614M c614S 2) c614tr.values = true := by
  decide +kernel
theorem c614t_closed : every (GhostNGram.checkLocal c614M c614S 2) c614t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61693) c614tl c614tr (by decide +kernel) c614tl_closed c614tr_closed
noncomputable def c614 : VerifiedNonhalting4 := ⟨c614M,
  GhostNGram.check_neverHalts c614M c614S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c614t_closed)⟩
noncomputable def c615M : Machine 4 := unpackMachine4 14101117457
noncomputable def c615tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf1f3f0c31f0c7c3c00c3c3000f0cfc
noncomputable def c615tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3fc3ff3ffcc0e33f7cfdf0c8cff
noncomputable def c615t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c615tl c615tr
noncomputable def c615S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c615t⟩
theorem c615tl_closed : every (GhostNGram.checkLocal c615M c615S 1) c615tl.values = true := by
  decide +kernel
theorem c615tr_closed : every (GhostNGram.checkLocal c615M c615S 1) c615tr.values = true := by
  decide +kernel
theorem c615t_closed : every (GhostNGram.checkLocal c615M c615S 1) c615t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c615tl c615tr (by decide +kernel) c615tl_closed c615tr_closed
noncomputable def c615 : VerifiedNonhalting4 := ⟨c615M,
  GhostNGram.check_neverHalts c615M c615S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c615t_closed)⟩
noncomputable def c616M : Machine 4 := unpackMachine4 15381117457
noncomputable def c616t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fffffff0c8c0e0ffc0f133f403c00c3c3030c7cfd
noncomputable def c616S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c616t⟩
theorem c616t_closed : every (GhostNGram.checkLocal c616M c616S 1) c616t.values = true := by
  decide +kernel
noncomputable def c616 : VerifiedNonhalting4 := ⟨c616M,
  GhostNGram.check_neverHalts c616M c616S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c616t_closed)⟩
noncomputable def c617M : Machine 4 := unpackMachine4 16661117457
noncomputable def c617tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3103c4f3cfcf0c3130f3c3c00c3c3000f033c
noncomputable def c617tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffcccef3383fff0c8c0ef3c4cfdf3f7c0e
noncomputable def c617t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3313) c617tl c617tr
noncomputable def c617S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c617t⟩
theorem c617tl_closed : every (GhostNGram.checkLocal c617M c617S 1) c617tl.values = true := by
  decide +kernel
theorem c617tr_closed : every (GhostNGram.checkLocal c617M c617S 1) c617tr.values = true := by
  decide +kernel
theorem c617t_closed : every (GhostNGram.checkLocal c617M c617S 1) c617t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3313) c617tl c617tr (by decide +kernel) c617tl_closed c617tr_closed
noncomputable def c617 : VerifiedNonhalting4 := ⟨c617M,
  GhostNGram.check_neverHalts c617M c617S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c617t_closed)⟩
noncomputable def c618M : Machine 4 := unpackMachine4 20501117457
noncomputable def c618tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cf3c3c0cf003c00c3c300fc0c3c
noncomputable def c618tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c40f133c4c310ff0ffcfff3c31
noncomputable def c618tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16188) c618tll c618tlr
noncomputable def c618tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfffc3ff3ffcfce333bcceff38c0efff7c32f3f4ff1ffc4cfd3ff7c0e
noncomputable def c618t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c618tl c618tr
noncomputable def c618S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c618t⟩
theorem c618tll_closed : every (GhostNGram.checkLocal c618M c618S 1) c618tll.values = true := by
  decide +kernel
theorem c618tlr_closed : every (GhostNGram.checkLocal c618M c618S 1) c618tlr.values = true := by
  decide +kernel
theorem c618tl_closed : every (GhostNGram.checkLocal c618M c618S 1) c618tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16188) c618tll c618tlr (by decide +kernel) c618tll_closed c618tlr_closed
theorem c618tr_closed : every (GhostNGram.checkLocal c618M c618S 1) c618tr.values = true := by
  decide +kernel
theorem c618t_closed : every (GhostNGram.checkLocal c618M c618S 1) c618t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c618tl c618tr (by decide +kernel) c618tl_closed c618tr_closed
noncomputable def c618 : VerifiedNonhalting4 := ⟨c618M,
  GhostNGram.check_neverHalts c618M c618S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c618t_closed)⟩
noncomputable def c619M : Machine 4 := unpackMachine4 23061117457
noncomputable def c619tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cf3f3c30f3c3c0cf3cf0ffc033000c3c30fcc003c
noncomputable def c619tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cf13fc7f3103c4cf130c7c31f3f0ffcfff0f31
noncomputable def c619tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3324) c619tll c619tlr
noncomputable def c619trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xffc8c0efccbcf20fc8ffdfff4cfdf0f7f3df3f7c32
noncomputable def c619trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffccfff3fc3ff0f38fce3c3bf0ef33bfce
noncomputable def c619tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15374) c619trl c619trr
noncomputable def c619t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c619tl c619tr
noncomputable def c619S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c619t⟩
theorem c619tll_closed : every (GhostNGram.checkLocal c619M c619S 1) c619tll.values = true := by
  decide +kernel
theorem c619tlr_closed : every (GhostNGram.checkLocal c619M c619S 1) c619tlr.values = true := by
  decide +kernel
theorem c619tl_closed : every (GhostNGram.checkLocal c619M c619S 1) c619tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3324) c619tll c619tlr (by decide +kernel) c619tll_closed c619tlr_closed
theorem c619trl_closed : every (GhostNGram.checkLocal c619M c619S 1) c619trl.values = true := by
  decide +kernel
theorem c619trr_closed : every (GhostNGram.checkLocal c619M c619S 1) c619trr.values = true := by
  decide +kernel
theorem c619tr_closed : every (GhostNGram.checkLocal c619M c619S 1) c619tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15374) c619trl c619trr (by decide +kernel) c619trl_closed c619trr_closed
theorem c619t_closed : every (GhostNGram.checkLocal c619M c619S 1) c619t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c619tl c619tr (by decide +kernel) c619tl_closed c619tr_closed
noncomputable def c619 : VerifiedNonhalting4 := ⟨c619M,
  GhostNGram.check_neverHalts c619M c619S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c619t_closed)⟩
noncomputable def c620M : Machine 4 := unpackMachine4 469493457
noncomputable def c620t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x303bc033037c0df0c8c31f0c4c3c00c003cf0f00f1
noncomputable def c620S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c620t⟩
theorem c620t_closed : every (GhostNGram.checkLocal c620M c620S 1) c620t.values = true := by
  decide +kernel
noncomputable def c620 : VerifiedNonhalting4 := ⟨c620M,
  GhostNGram.check_neverHalts c620M c620S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c620t_closed)⟩
noncomputable def c621M : Machine 4 := unpackMachine4 469509457
noncomputable def c621t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf03bc03003bc0df0c8c0e03c4c31f0c4c3c00c003cf0f0c0d
noncomputable def c621S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c621t⟩
theorem c621t_closed : every (GhostNGram.checkLocal c621M c621S 1) c621t.values = true := by
  decide +kernel
noncomputable def c621 : VerifiedNonhalting4 := ⟨c621M,
  GhostNGram.check_neverHalts c621M c621S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c621t_closed)⟩
noncomputable def c622M : Machine 4 := unpackMachine4 469573457
noncomputable def c622t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x303bc0330f7c3df0cbcfc30c40fc00c003c33f00f1
noncomputable def c622S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c622t⟩
theorem c622t_closed : every (GhostNGram.checkLocal c622M c622S 1) c622t.values = true := by
  decide +kernel
noncomputable def c622 : VerifiedNonhalting4 := ⟨c622M,
  GhostNGram.check_neverHalts c622M c622S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c622t_closed)⟩
noncomputable def c623M : Machine 4 := unpackMachine4 469581457
noncomputable def c623tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff10fc4ff133c7c3103c7cf1fcf033c3cf0c3c00c003cf0f0c31
noncomputable def c623tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c033f3bfce3338c0ef03bccefff43fd3ff4cfdf0f40fdf3f7c32
noncomputable def c623t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c623tl c623tr
noncomputable def c623S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c623t⟩
theorem c623tl_closed : every (GhostNGram.checkLocal c623M c623S 1) c623tl.values = true := by
  decide +kernel
theorem c623tr_closed : every (GhostNGram.checkLocal c623M c623S 1) c623tr.values = true := by
  decide +kernel
theorem c623t_closed : every (GhostNGram.checkLocal c623M c623S 1) c623t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c623tl c623tr (by decide +kernel) c623tl_closed c623tr_closed
noncomputable def c623 : VerifiedNonhalting4 := ⟨c623M,
  GhostNGram.check_neverHalts c623M c623S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c623t_closed)⟩
noncomputable def c624M : Machine 4 := unpackMachine4 469589457
noncomputable def c624tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f031003c430313ccf3f33c3c0c7f03c00cf0303c000c0003c3c0f0333c
noncomputable def c624tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f0cefc00c30ce3c03bf00e3c338f032fc0c8f03d3c3c7f0f1fc0f4300e
noncomputable def c624t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12529) c624tl c624tr
noncomputable def c624S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0xfcf0c0), c624t⟩
theorem c624tl_closed : every (GhostNGram.checkLocal c624M c624S 2) c624tl.values = true := by
  decide +kernel
theorem c624tr_closed : every (GhostNGram.checkLocal c624M c624S 2) c624tr.values = true := by
  decide +kernel
theorem c624t_closed : every (GhostNGram.checkLocal c624M c624S 2) c624t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12529) c624tl c624tr (by decide +kernel) c624tl_closed c624tr_closed
noncomputable def c624 : VerifiedNonhalting4 := ⟨c624M,
  GhostNGram.check_neverHalts c624M c624S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c624t_closed)⟩
noncomputable def c625M : Machine 4 := unpackMachine4 533445457
noncomputable def c625t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c0ef00c0f1f0c8c0ef0f0c3100c003c30f3c31
noncomputable def c625S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c625t⟩
theorem c625t_closed : every (GhostNGram.checkLocal c625M c625S 1) c625t.values = true := by
  decide +kernel
noncomputable def c625 : VerifiedNonhalting4 := ⟨c625M,
  GhostNGram.check_neverHalts c625M c625S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c625t_closed)⟩
noncomputable def c626M : Machine 4 := unpackMachine4 8277445457
noncomputable def c626t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x303fc0ff0c8c0ef00cc31f0c4c3c00c003cf0f00f1
noncomputable def c626S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c626t⟩
theorem c626t_closed : every (GhostNGram.checkLocal c626M c626S 1) c626t.values = true := by
  decide +kernel
noncomputable def c626 : VerifiedNonhalting4 := ⟨c626M,
  GhostNGram.check_neverHalts c626M c626S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c626t_closed)⟩
noncomputable def c627M : Machine 4 := unpackMachine4 10837445457
noncomputable def c627t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x303fc0ff03800e303bc0303c4c31f0c4c3c00c003cf0f3c32
noncomputable def c627S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c627t⟩
theorem c627t_closed : every (GhostNGram.checkLocal c627M c627S 1) c627t.values = true := by
  decide +kernel
noncomputable def c627 : VerifiedNonhalting4 := ⟨c627M,
  GhostNGram.check_neverHalts c627M c627S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c627t_closed)⟩
noncomputable def c628M : Machine 4 := unpackMachine4 23637445457
noncomputable def c628tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0c8cf1f3c7f31f0c4f3103c7f3c0cf0f3c30f00300cc003cf0f0c31
noncomputable def c628tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f3ff0fcf3ff30fc03fc0cc3f333bf0e033bc0ef3c8c0e3c3bcce
noncomputable def c628t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c628tl c628tr
noncomputable def c628S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c628t⟩
theorem c628tl_closed : every (GhostNGram.checkLocal c628M c628S 1) c628tl.values = true := by
  decide +kernel
theorem c628tr_closed : every (GhostNGram.checkLocal c628M c628S 1) c628tr.values = true := by
  decide +kernel
theorem c628t_closed : every (GhostNGram.checkLocal c628M c628S 1) c628t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c628tl c628tr (by decide +kernel) c628tl_closed c628tr_closed
noncomputable def c628 : VerifiedNonhalting4 := ⟨c628M,
  GhostNGram.check_neverHalts c628M c628S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c628t_closed)⟩
noncomputable def c629M : Machine 4 := unpackMachine4 725493457
noncomputable def c629tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc310cf0f3cfcf0c3c00c3c3000f3c3c
noncomputable def c629tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c33f0c8c0ef038ccd03c4cf1f3c7ccd
noncomputable def c629t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15409) c629tl c629tr
noncomputable def c629S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c629t⟩
theorem c629tl_closed : every (GhostNGram.checkLocal c629M c629S 1) c629tl.values = true := by
  decide +kernel
theorem c629tr_closed : every (GhostNGram.checkLocal c629M c629S 1) c629tr.values = true := by
  decide +kernel
theorem c629t_closed : every (GhostNGram.checkLocal c629M c629S 1) c629t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15409) c629tl c629tr (by decide +kernel) c629tl_closed c629tr_closed
noncomputable def c629 : VerifiedNonhalting4 := ⟨c629M,
  GhostNGram.check_neverHalts c629M c629S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c629t_closed)⟩
noncomputable def c630M : Machine 4 := unpackMachine4 725501457
noncomputable def c630tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xb5b8e739f02d6f39ce7c0b5bf27c9e02d6e000e7c0b5b80739f02d6e01f2780b5b8e7c9e000000000603674800018000000029e50b5bce7c9e0
noncomputable def c630tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x1cc418f40fd807cc1d7ece000f8940078000da900018830a0400073102812d6e3e4e7c0b5bcf939f00000000ca040004f98815
noncomputable def c630tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 780596099568) c630tll c630tlr
noncomputable def c630trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x3f60000e0805a8f93e5d016b3e4f9740078f9886d016a39cf97405ace73e5d000b39f3154002f27cc55016a01cf97405af273e5d
noncomputable def c630trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x16bc9f2f8c05a807cbe3016a39f2f8c05ace7cbe37ece000120c05a8f98bc3000bcc42ac80028f98ac2000b3e62b0805acf98bc3
noncomputable def c630tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 671089934) c630trl c630trr
noncomputable def c630t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 686279765) c630tl c630tr
noncomputable def c630S : GhostNGram.Certificate 4 := ⟨(unpackWindows 15 3 5 0x1c9f273e0e7c00f93e607cc4f931f27c9ce7398e7300e7cc400018000), (unpackWindows 6 3 5 0xfd80b5001efd9c0028000), c630t⟩
theorem c630tll_closed : every (GhostNGram.checkLocal c630M c630S 2) c630tll.values = true := by
  decide +kernel
theorem c630tlr_closed : every (GhostNGram.checkLocal c630M c630S 2) c630tlr.values = true := by
  decide +kernel
theorem c630tl_closed : every (GhostNGram.checkLocal c630M c630S 2) c630tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 780596099568) c630tll c630tlr (by decide +kernel) c630tll_closed c630tlr_closed
theorem c630trl_closed : every (GhostNGram.checkLocal c630M c630S 2) c630trl.values = true := by
  decide +kernel
theorem c630trr_closed : every (GhostNGram.checkLocal c630M c630S 2) c630trr.values = true := by
  decide +kernel
theorem c630tr_closed : every (GhostNGram.checkLocal c630M c630S 2) c630tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 671089934) c630trl c630trr (by decide +kernel) c630trl_closed c630trr_closed
theorem c630t_closed : every (GhostNGram.checkLocal c630M c630S 2) c630t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 686279765) c630tl c630tr (by decide +kernel) c630tl_closed c630tr_closed
noncomputable def c630 : VerifiedNonhalting4 := ⟨c630M,
  GhostNGram.check_neverHalts c630M c630S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c630t_closed)⟩
noncomputable def c631M : Machine 4 := unpackMachine4 725573457
noncomputable def c631t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc0ef0cfcfd03c4cfdf0c8ffcfff003c00c3c300ff0c31
noncomputable def c631S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c631t⟩
theorem c631t_closed : every (GhostNGram.checkLocal c631M c631S 1) c631t.values = true := by
  decide +kernel
noncomputable def c631 : VerifiedNonhalting4 := ⟨c631M,
  GhostNGram.check_neverHalts c631M c631S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c631t_closed)⟩
noncomputable def c632M : Machine 4 := unpackMachine4 725581457
noncomputable def c632tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3c43f103c4c31f0c4cf13cf3c3c0cf003c00c3c3030f3f3c
noncomputable def c632tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xff3bc33f33bc0e3338fcef0c8ffdfff7cfdffc4cfd0ff4c0e
noncomputable def c632t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c632tl c632tr
noncomputable def c632S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c632t⟩
theorem c632tl_closed : every (GhostNGram.checkLocal c632M c632S 1) c632tl.values = true := by
  decide +kernel
theorem c632tr_closed : every (GhostNGram.checkLocal c632M c632S 1) c632tr.values = true := by
  decide +kernel
theorem c632t_closed : every (GhostNGram.checkLocal c632M c632S 1) c632t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c632tl c632tr (by decide +kernel) c632tl_closed c632tr_closed
noncomputable def c632 : VerifiedNonhalting4 := ⟨c632M,
  GhostNGram.check_neverHalts c632M c632S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c632t_closed)⟩
noncomputable def c633M : Machine 4 := unpackMachine4 725589457
noncomputable def c633tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3c3c7f031003c7ff3c0fcf0ff3c0c0c7f33c0ccf0f33c3c0f00030fc0c0003cfc0f00f3c
noncomputable def c633tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3f0333cf3bf3cefc33bf00e3c33833cefc0cbf0fd3c0cbf3f10cfc4f3f13c3f4300e
noncomputable def c633t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258289) c633tl c633tr
noncomputable def c633S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c633t⟩
theorem c633tl_closed : every (GhostNGram.checkLocal c633M c633S 2) c633tl.values = true := by
  decide +kernel
theorem c633tr_closed : every (GhostNGram.checkLocal c633M c633S 2) c633tr.values = true := by
  decide +kernel
theorem c633t_closed : every (GhostNGram.checkLocal c633M c633S 2) c633t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258289) c633tl c633tr (by decide +kernel) c633tl_closed c633tr_closed
noncomputable def c633 : VerifiedNonhalting4 := ⟨c633M,
  GhostNGram.check_neverHalts c633M c633S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c633t_closed)⟩
noncomputable def c634M : Machine 4 := unpackMachine4 1045509457
noncomputable def c634t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf03bc33f0c80f1f034c0e30c4cfcf3f0c3c00c003cf0f3c31
noncomputable def c634S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c634t⟩
theorem c634t_closed : every (GhostNGram.checkLocal c634M c634S 1) c634t.values = true := by
  decide +kernel
noncomputable def c634 : VerifiedNonhalting4 := ⟨c634M,
  GhostNGram.check_neverHalts c634M c634S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c634t_closed)⟩
noncomputable def c635M : Machine 4 := unpackMachine4 1045581457
noncomputable def c635tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f133c7cf1f0c7cfc30c40f1fcf033c3cf0c3c00c003cf0f0cfc
noncomputable def c635tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c333f3bfce3338c0ef03bccefff43fd3ff4cfdffc7c3df3f7c32
noncomputable def c635t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c635tl c635tr
noncomputable def c635S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c635t⟩
theorem c635tl_closed : every (GhostNGram.checkLocal c635M c635S 1) c635tl.values = true := by
  decide +kernel
theorem c635tr_closed : every (GhostNGram.checkLocal c635M c635S 1) c635tr.values = true := by
  decide +kernel
theorem c635t_closed : every (GhostNGram.checkLocal c635M c635S 1) c635t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c635tl c635tr (by decide +kernel) c635tl_closed c635tr_closed
noncomputable def c635 : VerifiedNonhalting4 := ⟨c635M,
  GhostNGram.check_neverHalts c635M c635S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c635t_closed)⟩
noncomputable def c636M : Machine 4 := unpackMachine4 1045589457
noncomputable def c636tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30c7f3c33f3cfcf0f033c00c003c30f0f3c
noncomputable def c636tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0cfc0e333bccef0f7c3203c4cf1f3c4c0e
noncomputable def c636t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15409) c636tl c636tr
noncomputable def c636S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c636t⟩
theorem c636tl_closed : every (GhostNGram.checkLocal c636M c636S 1) c636tl.values = true := by
  decide +kernel
theorem c636tr_closed : every (GhostNGram.checkLocal c636M c636S 1) c636tr.values = true := by
  decide +kernel
theorem c636t_closed : every (GhostNGram.checkLocal c636M c636S 1) c636t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15409) c636tl c636tr (by decide +kernel) c636tl_closed c636tr_closed
noncomputable def c636 : VerifiedNonhalting4 := ⟨c636M,
  GhostNGram.check_neverHalts c636M c636S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c636t_closed)⟩
noncomputable def c637M : Machine 4 := unpackMachine4 1109493457
noncomputable def c637tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c313cf3f3c30c7c3c00c003c30f033c
noncomputable def c637tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0ccc0ef03bccd33c7cf13337c32
noncomputable def c637t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c637tl c637tr
noncomputable def c637S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c637t⟩
theorem c637tl_closed : every (GhostNGram.checkLocal c637M c637S 1) c637tl.values = true := by
  decide +kernel
theorem c637tr_closed : every (GhostNGram.checkLocal c637M c637S 1) c637tr.values = true := by
  decide +kernel
theorem c637t_closed : every (GhostNGram.checkLocal c637M c637S 1) c637t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c637tl c637tr (by decide +kernel) c637tl_closed c637tr_closed
noncomputable def c637 : VerifiedNonhalting4 := ⟨c637M,
  GhostNGram.check_neverHalts c637M c637S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c637t_closed)⟩
noncomputable def c638M : Machine 4 := unpackMachine4 1109501457
noncomputable def c638tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x330d03c3400f103034030d0c0c40c31000c0003c000c43c31
noncomputable def c638tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf0320f0c83fcd3ff3430323f33433cd0c334f0cd0f334f3cd
noncomputable def c638tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16141) c638tll c638tlr
noncomputable def c638trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3fc333ccccf033fc0ccfc333fcc8300e0ccc8f3320fcc83c0e
noncomputable def c638trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfffccf3f3fcfccfff3fc3ccfcf33fccfff333c3cffcf3
noncomputable def c638tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258867) c638trl c638trr
noncomputable def c638t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64562) c638tl c638tr
noncomputable def c638S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c638t⟩
theorem c638tll_closed : every (GhostNGram.checkLocal c638M c638S 2) c638tll.values = true := by
  decide +kernel
theorem c638tlr_closed : every (GhostNGram.checkLocal c638M c638S 2) c638tlr.values = true := by
  decide +kernel
theorem c638tl_closed : every (GhostNGram.checkLocal c638M c638S 2) c638tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16141) c638tll c638tlr (by decide +kernel) c638tll_closed c638tlr_closed
theorem c638trl_closed : every (GhostNGram.checkLocal c638M c638S 2) c638trl.values = true := by
  decide +kernel
theorem c638trr_closed : every (GhostNGram.checkLocal c638M c638S 2) c638trr.values = true := by
  decide +kernel
theorem c638tr_closed : every (GhostNGram.checkLocal c638M c638S 2) c638tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258867) c638trl c638trr (by decide +kernel) c638trl_closed c638trr_closed
theorem c638t_closed : every (GhostNGram.checkLocal c638M c638S 2) c638t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64562) c638tl c638tr (by decide +kernel) c638tl_closed c638tr_closed
noncomputable def c638 : VerifiedNonhalting4 := ⟨c638M,
  GhostNGram.check_neverHalts c638M c638S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c638t_closed)⟩
noncomputable def c639M : Machine 4 := unpackMachine4 1109573457
noncomputable def c639t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x303bc3333f7cfdf0cbffc30c43fc00c003c3ff00f1
noncomputable def c639S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c639t⟩
theorem c639t_closed : every (GhostNGram.checkLocal c639M c639S 1) c639t.values = true := by
  decide +kernel
noncomputable def c639 : VerifiedNonhalting4 := ⟨c639M,
  GhostNGram.check_neverHalts c639M c639S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c639t_closed)⟩
noncomputable def c640M : Machine 4 := unpackMachine4 1109581457
noncomputable def c640tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfc4ff133c7c3103c7cf1fcf033c3cf0c3c00c003cf0f0c31
noncomputable def c640tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3fcef0cfccef038cce3f3bffdf0c83fd33f7cfd3ff4c0e
noncomputable def c640t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c640tl c640tr
noncomputable def c640S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c640t⟩
theorem c640tl_closed : every (GhostNGram.checkLocal c640M c640S 1) c640tl.values = true := by
  decide +kernel
theorem c640tr_closed : every (GhostNGram.checkLocal c640M c640S 1) c640tr.values = true := by
  decide +kernel
theorem c640t_closed : every (GhostNGram.checkLocal c640M c640S 1) c640t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c640tl c640tr (by decide +kernel) c640tl_closed c640tr_closed
noncomputable def c640 : VerifiedNonhalting4 := ⟨c640M,
  GhostNGram.check_neverHalts c640M c640S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c640t_closed)⟩
noncomputable def c641M : Machine 4 := unpackMachine4 1109589457
noncomputable def c641tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xf0f1fc0c400f1ffcf03f3c3fcf03031fccf0333c3ccf0f03c000c0003cfc0f00f3c
noncomputable def c641tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3f0333cf3bf3cefc33bf00e3c33833cefc0cbf0fd3c0cbf3f10cfc4f3f13c3f4300e
noncomputable def c641t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258289) c641tl c641tr
noncomputable def c641S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c641t⟩
theorem c641tl_closed : every (GhostNGram.checkLocal c641M c641S 2) c641tl.values = true := by
  decide +kernel
theorem c641tr_closed : every (GhostNGram.checkLocal c641M c641S 2) c641tr.values = true := by
  decide +kernel
theorem c641t_closed : every (GhostNGram.checkLocal c641M c641S 2) c641t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258289) c641tl c641tr (by decide +kernel) c641tl_closed c641tr_closed
noncomputable def c641 : VerifiedNonhalting4 := ⟨c641M,
  GhostNGram.check_neverHalts c641M c641S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c641t_closed)⟩
noncomputable def c642M : Machine 4 := unpackMachine4 1173445457
noncomputable def c642tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c313cf3f3c30c7c3c00c003c30f033c
noncomputable def c642tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0ccccef338c0e33c7cf1f0cbc0e
noncomputable def c642t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c642tl c642tr
noncomputable def c642S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c642t⟩
theorem c642tl_closed : every (GhostNGram.checkLocal c642M c642S 1) c642tl.values = true := by
  decide +kernel
theorem c642tr_closed : every (GhostNGram.checkLocal c642M c642S 1) c642tr.values = true := by
  decide +kernel
theorem c642t_closed : every (GhostNGram.checkLocal c642M c642S 1) c642t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c642tl c642tr (by decide +kernel) c642tl_closed c642tr_closed
noncomputable def c642 : VerifiedNonhalting4 := ⟨c642M,
  GhostNGram.check_neverHalts c642M c642S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c642t_closed)⟩
noncomputable def c643M : Machine 4 := unpackMachine4 8917445457
noncomputable def c643tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c313cf3f3c30c7c3c00c003c30f033c
noncomputable def c643tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33fc33333cc0e33c7cf1f0cbc0e
noncomputable def c643t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c643tl c643tr
noncomputable def c643S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c643t⟩
theorem c643tl_closed : every (GhostNGram.checkLocal c643M c643S 1) c643tl.values = true := by
  decide +kernel
theorem c643tr_closed : every (GhostNGram.checkLocal c643M c643S 1) c643tr.values = true := by
  decide +kernel
theorem c643t_closed : every (GhostNGram.checkLocal c643M c643S 1) c643t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c643tl c643tr (by decide +kernel) c643tl_closed c643tr_closed
noncomputable def c643 : VerifiedNonhalting4 := ⟨c643M,
  GhostNGram.check_neverHalts c643M c643S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c643t_closed)⟩
noncomputable def c644M : Machine 4 := unpackMachine4 11477445457
noncomputable def c644tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xffc8c0efcc80f1f0cbcf23cc4c31f0c4c3c00c003cf0f3f31
noncomputable def c644tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfcfff3cccff03ff0ff33ff33f3cff0e0c38f0ef0cfff3
noncomputable def c644t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15374) c644tl c644tr
noncomputable def c644S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c644t⟩
theorem c644tl_closed : every (GhostNGram.checkLocal c644M c644S 1) c644tl.values = true := by
  decide +kernel
theorem c644tr_closed : every (GhostNGram.checkLocal c644M c644S 1) c644tr.values = true := by
  decide +kernel
theorem c644t_closed : every (GhostNGram.checkLocal c644M c644S 1) c644t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15374) c644tl c644tr (by decide +kernel) c644tl_closed c644tr_closed
noncomputable def c644 : VerifiedNonhalting4 := ⟨c644M,
  GhostNGram.check_neverHalts c644M c644S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c644t_closed)⟩
noncomputable def c645M : Machine 4 := unpackMachine4 24277445457
noncomputable def c645tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0c4f3cfcf0c3130f3c3c00c033000f033c
noncomputable def c645tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf2ffc7c32fccbcf1fcc40f133c4ff1
noncomputable def c645tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3889) c645tll c645tlr
noncomputable def c645trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcef3383ce3f3bf0e303bc0e3c38cce
noncomputable def c645trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff33ffcff3fffc3ffccfcf3ffcff3f
noncomputable def c645tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15411) c645trl c645trr
noncomputable def c645t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c645tl c645tr
noncomputable def c645S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c645t⟩
theorem c645tll_closed : every (GhostNGram.checkLocal c645M c645S 1) c645tll.values = true := by
  decide +kernel
theorem c645tlr_closed : every (GhostNGram.checkLocal c645M c645S 1) c645tlr.values = true := by
  decide +kernel
theorem c645tl_closed : every (GhostNGram.checkLocal c645M c645S 1) c645tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3889) c645tll c645tlr (by decide +kernel) c645tll_closed c645tlr_closed
theorem c645trl_closed : every (GhostNGram.checkLocal c645M c645S 1) c645trl.values = true := by
  decide +kernel
theorem c645trr_closed : every (GhostNGram.checkLocal c645M c645S 1) c645trr.values = true := by
  decide +kernel
theorem c645tr_closed : every (GhostNGram.checkLocal c645M c645S 1) c645tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15411) c645trl c645trr (by decide +kernel) c645trl_closed c645trr_closed
theorem c645t_closed : every (GhostNGram.checkLocal c645M c645S 1) c645t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c645tl c645tr (by decide +kernel) c645tl_closed c645tr_closed
noncomputable def c645 : VerifiedNonhalting4 := ⟨c645M,
  GhostNGram.check_neverHalts c645M c645S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c645t_closed)⟩
noncomputable def c646M : Machine 4 := unpackMachine4 213797457
noncomputable def c646tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c31f3f0c31fcf333c3cf0cfcf0f303c30f30f000c00f000f033c
noncomputable def c646tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3003333bcce3038032f0cbc0effc73f13fc7cf1c3c4cf10fc7c0d
noncomputable def c646t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c646tl c646tr
noncomputable def c646S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c646t⟩
theorem c646tl_closed : every (GhostNGram.checkLocal c646M c646S 1) c646tl.values = true := by
  decide +kernel
theorem c646tr_closed : every (GhostNGram.checkLocal c646M c646S 1) c646tr.values = true := by
  decide +kernel
theorem c646t_closed : every (GhostNGram.checkLocal c646M c646S 1) c646t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c646tl c646tr (by decide +kernel) c646tl_closed c646tr_closed
noncomputable def c646 : VerifiedNonhalting4 := ⟨c646M,
  GhostNGram.check_neverHalts c646M c646S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c646t_closed)⟩
noncomputable def c647M : Machine 4 := unpackMachine4 533797457
noncomputable def c647t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc0ec00cc323037c0df0cbcfc30c40fc00c003c33f00f1
noncomputable def c647S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c647t⟩
theorem c647t_closed : every (GhostNGram.checkLocal c647M c647S 1) c647t.values = true := by
  decide +kernel
noncomputable def c647 : VerifiedNonhalting4 := ⟨c647M,
  GhostNGram.check_neverHalts c647M c647S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c647t_closed)⟩
noncomputable def c648M : Machine 4 := unpackMachine4 7701837457
noncomputable def c648t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0ff037c323038c3100c003c33f00f1
noncomputable def c648S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c648t⟩
theorem c648t_closed : every (GhostNGram.checkLocal c648M c648S 1) c648t.values = true := by
  decide +kernel
noncomputable def c648 : VerifiedNonhalting4 := ⟨c648M,
  GhostNGram.check_neverHalts c648M c648S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c648t_closed)⟩
noncomputable def c649M : Machine 4 := unpackMachine4 10261837457
noncomputable def c649t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303fc320038c0e30c40f100c003c33f3c0d
noncomputable def c649S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c649t⟩
theorem c649t_closed : every (GhostNGram.checkLocal c649M c649S 1) c649t.values = true := by
  decide +kernel
noncomputable def c649 : VerifiedNonhalting4 := ⟨c649M,
  GhostNGram.check_neverHalts c649M c649S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c649t_closed)⟩
noncomputable def c650M : Machine 4 := unpackMachine4 20501837457
noncomputable def c650tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc31f0c40fc33f3cfc30f3c3c00c00f000f033c
noncomputable def c650tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3ff0ffc0e333803ff037c3233c43f13034c0e
noncomputable def c650t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c650tl c650tr
noncomputable def c650S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c650t⟩
theorem c650tl_closed : every (GhostNGram.checkLocal c650M c650S 1) c650tl.values = true := by
  decide +kernel
theorem c650tr_closed : every (GhostNGram.checkLocal c650M c650S 1) c650tr.values = true := by
  decide +kernel
theorem c650t_closed : every (GhostNGram.checkLocal c650M c650S 1) c650t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c650tl c650tr (by decide +kernel) c650tl_closed c650tr_closed
noncomputable def c650 : VerifiedNonhalting4 := ⟨c650M,
  GhostNGram.check_neverHalts c650M c650S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c650t_closed)⟩
noncomputable def c651M : Machine 4 := unpackMachine4 23061837457
noncomputable def c651tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0d30c4f3103c4cfc00c033000f0ffc
noncomputable def c651tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3f3c380ce30ffcf2f337c32fcc8c0e
noncomputable def c651t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16141) c651tl c651tr
noncomputable def c651S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c651t⟩
theorem c651tl_closed : every (GhostNGram.checkLocal c651M c651S 1) c651tl.values = true := by
  decide +kernel
theorem c651tr_closed : every (GhostNGram.checkLocal c651M c651S 1) c651tr.values = true := by
  decide +kernel
theorem c651t_closed : every (GhostNGram.checkLocal c651M c651S 1) c651t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16141) c651tl c651tr (by decide +kernel) c651tl_closed c651tr_closed
noncomputable def c651 : VerifiedNonhalting4 := ⟨c651M,
  GhostNGram.check_neverHalts c651M c651S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c651t_closed)⟩
noncomputable def c652M : Machine 4 := unpackMachine4 533877457
noncomputable def c652t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf03bc03f0c80f1f0f4c0e30c4cfcf3f0c3c00c003cf0f3c31
noncomputable def c652S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c652t⟩
theorem c652t_closed : every (GhostNGram.checkLocal c652M c652S 1) c652t.values = true := by
  decide +kernel
noncomputable def c652 : VerifiedNonhalting4 := ⟨c652M,
  GhostNGram.check_neverHalts c652M c652S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c652t_closed)⟩
noncomputable def c653M : Machine 4 := unpackMachine4 1173877457
noncomputable def c653tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30c7f3c33f3cfcf0f033c00c003c30f0f3c
noncomputable def c653tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0cfc0e333bccef0f7c3203c4cf1f3c4c0e
noncomputable def c653t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15409) c653tl c653tr
noncomputable def c653S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c653t⟩
theorem c653tl_closed : every (GhostNGram.checkLocal c653M c653S 1) c653tl.values = true := by
  decide +kernel
theorem c653tr_closed : every (GhostNGram.checkLocal c653M c653S 1) c653tr.values = true := by
  decide +kernel
theorem c653t_closed : every (GhostNGram.checkLocal c653M c653S 1) c653t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15409) c653tl c653tr (by decide +kernel) c653tl_closed c653tr_closed
noncomputable def c653 : VerifiedNonhalting4 := ⟨c653M,
  GhostNGram.check_neverHalts c653M c653S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c653t_closed)⟩
noncomputable def c654M : Machine 4 := unpackMachine4 7701917457
noncomputable def c654tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30c7f3c33f3cfcf0f033c00c003c30f0f3c
noncomputable def c654tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccf303bc0e333fc3d03c4cf1f3c7c32
noncomputable def c654t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15409) c654tl c654tr
noncomputable def c654S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c654t⟩
theorem c654tl_closed : every (GhostNGram.checkLocal c654M c654S 1) c654tl.values = true := by
  decide +kernel
theorem c654tr_closed : every (GhostNGram.checkLocal c654M c654S 1) c654tr.values = true := by
  decide +kernel
theorem c654t_closed : every (GhostNGram.checkLocal c654M c654S 1) c654t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15409) c654tl c654tr (by decide +kernel) c654tl_closed c654tr_closed
noncomputable def c654 : VerifiedNonhalting4 := ⟨c654M,
  GhostNGram.check_neverHalts c654M c654S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c654t_closed)⟩
noncomputable def c655M : Machine 4 := unpackMachine4 10261917457
noncomputable def c655tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3f40f1f0f7f3d3ff0c3100c003c33f0f31
noncomputable def c655tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcf0c38f0e333fff2f0cbf32f3c8c0e
noncomputable def c655t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c655tl c655tr
noncomputable def c655S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c655t⟩
theorem c655tl_closed : every (GhostNGram.checkLocal c655M c655S 1) c655tl.values = true := by
  decide +kernel
theorem c655tr_closed : every (GhostNGram.checkLocal c655M c655S 1) c655tr.values = true := by
  decide +kernel
theorem c655t_closed : every (GhostNGram.checkLocal c655M c655S 1) c655t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c655tl c655tr (by decide +kernel) c655tl_closed c655tr_closed
noncomputable def c655 : VerifiedNonhalting4 := ⟨c655M,
  GhostNGram.check_neverHalts c655M c655S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c655t_closed)⟩
noncomputable def c656M : Machine 4 := unpackMachine4 20501917457
noncomputable def c656tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfc0cf0f3cfcf0c3c00c03f000f3c3c
noncomputable def c656tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f103c4cf1f3c4c310ff0ffcfff3c31
noncomputable def c656tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15612) c656tll c656tlr
noncomputable def c656trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0efff7c32303bcfdffc7c3d33f4ffd
noncomputable def c656trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccfff338fceff3bcff
noncomputable def c656tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3278) c656trl c656trr
noncomputable def c656t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c656tl c656tr
noncomputable def c656S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c656t⟩
theorem c656tll_closed : every (GhostNGram.checkLocal c656M c656S 1) c656tll.values = true := by
  decide +kernel
theorem c656tlr_closed : every (GhostNGram.checkLocal c656M c656S 1) c656tlr.values = true := by
  decide +kernel
theorem c656tl_closed : every (GhostNGram.checkLocal c656M c656S 1) c656tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15612) c656tll c656tlr (by decide +kernel) c656tll_closed c656tlr_closed
theorem c656trl_closed : every (GhostNGram.checkLocal c656M c656S 1) c656trl.values = true := by
  decide +kernel
theorem c656trr_closed : every (GhostNGram.checkLocal c656M c656S 1) c656trr.values = true := by
  decide +kernel
theorem c656tr_closed : every (GhostNGram.checkLocal c656M c656S 1) c656tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3278) c656trl c656trr (by decide +kernel) c656trl_closed c656trr_closed
theorem c656t_closed : every (GhostNGram.checkLocal c656M c656S 1) c656t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c656tl c656tr (by decide +kernel) c656tl_closed c656tr_closed
noncomputable def c656 : VerifiedNonhalting4 := ⟨c656M,
  GhostNGram.check_neverHalts c656M c656S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c656t_closed)⟩
noncomputable def c657M : Machine 4 := unpackMachine4 23061917457
noncomputable def c657tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcf4f3103c7c3d33f0ffc00c033000f0c31
noncomputable def c657tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ffcf0e0f38cfff3cbff2fff7c32fcc8c0e
noncomputable def c657t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c657tl c657tr
noncomputable def c657S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c657t⟩
theorem c657tl_closed : every (GhostNGram.checkLocal c657M c657S 1) c657tl.values = true := by
  decide +kernel
theorem c657tr_closed : every (GhostNGram.checkLocal c657M c657S 1) c657tr.values = true := by
  decide +kernel
theorem c657t_closed : every (GhostNGram.checkLocal c657M c657S 1) c657t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c657tl c657tr (by decide +kernel) c657tl_closed c657tr_closed
noncomputable def c657 : VerifiedNonhalting4 := ⟨c657M,
  GhostNGram.check_neverHalts c657M c657S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c657t_closed)⟩
noncomputable def c658M : Machine 4 := unpackMachine4 1301997457
noncomputable def c658tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf133c4c313cf3f3cf0c4c3cf0f30f000c00f000f033c
noncomputable def c658tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf0ffc3fccef038cce0c3fccdf0cbff10fc4ff13334c0e
noncomputable def c658t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c658tl c658tr
noncomputable def c658S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c658t⟩
theorem c658tl_closed : every (GhostNGram.checkLocal c658M c658S 1) c658tl.values = true := by
  decide +kernel
theorem c658tr_closed : every (GhostNGram.checkLocal c658M c658S 1) c658tr.values = true := by
  decide +kernel
theorem c658t_closed : every (GhostNGram.checkLocal c658M c658S 1) c658t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c658tl c658tr (by decide +kernel) c658tl_closed c658tr_closed
noncomputable def c658 : VerifiedNonhalting4 := ⟨c658M,
  GhostNGram.check_neverHalts c658M c658S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c658t_closed)⟩
noncomputable def c659M : Machine 4 := unpackMachine4 2581997457
noncomputable def c659t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3fc3230380f100c003c30c4ccd
noncomputable def c659S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c659t⟩
theorem c659t_closed : every (GhostNGram.checkLocal c659M c659S 1) c659t.values = true := by
  decide +kernel
noncomputable def c659 : VerifiedNonhalting4 := ⟨c659M,
  GhostNGram.check_neverHalts c659M c659S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c659t_closed)⟩
noncomputable def c660M : Machine 4 := unpackMachine4 3861997457
noncomputable def c660tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cf10fc40f130c7c3133c433c3cf0c3c00c003cf0f3f3c
noncomputable def c660tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf0ffc3fccef038cce0c3c0f2c3cbccdffc4ccdf0c8c0e
noncomputable def c660t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c660tl c660tr
noncomputable def c660S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c660t⟩
theorem c660tl_closed : every (GhostNGram.checkLocal c660M c660S 1) c660tl.values = true := by
  decide +kernel
theorem c660tr_closed : every (GhostNGram.checkLocal c660M c660S 1) c660tr.values = true := by
  decide +kernel
theorem c660t_closed : every (GhostNGram.checkLocal c660M c660S 1) c660t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c660tl c660tr (by decide +kernel) c660tl_closed c660tr_closed
noncomputable def c660 : VerifiedNonhalting4 := ⟨c660M,
  GhostNGram.check_neverHalts c660M c660S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c660t_closed)⟩
noncomputable def c661M : Machine 4 := unpackMachine4 7701997457
noncomputable def c661t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3c3830fffcbf32f3c8c0e3f340f13334c3100c003c3cc7c32
noncomputable def c661S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c661t⟩
theorem c661t_closed : every (GhostNGram.checkLocal c661M c661S 1) c661t.values = true := by
  decide +kernel
noncomputable def c661 : VerifiedNonhalting4 := ⟨c661M,
  GhostNGram.check_neverHalts c661M c661S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c661t_closed)⟩
noncomputable def c662M : Machine 4 := unpackMachine4 10261997457
noncomputable def c662t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30f3038f0ef3cbc32fccbff23f340f13334c3100c003c3cc4032
noncomputable def c662S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c662t⟩
theorem c662t_closed : every (GhostNGram.checkLocal c662M c662S 1) c662t.values = true := by
  decide +kernel
noncomputable def c662 : VerifiedNonhalting4 := ⟨c662M,
  GhostNGram.check_neverHalts c662M c662S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c662t_closed)⟩
noncomputable def c663M : Machine 4 := unpackMachine4 15381997457
noncomputable def c663tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c7c3103c7c3c00c003c30f0c31
noncomputable def c663tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcfc33f3cfcc0e3337ccdf0cbc0e
noncomputable def c663t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c663tl c663tr
noncomputable def c663S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c663t⟩
theorem c663tl_closed : every (GhostNGram.checkLocal c663M c663S 1) c663tl.values = true := by
  decide +kernel
theorem c663tr_closed : every (GhostNGram.checkLocal c663M c663S 1) c663tr.values = true := by
  decide +kernel
theorem c663t_closed : every (GhostNGram.checkLocal c663M c663S 1) c663t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c663tl c663tr (by decide +kernel) c663tl_closed c663tr_closed
noncomputable def c663 : VerifiedNonhalting4 := ⟨c663M,
  GhostNGram.check_neverHalts c663M c663S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c663t_closed)⟩
noncomputable def c664M : Machine 4 := unpackMachine4 20501997457
noncomputable def c664tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfcf3f0f3cfcf00fc30f3c3c00c00f000f033c
noncomputable def c664tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0df0343f13fc7ff103c4cf1f0c4f31fcc7cf1
noncomputable def c664tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3121) c664tll c664tlr
noncomputable def c664trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0ef03bf32f3cbff23f37fcdfc34ccdf337c32
noncomputable def c664trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3ffcfcc3ff0fc33f3f3bfcefc38ccef33803f
noncomputable def c664tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3854) c664trl c664trr
noncomputable def c664t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3853) c664tl c664tr
noncomputable def c664S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c664t⟩
theorem c664tll_closed : every (GhostNGram.checkLocal c664M c664S 1) c664tll.values = true := by
  decide +kernel
theorem c664tlr_closed : every (GhostNGram.checkLocal c664M c664S 1) c664tlr.values = true := by
  decide +kernel
theorem c664tl_closed : every (GhostNGram.checkLocal c664M c664S 1) c664tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3121) c664tll c664tlr (by decide +kernel) c664tll_closed c664tlr_closed
theorem c664trl_closed : every (GhostNGram.checkLocal c664M c664S 1) c664trl.values = true := by
  decide +kernel
theorem c664trr_closed : every (GhostNGram.checkLocal c664M c664S 1) c664trr.values = true := by
  decide +kernel
theorem c664tr_closed : every (GhostNGram.checkLocal c664M c664S 1) c664tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3854) c664trl c664trr (by decide +kernel) c664trl_closed c664trr_closed
theorem c664t_closed : every (GhostNGram.checkLocal c664M c664S 1) c664t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3853) c664tl c664tr (by decide +kernel) c664tl_closed c664tr_closed
noncomputable def c664 : VerifiedNonhalting4 := ⟨c664M,
  GhostNGram.check_neverHalts c664M c664S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c664t_closed)⟩
noncomputable def c665M : Machine 4 := unpackMachine4 21781997457
noncomputable def c665t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3c3833fffcbf32f3c8c0e3f340f13334c3100c003c3cc7c32
noncomputable def c665S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c665t⟩
theorem c665t_closed : every (GhostNGram.checkLocal c665M c665S 1) c665t.values = true := by
  decide +kernel
noncomputable def c665 : VerifiedNonhalting4 := ⟨c665M,
  GhostNGram.check_neverHalts c665M c665S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c665t_closed)⟩
noncomputable def c666M : Machine 4 := unpackMachine4 23061997457
noncomputable def c666tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc310cf0f3cfcf0c3c00c033000f3c3c
noncomputable def c666tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccd0fc4ff1ffc4cf13cc7f3103c7cf1
noncomputable def c666tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15409) c666tll c666tlr
noncomputable def c666trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0ef3cbff2303bf323f37fcdf0c80f2
noncomputable def c666trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3fff3833f3cffccefc380ce3338fce
noncomputable def c666tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3854) c666trl c666trr
noncomputable def c666t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c666tl c666tr
noncomputable def c666S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c666t⟩
theorem c666tll_closed : every (GhostNGram.checkLocal c666M c666S 1) c666tll.values = true := by
  decide +kernel
theorem c666tlr_closed : every (GhostNGram.checkLocal c666M c666S 1) c666tlr.values = true := by
  decide +kernel
theorem c666tl_closed : every (GhostNGram.checkLocal c666M c666S 1) c666tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15409) c666tll c666tlr (by decide +kernel) c666tll_closed c666tlr_closed
theorem c666trl_closed : every (GhostNGram.checkLocal c666M c666S 1) c666trl.values = true := by
  decide +kernel
theorem c666trr_closed : every (GhostNGram.checkLocal c666M c666S 1) c666trr.values = true := by
  decide +kernel
theorem c666tr_closed : every (GhostNGram.checkLocal c666M c666S 1) c666tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3854) c666trl c666trr (by decide +kernel) c666trl_closed c666trr_closed
theorem c666t_closed : every (GhostNGram.checkLocal c666M c666S 1) c666t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c666tl c666tr (by decide +kernel) c666tl_closed c666tr_closed
noncomputable def c666 : VerifiedNonhalting4 := ⟨c666M,
  GhostNGram.check_neverHalts c666M c666S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c666t_closed)⟩
noncomputable def c667M : Machine 4 := unpackMachine4 1302077457
noncomputable def c667t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf0f3ccfdf0c8c0e30c40f100c003c03f0c3d
noncomputable def c667S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c667t⟩
theorem c667t_closed : every (GhostNGram.checkLocal c667M c667S 1) c667t.values = true := by
  decide +kernel
noncomputable def c667 : VerifiedNonhalting4 := ⟨c667M,
  GhostNGram.check_neverHalts c667M c667S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c667t_closed)⟩
noncomputable def c668M : Machine 4 := unpackMachine4 3862077457
noncomputable def c668tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ff40f133f4c3100c033000f0f31
noncomputable def c668tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c0ce0f38c0efccbcf2ffc8f0e
noncomputable def c668t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c668tl c668tr
noncomputable def c668S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c668t⟩
theorem c668tl_closed : every (GhostNGram.checkLocal c668M c668S 1) c668tl.values = true := by
  decide +kernel
theorem c668tr_closed : every (GhostNGram.checkLocal c668M c668S 1) c668tr.values = true := by
  decide +kernel
theorem c668t_closed : every (GhostNGram.checkLocal c668M c668S 1) c668t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c668tl c668tr (by decide +kernel) c668tl_closed c668tr_closed
noncomputable def c668 : VerifiedNonhalting4 := ⟨c668M,
  GhostNGram.check_neverHalts c668M c668S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c668t_closed)⟩
noncomputable def c669M : Machine 4 := unpackMachine4 7702077457
noncomputable def c669t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cf3038f0ef3cbc32fccbff233f4f3103c403c00c033030c4ffd
noncomputable def c669S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c669t⟩
theorem c669t_closed : every (GhostNGram.checkLocal c669M c669S 1) c669t.values = true := by
  decide +kernel
noncomputable def c669 : VerifiedNonhalting4 := ⟨c669M,
  GhostNGram.check_neverHalts c669M c669S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c669t_closed)⟩
noncomputable def c670M : Machine 4 := unpackMachine4 10262077457
noncomputable def c670t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cf3038f0ef3c8332fccbff23ff40f133f4c3100c003c3cc7c32
noncomputable def c670S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c670t⟩
theorem c670t_closed : every (GhostNGram.checkLocal c670M c670S 1) c670t.values = true := by
  decide +kernel
noncomputable def c670 : VerifiedNonhalting4 := ⟨c670M,
  GhostNGram.check_neverHalts c670M c670S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c670t_closed)⟩
noncomputable def c671M : Machine 4 := unpackMachine4 14102077457
noncomputable def c671tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3d30c7c3103c4cfc00c003cf0f3cfc
noncomputable def c671tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccfff3f7c32303bcff
noncomputable def c671t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c671tl c671tr
noncomputable def c671S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c671t⟩
theorem c671tl_closed : every (GhostNGram.checkLocal c671M c671S 1) c671tl.values = true := by
  decide +kernel
theorem c671tr_closed : every (GhostNGram.checkLocal c671M c671S 1) c671tr.values = true := by
  decide +kernel
theorem c671t_closed : every (GhostNGram.checkLocal c671M c671S 1) c671t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c671tl c671tr (by decide +kernel) c671tl_closed c671tr_closed
noncomputable def c671 : VerifiedNonhalting4 := ⟨c671M,
  GhostNGram.check_neverHalts c671M c671S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c671t_closed)⟩
noncomputable def c672M : Machine 4 := unpackMachine4 15382077457
noncomputable def c672t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3230380f100c003c30c4cfd
noncomputable def c672S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c672t⟩
theorem c672t_closed : every (GhostNGram.checkLocal c672M c672S 1) c672t.values = true := by
  decide +kernel
noncomputable def c672 : VerifiedNonhalting4 := ⟨c672M,
  GhostNGram.check_neverHalts c672M c672S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c672t_closed)⟩
noncomputable def c673M : Machine 4 := unpackMachine4 16662077457
noncomputable def c673tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf133c7f3c30c7c31f0f033c00c003c30f0f3c
noncomputable def c673tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffcce0ffcfff303bc0e33f7cfdf0c8cce
noncomputable def c673t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c673tl c673tr
noncomputable def c673S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c673t⟩
theorem c673tl_closed : every (GhostNGram.checkLocal c673M c673S 1) c673tl.values = true := by
  decide +kernel
theorem c673tr_closed : every (GhostNGram.checkLocal c673M c673S 1) c673tr.values = true := by
  decide +kernel
theorem c673t_closed : every (GhostNGram.checkLocal c673M c673S 1) c673t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c673tl c673tr (by decide +kernel) c673tl_closed c673tr_closed
noncomputable def c673 : VerifiedNonhalting4 := ⟨c673M,
  GhostNGram.check_neverHalts c673M c673S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c673t_closed)⟩
noncomputable def c674M : Machine 4 := unpackMachine4 20502077457
noncomputable def c674tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3c40f133c4c313ff3ffcf0c7f3c0cf0f3c30f00300fc003cf0f03fc
noncomputable def c674tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfffc3ff3ffcfce333bcceff38c0efff7c32f3f4ff1ffc4cfd3ff7c0e
noncomputable def c674t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c674tl c674tr
noncomputable def c674S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c674t⟩
theorem c674tl_closed : every (GhostNGram.checkLocal c674M c674S 1) c674tl.values = true := by
  decide +kernel
theorem c674tr_closed : every (GhostNGram.checkLocal c674M c674S 1) c674tr.values = true := by
  decide +kernel
theorem c674t_closed : every (GhostNGram.checkLocal c674M c674S 1) c674t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c674tl c674tr (by decide +kernel) c674tl_closed c674tr_closed
noncomputable def c674 : VerifiedNonhalting4 := ⟨c674M,
  GhostNGram.check_neverHalts c674M c674S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c674t_closed)⟩
noncomputable def c675M : Machine 4 := unpackMachine4 21782077457
noncomputable def c675tll : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 13 0x2b847a2b642eb00c85f2b8676ab6486b95c857002e76ab6400b1e8ad90bae37215c86b8dc8570001570b140000000c00000020b1400095c2c50bae57215c
noncomputable def c675tlr : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 13 0x2c755971ae11e365c4bae59d7692eb8e75da61ae39d76986b9675da6b8400133100b00754f4002544501000003140400154450100b0003c86b8401e34d
noncomputable def c675tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 144619807100) c675tll c675tlr
noncomputable def c675trl : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 13 0x14755c460059e5711801400080e2cf0001c0a14c000702adf000307ab8639e5ad00b96796b61ac01dfa1ae19e565c4bac01dfa100b8e796b6b8659e5ad
noncomputable def c675trr : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 13 0xbae79678786b9e59e1cbac78e7870001d544bc00279512f86b1e39e1e16659da96ad71e3727a16639da96859007a238b6639da962d99676a5ab5e795c9e
noncomputable def c675tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 48922486870) c675trl c675trr
noncomputable def c675t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 779704689) c675tl c675tr
noncomputable def c675S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 2 6 0x9678e79e51e31d5007000), (unpackWindows 5 2 6 0x86b2ebae100b000), c675t⟩
theorem c675tll_closed : every (GhostNGram.checkLocal c675M c675S 1) c675tll.values = true := by
  decide +kernel
theorem c675tlr_closed : every (GhostNGram.checkLocal c675M c675S 1) c675tlr.values = true := by
  decide +kernel
theorem c675tl_closed : every (GhostNGram.checkLocal c675M c675S 1) c675tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 144619807100) c675tll c675tlr (by decide +kernel) c675tll_closed c675tlr_closed
theorem c675trl_closed : every (GhostNGram.checkLocal c675M c675S 1) c675trl.values = true := by
  decide +kernel
theorem c675trr_closed : every (GhostNGram.checkLocal c675M c675S 1) c675trr.values = true := by
  decide +kernel
theorem c675tr_closed : every (GhostNGram.checkLocal c675M c675S 1) c675tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 48922486870) c675trl c675trr (by decide +kernel) c675trl_closed c675trr_closed
theorem c675t_closed : every (GhostNGram.checkLocal c675M c675S 1) c675t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 779704689) c675tl c675tr (by decide +kernel) c675tl_closed c675tr_closed
noncomputable def c675 : VerifiedNonhalting4 := ⟨c675M,
  GhostNGram.check_neverHalts c675M c675S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c675t_closed)⟩
noncomputable def c676M : Machine 4 := unpackMachine4 23062077457
noncomputable def c676tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc310cf0f3cfcf0c3c00c033000f3c3c
noncomputable def c676tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfd0fc4ff1ffc4cf13cc7f3103c7cf1
noncomputable def c676tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15409) c676tll c676tlr
noncomputable def c676trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0e0fcbff2303bf323ff7ffdf0cbcf2
noncomputable def c676trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fffff383ff3ffc3cefc38ccef338fce
noncomputable def c676tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3854) c676trl c676trr
noncomputable def c676t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c676tl c676tr
noncomputable def c676S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c676t⟩
theorem c676tll_closed : every (GhostNGram.checkLocal c676M c676S 1) c676tll.values = true := by
  decide +kernel
theorem c676tlr_closed : every (GhostNGram.checkLocal c676M c676S 1) c676tlr.values = true := by
  decide +kernel
theorem c676tl_closed : every (GhostNGram.checkLocal c676M c676S 1) c676tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15409) c676tll c676tlr (by decide +kernel) c676tll_closed c676tlr_closed
theorem c676trl_closed : every (GhostNGram.checkLocal c676M c676S 1) c676trl.values = true := by
  decide +kernel
theorem c676trr_closed : every (GhostNGram.checkLocal c676M c676S 1) c676trr.values = true := by
  decide +kernel
theorem c676tr_closed : every (GhostNGram.checkLocal c676M c676S 1) c676tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3854) c676trl c676trr (by decide +kernel) c676trl_closed c676trr_closed
theorem c676t_closed : every (GhostNGram.checkLocal c676M c676S 1) c676t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c676tl c676tr (by decide +kernel) c676tl_closed c676tr_closed
noncomputable def c676 : VerifiedNonhalting4 := ⟨c676M,
  GhostNGram.check_neverHalts c676M c676S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c676t_closed)⟩
noncomputable def c677M : Machine 4 := unpackMachine4 22085457
noncomputable def c677tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30c4f3cfcf3c3c00c003c30f033c
noncomputable def c677tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33bc0e333bc3203c4cf1f3c4c0e
noncomputable def c677t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15409) c677tl c677tr
noncomputable def c677S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c677t⟩
theorem c677tl_closed : every (GhostNGram.checkLocal c677M c677S 1) c677tl.values = true := by
  decide +kernel
theorem c677tr_closed : every (GhostNGram.checkLocal c677M c677S 1) c677tr.values = true := by
  decide +kernel
theorem c677t_closed : every (GhostNGram.checkLocal c677M c677S 1) c677t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15409) c677tl c677tr (by decide +kernel) c677tl_closed c677tr_closed
noncomputable def c677 : VerifiedNonhalting4 := ⟨c677M,
  GhostNGram.check_neverHalts c677M c677S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c677t_closed)⟩
noncomputable def c678M : Machine 4 := unpackMachine4 5334245457
noncomputable def c678tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30f133c4c31f0c40f1c0f0c3c00c303000f3c3c
noncomputable def c678tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccff33c0c3c30f00f303bc0e00cbc320038003
noncomputable def c678t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c678tl c678tr
noncomputable def c678S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c678t⟩
theorem c678tl_closed : every (GhostNGram.checkLocal c678M c678S 1) c678tl.values = true := by
  decide +kernel
theorem c678tr_closed : every (GhostNGram.checkLocal c678M c678S 1) c678tr.values = true := by
  decide +kernel
theorem c678t_closed : every (GhostNGram.checkLocal c678M c678S 1) c678t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c678tl c678tr (by decide +kernel) c678tl_closed c678tr_closed
noncomputable def c678 : VerifiedNonhalting4 := ⟨c678M,
  GhostNGram.check_neverHalts c678M c678S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c678t_closed)⟩
noncomputable def c679M : Machine 4 := unpackMachine4 5526245457
noncomputable def c679tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf1f0f0c31f0c703c00c303000f0c3c
noncomputable def c679tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccf000f00f333cc0e33c7cf1f0cbc0e
noncomputable def c679t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c679tl c679tr
noncomputable def c679S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c679t⟩
theorem c679tl_closed : every (GhostNGram.checkLocal c679M c679S 1) c679tl.values = true := by
  decide +kernel
theorem c679tr_closed : every (GhostNGram.checkLocal c679M c679S 1) c679tr.values = true := by
  decide +kernel
theorem c679t_closed : every (GhostNGram.checkLocal c679M c679S 1) c679t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c679tl c679tr (by decide +kernel) c679tl_closed c679tr_closed
noncomputable def c679 : VerifiedNonhalting4 := ⟨c679M,
  GhostNGram.check_neverHalts c679M c679S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c679t_closed)⟩
noncomputable def c680M : Machine 4 := unpackMachine4 5654245457
noncomputable def c680tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf3320c038fc323c0c8cc3230cc83c31003c4003c000c00c300c0c4c032
noncomputable def c680tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x30cf0f33ccc0f0f30cc00f30c3f00c30c30f0c0300c3b0003c0c0f0cc3
noncomputable def c680t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15374) c680tl c680tr
noncomputable def c680S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 3 3 2 0x3300), c680t⟩
theorem c680tl_closed : every (GhostNGram.checkLocal c680M c680S 2) c680tl.values = true := by
  decide +kernel
theorem c680tr_closed : every (GhostNGram.checkLocal c680M c680S 2) c680tr.values = true := by
  decide +kernel
theorem c680t_closed : every (GhostNGram.checkLocal c680M c680S 2) c680t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15374) c680tl c680tr (by decide +kernel) c680tl_closed c680tr_closed
noncomputable def c680 : VerifiedNonhalting4 := ⟨c680M,
  GhostNGram.check_neverHalts c680M c680S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c680t_closed)⟩
noncomputable def c681M : Machine 4 := unpackMachine4 6166245457
noncomputable def c681tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30f1f0c40f1fcf333c3cf0c31f0f303c30f30f000c00f000f033c
noncomputable def c681tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333fccf00ccccef33b00f303bff1f0cb3f1f3c43f13fc7c0e
noncomputable def c681t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3313) c681tl c681tr
noncomputable def c681S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c681t⟩
theorem c681tl_closed : every (GhostNGram.checkLocal c681M c681S 1) c681tl.values = true := by
  decide +kernel
theorem c681tr_closed : every (GhostNGram.checkLocal c681M c681S 1) c681tr.values = true := by
  decide +kernel
theorem c681t_closed : every (GhostNGram.checkLocal c681M c681S 1) c681t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3313) c681tl c681tr (by decide +kernel) c681tl_closed c681tr_closed
noncomputable def c681 : VerifiedNonhalting4 := ⟨c681M,
  GhostNGram.check_neverHalts c681M c681S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c681t_closed)⟩
noncomputable def c682M : Machine 4 := unpackMachine4 6294245457
noncomputable def c682tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x1feffae811ba7bfcb2046ffeff2c8002800050e000093a4e080007fa9382000bdfb1438008f7ecba90001f60ca040088000ba90001f62a25000000001800001dfb0600000000a8940000000ca0411b8000382
noncomputable def c682tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x1190000a1f0001d49d20c00077fd483d534000120e9aa7fbfeea8ca8000120c0001d2748303a9feffbaa32a27bfeeaa6a89effbaa9aa0009eea0023feffb281190009ed203a89effbaa32a7fbfeea
noncomputable def c682tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 41678406) c682tll c682tlr
noncomputable def c682trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x1d4d0009a7704649efe99c1197fbfa670022001e57e54d77fdfd3d535dff7f4c008f7f995f0465dff7f4f54d013dfd3001ddff7f4dd4d013dfd30001dff5d1c008813dfcb953404f7f4dd4d77fdfd3
noncomputable def c682trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x29aa77fdd7f03a9dff75fe32a77fdd7f8ca804f75ff54d7fbfa7703a804f75fe9aa013dd7f7535fefe9df54d27bfa77001dfefe9ddd4d27bfa77d53400269dc00727bfa7795349efe9de54d7fbfa77
noncomputable def c682tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2563290208887) c682trl c682trr
noncomputable def c682t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2863132577063) c682tl c682tr
noncomputable def c682S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x1fefd3dff7fd027bdfb3fd4a4e90013d49ce938000), (unpackWindows 10 3 5 0x354d4a9a75354d5232a01d4046400440070000), c682t⟩
theorem c682tll_closed : every (GhostNGram.checkLocal c682M c682S 2) c682tll.values = true := by
  decide +kernel
theorem c682tlr_closed : every (GhostNGram.checkLocal c682M c682S 2) c682tlr.values = true := by
  decide +kernel
theorem c682tl_closed : every (GhostNGram.checkLocal c682M c682S 2) c682tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 41678406) c682tll c682tlr (by decide +kernel) c682tll_closed c682tlr_closed
theorem c682trl_closed : every (GhostNGram.checkLocal c682M c682S 2) c682trl.values = true := by
  decide +kernel
theorem c682trr_closed : every (GhostNGram.checkLocal c682M c682S 2) c682trr.values = true := by
  decide +kernel
theorem c682tr_closed : every (GhostNGram.checkLocal c682M c682S 2) c682tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2563290208887) c682trl c682trr (by decide +kernel) c682trl_closed c682trr_closed
theorem c682t_closed : every (GhostNGram.checkLocal c682M c682S 2) c682t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2863132577063) c682tl c682tr (by decide +kernel) c682tl_closed c682tr_closed
noncomputable def c682 : VerifiedNonhalting4 := ⟨c682M,
  GhostNGram.check_neverHalts c682M c682S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c682t_closed)⟩
noncomputable def c683M : Machine 4 := unpackMachine4 7702245457
noncomputable def c683tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30c4f3cfcf3c3c00c003c30f033c
noncomputable def c683tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33fc0e333fc3203c4cf1f3c4c0e
noncomputable def c683t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15409) c683tl c683tr
noncomputable def c683S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c683t⟩
theorem c683tl_closed : every (GhostNGram.checkLocal c683M c683S 1) c683tl.values = true := by
  decide +kernel
theorem c683tr_closed : every (GhostNGram.checkLocal c683M c683S 1) c683tr.values = true := by
  decide +kernel
theorem c683t_closed : every (GhostNGram.checkLocal c683M c683S 1) c683t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15409) c683tl c683tr (by decide +kernel) c683tl_closed c683tr_closed
noncomputable def c683 : VerifiedNonhalting4 := ⟨c683M,
  GhostNGram.check_neverHalts c683M c683S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c683t_closed)⟩
noncomputable def c684M : Machine 4 := unpackMachine4 10262245457
noncomputable def c684t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333cfcf0c3bff23038f0efcc80f1f0c8c3100c003c3cc7cf2
noncomputable def c684S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c684t⟩
theorem c684t_closed : every (GhostNGram.checkLocal c684M c684S 1) c684t.values = true := by
  decide +kernel
noncomputable def c684 : VerifiedNonhalting4 := ⟨c684M,
  GhostNGram.check_neverHalts c684M c684S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c684t_closed)⟩
noncomputable def c685M : Machine 4 := unpackMachine4 11734245457
noncomputable def c685tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3cbc320ccbf323cc40f100c003c30c4032
noncomputable def c685tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcf030c30f333cf0e0038c0e0c38003
noncomputable def c685t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c685tl c685tr
noncomputable def c685S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c685t⟩
theorem c685tl_closed : every (GhostNGram.checkLocal c685M c685S 1) c685tl.values = true := by
  decide +kernel
theorem c685tr_closed : every (GhostNGram.checkLocal c685M c685S 1) c685tr.values = true := by
  decide +kernel
theorem c685t_closed : every (GhostNGram.checkLocal c685M c685S 1) c685t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c685tl c685tr (by decide +kernel) c685tl_closed c685tr_closed
noncomputable def c685 : VerifiedNonhalting4 := ⟨c685M,
  GhostNGram.check_neverHalts c685M c685S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c685t_closed)⟩
noncomputable def c686M : Machine 4 := unpackMachine4 11926245457
noncomputable def c686t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfcf0c3cccf3c3bff23038003fcc80f1f0c8c3100c003c3cc7cf2
noncomputable def c686S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c686t⟩
theorem c686t_closed : every (GhostNGram.checkLocal c686M c686S 1) c686t.values = true := by
  decide +kernel
noncomputable def c686 : VerifiedNonhalting4 := ⟨c686M,
  GhostNGram.check_neverHalts c686M c686S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c686t_closed)⟩
noncomputable def c687M : Machine 4 := unpackMachine4 11990245457
noncomputable def c687tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcc8c32f0c8f3230c4f3100c003c00c40f1
noncomputable def c687tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcf0c3c0cf333c003ffc8c0e3c38303
noncomputable def c687t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c687tl c687tr
noncomputable def c687S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c687t⟩
theorem c687tl_closed : every (GhostNGram.checkLocal c687M c687S 1) c687tl.values = true := by
  decide +kernel
theorem c687tr_closed : every (GhostNGram.checkLocal c687M c687S 1) c687tr.values = true := by
  decide +kernel
theorem c687t_closed : every (GhostNGram.checkLocal c687M c687S 1) c687t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c687tl c687tr (by decide +kernel) c687tl_closed c687tr_closed
noncomputable def c687 : VerifiedNonhalting4 := ⟨c687M,
  GhostNGram.check_neverHalts c687M c687S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c687t_closed)⟩
noncomputable def c688M : Machine 4 := unpackMachine4 12054245457
noncomputable def c688tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3200cbc320cc8f3100c003c30c40f1
noncomputable def c688tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f3c30f333c003ffc8c0e3c380c3
noncomputable def c688t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c688tl c688tr
noncomputable def c688S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c688t⟩
theorem c688tl_closed : every (GhostNGram.checkLocal c688M c688S 1) c688tl.values = true := by
  decide +kernel
theorem c688tr_closed : every (GhostNGram.checkLocal c688M c688S 1) c688tr.values = true := by
  decide +kernel
theorem c688t_closed : every (GhostNGram.checkLocal c688M c688S 1) c688t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c688tl c688tr (by decide +kernel) c688tl_closed c688tr_closed
noncomputable def c688 : VerifiedNonhalting4 := ⟨c688M,
  GhostNGram.check_neverHalts c688M c688S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c688t_closed)⟩
noncomputable def c689M : Machine 4 := unpackMachine4 12566245457
noncomputable def c689tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0c4f3cfcf0c3130f3c3c00c00f000f033c
noncomputable def c689tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f323fc7ff1f0cbcf1fcc40f133c43f1
noncomputable def c689tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3889) c689tll c689tlr
noncomputable def c689trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfcce3f3bfce3c3bf0effc8c0ef038cce
noncomputable def c689trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcf333fccf3f3cf0f303fc0f0c3ff0f
noncomputable def c689tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15) c689trl c689trr
noncomputable def c689t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c689tl c689tr
noncomputable def c689S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c689t⟩
theorem c689tll_closed : every (GhostNGram.checkLocal c689M c689S 1) c689tll.values = true := by
  decide +kernel
theorem c689tlr_closed : every (GhostNGram.checkLocal c689M c689S 1) c689tlr.values = true := by
  decide +kernel
theorem c689tl_closed : every (GhostNGram.checkLocal c689M c689S 1) c689tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3889) c689tll c689tlr (by decide +kernel) c689tll_closed c689tlr_closed
theorem c689trl_closed : every (GhostNGram.checkLocal c689M c689S 1) c689trl.values = true := by
  decide +kernel
theorem c689trr_closed : every (GhostNGram.checkLocal c689M c689S 1) c689trr.values = true := by
  decide +kernel
theorem c689tr_closed : every (GhostNGram.checkLocal c689M c689S 1) c689tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15) c689trl c689trr (by decide +kernel) c689trl_closed c689trr_closed
theorem c689t_closed : every (GhostNGram.checkLocal c689M c689S 1) c689t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c689tl c689tr (by decide +kernel) c689tl_closed c689tr_closed
noncomputable def c689 : VerifiedNonhalting4 := ⟨c689M,
  GhostNGram.check_neverHalts c689M c689S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c689t_closed)⟩
noncomputable def c690M : Machine 4 := unpackMachine4 12630245457
noncomputable def c690t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfcf0c3cccf3c3bff23038033fcc80f1f0c8c3100c003c3cc7cf2
noncomputable def c690S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c690t⟩
theorem c690t_closed : every (GhostNGram.checkLocal c690M c690S 1) c690t.values = true := by
  decide +kernel
noncomputable def c690 : VerifiedNonhalting4 := ⟨c690M,
  GhostNGram.check_neverHalts c690M c690S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c690t_closed)⟩
noncomputable def c691M : Machine 4 := unpackMachine4 12694245457
noncomputable def c691tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf2f0cbf3203c8f3100c003c30c40f1
noncomputable def c691tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f3c30f333c033ffc8c0e3c383f3
noncomputable def c691t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c691tl c691tr
noncomputable def c691S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c691t⟩
theorem c691tl_closed : every (GhostNGram.checkLocal c691M c691S 1) c691tl.values = true := by
  decide +kernel
theorem c691tr_closed : every (GhostNGram.checkLocal c691M c691S 1) c691tr.values = true := by
  decide +kernel
theorem c691t_closed : every (GhostNGram.checkLocal c691M c691S 1) c691t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c691tl c691tr (by decide +kernel) c691tl_closed c691tr_closed
noncomputable def c691 : VerifiedNonhalting4 := ⟨c691M,
  GhostNGram.check_neverHalts c691M c691S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c691t_closed)⟩
noncomputable def c692M : Machine 4 := unpackMachine4 15382309457
noncomputable def c692t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33ffc3230380f100c003c30c7c0d
noncomputable def c692S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c692t⟩
theorem c692t_closed : every (GhostNGram.checkLocal c692M c692S 1) c692t.values = true := by
  decide +kernel
noncomputable def c692 : VerifiedNonhalting4 := ⟨c692M,
  GhostNGram.check_neverHalts c692M c692S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c692t_closed)⟩
noncomputable def c693M : Machine 4 := unpackMachine4 15382389457
noncomputable def c693tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c7f3c30c7c31f0f033c00c003c30f0f3c
noncomputable def c693tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cff333bcce33fcc0ef3c7c3df0cbc0e
noncomputable def c693t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3313) c693tl c693tr
noncomputable def c693S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c693t⟩
theorem c693tl_closed : every (GhostNGram.checkLocal c693M c693S 1) c693tl.values = true := by
  decide +kernel
theorem c693tr_closed : every (GhostNGram.checkLocal c693M c693S 1) c693tr.values = true := by
  decide +kernel
theorem c693t_closed : every (GhostNGram.checkLocal c693M c693S 1) c693t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3313) c693tl c693tr (by decide +kernel) c693tl_closed c693tr_closed
noncomputable def c693 : VerifiedNonhalting4 := ⟨c693M,
  GhostNGram.check_neverHalts c693M c693S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c693t_closed)⟩
noncomputable def c694M : Machine 4 := unpackMachine4 18454245457
noncomputable def c694t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33ffcfff00cc0ef03bc3f03c4c31f0c4c3c00c003cf0f3c32
noncomputable def c694S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c694t⟩
theorem c694t_closed : every (GhostNGram.checkLocal c694M c694S 1) c694t.values = true := by
  decide +kernel
noncomputable def c694 : VerifiedNonhalting4 := ⟨c694M,
  GhostNGram.check_neverHalts c694M c694S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c694t_closed)⟩
noncomputable def c695M : Machine 4 := unpackMachine4 19094245457
noncomputable def c695tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c7f3c30c7c31f0f033c00c003c30f0f3c
noncomputable def c695tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3ffc33f0fccfff038ccef3c7c32303bcce
noncomputable def c695t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3313) c695tl c695tr
noncomputable def c695S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c695t⟩
theorem c695tl_closed : every (GhostNGram.checkLocal c695M c695S 1) c695tl.values = true := by
  decide +kernel
theorem c695tr_closed : every (GhostNGram.checkLocal c695M c695S 1) c695tr.values = true := by
  decide +kernel
theorem c695t_closed : every (GhostNGram.checkLocal c695M c695S 1) c695t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3313) c695tl c695tr (by decide +kernel) c695tl_closed c695tr_closed
noncomputable def c695 : VerifiedNonhalting4 := ⟨c695M,
  GhostNGram.check_neverHalts c695M c695S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c695t_closed)⟩
noncomputable def c696M : Machine 4 := unpackMachine4 20502269457
noncomputable def c696t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc0e33fc00e3337c32c038c3103c403c00c0c300ff00cd
noncomputable def c696S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c696t⟩
theorem c696t_closed : every (GhostNGram.checkLocal c696M c696S 1) c696t.values = true := by
  decide +kernel
noncomputable def c696 : VerifiedNonhalting4 := ⟨c696M,
  GhostNGram.check_neverHalts c696M c696S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c696t_closed)⟩
noncomputable def c697M : Machine 4 := unpackMachine4 20502277457
noncomputable def c697tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf003c30f3c3c0fc0ff000c0cf0f3c3ff0
noncomputable def c697tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc40f133c7cf1fff0c31fcf03fc3ff3c31
noncomputable def c697tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3900) c697tll c697tlr
noncomputable def c697trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x333bc32303bc0e0f34fcdffc4ccdf337fcd
noncomputable def c697trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33ff33ffcff0ffc0ff3f3bfcec0ff0ff
noncomputable def c697tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15566) c697trl c697trr
noncomputable def c697t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c697tl c697tr
noncomputable def c697S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c697t⟩
theorem c697tll_closed : every (GhostNGram.checkLocal c697M c697S 1) c697tll.values = true := by
  decide +kernel
theorem c697tlr_closed : every (GhostNGram.checkLocal c697M c697S 1) c697tlr.values = true := by
  decide +kernel
theorem c697tl_closed : every (GhostNGram.checkLocal c697M c697S 1) c697tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3900) c697tll c697tlr (by decide +kernel) c697tll_closed c697tlr_closed
theorem c697trl_closed : every (GhostNGram.checkLocal c697M c697S 1) c697trl.values = true := by
  decide +kernel
theorem c697trr_closed : every (GhostNGram.checkLocal c697M c697S 1) c697trr.values = true := by
  decide +kernel
theorem c697tr_closed : every (GhostNGram.checkLocal c697M c697S 1) c697tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15566) c697trl c697trr (by decide +kernel) c697trl_closed c697trr_closed
theorem c697t_closed : every (GhostNGram.checkLocal c697M c697S 1) c697t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c697tl c697tr (by decide +kernel) c697tl_closed c697tr_closed
noncomputable def c697 : VerifiedNonhalting4 := ⟨c697M,
  GhostNGram.check_neverHalts c697M c697S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c697t_closed)⟩
noncomputable def c698M : Machine 4 := unpackMachine4 20502309457
noncomputable def c698tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f340f13334c3100c003c0ff0f31
noncomputable def c698tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffcf0e33fcc0efccbcf2ffc830e
noncomputable def c698t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c698tl c698tr
noncomputable def c698S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c698t⟩
theorem c698tl_closed : every (GhostNGram.checkLocal c698M c698S 1) c698tl.values = true := by
  decide +kernel
theorem c698tr_closed : every (GhostNGram.checkLocal c698M c698S 1) c698tr.values = true := by
  decide +kernel
theorem c698t_closed : every (GhostNGram.checkLocal c698M c698S 1) c698t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c698tl c698tr (by decide +kernel) c698tl_closed c698tr_closed
noncomputable def c698 : VerifiedNonhalting4 := ⟨c698M,
  GhostNGram.check_neverHalts c698M c698S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c698t_closed)⟩
noncomputable def c699M : Machine 4 := unpackMachine4 20502317457
noncomputable def c699tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3fc3ff0cfcfcf00fcf3f3c3c0cf003c00c00f030f0f3c
noncomputable def c699tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c0d3c37ff10fc4ff130340f133c4f3130c7c31fcc7cf1
noncomputable def c699tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c699tll c699tlr
noncomputable def c699trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f0e333bc0effc8c0e3c3bc32fcc8fcd3337ccdff37cf2
noncomputable def c699trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fffffffcfccfff3ffc3f0cfc03f3f3bfce30fcf3f
noncomputable def c699tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15566) c699trl c699trr
noncomputable def c699t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16141) c699tl c699tr
noncomputable def c699S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c699t⟩
theorem c699tll_closed : every (GhostNGram.checkLocal c699M c699S 1) c699tll.values = true := by
  decide +kernel
theorem c699tlr_closed : every (GhostNGram.checkLocal c699M c699S 1) c699tlr.values = true := by
  decide +kernel
theorem c699tl_closed : every (GhostNGram.checkLocal c699M c699S 1) c699tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c699tll c699tlr (by decide +kernel) c699tll_closed c699tlr_closed
theorem c699trl_closed : every (GhostNGram.checkLocal c699M c699S 1) c699trl.values = true := by
  decide +kernel
theorem c699trr_closed : every (GhostNGram.checkLocal c699M c699S 1) c699trr.values = true := by
  decide +kernel
theorem c699tr_closed : every (GhostNGram.checkLocal c699M c699S 1) c699tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15566) c699trl c699trr (by decide +kernel) c699trl_closed c699trr_closed
theorem c699t_closed : every (GhostNGram.checkLocal c699M c699S 1) c699t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16141) c699tl c699tr (by decide +kernel) c699tl_closed c699tr_closed
noncomputable def c699 : VerifiedNonhalting4 := ⟨c699M,
  GhostNGram.check_neverHalts c699M c699S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c699t_closed)⟩
noncomputable def c700M : Machine 4 := unpackMachine4 20502389457
noncomputable def c700tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xffd3cc40f133f43fc00c033000f0c31
noncomputable def c700tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffc3ce33fcc0efccbcf2ffc8f0e
noncomputable def c700t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c700tl c700tr
noncomputable def c700S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c700t⟩
theorem c700tl_closed : every (GhostNGram.checkLocal c700M c700S 1) c700tl.values = true := by
  decide +kernel
theorem c700tr_closed : every (GhostNGram.checkLocal c700M c700S 1) c700tr.values = true := by
  decide +kernel
theorem c700t_closed : every (GhostNGram.checkLocal c700M c700S 1) c700t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c700tl c700tr (by decide +kernel) c700tl_closed c700tr_closed
noncomputable def c700 : VerifiedNonhalting4 := ⟨c700M,
  GhostNGram.check_neverHalts c700M c700S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c700t_closed)⟩
noncomputable def c701M : Machine 4 := unpackMachine4 20502397457
noncomputable def c701tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcf033c3cf0c3c00c03f000f3c3c
noncomputable def c701tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc4cf1f3c7c313ff3ffc30c40f1
noncomputable def c701tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1020) c701tll c701tlr
noncomputable def c701trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03bc323038ffdffc4cfdf3f7ffd
noncomputable def c701trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccfff338fceff3bcff
noncomputable def c701tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3278) c701trl c701trr
noncomputable def c701t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c701tl c701tr
noncomputable def c701S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c701t⟩
theorem c701tll_closed : every (GhostNGram.checkLocal c701M c701S 1) c701tll.values = true := by
  decide +kernel
theorem c701tlr_closed : every (GhostNGram.checkLocal c701M c701S 1) c701tlr.values = true := by
  decide +kernel
theorem c701tl_closed : every (GhostNGram.checkLocal c701M c701S 1) c701tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1020) c701tll c701tlr (by decide +kernel) c701tll_closed c701tlr_closed
theorem c701trl_closed : every (GhostNGram.checkLocal c701M c701S 1) c701trl.values = true := by
  decide +kernel
theorem c701trr_closed : every (GhostNGram.checkLocal c701M c701S 1) c701trr.values = true := by
  decide +kernel
theorem c701tr_closed : every (GhostNGram.checkLocal c701M c701S 1) c701tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3278) c701trl c701trr (by decide +kernel) c701trl_closed c701trr_closed
theorem c701t_closed : every (GhostNGram.checkLocal c701M c701S 1) c701t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c701tl c701tr (by decide +kernel) c701tl_closed c701tr_closed
noncomputable def c701 : VerifiedNonhalting4 := ⟨c701M,
  GhostNGram.check_neverHalts c701M c701S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c701t_closed)⟩
noncomputable def c702M : Machine 4 := unpackMachine4 23062245457
noncomputable def c702t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfff0f38cff303bcf2ffc8f0ef0c8f3103c403c00c033030c7f32
noncomputable def c702S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c702t⟩
theorem c702t_closed : every (GhostNGram.checkLocal c702M c702S 1) c702t.values = true := by
  decide +kernel
noncomputable def c702 : VerifiedNonhalting4 := ⟨c702M,
  GhostNGram.check_neverHalts c702M c702S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c702t_closed)⟩
noncomputable def c703M : Machine 4 := unpackMachine4 24534245457
noncomputable def c703tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf203c7c32fcc8c3100c033000f0f31
noncomputable def c703tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffccff0ffc3ce3038f0e03383c3
noncomputable def c703t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c703tl c703tr
noncomputable def c703S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c703t⟩
theorem c703tl_closed : every (GhostNGram.checkLocal c703M c703S 1) c703tl.values = true := by
  decide +kernel
theorem c703tr_closed : every (GhostNGram.checkLocal c703M c703S 1) c703tr.values = true := by
  decide +kernel
theorem c703t_closed : every (GhostNGram.checkLocal c703M c703S 1) c703t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c703tl c703tr (by decide +kernel) c703tl_closed c703tr_closed
noncomputable def c703 : VerifiedNonhalting4 := ⟨c703M,
  GhostNGram.check_neverHalts c703M c703S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c703t_closed)⟩
noncomputable def c704M : Machine 4 := unpackMachine4 24726245457
noncomputable def c704t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ffccff0ffcf0effc8c0e0f0ff3203c7c3230c40300cc003c3cc7cf2
noncomputable def c704S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c704t⟩
theorem c704t_closed : every (GhostNGram.checkLocal c704M c704S 1) c704t.values = true := by
  decide +kernel
noncomputable def c704 : VerifiedNonhalting4 := ⟨c704M,
  GhostNGram.check_neverHalts c704M c704S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c704t_closed)⟩
noncomputable def c705M : Machine 4 := unpackMachine4 24790245457
noncomputable def c705t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33fc3ff3fc8c0e0f0c0f1f0c8c3100c003c0cc4cf2
noncomputable def c705S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c705t⟩
theorem c705t_closed : every (GhostNGram.checkLocal c705M c705S 1) c705t.values = true := by
  decide +kernel
noncomputable def c705 : VerifiedNonhalting4 := ⟨c705M,
  GhostNGram.check_neverHalts c705M c705S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c705t_closed)⟩
noncomputable def c706M : Machine 4 := unpackMachine4 24854245457
noncomputable def c706tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfccbc320cc8f3100c003c30c40f1
noncomputable def c706tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffccff0ffc0c3ffc8c0e3c383c3
noncomputable def c706t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c706tl c706tr
noncomputable def c706S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c706t⟩
theorem c706tl_closed : every (GhostNGram.checkLocal c706M c706S 1) c706tl.values = true := by
  decide +kernel
theorem c706tr_closed : every (GhostNGram.checkLocal c706M c706S 1) c706tr.values = true := by
  decide +kernel
theorem c706t_closed : every (GhostNGram.checkLocal c706M c706S 1) c706t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c706tl c706tr (by decide +kernel) c706tl_closed c706tr_closed
noncomputable def c706 : VerifiedNonhalting4 := ⟨c706M,
  GhostNGram.check_neverHalts c706M c706S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c706t_closed)⟩
noncomputable def c707M : Machine 4 := unpackMachine4 25366245457
noncomputable def c707tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3c43f103c4c31f0c4cf13cf3c3c0cf003c00c03f030f3f3c
noncomputable def c707tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fffffff3fc3f333fc3ff3f38ccef338c0effc7c32f03bfce
noncomputable def c707t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c707tl c707tr
noncomputable def c707S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c707t⟩
theorem c707tl_closed : every (GhostNGram.checkLocal c707M c707S 1) c707tl.values = true := by
  decide +kernel
theorem c707tr_closed : every (GhostNGram.checkLocal c707M c707S 1) c707tr.values = true := by
  decide +kernel
theorem c707t_closed : every (GhostNGram.checkLocal c707M c707S 1) c707t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c707tl c707tr (by decide +kernel) c707tl_closed c707tr_closed
noncomputable def c707 : VerifiedNonhalting4 := ⟨c707M,
  GhostNGram.check_neverHalts c707M c707S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c707t_closed)⟩
noncomputable def c708M : Machine 4 := unpackMachine4 25430245457
noncomputable def c708tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfc4ff133c7c3103c7cf1fcf033c3cf0c3c00c003cf0f0c31
noncomputable def c708tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfffffffcff0fcccff0fffcce3f3bc0ef0c8c0e333bfce
noncomputable def c708t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c708tl c708tr
noncomputable def c708S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c708t⟩
theorem c708tl_closed : every (GhostNGram.checkLocal c708M c708S 1) c708tl.values = true := by
  decide +kernel
theorem c708tr_closed : every (GhostNGram.checkLocal c708M c708S 1) c708tr.values = true := by
  decide +kernel
theorem c708t_closed : every (GhostNGram.checkLocal c708M c708S 1) c708t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c708tl c708tr (by decide +kernel) c708tl_closed c708tr_closed
noncomputable def c708 : VerifiedNonhalting4 := ⟨c708M,
  GhostNGram.check_neverHalts c708M c708S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c708t_closed)⟩
noncomputable def c709M : Machine 4 := unpackMachine4 25494245457
noncomputable def c709t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffcc0e0fcccff03c7c3200c003c30c43f2
noncomputable def c709S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c709t⟩
theorem c709t_closed : every (GhostNGram.checkLocal c709M c709S 1) c709t.values = true := by
  decide +kernel
noncomputable def c709 : VerifiedNonhalting4 := ⟨c709M,
  GhostNGram.check_neverHalts c709M c709S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c709t_closed)⟩
noncomputable def c710M : Machine 4 := unpackMachine4 403893477
noncomputable def c710t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcc0f0c33c38f02303b003033403c03c433000c0c303cc0c02
noncomputable def c710S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c710t⟩
theorem c710t_closed : every (GhostNGram.checkLocal c710M c710S 1) c710t.values = true := by
  decide +kernel
noncomputable def c710 : VerifiedNonhalting4 := ⟨c710M,
  GhostNGram.check_neverHalts c710M c710S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c710t_closed)⟩
noncomputable def c711M : Machine 4 := unpackMachine4 403909477
noncomputable def c711t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc30f303030cf0e3c08c0ec00cc0203c40cd3cc003030c033000f0302
noncomputable def c711S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c711t⟩
theorem c711t_closed : every (GhostNGram.checkLocal c711M c711S 1) c711t.values = true := by
  decide +kernel
noncomputable def c711 : VerifiedNonhalting4 := ⟨c711M,
  GhostNGram.check_neverHalts c711M c711S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c711t_closed)⟩
noncomputable def c712M : Machine 4 := unpackMachine4 403917477
noncomputable def c712t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcc0f0c3c00cc0e3c3830330080f10334f3000c0c3000f0f02
noncomputable def c712S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c712t⟩
theorem c712t_closed : every (GhostNGram.checkLocal c712M c712S 1) c712t.values = true := by
  decide +kernel
noncomputable def c712 : VerifiedNonhalting4 := ⟨c712M,
  GhostNGram.check_neverHalts c712M c712S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c712t_closed)⟩
noncomputable def c713M : Machine 4 := unpackMachine4 403997477
noncomputable def c713t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcf0f0c30f0f0033038f0ecc0cc0203c40fd3cc003030c033000f0f02
noncomputable def c713S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c713t⟩
theorem c713t_closed : every (GhostNGram.checkLocal c713M c713S 1) c713t.values = true := by
  decide +kernel
noncomputable def c713 : VerifiedNonhalting4 := ⟨c713M,
  GhostNGram.check_neverHalts c713M c713S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c713t_closed)⟩
noncomputable def c714M : Machine 4 := unpackMachine4 8275845477
noncomputable def c714t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f003300cc0200c003c03c4c0e
noncomputable def c714S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c714t⟩
theorem c714t_closed : every (GhostNGram.checkLocal c714M c714S 1) c714t.values = true := by
  decide +kernel
noncomputable def c714 : VerifiedNonhalting4 := ⟨c714M,
  GhostNGram.check_neverHalts c714M c714S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c714t_closed)⟩
noncomputable def c715M : Machine 4 := unpackMachine4 9555845477
noncomputable def c715t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf303b003300c0f100c003c00c4c02
noncomputable def c715S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c715t⟩
theorem c715t_closed : every (GhostNGram.checkLocal c715M c715S 1) c715t.values = true := by
  decide +kernel
noncomputable def c715 : VerifiedNonhalting4 := ⟨c715M,
  GhostNGram.check_neverHalts c715M c715S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c715t_closed)⟩
noncomputable def c716M : Machine 4 := unpackMachine4 10835845477
noncomputable def c716t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c003c00cc030008c0200c003c03c4c0e
noncomputable def c716S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c716t⟩
theorem c716t_closed : every (GhostNGram.checkLocal c716M c716S 1) c716t.values = true := by
  decide +kernel
noncomputable def c716 : VerifiedNonhalting4 := ⟨c716M,
  GhostNGram.check_neverHalts c716M c716S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c716t_closed)⟩
noncomputable def c717M : Machine 4 := unpackMachine4 22355845477
noncomputable def c717t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff003300cc0200c003c03c4c0e
noncomputable def c717S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c717t⟩
theorem c717t_closed : every (GhostNGram.checkLocal c717M c717S 1) c717t.values = true := by
  decide +kernel
noncomputable def c717 : VerifiedNonhalting4 := ⟨c717M,
  GhostNGram.check_neverHalts c717M c717S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c717t_closed)⟩
noncomputable def c718M : Machine 4 := unpackMachine4 23635845477
noncomputable def c718t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f303b003300cc0200c003c03c40c2
noncomputable def c718S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c718t⟩
theorem c718t_closed : every (GhostNGram.checkLocal c718M c718S 1) c718t.values = true := by
  decide +kernel
noncomputable def c718 : VerifiedNonhalting4 := ⟨c718M,
  GhostNGram.check_neverHalts c718M c718S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c718t_closed)⟩
noncomputable def c719M : Machine 4 := unpackMachine4 723909477
noncomputable def c719tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30cd03c70f1033703c00c0c3000f0c3c
noncomputable def c719tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f3303b03303ccf02f008302cc0bf02
noncomputable def c719t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c719tl c719tr
noncomputable def c719S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c719t⟩
theorem c719tl_closed : every (GhostNGram.checkLocal c719M c719S 1) c719tl.values = true := by
  decide +kernel
theorem c719tr_closed : every (GhostNGram.checkLocal c719M c719S 1) c719tr.values = true := by
  decide +kernel
theorem c719t_closed : every (GhostNGram.checkLocal c719M c719S 1) c719t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c719tl c719tr (by decide +kernel) c719tl_closed c719tr_closed
noncomputable def c719 : VerifiedNonhalting4 := ⟨c719M,
  GhostNGram.check_neverHalts c719M c719S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c719t_closed)⟩
noncomputable def c720M : Machine 4 := unpackMachine4 723997477
noncomputable def c720tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3c4cfcf3f00f1c0f0c3c00c0c3000f3c3c
noncomputable def c720tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffcc3f3cfccff3303bc0ec3f4c02f00b033
noncomputable def c720t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c720tl c720tr
noncomputable def c720S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c720t⟩
theorem c720tl_closed : every (GhostNGram.checkLocal c720M c720S 1) c720tl.values = true := by
  decide +kernel
theorem c720tr_closed : every (GhostNGram.checkLocal c720M c720S 1) c720tr.values = true := by
  decide +kernel
theorem c720t_closed : every (GhostNGram.checkLocal c720M c720S 1) c720t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c720tl c720tr (by decide +kernel) c720tl_closed c720tr_closed
noncomputable def c720 : VerifiedNonhalting4 := ⟨c720M,
  GhostNGram.check_neverHalts c720M c720S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c720t_closed)⟩
noncomputable def c721M : Machine 4 := unpackMachine4 1043853477
noncomputable def c721t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30330f34c0230380fc00c0cf000f00f1
noncomputable def c721S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c721t⟩
theorem c721t_closed : every (GhostNGram.checkLocal c721M c721S 1) c721t.values = true := by
  decide +kernel
noncomputable def c721 : VerifiedNonhalting4 := ⟨c721M,
  GhostNGram.check_neverHalts c721M c721S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c721t_closed)⟩
noncomputable def c722M : Machine 4 := unpackMachine4 1043861477
noncomputable def c722t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0ec0cc0cd0f34c0200c40f100c0cf000f000d
noncomputable def c722S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c722t⟩
theorem c722t_closed : every (GhostNGram.checkLocal c722M c722S 1) c722t.values = true := by
  decide +kernel
noncomputable def c722 : VerifiedNonhalting4 := ⟨c722M,
  GhostNGram.check_neverHalts c722M c722S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c722t_closed)⟩
noncomputable def c723M : Machine 4 := unpackMachine4 1043869477
noncomputable def c723tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30080f10f34ff000c033033c003c
noncomputable def c723tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfcf333c3cc3ce3038f0e033b033
noncomputable def c723t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3842) c723tl c723tr
noncomputable def c723S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c723t⟩
theorem c723tl_closed : every (GhostNGram.checkLocal c723M c723S 1) c723tl.values = true := by
  decide +kernel
theorem c723tr_closed : every (GhostNGram.checkLocal c723M c723S 1) c723tr.values = true := by
  decide +kernel
theorem c723t_closed : every (GhostNGram.checkLocal c723M c723S 1) c723t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3842) c723tl c723tr (by decide +kernel) c723tl_closed c723tr_closed
noncomputable def c723 : VerifiedNonhalting4 := ⟨c723M,
  GhostNGram.check_neverHalts c723M c723S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c723t_closed)⟩
noncomputable def c724M : Machine 4 := unpackMachine4 1043893477
noncomputable def c724t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33f3cccf0f33c38f02303b0330f3403c03c4cf000c03303fc0c02
noncomputable def c724S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c724t⟩
theorem c724t_closed : every (GhostNGram.checkLocal c724M c724S 1) c724t.values = true := by
  decide +kernel
noncomputable def c724 : VerifiedNonhalting4 := ⟨c724M,
  GhostNGram.check_neverHalts c724M c724S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c724t_closed)⟩
noncomputable def c725M : Machine 4 := unpackMachine4 1043933477
noncomputable def c725tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3f3c3c33f003c00c0cf0f3c0c3c
noncomputable def c725tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0ccc0ef038c020ff4ffdfff7c02
noncomputable def c725t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c725tl c725tr
noncomputable def c725S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c725t⟩
theorem c725tl_closed : every (GhostNGram.checkLocal c725M c725S 1) c725tl.values = true := by
  decide +kernel
theorem c725tr_closed : every (GhostNGram.checkLocal c725M c725S 1) c725tr.values = true := by
  decide +kernel
theorem c725t_closed : every (GhostNGram.checkLocal c725M c725S 1) c725t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c725tl c725tr (by decide +kernel) c725tl_closed c725tr_closed
noncomputable def c725 : VerifiedNonhalting4 := ⟨c725M,
  GhostNGram.check_neverHalts c725M c725S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c725t_closed)⟩
noncomputable def c726M : Machine 4 := unpackMachine4 1043941477
noncomputable def c726t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0cfc02303bffd0ff4ffd3008cfd03c7c3d00f003033c3cf0f0c7cfd
noncomputable def c726S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c726t⟩
theorem c726t_closed : every (GhostNGram.checkLocal c726M c726S 1) c726t.values = true := by
  decide +kernel
noncomputable def c726 : VerifiedNonhalting4 := ⟨c726M,
  GhostNGram.check_neverHalts c726M c726S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c726t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part171
