import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part175
noncomputable def c3828M : Machine 4 := unpackMachine4 19043349597
noncomputable def c3828tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fe33f7cfd30fbcfc00c3c3033f00f1
noncomputable def c3828tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccfffffbc33f0ffcff
noncomputable def c3828t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4094) c3828tl c3828tr
noncomputable def c3828S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3828t⟩
theorem c3828tl_closed : every (GhostNGram.checkLocal c3828M c3828S 1) c3828tl.values = true := by
  decide +kernel
theorem c3828tr_closed : every (GhostNGram.checkLocal c3828M c3828S 1) c3828tr.values = true := by
  decide +kernel
theorem c3828t_closed : every (GhostNGram.checkLocal c3828M c3828S 1) c3828t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4094) c3828tl c3828tr (by decide +kernel) c3828tl_closed c3828tr_closed
noncomputable def c3828 : VerifiedNonhalting4 := ⟨c3828M,
  GhostNGram.check_neverHalts c3828M c3828S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3828t_closed)⟩
noncomputable def c3829M : Machine 4 := unpackMachine4 19107349597
noncomputable def c3829tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f8cfdf3f4c3e33f3cfc00c3c30f0f00f1
noncomputable def c3829tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffcff0ffcffff0cfc3f0ff8ffefff8cff
noncomputable def c3829t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15614) c3829tl c3829tr
noncomputable def c3829S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3829t⟩
theorem c3829tl_closed : every (GhostNGram.checkLocal c3829M c3829S 1) c3829tl.values = true := by
  decide +kernel
theorem c3829tr_closed : every (GhostNGram.checkLocal c3829M c3829S 1) c3829tr.values = true := by
  decide +kernel
theorem c3829t_closed : every (GhostNGram.checkLocal c3829M c3829S 1) c3829t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15614) c3829tl c3829tr (by decide +kernel) c3829tl_closed c3829tr_closed
noncomputable def c3829 : VerifiedNonhalting4 := ⟨c3829M,
  GhostNGram.check_neverHalts c3829M c3829S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3829t_closed)⟩
noncomputable def c3830M : Machine 4 := unpackMachine4 19171349597
noncomputable def c3830tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fe33f7cfd30fbcfc00c3c3033f00f1
noncomputable def c3830tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccfffffbc33f0ffcff
noncomputable def c3830t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4094) c3830tl c3830tr
noncomputable def c3830S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3830t⟩
theorem c3830tl_closed : every (GhostNGram.checkLocal c3830M c3830S 1) c3830tl.values = true := by
  decide +kernel
theorem c3830tr_closed : every (GhostNGram.checkLocal c3830M c3830S 1) c3830tr.values = true := by
  decide +kernel
theorem c3830t_closed : every (GhostNGram.checkLocal c3830M c3830S 1) c3830t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4094) c3830tl c3830tr (by decide +kernel) c3830tl_closed c3830tr_closed
noncomputable def c3830 : VerifiedNonhalting4 := ⟨c3830M,
  GhostNGram.check_neverHalts c3830M c3830S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3830t_closed)⟩
noncomputable def c3831M : Machine 4 := unpackMachine4 20579349597
noncomputable def c3831tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfff3cfc0ff0ffcf0f00fc00c3c300fc0cfc
noncomputable def c3831tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ffc3c333fc3ff33f83fe0fc4cfd30f8ffe
noncomputable def c3831t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c3831tl c3831tr
noncomputable def c3831S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3831t⟩
theorem c3831tl_closed : every (GhostNGram.checkLocal c3831M c3831S 1) c3831tl.values = true := by
  decide +kernel
theorem c3831tr_closed : every (GhostNGram.checkLocal c3831M c3831S 1) c3831tr.values = true := by
  decide +kernel
theorem c3831t_closed : every (GhostNGram.checkLocal c3831M c3831S 1) c3831t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c3831tl c3831tr (by decide +kernel) c3831tl_closed c3831tr_closed
noncomputable def c3831 : VerifiedNonhalting4 := ⟨c3831M,
  GhostNGram.check_neverHalts c3831M c3831S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3831t_closed)⟩
noncomputable def c3832M : Machine 4 := unpackMachine4 20707349597
noncomputable def c3832tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffc03c7cfc0ff0ffc30f3c3c00c3c300fc0cfc
noncomputable def c3832tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ff3ffc3c303fccff33f83fe33f4c3e03f8ffe
noncomputable def c3832t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c3832tl c3832tr
noncomputable def c3832S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3832t⟩
theorem c3832tl_closed : every (GhostNGram.checkLocal c3832M c3832S 1) c3832tl.values = true := by
  decide +kernel
theorem c3832tr_closed : every (GhostNGram.checkLocal c3832M c3832S 1) c3832tr.values = true := by
  decide +kernel
theorem c3832t_closed : every (GhostNGram.checkLocal c3832M c3832S 1) c3832t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c3832tl c3832tr (by decide +kernel) c3832tl_closed c3832tr_closed
noncomputable def c3832 : VerifiedNonhalting4 := ⟨c3832M,
  GhostNGram.check_neverHalts c3832M c3832S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3832t_closed)⟩
noncomputable def c3833M : Machine 4 := unpackMachine4 20771349597
noncomputable def c3833tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c43fc3ff3ffcf0f0cfc00c3c300fc3cfc
noncomputable def c3833tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ffc0ff33fc3ff0ff8ffe33f4c3e33f83c3
noncomputable def c3833t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c3833tl c3833tr
noncomputable def c3833S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3833t⟩
theorem c3833tl_closed : every (GhostNGram.checkLocal c3833M c3833S 1) c3833tl.values = true := by
  decide +kernel
theorem c3833tr_closed : every (GhostNGram.checkLocal c3833M c3833S 1) c3833tr.values = true := by
  decide +kernel
theorem c3833t_closed : every (GhostNGram.checkLocal c3833M c3833S 1) c3833t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c3833tl c3833tr (by decide +kernel) c3833tl_closed c3833tr_closed
noncomputable def c3833 : VerifiedNonhalting4 := ⟨c3833M,
  GhostNGram.check_neverHalts c3833M c3833S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3833t_closed)⟩
noncomputable def c3834M : Machine 4 := unpackMachine4 20899349597
noncomputable def c3834tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3fc3ff0cfcf0f3f3cf3f3cf00fc033000c3c30fcc3ff0
noncomputable def c3834tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ff3ffc3c30ff8ffe33fcc3e3cf8cfd03c43f13ff4cfe
noncomputable def c3834t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c3834tl c3834tr
noncomputable def c3834S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3834t⟩
theorem c3834tl_closed : every (GhostNGram.checkLocal c3834M c3834S 1) c3834tl.values = true := by
  decide +kernel
theorem c3834tr_closed : every (GhostNGram.checkLocal c3834M c3834S 1) c3834tr.values = true := by
  decide +kernel
theorem c3834t_closed : every (GhostNGram.checkLocal c3834M c3834S 1) c3834t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c3834tl c3834tr (by decide +kernel) c3834tl_closed c3834tr_closed
noncomputable def c3834 : VerifiedNonhalting4 := ⟨c3834M,
  GhostNGram.check_neverHalts c3834M c3834S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3834t_closed)⟩
noncomputable def c3835M : Machine 4 := unpackMachine4 21091349597
noncomputable def c3835tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfff00f10ff0cfcf3f0ffcf0f03f0ffc3f3000c3c30f3c3f3c
noncomputable def c3835tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ff3ffc3c3000c30333fccfe0ff8c3e33f4ffd3cf8ffe
noncomputable def c3835t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c3835tl c3835tr
noncomputable def c3835S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3835t⟩
theorem c3835tl_closed : every (GhostNGram.checkLocal c3835M c3835S 1) c3835tl.values = true := by
  decide +kernel
theorem c3835tr_closed : every (GhostNGram.checkLocal c3835M c3835S 1) c3835tr.values = true := by
  decide +kernel
theorem c3835t_closed : every (GhostNGram.checkLocal c3835M c3835S 1) c3835t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c3835tl c3835tr (by decide +kernel) c3835tl_closed c3835tr_closed
noncomputable def c3835 : VerifiedNonhalting4 := ⟨c3835M,
  GhostNGram.check_neverHalts c3835M c3835S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3835t_closed)⟩
noncomputable def c3836M : Machine 4 := unpackMachine4 21219349597
noncomputable def c3836tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c43fc3ff3ffcf0f0cfc00c3c300fc3cfc
noncomputable def c3836tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfff0fcccff0ffc3fe33f4c3e33f8ffe
noncomputable def c3836t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c3836tl c3836tr
noncomputable def c3836S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3836t⟩
theorem c3836tl_closed : every (GhostNGram.checkLocal c3836M c3836S 1) c3836tl.values = true := by
  decide +kernel
theorem c3836tr_closed : every (GhostNGram.checkLocal c3836M c3836S 1) c3836tr.values = true := by
  decide +kernel
theorem c3836t_closed : every (GhostNGram.checkLocal c3836M c3836S 1) c3836t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c3836tl c3836tr (by decide +kernel) c3836tl_closed c3836tr_closed
noncomputable def c3836 : VerifiedNonhalting4 := ⟨c3836M,
  GhostNGram.check_neverHalts c3836M c3836S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3836t_closed)⟩
noncomputable def c3837M : Machine 4 := unpackMachine4 21283349597
noncomputable def c3837tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c43fc3ff3ffcf0f0cfc00c3c300fc3cfc
noncomputable def c3837tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ffc3f333fc3ff33f83fe33f4ffd30f8ffe
noncomputable def c3837t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c3837tl c3837tr
noncomputable def c3837S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3837t⟩
theorem c3837tl_closed : every (GhostNGram.checkLocal c3837M c3837S 1) c3837tl.values = true := by
  decide +kernel
theorem c3837tr_closed : every (GhostNGram.checkLocal c3837M c3837S 1) c3837tr.values = true := by
  decide +kernel
theorem c3837t_closed : every (GhostNGram.checkLocal c3837M c3837S 1) c3837t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c3837tl c3837tr (by decide +kernel) c3837tl_closed c3837tr_closed
noncomputable def c3837 : VerifiedNonhalting4 := ⟨c3837M,
  GhostNGram.check_neverHalts c3837M c3837S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3837t_closed)⟩
noncomputable def c3838M : Machine 4 := unpackMachine4 21347349597
noncomputable def c3838tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c43fc3ff3ffcf0f0cfc00c3c300fc3cfc
noncomputable def c3838tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfff0fcccff0ffc3fe33f4c3e33f8ffe
noncomputable def c3838t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c3838tl c3838tr
noncomputable def c3838S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3838t⟩
theorem c3838tl_closed : every (GhostNGram.checkLocal c3838M c3838S 1) c3838tl.values = true := by
  decide +kernel
theorem c3838tr_closed : every (GhostNGram.checkLocal c3838M c3838S 1) c3838tr.values = true := by
  decide +kernel
theorem c3838t_closed : every (GhostNGram.checkLocal c3838M c3838S 1) c3838t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c3838tl c3838tr (by decide +kernel) c3838tl_closed c3838tr_closed
noncomputable def c3838 : VerifiedNonhalting4 := ⟨c3838M,
  GhostNGram.check_neverHalts c3838M c3838S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3838t_closed)⟩
noncomputable def c3839M : Machine 4 := unpackMachine4 21411349597
noncomputable def c3839tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c43fc3ff3ffcf0f0cfc00c3c300fc3cfc
noncomputable def c3839tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfff0fcccff0ffc3fe33f4c3e33f8ffe
noncomputable def c3839t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c3839tl c3839tr
noncomputable def c3839S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3839t⟩
theorem c3839tl_closed : every (GhostNGram.checkLocal c3839M c3839S 1) c3839tl.values = true := by
  decide +kernel
theorem c3839tr_closed : every (GhostNGram.checkLocal c3839M c3839S 1) c3839tr.values = true := by
  decide +kernel
theorem c3839t_closed : every (GhostNGram.checkLocal c3839M c3839S 1) c3839t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c3839tl c3839tr (by decide +kernel) c3839tl_closed c3839tr_closed
noncomputable def c3839 : VerifiedNonhalting4 := ⟨c3839M,
  GhostNGram.check_neverHalts c3839M c3839S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3839t_closed)⟩
noncomputable def c3840M : Machine 4 := unpackMachine4 21539349597
noncomputable def c3840tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c43fc3ff3ffcf0f0cfc00c3c300fc3cfc
noncomputable def c3840tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfff0fcccff0ffc3fe33f4c3e33f8ffe
noncomputable def c3840t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c3840tl c3840tr
noncomputable def c3840S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3840t⟩
theorem c3840tl_closed : every (GhostNGram.checkLocal c3840M c3840S 1) c3840tl.values = true := by
  decide +kernel
theorem c3840tr_closed : every (GhostNGram.checkLocal c3840M c3840S 1) c3840tr.values = true := by
  decide +kernel
theorem c3840t_closed : every (GhostNGram.checkLocal c3840M c3840S 1) c3840t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c3840tl c3840tr (by decide +kernel) c3840tl_closed c3840tr_closed
noncomputable def c3840 : VerifiedNonhalting4 := ⟨c3840M,
  GhostNGram.check_neverHalts c3840M c3840S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3840t_closed)⟩
noncomputable def c3841M : Machine 4 := unpackMachine4 21603349597
noncomputable def c3841tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c43fc3ff3ffcf0f0cfc00c3c300fc3cfc
noncomputable def c3841tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfff0fcccff0ffc3fe33f4c3e33f8ffe
noncomputable def c3841t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c3841tl c3841tr
noncomputable def c3841S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3841t⟩
theorem c3841tl_closed : every (GhostNGram.checkLocal c3841M c3841S 1) c3841tl.values = true := by
  decide +kernel
theorem c3841tr_closed : every (GhostNGram.checkLocal c3841M c3841S 1) c3841tr.values = true := by
  decide +kernel
theorem c3841t_closed : every (GhostNGram.checkLocal c3841M c3841S 1) c3841t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c3841tl c3841tr (by decide +kernel) c3841tl_closed c3841tr_closed
noncomputable def c3841 : VerifiedNonhalting4 := ⟨c3841M,
  GhostNGram.check_neverHalts c3841M c3841S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3841t_closed)⟩
noncomputable def c3842M : Machine 4 := unpackMachine4 21731349597
noncomputable def c3842tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c43fc3ff3ffcf0f0cfc00c3c300fc3cfc
noncomputable def c3842tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfff0fcccff0ffc3fe33f4c3e33f8ffe
noncomputable def c3842t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c3842tl c3842tr
noncomputable def c3842S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3842t⟩
theorem c3842tl_closed : every (GhostNGram.checkLocal c3842M c3842S 1) c3842tl.values = true := by
  decide +kernel
theorem c3842tr_closed : every (GhostNGram.checkLocal c3842M c3842S 1) c3842tr.values = true := by
  decide +kernel
theorem c3842t_closed : every (GhostNGram.checkLocal c3842M c3842S 1) c3842t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c3842tl c3842tr (by decide +kernel) c3842tl_closed c3842tr_closed
noncomputable def c3842 : VerifiedNonhalting4 := ⟨c3842M,
  GhostNGram.check_neverHalts c3842M c3842S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3842t_closed)⟩
noncomputable def c3843M : Machine 4 := unpackMachine4 21796309597
noncomputable def c3843tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ffc03c7cfcfcf0cfc3ff3cf0ffc033000c3c30fcc3c3c
noncomputable def c3843tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xffcfff0ff8ffe33fcc3e3cf8ffd33f43fd0f08cfe
noncomputable def c3843t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c3843tl c3843tr
noncomputable def c3843S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3843t⟩
theorem c3843tl_closed : every (GhostNGram.checkLocal c3843M c3843S 1) c3843tl.values = true := by
  decide +kernel
theorem c3843tr_closed : every (GhostNGram.checkLocal c3843M c3843S 1) c3843tr.values = true := by
  decide +kernel
theorem c3843t_closed : every (GhostNGram.checkLocal c3843M c3843S 1) c3843t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c3843tl c3843tr (by decide +kernel) c3843tl_closed c3843tr_closed
noncomputable def c3843 : VerifiedNonhalting4 := ⟨c3843M,
  GhostNGram.check_neverHalts c3843M c3843S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3843t_closed)⟩
noncomputable def c3844M : Machine 4 := unpackMachine4 21797909597
noncomputable def c3844tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc4ffcfff00f1f0f0cfc00c3c300fc3cfc
noncomputable def c3844tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfff3ff8cff0ffccfe0ff43f230f83fe
noncomputable def c3844t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c3844tl c3844tr
noncomputable def c3844S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3844t⟩
theorem c3844tl_closed : every (GhostNGram.checkLocal c3844M c3844S 1) c3844tl.values = true := by
  decide +kernel
theorem c3844tr_closed : every (GhostNGram.checkLocal c3844M c3844S 1) c3844tr.values = true := by
  decide +kernel
theorem c3844t_closed : every (GhostNGram.checkLocal c3844M c3844S 1) c3844t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c3844tl c3844tr (by decide +kernel) c3844tl_closed c3844tr_closed
noncomputable def c3844 : VerifiedNonhalting4 := ⟨c3844M,
  GhostNGram.check_neverHalts c3844M c3844S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3844t_closed)⟩
noncomputable def c3845M : Machine 4 := unpackMachine4 23076309597
noncomputable def c3845t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffcf3e0ff83c233f4ffd30f8ffcffc0cfcfcc0030f0c0330f3c00f1
noncomputable def c3845S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3845t⟩
theorem c3845t_closed : every (GhostNGram.checkLocal c3845M c3845S 1) c3845t.values = true := by
  decide +kernel
noncomputable def c3845 : VerifiedNonhalting4 := ⟨c3845M,
  GhostNGram.check_neverHalts c3845M c3845S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3845t_closed)⟩
noncomputable def c3846M : Machine 4 := unpackMachine4 23077909597
noncomputable def c3846tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf1f3f0ffcfff3c3c00c3c300fc0cfc
noncomputable def c3846tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfff3ff8cff0ffccfe33f43f230f83fe
noncomputable def c3846t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c3846tl c3846tr
noncomputable def c3846S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3846t⟩
theorem c3846tl_closed : every (GhostNGram.checkLocal c3846M c3846S 1) c3846tl.values = true := by
  decide +kernel
theorem c3846tr_closed : every (GhostNGram.checkLocal c3846M c3846S 1) c3846tr.values = true := by
  decide +kernel
theorem c3846t_closed : every (GhostNGram.checkLocal c3846M c3846S 1) c3846t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c3846tl c3846tr (by decide +kernel) c3846tl_closed c3846tr_closed
noncomputable def c3846 : VerifiedNonhalting4 := ⟨c3846M,
  GhostNGram.check_neverHalts c3846M c3846S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3846t_closed)⟩
noncomputable def c3847M : Machine 4 := unpackMachine4 24419349597
noncomputable def c3847t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0c3ff33f4c3e0ff83fc3ff00fc00c3c3033f00f1
noncomputable def c3847S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3847t⟩
theorem c3847t_closed : every (GhostNGram.checkLocal c3847M c3847S 1) c3847t.values = true := by
  decide +kernel
noncomputable def c3847 : VerifiedNonhalting4 := ⟨c3847M,
  GhostNGram.check_neverHalts c3847M c3847S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3847t_closed)⟩
noncomputable def c3848M : Machine 4 := unpackMachine4 24547349597
noncomputable def c3848t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xff0ffc3fe30f80fe0f0cffc03c4c3c00c3c3033f0cfd
noncomputable def c3848S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3848t⟩
theorem c3848t_closed : every (GhostNGram.checkLocal c3848M c3848S 1) c3848t.values = true := by
  decide +kernel
noncomputable def c3848 : VerifiedNonhalting4 := ⟨c3848M,
  GhostNGram.check_neverHalts c3848M c3848S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3848t_closed)⟩
noncomputable def c3849M : Machine 4 := unpackMachine4 24611349597
noncomputable def c3849t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff0ffcc3e0ff83c33ff00f100c3c3033f0cfd
noncomputable def c3849S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3849t⟩
theorem c3849t_closed : every (GhostNGram.checkLocal c3849M c3849S 1) c3849t.values = true := by
  decide +kernel
noncomputable def c3849 : VerifiedNonhalting4 := ⟨c3849M,
  GhostNGram.check_neverHalts c3849M c3849S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3849t_closed)⟩
noncomputable def c3850M : Machine 4 := unpackMachine4 24739349597
noncomputable def c3850t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffc3fe0f0cc3e33f4ffd3cf8ffcffc0cfcfcc0030f0c0330f3c00f1
noncomputable def c3850S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3850t⟩
theorem c3850t_closed : every (GhostNGram.checkLocal c3850M c3850S 1) c3850t.values = true := by
  decide +kernel
noncomputable def c3850 : VerifiedNonhalting4 := ⟨c3850M,
  GhostNGram.check_neverHalts c3850M c3850S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3850t_closed)⟩
noncomputable def c3851M : Machine 4 := unpackMachine4 24931349597
noncomputable def c3851tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c4cfc3ff3cf000c3c30fcc3ff0
noncomputable def c3851tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffc3030f0c3fe3ff4c3e3cf8003
noncomputable def c3851t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c3851tl c3851tr
noncomputable def c3851S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3851t⟩
theorem c3851tl_closed : every (GhostNGram.checkLocal c3851M c3851S 1) c3851tl.values = true := by
  decide +kernel
theorem c3851tr_closed : every (GhostNGram.checkLocal c3851M c3851S 1) c3851tr.values = true := by
  decide +kernel
theorem c3851t_closed : every (GhostNGram.checkLocal c3851M c3851S 1) c3851t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c3851tl c3851tr (by decide +kernel) c3851tl_closed c3851tr_closed
noncomputable def c3851 : VerifiedNonhalting4 := ⟨c3851M,
  GhostNGram.check_neverHalts c3851M c3851S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3851t_closed)⟩
noncomputable def c3852M : Machine 4 := unpackMachine4 25059349597
noncomputable def c3852t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffcc3e0ff83f33ff00f100c3c3033f0cfd
noncomputable def c3852S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3852t⟩
theorem c3852t_closed : every (GhostNGram.checkLocal c3852M c3852S 1) c3852t.values = true := by
  decide +kernel
noncomputable def c3852 : VerifiedNonhalting4 := ⟨c3852M,
  GhostNGram.check_neverHalts c3852M c3852S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3852t_closed)⟩
noncomputable def c3853M : Machine 4 := unpackMachine4 25123349597
noncomputable def c3853t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f30ffcffd30f83fe3ff00f100c3c3033f0cfd
noncomputable def c3853S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3853t⟩
theorem c3853t_closed : every (GhostNGram.checkLocal c3853M c3853S 1) c3853t.values = true := by
  decide +kernel
noncomputable def c3853 : VerifiedNonhalting4 := ⟨c3853M,
  GhostNGram.check_neverHalts c3853M c3853S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3853t_closed)⟩
noncomputable def c3854M : Machine 4 := unpackMachine4 25187349597
noncomputable def c3854tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c4ffcfff0cfc00c3c30f0f3cfc
noncomputable def c3854tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffccff0ffcffe30f8cfe0ff83f3
noncomputable def c3854t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c3854tl c3854tr
noncomputable def c3854S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3854t⟩
theorem c3854tl_closed : every (GhostNGram.checkLocal c3854M c3854S 1) c3854tl.values = true := by
  decide +kernel
theorem c3854tr_closed : every (GhostNGram.checkLocal c3854M c3854S 1) c3854tr.values = true := by
  decide +kernel
theorem c3854t_closed : every (GhostNGram.checkLocal c3854M c3854S 1) c3854t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c3854tl c3854tr (by decide +kernel) c3854tl_closed c3854tr_closed
noncomputable def c3854 : VerifiedNonhalting4 := ⟨c3854M,
  GhostNGram.check_neverHalts c3854M c3854S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3854t_closed)⟩
noncomputable def c3855M : Machine 4 := unpackMachine4 25251349597
noncomputable def c3855t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xffcfff0ff83f333fc0f133f4cfc00c3c303ff0c3e
noncomputable def c3855S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3855t⟩
theorem c3855t_closed : every (GhostNGram.checkLocal c3855M c3855S 1) c3855t.values = true := by
  decide +kernel
noncomputable def c3855 : VerifiedNonhalting4 := ⟨c3855M,
  GhostNGram.check_neverHalts c3855M c3855S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3855t_closed)⟩
noncomputable def c3856M : Machine 4 := unpackMachine4 25379349597
noncomputable def c3856tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf1f3f0ffcfff3c3c00c3c300fc0cfc
noncomputable def c3856tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfff0fcccff0ffc3fe33f4c3e33f8ffe
noncomputable def c3856t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c3856tl c3856tr
noncomputable def c3856S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3856t⟩
theorem c3856tl_closed : every (GhostNGram.checkLocal c3856M c3856S 1) c3856tl.values = true := by
  decide +kernel
theorem c3856tr_closed : every (GhostNGram.checkLocal c3856M c3856S 1) c3856tr.values = true := by
  decide +kernel
theorem c3856t_closed : every (GhostNGram.checkLocal c3856M c3856S 1) c3856t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c3856tl c3856tr (by decide +kernel) c3856tl_closed c3856tr_closed
noncomputable def c3856 : VerifiedNonhalting4 := ⟨c3856M,
  GhostNGram.check_neverHalts c3856M c3856S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3856t_closed)⟩
noncomputable def c3857M : Machine 4 := unpackMachine4 25443349597
noncomputable def c3857tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f13ff3ffc03c4cfc00c3c30f0f3cfc
noncomputable def c3857tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffccff0ffcffe30f8cfe0ff83f3
noncomputable def c3857t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c3857tl c3857tr
noncomputable def c3857S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3857t⟩
theorem c3857tl_closed : every (GhostNGram.checkLocal c3857M c3857S 1) c3857tl.values = true := by
  decide +kernel
theorem c3857tr_closed : every (GhostNGram.checkLocal c3857M c3857S 1) c3857tr.values = true := by
  decide +kernel
theorem c3857t_closed : every (GhostNGram.checkLocal c3857M c3857S 1) c3857t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c3857tl c3857tr (by decide +kernel) c3857tl_closed c3857tr_closed
noncomputable def c3857 : VerifiedNonhalting4 := ⟨c3857M,
  GhostNGram.check_neverHalts c3857M c3857S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3857t_closed)⟩
noncomputable def c3858M : Machine 4 := unpackMachine4 25571349597
noncomputable def c3858t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffcc3e0ff83f33ff00f100c3c3033f0cfd
noncomputable def c3858S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3858t⟩
theorem c3858t_closed : every (GhostNGram.checkLocal c3858M c3858S 1) c3858t.values = true := by
  decide +kernel
noncomputable def c3858 : VerifiedNonhalting4 := ⟨c3858M,
  GhostNGram.check_neverHalts c3858M c3858S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3858t_closed)⟩
noncomputable def c3859M : Machine 4 := unpackMachine4 1315357237
noncomputable def c3859t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ccfd30f80cc00c3c3000300f1
noncomputable def c3859S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3859t⟩
theorem c3859t_closed : every (GhostNGram.checkLocal c3859M c3859S 1) c3859t.values = true := by
  decide +kernel
noncomputable def c3859 : VerifiedNonhalting4 := ⟨c3859M,
  GhostNGram.check_neverHalts c3859M c3859S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3859t_closed)⟩
noncomputable def c3860M : Machine 4 := unpackMachine4 1443357257
noncomputable def c3860t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf33f4c3e030c0f100c3c30033003d
noncomputable def c3860S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3860t⟩
theorem c3860t_closed : every (GhostNGram.checkLocal c3860M c3860S 1) c3860t.values = true := by
  decide +kernel
noncomputable def c3860 : VerifiedNonhalting4 := ⟨c3860M,
  GhostNGram.check_neverHalts c3860M c3860S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3860t_closed)⟩
noncomputable def c3861M : Machine 4 := unpackMachine4 1571357257
noncomputable def c3861t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3cc3e030c00f03c403d00c3c300330cfd
noncomputable def c3861S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3861t⟩
theorem c3861t_closed : every (GhostNGram.checkLocal c3861M c3861S 1) c3861t.values = true := by
  decide +kernel
noncomputable def c3861 : VerifiedNonhalting4 := ⟨c3861M,
  GhostNGram.check_neverHalts c3861M c3861S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3861t_closed)⟩
noncomputable def c3862M : Machine 4 := unpackMachine4 1699357257
noncomputable def c3862tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf40cc0f300f1fcc3cf000c3c300cc3ff0
noncomputable def c3862tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf3cf80c30f0cffd03f4cfd0ff4c3e
noncomputable def c3862t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c3862tl c3862tr
noncomputable def c3862S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3862t⟩
theorem c3862tl_closed : every (GhostNGram.checkLocal c3862M c3862S 1) c3862tl.values = true := by
  decide +kernel
theorem c3862tr_closed : every (GhostNGram.checkLocal c3862M c3862S 1) c3862tr.values = true := by
  decide +kernel
theorem c3862t_closed : every (GhostNGram.checkLocal c3862M c3862S 1) c3862t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c3862tl c3862tr (by decide +kernel) c3862tl_closed c3862tr_closed
noncomputable def c3862 : VerifiedNonhalting4 := ⟨c3862M,
  GhostNGram.check_neverHalts c3862M c3862S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3862t_closed)⟩
noncomputable def c3863M : Machine 4 := unpackMachine4 1891357257
noncomputable def c3863tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf43cc03c403df3c3ff000c3c30fcc00cc
noncomputable def c3863tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3c303030c3c330f8f3e33f43fd3ff4003
noncomputable def c3863t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c3863tl c3863tr
noncomputable def c3863S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3863t⟩
theorem c3863tl_closed : every (GhostNGram.checkLocal c3863M c3863S 1) c3863tl.values = true := by
  decide +kernel
theorem c3863tr_closed : every (GhostNGram.checkLocal c3863M c3863S 1) c3863tr.values = true := by
  decide +kernel
theorem c3863t_closed : every (GhostNGram.checkLocal c3863M c3863S 1) c3863t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c3863tl c3863tr (by decide +kernel) c3863tl_closed c3863tr_closed
noncomputable def c3863 : VerifiedNonhalting4 := ⟨c3863M,
  GhostNGram.check_neverHalts c3863M c3863S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3863t_closed)⟩
noncomputable def c3864M : Machine 4 := unpackMachine4 2147357257
noncomputable def c3864t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf33f4c3e03cc0f100c3c30033003d
noncomputable def c3864S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3864t⟩
theorem c3864t_closed : every (GhostNGram.checkLocal c3864M c3864S 1) c3864t.values = true := by
  decide +kernel
noncomputable def c3864 : VerifiedNonhalting4 := ⟨c3864M,
  GhostNGram.check_neverHalts c3864M c3864S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3864t_closed)⟩
noncomputable def c3865M : Machine 4 := unpackMachine4 2211357257
noncomputable def c3865tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf70f133c7cf103330cc00c3030f0c00f1
noncomputable def c3865tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3c3cfcf3cfcf03cf0f3f3f4c3ef0f8c0f
noncomputable def c3865t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c3865tl c3865tr
noncomputable def c3865S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3865t⟩
theorem c3865tl_closed : every (GhostNGram.checkLocal c3865M c3865S 1) c3865tl.values = true := by
  decide +kernel
theorem c3865tr_closed : every (GhostNGram.checkLocal c3865M c3865S 1) c3865tr.values = true := by
  decide +kernel
theorem c3865t_closed : every (GhostNGram.checkLocal c3865M c3865S 1) c3865t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c3865tl c3865tr (by decide +kernel) c3865tl_closed c3865tr_closed
noncomputable def c3865 : VerifiedNonhalting4 := ⟨c3865M,
  GhostNGram.check_neverHalts c3865M c3865S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3865t_closed)⟩
noncomputable def c3866M : Machine 4 := unpackMachine4 2339357257
noncomputable def c3866tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3cf30f0cc0cf300ff0000c0f03000fc000cc
noncomputable def c3866tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf03f7c03d303f40ff10ff30ffcc003c4003d
noncomputable def c3866tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4044) c3866tll c3866tlr
noncomputable def c3866trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcffbcffd0c0f80ffd00ff4c3fdf0ff4cffd
noncomputable def c3866trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf3c3ff33ffccf3f3003ccf0f30cfcc0ff3
noncomputable def c3866tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16382) c3866trl c3866trr
noncomputable def c3866t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12541) c3866tl c3866tr
noncomputable def c3866S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c3866t⟩
theorem c3866tll_closed : every (GhostNGram.checkLocal c3866M c3866S 2) c3866tll.values = true := by
  decide +kernel
theorem c3866tlr_closed : every (GhostNGram.checkLocal c3866M c3866S 2) c3866tlr.values = true := by
  decide +kernel
theorem c3866tl_closed : every (GhostNGram.checkLocal c3866M c3866S 2) c3866tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4044) c3866tll c3866tlr (by decide +kernel) c3866tll_closed c3866tlr_closed
theorem c3866trl_closed : every (GhostNGram.checkLocal c3866M c3866S 2) c3866trl.values = true := by
  decide +kernel
theorem c3866trr_closed : every (GhostNGram.checkLocal c3866M c3866S 2) c3866trr.values = true := by
  decide +kernel
theorem c3866tr_closed : every (GhostNGram.checkLocal c3866M c3866S 2) c3866tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16382) c3866trl c3866trr (by decide +kernel) c3866trl_closed c3866trr_closed
theorem c3866t_closed : every (GhostNGram.checkLocal c3866M c3866S 2) c3866t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12541) c3866tl c3866tr (by decide +kernel) c3866tl_closed c3866tr_closed
noncomputable def c3866 : VerifiedNonhalting4 := ⟨c3866M,
  GhostNGram.check_neverHalts c3866M c3866S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3866t_closed)⟩
noncomputable def c3867M : Machine 4 := unpackMachine4 2531357257
noncomputable def c3867t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f30f3cc3e33f43fd03cc0f100f40cc00c3c300f300fd
noncomputable def c3867S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3867t⟩
theorem c3867t_closed : every (GhostNGram.checkLocal c3867M c3867S 1) c3867t.values = true := by
  decide +kernel
noncomputable def c3867 : VerifiedNonhalting4 := ⟨c3867M,
  GhostNGram.check_neverHalts c3867M c3867S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3867t_closed)⟩
noncomputable def c3868M : Machine 4 := unpackMachine4 1379357277
noncomputable def c3868t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c30f3ccfd00f8c3e03300f100c0c30f0c00fd
noncomputable def c3868S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3868t⟩
theorem c3868t_closed : every (GhostNGram.checkLocal c3868M c3868S 1) c3868t.values = true := by
  decide +kernel
noncomputable def c3868 : VerifiedNonhalting4 := ⟨c3868M,
  GhostNGram.check_neverHalts c3868M c3868S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3868t_closed)⟩
noncomputable def c3869M : Machine 4 := unpackMachine4 1443357277
noncomputable def c3869t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c30f3ccfd00f8c3e03300f100c0c30f0c00fd
noncomputable def c3869S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3869t⟩
theorem c3869t_closed : every (GhostNGram.checkLocal c3869M c3869S 1) c3869t.values = true := by
  decide +kernel
noncomputable def c3869 : VerifiedNonhalting4 := ⟨c3869M,
  GhostNGram.check_neverHalts c3869M c3869S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3869t_closed)⟩
noncomputable def c3870M : Machine 4 := unpackMachine4 1891357277
noncomputable def c3870tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3f430fd033303ff00033000f13fcc0fc300fcc0f030000c030300f0c033f0
noncomputable def c3870tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xfc300f3c0f030000c0c0300f0c0c3e0f0f8003e0f3f40ffd0c0f80f3e
noncomputable def c3870t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3325) c3870tl c3870tr
noncomputable def c3870S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 2 3 2 0xc0), c3870t⟩
theorem c3870tl_closed : every (GhostNGram.checkLocal c3870M c3870S 2) c3870tl.values = true := by
  decide +kernel
theorem c3870tr_closed : every (GhostNGram.checkLocal c3870M c3870S 2) c3870tr.values = true := by
  decide +kernel
theorem c3870t_closed : every (GhostNGram.checkLocal c3870M c3870S 2) c3870t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3325) c3870tl c3870tr (by decide +kernel) c3870tl_closed c3870tr_closed
noncomputable def c3870 : VerifiedNonhalting4 := ⟨c3870M,
  GhostNGram.check_neverHalts c3870M c3870S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3870t_closed)⟩
noncomputable def c3871M : Machine 4 := unpackMachine4 2019357277
noncomputable def c3871tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3f4cfd03c70f103f70cc3333c3000c0c300333ccc
noncomputable def c3871tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfcfff3fff30f3f3cf0fcf3f300fb03e30f8ff3
noncomputable def c3871t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c3871tl c3871tr
noncomputable def c3871S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3871t⟩
theorem c3871tl_closed : every (GhostNGram.checkLocal c3871M c3871S 1) c3871tl.values = true := by
  decide +kernel
theorem c3871tr_closed : every (GhostNGram.checkLocal c3871M c3871S 1) c3871tr.values = true := by
  decide +kernel
theorem c3871t_closed : every (GhostNGram.checkLocal c3871M c3871S 1) c3871t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c3871tl c3871tr (by decide +kernel) c3871tl_closed c3871tr_closed
noncomputable def c3871 : VerifiedNonhalting4 := ⟨c3871M,
  GhostNGram.check_neverHalts c3871M c3871S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3871t_closed)⟩
noncomputable def c3872M : Machine 4 := unpackMachine4 2083357277
noncomputable def c3872t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f30f3ccfd00f8c3e03300f100c0c30f0c00fd
noncomputable def c3872S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3872t⟩
theorem c3872t_closed : every (GhostNGram.checkLocal c3872M c3872S 1) c3872t.values = true := by
  decide +kernel
noncomputable def c3872 : VerifiedNonhalting4 := ⟨c3872M,
  GhostNGram.check_neverHalts c3872M c3872S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3872t_closed)⟩
noncomputable def c3873M : Machine 4 := unpackMachine4 2403357277
noncomputable def c3873tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x1388de963c001497a58f14c88de963c04e2000d8f00050de963c8b2237a58f0005000363c5322000d8f14c380001800000000060005380001808b0e00006022c8800363c
noncomputable def c3873tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x645837a5f167160de97c5000037a66a400025e99a9029837a5f140a6000379d6458000de7400000032818b2297a58f0138a5e963c000a000de76716000379d
noncomputable def c3873tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1428250596924) c3873tll c3873tlr
noncomputable def c3873trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x9806f8a60298f4be299916006f8a69c580000e380a6006f8a69c5801be298002800038e02980000e3a71625e97c5029897a5f1591625e97c5002697a5f15916000038e
noncomputable def c3873trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x4e2f4bd2cc0003d2f54f0014f4bd2cd4c8bd2f4b38b22f4bd2cd4c8806f4b38b2201bd2cc000006f5179c58f4be298009bd2f8a6001401bd2cc138806f4b3
noncomputable def c3873tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1723956656294) c3873trl c3873trr
noncomputable def c3873t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2564724677) c3873tl c3873tr
noncomputable def c3873S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x1e97806f4bd237a40018000), (unpackWindows 10 3 5 0x982718b22a646716322c029800280028000), c3873t⟩
theorem c3873tll_closed : every (GhostNGram.checkLocal c3873M c3873S 2) c3873tll.values = true := by
  decide +kernel
theorem c3873tlr_closed : every (GhostNGram.checkLocal c3873M c3873S 2) c3873tlr.values = true := by
  decide +kernel
theorem c3873tl_closed : every (GhostNGram.checkLocal c3873M c3873S 2) c3873tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1428250596924) c3873tll c3873tlr (by decide +kernel) c3873tll_closed c3873tlr_closed
theorem c3873trl_closed : every (GhostNGram.checkLocal c3873M c3873S 2) c3873trl.values = true := by
  decide +kernel
theorem c3873trr_closed : every (GhostNGram.checkLocal c3873M c3873S 2) c3873trr.values = true := by
  decide +kernel
theorem c3873tr_closed : every (GhostNGram.checkLocal c3873M c3873S 2) c3873tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1723956656294) c3873trl c3873trr (by decide +kernel) c3873trl_closed c3873trr_closed
theorem c3873t_closed : every (GhostNGram.checkLocal c3873M c3873S 2) c3873t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2564724677) c3873tl c3873tr (by decide +kernel) c3873tl_closed c3873tr_closed
noncomputable def c3873 : VerifiedNonhalting4 := ⟨c3873M,
  GhostNGram.check_neverHalts c3873M c3873S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3873t_closed)⟩
noncomputable def c3874M : Machine 4 := unpackMachine4 2531357277
noncomputable def c3874t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3fcc03cf000f8303e00fcc00f1003f4f030000c030300033030fd
noncomputable def c3874S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 2 3 2 0xc0), c3874t⟩
theorem c3874t_closed : every (GhostNGram.checkLocal c3874M c3874S 2) c3874t.values = true := by
  decide +kernel
noncomputable def c3874 : VerifiedNonhalting4 := ⟨c3874M,
  GhostNGram.check_neverHalts c3874M c3874S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3874t_closed)⟩
noncomputable def c3875M : Machine 4 := unpackMachine4 1315357297
noncomputable def c3875t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3cc3e003c0f100c3c300330cfd
noncomputable def c3875S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3875t⟩
theorem c3875t_closed : every (GhostNGram.checkLocal c3875M c3875S 1) c3875t.values = true := by
  decide +kernel
noncomputable def c3875 : VerifiedNonhalting4 := ⟨c3875M,
  GhostNGram.check_neverHalts c3875M c3875S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3875t_closed)⟩
noncomputable def c3876M : Machine 4 := unpackMachine4 1315357337
noncomputable def c3876t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cf83cf3ff40f133f4c3e0333cf0ffc033000c3c30fcc03cc
noncomputable def c3876S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3876t⟩
theorem c3876t_closed : every (GhostNGram.checkLocal c3876M c3876S 1) c3876t.values = true := by
  decide +kernel
noncomputable def c3876 : VerifiedNonhalting4 := ⟨c3876M,
  GhostNGram.check_neverHalts c3876M c3876S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3876t_closed)⟩
noncomputable def c3877M : Machine 4 := unpackMachine4 1315517357
noncomputable def c3877tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfcc40f1f0c43313cc40ccc333c3000c3030c030c31
noncomputable def c3877tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfcfff3cc3ef0f83cff008cc2f3c4cfdf3f7cc2
noncomputable def c3877t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3313) c3877tl c3877tr
noncomputable def c3877S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3877t⟩
theorem c3877tl_closed : every (GhostNGram.checkLocal c3877M c3877S 1) c3877tl.values = true := by
  decide +kernel
theorem c3877tr_closed : every (GhostNGram.checkLocal c3877M c3877S 1) c3877tr.values = true := by
  decide +kernel
theorem c3877t_closed : every (GhostNGram.checkLocal c3877M c3877S 1) c3877t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3313) c3877tl c3877tr (by decide +kernel) c3877tl_closed c3877tr_closed
noncomputable def c3877 : VerifiedNonhalting4 := ⟨c3877M,
  GhostNGram.check_neverHalts c3877M c3877S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3877t_closed)⟩
noncomputable def c3878M : Machine 4 := unpackMachine4 1315997357
noncomputable def c3878t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cfcf3cc3e33f4cc2c03f33103c40cc00c3c300cc70f1
noncomputable def c3878S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c3878t⟩
theorem c3878t_closed : every (GhostNGram.checkLocal c3878M c3878S 1) c3878t.values = true := by
  decide +kernel
noncomputable def c3878 : VerifiedNonhalting4 := ⟨c3878M,
  GhostNGram.check_neverHalts c3878M c3878S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3878t_closed)⟩
noncomputable def c3879M : Machine 4 := unpackMachine4 1316317357
noncomputable def c3879tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc430c03303ccf3c3ff000c3c30fcc000c
noncomputable def c3879tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3cfc230f8f3e3008f0203c4cfd3ff4cc2
noncomputable def c3879t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c3879tl c3879tr
noncomputable def c3879S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3879t⟩
theorem c3879tl_closed : every (GhostNGram.checkLocal c3879M c3879S 1) c3879tl.values = true := by
  decide +kernel
theorem c3879tr_closed : every (GhostNGram.checkLocal c3879M c3879S 1) c3879tr.values = true := by
  decide +kernel
theorem c3879t_closed : every (GhostNGram.checkLocal c3879M c3879S 1) c3879t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c3879tl c3879tr (by decide +kernel) c3879tl_closed c3879tr_closed
noncomputable def c3879 : VerifiedNonhalting4 := ⟨c3879M,
  GhostNGram.check_neverHalts c3879M c3879S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3879t_closed)⟩
noncomputable def c3880M : Machine 4 := unpackMachine4 1316797357
noncomputable def c3880tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc40310cc40f10033c0c00c3c3003c00cc
noncomputable def c3880tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf003c30f033cc3e33f4c023308cfe
noncomputable def c3880t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c3880tl c3880tr
noncomputable def c3880S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3880t⟩
theorem c3880tl_closed : every (GhostNGram.checkLocal c3880M c3880S 1) c3880tl.values = true := by
  decide +kernel
theorem c3880tr_closed : every (GhostNGram.checkLocal c3880M c3880S 1) c3880tr.values = true := by
  decide +kernel
theorem c3880t_closed : every (GhostNGram.checkLocal c3880M c3880S 1) c3880t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c3880tl c3880tr (by decide +kernel) c3880tl_closed c3880tr_closed
noncomputable def c3880 : VerifiedNonhalting4 := ⟨c3880M,
  GhostNGram.check_neverHalts c3880M c3880S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3880t_closed)⟩
noncomputable def c3881M : Machine 4 := unpackMachine4 1317117357
noncomputable def c3881t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cf30f80cf30c8c3d33f4cf20cc40cc00c400c00c3c30f0300f1
noncomputable def c3881S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3881t⟩
theorem c3881t_closed : every (GhostNGram.checkLocal c3881M c3881S 1) c3881t.values = true := by
  decide +kernel
noncomputable def c3881 : VerifiedNonhalting4 := ⟨c3881M,
  GhostNGram.check_neverHalts c3881M c3881S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3881t_closed)⟩
noncomputable def c3882M : Machine 4 := unpackMachine4 1317277357
noncomputable def c3882tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f3103c7c310cc4f3103330cc00c3c30c030c31
noncomputable def c3882tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfcfff3cccff33c3cf33cbcf233f7cfdf0c8c3e
noncomputable def c3882t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c3882tl c3882tr
noncomputable def c3882S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3882t⟩
theorem c3882tl_closed : every (GhostNGram.checkLocal c3882M c3882S 1) c3882tl.values = true := by
  decide +kernel
theorem c3882tr_closed : every (GhostNGram.checkLocal c3882M c3882S 1) c3882tr.values = true := by
  decide +kernel
theorem c3882t_closed : every (GhostNGram.checkLocal c3882M c3882S 1) c3882t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c3882tl c3882tr (by decide +kernel) c3882tl_closed c3882tr_closed
noncomputable def c3882 : VerifiedNonhalting4 := ⟨c3882M,
  GhostNGram.check_neverHalts c3882M c3882S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3882t_closed)⟩
noncomputable def c3883M : Machine 4 := unpackMachine4 1317437357
noncomputable def c3883tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c4f31fcc70cc00c3c300330331
noncomputable def c3883tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3c3cf3f3cc3ef3f4cf2f3cbc3e
noncomputable def c3883t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c3883tl c3883tr
noncomputable def c3883S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3883t⟩
theorem c3883tl_closed : every (GhostNGram.checkLocal c3883M c3883S 1) c3883tl.values = true := by
  decide +kernel
theorem c3883tr_closed : every (GhostNGram.checkLocal c3883M c3883S 1) c3883tr.values = true := by
  decide +kernel
theorem c3883t_closed : every (GhostNGram.checkLocal c3883M c3883S 1) c3883t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c3883tl c3883tr (by decide +kernel) c3883tl_closed c3883tr_closed
noncomputable def c3883 : VerifiedNonhalting4 := ⟨c3883M,
  GhostNGram.check_neverHalts c3883M c3883S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3883t_closed)⟩
noncomputable def c3884M : Machine 4 := unpackMachine4 1317597357
noncomputable def c3884tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c4f31fcc40f103330cc00c3030f0c0331
noncomputable def c3884tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3fc0f0f3cfcff3c8c3e33f7cfd33cbc3e
noncomputable def c3884t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c3884tl c3884tr
noncomputable def c3884S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3884t⟩
theorem c3884tl_closed : every (GhostNGram.checkLocal c3884M c3884S 1) c3884tl.values = true := by
  decide +kernel
theorem c3884tr_closed : every (GhostNGram.checkLocal c3884M c3884S 1) c3884tr.values = true := by
  decide +kernel
theorem c3884t_closed : every (GhostNGram.checkLocal c3884M c3884S 1) c3884t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c3884tl c3884tr (by decide +kernel) c3884tl_closed c3884tr_closed
noncomputable def c3884 : VerifiedNonhalting4 := ⟨c3884M,
  GhostNGram.check_neverHalts c3884M c3884S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3884t_closed)⟩
noncomputable def c3885M : Machine 4 := unpackMachine4 1317917357
noncomputable def c3885t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3e0f3ccfd33c8ff20f3033100c3c3003300f1
noncomputable def c3885S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3885t⟩
theorem c3885t_closed : every (GhostNGram.checkLocal c3885M c3885S 1) c3885t.values = true := by
  decide +kernel
noncomputable def c3885 : VerifiedNonhalting4 := ⟨c3885M,
  GhostNGram.check_neverHalts c3885M c3885S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3885t_closed)⟩
noncomputable def c3886M : Machine 4 := unpackMachine4 1318397357
noncomputable def c3886t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf33f4cf230f833100c3c3003300f1
noncomputable def c3886S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3886t⟩
theorem c3886t_closed : every (GhostNGram.checkLocal c3886M c3886S 1) c3886t.values = true := by
  decide +kernel
noncomputable def c3886 : VerifiedNonhalting4 := ⟨c3886M,
  GhostNGram.check_neverHalts c3886M c3886S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3886t_closed)⟩
noncomputable def c3887M : Machine 4 := unpackMachine4 1315517377
noncomputable def c3887t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33f83cf33f430230f80cc03c40f000c3c30f0303f1
noncomputable def c3887S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3887t⟩
theorem c3887t_closed : every (GhostNGram.checkLocal c3887M c3887S 1) c3887t.values = true := by
  decide +kernel
noncomputable def c3887 : VerifiedNonhalting4 := ⟨c3887M,
  GhostNGram.check_neverHalts c3887M c3887S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3887t_closed)⟩
noncomputable def c3888M : Machine 4 := unpackMachine4 1315677377
noncomputable def c3888t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c30230f80f100c3c300330cfd
noncomputable def c3888S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3888t⟩
theorem c3888t_closed : every (GhostNGram.checkLocal c3888M c3888S 1) c3888t.values = true := by
  decide +kernel
noncomputable def c3888 : VerifiedNonhalting4 := ⟨c3888M,
  GhostNGram.check_neverHalts c3888M c3888S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3888t_closed)⟩
noncomputable def c3889M : Machine 4 := unpackMachine4 1316317377
noncomputable def c3889t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cf83cf0c08cfd3ff4c3e0f33ff00333f3000c3c30f3c00f1
noncomputable def c3889S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3889t⟩
theorem c3889t_closed : every (GhostNGram.checkLocal c3889M c3889S 1) c3889t.values = true := by
  decide +kernel
noncomputable def c3889 : VerifiedNonhalting4 := ⟨c3889M,
  GhostNGram.check_neverHalts c3889M c3889S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3889t_closed)⟩
noncomputable def c3890M : Machine 4 := unpackMachine4 1316637377
noncomputable def c3890t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cf30f8f3e0008cfd3ff43020f33ff00333f3000c3c30f3c00f1
noncomputable def c3890S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3890t⟩
theorem c3890t_closed : every (GhostNGram.checkLocal c3890M c3890S 1) c3890t.values = true := by
  decide +kernel
noncomputable def c3890 : VerifiedNonhalting4 := ⟨c3890M,
  GhostNGram.check_neverHalts c3890M c3890S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3890t_closed)⟩
noncomputable def c3891M : Machine 4 := unpackMachine4 1317277377
noncomputable def c3891tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33f4cf1f3c70cc00c3c3003300f1
noncomputable def c3891tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3c3cf3f3cc3e0cc8f32fccbc3e
noncomputable def c3891t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c3891tl c3891tr
noncomputable def c3891S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3891t⟩
theorem c3891tl_closed : every (GhostNGram.checkLocal c3891M c3891S 1) c3891tl.values = true := by
  decide +kernel
theorem c3891tr_closed : every (GhostNGram.checkLocal c3891M c3891S 1) c3891tr.values = true := by
  decide +kernel
theorem c3891t_closed : every (GhostNGram.checkLocal c3891M c3891S 1) c3891t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c3891tl c3891tr (by decide +kernel) c3891tl_closed c3891tr_closed
noncomputable def c3891 : VerifiedNonhalting4 := ⟨c3891M,
  GhostNGram.check_neverHalts c3891M c3891S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3891t_closed)⟩
noncomputable def c3892M : Machine 4 := unpackMachine4 1317437377
noncomputable def c3892tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc8cfdf3f70cc00c3c3003300f1
noncomputable def c3892tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3c3cf3f3cc3efcc8cf2f3cbc3e
noncomputable def c3892t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c3892tl c3892tr
noncomputable def c3892S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3892t⟩
theorem c3892tl_closed : every (GhostNGram.checkLocal c3892M c3892S 1) c3892tl.values = true := by
  decide +kernel
theorem c3892tr_closed : every (GhostNGram.checkLocal c3892M c3892S 1) c3892tr.values = true := by
  decide +kernel
theorem c3892t_closed : every (GhostNGram.checkLocal c3892M c3892S 1) c3892t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c3892tl c3892tr (by decide +kernel) c3892tl_closed c3892tr_closed
noncomputable def c3892 : VerifiedNonhalting4 := ⟨c3892M,
  GhostNGram.check_neverHalts c3892M c3892S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3892t_closed)⟩
noncomputable def c3893M : Machine 4 := unpackMachine4 1317917377
noncomputable def c3893tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ccc0f33c0cfc300cc03c3cf000c3c30fcc3ff0
noncomputable def c3893tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3cf3e33f8ffe3ff433203c43f133f4c3e
noncomputable def c3893t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16332) c3893tl c3893tr
noncomputable def c3893S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3893t⟩
theorem c3893tl_closed : every (GhostNGram.checkLocal c3893M c3893S 1) c3893tl.values = true := by
  decide +kernel
theorem c3893tr_closed : every (GhostNGram.checkLocal c3893M c3893S 1) c3893tr.values = true := by
  decide +kernel
theorem c3893t_closed : every (GhostNGram.checkLocal c3893M c3893S 1) c3893t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16332) c3893tl c3893tr (by decide +kernel) c3893tl_closed c3893tr_closed
noncomputable def c3893 : VerifiedNonhalting4 := ⟨c3893M,
  GhostNGram.check_neverHalts c3893M c3893S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3893t_closed)⟩
noncomputable def c3894M : Machine 4 := unpackMachine4 1318077377
noncomputable def c3894t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cf83cf0cc8cfd3ff4c3e0f33ff00333f3000c3c30f3c00f1
noncomputable def c3894S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3894t⟩
theorem c3894t_closed : every (GhostNGram.checkLocal c3894M c3894S 1) c3894t.values = true := by
  decide +kernel
noncomputable def c3894 : VerifiedNonhalting4 := ⟨c3894M,
  GhostNGram.check_neverHalts c3894M c3894S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3894t_closed)⟩
noncomputable def c3895M : Machine 4 := unpackMachine4 1318237377
noncomputable def c3895t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3cc3e3cf80f23ff43320fc80f103303ccf3c0030f0c3f30ffc0cfd
noncomputable def c3895S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3895t⟩
theorem c3895t_closed : every (GhostNGram.checkLocal c3895M c3895S 1) c3895t.values = true := by
  decide +kernel
noncomputable def c3895 : VerifiedNonhalting4 := ⟨c3895M,
  GhostNGram.check_neverHalts c3895M c3895S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3895t_closed)⟩
noncomputable def c3896M : Machine 4 := unpackMachine4 1443357397
noncomputable def c3896t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3cc3e0c0c0f100c3c300330cfd
noncomputable def c3896S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3896t⟩
theorem c3896t_closed : every (GhostNGram.checkLocal c3896M c3896S 1) c3896t.values = true := by
  decide +kernel
noncomputable def c3896 : VerifiedNonhalting4 := ⟨c3896M,
  GhostNGram.check_neverHalts c3896M c3896S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3896t_closed)⟩
noncomputable def c3897M : Machine 4 := unpackMachine4 2083357397
noncomputable def c3897tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33f4cf1f3c70cc00c3c3003300f1
noncomputable def c3897tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3c3cf3f3cf3330fbc3e0ccff33
noncomputable def c3897t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c3897tl c3897tr
noncomputable def c3897S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3897t⟩
theorem c3897tl_closed : every (GhostNGram.checkLocal c3897M c3897S 1) c3897tl.values = true := by
  decide +kernel
theorem c3897tr_closed : every (GhostNGram.checkLocal c3897M c3897S 1) c3897tr.values = true := by
  decide +kernel
theorem c3897t_closed : every (GhostNGram.checkLocal c3897M c3897S 1) c3897t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c3897tl c3897tr (by decide +kernel) c3897tl_closed c3897tr_closed
noncomputable def c3897 : VerifiedNonhalting4 := ⟨c3897M,
  GhostNGram.check_neverHalts c3897M c3897S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3897t_closed)⟩
noncomputable def c3898M : Machine 4 := unpackMachine4 1315357437
noncomputable def c3898t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ccfd30f80fc00c3c3030f00f1
noncomputable def c3898S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3898t⟩
theorem c3898t_closed : every (GhostNGram.checkLocal c3898M c3898S 1) c3898t.values = true := by
  decide +kernel
noncomputable def c3898 : VerifiedNonhalting4 := ⟨c3898M,
  GhostNGram.check_neverHalts c3898M c3898S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3898t_closed)⟩
noncomputable def c3899M : Machine 4 := unpackMachine4 1315517457
noncomputable def c3899tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf1f3c4c3103c70f100f00fc00c3030f0c30fc
noncomputable def c3899tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfcfff3f0cf0f3f3cf30fbc3e33f7cfdf0080cf
noncomputable def c3899t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c3899tl c3899tr
noncomputable def c3899S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3899t⟩
theorem c3899tl_closed : every (GhostNGram.checkLocal c3899M c3899S 1) c3899tl.values = true := by
  decide +kernel
theorem c3899tr_closed : every (GhostNGram.checkLocal c3899M c3899S 1) c3899tr.values = true := by
  decide +kernel
theorem c3899t_closed : every (GhostNGram.checkLocal c3899M c3899S 1) c3899t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c3899tl c3899tr (by decide +kernel) c3899tl_closed c3899tr_closed
noncomputable def c3899 : VerifiedNonhalting4 := ⟨c3899M,
  GhostNGram.check_neverHalts c3899M c3899S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3899t_closed)⟩
noncomputable def c3900M : Machine 4 := unpackMachine4 1315677457
noncomputable def c3900tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30f4c3103c70f103f30fc00c3c3000f3031
noncomputable def c3900tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3c3cfcf3cfcf30f80cff3f4c02f00b0cf
noncomputable def c3900t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c3900tl c3900tr
noncomputable def c3900S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3900t⟩
theorem c3900tl_closed : every (GhostNGram.checkLocal c3900M c3900S 1) c3900tl.values = true := by
  decide +kernel
theorem c3900tr_closed : every (GhostNGram.checkLocal c3900M c3900S 1) c3900tr.values = true := by
  decide +kernel
theorem c3900t_closed : every (GhostNGram.checkLocal c3900M c3900S 1) c3900t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c3900tl c3900tr (by decide +kernel) c3900tl_closed c3900tr_closed
noncomputable def c3900 : VerifiedNonhalting4 := ⟨c3900M,
  GhostNGram.check_neverHalts c3900M c3900S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3900t_closed)⟩
noncomputable def c3901M : Machine 4 := unpackMachine4 1315837457
noncomputable def c3901tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f40f1c3c4c3d03f30fc00c3c3000f0c31
noncomputable def c3901tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3c3cfcf3cfcf30f80cf000b002f00b0cf
noncomputable def c3901t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c3901tl c3901tr
noncomputable def c3901S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3901t⟩
theorem c3901tl_closed : every (GhostNGram.checkLocal c3901M c3901S 1) c3901tl.values = true := by
  decide +kernel
theorem c3901tr_closed : every (GhostNGram.checkLocal c3901M c3901S 1) c3901tr.values = true := by
  decide +kernel
theorem c3901t_closed : every (GhostNGram.checkLocal c3901M c3901S 1) c3901t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c3901tl c3901tr (by decide +kernel) c3901tl_closed c3901tr_closed
noncomputable def c3901 : VerifiedNonhalting4 := ⟨c3901M,
  GhostNGram.check_neverHalts c3901M c3901S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3901t_closed)⟩
noncomputable def c3902M : Machine 4 := unpackMachine4 1316317457
noncomputable def c3902tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf1c3c70fc30c7c3130f3c3c00c3c3000f00fc
noncomputable def c3902tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3c3cfcf3cfcf30f80cf33f7cfdf00b0cf
noncomputable def c3902t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c3902tl c3902tr
noncomputable def c3902S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3902t⟩
theorem c3902tl_closed : every (GhostNGram.checkLocal c3902M c3902S 1) c3902tl.values = true := by
  decide +kernel
theorem c3902tr_closed : every (GhostNGram.checkLocal c3902M c3902S 1) c3902tr.values = true := by
  decide +kernel
theorem c3902t_closed : every (GhostNGram.checkLocal c3902M c3902S 1) c3902t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c3902tl c3902tr (by decide +kernel) c3902tl_closed c3902tr_closed
noncomputable def c3902 : VerifiedNonhalting4 := ⟨c3902M,
  GhostNGram.check_neverHalts c3902M c3902S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3902t_closed)⟩
noncomputable def c3903M : Machine 4 := unpackMachine4 1316477457
noncomputable def c3903t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33c3cf33f7c0230f8c3103c403c00c3c3003f0c3d
noncomputable def c3903S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3903t⟩
theorem c3903t_closed : every (GhostNGram.checkLocal c3903M c3903S 1) c3903t.values = true := by
  decide +kernel
noncomputable def c3903 : VerifiedNonhalting4 := ⟨c3903M,
  GhostNGram.check_neverHalts c3903M c3903S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3903t_closed)⟩
noncomputable def c3904M : Machine 4 := unpackMachine4 1316637457
noncomputable def c3904t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33c3cf33f7c0230f8c3103c403c00c3c3003f0c3d
noncomputable def c3904S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3904t⟩
theorem c3904t_closed : every (GhostNGram.checkLocal c3904M c3904S 1) c3904t.values = true := by
  decide +kernel
noncomputable def c3904 : VerifiedNonhalting4 := ⟨c3904M,
  GhostNGram.check_neverHalts c3904M c3904S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3904t_closed)⟩
noncomputable def c3905M : Machine 4 := unpackMachine4 1316797457
noncomputable def c3905tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3c4c3d03c70f133c40fcc3f3c3000c303000f0c31
noncomputable def c3905tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f3ffcfc33c3cfcf3cc0ff03cc3ef3f7c02f0f80cf
noncomputable def c3905t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c3905tl c3905tr
noncomputable def c3905S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3905t⟩
theorem c3905tl_closed : every (GhostNGram.checkLocal c3905M c3905S 1) c3905tl.values = true := by
  decide +kernel
theorem c3905tr_closed : every (GhostNGram.checkLocal c3905M c3905S 1) c3905tr.values = true := by
  decide +kernel
theorem c3905t_closed : every (GhostNGram.checkLocal c3905M c3905S 1) c3905t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c3905tl c3905tr (by decide +kernel) c3905tl_closed c3905tr_closed
noncomputable def c3905 : VerifiedNonhalting4 := ⟨c3905M,
  GhostNGram.check_neverHalts c3905M c3905S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3905t_closed)⟩
noncomputable def c3906M : Machine 4 := unpackMachine4 1317117457
noncomputable def c3906tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3d30c40f1c3c40fc00c3c3000f30fc
noncomputable def c3906tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcf0f3f3cf3f3c0cff3f7c3230fb0cf
noncomputable def c3906t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c3906tl c3906tr
noncomputable def c3906S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3906t⟩
theorem c3906tl_closed : every (GhostNGram.checkLocal c3906M c3906S 1) c3906tl.values = true := by
  decide +kernel
theorem c3906tr_closed : every (GhostNGram.checkLocal c3906M c3906S 1) c3906tr.values = true := by
  decide +kernel
theorem c3906t_closed : every (GhostNGram.checkLocal c3906M c3906S 1) c3906t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c3906tl c3906tr (by decide +kernel) c3906tl_closed c3906tr_closed
noncomputable def c3906 : VerifiedNonhalting4 := ⟨c3906M,
  GhostNGram.check_neverHalts c3906M c3906S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3906t_closed)⟩
noncomputable def c3907M : Machine 4 := unpackMachine4 1317277457
noncomputable def c3907tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30f7c3103c70f103f30fc00c3c3000f0c31
noncomputable def c3907tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcf0f3f3cf3f3c0cff3f7c3230fb0cf
noncomputable def c3907t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c3907tl c3907tr
noncomputable def c3907S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3907t⟩
theorem c3907tl_closed : every (GhostNGram.checkLocal c3907M c3907S 1) c3907tl.values = true := by
  decide +kernel
theorem c3907tr_closed : every (GhostNGram.checkLocal c3907M c3907S 1) c3907tr.values = true := by
  decide +kernel
theorem c3907t_closed : every (GhostNGram.checkLocal c3907M c3907S 1) c3907t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c3907tl c3907tr (by decide +kernel) c3907tl_closed c3907tr_closed
noncomputable def c3907 : VerifiedNonhalting4 := ⟨c3907M,
  GhostNGram.check_neverHalts c3907M c3907S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3907t_closed)⟩
noncomputable def c3908M : Machine 4 := unpackMachine4 1317437457
noncomputable def c3908tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3d30c40f1c3c40fc00c3c3000f30fc
noncomputable def c3908tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcf0f3f3cf3f3c0cff3f7c3230fb0cf
noncomputable def c3908t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c3908tl c3908tr
noncomputable def c3908S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3908t⟩
theorem c3908tl_closed : every (GhostNGram.checkLocal c3908M c3908S 1) c3908tl.values = true := by
  decide +kernel
theorem c3908tr_closed : every (GhostNGram.checkLocal c3908M c3908S 1) c3908tr.values = true := by
  decide +kernel
theorem c3908t_closed : every (GhostNGram.checkLocal c3908M c3908S 1) c3908t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c3908tl c3908tr (by decide +kernel) c3908tl_closed c3908tr_closed
noncomputable def c3908 : VerifiedNonhalting4 := ⟨c3908M,
  GhostNGram.check_neverHalts c3908M c3908S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3908t_closed)⟩
noncomputable def c3909M : Machine 4 := unpackMachine4 1317917457
noncomputable def c3909tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f133f0c3103c703c00c3c3000f00fc
noncomputable def c3909tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33cfc33cccf0f3cc3ef0f4cfdf0c80cf
noncomputable def c3909t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c3909tl c3909tr
noncomputable def c3909S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c3909t⟩
theorem c3909tl_closed : every (GhostNGram.checkLocal c3909M c3909S 1) c3909tl.values = true := by
  decide +kernel
theorem c3909tr_closed : every (GhostNGram.checkLocal c3909M c3909S 1) c3909tr.values = true := by
  decide +kernel
theorem c3909t_closed : every (GhostNGram.checkLocal c3909M c3909S 1) c3909t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c3909tl c3909tr (by decide +kernel) c3909tl_closed c3909tr_closed
noncomputable def c3909 : VerifiedNonhalting4 := ⟨c3909M,
  GhostNGram.check_neverHalts c3909M c3909S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3909t_closed)⟩
noncomputable def c3910M : Machine 4 := unpackMachine4 1318077457
noncomputable def c3910t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33c3cf33f7c3230f8c3103c403c00c3c3003f0c3d
noncomputable def c3910S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3910t⟩
theorem c3910t_closed : every (GhostNGram.checkLocal c3910M c3910S 1) c3910t.values = true := by
  decide +kernel
noncomputable def c3910 : VerifiedNonhalting4 := ⟨c3910M,
  GhostNGram.check_neverHalts c3910M c3910S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3910t_closed)⟩
noncomputable def c3911M : Machine 4 := unpackMachine4 1318237457
noncomputable def c3911tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30f130f4c31f0c40f1f0f00fc00c3c3000f30fc
noncomputable def c3911tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfcfff3f0cf0f3f3cf33fbcfef3f7c3230f80cf
noncomputable def c3911t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c3911tl c3911tr
noncomputable def c3911S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3911t⟩
theorem c3911tl_closed : every (GhostNGram.checkLocal c3911M c3911S 1) c3911tl.values = true := by
  decide +kernel
theorem c3911tr_closed : every (GhostNGram.checkLocal c3911M c3911S 1) c3911tr.values = true := by
  decide +kernel
theorem c3911t_closed : every (GhostNGram.checkLocal c3911M c3911S 1) c3911t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c3911tl c3911tr (by decide +kernel) c3911tl_closed c3911tr_closed
noncomputable def c3911 : VerifiedNonhalting4 := ⟨c3911M,
  GhostNGram.check_neverHalts c3911M c3911S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3911t_closed)⟩
noncomputable def c3912M : Machine 4 := unpackMachine4 1318397457
noncomputable def c3912tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3c4c3103c703c00c3c3000f00fc
noncomputable def c3912tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf3cccf0f3c0cf33f7c3230fb0cf
noncomputable def c3912t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c3912tl c3912tr
noncomputable def c3912S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c3912t⟩
theorem c3912tl_closed : every (GhostNGram.checkLocal c3912M c3912S 1) c3912tl.values = true := by
  decide +kernel
theorem c3912tr_closed : every (GhostNGram.checkLocal c3912M c3912S 1) c3912tr.values = true := by
  decide +kernel
theorem c3912t_closed : every (GhostNGram.checkLocal c3912M c3912S 1) c3912t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c3912tl c3912tr (by decide +kernel) c3912tl_closed c3912tr_closed
noncomputable def c3912 : VerifiedNonhalting4 := ⟨c3912M,
  GhostNGram.check_neverHalts c3912M c3912S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3912t_closed)⟩
noncomputable def c3913M : Machine 4 := unpackMachine4 1315357477
noncomputable def c3913t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3cf33f4c3e03f0030f0c00f1
noncomputable def c3913S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3913t⟩
theorem c3913t_closed : every (GhostNGram.checkLocal c3913M c3913S 1) c3913t.values = true := by
  decide +kernel
noncomputable def c3913 : VerifiedNonhalting4 := ⟨c3913M,
  GhostNGram.check_neverHalts c3913M c3913S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3913t_closed)⟩
noncomputable def c3914M : Machine 4 := unpackMachine4 1315357497
noncomputable def c3914tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf103c70f133c40fc00c3030f0c30fc
noncomputable def c3914tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3f3cf3f3cc0ff3f4c3ef0f83cf
noncomputable def c3914t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c3914tl c3914tr
noncomputable def c3914S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3914t⟩
theorem c3914tl_closed : every (GhostNGram.checkLocal c3914M c3914S 1) c3914tl.values = true := by
  decide +kernel
theorem c3914tr_closed : every (GhostNGram.checkLocal c3914M c3914S 1) c3914tr.values = true := by
  decide +kernel
theorem c3914t_closed : every (GhostNGram.checkLocal c3914M c3914S 1) c3914t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c3914tl c3914tr (by decide +kernel) c3914tl_closed c3914tr_closed
noncomputable def c3914 : VerifiedNonhalting4 := ⟨c3914M,
  GhostNGram.check_neverHalts c3914M c3914S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3914t_closed)⟩
noncomputable def c3915M : Machine 4 := unpackMachine4 1315357537
noncomputable def c3915tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff0cfcf3f3c3c00c3c300fc00fc
noncomputable def c3915tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ccfe3ff8cfdfff00f10fc4c3e
noncomputable def c3915t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4092) c3915tl c3915tr
noncomputable def c3915S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3915t⟩
theorem c3915tl_closed : every (GhostNGram.checkLocal c3915M c3915S 1) c3915tl.values = true := by
  decide +kernel
theorem c3915tr_closed : every (GhostNGram.checkLocal c3915M c3915S 1) c3915tr.values = true := by
  decide +kernel
theorem c3915t_closed : every (GhostNGram.checkLocal c3915M c3915S 1) c3915t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4092) c3915tl c3915tr (by decide +kernel) c3915tl_closed c3915tr_closed
noncomputable def c3915 : VerifiedNonhalting4 := ⟨c3915M,
  GhostNGram.check_neverHalts c3915M c3915S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3915t_closed)⟩
noncomputable def c3916M : Machine 4 := unpackMachine4 1315357557
noncomputable def c3916t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3ccfd30f8cfe03f00f100c3c30f0f03f1
noncomputable def c3916S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3916t⟩
theorem c3916t_closed : every (GhostNGram.checkLocal c3916M c3916S 1) c3916t.values = true := by
  decide +kernel
noncomputable def c3916 : VerifiedNonhalting4 := ⟨c3916M,
  GhostNGram.check_neverHalts c3916M c3916S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3916t_closed)⟩
noncomputable def c3917M : Machine 4 := unpackMachine4 1315517577
noncomputable def c3917t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c3c230f80f100c3c3003f0cfd
noncomputable def c3917S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3917t⟩
theorem c3917t_closed : every (GhostNGram.checkLocal c3917M c3917S 1) c3917t.values = true := by
  decide +kernel
noncomputable def c3917 : VerifiedNonhalting4 := ⟨c3917M,
  GhostNGram.check_neverHalts c3917M c3917S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3917t_closed)⟩
noncomputable def c3918M : Machine 4 := unpackMachine4 1315837577
noncomputable def c3918t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3c3c230f80fe03f00f100c3c3030f0cfd
noncomputable def c3918S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3918t⟩
theorem c3918t_closed : every (GhostNGram.checkLocal c3918M c3918S 1) c3918t.values = true := by
  decide +kernel
noncomputable def c3918 : VerifiedNonhalting4 := ⟨c3918M,
  GhostNGram.check_neverHalts c3918M c3918S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3918t_closed)⟩
noncomputable def c3919M : Machine 4 := unpackMachine4 1315997577
noncomputable def c3919t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33c3cf0f08c3e003c0f133f403c00c3c3003f00c2
noncomputable def c3919S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3919t⟩
theorem c3919t_closed : every (GhostNGram.checkLocal c3919M c3919S 1) c3919t.values = true := by
  decide +kernel
noncomputable def c3919 : VerifiedNonhalting4 := ⟨c3919M,
  GhostNGram.check_neverHalts c3919M c3919S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3919t_closed)⟩
noncomputable def c3920M : Machine 4 := unpackMachine4 1316317577
noncomputable def c3920t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cf30f8f3e3ff40f133f43c203f3cf0ffc033000c3c30fcc03fc
noncomputable def c3920S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3920t⟩
theorem c3920t_closed : every (GhostNGram.checkLocal c3920M c3920S 1) c3920t.values = true := by
  decide +kernel
noncomputable def c3920 : VerifiedNonhalting4 := ⟨c3920M,
  GhostNGram.check_neverHalts c3920M c3920S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3920t_closed)⟩
noncomputable def c3921M : Machine 4 := unpackMachine4 1316637577
noncomputable def c3921t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3cc3e3cf83023ff40020f080f103f03fcf3c0030f0c3f30ffc0cfd
noncomputable def c3921S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3921t⟩
theorem c3921t_closed : every (GhostNGram.checkLocal c3921M c3921S 1) c3921t.values = true := by
  decide +kernel
noncomputable def c3921 : VerifiedNonhalting4 := ⟨c3921M,
  GhostNGram.check_neverHalts c3921M c3921S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3921t_closed)⟩
noncomputable def c3922M : Machine 4 := unpackMachine4 1317117577
noncomputable def c3922t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3c3f230f83fe33f00f100c3c3003f0cfd
noncomputable def c3922S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3922t⟩
theorem c3922t_closed : every (GhostNGram.checkLocal c3922M c3922S 1) c3922t.values = true := by
  decide +kernel
noncomputable def c3922 : VerifiedNonhalting4 := ⟨c3922M,
  GhostNGram.check_neverHalts c3922M c3922S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3922t_closed)⟩
noncomputable def c3923M : Machine 4 := unpackMachine4 1317277577
noncomputable def c3923t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c3f230f80f100c3c3003f0cfd
noncomputable def c3923S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3923t⟩
theorem c3923t_closed : every (GhostNGram.checkLocal c3923M c3923S 1) c3923t.values = true := by
  decide +kernel
noncomputable def c3923 : VerifiedNonhalting4 := ⟨c3923M,
  GhostNGram.check_neverHalts c3923M c3923S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3923t_closed)⟩
noncomputable def c3924M : Machine 4 := unpackMachine4 1317437577
noncomputable def c3924t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3c3f230f8cfe03f00f100c3c30f0f0cfd
noncomputable def c3924S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3924t⟩
theorem c3924t_closed : every (GhostNGram.checkLocal c3924M c3924S 1) c3924t.values = true := by
  decide +kernel
noncomputable def c3924 : VerifiedNonhalting4 := ⟨c3924M,
  GhostNGram.check_neverHalts c3924M c3924S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3924t_closed)⟩
noncomputable def c3925M : Machine 4 := unpackMachine4 1317597577
noncomputable def c3925tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3f4cf233c7cf133f40fcc3f3c3000c3030c0f00f1
noncomputable def c3925tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfcfff3cccff33c3cf30fbc3e0fc8ff2ffcbc0f
noncomputable def c3925t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c3925tl c3925tr
noncomputable def c3925S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3925t⟩
theorem c3925tl_closed : every (GhostNGram.checkLocal c3925M c3925S 1) c3925tl.values = true := by
  decide +kernel
theorem c3925tr_closed : every (GhostNGram.checkLocal c3925M c3925S 1) c3925tr.values = true := by
  decide +kernel
theorem c3925t_closed : every (GhostNGram.checkLocal c3925M c3925S 1) c3925t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c3925tl c3925tr (by decide +kernel) c3925tl_closed c3925tr_closed
noncomputable def c3925 : VerifiedNonhalting4 := ⟨c3925M,
  GhostNGram.check_neverHalts c3925M c3925S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3925t_closed)⟩
noncomputable def c3926M : Machine 4 := unpackMachine4 1317917577
noncomputable def c3926t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3ccfe3ff83f20fc4cfd30fbffcf3f03fcf0f0030f0c03f003f00f1
noncomputable def c3926S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3926t⟩
theorem c3926t_closed : every (GhostNGram.checkLocal c3926M c3926S 1) c3926t.values = true := by
  decide +kernel
noncomputable def c3926 : VerifiedNonhalting4 := ⟨c3926M,
  GhostNGram.check_neverHalts c3926M c3926S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3926t_closed)⟩
noncomputable def c3927M : Machine 4 := unpackMachine4 1318077577
noncomputable def c3927t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cf33f8ffe0fc83f133f4c3efff3cfc0ff3c3c00c3c3003f00f1
noncomputable def c3927S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3927t⟩
theorem c3927t_closed : every (GhostNGram.checkLocal c3927M c3927S 1) c3927t.values = true := by
  decide +kernel
noncomputable def c3927 : VerifiedNonhalting4 := ⟨c3927M,
  GhostNGram.check_neverHalts c3927M c3927S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3927t_closed)⟩
noncomputable def c3928M : Machine 4 := unpackMachine4 1318237577
noncomputable def c3928t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf33f43f230f83fc00c3c3003f00f1
noncomputable def c3928S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3928t⟩
theorem c3928t_closed : every (GhostNGram.checkLocal c3928M c3928S 1) c3928t.values = true := by
  decide +kernel
noncomputable def c3928 : VerifiedNonhalting4 := ⟨c3928M,
  GhostNGram.check_neverHalts c3928M c3928S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3928t_closed)⟩
noncomputable def c3929M : Machine 4 := unpackMachine4 2659357277
noncomputable def c3929t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c30f3ccfd00f8c3e03300f100c0c30f0c00fd
noncomputable def c3929S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3929t⟩
theorem c3929t_closed : every (GhostNGram.checkLocal c3929M c3929S 1) c3929t.values = true := by
  decide +kernel
noncomputable def c3929 : VerifiedNonhalting4 := ⟨c3929M,
  GhostNGram.check_neverHalts c3929M c3929S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3929t_closed)⟩
noncomputable def c3930M : Machine 4 := unpackMachine4 2659357477
noncomputable def c3930t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf33f4c3e0f0c0f100c3c3003f00fd
noncomputable def c3930S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3930t⟩
theorem c3930t_closed : every (GhostNGram.checkLocal c3930M c3930S 1) c3930t.values = true := by
  decide +kernel
noncomputable def c3930 : VerifiedNonhalting4 := ⟨c3930M,
  GhostNGram.check_neverHalts c3930M c3930S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3930t_closed)⟩
noncomputable def c3931M : Machine 4 := unpackMachine4 2851517217
noncomputable def c3931tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3f4c02c3f403d03f4cfd33c40f1c3c7c3000c303000c7cf1
noncomputable def c3931tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f3ffcf0f3c0cfc33f3cfff0f3c33f0f0c3f0f80c30f0c00f
noncomputable def c3931t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c3931tl c3931tr
noncomputable def c3931S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3931t⟩
theorem c3931tl_closed : every (GhostNGram.checkLocal c3931M c3931S 1) c3931tl.values = true := by
  decide +kernel
theorem c3931tr_closed : every (GhostNGram.checkLocal c3931M c3931S 1) c3931tr.values = true := by
  decide +kernel
theorem c3931t_closed : every (GhostNGram.checkLocal c3931M c3931S 1) c3931t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c3931tl c3931tr (by decide +kernel) c3931tl_closed c3931tr_closed
noncomputable def c3931 : VerifiedNonhalting4 := ⟨c3931M,
  GhostNGram.check_neverHalts c3931M c3931S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3931t_closed)⟩
noncomputable def c3932M : Machine 4 := unpackMachine4 2851677217
noncomputable def c3932tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfdc3c403d03f703100c3c3000c40f1
noncomputable def c3932tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33cf003c0cf0f3c3c330f80c3c30f3c3
noncomputable def c3932t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c3932tl c3932tr
noncomputable def c3932S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c3932t⟩
theorem c3932tl_closed : every (GhostNGram.checkLocal c3932M c3932S 1) c3932tl.values = true := by
  decide +kernel
theorem c3932tr_closed : every (GhostNGram.checkLocal c3932M c3932S 1) c3932tr.values = true := by
  decide +kernel
theorem c3932t_closed : every (GhostNGram.checkLocal c3932M c3932S 1) c3932t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c3932tl c3932tr (by decide +kernel) c3932tl_closed c3932tr_closed
noncomputable def c3932 : VerifiedNonhalting4 := ⟨c3932M,
  GhostNGram.check_neverHalts c3932M c3932S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3932t_closed)⟩
noncomputable def c3933M : Machine 4 := unpackMachine4 2851837217
noncomputable def c3933tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0080fd33f400203c70f100c3c3000c403d
noncomputable def c3933tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33cf003c0cf0f3c3c330f80c3c30f3c3
noncomputable def c3933t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c3933tl c3933tr
noncomputable def c3933S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c3933t⟩
theorem c3933tl_closed : every (GhostNGram.checkLocal c3933M c3933S 1) c3933tl.values = true := by
  decide +kernel
theorem c3933tr_closed : every (GhostNGram.checkLocal c3933M c3933S 1) c3933tr.values = true := by
  decide +kernel
theorem c3933t_closed : every (GhostNGram.checkLocal c3933M c3933S 1) c3933t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c3933tl c3933tr (by decide +kernel) c3933tl_closed c3933tr_closed
noncomputable def c3933 : VerifiedNonhalting4 := ⟨c3933M,
  GhostNGram.check_neverHalts c3933M c3933S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3933t_closed)⟩
noncomputable def c3934M : Machine 4 := unpackMachine4 2851997217
noncomputable def c3934tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30f80fd33f4c0203c70f100c3c3000c403d
noncomputable def c3934tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33cf003c0cf0f3c3c3c00c0c3c30f3c3
noncomputable def c3934t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3) c3934tl c3934tr
noncomputable def c3934S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c3934t⟩
theorem c3934tl_closed : every (GhostNGram.checkLocal c3934M c3934S 1) c3934tl.values = true := by
  decide +kernel
theorem c3934tr_closed : every (GhostNGram.checkLocal c3934M c3934S 1) c3934tr.values = true := by
  decide +kernel
theorem c3934t_closed : every (GhostNGram.checkLocal c3934M c3934S 1) c3934t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3) c3934tl c3934tr (by decide +kernel) c3934tl_closed c3934tr_closed
noncomputable def c3934 : VerifiedNonhalting4 := ⟨c3934M,
  GhostNGram.check_neverHalts c3934M c3934S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3934t_closed)⟩
noncomputable def c3935M : Machine 4 := unpackMachine4 2852477217
noncomputable def c3935t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33c3cf0f0cc3e030c00f33f403d03f403100c3c3003c4c02
noncomputable def c3935S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3935t⟩
theorem c3935t_closed : every (GhostNGram.checkLocal c3935M c3935S 1) c3935t.values = true := by
  decide +kernel
noncomputable def c3935 : VerifiedNonhalting4 := ⟨c3935M,
  GhostNGram.check_neverHalts c3935M c3935S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3935t_closed)⟩
noncomputable def c3936M : Machine 4 := unpackMachine4 2852637217
noncomputable def c3936t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3c00f033c0c300f8c3e0f0ccfd00f40fd00c403030c3c3003c4c02
noncomputable def c3936S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3936t⟩
theorem c3936t_closed : every (GhostNGram.checkLocal c3936M c3936S 1) c3936t.values = true := by
  decide +kernel
noncomputable def c3936 : VerifiedNonhalting4 := ⟨c3936M,
  GhostNGram.check_neverHalts c3936M c3936S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3936t_closed)⟩
noncomputable def c3937M : Machine 4 := unpackMachine4 2852797217
noncomputable def c3937t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33c3cf0f0cc3e030c00f33f403d03f403100c3c3003c4c02
noncomputable def c3937S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3937t⟩
theorem c3937t_closed : every (GhostNGram.checkLocal c3937M c3937S 1) c3937t.values = true := by
  decide +kernel
noncomputable def c3937 : VerifiedNonhalting4 := ⟨c3937M,
  GhostNGram.check_neverHalts c3937M c3937S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3937t_closed)⟩
noncomputable def c3938M : Machine 4 := unpackMachine4 2853117217
noncomputable def c3938t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33c3cf0f0cc3e030c00f33f403d03f403100c3c3003c4c32
noncomputable def c3938S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3938t⟩
theorem c3938t_closed : every (GhostNGram.checkLocal c3938M c3938S 1) c3938t.values = true := by
  decide +kernel
noncomputable def c3938 : VerifiedNonhalting4 := ⟨c3938M,
  GhostNGram.check_neverHalts c3938M c3938S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3938t_closed)⟩
noncomputable def c3939M : Machine 4 := unpackMachine4 2853277217
noncomputable def c3939tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc32f0c8cfd03f70fdf3f40f1c3c403100c3c30f0c403d
noncomputable def c3939tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfcfff3c3cf033f0cfcf3cfc3ff0c3c3030f0c3cf0c00f
noncomputable def c3939t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c3939tl c3939tr
noncomputable def c3939S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3939t⟩
theorem c3939tl_closed : every (GhostNGram.checkLocal c3939M c3939S 1) c3939tl.values = true := by
  decide +kernel
theorem c3939tr_closed : every (GhostNGram.checkLocal c3939M c3939S 1) c3939tr.values = true := by
  decide +kernel
theorem c3939t_closed : every (GhostNGram.checkLocal c3939M c3939S 1) c3939t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c3939tl c3939tr (by decide +kernel) c3939tl_closed c3939tr_closed
noncomputable def c3939 : VerifiedNonhalting4 := ⟨c3939M,
  GhostNGram.check_neverHalts c3939M c3939S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3939t_closed)⟩
noncomputable def c3940M : Machine 4 := unpackMachine4 2853437217
noncomputable def c3940tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c3230fbcfdc3f4cfd30cb0f100f403100c3c3003c40fd
noncomputable def c3940tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f3ffcfc33c3cfcf3ffc3003f3c3c30c3c33f0c0cf
noncomputable def c3940t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 195) c3940tl c3940tr
noncomputable def c3940S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3940t⟩
theorem c3940tl_closed : every (GhostNGram.checkLocal c3940M c3940S 1) c3940tl.values = true := by
  decide +kernel
theorem c3940tr_closed : every (GhostNGram.checkLocal c3940M c3940S 1) c3940tr.values = true := by
  decide +kernel
theorem c3940t_closed : every (GhostNGram.checkLocal c3940M c3940S 1) c3940t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 195) c3940tl c3940tr (by decide +kernel) c3940tl_closed c3940tr_closed
noncomputable def c3940 : VerifiedNonhalting4 := ⟨c3940M,
  GhostNGram.check_neverHalts c3940M c3940S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3940t_closed)⟩
noncomputable def c3941M : Machine 4 := unpackMachine4 2853597217
noncomputable def c3941tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf00330c8cfdf3f4c3e03f70f100f403100c3c3003c70fd
noncomputable def c3941tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfcfff3c3cf033f0cfcf3cfc3ff0c3c3030f0c3cf0c00f
noncomputable def c3941t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15363) c3941tl c3941tr
noncomputable def c3941S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3941t⟩
theorem c3941tl_closed : every (GhostNGram.checkLocal c3941M c3941S 1) c3941tl.values = true := by
  decide +kernel
theorem c3941tr_closed : every (GhostNGram.checkLocal c3941M c3941S 1) c3941tr.values = true := by
  decide +kernel
theorem c3941t_closed : every (GhostNGram.checkLocal c3941M c3941S 1) c3941t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15363) c3941tl c3941tr (by decide +kernel) c3941tl_closed c3941tr_closed
noncomputable def c3941 : VerifiedNonhalting4 := ⟨c3941M,
  GhostNGram.check_neverHalts c3941M c3941S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3941t_closed)⟩
noncomputable def c3942M : Machine 4 := unpackMachine4 2854077217
noncomputable def c3942t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33c3cf0f0cc3e030c00f33f403d03f403100c3c3003c4c32
noncomputable def c3942S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3942t⟩
theorem c3942t_closed : every (GhostNGram.checkLocal c3942M c3942S 1) c3942t.values = true := by
  decide +kernel
noncomputable def c3942 : VerifiedNonhalting4 := ⟨c3942M,
  GhostNGram.check_neverHalts c3942M c3942S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3942t_closed)⟩
noncomputable def c3943M : Machine 4 := unpackMachine4 2854397217
noncomputable def c3943t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33c3cf0f0cc3e030c00f33f403d03f403100c3c3003c4c32
noncomputable def c3943S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3943t⟩
theorem c3943t_closed : every (GhostNGram.checkLocal c3943M c3943S 1) c3943t.values = true := by
  decide +kernel
noncomputable def c3943 : VerifiedNonhalting4 := ⟨c3943M,
  GhostNGram.check_neverHalts c3943M c3943S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3943t_closed)⟩
noncomputable def c3944M : Machine 4 := unpackMachine4 2979357217
noncomputable def c3944t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cf3cf83c33ff4cfd0ff4c3e03c7cf0ffc033000c3c30fcc00fd
noncomputable def c3944S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3944t⟩
theorem c3944t_closed : every (GhostNGram.checkLocal c3944M c3944S 1) c3944t.values = true := by
  decide +kernel
noncomputable def c3944 : VerifiedNonhalting4 := ⟨c3944M,
  GhostNGram.check_neverHalts c3944M c3944S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3944t_closed)⟩
noncomputable def c3945M : Machine 4 := unpackMachine4 3043677217
noncomputable def c3945tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f70fdc0f433dccf7ff00cc7f3000c3c30f3c00f1
noncomputable def c3945tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f0c3cf030ccc30f0cfc230f8ffd0ff73fd3308f3e
noncomputable def c3945t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c3945tl c3945tr
noncomputable def c3945S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3945t⟩
theorem c3945tl_closed : every (GhostNGram.checkLocal c3945M c3945S 1) c3945tl.values = true := by
  decide +kernel
theorem c3945tr_closed : every (GhostNGram.checkLocal c3945M c3945S 1) c3945tr.values = true := by
  decide +kernel
theorem c3945t_closed : every (GhostNGram.checkLocal c3945M c3945S 1) c3945t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c3945tl c3945tr (by decide +kernel) c3945tl_closed c3945tr_closed
noncomputable def c3945 : VerifiedNonhalting4 := ⟨c3945M,
  GhostNGram.check_neverHalts c3945M c3945S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3945t_closed)⟩
noncomputable def c3946M : Machine 4 := unpackMachine4 3043997217
noncomputable def c3946tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfccc40f310ccc733313ccc730313c0c70031000c0f0300c0c7f031
noncomputable def c3946tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc03f430fdc03c7003d003f4ff31ffcc43f3133cc7cf31cfcc400f1
noncomputable def c3946tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 200497) c3946tll c3946tlr
noncomputable def c3946trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3000fc0033cf0bf3c20c0fbf0c20cf0bf0020c008f0023c30b33c2
noncomputable def c3946trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x30f3fc3cff033c03cfc0f3fc3c3f003f03c3f030c03c330f0cc0cf
noncomputable def c3946tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49347) c3946trl c3946trr
noncomputable def c3946t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209149) c3946tl c3946tr
noncomputable def c3946S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c3946t⟩
theorem c3946tll_closed : every (GhostNGram.checkLocal c3946M c3946S 2) c3946tll.values = true := by
  decide +kernel
theorem c3946tlr_closed : every (GhostNGram.checkLocal c3946M c3946S 2) c3946tlr.values = true := by
  decide +kernel
theorem c3946tl_closed : every (GhostNGram.checkLocal c3946M c3946S 2) c3946tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 200497) c3946tll c3946tlr (by decide +kernel) c3946tll_closed c3946tlr_closed
theorem c3946trl_closed : every (GhostNGram.checkLocal c3946M c3946S 2) c3946trl.values = true := by
  decide +kernel
theorem c3946trr_closed : every (GhostNGram.checkLocal c3946M c3946S 2) c3946trr.values = true := by
  decide +kernel
theorem c3946tr_closed : every (GhostNGram.checkLocal c3946M c3946S 2) c3946tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49347) c3946trl c3946trr (by decide +kernel) c3946trl_closed c3946trr_closed
theorem c3946t_closed : every (GhostNGram.checkLocal c3946M c3946S 2) c3946t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209149) c3946tl c3946tr (by decide +kernel) c3946tl_closed c3946tr_closed
noncomputable def c3946 : VerifiedNonhalting4 := ⟨c3946M,
  GhostNGram.check_neverHalts c3946M c3946S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3946t_closed)⟩
noncomputable def c3947M : Machine 4 := unpackMachine4 3045277217
noncomputable def c3947tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcfd03f70fdccf7c3d0cf7f3d03c7ff00cc7f3000c3c30f3c303d
noncomputable def c3947tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfcf333c3cf0f0c0c3330cfc330f8cf23fc8ffd0ff73fdfff4f3e
noncomputable def c3947t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c3947tl c3947tr
noncomputable def c3947S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3947t⟩
theorem c3947tl_closed : every (GhostNGram.checkLocal c3947M c3947S 1) c3947tl.values = true := by
  decide +kernel
theorem c3947tr_closed : every (GhostNGram.checkLocal c3947M c3947S 1) c3947tr.values = true := by
  decide +kernel
theorem c3947t_closed : every (GhostNGram.checkLocal c3947M c3947S 1) c3947t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c3947tl c3947tr (by decide +kernel) c3947tl_closed c3947tr_closed
noncomputable def c3947 : VerifiedNonhalting4 := ⟨c3947M,
  GhostNGram.check_neverHalts c3947M c3947S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3947t_closed)⟩
noncomputable def c3948M : Machine 4 := unpackMachine4 3045597217
noncomputable def c3948tlll : GhostNGram.LocalTree 4 := unpackTree4 3 7 4 10 0x204a4028064318ead5ab72b80000000000c2804000000ca900a0190c6380001dcae24318e003ab72b80000000000018000051200000060090ec680000018024318e1d5ab72b8
noncomputable def c3948tllr : GhostNGram.LocalTree 4 := unpackTree4 3 7 4 9 0x14003a04a752f21600000cc9340000a003a03a5d00002ae4aa0e974bc8760000326350a5cd00000038360c53c000000e0d0000280000c789400014000032a3d
noncomputable def c3948tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 7 43261102593) c3948tlll c3948tllr
noncomputable def c3948tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 7 4 9 0x2976c1d5ae4af5831530756ad5b960c54cad5ab56e50a5db000eb92bd60c54c0000756e50a5e400001dda04297901d72562a10a5e42b5c958a860c54c003ab56e5
noncomputable def c3948tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 7 4 9 0xbc862ad5b97f1d0a5e0ab56b9ec54bc862003b97f1d2f2188756e5fc7429782003ae7b152f221000ee5abf4bc8841d5b96afd2f2212b56e5abf4297821d5ae7b15
noncomputable def c3948tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 7 11671087585577717) c3948tlrl c3948tlrr
noncomputable def c3948tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 7 1424094677621) c3948tll c3948tlr
noncomputable def c3948trll : GhostNGram.LocalTree 4 := unpackTree4 3 7 4 10 0x2f2188756ba3a58297821dcb58a8a0a5e0ab72d62a28bc862003ae8e9600002800654b9080000a1d0252e420014b8332ca0c840000a00000120e2f21d80000068780000a954252e42
noncomputable def c3948trlr : GhostNGram.LocalTree 4 := unpackTree4 3 7 4 9 0xbc18a000033c670000007409480ac0000095425202b0014b80000cd15c000009541d14170a5e08006662b28000000018f141700000074074505c0000000195202b
noncomputable def c3948trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 7 53064814153338518) c3948trll c3948trlr
noncomputable def c3948trrl : GhostNGram.LocalTree 4 := unpackTree4 3 7 4 9 0x29790adcbf84c72f062ab56ad726c297900019964b30a5e40772fe131cbc18a003ab5c9b2f06280001d71ec0052e003a090970014bae4aa2425cbc18a1d5ab5c9b
noncomputable def c3948trrr : GhostNGram.LocalTree 4 := unpackTree4 3 7 4 9 0x29790adcb5450b0014b875cf5b41c0052ead73d6d070a5e40772d5142c0052ead72550db2f0628756e5335cbc18aad5b94cd70014b875c95436c297900019358ef
noncomputable def c3948trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 7 52944371157912791) c3948trrl c3948trrr
noncomputable def c3948tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 7 91122026627179) c3948trl c3948trr
noncomputable def c3948t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 7 91183676293921) c3948tl c3948tr
noncomputable def c3948S : GhostNGram.Certificate 4 := ⟨(unpackWindows 22 3 7 0x15ab721d5b9001dcab72d43b96aad5ae0ead7000eb95ab561d5ab001d5ae4aa15ae4a1d7254aa128740940074000199000ca80001c0000600000), (unpackWindows 8 3 7 0xa5e4178314297825e43b2f218800a5c0000a00000), c3948t⟩
theorem c3948tlll_closed : every (GhostNGram.checkLocal c3948M c3948S 2) c3948tlll.values = true := by
  decide +kernel
theorem c3948tllr_closed : every (GhostNGram.checkLocal c3948M c3948S 2) c3948tllr.values = true := by
  decide +kernel
theorem c3948tll_closed : every (GhostNGram.checkLocal c3948M c3948S 2) c3948tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 7 43261102593) c3948tlll c3948tllr (by decide +kernel) c3948tlll_closed c3948tllr_closed
theorem c3948tlrl_closed : every (GhostNGram.checkLocal c3948M c3948S 2) c3948tlrl.values = true := by
  decide +kernel
theorem c3948tlrr_closed : every (GhostNGram.checkLocal c3948M c3948S 2) c3948tlrr.values = true := by
  decide +kernel
theorem c3948tlr_closed : every (GhostNGram.checkLocal c3948M c3948S 2) c3948tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 7 11671087585577717) c3948tlrl c3948tlrr (by decide +kernel) c3948tlrl_closed c3948tlrr_closed
theorem c3948tl_closed : every (GhostNGram.checkLocal c3948M c3948S 2) c3948tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 7 1424094677621) c3948tll c3948tlr (by decide +kernel) c3948tll_closed c3948tlr_closed
theorem c3948trll_closed : every (GhostNGram.checkLocal c3948M c3948S 2) c3948trll.values = true := by
  decide +kernel
theorem c3948trlr_closed : every (GhostNGram.checkLocal c3948M c3948S 2) c3948trlr.values = true := by
  decide +kernel
theorem c3948trl_closed : every (GhostNGram.checkLocal c3948M c3948S 2) c3948trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 7 53064814153338518) c3948trll c3948trlr (by decide +kernel) c3948trll_closed c3948trlr_closed
theorem c3948trrl_closed : every (GhostNGram.checkLocal c3948M c3948S 2) c3948trrl.values = true := by
  decide +kernel
theorem c3948trrr_closed : every (GhostNGram.checkLocal c3948M c3948S 2) c3948trrr.values = true := by
  decide +kernel
theorem c3948trr_closed : every (GhostNGram.checkLocal c3948M c3948S 2) c3948trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 7 52944371157912791) c3948trrl c3948trrr (by decide +kernel) c3948trrl_closed c3948trrr_closed
theorem c3948tr_closed : every (GhostNGram.checkLocal c3948M c3948S 2) c3948tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 7 91122026627179) c3948trl c3948trr (by decide +kernel) c3948trl_closed c3948trr_closed
theorem c3948t_closed : every (GhostNGram.checkLocal c3948M c3948S 2) c3948t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 7 91183676293921) c3948tl c3948tr (by decide +kernel) c3948tl_closed c3948tr_closed
noncomputable def c3948 : VerifiedNonhalting4 := ⟨c3948M,
  GhostNGram.check_neverHalts c3948M c3948S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3948t_closed)⟩
noncomputable def c3949M : Machine 4 := unpackMachine4 3108317217
noncomputable def c3949t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cf3cf83c30c083fd3ff4c3e03f7ff003c7f3000c3c30f3c0cfd
noncomputable def c3949S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3949t⟩
theorem c3949t_closed : every (GhostNGram.checkLocal c3949M c3949S 1) c3949t.values = true := by
  decide +kernel
noncomputable def c3949 : VerifiedNonhalting4 := ⟨c3949M,
  GhostNGram.check_neverHalts c3949M c3949S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3949t_closed)⟩
noncomputable def c3950M : Machine 4 := unpackMachine4 3108797217
noncomputable def c3950tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33f40f103f7cf000c3c30fcc3ff0
noncomputable def c3950tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c0030f0cc3e3ff40020c08f3e
noncomputable def c3950t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c3950tl c3950tr
noncomputable def c3950S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3950t⟩
theorem c3950tl_closed : every (GhostNGram.checkLocal c3950M c3950S 1) c3950tl.values = true := by
  decide +kernel
theorem c3950tr_closed : every (GhostNGram.checkLocal c3950M c3950S 1) c3950tr.values = true := by
  decide +kernel
theorem c3950t_closed : every (GhostNGram.checkLocal c3950M c3950S 1) c3950t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c3950tl c3950tr (by decide +kernel) c3950tl_closed c3950tr_closed
noncomputable def c3950 : VerifiedNonhalting4 := ⟨c3950M,
  GhostNGram.check_neverHalts c3950M c3950S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3950t_closed)⟩
noncomputable def c3951M : Machine 4 := unpackMachine4 3110077217
noncomputable def c3951t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cf3cf83c30cc83fd3ff4c3e03f7ff003c7f3000c3c30f3c0cfd
noncomputable def c3951S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3951t⟩
theorem c3951t_closed : every (GhostNGram.checkLocal c3951M c3951S 1) c3951t.values = true := by
  decide +kernel
noncomputable def c3951 : VerifiedNonhalting4 := ⟨c3951M,
  GhostNGram.check_neverHalts c3951M c3951S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3951t_closed)⟩
noncomputable def c3952M : Machine 4 := unpackMachine4 3110237217
noncomputable def c3952tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33f40f103f7cf000c3c30fcc3ff0
noncomputable def c3952tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3cf3e0f0c3f23ff433203c8c3e
noncomputable def c3952t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c3952tl c3952tr
noncomputable def c3952S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3952t⟩
theorem c3952tl_closed : every (GhostNGram.checkLocal c3952M c3952S 1) c3952tl.values = true := by
  decide +kernel
theorem c3952tr_closed : every (GhostNGram.checkLocal c3952M c3952S 1) c3952tr.values = true := by
  decide +kernel
theorem c3952t_closed : every (GhostNGram.checkLocal c3952M c3952S 1) c3952t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c3952tl c3952tr (by decide +kernel) c3952tl_closed c3952tr_closed
noncomputable def c3952 : VerifiedNonhalting4 := ⟨c3952M,
  GhostNGram.check_neverHalts c3952M c3952S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3952t_closed)⟩
noncomputable def c3953M : Machine 4 := unpackMachine4 3171357217
noncomputable def c3953t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3c3030f0cf3e3ff4c3e000ccfd03c40fdf3c0030f0c3f30ffc03fd
noncomputable def c3953S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3953t⟩
theorem c3953t_closed : every (GhostNGram.checkLocal c3953M c3953S 1) c3953t.values = true := by
  decide +kernel
noncomputable def c3953 : VerifiedNonhalting4 := ⟨c3953M,
  GhostNGram.check_neverHalts c3953M c3953S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3953t_closed)⟩
noncomputable def c3954M : Machine 4 := unpackMachine4 3299357277
noncomputable def c3954tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f70f103f70fd3333ccc00c0c30f0c00f1
noncomputable def c3954tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3c3cfcf3cfcfcfccff3c0f8c3e0fcfff3
noncomputable def c3954t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c3954tl c3954tr
noncomputable def c3954S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3954t⟩
theorem c3954tl_closed : every (GhostNGram.checkLocal c3954M c3954S 1) c3954tl.values = true := by
  decide +kernel
theorem c3954tr_closed : every (GhostNGram.checkLocal c3954M c3954S 1) c3954tr.values = true := by
  decide +kernel
theorem c3954t_closed : every (GhostNGram.checkLocal c3954M c3954S 1) c3954t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c3954tl c3954tr (by decide +kernel) c3954tl_closed c3954tr_closed
noncomputable def c3954 : VerifiedNonhalting4 := ⟨c3954M,
  GhostNGram.check_neverHalts c3954M c3954S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3954t_closed)⟩
noncomputable def c3955M : Machine 4 := unpackMachine4 3299357397
noncomputable def c3955t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3cc3e0fcc30f03c40fd00c3c303330cfd
noncomputable def c3955S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3955t⟩
theorem c3955t_closed : every (GhostNGram.checkLocal c3955M c3955S 1) c3955t.values = true := by
  decide +kernel
noncomputable def c3955 : VerifiedNonhalting4 := ⟨c3955M,
  GhostNGram.check_neverHalts c3955M c3955S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3955t_closed)⟩
noncomputable def c3956M : Machine 4 := unpackMachine4 3299357477
noncomputable def c3956tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33f40fdc3f7cfc00c3c3033f00f1
noncomputable def c3956tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3c3cf3f3cff330fbc3e0fcfff3
noncomputable def c3956t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c3956tl c3956tr
noncomputable def c3956S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3956t⟩
theorem c3956tl_closed : every (GhostNGram.checkLocal c3956M c3956S 1) c3956tl.values = true := by
  decide +kernel
theorem c3956tr_closed : every (GhostNGram.checkLocal c3956M c3956S 1) c3956tr.values = true := by
  decide +kernel
theorem c3956t_closed : every (GhostNGram.checkLocal c3956M c3956S 1) c3956t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c3956tl c3956tr (by decide +kernel) c3956tl_closed c3956tr_closed
noncomputable def c3956 : VerifiedNonhalting4 := ⟨c3956M,
  GhostNGram.check_neverHalts c3956M c3956S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3956t_closed)⟩
noncomputable def c3957M : Machine 4 := unpackMachine4 3491517217
noncomputable def c3957tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3f4c02c3f703d03f4cfd33c40f1c3c7c3000c3030c0c7cf1
noncomputable def c3957tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f3ffcf0f3cccff33f3cfffcf3f33fcfcf3f0f8cf30fcfc0f
noncomputable def c3957t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c3957tl c3957tr
noncomputable def c3957S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3957t⟩
theorem c3957tl_closed : every (GhostNGram.checkLocal c3957M c3957S 1) c3957tl.values = true := by
  decide +kernel
theorem c3957tr_closed : every (GhostNGram.checkLocal c3957M c3957S 1) c3957tr.values = true := by
  decide +kernel
theorem c3957t_closed : every (GhostNGram.checkLocal c3957M c3957S 1) c3957t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c3957tl c3957tr (by decide +kernel) c3957tl_closed c3957tr_closed
noncomputable def c3957 : VerifiedNonhalting4 := ⟨c3957M,
  GhostNGram.check_neverHalts c3957M c3957S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3957t_closed)⟩
noncomputable def c3958M : Machine 4 := unpackMachine4 3491677217
noncomputable def c3958tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3008c3ec3f4cfdf3f70f1c0f703100c3c3003c40fd
noncomputable def c3958tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f3ffcff33c3cfcf3fff3f03f3f3f3cc3f33fccccf
noncomputable def c3958t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3315) c3958tl c3958tr
noncomputable def c3958S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3958t⟩
theorem c3958tl_closed : every (GhostNGram.checkLocal c3958M c3958S 1) c3958tl.values = true := by
  decide +kernel
theorem c3958tr_closed : every (GhostNGram.checkLocal c3958M c3958S 1) c3958tr.values = true := by
  decide +kernel
theorem c3958t_closed : every (GhostNGram.checkLocal c3958M c3958S 1) c3958t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3315) c3958tl c3958tr (by decide +kernel) c3958tl_closed c3958tr_closed
noncomputable def c3958 : VerifiedNonhalting4 := ⟨c3958M,
  GhostNGram.check_neverHalts c3958M c3958S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3958t_closed)⟩
noncomputable def c3959M : Machine 4 := unpackMachine4 3491837217
noncomputable def c3959tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3002300bcfdc3f4cfd000b0f1c0f703100c3c3003c40fd
noncomputable def c3959tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfcfff3c3cf333fccfcf3cff3ffcc3f333cfcf3cfcfc0f
noncomputable def c3959t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c3959tl c3959tr
noncomputable def c3959S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3959t⟩
theorem c3959tl_closed : every (GhostNGram.checkLocal c3959M c3959S 1) c3959tl.values = true := by
  decide +kernel
theorem c3959tr_closed : every (GhostNGram.checkLocal c3959M c3959S 1) c3959tr.values = true := by
  decide +kernel
theorem c3959t_closed : every (GhostNGram.checkLocal c3959M c3959S 1) c3959t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c3959tl c3959tr (by decide +kernel) c3959tl_closed c3959tr_closed
noncomputable def c3959 : VerifiedNonhalting4 := ⟨c3959M,
  GhostNGram.check_neverHalts c3959M c3959S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3959t_closed)⟩
noncomputable def c3960M : Machine 4 := unpackMachine4 3491997217
noncomputable def c3960tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc0ccc333008cfdf3f4c3e03f70f1c0f703100c3c3003c70fd
noncomputable def c3960tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfcfff3c3cf333fccfcf3cff3ffcc3f333cfcf3cfcfc0f
noncomputable def c3960t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15411) c3960tl c3960tr
noncomputable def c3960S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3960t⟩
theorem c3960tl_closed : every (GhostNGram.checkLocal c3960M c3960S 1) c3960tl.values = true := by
  decide +kernel
theorem c3960tr_closed : every (GhostNGram.checkLocal c3960M c3960S 1) c3960tr.values = true := by
  decide +kernel
theorem c3960t_closed : every (GhostNGram.checkLocal c3960M c3960S 1) c3960t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15411) c3960tl c3960tr (by decide +kernel) c3960tl_closed c3960tr_closed
noncomputable def c3960 : VerifiedNonhalting4 := ⟨c3960M,
  GhostNGram.check_neverHalts c3960M c3960S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3960t_closed)⟩
noncomputable def c3961M : Machine 4 := unpackMachine4 3492477217
noncomputable def c3961tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30f80f3f3f70fd33f4c02c0f70f100f703100c3c3003c40fd
noncomputable def c3961tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f3ffcf0f3cccff33f3cf303cff3ffcc3f333cfcf3cfcfc0f
noncomputable def c3961t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12531) c3961tl c3961tr
noncomputable def c3961S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3961t⟩
theorem c3961tl_closed : every (GhostNGram.checkLocal c3961M c3961S 1) c3961tl.values = true := by
  decide +kernel
theorem c3961tr_closed : every (GhostNGram.checkLocal c3961M c3961S 1) c3961tr.values = true := by
  decide +kernel
theorem c3961t_closed : every (GhostNGram.checkLocal c3961M c3961S 1) c3961t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12531) c3961tl c3961tr (by decide +kernel) c3961tl_closed c3961tr_closed
noncomputable def c3961 : VerifiedNonhalting4 := ⟨c3961M,
  GhostNGram.check_neverHalts c3961M c3961S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3961t_closed)⟩
noncomputable def c3962M : Machine 4 := unpackMachine4 3492637217
noncomputable def c3962tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfb03ef3f70fd33f4c02c0f40f1c3c7c3000c0c30c0c40fd
noncomputable def c3962tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfcfff3c3cf333fccfcf3cff3ffcc3f333cfcf3cfcfc0f
noncomputable def c3962t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c3962tl c3962tr
noncomputable def c3962S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3962t⟩
theorem c3962tl_closed : every (GhostNGram.checkLocal c3962M c3962S 1) c3962tl.values = true := by
  decide +kernel
theorem c3962tr_closed : every (GhostNGram.checkLocal c3962M c3962S 1) c3962tr.values = true := by
  decide +kernel
theorem c3962t_closed : every (GhostNGram.checkLocal c3962M c3962S 1) c3962t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c3962tl c3962tr (by decide +kernel) c3962tl_closed c3962tr_closed
noncomputable def c3962 : VerifiedNonhalting4 := ⟨c3962M,
  GhostNGram.check_neverHalts c3962M c3962S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3962t_closed)⟩
noncomputable def c3963M : Machine 4 := unpackMachine4 3492797217
noncomputable def c3963tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30f8cf3f3f70fd33f4c02c0f40f1c3c403100c3c30c0c40fd
noncomputable def c3963tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfcfff3c3cf333fccfcf3c00fc03cff30fcf3f3ffcfc0f
noncomputable def c3963t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15603) c3963tl c3963tr
noncomputable def c3963S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3963t⟩
theorem c3963tl_closed : every (GhostNGram.checkLocal c3963M c3963S 1) c3963tl.values = true := by
  decide +kernel
theorem c3963tr_closed : every (GhostNGram.checkLocal c3963M c3963S 1) c3963tr.values = true := by
  decide +kernel
theorem c3963t_closed : every (GhostNGram.checkLocal c3963M c3963S 1) c3963t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15603) c3963tl c3963tr (by decide +kernel) c3963tl_closed c3963tr_closed
noncomputable def c3963 : VerifiedNonhalting4 := ⟨c3963M,
  GhostNGram.check_neverHalts c3963M c3963S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3963t_closed)⟩
noncomputable def c3964M : Machine 4 := unpackMachine4 3493117217
noncomputable def c3964tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30c8c3ec3f4cfdf3f70f1c0f703100c3c3003c40fd
noncomputable def c3964tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f3ffcff33c3cfcf3fff3f03f3f3f3cc3f33fccccf
noncomputable def c3964t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3315) c3964tl c3964tr
noncomputable def c3964S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3964t⟩
theorem c3964tl_closed : every (GhostNGram.checkLocal c3964M c3964S 1) c3964tl.values = true := by
  decide +kernel
theorem c3964tr_closed : every (GhostNGram.checkLocal c3964M c3964S 1) c3964tr.values = true := by
  decide +kernel
theorem c3964t_closed : every (GhostNGram.checkLocal c3964M c3964S 1) c3964t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3315) c3964tl c3964tr (by decide +kernel) c3964tl_closed c3964tr_closed
noncomputable def c3964 : VerifiedNonhalting4 := ⟨c3964M,
  GhostNGram.check_neverHalts c3964M c3964S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3964t_closed)⟩
noncomputable def c3965M : Machine 4 := unpackMachine4 3493277217
noncomputable def c3965tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc32f0c8cfd03f70fdf3f40f1c3c703100c3c30f0c703d
noncomputable def c3965tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfcfff3c3cf333fccfcf3cff3ffcc3f333cfcf3cfcfc0f
noncomputable def c3965t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c3965tl c3965tr
noncomputable def c3965S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3965t⟩
theorem c3965tl_closed : every (GhostNGram.checkLocal c3965M c3965S 1) c3965tl.values = true := by
  decide +kernel
theorem c3965tr_closed : every (GhostNGram.checkLocal c3965M c3965S 1) c3965tr.values = true := by
  decide +kernel
theorem c3965t_closed : every (GhostNGram.checkLocal c3965M c3965S 1) c3965t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c3965tl c3965tr (by decide +kernel) c3965tl_closed c3965tr_closed
noncomputable def c3965 : VerifiedNonhalting4 := ⟨c3965M,
  GhostNGram.check_neverHalts c3965M c3965S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3965t_closed)⟩
noncomputable def c3966M : Machine 4 := unpackMachine4 3493437217
noncomputable def c3966tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c3230fbcfdc3f4cfd30cb0f1c0f703100c3c3003c40fd
noncomputable def c3966tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f3ffcff33c3cfcf3fff3f03f3f3f3cc3f33fccccf
noncomputable def c3966t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3315) c3966tl c3966tr
noncomputable def c3966S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3966t⟩
theorem c3966tl_closed : every (GhostNGram.checkLocal c3966M c3966S 1) c3966tl.values = true := by
  decide +kernel
theorem c3966tr_closed : every (GhostNGram.checkLocal c3966M c3966S 1) c3966tr.values = true := by
  decide +kernel
theorem c3966t_closed : every (GhostNGram.checkLocal c3966M c3966S 1) c3966t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3315) c3966tl c3966tr (by decide +kernel) c3966tl_closed c3966tr_closed
noncomputable def c3966 : VerifiedNonhalting4 := ⟨c3966M,
  GhostNGram.check_neverHalts c3966M c3966S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3966t_closed)⟩
noncomputable def c3967M : Machine 4 := unpackMachine4 3493597217
noncomputable def c3967tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3ef0cfcfdc3f4cfd30cb0f1c0f703100c3c3003c40fd
noncomputable def c3967tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f3ffcff33c3cfcf3fff3f03f3f3f3cc3f33fccccf
noncomputable def c3967t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3315) c3967tl c3967tr
noncomputable def c3967S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3967t⟩
theorem c3967tl_closed : every (GhostNGram.checkLocal c3967M c3967S 1) c3967tl.values = true := by
  decide +kernel
theorem c3967tr_closed : every (GhostNGram.checkLocal c3967M c3967S 1) c3967tr.values = true := by
  decide +kernel
theorem c3967t_closed : every (GhostNGram.checkLocal c3967M c3967S 1) c3967t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3315) c3967tl c3967tr (by decide +kernel) c3967tl_closed c3967tr_closed
noncomputable def c3967 : VerifiedNonhalting4 := ⟨c3967M,
  GhostNGram.check_neverHalts c3967M c3967S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3967t_closed)⟩
noncomputable def c3968M : Machine 4 := unpackMachine4 3494077217
noncomputable def c3968tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30c8c3ec3f4cfdf3f70f1c0f703100c3c3003c40fd
noncomputable def c3968tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f3ffcff33c3cfcf3fff3f03f3f3f3cc3f33fccccf
noncomputable def c3968t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3315) c3968tl c3968tr
noncomputable def c3968S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3968t⟩
theorem c3968tl_closed : every (GhostNGram.checkLocal c3968M c3968S 1) c3968tl.values = true := by
  decide +kernel
theorem c3968tr_closed : every (GhostNGram.checkLocal c3968M c3968S 1) c3968tr.values = true := by
  decide +kernel
theorem c3968t_closed : every (GhostNGram.checkLocal c3968M c3968S 1) c3968t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3315) c3968tl c3968tr (by decide +kernel) c3968tl_closed c3968tr_closed
noncomputable def c3968 : VerifiedNonhalting4 := ⟨c3968M,
  GhostNGram.check_neverHalts c3968M c3968S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3968t_closed)⟩
noncomputable def c3969M : Machine 4 := unpackMachine4 3494397217
noncomputable def c3969tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30f330f80f3f3f70fd33f4c32c0f70f100f703100c3c3003c40fd
noncomputable def c3969tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fcfcf3cfcff33f0cf333c3cff03fff3303f3f3f3cc3f33fcc0cf
noncomputable def c3969t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3315) c3969tl c3969tr
noncomputable def c3969S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3969t⟩
theorem c3969tl_closed : every (GhostNGram.checkLocal c3969M c3969S 1) c3969tl.values = true := by
  decide +kernel
theorem c3969tr_closed : every (GhostNGram.checkLocal c3969M c3969S 1) c3969tr.values = true := by
  decide +kernel
theorem c3969t_closed : every (GhostNGram.checkLocal c3969M c3969S 1) c3969t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3315) c3969tl c3969tr (by decide +kernel) c3969tl_closed c3969tr_closed
noncomputable def c3969 : VerifiedNonhalting4 := ⟨c3969M,
  GhostNGram.check_neverHalts c3969M c3969S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3969t_closed)⟩
noncomputable def c3970M : Machine 4 := unpackMachine4 3619357257
noncomputable def c3970tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xc3f4c0fdf03f7c03d003c40ff1003f43fcc3cf300fcc3c33000303c0c00ff00cf30ffcc
noncomputable def c3970tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xf3c3ff33ffccf3f300fcc33f303fcc3ffe0c0f833fe33ff4c3fdf0ff40ffdf3ff4f0f3
noncomputable def c3970t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1021) c3970tl c3970tr
noncomputable def c3970S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c3970t⟩
theorem c3970tl_closed : every (GhostNGram.checkLocal c3970M c3970S 2) c3970tl.values = true := by
  decide +kernel
theorem c3970tr_closed : every (GhostNGram.checkLocal c3970M c3970S 2) c3970tr.values = true := by
  decide +kernel
theorem c3970t_closed : every (GhostNGram.checkLocal c3970M c3970S 2) c3970t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1021) c3970tl c3970tr (by decide +kernel) c3970tl_closed c3970tr_closed
noncomputable def c3970 : VerifiedNonhalting4 := ⟨c3970M,
  GhostNGram.check_neverHalts c3970M c3970S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3970t_closed)⟩
noncomputable def c3971M : Machine 4 := unpackMachine4 3619357297
noncomputable def c3971tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xa7bae69534800f73ad4d200000e3400000032810000fb8ca0400280039a5015201be97005480f75d0015373dd7400000df71800000000060005480001800000b7dc600054dd6fa5c
noncomputable def c3971tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0xa9a0007bc32a687b9ef0ca9a000383f000001beecc0005d6fbb32a687bae0fc002adf748e000001cd85c002800048e0018000df340061eeb7cd000a37dd2380005d73617
noncomputable def c3971t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1325094892461) c3971tl c3971tr
noncomputable def c3971S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0xb7dc6fbdcf701ef75bc0379eeb3dce001c0018000), (unpackWindows 4 3 5 0x2a6802a40028000), c3971t⟩
theorem c3971tl_closed : every (GhostNGram.checkLocal c3971M c3971S 2) c3971tl.values = true := by
  decide +kernel
theorem c3971tr_closed : every (GhostNGram.checkLocal c3971M c3971S 2) c3971tr.values = true := by
  decide +kernel
theorem c3971t_closed : every (GhostNGram.checkLocal c3971M c3971S 2) c3971t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1325094892461) c3971tl c3971tr (by decide +kernel) c3971tl_closed c3971tr_closed
noncomputable def c3971 : VerifiedNonhalting4 := ⟨c3971M,
  GhostNGram.check_neverHalts c3971M c3971S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3971t_closed)⟩
noncomputable def c3972M : Machine 4 := unpackMachine4 3619357357
noncomputable def c3972tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf4c3d03c7cccff303f1f0303f0ffc3f3000c3c30f3c3f0c
noncomputable def c3972tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcf0f3c0f333f8ffe0fccffd30f8cfd3cf40fd0ff4f3e
noncomputable def c3972t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c3972tl c3972tr
noncomputable def c3972S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3972t⟩
theorem c3972tl_closed : every (GhostNGram.checkLocal c3972M c3972S 1) c3972tl.values = true := by
  decide +kernel
theorem c3972tr_closed : every (GhostNGram.checkLocal c3972M c3972S 1) c3972tr.values = true := by
  decide +kernel
theorem c3972t_closed : every (GhostNGram.checkLocal c3972M c3972S 1) c3972t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c3972tl c3972tr (by decide +kernel) c3972tl_closed c3972tr_closed
noncomputable def c3972 : VerifiedNonhalting4 := ⟨c3972M,
  GhostNGram.check_neverHalts c3972M c3972S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3972t_closed)⟩
noncomputable def c3973M : Machine 4 := unpackMachine4 3619357377
noncomputable def c3973tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc7cccff300f10fc3ff000c3c30f3c3c0c
noncomputable def c3973tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf33f8ffe0fccc3e33f43fd3ff4f3e
noncomputable def c3973t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c3973tl c3973tr
noncomputable def c3973S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3973t⟩
theorem c3973tl_closed : every (GhostNGram.checkLocal c3973M c3973S 1) c3973tl.values = true := by
  decide +kernel
theorem c3973tr_closed : every (GhostNGram.checkLocal c3973M c3973S 1) c3973tr.values = true := by
  decide +kernel
theorem c3973t_closed : every (GhostNGram.checkLocal c3973M c3973S 1) c3973t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c3973tl c3973tr (by decide +kernel) c3973tl_closed c3973tr_closed
noncomputable def c3973 : VerifiedNonhalting4 := ⟨c3973M,
  GhostNGram.check_neverHalts c3973M c3973S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3973t_closed)⟩
noncomputable def c3974M : Machine 4 := unpackMachine4 3619357457
noncomputable def c3974tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3fc7c03d0fff0fffc003c433fc3cff00ff0000c0f0303c3f00ffc
noncomputable def c3974tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33fd3cff403fd30ff7c3fd0c3f4f0fd003f4c0fdf03f7f0fd
noncomputable def c3974tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258109) c3974tll c3974tlr
noncomputable def c3974trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf0f300fcc303e0cff83ffe0fff4fffd03ff4cffdf3ff7fffd
noncomputable def c3974trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3fcf3ff3c33cf3cf3c0fcf3ffccf0cf3cfcc0ff30ffcc03cf
noncomputable def c3974tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13299) c3974trl c3974trr
noncomputable def c3974t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259069) c3974tl c3974tr
noncomputable def c3974S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c3974t⟩
theorem c3974tll_closed : every (GhostNGram.checkLocal c3974M c3974S 2) c3974tll.values = true := by
  decide +kernel
theorem c3974tlr_closed : every (GhostNGram.checkLocal c3974M c3974S 2) c3974tlr.values = true := by
  decide +kernel
theorem c3974tl_closed : every (GhostNGram.checkLocal c3974M c3974S 2) c3974tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258109) c3974tll c3974tlr (by decide +kernel) c3974tll_closed c3974tlr_closed
theorem c3974trl_closed : every (GhostNGram.checkLocal c3974M c3974S 2) c3974trl.values = true := by
  decide +kernel
theorem c3974trr_closed : every (GhostNGram.checkLocal c3974M c3974S 2) c3974trr.values = true := by
  decide +kernel
theorem c3974tr_closed : every (GhostNGram.checkLocal c3974M c3974S 2) c3974tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13299) c3974trl c3974trr (by decide +kernel) c3974trl_closed c3974trr_closed
theorem c3974t_closed : every (GhostNGram.checkLocal c3974M c3974S 2) c3974t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259069) c3974tl c3974tr (by decide +kernel) c3974tl_closed c3974tr_closed
noncomputable def c3974 : VerifiedNonhalting4 := ⟨c3974M,
  GhostNGram.check_neverHalts c3974M c3974S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3974t_closed)⟩
noncomputable def c3975M : Machine 4 := unpackMachine4 3619357497
noncomputable def c3975tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x12bb000079d000a000e69400000032810000fc8ca05358000038d015207e56b005480f95d4000000006000548000180000037e4600054806fae4
noncomputable def c3975tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x2a56003ed9ca9a8007cc32a56003f36ca958007b67000001cd85c000006fcb30018000df34002800048e000a37e5238a9a800383f
noncomputable def c3975t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1287148013501) c3975tl c3975tr
noncomputable def c3975S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x6fc806f001e001c0018000), (unpackWindows 5 3 5 0x15352a5602a40028000), c3975t⟩
theorem c3975tl_closed : every (GhostNGram.checkLocal c3975M c3975S 2) c3975tl.values = true := by
  decide +kernel
theorem c3975tr_closed : every (GhostNGram.checkLocal c3975M c3975S 2) c3975tr.values = true := by
  decide +kernel
theorem c3975t_closed : every (GhostNGram.checkLocal c3975M c3975S 2) c3975t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1287148013501) c3975tl c3975tr (by decide +kernel) c3975tl_closed c3975tr_closed
noncomputable def c3975 : VerifiedNonhalting4 := ⟨c3975M,
  GhostNGram.check_neverHalts c3975M c3975S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3975t_closed)⟩
noncomputable def c3976M : Machine 4 := unpackMachine4 3619357577
noncomputable def c3976t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3cffe0fccc3e33f43fd33f83f1fff00f1f0f0030f0c03f0f3f00fd
noncomputable def c3976S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3976t⟩
theorem c3976t_closed : every (GhostNGram.checkLocal c3976M c3976S 1) c3976t.values = true := by
  decide +kernel
noncomputable def c3976 : VerifiedNonhalting4 := ⟨c3976M,
  GhostNGram.check_neverHalts c3976M c3976S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3976t_closed)⟩
noncomputable def c3977M : Machine 4 := unpackMachine4 3683357257
noncomputable def c3977tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3fdf0ff7c0fdf00f400fd0c3f4ffcc003c4f0cc000c0f0303cf300ff1
noncomputable def c3977tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3cf03f3c0ff300fccf3f33ffcc33fe0fff83ffd03ff7cffd0c0f8f0f3
noncomputable def c3977t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13309) c3977tl c3977tr
noncomputable def c3977S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c3977t⟩
theorem c3977tl_closed : every (GhostNGram.checkLocal c3977M c3977S 2) c3977tl.values = true := by
  decide +kernel
theorem c3977tr_closed : every (GhostNGram.checkLocal c3977M c3977S 2) c3977tr.values = true := by
  decide +kernel
theorem c3977t_closed : every (GhostNGram.checkLocal c3977M c3977S 2) c3977t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13309) c3977tl c3977tr (by decide +kernel) c3977tl_closed c3977tr_closed
noncomputable def c3977 : VerifiedNonhalting4 := ⟨c3977M,
  GhostNGram.check_neverHalts c3977M c3977S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3977t_closed)⟩
noncomputable def c3978M : Machine 4 := unpackMachine4 3683357277
noncomputable def c3978tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xca066c980036449b2638a59126c9a6296440166000d8f00598e2963c0000000060005380001809b0e0000600059a62963c
noncomputable def c3978tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xb360e298cd001438a5f1400526297c5000a38a6335936000389d000097d4a04002800389d2cd8000e27400500037c5
noncomputable def c3978tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 14635649) c3978tll c3978tlr
noncomputable def c3978trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x64d914c6698b3600719a664d801c6698b3645319a6000a0000e38b36000038e000a98a6334b3626298cd64d898a6335936000038e
noncomputable def c3978trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x26c9c5314b3016601c52ce6c980714b3016714c52cc000006faab000b14be7580000071517000114c545c000452faab
noncomputable def c3978tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 671545814) c3978trl c3978trr
noncomputable def c3978t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1732497283277) c3978tl c3978tr
noncomputable def c3978S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0x8a6201c6297806f4c5238a40018000), (unpackWindows 6 3 5 0x26c980b364d859b00028000), c3978t⟩
theorem c3978tll_closed : every (GhostNGram.checkLocal c3978M c3978S 2) c3978tll.values = true := by
  decide +kernel
theorem c3978tlr_closed : every (GhostNGram.checkLocal c3978M c3978S 2) c3978tlr.values = true := by
  decide +kernel
theorem c3978tl_closed : every (GhostNGram.checkLocal c3978M c3978S 2) c3978tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 14635649) c3978tll c3978tlr (by decide +kernel) c3978tll_closed c3978tlr_closed
theorem c3978trl_closed : every (GhostNGram.checkLocal c3978M c3978S 2) c3978trl.values = true := by
  decide +kernel
theorem c3978trr_closed : every (GhostNGram.checkLocal c3978M c3978S 2) c3978trr.values = true := by
  decide +kernel
theorem c3978tr_closed : every (GhostNGram.checkLocal c3978M c3978S 2) c3978tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 671545814) c3978trl c3978trr (by decide +kernel) c3978trl_closed c3978trr_closed
theorem c3978t_closed : every (GhostNGram.checkLocal c3978M c3978S 2) c3978t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1732497283277) c3978tl c3978tr (by decide +kernel) c3978tl_closed c3978tr_closed
noncomputable def c3978 : VerifiedNonhalting4 := ⟨c3978M,
  GhostNGram.check_neverHalts c3978M c3978S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3978t_closed)⟩
noncomputable def c3979M : Machine 4 := unpackMachine4 3683357397
noncomputable def c3979tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x30fd003f700fd3ffc43ff1cffc7fff1f03c400f1303c4f0cc000c0f030fc3300ff1
noncomputable def c3979tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3c3cf00f3cc3cf3cc3c330fccc3ff30f30fcff3fe00fcc33fe0c0fb303e3cffbc3f3
noncomputable def c3979t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209149) c3979tl c3979tr
noncomputable def c3979S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0x3f3f30fc300), c3979t⟩
theorem c3979tl_closed : every (GhostNGram.checkLocal c3979M c3979S 2) c3979tl.values = true := by
  decide +kernel
theorem c3979tr_closed : every (GhostNGram.checkLocal c3979M c3979S 2) c3979tr.values = true := by
  decide +kernel
theorem c3979t_closed : every (GhostNGram.checkLocal c3979M c3979S 2) c3979t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209149) c3979tl c3979tr (by decide +kernel) c3979tl_closed c3979tr_closed
noncomputable def c3979 : VerifiedNonhalting4 := ⟨c3979M,
  GhostNGram.check_neverHalts c3979M c3979S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3979t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part175
