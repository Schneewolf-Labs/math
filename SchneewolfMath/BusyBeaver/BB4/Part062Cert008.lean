import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part062
noncomputable def c706M : Machine 4 := unpackMachine4 23068317427
noncomputable def c706tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cf3fc030f3c3c0303cc00003c00fc003c0
noncomputable def c706tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0f40310cc4c3d0ff0ffc03f0cfcf3f3ffc
noncomputable def c706tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16188) c706tll c706tlr
noncomputable def c706trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30383f23fc800e0cc8f32fcf403230c8cf2
noncomputable def c706trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cffff380ff33fc3ce0c38f0efc38fce
noncomputable def c706tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15374) c706trl c706trr
noncomputable def c706t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3901) c706tl c706tr
noncomputable def c706S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c706t⟩
theorem c706tll_closed : every (GhostNGram.checkLocal c706M c706S 1) c706tll.values = true := by
  decide +kernel
theorem c706tlr_closed : every (GhostNGram.checkLocal c706M c706S 1) c706tlr.values = true := by
  decide +kernel
theorem c706tl_closed : every (GhostNGram.checkLocal c706M c706S 1) c706tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16188) c706tll c706tlr (by decide +kernel) c706tll_closed c706tlr_closed
theorem c706trl_closed : every (GhostNGram.checkLocal c706M c706S 1) c706trl.values = true := by
  decide +kernel
theorem c706trr_closed : every (GhostNGram.checkLocal c706M c706S 1) c706trr.values = true := by
  decide +kernel
theorem c706tr_closed : every (GhostNGram.checkLocal c706M c706S 1) c706tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15374) c706trl c706trr (by decide +kernel) c706trl_closed c706trr_closed
theorem c706t_closed : every (GhostNGram.checkLocal c706M c706S 1) c706t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3901) c706tl c706tr (by decide +kernel) c706tl_closed c706tr_closed
noncomputable def c706 : VerifiedNonhalting4 := ⟨c706M,
  GhostNGram.check_neverHalts c706M c706S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c706t_closed)⟩
noncomputable def c707M : Machine 4 := unpackMachine4 23077917427
noncomputable def c707tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfff0031f3f03fc3ff3c3c03f03c00003c0030f0cfc
noncomputable def c707tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ffcff3ffbffe03fc3f23fc8c3230f7c3d33c83fe
noncomputable def c707t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c707tl c707tr
noncomputable def c707S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c707t⟩
theorem c707tl_closed : every (GhostNGram.checkLocal c707M c707S 1) c707tl.values = true := by
  decide +kernel
theorem c707tr_closed : every (GhostNGram.checkLocal c707M c707S 1) c707tr.values = true := by
  decide +kernel
theorem c707t_closed : every (GhostNGram.checkLocal c707M c707S 1) c707t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c707tl c707tr (by decide +kernel) c707tl_closed c707tr_closed
noncomputable def c707 : VerifiedNonhalting4 := ⟨c707M,
  GhostNGram.check_neverHalts c707M c707S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c707t_closed)⟩
noncomputable def c708M : Machine 4 := unpackMachine4 23081117427
noncomputable def c708tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x33f4c3df0f40313ff3ffc0cc7cfc03f0cfc30f0000f0003c0f0f03fc
noncomputable def c708tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fff0ffcfff33ffffe03ffcff0ff83f23fc8c323ff7ffd33c8ffe
noncomputable def c708t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c708tl c708tr
noncomputable def c708S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c708t⟩
theorem c708tl_closed : every (GhostNGram.checkLocal c708M c708S 1) c708tl.values = true := by
  decide +kernel
theorem c708tr_closed : every (GhostNGram.checkLocal c708M c708S 1) c708tr.values = true := by
  decide +kernel
theorem c708t_closed : every (GhostNGram.checkLocal c708M c708S 1) c708t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c708tl c708tr (by decide +kernel) c708tl_closed c708tr_closed
noncomputable def c708 : VerifiedNonhalting4 := ⟨c708M,
  GhostNGram.check_neverHalts c708M c708S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c708t_closed)⟩
noncomputable def c709M : Machine 4 := unpackMachine4 23084317427
noncomputable def c709tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcc4c3dfff03fc3ff003133f3c3c03f03c00003c0030f3cfc
noncomputable def c709tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33ffcfffff83fe3ff80ff33f8ff2f0f8cf230cbc320fcbcfe
noncomputable def c709t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c709tl c709tr
noncomputable def c709S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c709t⟩
theorem c709tl_closed : every (GhostNGram.checkLocal c709M c709S 1) c709tl.values = true := by
  decide +kernel
theorem c709tr_closed : every (GhostNGram.checkLocal c709M c709S 1) c709tr.values = true := by
  decide +kernel
theorem c709t_closed : every (GhostNGram.checkLocal c709M c709S 1) c709t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c709tl c709tr (by decide +kernel) c709tl_closed c709tr_closed
noncomputable def c709 : VerifiedNonhalting4 := ⟨c709M,
  GhostNGram.check_neverHalts c709M c709S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c709t_closed)⟩
noncomputable def c710M : Machine 4 := unpackMachine4 23087517427
noncomputable def c710tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x310cc4ffcf3f03fcfff3c3c03f03c00003c0030f0cfc
noncomputable def c710tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffffffccfffff80fff3fcff20ff8cf2f0f4c320fc8ffe
noncomputable def c710t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c710tl c710tr
noncomputable def c710S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c710t⟩
theorem c710tl_closed : every (GhostNGram.checkLocal c710M c710S 1) c710tl.values = true := by
  decide +kernel
theorem c710tr_closed : every (GhostNGram.checkLocal c710M c710S 1) c710tr.values = true := by
  decide +kernel
theorem c710t_closed : every (GhostNGram.checkLocal c710M c710S 1) c710t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c710tl c710tr (by decide +kernel) c710tl_closed c710tr_closed
noncomputable def c710 : VerifiedNonhalting4 := ⟨c710M,
  GhostNGram.check_neverHalts c710M c710S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c710t_closed)⟩
noncomputable def c711M : Machine 4 := unpackMachine4 23093917427
noncomputable def c711tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfff0031f3f03fc3ff3c3c03f03c00003c0030f0cfc
noncomputable def c711tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ffcff3ffbffe03fc3f23fc8c3230f7c3d33c83fe
noncomputable def c711t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c711tl c711tr
noncomputable def c711S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c711t⟩
theorem c711tl_closed : every (GhostNGram.checkLocal c711M c711S 1) c711tl.values = true := by
  decide +kernel
theorem c711tr_closed : every (GhostNGram.checkLocal c711M c711S 1) c711tr.values = true := by
  decide +kernel
theorem c711t_closed : every (GhostNGram.checkLocal c711M c711S 1) c711t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c711tl c711tr (by decide +kernel) c711tl_closed c711tr_closed
noncomputable def c711 : VerifiedNonhalting4 := ⟨c711M,
  GhostNGram.check_neverHalts c711M c711S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c711t_closed)⟩
noncomputable def c712M : Machine 4 := unpackMachine4 23097117427
noncomputable def c712tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x260002eb0009b627bacbeea000108013ba1b1b9c04eef6c6e733ba8000420000113ae6533ba80004080000002e65000036271000000000040013b8000100beea000102013b89b1b9c
noncomputable def c712tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x277b804ddc4dd720137712fbabdb1cbcbeea86c72f33baa1b1cbcceeaf6c72f2b9db62fab4beea26c72f2b9d8008ab4ae76000aad2f7d8008ab4bdf6d8bead33ba89b1cbc
noncomputable def c712tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3263504067252) c712tll c712tlr
noncomputable def c712trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x9b13820000f6c4e0800980026ddbdf6d8bdb56b9db62f6d50026d8bdb7400044e2281bdf60021b5775cc5eddc4dd72043771277bc5eddc400000008a06b9d80086d5
noncomputable def c712trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x277bc5ed8efdd7317b63be77b810d8ef0000013633c00045ed8cfdd7204363bf3baa1b17e6beeaf6c5f9813bbdb17de000ad89d62813ba1b17debeea86c5f9b3babdb17e6
noncomputable def c712tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 671090058) c712trl c712trr
noncomputable def c712t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2713212476868) c712tl c712tr
noncomputable def c712S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0xf6c50d889b16c5f17b4086804d0010d89c0010000), (unpackWindows 9 3 5 0x573bbdf7bae677b8277ceeb7dd40098000), c712t⟩
theorem c712tll_closed : every (GhostNGram.checkLocal c712M c712S 2) c712tll.values = true := by
  decide +kernel
theorem c712tlr_closed : every (GhostNGram.checkLocal c712M c712S 2) c712tlr.values = true := by
  decide +kernel
theorem c712tl_closed : every (GhostNGram.checkLocal c712M c712S 2) c712tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3263504067252) c712tll c712tlr (by decide +kernel) c712tll_closed c712tlr_closed
theorem c712trl_closed : every (GhostNGram.checkLocal c712M c712S 2) c712trl.values = true := by
  decide +kernel
theorem c712trr_closed : every (GhostNGram.checkLocal c712M c712S 2) c712trr.values = true := by
  decide +kernel
theorem c712tr_closed : every (GhostNGram.checkLocal c712M c712S 2) c712tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 671090058) c712trl c712trr (by decide +kernel) c712trl_closed c712trr_closed
theorem c712t_closed : every (GhostNGram.checkLocal c712M c712S 2) c712t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2713212476868) c712tl c712tr (by decide +kernel) c712tl_closed c712tr_closed
noncomputable def c712 : VerifiedNonhalting4 := ⟨c712M,
  GhostNGram.check_neverHalts c712M c712S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c712t_closed)⟩
noncomputable def c713M : Machine 4 := unpackMachine4 23100317427
noncomputable def c713tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfff0031f3f03fc3ff3c3c03f03c00003c0030f0cfc
noncomputable def c713tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ffcff3ffbffe03fc3f23fc8c3230f7c3d33c83fe
noncomputable def c713t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c713tl c713tr
noncomputable def c713S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c713t⟩
theorem c713tl_closed : every (GhostNGram.checkLocal c713M c713S 1) c713tl.values = true := by
  decide +kernel
theorem c713tr_closed : every (GhostNGram.checkLocal c713M c713S 1) c713tr.values = true := by
  decide +kernel
theorem c713t_closed : every (GhostNGram.checkLocal c713M c713S 1) c713t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c713tl c713tr (by decide +kernel) c713tl_closed c713tr_closed
noncomputable def c713 : VerifiedNonhalting4 := ⟨c713M,
  GhostNGram.check_neverHalts c713M c713S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c713t_closed)⟩
noncomputable def c714M : Machine 4 := unpackMachine4 24834717427
noncomputable def c714tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0f3fc030f00c00003c00fc03cc0
noncomputable def c714tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc4ffcfff3cfcfcf00fc33f03fc
noncomputable def c714tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3900) c714tll c714tlr
noncomputable def c714tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfffc3ff3ffccff0f0c0fff3fccf20cc8f32fcf4c3df0f4f3d30c8ff2
noncomputable def c714t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c714tl c714tr
noncomputable def c714S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c714t⟩
theorem c714tll_closed : every (GhostNGram.checkLocal c714M c714S 1) c714tll.values = true := by
  decide +kernel
theorem c714tlr_closed : every (GhostNGram.checkLocal c714M c714S 1) c714tlr.values = true := by
  decide +kernel
theorem c714tl_closed : every (GhostNGram.checkLocal c714M c714S 1) c714tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3900) c714tll c714tlr (by decide +kernel) c714tll_closed c714tlr_closed
theorem c714tr_closed : every (GhostNGram.checkLocal c714M c714S 1) c714tr.values = true := by
  decide +kernel
theorem c714t_closed : every (GhostNGram.checkLocal c714M c714S 1) c714t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c714tl c714tr (by decide +kernel) c714tl_closed c714tr_closed
noncomputable def c714 : VerifiedNonhalting4 := ⟨c714M,
  GhostNGram.check_neverHalts c714M c714S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c714t_closed)⟩
noncomputable def c715M : Machine 4 := unpackMachine4 25474717427
noncomputable def c715tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x310cc4ffcf3f03fcfff3c3c03f03c00003c0030f0cfc
noncomputable def c715tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ffffff33ffcff0ffcff20fcccf2f0f4c320fc80ff
noncomputable def c715t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c715tl c715tr
noncomputable def c715S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c715t⟩
theorem c715tl_closed : every (GhostNGram.checkLocal c715M c715S 1) c715tl.values = true := by
  decide +kernel
theorem c715tr_closed : every (GhostNGram.checkLocal c715M c715S 1) c715tr.values = true := by
  decide +kernel
theorem c715t_closed : every (GhostNGram.checkLocal c715M c715S 1) c715t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c715tl c715tr (by decide +kernel) c715tl_closed c715tr_closed
noncomputable def c715 : VerifiedNonhalting4 := ⟨c715M,
  GhostNGram.check_neverHalts c715M c715S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c715t_closed)⟩
noncomputable def c716M : Machine 4 := unpackMachine4 1295389447
noncomputable def c716tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xffcc3ff3c3c0003f300fc00f0303c00000030c0cc300c3c0
noncomputable def c716tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xcf31f3cc7003103cc70f313fff3fffcf3ff03ffccfff00031
noncomputable def c716tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53244) c716tll c716tlr
noncomputable def c716trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x333cd3cf34c30df0c3433cd0c034030dcfcc4ff31ffcc7030d
noncomputable def c716trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3c0cec003cf3f2fcfc8c0cec03c833f2300c83032003cb33f2
noncomputable def c716tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259021) c716trl c716trr
noncomputable def c716t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16177) c716tl c716tr
noncomputable def c716S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c716t⟩
theorem c716tll_closed : every (GhostNGram.checkLocal c716M c716S 2) c716tll.values = true := by
  decide +kernel
theorem c716tlr_closed : every (GhostNGram.checkLocal c716M c716S 2) c716tlr.values = true := by
  decide +kernel
theorem c716tl_closed : every (GhostNGram.checkLocal c716M c716S 2) c716tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53244) c716tll c716tlr (by decide +kernel) c716tll_closed c716tlr_closed
theorem c716trl_closed : every (GhostNGram.checkLocal c716M c716S 2) c716trl.values = true := by
  decide +kernel
theorem c716trr_closed : every (GhostNGram.checkLocal c716M c716S 2) c716trr.values = true := by
  decide +kernel
theorem c716tr_closed : every (GhostNGram.checkLocal c716M c716S 2) c716tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259021) c716trl c716trr (by decide +kernel) c716trl_closed c716trr_closed
theorem c716t_closed : every (GhostNGram.checkLocal c716M c716S 2) c716t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16177) c716tl c716tr (by decide +kernel) c716tl_closed c716tr_closed
noncomputable def c716 : VerifiedNonhalting4 := ⟨c716M,
  GhostNGram.check_neverHalts c716M c716S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c716t_closed)⟩
noncomputable def c717M : Machine 4 := unpackMachine4 2575389447
noncomputable def c717tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xffcc3ff3c3c0003f300fc00f0303c00000030c0cc300c3c0
noncomputable def c717tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xcf31f3cc7003103cc70f313fff3fffcf3ff03ffccfff00031
noncomputable def c717tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53244) c717tll c717tlr
noncomputable def c717trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x333cd3cf34c30df0c3433cd0c034030dcfcc4ff31ffcc7030d
noncomputable def c717trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3c0cec003cf3f2fcfc8c0cec03c833f2300c83032003cb33f2
noncomputable def c717tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259021) c717trl c717trr
noncomputable def c717t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16177) c717tl c717tr
noncomputable def c717S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c717t⟩
theorem c717tll_closed : every (GhostNGram.checkLocal c717M c717S 2) c717tll.values = true := by
  decide +kernel
theorem c717tlr_closed : every (GhostNGram.checkLocal c717M c717S 2) c717tlr.values = true := by
  decide +kernel
theorem c717tl_closed : every (GhostNGram.checkLocal c717M c717S 2) c717tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53244) c717tll c717tlr (by decide +kernel) c717tll_closed c717tlr_closed
theorem c717trl_closed : every (GhostNGram.checkLocal c717M c717S 2) c717trl.values = true := by
  decide +kernel
theorem c717trr_closed : every (GhostNGram.checkLocal c717M c717S 2) c717trr.values = true := by
  decide +kernel
theorem c717tr_closed : every (GhostNGram.checkLocal c717M c717S 2) c717tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259021) c717trl c717trr (by decide +kernel) c717trl_closed c717trr_closed
theorem c717t_closed : every (GhostNGram.checkLocal c717M c717S 2) c717t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16177) c717tl c717tr (by decide +kernel) c717tl_closed c717tr_closed
noncomputable def c717 : VerifiedNonhalting4 := ⟨c717M,
  GhostNGram.check_neverHalts c717M c717S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c717t_closed)⟩
noncomputable def c718M : Machine 4 := unpackMachine4 7695389447
noncomputable def c718tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xffc0003f00fc00cf00f3c00ff0030c03c300c30000000c00033c0003c0
noncomputable def c718tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf0d0fc34330d3c034030d3cc343c3103cc400310f3f00ffc0c0c4300d
noncomputable def c718tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12540) c718tll c718tlr
noncomputable def c718trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f230fc8c0f23fcc800f2f03c830323c0c8c0320cf343fcdf00c8f332
noncomputable def c718trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc0f3f0fcf33f3b000fc033c3ff230338cff20cfc80ff2f3fc8c3ce
noncomputable def c718tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246770) c718trl c718trr
noncomputable def c718t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65293) c718tl c718tr
noncomputable def c718S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcf0fc300), (unpackWindows 4 3 2 0x3c3300), c718t⟩
theorem c718tll_closed : every (GhostNGram.checkLocal c718M c718S 2) c718tll.values = true := by
  decide +kernel
theorem c718tlr_closed : every (GhostNGram.checkLocal c718M c718S 2) c718tlr.values = true := by
  decide +kernel
theorem c718tl_closed : every (GhostNGram.checkLocal c718M c718S 2) c718tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12540) c718tll c718tlr (by decide +kernel) c718tll_closed c718tlr_closed
theorem c718trl_closed : every (GhostNGram.checkLocal c718M c718S 2) c718trl.values = true := by
  decide +kernel
theorem c718trr_closed : every (GhostNGram.checkLocal c718M c718S 2) c718trr.values = true := by
  decide +kernel
theorem c718tr_closed : every (GhostNGram.checkLocal c718M c718S 2) c718tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246770) c718trl c718trr (by decide +kernel) c718trl_closed c718trr_closed
theorem c718t_closed : every (GhostNGram.checkLocal c718M c718S 2) c718t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65293) c718tl c718tr (by decide +kernel) c718tl_closed c718tr_closed
noncomputable def c718 : VerifiedNonhalting4 := ⟨c718M,
  GhostNGram.check_neverHalts c718M c718S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c718t_closed)⟩
noncomputable def c719M : Machine 4 := unpackMachine4 8975389447
noncomputable def c719tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3ff000fc303f3c0fc00f00c3c00000030c0cc303c3c0
noncomputable def c719tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33f31f00c40f310fcc40031cfff0fffcffff0c031
noncomputable def c719tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16380) c719tll c719tlr
noncomputable def c719trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x300c833cd3cf37f3cd00c34c30dffcc4300dcc037c30d
noncomputable def c719trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3000ffcfc8c0cef033833f2cc0c800f2c03c8f3f2
noncomputable def c719tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12338) c719trl c719trr
noncomputable def c719t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65329) c719tl c719tr
noncomputable def c719S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0x3f3f30fc300), c719t⟩
theorem c719tll_closed : every (GhostNGram.checkLocal c719M c719S 2) c719tll.values = true := by
  decide +kernel
theorem c719tlr_closed : every (GhostNGram.checkLocal c719M c719S 2) c719tlr.values = true := by
  decide +kernel
theorem c719tl_closed : every (GhostNGram.checkLocal c719M c719S 2) c719tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16380) c719tll c719tlr (by decide +kernel) c719tll_closed c719tlr_closed
theorem c719trl_closed : every (GhostNGram.checkLocal c719M c719S 2) c719trl.values = true := by
  decide +kernel
theorem c719trr_closed : every (GhostNGram.checkLocal c719M c719S 2) c719trr.values = true := by
  decide +kernel
theorem c719tr_closed : every (GhostNGram.checkLocal c719M c719S 2) c719tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12338) c719trl c719trr (by decide +kernel) c719trl_closed c719trr_closed
theorem c719t_closed : every (GhostNGram.checkLocal c719M c719S 2) c719t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65329) c719tl c719tr (by decide +kernel) c719tl_closed c719tr_closed
noncomputable def c719 : VerifiedNonhalting4 := ⟨c719M,
  GhostNGram.check_neverHalts c719M c719S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c719t_closed)⟩
noncomputable def c720M : Machine 4 := unpackMachine4 10255389447
noncomputable def c720t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xc003c33f23033830320cf34c032003c8300d000c40f31003f000000c30003c003ff0030d
noncomputable def c720S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0x3300), c720t⟩
theorem c720t_closed : every (GhostNGram.checkLocal c720M c720S 2) c720t.values = true := by
  decide +kernel
noncomputable def c720 : VerifiedNonhalting4 := ⟨c720M,
  GhostNGram.check_neverHalts c720M c720S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c720t_closed)⟩
noncomputable def c721M : Machine 4 := unpackMachine4 15375389447
noncomputable def c721tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x836074a5b700d825296dc955a001dd0212a8007740036074a5b7000000e972884aa03a5ca000000096940000000040212a8007694000074a5a500068007740
noncomputable def c721tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x1b0680e98256c1a74a609612a800081d001a000209400680e982500000008a040001d2e2816c2403a5d81b091d2976084aa0000a06556800081d
noncomputable def c721tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2257044281052) c721tll c721tlr
noncomputable def c721trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x95600000e08002800048a954a0000e080d80000382ab600000e0a0d8252ebc96c2403bb1560d81d2ebc984aa03b94d40d81d2ebc9036094baf25b091d2ec55
noncomputable def c721trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x1b090000a9f6c24001ea9db0b80e94ba84b003a52e9b0b9d294ba9554001d2ea12c00074ba8360001e49a0d800e99260014001d2e800280e94ba
noncomputable def c721tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 57982089510) c721trl c721trr
noncomputable def c721t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 976181) c721tl c721tr
noncomputable def c721S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x3a5203a40038000), (unpackWindows 8 3 5 0x84aad84a0d801b0955ad8340068000), c721t⟩
theorem c721tll_closed : every (GhostNGram.checkLocal c721M c721S 2) c721tll.values = true := by
  decide +kernel
theorem c721tlr_closed : every (GhostNGram.checkLocal c721M c721S 2) c721tlr.values = true := by
  decide +kernel
theorem c721tl_closed : every (GhostNGram.checkLocal c721M c721S 2) c721tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2257044281052) c721tll c721tlr (by decide +kernel) c721tll_closed c721tlr_closed
theorem c721trl_closed : every (GhostNGram.checkLocal c721M c721S 2) c721trl.values = true := by
  decide +kernel
theorem c721trr_closed : every (GhostNGram.checkLocal c721M c721S 2) c721trr.values = true := by
  decide +kernel
theorem c721tr_closed : every (GhostNGram.checkLocal c721M c721S 2) c721tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 57982089510) c721trl c721trr (by decide +kernel) c721trl_closed c721trr_closed
theorem c721t_closed : every (GhostNGram.checkLocal c721M c721S 2) c721t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 976181) c721tl c721tr (by decide +kernel) c721tl_closed c721tr_closed
noncomputable def c721 : VerifiedNonhalting4 := ⟨c721M,
  GhostNGram.check_neverHalts c721M c721S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c721t_closed)⟩
noncomputable def c722M : Machine 4 := unpackMachine4 16655389447
noncomputable def c722tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xffcc3ff3c3c0003f300fc00f0303c00000030c0cc300c3c0
noncomputable def c722tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xcf31f3cc7003103cc70f313fff3fffcf3ff03ffccfff00031
noncomputable def c722tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53244) c722tll c722tlr
noncomputable def c722trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x333cd3cf34c30df0c3433cd0c034030dcfcc4ff31ffcc7030d
noncomputable def c722trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3c0cec00fcf3f2fcfc8c0cec03c833f2300c83032003cb33f2
noncomputable def c722tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259021) c722trl c722trr
noncomputable def c722t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16177) c722tl c722tr
noncomputable def c722S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c722t⟩
theorem c722tll_closed : every (GhostNGram.checkLocal c722M c722S 2) c722tll.values = true := by
  decide +kernel
theorem c722tlr_closed : every (GhostNGram.checkLocal c722M c722S 2) c722tlr.values = true := by
  decide +kernel
theorem c722tl_closed : every (GhostNGram.checkLocal c722M c722S 2) c722tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53244) c722tll c722tlr (by decide +kernel) c722tll_closed c722tlr_closed
theorem c722trl_closed : every (GhostNGram.checkLocal c722M c722S 2) c722trl.values = true := by
  decide +kernel
theorem c722trr_closed : every (GhostNGram.checkLocal c722M c722S 2) c722trr.values = true := by
  decide +kernel
theorem c722tr_closed : every (GhostNGram.checkLocal c722M c722S 2) c722tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259021) c722trl c722trr (by decide +kernel) c722trl_closed c722trr_closed
theorem c722t_closed : every (GhostNGram.checkLocal c722M c722S 2) c722t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16177) c722tl c722tr (by decide +kernel) c722tl_closed c722tr_closed
noncomputable def c722 : VerifiedNonhalting4 := ⟨c722M,
  GhostNGram.check_neverHalts c722M c722S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c722t_closed)⟩
noncomputable def c723M : Machine 4 := unpackMachine4 23055389447
noncomputable def c723tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x300c833cd0ff34030d03cc4300d03c340ffc0ff0000fc0cf0000000c30003c003f000031
noncomputable def c723tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x30fffc03ff03ff33f38c0ce30f3b003f33fc833f203fc803f2003c8c0f230fc83ff2
noncomputable def c723t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12338) c723tl c723tr
noncomputable def c723S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c723t⟩
theorem c723tl_closed : every (GhostNGram.checkLocal c723M c723S 2) c723tl.values = true := by
  decide +kernel
theorem c723tr_closed : every (GhostNGram.checkLocal c723M c723S 2) c723tr.values = true := by
  decide +kernel
theorem c723t_closed : every (GhostNGram.checkLocal c723M c723S 2) c723t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12338) c723tl c723tr (by decide +kernel) c723tl_closed c723tr_closed
noncomputable def c723 : VerifiedNonhalting4 := ⟨c723M,
  GhostNGram.check_neverHalts c723M c723S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c723t_closed)⟩
noncomputable def c724M : Machine 4 := unpackMachine4 415389447
noncomputable def c724tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cfc0ff00fc30f3c3c33f0fc0ff03cc00000cc00f0003c
noncomputable def c724tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c37f0d3037c0d0c343313cc4c31fff0031f0c7f31
noncomputable def c724tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4092) c724tll c724tlr
noncomputable def c724trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3c8cf23ccbf3203c8c32f0cbfcdf334fcdc0cb332
noncomputable def c724trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c0ff03cf38c03f00f00ecc38ff20fcb3f2ffcb0ce
noncomputable def c724tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c724trl c724trr
noncomputable def c724t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c724tl c724tr
noncomputable def c724S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c724t⟩
theorem c724tll_closed : every (GhostNGram.checkLocal c724M c724S 1) c724tll.values = true := by
  decide +kernel
theorem c724tlr_closed : every (GhostNGram.checkLocal c724M c724S 1) c724tlr.values = true := by
  decide +kernel
theorem c724tl_closed : every (GhostNGram.checkLocal c724M c724S 1) c724tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4092) c724tll c724tlr (by decide +kernel) c724tll_closed c724tlr_closed
theorem c724trl_closed : every (GhostNGram.checkLocal c724M c724S 1) c724trl.values = true := by
  decide +kernel
theorem c724trr_closed : every (GhostNGram.checkLocal c724M c724S 1) c724trr.values = true := by
  decide +kernel
theorem c724tr_closed : every (GhostNGram.checkLocal c724M c724S 1) c724tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c724trl c724trr (by decide +kernel) c724trl_closed c724trr_closed
theorem c724t_closed : every (GhostNGram.checkLocal c724M c724S 1) c724t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c724tl c724tr (by decide +kernel) c724tl_closed c724tr_closed
noncomputable def c724 : VerifiedNonhalting4 := ⟨c724M,
  GhostNGram.check_neverHalts c724M c724S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c724t_closed)⟩
noncomputable def c725M : Machine 4 := unpackMachine4 543389447
noncomputable def c725tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0c8fcd00c8f0d303430d333403103f03fc0f000000300cc03f00331
noncomputable def c725tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3c0c003300f0cec03b30ecf38ff20fcb3f2c3cb3323cc80f233c800e
noncomputable def c725t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c725tl c725tr
noncomputable def c725S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c725t⟩
theorem c725tl_closed : every (GhostNGram.checkLocal c725M c725S 1) c725tl.values = true := by
  decide +kernel
theorem c725tr_closed : every (GhostNGram.checkLocal c725M c725S 1) c725tr.values = true := by
  decide +kernel
theorem c725t_closed : every (GhostNGram.checkLocal c725M c725S 1) c725t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c725tl c725tr (by decide +kernel) c725tl_closed c725tr_closed
noncomputable def c725 : VerifiedNonhalting4 := ⟨c725M,
  GhostNGram.check_neverHalts c725M c725S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c725t_closed)⟩
noncomputable def c726M : Machine 4 := unpackMachine4 1183389447
noncomputable def c726tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc323f370323c34c0d0c34ccd00c40fc0ff03c00000cc03f00331
noncomputable def c726tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf3330cc333c33b30e033b3ce3fc83f2cfcb0f23cc80f233cb00e
noncomputable def c726t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c726tl c726tr
noncomputable def c726S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c726t⟩
theorem c726tl_closed : every (GhostNGram.checkLocal c726M c726S 1) c726tl.values = true := by
  decide +kernel
theorem c726tr_closed : every (GhostNGram.checkLocal c726M c726S 1) c726tr.values = true := by
  decide +kernel
theorem c726t_closed : every (GhostNGram.checkLocal c726M c726S 1) c726t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c726tl c726tr (by decide +kernel) c726tl_closed c726tr_closed
noncomputable def c726 : VerifiedNonhalting4 := ⟨c726M,
  GhostNGram.check_neverHalts c726M c726S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c726t_closed)⟩
noncomputable def c727M : Machine 4 := unpackMachine4 1327389447
noncomputable def c727tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xbe2603a5ca297c000099c000003a5ca000000096940000000040297c0000100be26001da500001d29694
noncomputable def c727tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xc4da001dd42976a5296c4001a001dd41ad6a5296c4a5f074a5ca0006a5296c4035a94a5b12ed6a5296c4
noncomputable def c727tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1875693705000) c727tlll c727tllr
noncomputable def c727tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0xa5da74a6895ad69d29a25bb5a74a689400680e9a25001a00028969768000a25035a74a68940001d2e281be260000a0400000022816d2e0025bd00da1d297686b6874a5da2eda1d297686d2e94a5bd31368000a1d
noncomputable def c727tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2849308178256) c727tll c727tlr
noncomputable def c727trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xa5da94ba345ad6a52e8d1bb5a94ba344006a52e8d1be2603b94d5b4b80ee535a5f074b95340d6a52e8d1
noncomputable def c727trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xbb680000e080da00003829b680000e09b4ba52eee16b6874bb576eda1d2ed5d6d2e000bb871328000382
noncomputable def c727trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 58549529949) c727trll c727trlr
noncomputable def c727trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x6d2e001f09e97e9d294ba6d2e000307dad89d294ba6d3403a52e80d89d294babb6274a52e800280e94bac4d4001d2ea97500074babb6803a6e9a97e800048a0368001ee99ada00e9ba60014001d2eaf8500e94ba
noncomputable def c727tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 671089802) c727trl c727trr
noncomputable def c727t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 976181) c727tl c727tr
noncomputable def c727S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x3a5203a40038000), (unpackWindows 13 3 5 0x52f86d2f76d1ada01b4be274bb7136ddad6b5a06b40068000), c727t⟩
theorem c727tlll_closed : every (GhostNGram.checkLocal c727M c727S 2) c727tlll.values = true := by
  decide +kernel
theorem c727tllr_closed : every (GhostNGram.checkLocal c727M c727S 2) c727tllr.values = true := by
  decide +kernel
theorem c727tll_closed : every (GhostNGram.checkLocal c727M c727S 2) c727tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1875693705000) c727tlll c727tllr (by decide +kernel) c727tlll_closed c727tllr_closed
theorem c727tlr_closed : every (GhostNGram.checkLocal c727M c727S 2) c727tlr.values = true := by
  decide +kernel
theorem c727tl_closed : every (GhostNGram.checkLocal c727M c727S 2) c727tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2849308178256) c727tll c727tlr (by decide +kernel) c727tll_closed c727tlr_closed
theorem c727trll_closed : every (GhostNGram.checkLocal c727M c727S 2) c727trll.values = true := by
  decide +kernel
theorem c727trlr_closed : every (GhostNGram.checkLocal c727M c727S 2) c727trlr.values = true := by
  decide +kernel
theorem c727trl_closed : every (GhostNGram.checkLocal c727M c727S 2) c727trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 58549529949) c727trll c727trlr (by decide +kernel) c727trll_closed c727trlr_closed
theorem c727trr_closed : every (GhostNGram.checkLocal c727M c727S 2) c727trr.values = true := by
  decide +kernel
theorem c727tr_closed : every (GhostNGram.checkLocal c727M c727S 2) c727tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 671089802) c727trl c727trr (by decide +kernel) c727trl_closed c727trr_closed
theorem c727t_closed : every (GhostNGram.checkLocal c727M c727S 2) c727t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 976181) c727tl c727tr (by decide +kernel) c727tl_closed c727tr_closed
noncomputable def c727 : VerifiedNonhalting4 := ⟨c727M,
  GhostNGram.check_neverHalts c727M c727S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c727t_closed)⟩
noncomputable def c728M : Machine 4 := unpackMachine4 2607389447
noncomputable def c728tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3ff000fc303f3c0fc00f00c3c00000030c0cc303c3c0
noncomputable def c728tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xff3103cc43f31cfcc40031cfff0fffcffff0c031
noncomputable def c728tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16380) c728tll c728tlr
noncomputable def c728trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc0320cf34f3cdfcf34c30d0c037300d00c37c30d
noncomputable def c728trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3300ffcfc8c0fef03f833f2cc0c800f2c03c8f3f2
noncomputable def c728tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12338) c728trl c728trr
noncomputable def c728t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261937) c728tl c728tr
noncomputable def c728S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0x3f3f30fc300), c728t⟩
theorem c728tll_closed : every (GhostNGram.checkLocal c728M c728S 2) c728tll.values = true := by
  decide +kernel
theorem c728tlr_closed : every (GhostNGram.checkLocal c728M c728S 2) c728tlr.values = true := by
  decide +kernel
theorem c728tl_closed : every (GhostNGram.checkLocal c728M c728S 2) c728tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16380) c728tll c728tlr (by decide +kernel) c728tll_closed c728tlr_closed
theorem c728trl_closed : every (GhostNGram.checkLocal c728M c728S 2) c728trl.values = true := by
  decide +kernel
theorem c728trr_closed : every (GhostNGram.checkLocal c728M c728S 2) c728trr.values = true := by
  decide +kernel
theorem c728tr_closed : every (GhostNGram.checkLocal c728M c728S 2) c728tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12338) c728trl c728trr (by decide +kernel) c728trl_closed c728trr_closed
theorem c728t_closed : every (GhostNGram.checkLocal c728M c728S 2) c728t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261937) c728tl c728tr (by decide +kernel) c728tl_closed c728tr_closed
noncomputable def c728 : VerifiedNonhalting4 := ⟨c728M,
  GhostNGram.check_neverHalts c728M c728S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c728t_closed)⟩
noncomputable def c729M : Machine 4 := unpackMachine4 3887389447
noncomputable def c729tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3ff3c3c0003f003c00000030c0cc300c3c0
noncomputable def c729tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3fcc43f31cfcc40031cfff0fffcffff00f31
noncomputable def c729tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16380) c729tll c729tlr
noncomputable def c729trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x300c8f3cdfcf37c30d0c034030d30c3433cd
noncomputable def c729trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcc03cc0fef03f8f3f2003cb00f20cfcbf3f2
noncomputable def c729tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12338) c729trl c729trr
noncomputable def c729t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261937) c729tl c729tr
noncomputable def c729S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0x3f3f30fc300), c729t⟩
theorem c729tll_closed : every (GhostNGram.checkLocal c729M c729S 2) c729tll.values = true := by
  decide +kernel
theorem c729tlr_closed : every (GhostNGram.checkLocal c729M c729S 2) c729tlr.values = true := by
  decide +kernel
theorem c729tl_closed : every (GhostNGram.checkLocal c729M c729S 2) c729tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16380) c729tll c729tlr (by decide +kernel) c729tll_closed c729tlr_closed
theorem c729trl_closed : every (GhostNGram.checkLocal c729M c729S 2) c729trl.values = true := by
  decide +kernel
theorem c729trr_closed : every (GhostNGram.checkLocal c729M c729S 2) c729trr.values = true := by
  decide +kernel
theorem c729tr_closed : every (GhostNGram.checkLocal c729M c729S 2) c729tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12338) c729trl c729trr (by decide +kernel) c729trl_closed c729trr_closed
theorem c729t_closed : every (GhostNGram.checkLocal c729M c729S 2) c729t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261937) c729tl c729tr (by decide +kernel) c729tl_closed c729tr_closed
noncomputable def c729 : VerifiedNonhalting4 := ⟨c729M,
  GhostNGram.check_neverHalts c729M c729S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c729t_closed)⟩
noncomputable def c730M : Machine 4 := unpackMachine4 14127389447
noncomputable def c730tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xffc30f03c3c0003f330c000000f0000c30003c0
noncomputable def c730tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3fcc43f31cfcc40031cfff0fffcffff00f31
noncomputable def c730tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16380) c730tll c730tlr
noncomputable def c730trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc0320cf34f3cdfcf34c30d0c037300d00c37c30d
noncomputable def c730trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcc0fcc0fef03f8f3f2003cb00f20cfcbf3f2
noncomputable def c730tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12338) c730trl c730trr
noncomputable def c730t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261937) c730tl c730tr
noncomputable def c730S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0x3f3f30fc300), c730t⟩
theorem c730tll_closed : every (GhostNGram.checkLocal c730M c730S 2) c730tll.values = true := by
  decide +kernel
theorem c730tlr_closed : every (GhostNGram.checkLocal c730M c730S 2) c730tlr.values = true := by
  decide +kernel
theorem c730tl_closed : every (GhostNGram.checkLocal c730M c730S 2) c730tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16380) c730tll c730tlr (by decide +kernel) c730tll_closed c730tlr_closed
theorem c730trl_closed : every (GhostNGram.checkLocal c730M c730S 2) c730trl.values = true := by
  decide +kernel
theorem c730trr_closed : every (GhostNGram.checkLocal c730M c730S 2) c730trr.values = true := by
  decide +kernel
theorem c730tr_closed : every (GhostNGram.checkLocal c730M c730S 2) c730tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12338) c730trl c730trr (by decide +kernel) c730trl_closed c730trr_closed
theorem c730t_closed : every (GhostNGram.checkLocal c730M c730S 2) c730t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261937) c730tl c730tr (by decide +kernel) c730tl_closed c730tr_closed
noncomputable def c730 : VerifiedNonhalting4 := ⟨c730M,
  GhostNGram.check_neverHalts c730M c730S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c730t_closed)⟩
noncomputable def c731M : Machine 4 := unpackMachine4 20527389447
noncomputable def c731tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c0fcf0f0000fc303f003c00000030c0cc300c3c0
noncomputable def c731tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xff3103cc43f31cfcc7fffc0fff33ffc3fff00031
noncomputable def c731tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4092) c731tll c731tlr
noncomputable def c731trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc0320cf34f3cdfcf34c30d0c037300d00c37c30d
noncomputable def c731trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcc0fcc0fef03f8f3f2003cb00f20cfcbf3f2
noncomputable def c731tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12338) c731trl c731trr
noncomputable def c731t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261937) c731tl c731tr
noncomputable def c731S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0x3f3f30fc300), c731t⟩
theorem c731tll_closed : every (GhostNGram.checkLocal c731M c731S 2) c731tll.values = true := by
  decide +kernel
theorem c731tlr_closed : every (GhostNGram.checkLocal c731M c731S 2) c731tlr.values = true := by
  decide +kernel
theorem c731tl_closed : every (GhostNGram.checkLocal c731M c731S 2) c731tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4092) c731tll c731tlr (by decide +kernel) c731tll_closed c731tlr_closed
theorem c731trl_closed : every (GhostNGram.checkLocal c731M c731S 2) c731trl.values = true := by
  decide +kernel
theorem c731trr_closed : every (GhostNGram.checkLocal c731M c731S 2) c731trr.values = true := by
  decide +kernel
theorem c731tr_closed : every (GhostNGram.checkLocal c731M c731S 2) c731tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12338) c731trl c731trr (by decide +kernel) c731trl_closed c731trr_closed
theorem c731t_closed : every (GhostNGram.checkLocal c731M c731S 2) c731t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261937) c731tl c731tr (by decide +kernel) c731tl_closed c731tr_closed
noncomputable def c731 : VerifiedNonhalting4 := ⟨c731M,
  GhostNGram.check_neverHalts c731M c731S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c731t_closed)⟩
noncomputable def c732M : Machine 4 := unpackMachine4 23087389447
noncomputable def c732t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xcc0fc33f2303f830320cf34c032003c8300d000c40f31003f000000c30003c003ff0030d
noncomputable def c732S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0x3300), c732t⟩
theorem c732t_closed : every (GhostNGram.checkLocal c732M c732S 2) c732t.values = true := by
  decide +kernel
noncomputable def c732 : VerifiedNonhalting4 := ⟨c732M,
  GhostNGram.check_neverHalts c732M c732S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c732t_closed)⟩
noncomputable def c733M : Machine 4 := unpackMachine4 127389447
noncomputable def c733tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33f3cfcc0f00fcc3f33c03f03cc00000cc00f03fc0
noncomputable def c733tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3037c0dccc4f31fcc703130c7ffccff0ffc00c4331
noncomputable def c733tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1020) c733tll c733tlr
noncomputable def c733trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cb0f2c0c8c32f0cbccd3f37f0dcc34f0d3337fcd
noncomputable def c733trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f0ffc3cff8cc3f30fff2c0fb3f2f3c83f23fcb0fe
noncomputable def c733tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c733trl c733trr
noncomputable def c733t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 781) c733tl c733tr
noncomputable def c733S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c733t⟩
theorem c733tll_closed : every (GhostNGram.checkLocal c733M c733S 1) c733tll.values = true := by
  decide +kernel
theorem c733tlr_closed : every (GhostNGram.checkLocal c733M c733S 1) c733tlr.values = true := by
  decide +kernel
theorem c733tl_closed : every (GhostNGram.checkLocal c733M c733S 1) c733tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1020) c733tll c733tlr (by decide +kernel) c733tll_closed c733tlr_closed
theorem c733trl_closed : every (GhostNGram.checkLocal c733M c733S 1) c733trl.values = true := by
  decide +kernel
theorem c733trr_closed : every (GhostNGram.checkLocal c733M c733S 1) c733trr.values = true := by
  decide +kernel
theorem c733tr_closed : every (GhostNGram.checkLocal c733M c733S 1) c733tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c733trl c733trr (by decide +kernel) c733trl_closed c733trr_closed
theorem c733t_closed : every (GhostNGram.checkLocal c733M c733S 1) c733t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 781) c733tl c733tr (by decide +kernel) c733tl_closed c733tr_closed
noncomputable def c733 : VerifiedNonhalting4 := ⟨c733M,
  GhostNGram.check_neverHalts c733M c733S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c733t_closed)⟩
noncomputable def c734M : Machine 4 := unpackMachine4 575389447
noncomputable def c734tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x30c8fcdc0c8f0d303430d333403103f03fc0f000000300cc03f00331
noncomputable def c734tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3f0c0c3330f0fe0cfb33ecff8ff20fcb3f2c3cb3323cc80f233cb03e
noncomputable def c734t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c734tl c734tr
noncomputable def c734S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c734t⟩
theorem c734tl_closed : every (GhostNGram.checkLocal c734M c734S 1) c734tl.values = true := by
  decide +kernel
theorem c734tr_closed : every (GhostNGram.checkLocal c734M c734S 1) c734tr.values = true := by
  decide +kernel
theorem c734t_closed : every (GhostNGram.checkLocal c734M c734S 1) c734t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c734tl c734tr (by decide +kernel) c734tl_closed c734tr_closed
noncomputable def c734 : VerifiedNonhalting4 := ⟨c734M,
  GhostNGram.check_neverHalts c734M c734S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c734t_closed)⟩
noncomputable def c735M : Machine 4 := unpackMachine4 767389447
noncomputable def c735tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3f3c3c03f0cfc0f00fc00000cc0f303fc0
noncomputable def c735tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f0df03430d3c34331fff0031f0c4c0d
noncomputable def c735tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1020) c735tll c735tlr
noncomputable def c735trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf2f0c80f2c3cb032f334fcdff34c32
noncomputable def c735trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff333cfcf33fcf0fecfc8ff2c0fb3fe
noncomputable def c735tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c735trl c735trr
noncomputable def c735t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c735tl c735tr
noncomputable def c735S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c735t⟩
theorem c735tll_closed : every (GhostNGram.checkLocal c735M c735S 1) c735tll.values = true := by
  decide +kernel
theorem c735tlr_closed : every (GhostNGram.checkLocal c735M c735S 1) c735tlr.values = true := by
  decide +kernel
theorem c735tl_closed : every (GhostNGram.checkLocal c735M c735S 1) c735tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1020) c735tll c735tlr (by decide +kernel) c735tll_closed c735tlr_closed
theorem c735trl_closed : every (GhostNGram.checkLocal c735M c735S 1) c735trl.values = true := by
  decide +kernel
theorem c735trr_closed : every (GhostNGram.checkLocal c735M c735S 1) c735trr.values = true := by
  decide +kernel
theorem c735tr_closed : every (GhostNGram.checkLocal c735M c735S 1) c735tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c735trl c735trr (by decide +kernel) c735trl_closed c735trr_closed
theorem c735t_closed : every (GhostNGram.checkLocal c735M c735S 1) c735t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c735tl c735tr (by decide +kernel) c735tl_closed c735tr_closed
noncomputable def c735 : VerifiedNonhalting4 := ⟨c735M,
  GhostNGram.check_neverHalts c735M c735S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c735t_closed)⟩
noncomputable def c736M : Machine 4 := unpackMachine4 1215389447
noncomputable def c736tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f37032303430d33343fc00c43c00000cc003f0331
noncomputable def c736tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f33fcc3fecff8cf33fcb03e03c8cf20fcb0fe
noncomputable def c736t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c736tl c736tr
noncomputable def c736S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c736t⟩
theorem c736tl_closed : every (GhostNGram.checkLocal c736M c736S 1) c736tl.values = true := by
  decide +kernel
theorem c736tr_closed : every (GhostNGram.checkLocal c736M c736S 1) c736tr.values = true := by
  decide +kernel
theorem c736t_closed : every (GhostNGram.checkLocal c736M c736S 1) c736t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c736tl c736tr (by decide +kernel) c736tl_closed c736tr_closed
noncomputable def c736 : VerifiedNonhalting4 := ⟨c736M,
  GhostNGram.check_neverHalts c736M c736S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c736t_closed)⟩
noncomputable def c737M : Machine 4 := unpackMachine4 1474597447
noncomputable def c737tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0c43313ff3ffc00c70fc0ff30c000000c003f33fc
noncomputable def c737tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3003c03cc3233cbcf23337ccd3cc7f313034032
noncomputable def c737t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13105) c737tl c737tr
noncomputable def c737S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c737t⟩
theorem c737tl_closed : every (GhostNGram.checkLocal c737M c737S 1) c737tl.values = true := by
  decide +kernel
theorem c737tr_closed : every (GhostNGram.checkLocal c737M c737S 1) c737tr.values = true := by
  decide +kernel
theorem c737t_closed : every (GhostNGram.checkLocal c737M c737S 1) c737t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13105) c737tl c737tr (by decide +kernel) c737tl_closed c737tr_closed
noncomputable def c737 : VerifiedNonhalting4 := ⟨c737M,
  GhostNGram.check_neverHalts c737M c737S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c737t_closed)⟩
noncomputable def c738M : Machine 4 := unpackMachine4 2754597447
noncomputable def c738tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0c43313ff3ffc00c70fc0ff30c000000c003f33fc
noncomputable def c738tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3003c03cc3233cbcf23337ccd3cc7f313034032
noncomputable def c738t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13105) c738tl c738tr
noncomputable def c738S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c738t⟩
theorem c738tl_closed : every (GhostNGram.checkLocal c738M c738S 1) c738tl.values = true := by
  decide +kernel
theorem c738tr_closed : every (GhostNGram.checkLocal c738M c738S 1) c738tr.values = true := by
  decide +kernel
theorem c738t_closed : every (GhostNGram.checkLocal c738M c738S 1) c738t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13105) c738tl c738tr (by decide +kernel) c738tl_closed c738tr_closed
noncomputable def c738 : VerifiedNonhalting4 := ⟨c738M,
  GhostNGram.check_neverHalts c738M c738S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c738t_closed)⟩
noncomputable def c739M : Machine 4 := unpackMachine4 4034597447
noncomputable def c739tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0c43313ff3ffc00c70fc0ff30c000000c003f33fc
noncomputable def c739tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3003c03cc3233cbcf23337ccd3cc7f313034032
noncomputable def c739t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13105) c739tl c739tr
noncomputable def c739S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c739t⟩
theorem c739tl_closed : every (GhostNGram.checkLocal c739M c739S 1) c739tl.values = true := by
  decide +kernel
theorem c739tr_closed : every (GhostNGram.checkLocal c739M c739S 1) c739tr.values = true := by
  decide +kernel
theorem c739t_closed : every (GhostNGram.checkLocal c739M c739S 1) c739t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13105) c739tl c739tr (by decide +kernel) c739tl_closed c739tr_closed
noncomputable def c739 : VerifiedNonhalting4 := ⟨c739M,
  GhostNGram.check_neverHalts c739M c739S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c739t_closed)⟩
noncomputable def c740M : Machine 4 := unpackMachine4 5314597447
noncomputable def c740tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0c43313ff3ffc00c70fc0ff30c000000c003f33fc
noncomputable def c740tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc00f00f33cbcf2000fccd00c8c0d3cc7f313334c32
noncomputable def c740t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13105) c740tl c740tr
noncomputable def c740S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c740t⟩
theorem c740tl_closed : every (GhostNGram.checkLocal c740M c740S 1) c740tl.values = true := by
  decide +kernel
theorem c740tr_closed : every (GhostNGram.checkLocal c740M c740S 1) c740tr.values = true := by
  decide +kernel
theorem c740t_closed : every (GhostNGram.checkLocal c740M c740S 1) c740t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13105) c740tl c740tr (by decide +kernel) c740tl_closed c740tr_closed
noncomputable def c740 : VerifiedNonhalting4 := ⟨c740M,
  GhostNGram.check_neverHalts c740M c740S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c740t_closed)⟩
noncomputable def c741M : Machine 4 := unpackMachine4 7874597447
noncomputable def c741tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3331c0c4331fff33fc3ff0031c3f30c003f3c000000c0003003fc
noncomputable def c741tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc00f00ff3c8c3233c8003f337c0d333700dfcc400d3034032
noncomputable def c741t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3889) c741tl c741tr
noncomputable def c741S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c741t⟩
theorem c741tl_closed : every (GhostNGram.checkLocal c741M c741S 1) c741tl.values = true := by
  decide +kernel
theorem c741tr_closed : every (GhostNGram.checkLocal c741M c741S 1) c741tr.values = true := by
  decide +kernel
theorem c741t_closed : every (GhostNGram.checkLocal c741M c741S 1) c741t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3889) c741tl c741tr (by decide +kernel) c741tl_closed c741tr_closed
noncomputable def c741 : VerifiedNonhalting4 := ⟨c741M,
  GhostNGram.check_neverHalts c741M c741S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c741t_closed)⟩
noncomputable def c742M : Machine 4 := unpackMachine4 9154597447
noncomputable def c742tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c31c0c4c31fff33fc3ff0031f3f30fc33f30c000000c003f03fc
noncomputable def c742tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc00f00f33c8c32f0cbcf2f337c0d3337f31ccc4f313034032
noncomputable def c742t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c742tl c742tr
noncomputable def c742S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c742t⟩
theorem c742tl_closed : every (GhostNGram.checkLocal c742M c742S 1) c742tl.values = true := by
  decide +kernel
theorem c742tr_closed : every (GhostNGram.checkLocal c742M c742S 1) c742tr.values = true := by
  decide +kernel
theorem c742t_closed : every (GhostNGram.checkLocal c742M c742S 1) c742t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c742tl c742tr (by decide +kernel) c742tl_closed c742tr_closed
noncomputable def c742 : VerifiedNonhalting4 := ⟨c742M,
  GhostNGram.check_neverHalts c742M c742S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c742t_closed)⟩
noncomputable def c743M : Machine 4 := unpackMachine4 10434597447
noncomputable def c743tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc0c4331fff33fc3ff0031f3f30fc33f30c000000c003f03fc
noncomputable def c743tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3003c03ccf230cbc32f3c8ccdf334c0d3cc7f31f034032
noncomputable def c743t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13105) c743tl c743tr
noncomputable def c743S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c743t⟩
theorem c743tl_closed : every (GhostNGram.checkLocal c743M c743S 1) c743tl.values = true := by
  decide +kernel
theorem c743tr_closed : every (GhostNGram.checkLocal c743M c743S 1) c743tr.values = true := by
  decide +kernel
theorem c743t_closed : every (GhostNGram.checkLocal c743M c743S 1) c743t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13105) c743tl c743tr (by decide +kernel) c743tl_closed c743tr_closed
noncomputable def c743 : VerifiedNonhalting4 := ⟨c743M,
  GhostNGram.check_neverHalts c743M c743S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c743t_closed)⟩
noncomputable def c744M : Machine 4 := unpackMachine4 14274597447
noncomputable def c744tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcc733100c4ffcfff30310ff00fcc3f00c00000c00c3033fc
noncomputable def c744tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3003c0ffcf230c8cf2000cccdf33700dfcc400d3034032
noncomputable def c744t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3889) c744tl c744tr
noncomputable def c744S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c744t⟩
theorem c744tl_closed : every (GhostNGram.checkLocal c744M c744S 1) c744tl.values = true := by
  decide +kernel
theorem c744tr_closed : every (GhostNGram.checkLocal c744M c744S 1) c744tr.values = true := by
  decide +kernel
theorem c744t_closed : every (GhostNGram.checkLocal c744M c744S 1) c744t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3889) c744tl c744tr (by decide +kernel) c744tl_closed c744tr_closed
noncomputable def c744 : VerifiedNonhalting4 := ⟨c744M,
  GhostNGram.check_neverHalts c744M c744S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c744t_closed)⟩
noncomputable def c745M : Machine 4 := unpackMachine4 15554597447
noncomputable def c745tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc0c4c31fff33fc3ff0031f3f30fc33f30c000000c003f03fc
noncomputable def c745tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc00f03f33c8c32f0cbcf2f337c0d3337f31ccc4f313034032
noncomputable def c745t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c745tl c745tr
noncomputable def c745S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c745t⟩
theorem c745tl_closed : every (GhostNGram.checkLocal c745M c745S 1) c745tl.values = true := by
  decide +kernel
theorem c745tr_closed : every (GhostNGram.checkLocal c745M c745S 1) c745tr.values = true := by
  decide +kernel
theorem c745t_closed : every (GhostNGram.checkLocal c745M c745S 1) c745t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c745tl c745tr (by decide +kernel) c745tl_closed c745tr_closed
noncomputable def c745 : VerifiedNonhalting4 := ⟨c745M,
  GhostNGram.check_neverHalts c745M c745S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c745t_closed)⟩
noncomputable def c746M : Machine 4 := unpackMachine4 16834597447
noncomputable def c746tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0c43313ff3ffc00c70fc0ff30c000000c003f33fc
noncomputable def c746tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3003c0fcc3233cbcf23337ccd3cc7f313034032
noncomputable def c746t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13105) c746tl c746tr
noncomputable def c746S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c746t⟩
theorem c746tl_closed : every (GhostNGram.checkLocal c746M c746S 1) c746tl.values = true := by
  decide +kernel
theorem c746tr_closed : every (GhostNGram.checkLocal c746M c746S 1) c746tr.values = true := by
  decide +kernel
theorem c746t_closed : every (GhostNGram.checkLocal c746M c746S 1) c746t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13105) c746tl c746tr (by decide +kernel) c746tl_closed c746tr_closed
noncomputable def c746 : VerifiedNonhalting4 := ⟨c746M,
  GhostNGram.check_neverHalts c746M c746S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c746t_closed)⟩
noncomputable def c747M : Machine 4 := unpackMachine4 23234597447
noncomputable def c747tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0c43313ff3ffc00c70fc0ff30c000000c003f33fc
noncomputable def c747tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3003c0fcc3233cbcf23337ccd3cc7f313034032
noncomputable def c747t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13105) c747tl c747tr
noncomputable def c747S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c747t⟩
theorem c747tl_closed : every (GhostNGram.checkLocal c747M c747S 1) c747tl.values = true := by
  decide +kernel
theorem c747tr_closed : every (GhostNGram.checkLocal c747M c747S 1) c747tr.values = true := by
  decide +kernel
theorem c747t_closed : every (GhostNGram.checkLocal c747M c747S 1) c747t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13105) c747tl c747tr (by decide +kernel) c747tl_closed c747tr_closed
noncomputable def c747 : VerifiedNonhalting4 := ⟨c747M,
  GhostNGram.check_neverHalts c747M c747S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c747t_closed)⟩
noncomputable def c748M : Machine 4 := unpackMachine4 514597447
noncomputable def c748t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 6 0x30cb00300c400003f0c0d
noncomputable def c748S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c748t⟩
theorem c748t_closed : every (GhostNGram.checkLocal c748M c748S 1) c748t.values = true := by
  decide +kernel
noncomputable def c748 : VerifiedNonhalting4 := ⟨c748M,
  GhostNGram.check_neverHalts c748M c748S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c748t_closed)⟩
noncomputable def c749M : Machine 4 := unpackMachine4 4418597447
noncomputable def c749tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3ccc7f33100cc7f3fc000c433310cff000fc00ff0c0c00000000c0f0300f3fc
noncomputable def c749tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3003fc00f0c00ff0f23000c000f0c3cb00320c0cbf0cd0c334f0cd000c8f0f2
noncomputable def c749t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12301) c749tl c749tr
noncomputable def c749S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 6 3 2 0xfcf0fc300), c749t⟩
theorem c749tl_closed : every (GhostNGram.checkLocal c749M c749S 2) c749tl.values = true := by
  decide +kernel
theorem c749tr_closed : every (GhostNGram.checkLocal c749M c749S 2) c749tr.values = true := by
  decide +kernel
theorem c749t_closed : every (GhostNGram.checkLocal c749M c749S 2) c749t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12301) c749tl c749tr (by decide +kernel) c749tl_closed c749tr_closed
noncomputable def c749 : VerifiedNonhalting4 := ⟨c749M,
  GhostNGram.check_neverHalts c749M c749S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c749t_closed)⟩
noncomputable def c750M : Machine 4 := unpackMachine4 10818597447
noncomputable def c750t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x300f300c00f33c803230cb00330340310cc40fc00000c00ff0ccd
noncomputable def c750S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c750t⟩
theorem c750t_closed : every (GhostNGram.checkLocal c750M c750S 1) c750t.values = true := by
  decide +kernel
noncomputable def c750 : VerifiedNonhalting4 := ⟨c750M,
  GhostNGram.check_neverHalts c750M c750S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c750t_closed)⟩
noncomputable def c751M : Machine 4 := unpackMachine4 23618597447
noncomputable def c751tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcd0cc4c0d33343fc00003c003f0031
noncomputable def c751tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33ff00ff03fc3ff00303c8cf23fc8c03
noncomputable def c751t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c751tl c751tr
noncomputable def c751S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c751t⟩
theorem c751tl_closed : every (GhostNGram.checkLocal c751M c751S 1) c751tl.values = true := by
  decide +kernel
theorem c751tr_closed : every (GhostNGram.checkLocal c751M c751S 1) c751tr.values = true := by
  decide +kernel
theorem c751t_closed : every (GhostNGram.checkLocal c751M c751S 1) c751t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c751tl c751tr (by decide +kernel) c751tl_closed c751tr_closed
noncomputable def c751 : VerifiedNonhalting4 := ⟨c751M,
  GhostNGram.check_neverHalts c751M c751S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c751t_closed)⟩
noncomputable def c752M : Machine 4 := unpackMachine4 2306597447
noncomputable def c752tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30fc33f3fc000f00fc0f033c00000cc0f300fc0
noncomputable def c752tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf31fcc4c310cc7331fff00310ff33fc3ff3031
noncomputable def c752tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15612) c752tll c752tlr
noncomputable def c752trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc32f0cbccd3f37fcd3c37f0df03430dcc34ccd
noncomputable def c752trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30cfcf3c3f3cfcf00fc0cc0f3f3c8ff2ffcb0f3
noncomputable def c752tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c752trl c752trr
noncomputable def c752t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c752tl c752tr
noncomputable def c752S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c752t⟩
theorem c752tll_closed : every (GhostNGram.checkLocal c752M c752S 1) c752tll.values = true := by
  decide +kernel
theorem c752tlr_closed : every (GhostNGram.checkLocal c752M c752S 1) c752tlr.values = true := by
  decide +kernel
theorem c752tl_closed : every (GhostNGram.checkLocal c752M c752S 1) c752tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15612) c752tll c752tlr (by decide +kernel) c752tll_closed c752tlr_closed
theorem c752trl_closed : every (GhostNGram.checkLocal c752M c752S 1) c752trl.values = true := by
  decide +kernel
theorem c752trr_closed : every (GhostNGram.checkLocal c752M c752S 1) c752trr.values = true := by
  decide +kernel
theorem c752tr_closed : every (GhostNGram.checkLocal c752M c752S 1) c752tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c752trl c752trr (by decide +kernel) c752trl_closed c752trr_closed
theorem c752t_closed : every (GhostNGram.checkLocal c752M c752S 1) c752t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c752tl c752tr (by decide +kernel) c752tl_closed c752tr_closed
noncomputable def c752 : VerifiedNonhalting4 := ⟨c752M,
  GhostNGram.check_neverHalts c752M c752S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c752t_closed)⟩
noncomputable def c753M : Machine 4 := unpackMachine4 3586597447
noncomputable def c753tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3f03fc3f03fc003f3cc00f030c000000c033033c0
noncomputable def c753tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3730dfcc400d3034331ccc40313ff3ffcc0c4f31
noncomputable def c753tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13308) c753tll c753tlr
noncomputable def c753trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fcbff230c8cf2f3c83cd3f34ccdfc340cdf337fcd
noncomputable def c753trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfcf3f00f033f0cf0fcf3f3c0cc0f3c3cc00f
noncomputable def c753tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 51) c753trl c753trr
noncomputable def c753t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3853) c753tl c753tr
noncomputable def c753S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c753t⟩
theorem c753tll_closed : every (GhostNGram.checkLocal c753M c753S 1) c753tll.values = true := by
  decide +kernel
theorem c753tlr_closed : every (GhostNGram.checkLocal c753M c753S 1) c753tlr.values = true := by
  decide +kernel
theorem c753tl_closed : every (GhostNGram.checkLocal c753M c753S 1) c753tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13308) c753tll c753tlr (by decide +kernel) c753tll_closed c753tlr_closed
theorem c753trl_closed : every (GhostNGram.checkLocal c753M c753S 1) c753trl.values = true := by
  decide +kernel
theorem c753trr_closed : every (GhostNGram.checkLocal c753M c753S 1) c753trr.values = true := by
  decide +kernel
theorem c753tr_closed : every (GhostNGram.checkLocal c753M c753S 1) c753tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 51) c753trl c753trr (by decide +kernel) c753trl_closed c753trr_closed
theorem c753t_closed : every (GhostNGram.checkLocal c753M c753S 1) c753t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3853) c753tl c753tr (by decide +kernel) c753tl_closed c753tr_closed
noncomputable def c753 : VerifiedNonhalting4 := ⟨c753M,
  GhostNGram.check_neverHalts c753M c753S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c753t_closed)⟩
noncomputable def c754M : Machine 4 := unpackMachine4 15106597447
noncomputable def c754tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfcc3f3fc0cf00fc030f0cc0f3000c00000c00c3003c0
noncomputable def c754tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cc7f31f0c4331ccc7ffc00c73fcf3f03fc3ff3031
noncomputable def c754tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3324) c754tll c754tlr
noncomputable def c754trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc32f0c8fcd3337ccdff3730d3c37c0dc034c0d0c37f0d
noncomputable def c754trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3ff3ff0fcf3f3c0ff03303cfff2f3c8ff200cf0f3
noncomputable def c754tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c754trl c754trr
noncomputable def c754t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13) c754tl c754tr
noncomputable def c754S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c754t⟩
theorem c754tll_closed : every (GhostNGram.checkLocal c754M c754S 1) c754tll.values = true := by
  decide +kernel
theorem c754tlr_closed : every (GhostNGram.checkLocal c754M c754S 1) c754tlr.values = true := by
  decide +kernel
theorem c754tl_closed : every (GhostNGram.checkLocal c754M c754S 1) c754tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3324) c754tll c754tlr (by decide +kernel) c754tll_closed c754tlr_closed
theorem c754trl_closed : every (GhostNGram.checkLocal c754M c754S 1) c754trl.values = true := by
  decide +kernel
theorem c754trr_closed : every (GhostNGram.checkLocal c754M c754S 1) c754trr.values = true := by
  decide +kernel
theorem c754tr_closed : every (GhostNGram.checkLocal c754M c754S 1) c754tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c754trl c754trr (by decide +kernel) c754trl_closed c754trr_closed
theorem c754t_closed : every (GhostNGram.checkLocal c754M c754S 1) c754t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13) c754tl c754tr (by decide +kernel) c754tl_closed c754tr_closed
noncomputable def c754 : VerifiedNonhalting4 := ⟨c754M,
  GhostNGram.check_neverHalts c754M c754S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c754t_closed)⟩
noncomputable def c755M : Machine 4 := unpackMachine4 16386597447
noncomputable def c755tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfcf3f3fc003f30fc0f033c00000cc0f300fc0
noncomputable def c755tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f313034331ccc4f3100c7031cff0ffcfff0c31
noncomputable def c755tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1020) c755tll c755tlr
noncomputable def c755trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3233c8fcdff34c32fc34ccd0c3730d3c37ccd
noncomputable def c755trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfff3f3c0ff0ff03cf0f33fcbff2c0cc3f3
noncomputable def c755tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c755trl c755trr
noncomputable def c755t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15373) c755tl c755tr
noncomputable def c755S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c755t⟩
theorem c755tll_closed : every (GhostNGram.checkLocal c755M c755S 1) c755tll.values = true := by
  decide +kernel
theorem c755tlr_closed : every (GhostNGram.checkLocal c755M c755S 1) c755tlr.values = true := by
  decide +kernel
theorem c755tl_closed : every (GhostNGram.checkLocal c755M c755S 1) c755tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1020) c755tll c755tlr (by decide +kernel) c755tll_closed c755tlr_closed
theorem c755trl_closed : every (GhostNGram.checkLocal c755M c755S 1) c755trl.values = true := by
  decide +kernel
theorem c755trr_closed : every (GhostNGram.checkLocal c755M c755S 1) c755trr.values = true := by
  decide +kernel
theorem c755tr_closed : every (GhostNGram.checkLocal c755M c755S 1) c755tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c755trl c755trr (by decide +kernel) c755trl_closed c755trr_closed
theorem c755t_closed : every (GhostNGram.checkLocal c755M c755S 1) c755t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15373) c755tl c755tr (by decide +kernel) c755tl_closed c755tr_closed
noncomputable def c755 : VerifiedNonhalting4 := ⟨c755M,
  GhostNGram.check_neverHalts c755M c755S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c755t_closed)⟩
noncomputable def c756M : Machine 4 := unpackMachine4 2434597447
noncomputable def c756t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3033c03cc323034ccd33cb3fc00c70fc00000fc0ff3031
noncomputable def c756S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c756t⟩
theorem c756t_closed : every (GhostNGram.checkLocal c756M c756S 1) c756t.values = true := by
  decide +kernel
noncomputable def c756 : VerifiedNonhalting4 := ⟨c756M,
  GhostNGram.check_neverHalts c756M c756S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c756t_closed)⟩
noncomputable def c757M : Machine 4 := unpackMachine4 3714597447
noncomputable def c757t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3033c03cc323034ccd33cb3fc00c70fc00000fc0ff3031
noncomputable def c757S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c757t⟩
theorem c757t_closed : every (GhostNGram.checkLocal c757M c757S 1) c757t.values = true := by
  decide +kernel
noncomputable def c757 : VerifiedNonhalting4 := ⟨c757M,
  GhostNGram.check_neverHalts c757M c757S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c757t_closed)⟩
noncomputable def c758M : Machine 4 := unpackMachine4 4994597447
noncomputable def c758tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0c43313ff3ffc00c70fc0ff30c000000c003f33fc
noncomputable def c758tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3033c03cc3233cbcf23337ccd3cc7f313034032
noncomputable def c758t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13105) c758tl c758tr
noncomputable def c758S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c758t⟩
theorem c758tl_closed : every (GhostNGram.checkLocal c758M c758S 1) c758tl.values = true := by
  decide +kernel
theorem c758tr_closed : every (GhostNGram.checkLocal c758M c758S 1) c758tr.values = true := by
  decide +kernel
theorem c758t_closed : every (GhostNGram.checkLocal c758M c758S 1) c758t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13105) c758tl c758tr (by decide +kernel) c758tl_closed c758tr_closed
noncomputable def c758 : VerifiedNonhalting4 := ⟨c758M,
  GhostNGram.check_neverHalts c758M c758S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c758t_closed)⟩
noncomputable def c759M : Machine 4 := unpackMachine4 15234597447
noncomputable def c759tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3fccff0cfc03f30fcf3f0fc0ff003c00000c00cf00c3c
noncomputable def c759tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3037c0dfcc400dc034331ccc7031fff0031f0c4f31
noncomputable def c759tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4092) c759tll c759tlr
noncomputable def c759trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcf2f3c80f230cbc32c3cbccd3f37f0dcc34f0d3337fcd
noncomputable def c759trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3ff3ff0fcf3f3c0ff03303cfff2cfc8ff200cf0f3
noncomputable def c759tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c759trl c759trr
noncomputable def c759t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 781) c759tl c759tr
noncomputable def c759S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c759t⟩
theorem c759tll_closed : every (GhostNGram.checkLocal c759M c759S 1) c759tll.values = true := by
  decide +kernel
theorem c759tlr_closed : every (GhostNGram.checkLocal c759M c759S 1) c759tlr.values = true := by
  decide +kernel
theorem c759tl_closed : every (GhostNGram.checkLocal c759M c759S 1) c759tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4092) c759tll c759tlr (by decide +kernel) c759tll_closed c759tlr_closed
theorem c759trl_closed : every (GhostNGram.checkLocal c759M c759S 1) c759trl.values = true := by
  decide +kernel
theorem c759trr_closed : every (GhostNGram.checkLocal c759M c759S 1) c759trr.values = true := by
  decide +kernel
theorem c759tr_closed : every (GhostNGram.checkLocal c759M c759S 1) c759tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c759trl c759trr (by decide +kernel) c759trl_closed c759trr_closed
theorem c759t_closed : every (GhostNGram.checkLocal c759M c759S 1) c759t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 781) c759tl c759tr (by decide +kernel) c759tl_closed c759tr_closed
noncomputable def c759 : VerifiedNonhalting4 := ⟨c759M,
  GhostNGram.check_neverHalts c759M c759S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c759t_closed)⟩
noncomputable def c760M : Machine 4 := unpackMachine4 16514597447
noncomputable def c760tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x31c0c73fc3ff3ffc33f3cfc00000fcc3f03fc
noncomputable def c760tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0fccf2f3cb033f334c323037c0d3337c32
noncomputable def c760t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3121) c760tl c760tr
noncomputable def c760S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c760t⟩
theorem c760tl_closed : every (GhostNGram.checkLocal c760M c760S 1) c760tl.values = true := by
  decide +kernel
theorem c760tr_closed : every (GhostNGram.checkLocal c760M c760S 1) c760tr.values = true := by
  decide +kernel
theorem c760t_closed : every (GhostNGram.checkLocal c760M c760S 1) c760t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3121) c760tl c760tr (by decide +kernel) c760tl_closed c760tr_closed
noncomputable def c760 : VerifiedNonhalting4 := ⟨c760M,
  GhostNGram.check_neverHalts c760M c760S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c760t_closed)⟩
noncomputable def c761M : Machine 4 := unpackMachine4 17794597447
noncomputable def c761t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3033c0fcc323034ccd33cb3fc00c70fc00000fc0ff3031
noncomputable def c761S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c761t⟩
theorem c761t_closed : every (GhostNGram.checkLocal c761M c761S 1) c761t.values = true := by
  decide +kernel
noncomputable def c761 : VerifiedNonhalting4 := ⟨c761M,
  GhostNGram.check_neverHalts c761M c761S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c761t_closed)⟩
noncomputable def c762M : Machine 4 := unpackMachine4 2498597447
noncomputable def c762t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3f03333ccc0d00000fc00c4c32
noncomputable def c762S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c762t⟩
theorem c762t_closed : every (GhostNGram.checkLocal c762M c762S 1) c762t.values = true := by
  decide +kernel
noncomputable def c762 : VerifiedNonhalting4 := ⟨c762M,
  GhostNGram.check_neverHalts c762M c762S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c762t_closed)⟩
noncomputable def c763M : Machine 4 := unpackMachine4 3778597447
noncomputable def c763t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3f03333cc00f30340cd00000fc00c4c32
noncomputable def c763S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c763t⟩
theorem c763t_closed : every (GhostNGram.checkLocal c763M c763S 1) c763t.values = true := by
  decide +kernel
noncomputable def c763 : VerifiedNonhalting4 := ⟨c763M,
  GhostNGram.check_neverHalts c763M c763S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c763t_closed)⟩
noncomputable def c764M : Machine 4 := unpackMachine4 8898597447
noncomputable def c764t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cfcfccff3c3cf033cccccf330c8c0d3c340fc000030000c4f32
noncomputable def c764S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c764t⟩
theorem c764t_closed : every (GhostNGram.checkLocal c764M c764S 1) c764t.values = true := by
  decide +kernel
noncomputable def c764 : VerifiedNonhalting4 := ⟨c764M,
  GhostNGram.check_neverHalts c764M c764S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c764t_closed)⟩
noncomputable def c765M : Machine 4 := unpackMachine4 11458597447
noncomputable def c765tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3323cc8fcd3c34ccd30c80310cc40fc00000c00ff0c0d
noncomputable def c765tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3f3cfc03f30fc33ccf3cfcf3333fcb033c3ccff3
noncomputable def c765t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c765tl c765tr
noncomputable def c765S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c765t⟩
theorem c765tl_closed : every (GhostNGram.checkLocal c765M c765S 1) c765tl.values = true := by
  decide +kernel
theorem c765tr_closed : every (GhostNGram.checkLocal c765M c765S 1) c765tr.values = true := by
  decide +kernel
theorem c765t_closed : every (GhostNGram.checkLocal c765M c765S 1) c765t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c765tl c765tr (by decide +kernel) c765tl_closed c765tr_closed
noncomputable def c765 : VerifiedNonhalting4 := ⟨c765M,
  GhostNGram.check_neverHalts c765M c765S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c765t_closed)⟩
noncomputable def c766M : Machine 4 := unpackMachine4 15298597447
noncomputable def c766t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fffffff3cf03333cc3fff0340313034cfc00000fcf3f0c32
noncomputable def c766S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c766t⟩
theorem c766t_closed : every (GhostNGram.checkLocal c766M c766S 1) c766t.values = true := by
  decide +kernel
noncomputable def c766 : VerifiedNonhalting4 := ⟨c766M,
  GhostNGram.check_neverHalts c766M c766S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c766t_closed)⟩
noncomputable def c767M : Machine 4 := unpackMachine4 16578597447
noncomputable def c767tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c0d333703130c4c0d33f3cfc00000fcc3f0031
noncomputable def c767tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffc3ffcffcfff33cfcf330cbc32c0cf03f
noncomputable def c767t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c767tl c767tr
noncomputable def c767S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c767t⟩
theorem c767tl_closed : every (GhostNGram.checkLocal c767M c767S 1) c767tl.values = true := by
  decide +kernel
theorem c767tr_closed : every (GhostNGram.checkLocal c767M c767S 1) c767tr.values = true := by
  decide +kernel
theorem c767t_closed : every (GhostNGram.checkLocal c767M c767S 1) c767t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c767tl c767tr (by decide +kernel) c767tl_closed c767tr_closed
noncomputable def c767 : VerifiedNonhalting4 := ⟨c767M,
  GhostNGram.check_neverHalts c767M c767S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c767t_closed)⟩
noncomputable def c768M : Machine 4 := unpackMachine4 24258597447
noncomputable def c768tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcd0cc4c0d33343fc00003c003f0031
noncomputable def c768tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33ffc0ff0ff0fff03333c83f23fc8cf3
noncomputable def c768t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c768tl c768tr
noncomputable def c768S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c768t⟩
theorem c768tl_closed : every (GhostNGram.checkLocal c768M c768S 1) c768tl.values = true := by
  decide +kernel
theorem c768tr_closed : every (GhostNGram.checkLocal c768M c768S 1) c768tr.values = true := by
  decide +kernel
theorem c768t_closed : every (GhostNGram.checkLocal c768M c768S 1) c768t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c768tl c768tr (by decide +kernel) c768tl_closed c768tr_closed
noncomputable def c768 : VerifiedNonhalting4 := ⟨c768M,
  GhostNGram.check_neverHalts c768M c768S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c768t_closed)⟩
noncomputable def c769M : Machine 4 := unpackMachine4 207429447
noncomputable def c769t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc30c3800333c803230c800e30340310cc40fc00000c00ff0ccd
noncomputable def c769S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c769t⟩
theorem c769t_closed : every (GhostNGram.checkLocal c769M c769S 1) c769t.values = true := by
  decide +kernel
noncomputable def c769 : VerifiedNonhalting4 := ⟨c769M,
  GhostNGram.check_neverHalts c769M c769S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c769t_closed)⟩
noncomputable def c770M : Machine 4 := unpackMachine4 719429447
noncomputable def c770tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3f03fcc3f0f3c03f0cfcf3030c03300f000000c000300c3c
noncomputable def c770tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x300d3037cf13cc7f310037c310cc40313ff3ffcc0c7331
noncomputable def c770tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13308) c770tll c770tlr
noncomputable def c770trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33cbcf23cc8c32f0cbf3200c8ccdf334f0d0c3730dfc37032
noncomputable def c770trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf3c3cc33300cf033cccf30e3c3bc0ec038c0e0c3bf0e
noncomputable def c770tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 14) c770trl c770trr
noncomputable def c770t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15373) c770tl c770tr
noncomputable def c770S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c770t⟩
theorem c770tll_closed : every (GhostNGram.checkLocal c770M c770S 1) c770tll.values = true := by
  decide +kernel
theorem c770tlr_closed : every (GhostNGram.checkLocal c770M c770S 1) c770tlr.values = true := by
  decide +kernel
theorem c770tl_closed : every (GhostNGram.checkLocal c770M c770S 1) c770tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13308) c770tll c770tlr (by decide +kernel) c770tll_closed c770tlr_closed
theorem c770trl_closed : every (GhostNGram.checkLocal c770M c770S 1) c770trl.values = true := by
  decide +kernel
theorem c770trr_closed : every (GhostNGram.checkLocal c770M c770S 1) c770trr.values = true := by
  decide +kernel
theorem c770tr_closed : every (GhostNGram.checkLocal c770M c770S 1) c770tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 14) c770trl c770trr (by decide +kernel) c770trl_closed c770trr_closed
theorem c770t_closed : every (GhostNGram.checkLocal c770M c770S 1) c770t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15373) c770tl c770tr (by decide +kernel) c770tl_closed c770tr_closed
noncomputable def c770 : VerifiedNonhalting4 := ⟨c770M,
  GhostNGram.check_neverHalts c770M c770S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c770t_closed)⟩
noncomputable def c771M : Machine 4 := unpackMachine4 239429447
noncomputable def c771tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x228100169d3f500005bf4fd405c2ba7a750170aa529d405c2af4a75000059f4fd405c2a03a75000006b1dbac0016001f5000000009694000000004000006b07100000183a5a5170a9d29d40
noncomputable def c771tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x2eb0748a0000fd60e08002800048a02e00000e0800ba758975002efd625d40001f5838202e0f4eb1540b81d3ac5502e094eb15400000fac2d001a0002494006eb079250001a7eb0b400b9f58975
noncomputable def c771tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 101589633) c771tll c771tlr
noncomputable def c771trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x215825294ea856003a53aa1581d294ea02e1a7e9f880b8253a7e202e0f4e9f8a15800074ea02e003e9f88005a758ec20001ac4977800000125b602e09d62a780b83f58a9e000183c96d80b81d3a7e2
noncomputable def c771trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x5c2af4ea18d70ae9fa8635c2a74ea18c005bf5884b5c2a03ea18d70aa53a86300167d6212c005800084b0017ac1e12e158274f4ea8561a7a53aa1581f4f4ea8560fd3d3a8005a75884b
noncomputable def c771tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2291429184746) c771trl c771trr
noncomputable def c771t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 49424992926) c771tl c771tr
noncomputable def c771S : GhostNGram.Certificate 4 := ⟨(unpackWindows 19 3 5 0x1a7e9e9d253a3a7403e9fac27583eb0fd3d3a79f4fd3d2f4a52949d2901d3ac1c0038000), (unpackWindows 4 3 5 0x5c2a05c00058000), c771t⟩
theorem c771tll_closed : every (GhostNGram.checkLocal c771M c771S 2) c771tll.values = true := by
  decide +kernel
theorem c771tlr_closed : every (GhostNGram.checkLocal c771M c771S 2) c771tlr.values = true := by
  decide +kernel
theorem c771tl_closed : every (GhostNGram.checkLocal c771M c771S 2) c771tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 101589633) c771tll c771tlr (by decide +kernel) c771tll_closed c771tlr_closed
theorem c771trl_closed : every (GhostNGram.checkLocal c771M c771S 2) c771trl.values = true := by
  decide +kernel
theorem c771trr_closed : every (GhostNGram.checkLocal c771M c771S 2) c771trr.values = true := by
  decide +kernel
theorem c771tr_closed : every (GhostNGram.checkLocal c771M c771S 2) c771tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2291429184746) c771trl c771trr (by decide +kernel) c771trl_closed c771trr_closed
theorem c771t_closed : every (GhostNGram.checkLocal c771M c771S 2) c771t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 49424992926) c771tl c771tr (by decide +kernel) c771tl_closed c771tr_closed
noncomputable def c771 : VerifiedNonhalting4 := ⟨c771M,
  GhostNGram.check_neverHalts c771M c771S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c771t_closed)⟩
noncomputable def c772M : Machine 4 := unpackMachine4 751429447
noncomputable def c772t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30ccc3200f80310003c0003f0c0d
noncomputable def c772S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c772t⟩
theorem c772t_closed : every (GhostNGram.checkLocal c772M c772S 1) c772t.values = true := by
  decide +kernel
noncomputable def c772 : VerifiedNonhalting4 := ⟨c772M,
  GhostNGram.check_neverHalts c772M c772S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c772t_closed)⟩
noncomputable def c773M : Machine 4 := unpackMachine4 21769037447
noncomputable def c773t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x303ff03803f30cbcf13034c0ec3c703103c70fc00000fc00c4cf1
noncomputable def c773S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c773t⟩
theorem c773t_closed : every (GhostNGram.checkLocal c773M c773S 1) c773t.values = true := by
  decide +kernel
noncomputable def c773 : VerifiedNonhalting4 := ⟨c773M,
  GhostNGram.check_neverHalts c773M c773S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c773t_closed)⟩
noncomputable def c774M : Machine 4 := unpackMachine4 21797837447
noncomputable def c774t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3034c3230f80310003c0003f00f1
noncomputable def c774S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c774t⟩
theorem c774t_closed : every (GhostNGram.checkLocal c774M c774S 1) c774t.values = true := by
  decide +kernel
noncomputable def c774 : VerifiedNonhalting4 := ⟨c774M,
  GhostNGram.check_neverHalts c774M c774S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c774t_closed)⟩
noncomputable def c775M : Machine 4 := unpackMachine4 21801037447
noncomputable def c775tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x1a000249405b80008c90000fa3ca04b76800091d8dda000247400000022810000092ca0405b80076c4000000004000000009694bc6e001db100002e8f281
noncomputable def c775tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2ae8fa5d2de2ba3e974002824ba5d2de2092e976378824ba5dbc6eba3e34405bbe8f8d1016e092e346f1b824b8d1016eba3e346f1bbe8f8d1
noncomputable def c775tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3237197383881) c775tll c775tlr
noncomputable def c775trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x2de325d2efa378c974bbe2de2004aeba3788012bae000b25d2efa3788000382000a000122a378be8fa5d000afa3e974b78be8fa5d2de20000e080028012bae
noncomputable def c775trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x5bd1f47c7bc6f47d1f1ef1b80125b7016f25d1f1ef1bc9747c7000147d1e5c00000125b72de347d2efa378d1f4bbe000125d1e5c05b80125b7
noncomputable def c775tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 757025726) c775trl c775trr
noncomputable def c775t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2437576981085) c775tl c775tr
noncomputable def c775S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x147d24ba00127d1eba3c1258000), (unpackWindows 6 3 5 0x2f1b80b78de25bc40028000), c775t⟩
theorem c775tll_closed : every (GhostNGram.checkLocal c775M c775S 2) c775tll.values = true := by
  decide +kernel
theorem c775tlr_closed : every (GhostNGram.checkLocal c775M c775S 2) c775tlr.values = true := by
  decide +kernel
theorem c775tl_closed : every (GhostNGram.checkLocal c775M c775S 2) c775tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3237197383881) c775tll c775tlr (by decide +kernel) c775tll_closed c775tlr_closed
theorem c775trl_closed : every (GhostNGram.checkLocal c775M c775S 2) c775trl.values = true := by
  decide +kernel
theorem c775trr_closed : every (GhostNGram.checkLocal c775M c775S 2) c775trr.values = true := by
  decide +kernel
theorem c775tr_closed : every (GhostNGram.checkLocal c775M c775S 2) c775tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 757025726) c775trl c775trr (by decide +kernel) c775trl_closed c775trr_closed
theorem c775t_closed : every (GhostNGram.checkLocal c775M c775S 2) c775t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2437576981085) c775tl c775tr (by decide +kernel) c775tl_closed c775tr_closed
noncomputable def c775 : VerifiedNonhalting4 := ⟨c775M,
  GhostNGram.check_neverHalts c775M c775S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c775t_closed)⟩
noncomputable def c776M : Machine 4 := unpackMachine4 24386637447
noncomputable def c776t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xff00fcc3f030cc32f0c83c3303403130c40fc000003c33f3c0d
noncomputable def c776S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c776t⟩
theorem c776t_closed : every (GhostNGram.checkLocal c776M c776S 1) c776t.values = true := by
  decide +kernel
noncomputable def c776 : VerifiedNonhalting4 := ⟨c776M,
  GhostNGram.check_neverHalts c776M c776S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c776t_closed)⟩
noncomputable def c777M : Machine 4 := unpackMachine4 25026637447
noncomputable def c777tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc4f0313f3f033fc3cff030fc3c3f03c3c00000303c003f03cfc
noncomputable def c777tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf0cdfc337fc0d3cc37f30dfc0343c0d3ccc4300d3c034fc0d
noncomputable def c777tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64561) c777tll c777tlr
noncomputable def c777trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f303fcff0f2ff3c800f30f0cbfc32ff3343032fc0cbf332
noncomputable def c777trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3cff00ffc00ff0c3fc0cff3f0fc333f0c0fcf03f0f0fcf33f
noncomputable def c777tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 63) c777trl c777trr
noncomputable def c777t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64717) c777tl c777tr
noncomputable def c777S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30ccc00), (unpackWindows 3 3 2 0xf0c0), c777t⟩
theorem c777tll_closed : every (GhostNGram.checkLocal c777M c777S 2) c777tll.values = true := by
  decide +kernel
theorem c777tlr_closed : every (GhostNGram.checkLocal c777M c777S 2) c777tlr.values = true := by
  decide +kernel
theorem c777tl_closed : every (GhostNGram.checkLocal c777M c777S 2) c777tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64561) c777tll c777tlr (by decide +kernel) c777tll_closed c777tlr_closed
theorem c777trl_closed : every (GhostNGram.checkLocal c777M c777S 2) c777trl.values = true := by
  decide +kernel
theorem c777trr_closed : every (GhostNGram.checkLocal c777M c777S 2) c777trr.values = true := by
  decide +kernel
theorem c777tr_closed : every (GhostNGram.checkLocal c777M c777S 2) c777tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 63) c777trl c777trr (by decide +kernel) c777trl_closed c777trr_closed
theorem c777t_closed : every (GhostNGram.checkLocal c777M c777S 2) c777t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64717) c777tl c777tr (by decide +kernel) c777tl_closed c777tr_closed
noncomputable def c777 : VerifiedNonhalting4 := ⟨c777M,
  GhostNGram.check_neverHalts c777M c777S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c777t_closed)⟩
noncomputable def c778M : Machine 4 := unpackMachine4 197877447
noncomputable def c778tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33d00c703130f40fc0000cc0f3030fc
noncomputable def c778tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf30fc03330cc323cf7f3dc0cb00e
noncomputable def c778t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13117) c778tl c778tr
noncomputable def c778S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c778t⟩
theorem c778tl_closed : every (GhostNGram.checkLocal c778M c778S 1) c778tl.values = true := by
  decide +kernel
theorem c778tr_closed : every (GhostNGram.checkLocal c778M c778S 1) c778tr.values = true := by
  decide +kernel
theorem c778t_closed : every (GhostNGram.checkLocal c778M c778S 1) c778t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13117) c778tl c778tr (by decide +kernel) c778tl_closed c778tr_closed
noncomputable def c778 : VerifiedNonhalting4 := ⟨c778M,
  GhostNGram.check_neverHalts c778M c778S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c778t_closed)⟩
noncomputable def c779M : Machine 4 := unpackMachine4 201077447
noncomputable def c779tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33d00c703130f40fc0000cc0f3030fc
noncomputable def c779tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf30fc03330cc323cf7f3dc0cb00e
noncomputable def c779t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13117) c779tl c779tr
noncomputable def c779S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c779t⟩
theorem c779tl_closed : every (GhostNGram.checkLocal c779M c779S 1) c779tl.values = true := by
  decide +kernel
theorem c779tr_closed : every (GhostNGram.checkLocal c779M c779S 1) c779tr.values = true := by
  decide +kernel
theorem c779t_closed : every (GhostNGram.checkLocal c779M c779S 1) c779t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13117) c779tl c779tr (by decide +kernel) c779tl_closed c779tr_closed
noncomputable def c779 : VerifiedNonhalting4 := ⟨c779M,
  GhostNGram.check_neverHalts c779M c779S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c779t_closed)⟩
noncomputable def c780M : Machine 4 := unpackMachine4 213877447
noncomputable def c780tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0f403100f4c3d3303cc00000c00f0000fc
noncomputable def c780tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cc3300fc03330cc323cf7f3dc0cb00e
noncomputable def c780t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c780tl c780tr
noncomputable def c780S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c780t⟩
theorem c780tl_closed : every (GhostNGram.checkLocal c780M c780S 1) c780tl.values = true := by
  decide +kernel
theorem c780tr_closed : every (GhostNGram.checkLocal c780M c780S 1) c780tr.values = true := by
  decide +kernel
theorem c780t_closed : every (GhostNGram.checkLocal c780M c780S 1) c780t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c780tl c780tr (by decide +kernel) c780tl_closed c780tr_closed
noncomputable def c780 : VerifiedNonhalting4 := ⟨c780M,
  GhostNGram.check_neverHalts c780M c780S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c780t_closed)⟩
noncomputable def c781M : Machine 4 := unpackMachine4 217077447
noncomputable def c781tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30f403130c7c3103f0cfc0000cc0f303cfc
noncomputable def c781tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf30f00ef00ccc3c0c8c320cf4f3dfcf7c32
noncomputable def c781t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c781tl c781tr
noncomputable def c781S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c781t⟩
theorem c781tl_closed : every (GhostNGram.checkLocal c781M c781S 1) c781tl.values = true := by
  decide +kernel
theorem c781tr_closed : every (GhostNGram.checkLocal c781M c781S 1) c781tr.values = true := by
  decide +kernel
theorem c781t_closed : every (GhostNGram.checkLocal c781M c781S 1) c781t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c781tl c781tr (by decide +kernel) c781tl_closed c781tr_closed
noncomputable def c781 : VerifiedNonhalting4 := ⟨c781M,
  GhostNGram.check_neverHalts c781M c781S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c781t_closed)⟩
noncomputable def c782M : Machine 4 := unpackMachine4 220277447
noncomputable def c782tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3df3f003130f40fc0000cc0f300cfc
noncomputable def c782tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cc3c03bc03330cc323cf7f3dc0cbc32
noncomputable def c782t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c782tl c782tr
noncomputable def c782S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c782t⟩
theorem c782tl_closed : every (GhostNGram.checkLocal c782M c782S 1) c782tl.values = true := by
  decide +kernel
theorem c782tr_closed : every (GhostNGram.checkLocal c782M c782S 1) c782tr.values = true := by
  decide +kernel
theorem c782t_closed : every (GhostNGram.checkLocal c782M c782S 1) c782t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c782tl c782tr (by decide +kernel) c782tl_closed c782tr_closed
noncomputable def c782 : VerifiedNonhalting4 := ⟨c782M,
  GhostNGram.check_neverHalts c782M c782S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c782t_closed)⟩
noncomputable def c783M : Machine 4 := unpackMachine4 223477447
noncomputable def c783t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf30fc03330f00ec0c8c32300cf3d30f433d03f00003303cc000c7f3d
noncomputable def c783S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c783t⟩
theorem c783t_closed : every (GhostNGram.checkLocal c783M c783S 1) c783t.values = true := by
  decide +kernel
noncomputable def c783 : VerifiedNonhalting4 := ⟨c783M,
  GhostNGram.check_neverHalts c783M c783S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c783t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part062
