import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part124
noncomputable def c713M : Machine 4 := unpackMachine4 14973761257
noncomputable def c713tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x200fb0c13307cc1f03300100c303030300c1
noncomputable def c713tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3fc0ffc3fccffc3cccf330fbc3e03cfcf3
noncomputable def c713t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12350) c713tl c713tr
noncomputable def c713S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c713t⟩
theorem c713tl_closed : every (GhostNGram.checkLocal c713M c713S 1) c713tl.values = true := by
  decide +kernel
theorem c713tr_closed : every (GhostNGram.checkLocal c713M c713S 1) c713tr.values = true := by
  decide +kernel
theorem c713t_closed : every (GhostNGram.checkLocal c713M c713S 1) c713t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12350) c713tl c713tr (by decide +kernel) c713tl_closed c713tr_closed
noncomputable def c713 : VerifiedNonhalting4 := ⟨c713M,
  GhostNGram.check_neverHalts c713M c713S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c713t_closed)⟩
noncomputable def c714M : Machine 4 := unpackMachine4 14972865437
noncomputable def c714t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3fcf3e03ccc3e3f3403e0cf80c130f0f3cf3c0030f0c3f30ffc0ccd
noncomputable def c714S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c714t⟩
theorem c714t_closed : every (GhostNGram.checkLocal c714M c714S 1) c714t.values = true := by
  decide +kernel
noncomputable def c714 : VerifiedNonhalting4 := ⟨c714M,
  GhostNGram.check_neverHalts c714M c714S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c714t_closed)⟩
noncomputable def c715M : Machine 4 := unpackMachine4 14972945437
noncomputable def c715tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfdf3f4ffcfff00c1f0f0cfc00c3c3030f3cfc
noncomputable def c715tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffc3f303fc3ff3ffbffe30f8cfe0ff80f3
noncomputable def c715t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c715tl c715tr
noncomputable def c715S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c715t⟩
theorem c715tl_closed : every (GhostNGram.checkLocal c715M c715S 1) c715tl.values = true := by
  decide +kernel
theorem c715tr_closed : every (GhostNGram.checkLocal c715M c715S 1) c715tr.values = true := by
  decide +kernel
theorem c715t_closed : every (GhostNGram.checkLocal c715M c715S 1) c715t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c715tl c715tr (by decide +kernel) c715tl_closed c715tr_closed
noncomputable def c715 : VerifiedNonhalting4 := ⟨c715M,
  GhostNGram.check_neverHalts c715M c715S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c715t_closed)⟩
noncomputable def c716M : Machine 4 := unpackMachine4 18813761257
noncomputable def c716tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ec0f80023307cc1f00b0010304c0c00c3030f0330c1
noncomputable def c716tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ffcfff0fc0ffc3fccf3f3cc0f3f0fbc33c3ccc3f
noncomputable def c716t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c716tl c716tr
noncomputable def c716S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c716t⟩
theorem c716tl_closed : every (GhostNGram.checkLocal c716M c716S 1) c716tl.values = true := by
  decide +kernel
theorem c716tr_closed : every (GhostNGram.checkLocal c716M c716S 1) c716tr.values = true := by
  decide +kernel
theorem c716t_closed : every (GhostNGram.checkLocal c716M c716S 1) c716t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c716tl c716tr (by decide +kernel) c716tl_closed c716tr_closed
noncomputable def c716 : VerifiedNonhalting4 := ⟨c716M,
  GhostNGram.check_neverHalts c716M c716S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c716t_closed)⟩
noncomputable def c717M : Machine 4 := unpackMachine4 18813761337
noncomputable def c717t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30fc0ff30fbc3303cc0c1f008c0c00c000cf03003e
noncomputable def c717S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c717t⟩
theorem c717t_closed : every (GhostNGram.checkLocal c717M c717S 1) c717t.values = true := by
  decide +kernel
noncomputable def c717 : VerifiedNonhalting4 := ⟨c717M,
  GhostNGram.check_neverHalts c717M c717S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c717t_closed)⟩
noncomputable def c718M : Machine 4 := unpackMachine4 18813761377
noncomputable def c718t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cff03fccff30ffc3303cfc3f30fbc0200fbc0c00c0c0c0307c3e
noncomputable def c718S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c718t⟩
theorem c718t_closed : every (GhostNGram.checkLocal c718M c718S 1) c718t.values = true := by
  decide +kernel
noncomputable def c718 : VerifiedNonhalting4 := ⟨c718M,
  GhostNGram.check_neverHalts c718M c718S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c718t_closed)⟩
noncomputable def c719M : Machine 4 := unpackMachine4 18813761537
noncomputable def c719tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc3ef00803e0304ffcfff03c1f3f00fc33f0c3c00c03f0f0f03fc
noncomputable def c719tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fffffff3fc0ff33fc3ff30fc0f30fccffe33f83fef0cfc3f
noncomputable def c719t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c719tl c719tr
noncomputable def c719S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c719t⟩
theorem c719tl_closed : every (GhostNGram.checkLocal c719M c719S 1) c719tl.values = true := by
  decide +kernel
theorem c719tr_closed : every (GhostNGram.checkLocal c719M c719S 1) c719tr.values = true := by
  decide +kernel
theorem c719t_closed : every (GhostNGram.checkLocal c719M c719S 1) c719t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c719tl c719tr (by decide +kernel) c719tl_closed c719tr_closed
noncomputable def c719 : VerifiedNonhalting4 := ⟨c719M,
  GhostNGram.check_neverHalts c719M c719S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c719t_closed)⟩
noncomputable def c720M : Machine 4 := unpackMachine4 18813761577
noncomputable def c720tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3f8c3e03f8cfe0307c0200c0c3cf0f003e
noncomputable def c720tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffcff0ffcffff0fc0ff03cc3f330fccff
noncomputable def c720t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15411) c720tl c720tr
noncomputable def c720S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c720t⟩
theorem c720tl_closed : every (GhostNGram.checkLocal c720M c720S 1) c720tl.values = true := by
  decide +kernel
theorem c720tr_closed : every (GhostNGram.checkLocal c720M c720S 1) c720tr.values = true := by
  decide +kernel
theorem c720t_closed : every (GhostNGram.checkLocal c720M c720S 1) c720t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15411) c720tl c720tr (by decide +kernel) c720tl_closed c720tr_closed
noncomputable def c720 : VerifiedNonhalting4 := ⟨c720M,
  GhostNGram.check_neverHalts c720M c720S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c720t_closed)⟩
noncomputable def c721M : Machine 4 := unpackMachine4 18814625217
noncomputable def c721tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3c0cff0333ccfbf03e0ccfbf33e000fbf0cdfc0c800c1000c3f0303c334303e
noncomputable def c721tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3f3fffcff033fcf0fffc3fc3cfffccfc333f3ccfc303f3c3cff0f3fc0fc00ff
noncomputable def c721t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 243) c721tl c721tr
noncomputable def c721S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xfcf0c0), c721t⟩
theorem c721tl_closed : every (GhostNGram.checkLocal c721M c721S 2) c721tl.values = true := by
  decide +kernel
theorem c721tr_closed : every (GhostNGram.checkLocal c721M c721S 2) c721tr.values = true := by
  decide +kernel
theorem c721t_closed : every (GhostNGram.checkLocal c721M c721S 2) c721t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 243) c721tl c721tr (by decide +kernel) c721tl_closed c721tr_closed
noncomputable def c721 : VerifiedNonhalting4 := ⟨c721M,
  GhostNGram.check_neverHalts c721M c721S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c721t_closed)⟩
noncomputable def c722M : Machine 4 := unpackMachine4 18814633217
noncomputable def c722tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0cc03e30fbc3e3337ccd00c3c300307c32
noncomputable def c722tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3fff3f03fccfff0fc33f33cfcf330fcf3f
noncomputable def c722t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 243) c722tl c722tr
noncomputable def c722S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c722t⟩
theorem c722tl_closed : every (GhostNGram.checkLocal c722M c722S 1) c722tl.values = true := by
  decide +kernel
theorem c722tr_closed : every (GhostNGram.checkLocal c722M c722S 1) c722tr.values = true := by
  decide +kernel
theorem c722t_closed : every (GhostNGram.checkLocal c722M c722S 1) c722t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 243) c722tl c722tr (by decide +kernel) c722tl_closed c722tr_closed
noncomputable def c722 : VerifiedNonhalting4 := ⟨c722M,
  GhostNGram.check_neverHalts c722M c722S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c722t_closed)⟩
noncomputable def c723M : Machine 4 := unpackMachine4 18814697217
noncomputable def c723tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3e03fbc323ff7ffd00f8cfdf3f40c100c3c300f043fd
noncomputable def c723tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfffffffcff03fccff0ffc3f330ffc330ff8ffe03cfc3f
noncomputable def c723t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c723tl c723tr
noncomputable def c723S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c723t⟩
theorem c723tl_closed : every (GhostNGram.checkLocal c723M c723S 1) c723tl.values = true := by
  decide +kernel
theorem c723tr_closed : every (GhostNGram.checkLocal c723M c723S 1) c723tr.values = true := by
  decide +kernel
theorem c723t_closed : every (GhostNGram.checkLocal c723M c723S 1) c723t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c723tl c723tr (by decide +kernel) c723tl_closed c723tr_closed
noncomputable def c723 : VerifiedNonhalting4 := ⟨c723M,
  GhostNGram.check_neverHalts c723M c723S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c723t_closed)⟩
noncomputable def c724M : Machine 4 := unpackMachine4 18814705217
noncomputable def c724tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fe3ff803e30f8cfe33f7cfd00c3c300307c32
noncomputable def c724tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffccfff3fc3ff30ffc3ff0cc0f30fcc0ff
noncomputable def c724t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16382) c724tl c724tr
noncomputable def c724S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c724t⟩
theorem c724tl_closed : every (GhostNGram.checkLocal c724M c724S 1) c724tl.values = true := by
  decide +kernel
theorem c724tr_closed : every (GhostNGram.checkLocal c724M c724S 1) c724tr.values = true := by
  decide +kernel
theorem c724t_closed : every (GhostNGram.checkLocal c724M c724S 1) c724t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16382) c724tl c724tr (by decide +kernel) c724tl_closed c724tr_closed
noncomputable def c724 : VerifiedNonhalting4 := ⟨c724M,
  GhostNGram.check_neverHalts c724M c724S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c724t_closed)⟩
noncomputable def c725M : Machine 4 := unpackMachine4 18814713217
noncomputable def c725tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c33f0c803e30f8cfd00c3c300307cfd
noncomputable def c725tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccff30ffc3f03ffcff
noncomputable def c725t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 243) c725tl c725tr
noncomputable def c725S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c725t⟩
theorem c725tl_closed : every (GhostNGram.checkLocal c725M c725S 1) c725tl.values = true := by
  decide +kernel
theorem c725tr_closed : every (GhostNGram.checkLocal c725M c725S 1) c725tr.values = true := by
  decide +kernel
theorem c725t_closed : every (GhostNGram.checkLocal c725M c725S 1) c725t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 243) c725tl c725tr (by decide +kernel) c725tl_closed c725tr_closed
noncomputable def c725 : VerifiedNonhalting4 := ⟨c725M,
  GhostNGram.check_neverHalts c725M c725S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c725t_closed)⟩
noncomputable def c726M : Machine 4 := unpackMachine4 18815361337
noncomputable def c726tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccc3c33f0c3333c0c00c000c303030c
noncomputable def c726tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3effc803e30fbf32ff300c1f0cbcf2
noncomputable def c726tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4044) c726tll c726tlr
noncomputable def c726trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff3fccc0f3f3cfffe3cfbf3ef3fbc33
noncomputable def c726trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffffcff3ffc0fff0fcf3ffcfccff
noncomputable def c726tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3135) c726trl c726trr
noncomputable def c726t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 830) c726tl c726tr
noncomputable def c726S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c726t⟩
theorem c726tll_closed : every (GhostNGram.checkLocal c726M c726S 1) c726tll.values = true := by
  decide +kernel
theorem c726tlr_closed : every (GhostNGram.checkLocal c726M c726S 1) c726tlr.values = true := by
  decide +kernel
theorem c726tl_closed : every (GhostNGram.checkLocal c726M c726S 1) c726tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4044) c726tll c726tlr (by decide +kernel) c726tll_closed c726tlr_closed
theorem c726trl_closed : every (GhostNGram.checkLocal c726M c726S 1) c726trl.values = true := by
  decide +kernel
theorem c726trr_closed : every (GhostNGram.checkLocal c726M c726S 1) c726trr.values = true := by
  decide +kernel
theorem c726tr_closed : every (GhostNGram.checkLocal c726M c726S 1) c726tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3135) c726trl c726trr (by decide +kernel) c726trl_closed c726trr_closed
theorem c726t_closed : every (GhostNGram.checkLocal c726M c726S 1) c726t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 830) c726tl c726tr (by decide +kernel) c726tl_closed c726tr_closed
noncomputable def c726 : VerifiedNonhalting4 := ⟨c726M,
  GhostNGram.check_neverHalts c726M c726S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c726t_closed)⟩
noncomputable def c727M : Machine 4 := unpackMachine4 18815361377
noncomputable def c727tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcf833e3cf8c3effc803ef0fbf320307c323f300303333cccff33cf2
noncomputable def c727tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ffff3fcfff03fcf3ffcfccff30ffcf3ffcff33fffbc3303cfc3f
noncomputable def c727t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15614) c727tl c727tr
noncomputable def c727S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c727t⟩
theorem c727tl_closed : every (GhostNGram.checkLocal c727M c727S 1) c727tl.values = true := by
  decide +kernel
theorem c727tr_closed : every (GhostNGram.checkLocal c727M c727S 1) c727tr.values = true := by
  decide +kernel
theorem c727t_closed : every (GhostNGram.checkLocal c727M c727S 1) c727t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15614) c727tl c727tr (by decide +kernel) c727tl_closed c727tr_closed
noncomputable def c727 : VerifiedNonhalting4 := ⟨c727M,
  GhostNGram.check_neverHalts c727M c727S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c727t_closed)⟩
noncomputable def c728M : Machine 4 := unpackMachine4 18815361537
noncomputable def c728tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3e03fbc3203043c100f83fc3ff0cfc00c03f0f3f3ffc
noncomputable def c728tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfffffffcff03fccff0ffc3f330ffc330ff8ffe03cfc3f
noncomputable def c728t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c728tl c728tr
noncomputable def c728S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c728t⟩
theorem c728tl_closed : every (GhostNGram.checkLocal c728M c728S 1) c728tl.values = true := by
  decide +kernel
theorem c728tr_closed : every (GhostNGram.checkLocal c728M c728S 1) c728tr.values = true := by
  decide +kernel
theorem c728t_closed : every (GhostNGram.checkLocal c728M c728S 1) c728t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c728tl c728tr (by decide +kernel) c728tl_closed c728tr_closed
noncomputable def c728 : VerifiedNonhalting4 := ⟨c728M,
  GhostNGram.check_neverHalts c728M c728S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c728t_closed)⟩
noncomputable def c729M : Machine 4 := unpackMachine4 18815361577
noncomputable def c729tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffefff8c3e33f83fe0307c3200c0cfcf3f003e
noncomputable def c729tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffcff0ffcffff0fc0ff03cc3f330fccff
noncomputable def c729t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15411) c729tl c729tr
noncomputable def c729S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c729t⟩
theorem c729tl_closed : every (GhostNGram.checkLocal c729M c729S 1) c729tl.values = true := by
  decide +kernel
theorem c729tr_closed : every (GhostNGram.checkLocal c729M c729S 1) c729tr.values = true := by
  decide +kernel
theorem c729t_closed : every (GhostNGram.checkLocal c729M c729S 1) c729t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15411) c729tl c729tr (by decide +kernel) c729tl_closed c729tr_closed
noncomputable def c729 : VerifiedNonhalting4 := ⟨c729M,
  GhostNGram.check_neverHalts c729M c729S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c729t_closed)⟩
noncomputable def c730M : Machine 4 := unpackMachine4 23934561277
noncomputable def c730tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33fbcfe30fbc3ec3f83f200f8fcc00c0ccc030703e
noncomputable def c730tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ff3ffcff303fccff03cccf3cff8ffefff83f3
noncomputable def c730t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1022) c730tl c730tr
noncomputable def c730S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c730t⟩
theorem c730tl_closed : every (GhostNGram.checkLocal c730M c730S 1) c730tl.values = true := by
  decide +kernel
theorem c730tr_closed : every (GhostNGram.checkLocal c730M c730S 1) c730tr.values = true := by
  decide +kernel
theorem c730t_closed : every (GhostNGram.checkLocal c730M c730S 1) c730t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1022) c730tl c730tr (by decide +kernel) c730tl_closed c730tr_closed
noncomputable def c730 : VerifiedNonhalting4 := ⟨c730M,
  GhostNGram.check_neverHalts c730M c730S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c730t_closed)⟩
noncomputable def c731M : Machine 4 := unpackMachine4 23934561477
noncomputable def c731tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfe00f8c3ef0f80c100c0cfc3ff03f2
noncomputable def c731tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfff03fccff0ffc0f30ff8ffefff83f3
noncomputable def c731t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15614) c731tl c731tr
noncomputable def c731S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c731t⟩
theorem c731tl_closed : every (GhostNGram.checkLocal c731M c731S 1) c731tl.values = true := by
  decide +kernel
theorem c731tr_closed : every (GhostNGram.checkLocal c731M c731S 1) c731tr.values = true := by
  decide +kernel
theorem c731t_closed : every (GhostNGram.checkLocal c731M c731S 1) c731t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15614) c731tl c731tr (by decide +kernel) c731tl_closed c731tr_closed
noncomputable def c731 : VerifiedNonhalting4 := ⟨c731M,
  GhostNGram.check_neverHalts c731M c731S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c731t_closed)⟩
noncomputable def c732M : Machine 4 := unpackMachine4 23934561497
noncomputable def c732t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ffff3fc3fff0fcffe03cc0ff30f83f200f8ffc00c0cfc0304cfe
noncomputable def c732S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c732t⟩
theorem c732t_closed : every (GhostNGram.checkLocal c732M c732S 1) c732t.values = true := by
  decide +kernel
noncomputable def c732 : VerifiedNonhalting4 := ⟨c732M,
  GhostNGram.check_neverHalts c732M c732S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c732t_closed)⟩
noncomputable def c733M : Machine 4 := unpackMachine4 3517761217
noncomputable def c733t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf03fcf3303f0f3c0f80f333cc0023307cc10304030c0c3001c30403e
noncomputable def c733S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c733t⟩
theorem c733t_closed : every (GhostNGram.checkLocal c733M c733S 1) c733t.values = true := by
  decide +kernel
noncomputable def c733 : VerifiedNonhalting4 := ⟨c733M,
  GhostNGram.check_neverHalts c733M c733S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c733t_closed)⟩
noncomputable def c734M : Machine 4 := unpackMachine4 3518081217
noncomputable def c734t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x300f0c008003e003cf0002000c0c00100304c002
noncomputable def c734S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c734t⟩
theorem c734t_closed : every (GhostNGram.checkLocal c734M c734S 2) c734t.values = true := by
  decide +kernel
noncomputable def c734 : VerifiedNonhalting4 := ⟨c734M,
  GhostNGram.check_neverHalts c734M c734S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c734t_closed)⟩
noncomputable def c735M : Machine 4 := unpackMachine4 3518609217
noncomputable def c735tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc0c1f0304c0010030700c1c0cc0c330000c0303000cc3c330
noncomputable def c735tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30032000fbfcc10033700cd0f3073cc1c3304ccc1f3304fcc1
noncomputable def c735tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3265) c735tll c735tlr
noncomputable def c735trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30cf3333ccc0f3f03cc0cf3f0cf800f300cfb033e30cfb00f3
noncomputable def c735trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfcc3c330fccc3cf30fff3cc300f0f3cf3cf33f3cf300f
noncomputable def c735tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 249075) c735trl c735trr
noncomputable def c735t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196670) c735tl c735tr
noncomputable def c735S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c735t⟩
theorem c735tll_closed : every (GhostNGram.checkLocal c735M c735S 2) c735tll.values = true := by
  decide +kernel
theorem c735tlr_closed : every (GhostNGram.checkLocal c735M c735S 2) c735tlr.values = true := by
  decide +kernel
theorem c735tl_closed : every (GhostNGram.checkLocal c735M c735S 2) c735tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3265) c735tll c735tlr (by decide +kernel) c735tll_closed c735tlr_closed
theorem c735trl_closed : every (GhostNGram.checkLocal c735M c735S 2) c735trl.values = true := by
  decide +kernel
theorem c735trr_closed : every (GhostNGram.checkLocal c735M c735S 2) c735trr.values = true := by
  decide +kernel
theorem c735tr_closed : every (GhostNGram.checkLocal c735M c735S 2) c735tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 249075) c735trl c735trr (by decide +kernel) c735trl_closed c735trr_closed
theorem c735t_closed : every (GhostNGram.checkLocal c735M c735S 2) c735t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196670) c735tl c735tr (by decide +kernel) c735tl_closed c735tr_closed
noncomputable def c735 : VerifiedNonhalting4 := ⟨c735M,
  GhostNGram.check_neverHalts c735M c735S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c735t_closed)⟩
noncomputable def c736M : Machine 4 := unpackMachine4 3518625217
noncomputable def c736tllll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3fcc3f3300fcc33f300ccc33330000c030303c0c0f330
noncomputable def c736tlllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33f0cf3c0fcf0ff3c3f0f00c3c330f03c3c03cf0
noncomputable def c736tlll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261936) c736tllll c736tlllr
noncomputable def c736tllrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x300c1fffc0c001003073ff03cfc3f3f00ffc0fff0
noncomputable def c736tllrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30d33f07cfc130034c3c1f0304ccc1f3307c3c1
noncomputable def c736tllr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49345) c736tllrl c736tllrr
noncomputable def c736tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209904) c736tlll c736tllr
noncomputable def c736tlrll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc33400cdc0334c0cdc3c34cf0d30c37c30d03c37cf0d
noncomputable def c736tlrlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3cdcf334fccdff337cccd033370ccd333343ccd
noncomputable def c736tlrl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209101) c736tlrll c736tlrlr
noncomputable def c736tlrrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcfcdfcf340fcdc3f3733cd30f37c3cd0cf34f3cd
noncomputable def c736tlrrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30c320c0cb3032030cbffcd0ff373fcd3ff370032
noncomputable def c736tlrr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 249805) c736tlrrl c736tlrrr
noncomputable def c736tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197581) c736tlrl c736tlrr
noncomputable def c736tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197389) c736tll c736tlr
noncomputable def c736trlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcccb033230ccbc3323f0cbfc32f30c83c32cf0c80332
noncomputable def c736trllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xff32f3cc83f32cfccb0f323cccbf33203cc8cf32
noncomputable def c736trll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209714) c736trlll c736trllr
noncomputable def c736trlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf33ef0cf8333ecccfb033e000fb003e00cf8c33e
noncomputable def c736trlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x300fecfcf8ff3effcfbcf3e03cfb0f3e33cf83f3e
noncomputable def c736trlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258878) c736trlrl c736trlrr
noncomputable def c736trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261938) c736trll c736trlr
noncomputable def c736trrll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xccf3f03cc0cf3c33cf00f3c0ffb0ffe003ccc0f3
noncomputable def c736trrlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x300ff0fcccff3f3fcffcf30f3cf3cf33f3ccc3f3
noncomputable def c736trrl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 249075) c736trrll c736trrlr
noncomputable def c736trrrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x330cfcfc3cff0fffc3ff30f0cc3f330f3cc3c3f0f
noncomputable def c736trrrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33fcf3f33ffccfccf3c3ccfc333ccccff333f3ccf
noncomputable def c736trrr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3279) c736trrrl c736trrrr
noncomputable def c736trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208911) c736trrl c736trrr
noncomputable def c736tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 199934) c736trl c736trr
noncomputable def c736t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52274) c736tl c736tr
noncomputable def c736S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c736t⟩
theorem c736tllll_closed : every (GhostNGram.checkLocal c736M c736S 2) c736tllll.values = true := by
  decide +kernel
theorem c736tlllr_closed : every (GhostNGram.checkLocal c736M c736S 2) c736tlllr.values = true := by
  decide +kernel
theorem c736tlll_closed : every (GhostNGram.checkLocal c736M c736S 2) c736tlll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261936) c736tllll c736tlllr (by decide +kernel) c736tllll_closed c736tlllr_closed
theorem c736tllrl_closed : every (GhostNGram.checkLocal c736M c736S 2) c736tllrl.values = true := by
  decide +kernel
theorem c736tllrr_closed : every (GhostNGram.checkLocal c736M c736S 2) c736tllrr.values = true := by
  decide +kernel
theorem c736tllr_closed : every (GhostNGram.checkLocal c736M c736S 2) c736tllr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49345) c736tllrl c736tllrr (by decide +kernel) c736tllrl_closed c736tllrr_closed
theorem c736tll_closed : every (GhostNGram.checkLocal c736M c736S 2) c736tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209904) c736tlll c736tllr (by decide +kernel) c736tlll_closed c736tllr_closed
theorem c736tlrll_closed : every (GhostNGram.checkLocal c736M c736S 2) c736tlrll.values = true := by
  decide +kernel
theorem c736tlrlr_closed : every (GhostNGram.checkLocal c736M c736S 2) c736tlrlr.values = true := by
  decide +kernel
theorem c736tlrl_closed : every (GhostNGram.checkLocal c736M c736S 2) c736tlrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209101) c736tlrll c736tlrlr (by decide +kernel) c736tlrll_closed c736tlrlr_closed
theorem c736tlrrl_closed : every (GhostNGram.checkLocal c736M c736S 2) c736tlrrl.values = true := by
  decide +kernel
theorem c736tlrrr_closed : every (GhostNGram.checkLocal c736M c736S 2) c736tlrrr.values = true := by
  decide +kernel
theorem c736tlrr_closed : every (GhostNGram.checkLocal c736M c736S 2) c736tlrr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 249805) c736tlrrl c736tlrrr (by decide +kernel) c736tlrrl_closed c736tlrrr_closed
theorem c736tlr_closed : every (GhostNGram.checkLocal c736M c736S 2) c736tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197581) c736tlrl c736tlrr (by decide +kernel) c736tlrl_closed c736tlrr_closed
theorem c736tl_closed : every (GhostNGram.checkLocal c736M c736S 2) c736tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197389) c736tll c736tlr (by decide +kernel) c736tll_closed c736tlr_closed
theorem c736trlll_closed : every (GhostNGram.checkLocal c736M c736S 2) c736trlll.values = true := by
  decide +kernel
theorem c736trllr_closed : every (GhostNGram.checkLocal c736M c736S 2) c736trllr.values = true := by
  decide +kernel
theorem c736trll_closed : every (GhostNGram.checkLocal c736M c736S 2) c736trll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209714) c736trlll c736trllr (by decide +kernel) c736trlll_closed c736trllr_closed
theorem c736trlrl_closed : every (GhostNGram.checkLocal c736M c736S 2) c736trlrl.values = true := by
  decide +kernel
theorem c736trlrr_closed : every (GhostNGram.checkLocal c736M c736S 2) c736trlrr.values = true := by
  decide +kernel
theorem c736trlr_closed : every (GhostNGram.checkLocal c736M c736S 2) c736trlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258878) c736trlrl c736trlrr (by decide +kernel) c736trlrl_closed c736trlrr_closed
theorem c736trl_closed : every (GhostNGram.checkLocal c736M c736S 2) c736trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261938) c736trll c736trlr (by decide +kernel) c736trll_closed c736trlr_closed
theorem c736trrll_closed : every (GhostNGram.checkLocal c736M c736S 2) c736trrll.values = true := by
  decide +kernel
theorem c736trrlr_closed : every (GhostNGram.checkLocal c736M c736S 2) c736trrlr.values = true := by
  decide +kernel
theorem c736trrl_closed : every (GhostNGram.checkLocal c736M c736S 2) c736trrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 249075) c736trrll c736trrlr (by decide +kernel) c736trrll_closed c736trrlr_closed
theorem c736trrrl_closed : every (GhostNGram.checkLocal c736M c736S 2) c736trrrl.values = true := by
  decide +kernel
theorem c736trrrr_closed : every (GhostNGram.checkLocal c736M c736S 2) c736trrrr.values = true := by
  decide +kernel
theorem c736trrr_closed : every (GhostNGram.checkLocal c736M c736S 2) c736trrr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3279) c736trrrl c736trrrr (by decide +kernel) c736trrrl_closed c736trrrr_closed
theorem c736trr_closed : every (GhostNGram.checkLocal c736M c736S 2) c736trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208911) c736trrl c736trrr (by decide +kernel) c736trrl_closed c736trrr_closed
theorem c736tr_closed : every (GhostNGram.checkLocal c736M c736S 2) c736tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 199934) c736trl c736trr (by decide +kernel) c736trl_closed c736trr_closed
theorem c736t_closed : every (GhostNGram.checkLocal c736M c736S 2) c736t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52274) c736tl c736tr (by decide +kernel) c736tl_closed c736tr_closed
noncomputable def c736 : VerifiedNonhalting4 := ⟨c736M,
  GhostNGram.check_neverHalts c736M c736S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c736t_closed)⟩
noncomputable def c737M : Machine 4 := unpackMachine4 3518633217
noncomputable def c737tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3e03370cd00c80c100c0c30c0070c1
noncomputable def c737tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0f33cfcf3303c0f3ccccf33fccf0f3
noncomputable def c737t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 819) c737tl c737tr
noncomputable def c737S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c737t⟩
theorem c737tl_closed : every (GhostNGram.checkLocal c737M c737S 1) c737tl.values = true := by
  decide +kernel
theorem c737tr_closed : every (GhostNGram.checkLocal c737M c737S 1) c737tr.values = true := by
  decide +kernel
theorem c737t_closed : every (GhostNGram.checkLocal c737M c737S 1) c737t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 819) c737tl c737tr (by decide +kernel) c737tl_closed c737tr_closed
noncomputable def c737 : VerifiedNonhalting4 := ⟨c737M,
  GhostNGram.check_neverHalts c737M c737S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c737t_closed)⟩
noncomputable def c738M : Machine 4 := unpackMachine4 3518697217
noncomputable def c738tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3203f70fdff073c13f0703df3070c1330700100c0c3003043c1
noncomputable def c738tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ccff03cccfffcf3f33fccc0ff3cf0f333cf0fec0f80fe03cc3f3
noncomputable def c738t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c738tl c738tr
noncomputable def c738S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c738t⟩
theorem c738tl_closed : every (GhostNGram.checkLocal c738M c738S 1) c738tl.values = true := by
  decide +kernel
theorem c738tr_closed : every (GhostNGram.checkLocal c738M c738S 1) c738tr.values = true := by
  decide +kernel
theorem c738t_closed : every (GhostNGram.checkLocal c738M c738S 1) c738t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c738tl c738tr (by decide +kernel) c738tl_closed c738tr_closed
noncomputable def c738 : VerifiedNonhalting4 := ⟨c738M,
  GhostNGram.check_neverHalts c738M c738S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c738t_closed)⟩
noncomputable def c739M : Machine 4 := unpackMachine4 3518713217
noncomputable def c739tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3e03cc0fdc3f403203070c100c0c30c00703d
noncomputable def c739tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf33cc0ff03cccfcfccff333cfcf30fcfff3
noncomputable def c739t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12531) c739tl c739tr
noncomputable def c739S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c739t⟩
theorem c739tl_closed : every (GhostNGram.checkLocal c739M c739S 1) c739tl.values = true := by
  decide +kernel
theorem c739tr_closed : every (GhostNGram.checkLocal c739M c739S 1) c739tr.values = true := by
  decide +kernel
theorem c739t_closed : every (GhostNGram.checkLocal c739M c739S 1) c739t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12531) c739tl c739tr (by decide +kernel) c739tl_closed c739tr_closed
noncomputable def c739 : VerifiedNonhalting4 := ⟨c739M,
  GhostNGram.check_neverHalts c739M c739S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c739t_closed)⟩
noncomputable def c740M : Machine 4 := unpackMachine4 3519369217
noncomputable def c740tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc034032cf04fc1ff040c1c3070f000c00f0c0043c1
noncomputable def c740tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccff33cff3ffccc0fc3cc3f303fb0fe03cf3f3
noncomputable def c740t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c740tl c740tr
noncomputable def c740S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c740t⟩
theorem c740tl_closed : every (GhostNGram.checkLocal c740M c740S 1) c740tl.values = true := by
  decide +kernel
theorem c740tr_closed : every (GhostNGram.checkLocal c740M c740S 1) c740tr.values = true := by
  decide +kernel
theorem c740t_closed : every (GhostNGram.checkLocal c740M c740S 1) c740t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c740tl c740tr (by decide +kernel) c740tl_closed c740tr_closed
noncomputable def c740 : VerifiedNonhalting4 := ⟨c740M,
  GhostNGram.check_neverHalts c740M c740S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c740t_closed)⟩
noncomputable def c741M : Machine 4 := unpackMachine4 3519809217
noncomputable def c741tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xffd33ff40fc1303f4c3fd0ffc0c001000c033f003fc000c1
noncomputable def c741tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xff3c0ff30c03c33cf00ff80ffe303c833f2000f800f3
noncomputable def c741t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196658) c741tl c741tr
noncomputable def c741S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c741t⟩
theorem c741tl_closed : every (GhostNGram.checkLocal c741M c741S 2) c741tl.values = true := by
  decide +kernel
theorem c741tr_closed : every (GhostNGram.checkLocal c741M c741S 2) c741tr.values = true := by
  decide +kernel
theorem c741t_closed : every (GhostNGram.checkLocal c741M c741S 2) c741t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196658) c741tl c741tr (by decide +kernel) c741tl_closed c741tr_closed
noncomputable def c741 : VerifiedNonhalting4 := ⟨c741M,
  GhostNGram.check_neverHalts c741M c741S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c741t_closed)⟩
noncomputable def c742M : Machine 4 := unpackMachine4 4797809217
noncomputable def c742t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x303cf0f0cfb0c200f80f3c0080c1033433000c0c303cc3302
noncomputable def c742S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c742t⟩
theorem c742t_closed : every (GhostNGram.checkLocal c742M c742S 1) c742t.values = true := by
  decide +kernel
noncomputable def c742 : VerifiedNonhalting4 := ⟨c742M,
  GhostNGram.check_neverHalts c742M c742S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c742t_closed)⟩
noncomputable def c743M : Machine 4 := unpackMachine4 4797825217
noncomputable def c743t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x303cf0f0cfb0c200f80f30c080cdc008f3000c0c300307302
noncomputable def c743S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c743t⟩
theorem c743t_closed : every (GhostNGram.checkLocal c743M c743S 1) c743t.values = true := by
  decide +kernel
noncomputable def c743 : VerifiedNonhalting4 := ⟨c743M,
  GhostNGram.check_neverHalts c743M c743S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c743t_closed)⟩
noncomputable def c744M : Machine 4 := unpackMachine4 4797905217
noncomputable def c744t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3c3c0f3303c03e0f0b3c20cfb30203f70023cc003030c033003070c2
noncomputable def c744S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c744t⟩
theorem c744t_closed : every (GhostNGram.checkLocal c744M c744S 1) c744t.values = true := by
  decide +kernel
noncomputable def c744 : VerifiedNonhalting4 := ⟨c744M,
  GhostNGram.check_neverHalts c744M c744S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c744t_closed)⟩
noncomputable def c745M : Machine 4 := unpackMachine4 4798633217
noncomputable def c745tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x333c33703200fb0c100c0c3003040cd
noncomputable def c745tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03fcf3303f0f33ccff3303cccf3
noncomputable def c745t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13107) c745tl c745tr
noncomputable def c745S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c745t⟩
theorem c745tl_closed : every (GhostNGram.checkLocal c745M c745S 1) c745tl.values = true := by
  decide +kernel
theorem c745tr_closed : every (GhostNGram.checkLocal c745M c745S 1) c745tr.values = true := by
  decide +kernel
theorem c745t_closed : every (GhostNGram.checkLocal c745M c745S 1) c745t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13107) c745tl c745tr (by decide +kernel) c745tl_closed c745tr_closed
noncomputable def c745 : VerifiedNonhalting4 := ⟨c745M,
  GhostNGram.check_neverHalts c745M c745S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c745t_closed)⟩
noncomputable def c746M : Machine 4 := unpackMachine4 4798697217
noncomputable def c746tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ec0fb0fdff040fdc0c83c1cf040c100c0c30c304fc1
noncomputable def c746tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccff33cc0f3fcfff3f03fcf30fcf0f3c3f80f333cf3f3
noncomputable def c746t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c746tl c746tr
noncomputable def c746S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c746t⟩
theorem c746tl_closed : every (GhostNGram.checkLocal c746M c746S 1) c746tl.values = true := by
  decide +kernel
theorem c746tr_closed : every (GhostNGram.checkLocal c746M c746S 1) c746tr.values = true := by
  decide +kernel
theorem c746t_closed : every (GhostNGram.checkLocal c746M c746S 1) c746t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c746tl c746tr (by decide +kernel) c746tl_closed c746tr_closed
noncomputable def c746 : VerifiedNonhalting4 := ⟨c746M,
  GhostNGram.check_neverHalts c746M c746S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c746t_closed)⟩
noncomputable def c747M : Machine 4 := unpackMachine4 4798713217
noncomputable def c747tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cf03200fb03ec3040fd00c0c3003070fd
noncomputable def c747tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf33cc0ff03cccfcfccff333cfcf30fcfff3
noncomputable def c747t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12531) c747tl c747tr
noncomputable def c747S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c747t⟩
theorem c747tl_closed : every (GhostNGram.checkLocal c747M c747S 1) c747tl.values = true := by
  decide +kernel
theorem c747tr_closed : every (GhostNGram.checkLocal c747M c747S 1) c747tr.values = true := by
  decide +kernel
theorem c747t_closed : every (GhostNGram.checkLocal c747M c747S 1) c747t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12531) c747tl c747tr (by decide +kernel) c747tl_closed c747tr_closed
noncomputable def c747 : VerifiedNonhalting4 := ⟨c747M,
  GhostNGram.check_neverHalts c747M c747S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c747t_closed)⟩
noncomputable def c748M : Machine 4 := unpackMachine4 4799409217
noncomputable def c748t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf0f03ccc0f00fb0f2cfc833ec0c80c10f34cf000c03303fc3332
noncomputable def c748S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c748t⟩
theorem c748t_closed : every (GhostNGram.checkLocal c748M c748S 1) c748t.values = true := by
  decide +kernel
noncomputable def c748 : VerifiedNonhalting4 := ⟨c748M,
  GhostNGram.check_neverHalts c748M c748S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c748t_closed)⟩
noncomputable def c749M : Machine 4 := unpackMachine4 4799425217
noncomputable def c749tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f340c10f043cdf3c0ff000c00f033c3ff0
noncomputable def c749tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x333e00fb03e0cfb0f2c0c8332cccb3f2
noncomputable def c749tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16333) c749tll c749tlr
noncomputable def c749trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fcccf3f3cc3f30ffb3fefcf80fec3f80f3
noncomputable def c749trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcf333fccf3f3ff0f303fc0f3c3c0cf
noncomputable def c749tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16371) c749trl c749trr
noncomputable def c749t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3902) c749tl c749tr
noncomputable def c749S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c749t⟩
theorem c749tll_closed : every (GhostNGram.checkLocal c749M c749S 1) c749tll.values = true := by
  decide +kernel
theorem c749tlr_closed : every (GhostNGram.checkLocal c749M c749S 1) c749tlr.values = true := by
  decide +kernel
theorem c749tl_closed : every (GhostNGram.checkLocal c749M c749S 1) c749tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16333) c749tll c749tlr (by decide +kernel) c749tll_closed c749tlr_closed
theorem c749trl_closed : every (GhostNGram.checkLocal c749M c749S 1) c749trl.values = true := by
  decide +kernel
theorem c749trr_closed : every (GhostNGram.checkLocal c749M c749S 1) c749trr.values = true := by
  decide +kernel
theorem c749tr_closed : every (GhostNGram.checkLocal c749M c749S 1) c749tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16371) c749trl c749trr (by decide +kernel) c749trl_closed c749trr_closed
theorem c749t_closed : every (GhostNGram.checkLocal c749M c749S 1) c749t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3902) c749tl c749tr (by decide +kernel) c749tl_closed c749tr_closed
noncomputable def c749 : VerifiedNonhalting4 := ⟨c749M,
  GhostNGram.check_neverHalts c749M c749S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c749t_closed)⟩
noncomputable def c750M : Machine 4 := unpackMachine4 4799505217
noncomputable def c750tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff80fec3f803ec0c83f2c0f8ffd0f043fd0fc003033c3cf00307ffd
noncomputable def c750tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fcf0f3cfcf333cc0ff03fccf3fcfcf30fcc0f33ffbffe33cfff3
noncomputable def c750t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13310) c750tl c750tr
noncomputable def c750S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c750t⟩
theorem c750tl_closed : every (GhostNGram.checkLocal c750M c750S 1) c750tl.values = true := by
  decide +kernel
theorem c750tr_closed : every (GhostNGram.checkLocal c750M c750S 1) c750tr.values = true := by
  decide +kernel
theorem c750t_closed : every (GhostNGram.checkLocal c750M c750S 1) c750t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13310) c750tl c750tr (by decide +kernel) c750tl_closed c750tr_closed
noncomputable def c750 : VerifiedNonhalting4 := ⟨c750M,
  GhostNGram.check_neverHalts c750M c750S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c750t_closed)⟩
noncomputable def c751M : Machine 4 := unpackMachine4 8638081457
noncomputable def c751t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0f300803e03cc0c100c003c3007002
noncomputable def c751S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c751t⟩
theorem c751t_closed : every (GhostNGram.checkLocal c751M c751S 1) c751t.values = true := by
  decide +kernel
noncomputable def c751 : VerifiedNonhalting4 := ⟨c751M,
  GhostNGram.check_neverHalts c751M c751S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c751t_closed)⟩
noncomputable def c752M : Machine 4 := unpackMachine4 8639681457
noncomputable def c752tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c07f01fcf0c01f007c3c0cf003c00c033030f0f3c
noncomputable def c752tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33f23fcb0f233cbcf2ff070323307cc13f07332
noncomputable def c752tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c752tll c752tlr
noncomputable def c752trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33cfcf33ffbffe03cf0fe0ff833e00fb03eccfb3fe
noncomputable def c752trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfcfff3cccff33c3cff03cf0f3fcfff3303ff0f
noncomputable def c752tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1011) c752trl c752trr
noncomputable def c752t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c752tl c752tr
noncomputable def c752S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c752t⟩
theorem c752tll_closed : every (GhostNGram.checkLocal c752M c752S 1) c752tll.values = true := by
  decide +kernel
theorem c752tlr_closed : every (GhostNGram.checkLocal c752M c752S 1) c752tlr.values = true := by
  decide +kernel
theorem c752tl_closed : every (GhostNGram.checkLocal c752M c752S 1) c752tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c752tll c752tlr (by decide +kernel) c752tll_closed c752tlr_closed
theorem c752trl_closed : every (GhostNGram.checkLocal c752M c752S 1) c752trl.values = true := by
  decide +kernel
theorem c752trr_closed : every (GhostNGram.checkLocal c752M c752S 1) c752trr.values = true := by
  decide +kernel
theorem c752tr_closed : every (GhostNGram.checkLocal c752M c752S 1) c752tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1011) c752trl c752trr (by decide +kernel) c752trl_closed c752trr_closed
theorem c752t_closed : every (GhostNGram.checkLocal c752M c752S 1) c752t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c752tl c752tr (by decide +kernel) c752tl_closed c752tr_closed
noncomputable def c752 : VerifiedNonhalting4 := ⟨c752M,
  GhostNGram.check_neverHalts c752M c752S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c752t_closed)⟩
noncomputable def c753M : Machine 4 := unpackMachine4 8638241577
noncomputable def c753tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfe030803e0cf833c00c003c30f00c1
noncomputable def c753tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x333cf0ffc3cc0f03cccf30fcfc0f
noncomputable def c753t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 819) c753tl c753tr
noncomputable def c753S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c753t⟩
theorem c753tl_closed : every (GhostNGram.checkLocal c753M c753S 1) c753tl.values = true := by
  decide +kernel
theorem c753tr_closed : every (GhostNGram.checkLocal c753M c753S 1) c753tr.values = true := by
  decide +kernel
theorem c753t_closed : every (GhostNGram.checkLocal c753M c753S 1) c753t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 819) c753tl c753tr (by decide +kernel) c753tl_closed c753tr_closed
noncomputable def c753 : VerifiedNonhalting4 := ⟨c753M,
  GhostNGram.check_neverHalts c753M c753S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c753t_closed)⟩
noncomputable def c754M : Machine 4 := unpackMachine4 15038097217
noncomputable def c754tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x13e5630eb49027c674955411f000050d4f94033ad253e51b0eb490277874ab223e500002010000000060011d80001800276674ab200000003201
noncomputable def c754tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x27c6c3a4a80003a52ea6027c033a4a811f00ce92a00080001a393e500067120022000fdb4004ba55f6df2880000c0a3e50006712
noncomputable def c754tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 42783810901) c754tll c754tlr
noncomputable def c754trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x4f946c61d680003a52ec64f940361d6a3e500d875af2ac03630ebcab1b18c3a027d8c3a4a811f630e92af2ac001b0ebcab6318c3a
noncomputable def c754trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x12e94b7dc0004a5d4830000003624c0088000db70022674a5e8004e1d297a4f958c61d6a3e5631875a0012674a5e8008e1d297a
noncomputable def c754tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2466681816922) c754trl c754trr
noncomputable def c754t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 77069347114) c754tl c754tr
noncomputable def c754S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x18c60d8c00d874a58748ce9630e361c03380030000), (unpackWindows 7 3 5 0x8f809f00118f949f280048000), c754t⟩
theorem c754tll_closed : every (GhostNGram.checkLocal c754M c754S 2) c754tll.values = true := by
  decide +kernel
theorem c754tlr_closed : every (GhostNGram.checkLocal c754M c754S 2) c754tlr.values = true := by
  decide +kernel
theorem c754tl_closed : every (GhostNGram.checkLocal c754M c754S 2) c754tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 42783810901) c754tll c754tlr (by decide +kernel) c754tll_closed c754tlr_closed
theorem c754trl_closed : every (GhostNGram.checkLocal c754M c754S 2) c754trl.values = true := by
  decide +kernel
theorem c754trr_closed : every (GhostNGram.checkLocal c754M c754S 2) c754trr.values = true := by
  decide +kernel
theorem c754tr_closed : every (GhostNGram.checkLocal c754M c754S 2) c754tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2466681816922) c754trl c754trr (by decide +kernel) c754trl_closed c754trr_closed
theorem c754t_closed : every (GhostNGram.checkLocal c754M c754S 2) c754t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 77069347114) c754tl c754tr (by decide +kernel) c754tl_closed c754tr_closed
noncomputable def c754 : VerifiedNonhalting4 := ⟨c754M,
  GhostNGram.check_neverHalts c754M c754S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c754t_closed)⟩
noncomputable def c755M : Machine 4 := unpackMachine4 15036849257
noncomputable def c755t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fc03e03cc0c100c3c300c30ccd
noncomputable def c755S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c755t⟩
theorem c755t_closed : every (GhostNGram.checkLocal c755M c755S 1) c755t.values = true := by
  decide +kernel
noncomputable def c755 : VerifiedNonhalting4 := ⟨c755M,
  GhostNGram.check_neverHalts c755M c755S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c755t_closed)⟩
noncomputable def c756M : Machine 4 := unpackMachine4 15036849457
noncomputable def c756tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3040c13304f3c00c3c300cf3f3c
noncomputable def c756tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0ffcf330fc0f3f33403ec0f8cf3
noncomputable def c756t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c756tl c756tr
noncomputable def c756S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c756t⟩
theorem c756tl_closed : every (GhostNGram.checkLocal c756M c756S 1) c756tl.values = true := by
  decide +kernel
theorem c756tr_closed : every (GhostNGram.checkLocal c756M c756S 1) c756tr.values = true := by
  decide +kernel
theorem c756t_closed : every (GhostNGram.checkLocal c756M c756S 1) c756t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c756tl c756tr (by decide +kernel) c756tl_closed c756tr_closed
noncomputable def c756 : VerifiedNonhalting4 := ⟨c756M,
  GhostNGram.check_neverHalts c756M c756S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c756t_closed)⟩
noncomputable def c757M : Machine 4 := unpackMachine4 15037177217
noncomputable def c757t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc0fc0302000f800f300304030d000c0f0300300430cd
noncomputable def c757S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 2 3 2 0xc0), c757t⟩
theorem c757t_closed : every (GhostNGram.checkLocal c757M c757S 2) c757t.values = true := by
  decide +kernel
noncomputable def c757 : VerifiedNonhalting4 := ⟨c757M,
  GhostNGram.check_neverHalts c757M c757S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c757t_closed)⟩
noncomputable def c758M : Machine 4 := unpackMachine4 15037337217
noncomputable def c758t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf30c0fc030200308003e00304030d000c0f0300300430cd
noncomputable def c758S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 2 3 2 0xc0), c758t⟩
theorem c758t_closed : every (GhostNGram.checkLocal c758M c758S 2) c758t.values = true := by
  decide +kernel
noncomputable def c758 : VerifiedNonhalting4 := ⟨c758M,
  GhostNGram.check_neverHalts c758M c758S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c758t_closed)⟩
noncomputable def c759M : Machine 4 := unpackMachine4 15037497217
noncomputable def c759t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc0fc0302000f800f300304030d000c0f0300300430cd
noncomputable def c759S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 2 3 2 0xc0), c759t⟩
theorem c759t_closed : every (GhostNGram.checkLocal c759M c759S 2) c759t.values = true := by
  decide +kernel
noncomputable def c759 : VerifiedNonhalting4 := ⟨c759M,
  GhostNGram.check_neverHalts c759M c759S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c759t_closed)⟩
noncomputable def c760M : Machine 4 := unpackMachine4 15037817217
noncomputable def c760tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc340010307cf000c3c30fcc3ff0
noncomputable def c760tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cfc0f330fc03e3f340020c0833e
noncomputable def c760t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c760tl c760tr
noncomputable def c760S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c760t⟩
theorem c760tl_closed : every (GhostNGram.checkLocal c760M c760S 1) c760tl.values = true := by
  decide +kernel
theorem c760tr_closed : every (GhostNGram.checkLocal c760M c760S 1) c760tr.values = true := by
  decide +kernel
theorem c760t_closed : every (GhostNGram.checkLocal c760M c760S 1) c760t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c760tl c760tr (by decide +kernel) c760tl_closed c760tr_closed
noncomputable def c760 : VerifiedNonhalting4 := ⟨c760M,
  GhostNGram.check_neverHalts c760M c760S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c760t_closed)⟩
noncomputable def c761M : Machine 4 := unpackMachine4 15038137217
noncomputable def c761tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc340010307cf000c3c30fcc3ff0
noncomputable def c761tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cfc0f330fc03e3f340020c0833e
noncomputable def c761t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c761tl c761tr
noncomputable def c761S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c761t⟩
theorem c761tl_closed : every (GhostNGram.checkLocal c761M c761S 1) c761tl.values = true := by
  decide +kernel
theorem c761tr_closed : every (GhostNGram.checkLocal c761M c761S 1) c761tr.values = true := by
  decide +kernel
theorem c761t_closed : every (GhostNGram.checkLocal c761M c761S 1) c761t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c761tl c761tr (by decide +kernel) c761tl_closed c761tr_closed
noncomputable def c761 : VerifiedNonhalting4 := ⟨c761M,
  GhostNGram.check_neverHalts c761M c761S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c761t_closed)⟩
noncomputable def c762M : Machine 4 := unpackMachine4 15038297217
noncomputable def c762tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x5c5f4a528f5ef7d294a3d8bdf4a528f40005a94a2d5c5e000ec940005294a2d000001da8b5ef78003b2500014a508040000ed420102e6000060000000001807bd200006022f480001800000000c8062f78003b25
noncomputable def c762tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x58ed4a4500174a52914005da94a455c5e01da8f5ef78076a3d8bde01da8f40b88076a3d5c5e3b528f5ef78ed4a3d8bde3b528f5717da94a3d7bdf6a528f62f7da94a3d02e36a528f40b88ed4a3d
noncomputable def c762tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 49612933693) c762tll c762tlr
noncomputable def c762trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x22f7d2947d3001601da2cdef7d2947d300174a522cc0000ecc5930016000267c005da948b30000001d64def7800048f5c5e000123c0025a9465200080000e380025294652000801d9948000528c593
noncomputable def c762trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0xb880037db7bde000df6e2f780037db8bde01d9f4c0b88ed47d37bde01d9f4d71780767d38bde3b51f4c0b8da947d37bde3b51f4e2f7da947d302e34a51f4def7da947d35c5f6a51f4d7178ed47d3
noncomputable def c762tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1586942789587) c762trl c762trr
noncomputable def c762t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1476410189) c762tl c762tr
noncomputable def c762S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x3b0ed4b5294a500018000), (unpackWindows 6 3 5 0xb8ae2f8bdef7bc0058000), c762t⟩
theorem c762tll_closed : every (GhostNGram.checkLocal c762M c762S 2) c762tll.values = true := by
  decide +kernel
theorem c762tlr_closed : every (GhostNGram.checkLocal c762M c762S 2) c762tlr.values = true := by
  decide +kernel
theorem c762tl_closed : every (GhostNGram.checkLocal c762M c762S 2) c762tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 49612933693) c762tll c762tlr (by decide +kernel) c762tll_closed c762tlr_closed
theorem c762trl_closed : every (GhostNGram.checkLocal c762M c762S 2) c762trl.values = true := by
  decide +kernel
theorem c762trr_closed : every (GhostNGram.checkLocal c762M c762S 2) c762trr.values = true := by
  decide +kernel
theorem c762tr_closed : every (GhostNGram.checkLocal c762M c762S 2) c762tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1586942789587) c762trl c762trr (by decide +kernel) c762trl_closed c762trr_closed
theorem c762t_closed : every (GhostNGram.checkLocal c762M c762S 2) c762t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1476410189) c762tl c762tr (by decide +kernel) c762tl_closed c762tr_closed
noncomputable def c762 : VerifiedNonhalting4 := ⟨c762M,
  GhostNGram.check_neverHalts c762M c762S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c762t_closed)⟩
noncomputable def c763M : Machine 4 := unpackMachine4 15038777217
noncomputable def c763tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x83d629366c9811464164e00022934049807ac3d9b260002084000007ac3d03260451906709800040d0000000c8040000f58201390e0000804000000018003ee00006026fb80001809c0e00008040006b14611
noncomputable def c763tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x126002df0c0078000baf24de0002ebd93800039ea00183d62748002007a9e20000002de4c938000058e64e00000e08002000058e21c80000e089378003d5d032601ea184049800386981c80000e0993600089d2
noncomputable def c763t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2013281629) c763tl c763tr
noncomputable def c763S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x7a1eb000200018000), (unpackWindows 14 3 5 0x26c981930126c9c0937800f64d800327039c8781c843900020000), c763t⟩
theorem c763tl_closed : every (GhostNGram.checkLocal c763M c763S 2) c763tl.values = true := by
  decide +kernel
theorem c763tr_closed : every (GhostNGram.checkLocal c763M c763S 2) c763tr.values = true := by
  decide +kernel
theorem c763t_closed : every (GhostNGram.checkLocal c763M c763S 2) c763t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2013281629) c763tl c763tr (by decide +kernel) c763tl_closed c763tr_closed
noncomputable def c763 : VerifiedNonhalting4 := ⟨c763M,
  GhostNGram.check_neverHalts c763M c763S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c763t_closed)⟩
noncomputable def c764M : Machine 4 := unpackMachine4 15039097217
noncomputable def c764tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x8f88003c2500003c588040005ad251100018b494440da800018000000000601f1480001808c5200006000000003201
noncomputable def c764tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x562d693d00096b5a4f40055ad693d00098b5a4f400062d25297c62000f0963188003c2500016b494a40000078b35
noncomputable def c764tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1441095760933) c764tlll c764tllr
noncomputable def c764tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xa7e2d6b457c636b5ad16318dad6b45011f8b5ad148f8dad6b4500143c5a4f4047dad6b45029f6b5ad154f8dad6b45
noncomputable def c764tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x7c623c5ad148f88f16b4553e23c5ad140478f16b4553e38b5ad15f18e2d6b458c638b5ad140a78f16b45
noncomputable def c764tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 616565664581) c764tlrl c764tlrr
noncomputable def c764tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 552692029) c764tll c764tlr
noncomputable def c764trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x55ad67ca8c6201e2d140068003c5500080000e394f88078b45011e01e2d140a78078b4523e201e2d15f188078b45
noncomputable def c764trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x29f6b5a36c0000007693001a0002a7df18800048f00143c59f2800200787da23e2000123e318800048f
noncomputable def c764trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1445816266) c764trll c764trlr
noncomputable def c764trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x1f188f168db8c638b5a36c0a78f168db53e23c5a36d4f8e2d68db7c636b5a36e318dad68db029f8b5a36df18e2d68db
noncomputable def c764trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x8c62000e38d4f880038e37c62000e38e31880788db029e01e236d4f880788db7c6201e236c04780038e3
noncomputable def c764trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2411774175451) c764trrl c764trrr
noncomputable def c764tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1441190996187) c764trl c764trr
noncomputable def c764t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2411774176069) c764tl c764tr
noncomputable def c764S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x3c0f16c5ad6b580018000), (unpackWindows 10 3 5 0x2318be3153e247c40a7808f001a00280020000), c764t⟩
theorem c764tlll_closed : every (GhostNGram.checkLocal c764M c764S 2) c764tlll.values = true := by
  decide +kernel
theorem c764tllr_closed : every (GhostNGram.checkLocal c764M c764S 2) c764tllr.values = true := by
  decide +kernel
theorem c764tll_closed : every (GhostNGram.checkLocal c764M c764S 2) c764tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1441095760933) c764tlll c764tllr (by decide +kernel) c764tlll_closed c764tllr_closed
theorem c764tlrl_closed : every (GhostNGram.checkLocal c764M c764S 2) c764tlrl.values = true := by
  decide +kernel
theorem c764tlrr_closed : every (GhostNGram.checkLocal c764M c764S 2) c764tlrr.values = true := by
  decide +kernel
theorem c764tlr_closed : every (GhostNGram.checkLocal c764M c764S 2) c764tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 616565664581) c764tlrl c764tlrr (by decide +kernel) c764tlrl_closed c764tlrr_closed
theorem c764tl_closed : every (GhostNGram.checkLocal c764M c764S 2) c764tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 552692029) c764tll c764tlr (by decide +kernel) c764tll_closed c764tlr_closed
theorem c764trll_closed : every (GhostNGram.checkLocal c764M c764S 2) c764trll.values = true := by
  decide +kernel
theorem c764trlr_closed : every (GhostNGram.checkLocal c764M c764S 2) c764trlr.values = true := by
  decide +kernel
theorem c764trl_closed : every (GhostNGram.checkLocal c764M c764S 2) c764trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1445816266) c764trll c764trlr (by decide +kernel) c764trll_closed c764trlr_closed
theorem c764trrl_closed : every (GhostNGram.checkLocal c764M c764S 2) c764trrl.values = true := by
  decide +kernel
theorem c764trrr_closed : every (GhostNGram.checkLocal c764M c764S 2) c764trrr.values = true := by
  decide +kernel
theorem c764trr_closed : every (GhostNGram.checkLocal c764M c764S 2) c764trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2411774175451) c764trrl c764trrr (by decide +kernel) c764trrl_closed c764trrr_closed
theorem c764tr_closed : every (GhostNGram.checkLocal c764M c764S 2) c764tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1441190996187) c764trl c764trr (by decide +kernel) c764trl_closed c764trr_closed
theorem c764t_closed : every (GhostNGram.checkLocal c764M c764S 2) c764t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2411774176069) c764tl c764tr (by decide +kernel) c764tl_closed c764tr_closed
noncomputable def c764 : VerifiedNonhalting4 := ⟨c764M,
  GhostNGram.check_neverHalts c764M c764S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c764t_closed)⟩
noncomputable def c765M : Machine 4 := unpackMachine4 15039577217
noncomputable def c765tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc340010307cf000c3c30fcc3ff0
noncomputable def c765tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cfc0f330fc03e3f340320cc833e
noncomputable def c765t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c765tl c765tr
noncomputable def c765S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c765t⟩
theorem c765tl_closed : every (GhostNGram.checkLocal c765M c765S 1) c765tl.values = true := by
  decide +kernel
theorem c765tr_closed : every (GhostNGram.checkLocal c765M c765S 1) c765tr.values = true := by
  decide +kernel
theorem c765t_closed : every (GhostNGram.checkLocal c765M c765S 1) c765t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c765tl c765tr (by decide +kernel) c765tl_closed c765tr_closed
noncomputable def c765 : VerifiedNonhalting4 := ⟨c765M,
  GhostNGram.check_neverHalts c765M c765S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c765t_closed)⟩
noncomputable def c766M : Machine 4 := unpackMachine4 15039737217
noncomputable def c766tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccd00040c10c37cf000c3c30fcc3ff0
noncomputable def c766tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3f0cf80f330fc3f200c833203c803e
noncomputable def c766t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c766tl c766tr
noncomputable def c766S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c766t⟩
theorem c766tl_closed : every (GhostNGram.checkLocal c766M c766S 1) c766tl.values = true := by
  decide +kernel
theorem c766tr_closed : every (GhostNGram.checkLocal c766M c766S 1) c766tr.values = true := by
  decide +kernel
theorem c766t_closed : every (GhostNGram.checkLocal c766M c766S 1) c766t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c766tl c766tr (by decide +kernel) c766tl_closed c766tr_closed
noncomputable def c766 : VerifiedNonhalting4 := ⟨c766M,
  GhostNGram.check_neverHalts c766M c766S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c766t_closed)⟩
noncomputable def c767M : Machine 4 := unpackMachine4 15039897217
noncomputable def c767tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc340010307cf000c3c30fcc3ff0
noncomputable def c767tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cfc0f330fc03e3f340320cc833e
noncomputable def c767t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c767tl c767tr
noncomputable def c767S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c767t⟩
theorem c767tl_closed : every (GhostNGram.checkLocal c767M c767S 1) c767tl.values = true := by
  decide +kernel
theorem c767tr_closed : every (GhostNGram.checkLocal c767M c767S 1) c767tr.values = true := by
  decide +kernel
theorem c767t_closed : every (GhostNGram.checkLocal c767M c767S 1) c767t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c767tl c767tr (by decide +kernel) c767tl_closed c767tr_closed
noncomputable def c767 : VerifiedNonhalting4 := ⟨c767M,
  GhostNGram.check_neverHalts c767M c767S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c767t_closed)⟩
noncomputable def c768M : Machine 4 := unpackMachine4 15036865217
noncomputable def c768t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3f3cfc33e3f3403e03cfff00307f3000c3c30f3c0ccd
noncomputable def c768S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c768t⟩
theorem c768t_closed : every (GhostNGram.checkLocal c768M c768S 1) c768t.values = true := by
  decide +kernel
noncomputable def c768 : VerifiedNonhalting4 := ⟨c768M,
  GhostNGram.check_neverHalts c768M c768S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c768t_closed)⟩
noncomputable def c769M : Machine 4 := unpackMachine4 15039457217
noncomputable def c769t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x30fc03e03cfffd0ff4ffdc0c8cfd0307c3df3c0030f0c0cf0f007cfd
noncomputable def c769S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c769t⟩
theorem c769t_closed : every (GhostNGram.checkLocal c769M c769S 1) c769t.values = true := by
  decide +kernel
noncomputable def c769 : VerifiedNonhalting4 := ⟨c769M,
  GhostNGram.check_neverHalts c769M c769S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c769t_closed)⟩
noncomputable def c770M : Machine 4 := unpackMachine4 15036929257
noncomputable def c770tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3f40fc1f00f4ffcc3cf300fcc00304f0cc03fc0fff000fc000303c0c0f0f03cfc003cc
noncomputable def c770tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3fff0c0fc33ff003cc03fe03ff80ff30fff40ffdf3ff7c3fd0c3f403fd0cff4003e
noncomputable def c770t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246013) c770tl c770tr
noncomputable def c770S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c770t⟩
theorem c770tl_closed : every (GhostNGram.checkLocal c770M c770S 2) c770tl.values = true := by
  decide +kernel
theorem c770tr_closed : every (GhostNGram.checkLocal c770M c770S 2) c770tr.values = true := by
  decide +kernel
theorem c770t_closed : every (GhostNGram.checkLocal c770M c770S 2) c770t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246013) c770tl c770tr (by decide +kernel) c770tl_closed c770tr_closed
noncomputable def c770 : VerifiedNonhalting4 := ⟨c770M,
  GhostNGram.check_neverHalts c770M c770S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c770t_closed)⟩
noncomputable def c771M : Machine 4 := unpackMachine4 15036929457
noncomputable def c771t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fc03e03cc0c100c3c300ff0cfd
noncomputable def c771S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c771t⟩
theorem c771t_closed : every (GhostNGram.checkLocal c771M c771S 1) c771t.values = true := by
  decide +kernel
noncomputable def c771 : VerifiedNonhalting4 := ⟨c771M,
  GhostNGram.check_neverHalts c771M c771S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c771t_closed)⟩
noncomputable def c772M : Machine 4 := unpackMachine4 15036937257
noncomputable def c772tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x5f372016d5c0000e340000003201036b7cddd92adadf3776400003cdc806ada8003764036a3cddd92ada8000180000000006000da8000180036a000dd92ada8f37764
noncomputable def c772tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x68003cd56d5a000f3540dadf31539036a3cc54e6ada8f31539ab6b7cc54e6adae6f9bb5036a001d4e400066f9bb5036a01e6ed6ada8079bb5036b9be6ed6ada8007539
noncomputable def c772tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 498613) c772tll c772tlr
noncomputable def c772trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x969300003ccda4c00200799de6d5401e6719b5566f99c600099be6779b5766f98dd00080001239b56df37cd56d5a3cdf354006df37cd56d5c01e6375b55000099e
noncomputable def c772trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x1b9be6b3db56e6f9acf6d5a0002b3c0068079acf6d5a01e6b3eada8f336ab036b7ccdaaeada80136ab001a0002a9c0da80136ab036a3ccdaaeadadf336ab
noncomputable def c772tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 99825299) c772trl c772trr
noncomputable def c772t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1760787669) c772tl c772tr
noncomputable def c772S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x337c8079be6e3cdc0018000), (unpackWindows 5 3 5 0x55b5036adab40068000), c772t⟩
theorem c772tll_closed : every (GhostNGram.checkLocal c772M c772S 2) c772tll.values = true := by
  decide +kernel
theorem c772tlr_closed : every (GhostNGram.checkLocal c772M c772S 2) c772tlr.values = true := by
  decide +kernel
theorem c772tl_closed : every (GhostNGram.checkLocal c772M c772S 2) c772tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 498613) c772tll c772tlr (by decide +kernel) c772tll_closed c772tlr_closed
theorem c772trl_closed : every (GhostNGram.checkLocal c772M c772S 2) c772trl.values = true := by
  decide +kernel
theorem c772trr_closed : every (GhostNGram.checkLocal c772M c772S 2) c772trr.values = true := by
  decide +kernel
theorem c772tr_closed : every (GhostNGram.checkLocal c772M c772S 2) c772tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 99825299) c772trl c772trr (by decide +kernel) c772trl_closed c772trr_closed
theorem c772t_closed : every (GhostNGram.checkLocal c772M c772S 2) c772t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1760787669) c772tl c772tr (by decide +kernel) c772tl_closed c772tr_closed
noncomputable def c772 : VerifiedNonhalting4 := ⟨c772M,
  GhostNGram.check_neverHalts c772M c772S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c772t_closed)⟩
noncomputable def c773M : Machine 4 := unpackMachine4 15036937277
noncomputable def c773tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x4eb32018a6201d669400000032018a633acd9500b8ceb365400003acc8040b880036548a623acd9500b880001800000000060229880001808a62000d9500b88eb3654
noncomputable def c773tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x1714ceb3ac500173aceb140058eb3ac54c523aceb157148eb3ac54c533aceb153148003ac55c52000eb1400000759ad8a6359d66940b8d6759a5000159d66b40058003ac5
noncomputable def c773tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 49526823333) c773tll c773tlr
noncomputable def c773trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x1314800089f5c52000227c0000eaf5935c5959d5f38000000759300013abd64d71600757ce000959d5f3800200757ce4c580000e39716000038e4c5801d5f3931656757ce
noncomputable def c773trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x5c5359d62fc005d6758bf5c5201d62fc00580758bf4c5359d62fe298ceaf4b302e33abd2ce2988eaf4b38a62001d2cc0b880074b302e23abd2cd31480758bf
noncomputable def c773tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1476397215) c773trl c773trr
noncomputable def c773t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 536871822) c773tl c773tr
noncomputable def c773S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x2b3a80759d663acc0018000), (unpackWindows 6 3 5 0xb8c5310016b8a53148000), c773t⟩
theorem c773tll_closed : every (GhostNGram.checkLocal c773M c773S 2) c773tll.values = true := by
  decide +kernel
theorem c773tlr_closed : every (GhostNGram.checkLocal c773M c773S 2) c773tlr.values = true := by
  decide +kernel
theorem c773tl_closed : every (GhostNGram.checkLocal c773M c773S 2) c773tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 49526823333) c773tll c773tlr (by decide +kernel) c773tll_closed c773tlr_closed
theorem c773trl_closed : every (GhostNGram.checkLocal c773M c773S 2) c773trl.values = true := by
  decide +kernel
theorem c773trr_closed : every (GhostNGram.checkLocal c773M c773S 2) c773trr.values = true := by
  decide +kernel
theorem c773tr_closed : every (GhostNGram.checkLocal c773M c773S 2) c773tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1476397215) c773trl c773trr (by decide +kernel) c773trl_closed c773trr_closed
theorem c773t_closed : every (GhostNGram.checkLocal c773M c773S 2) c773t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 536871822) c773tl c773tr (by decide +kernel) c773tl_closed c773tr_closed
noncomputable def c773 : VerifiedNonhalting4 := ⟨c773M,
  GhostNGram.check_neverHalts c773M c773S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c773t_closed)⟩
noncomputable def c774M : Machine 4 := unpackMachine4 15036937457
noncomputable def c774tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3fd0cff4f0fdfc0f430fdfc3f4fffc00304f0fc000c0f0303cff00fc1
noncomputable def c774tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33ff0fffc0ff303ff800f30c0fffffd000f83ffdfcff40ffd3fff403fe
noncomputable def c774t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62461) c774tl c774tr
noncomputable def c774S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c774t⟩
theorem c774tl_closed : every (GhostNGram.checkLocal c774M c774S 2) c774tl.values = true := by
  decide +kernel
theorem c774tr_closed : every (GhostNGram.checkLocal c774M c774S 2) c774tr.values = true := by
  decide +kernel
theorem c774t_closed : every (GhostNGram.checkLocal c774M c774S 2) c774t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62461) c774tl c774tr (by decide +kernel) c774tl_closed c774tr_closed
noncomputable def c774 : VerifiedNonhalting4 := ⟨c774M,
  GhostNGram.check_neverHalts c774M c774S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c774t_closed)⟩
noncomputable def c775M : Machine 4 := unpackMachine4 15036945237
noncomputable def c775tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3300ccc330ccc003300c00c3030f0c3c0c
noncomputable def c775tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfbcc133f7cfd03070c1cf30fccff30cc1
noncomputable def c775tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 972) c775tll c775tlr
noncomputable def c775trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfcccf3f3cc3f3fff80f30ffb3fe3ffb0f3
noncomputable def c775trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff0fff3ff3ffccffffccc3ff0ffcff
noncomputable def c775tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4083) c775trl c775trr
noncomputable def c775t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12350) c775tl c775tr
noncomputable def c775S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c775t⟩
theorem c775tll_closed : every (GhostNGram.checkLocal c775M c775S 1) c775tll.values = true := by
  decide +kernel
theorem c775tlr_closed : every (GhostNGram.checkLocal c775M c775S 1) c775tlr.values = true := by
  decide +kernel
theorem c775tl_closed : every (GhostNGram.checkLocal c775M c775S 1) c775tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 972) c775tll c775tlr (by decide +kernel) c775tll_closed c775tlr_closed
theorem c775trl_closed : every (GhostNGram.checkLocal c775M c775S 1) c775trl.values = true := by
  decide +kernel
theorem c775trr_closed : every (GhostNGram.checkLocal c775M c775S 1) c775trr.values = true := by
  decide +kernel
theorem c775tr_closed : every (GhostNGram.checkLocal c775M c775S 1) c775tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4083) c775trl c775trr (by decide +kernel) c775trl_closed c775trr_closed
theorem c775t_closed : every (GhostNGram.checkLocal c775M c775S 1) c775t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12350) c775tl c775tr (by decide +kernel) c775tl_closed c775tr_closed
noncomputable def c775 : VerifiedNonhalting4 := ⟨c775M,
  GhostNGram.check_neverHalts c775M c775S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c775t_closed)⟩
noncomputable def c776M : Machine 4 := unpackMachine4 15036945337
noncomputable def c776tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf333fccf030f0cfc33ff00033f3000c3c30f3c0c0c
noncomputable def c776tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcff3ffc3f330fcf3f0cf83fe33f4ffd00f80f3
noncomputable def c776t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c776tl c776tr
noncomputable def c776S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c776t⟩
theorem c776tl_closed : every (GhostNGram.checkLocal c776M c776S 1) c776tl.values = true := by
  decide +kernel
theorem c776tr_closed : every (GhostNGram.checkLocal c776M c776S 1) c776tr.values = true := by
  decide +kernel
theorem c776t_closed : every (GhostNGram.checkLocal c776M c776S 1) c776t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c776tl c776tr (by decide +kernel) c776tl_closed c776tr_closed
noncomputable def c776 : VerifiedNonhalting4 := ⟨c776M,
  GhostNGram.check_neverHalts c776M c776S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c776t_closed)⟩
noncomputable def c777M : Machine 4 := unpackMachine4 15036945357
noncomputable def c777tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30f4f3df333fcc0307ff0f033f3000c3c30f3c3f0c
noncomputable def c777tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcff3ffc3f330fcf3f03f83fe3ff403e0cf80f3
noncomputable def c777t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c777tl c777tr
noncomputable def c777S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c777t⟩
theorem c777tl_closed : every (GhostNGram.checkLocal c777M c777S 1) c777tl.values = true := by
  decide +kernel
theorem c777tr_closed : every (GhostNGram.checkLocal c777M c777S 1) c777tr.values = true := by
  decide +kernel
theorem c777t_closed : every (GhostNGram.checkLocal c777M c777S 1) c777t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c777tl c777tr (by decide +kernel) c777tl_closed c777tr_closed
noncomputable def c777 : VerifiedNonhalting4 := ⟨c777M,
  GhostNGram.check_neverHalts c777M c777S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c777t_closed)⟩
noncomputable def c778M : Machine 4 := unpackMachine4 15036945377
noncomputable def c778tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc133f7ccc3c33f0cff33ff03033f3000c3c30f3c3c0c
noncomputable def c778tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33fcfff30fcf3f03fc3fe03cc33e00f8c3e3cf83f3
noncomputable def c778t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c778tl c778tr
noncomputable def c778S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c778t⟩
theorem c778tl_closed : every (GhostNGram.checkLocal c778M c778S 1) c778tl.values = true := by
  decide +kernel
theorem c778tr_closed : every (GhostNGram.checkLocal c778M c778S 1) c778tr.values = true := by
  decide +kernel
theorem c778t_closed : every (GhostNGram.checkLocal c778M c778S 1) c778t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c778tl c778tr (by decide +kernel) c778tl_closed c778tr_closed
noncomputable def c778 : VerifiedNonhalting4 := ⟨c778M,
  GhostNGram.check_neverHalts c778M c778S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c778t_closed)⟩
noncomputable def c779M : Machine 4 := unpackMachine4 15036945397
noncomputable def c779tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfdf333fcc0307ff000c3c30f3c3c0c
noncomputable def c779tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffcf3f33fc3f300f83fe03ccc3f
noncomputable def c779t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c779tl c779tr
noncomputable def c779S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c779t⟩
theorem c779tl_closed : every (GhostNGram.checkLocal c779M c779S 1) c779tl.values = true := by
  decide +kernel
theorem c779tr_closed : every (GhostNGram.checkLocal c779M c779S 1) c779tr.values = true := by
  decide +kernel
theorem c779t_closed : every (GhostNGram.checkLocal c779M c779S 1) c779t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c779tl c779tr (by decide +kernel) c779tl_closed c779tr_closed
noncomputable def c779 : VerifiedNonhalting4 := ⟨c779M,
  GhostNGram.check_neverHalts c779M c779S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c779t_closed)⟩
noncomputable def c780M : Machine 4 := unpackMachine4 15036945437
noncomputable def c780tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3f7ffc0304cfd33f3cfc00c3c30f0f0ffc
noncomputable def c780tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffccff0ffcfff03cc3f30ff8ffefff8c3f
noncomputable def c780t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c780tl c780tr
noncomputable def c780S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c780t⟩
theorem c780tl_closed : every (GhostNGram.checkLocal c780M c780S 1) c780tl.values = true := by
  decide +kernel
theorem c780tr_closed : every (GhostNGram.checkLocal c780M c780S 1) c780tr.values = true := by
  decide +kernel
theorem c780t_closed : every (GhostNGram.checkLocal c780M c780S 1) c780t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c780tl c780tr (by decide +kernel) c780tl_closed c780tr_closed
noncomputable def c780 : VerifiedNonhalting4 := ⟨c780M,
  GhostNGram.check_neverHalts c780M c780S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c780t_closed)⟩
noncomputable def c781M : Machine 4 := unpackMachine4 15036945457
noncomputable def c781t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x303f0cffc00f33c3f803fe03fcff03d0c3f4f0fc000c0f03000304003e
noncomputable def c781S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0xf0c0), c781t⟩
theorem c781t_closed : every (GhostNGram.checkLocal c781M c781S 2) c781t.values = true := by
  decide +kernel
noncomputable def c781 : VerifiedNonhalting4 := ⟨c781M,
  GhostNGram.check_neverHalts c781M c781S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c781t_closed)⟩
noncomputable def c782M : Machine 4 := unpackMachine4 15036945497
noncomputable def c782tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf83fe0304cfdf3f7cfc3ff3c3c00c3c3033f3ffc
noncomputable def c782tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffccfff3fc3ff0fccc3ffffbc3303cfc3f
noncomputable def c782t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4094) c782tl c782tr
noncomputable def c782S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c782t⟩
theorem c782tl_closed : every (GhostNGram.checkLocal c782M c782S 1) c782tl.values = true := by
  decide +kernel
theorem c782tr_closed : every (GhostNGram.checkLocal c782M c782S 1) c782tr.values = true := by
  decide +kernel
theorem c782t_closed : every (GhostNGram.checkLocal c782M c782S 1) c782t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4094) c782tl c782tr (by decide +kernel) c782tl_closed c782tr_closed
noncomputable def c782 : VerifiedNonhalting4 := ⟨c782M,
  GhostNGram.check_neverHalts c782M c782S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c782t_closed)⟩
noncomputable def c783M : Machine 4 := unpackMachine4 15036945537
noncomputable def c783tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3043fc3ff3ffcf0f0cfc00c3c300fc3cfc
noncomputable def c783tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfff0fccc3f33fc3fe33f403e03f80f3
noncomputable def c783t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c783tl c783tr
noncomputable def c783S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c783t⟩
theorem c783tl_closed : every (GhostNGram.checkLocal c783M c783S 1) c783tl.values = true := by
  decide +kernel
theorem c783tr_closed : every (GhostNGram.checkLocal c783M c783S 1) c783tr.values = true := by
  decide +kernel
theorem c783t_closed : every (GhostNGram.checkLocal c783M c783S 1) c783t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c783tl c783tr (by decide +kernel) c783tl_closed c783tr_closed
noncomputable def c783 : VerifiedNonhalting4 := ⟨c783M,
  GhostNGram.check_neverHalts c783M c783S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c783t_closed)⟩
noncomputable def c784M : Machine 4 := unpackMachine4 15036945557
noncomputable def c784t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfff30fccff03cc03e0ff83f333f7ffc0307c3c00c3c30f3f0ffd
noncomputable def c784S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c784t⟩
theorem c784t_closed : every (GhostNGram.checkLocal c784M c784S 1) c784t.values = true := by
  decide +kernel
noncomputable def c784 : VerifiedNonhalting4 := ⟨c784M,
  GhostNGram.check_neverHalts c784M c784S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c784t_closed)⟩
noncomputable def c785M : Machine 4 := unpackMachine4 15036945577
noncomputable def c785tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfd3ff3ffc0304cfc00c3c30f0f3cfc
noncomputable def c785tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfff30fccff0ffc0f333f83fe3ff83f3
noncomputable def c785t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c785tl c785tr
noncomputable def c785S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c785t⟩
theorem c785tl_closed : every (GhostNGram.checkLocal c785M c785S 1) c785tl.values = true := by
  decide +kernel
theorem c785tr_closed : every (GhostNGram.checkLocal c785M c785S 1) c785tr.values = true := by
  decide +kernel
theorem c785t_closed : every (GhostNGram.checkLocal c785M c785S 1) c785t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c785tl c785tr (by decide +kernel) c785tl_closed c785tr_closed
noncomputable def c785 : VerifiedNonhalting4 := ⟨c785M,
  GhostNGram.check_neverHalts c785M c785S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c785t_closed)⟩
noncomputable def c786M : Machine 4 := unpackMachine4 15036945597
noncomputable def c786t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33fcfff0fcc3fe03ccc3f33f7ffc0307c3c00c3c30f3f003e
noncomputable def c786S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c786t⟩
theorem c786t_closed : every (GhostNGram.checkLocal c786M c786S 1) c786t.values = true := by
  decide +kernel
noncomputable def c786 : VerifiedNonhalting4 := ⟨c786M,
  GhostNGram.check_neverHalts c786M c786S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c786t_closed)⟩
noncomputable def c787M : Machine 4 := unpackMachine4 15036953257
noncomputable def c787tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3f703d33f7ccc00c3c3033300c1
noncomputable def c787tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffcc3f03cccf3f3cfc3f
noncomputable def c787t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c787tl c787tr
noncomputable def c787S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c787t⟩
theorem c787tl_closed : every (GhostNGram.checkLocal c787M c787S 1) c787tl.values = true := by
  decide +kernel
theorem c787tr_closed : every (GhostNGram.checkLocal c787M c787S 1) c787tr.values = true := by
  decide +kernel
theorem c787t_closed : every (GhostNGram.checkLocal c787M c787S 1) c787t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c787tl c787tr (by decide +kernel) c787tl_closed c787tr_closed
noncomputable def c787 : VerifiedNonhalting4 := ⟨c787M,
  GhostNGram.check_neverHalts c787M c787S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c787t_closed)⟩
noncomputable def c788M : Machine 4 := unpackMachine4 15036953277
noncomputable def c788tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf8cfdf3f7ccc00c3c3033300c1
noncomputable def c788tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffcc3f03cccf3f3cfc3f
noncomputable def c788t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12350) c788tl c788tr
noncomputable def c788S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c788t⟩
theorem c788tl_closed : every (GhostNGram.checkLocal c788M c788S 1) c788tl.values = true := by
  decide +kernel
theorem c788tr_closed : every (GhostNGram.checkLocal c788M c788S 1) c788tr.values = true := by
  decide +kernel
theorem c788t_closed : every (GhostNGram.checkLocal c788M c788S 1) c788t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12350) c788tl c788tr (by decide +kernel) c788tl_closed c788tr_closed
noncomputable def c788 : VerifiedNonhalting4 := ⟨c788M,
  GhostNGram.check_neverHalts c788M c788S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c788t_closed)⟩
noncomputable def c789M : Machine 4 := unpackMachine4 16317825217
noncomputable def c789tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cc1f007f010304f3000c0c30f0c3f30
noncomputable def c789tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3302f3370020c080cdf034f0dfc34ccd
noncomputable def c789tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c789tll c789tlr
noncomputable def c789trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3ccf8f3efcfbc3e00fb03e30f833e
noncomputable def c789trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3fc0ff33fcf3ff3ccc3ff0fff3f
noncomputable def c789tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3315) c789trl c789trr
noncomputable def c789t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12482) c789tl c789tr
noncomputable def c789S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c789t⟩
theorem c789tll_closed : every (GhostNGram.checkLocal c789M c789S 1) c789tll.values = true := by
  decide +kernel
theorem c789tlr_closed : every (GhostNGram.checkLocal c789M c789S 1) c789tlr.values = true := by
  decide +kernel
theorem c789tl_closed : every (GhostNGram.checkLocal c789M c789S 1) c789tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c789tll c789tlr (by decide +kernel) c789tll_closed c789tlr_closed
theorem c789trl_closed : every (GhostNGram.checkLocal c789M c789S 1) c789trl.values = true := by
  decide +kernel
theorem c789trr_closed : every (GhostNGram.checkLocal c789M c789S 1) c789trr.values = true := by
  decide +kernel
theorem c789tr_closed : every (GhostNGram.checkLocal c789M c789S 1) c789tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3315) c789trl c789trr (by decide +kernel) c789trl_closed c789trr_closed
theorem c789t_closed : every (GhostNGram.checkLocal c789M c789S 1) c789t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12482) c789tl c789tr (by decide +kernel) c789tl_closed c789tr_closed
noncomputable def c789 : VerifiedNonhalting4 := ⟨c789M,
  GhostNGram.check_neverHalts c789M c789S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c789t_closed)⟩
noncomputable def c790M : Machine 4 := unpackMachine4 16317905217
noncomputable def c790tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xff07c3dfc040c1f304f30fcc3c3000c0c300cc3c01
noncomputable def c790tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33c200fb302c3083c23ff7ffd03f4cfdf3f7002
noncomputable def c790tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16189) c790tll c790tlr
noncomputable def c790trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33cfcf33ffbffe03cfcfe0ffb0fe0cfb33e33fb3fe
noncomputable def c790trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffccfff3fc3fff0fcf3f3fcfff330fff3f
noncomputable def c790tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1011) c790trl c790trr
noncomputable def c790t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12350) c790tl c790tr
noncomputable def c790S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c790t⟩
theorem c790tll_closed : every (GhostNGram.checkLocal c790M c790S 1) c790tll.values = true := by
  decide +kernel
theorem c790tlr_closed : every (GhostNGram.checkLocal c790M c790S 1) c790tlr.values = true := by
  decide +kernel
theorem c790tl_closed : every (GhostNGram.checkLocal c790M c790S 1) c790tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16189) c790tll c790tlr (by decide +kernel) c790tll_closed c790tlr_closed
theorem c790trl_closed : every (GhostNGram.checkLocal c790M c790S 1) c790trl.values = true := by
  decide +kernel
theorem c790trr_closed : every (GhostNGram.checkLocal c790M c790S 1) c790trr.values = true := by
  decide +kernel
theorem c790tr_closed : every (GhostNGram.checkLocal c790M c790S 1) c790tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1011) c790trl c790trr (by decide +kernel) c790trl_closed c790trr_closed
theorem c790t_closed : every (GhostNGram.checkLocal c790M c790S 1) c790t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12350) c790tl c790tr (by decide +kernel) c790tl_closed c790tr_closed
noncomputable def c790 : VerifiedNonhalting4 := ⟨c790M,
  GhostNGram.check_neverHalts c790M c790S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c790t_closed)⟩
noncomputable def c791M : Machine 4 := unpackMachine4 16318633217
noncomputable def c791tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3e03370cdc0c80c100c0c30f0070c1
noncomputable def c791tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3f33cfcf330fc0f3ccccf33fccf0f3
noncomputable def c791t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 819) c791tl c791tr
noncomputable def c791S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c791t⟩
theorem c791tl_closed : every (GhostNGram.checkLocal c791M c791S 1) c791tl.values = true := by
  decide +kernel
theorem c791tr_closed : every (GhostNGram.checkLocal c791M c791S 1) c791tr.values = true := by
  decide +kernel
theorem c791t_closed : every (GhostNGram.checkLocal c791M c791S 1) c791t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 819) c791tl c791tr (by decide +kernel) c791tl_closed c791tr_closed
noncomputable def c791 : VerifiedNonhalting4 := ⟨c791M,
  GhostNGram.check_neverHalts c791M c791S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c791t_closed)⟩
noncomputable def c792M : Machine 4 := unpackMachine4 16318697217
noncomputable def c792tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f043c1cf040c100c0c30f0070c1
noncomputable def c792tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ff43fdcff4cfdf0f40fdc3f7cfd
noncomputable def c792tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16321) c792tll c792tlr
noncomputable def c792trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3cf3fe03cf0fec0c803e03f83fe
noncomputable def c792trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffffcff3ffcc3fcfccff3ffcccff
noncomputable def c792tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1011) c792trl c792trr
noncomputable def c792t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c792tl c792tr
noncomputable def c792S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c792t⟩
theorem c792tll_closed : every (GhostNGram.checkLocal c792M c792S 1) c792tll.values = true := by
  decide +kernel
theorem c792tlr_closed : every (GhostNGram.checkLocal c792M c792S 1) c792tlr.values = true := by
  decide +kernel
theorem c792tl_closed : every (GhostNGram.checkLocal c792M c792S 1) c792tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16321) c792tll c792tlr (by decide +kernel) c792tll_closed c792tlr_closed
theorem c792trl_closed : every (GhostNGram.checkLocal c792M c792S 1) c792trl.values = true := by
  decide +kernel
theorem c792trr_closed : every (GhostNGram.checkLocal c792M c792S 1) c792trr.values = true := by
  decide +kernel
theorem c792tr_closed : every (GhostNGram.checkLocal c792M c792S 1) c792tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1011) c792trl c792trr (by decide +kernel) c792trl_closed c792trr_closed
theorem c792t_closed : every (GhostNGram.checkLocal c792M c792S 1) c792t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c792tl c792tr (by decide +kernel) c792tl_closed c792tr_closed
noncomputable def c792 : VerifiedNonhalting4 := ⟨c792M,
  GhostNGram.check_neverHalts c792M c792S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c792t_closed)⟩
noncomputable def c793M : Machine 4 := unpackMachine4 16318713217
noncomputable def c793tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3032f0f40fdc3f40c100c0c30f0070c1
noncomputable def c793tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cffffccc3f33ff3f303cf0f30fccff3
noncomputable def c793t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c793tl c793tr
noncomputable def c793S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c793t⟩
theorem c793tl_closed : every (GhostNGram.checkLocal c793M c793S 1) c793tl.values = true := by
  decide +kernel
theorem c793tr_closed : every (GhostNGram.checkLocal c793M c793S 1) c793tr.values = true := by
  decide +kernel
theorem c793t_closed : every (GhostNGram.checkLocal c793M c793S 1) c793t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c793tl c793tr (by decide +kernel) c793tl_closed c793tr_closed
noncomputable def c793 : VerifiedNonhalting4 := ⟨c793M,
  GhostNGram.check_neverHalts c793M c793S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c793t_closed)⟩
noncomputable def c794M : Machine 4 := unpackMachine4 16319425217
noncomputable def c794tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3fc13037cc1fc040c10f04ff0ffc0cf000c00f0f3c3c01
noncomputable def c794tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcfc803e0ccb332c3c8fcdff37ccd3c37f0d0f37032
noncomputable def c794tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15373) c794tll c794tlr
noncomputable def c794trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cccf3c3f83fecff8f3efcf833e30fbc3eccf80fe
noncomputable def c794trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ffffff03fccfff3ffc3f3cffff30fccff330fff3f
noncomputable def c794tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15603) c794trl c794trr
noncomputable def c794t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12350) c794tl c794tr
noncomputable def c794S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c794t⟩
theorem c794tll_closed : every (GhostNGram.checkLocal c794M c794S 1) c794tll.values = true := by
  decide +kernel
theorem c794tlr_closed : every (GhostNGram.checkLocal c794M c794S 1) c794tlr.values = true := by
  decide +kernel
theorem c794tl_closed : every (GhostNGram.checkLocal c794M c794S 1) c794tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15373) c794tll c794tlr (by decide +kernel) c794tll_closed c794tlr_closed
theorem c794trl_closed : every (GhostNGram.checkLocal c794M c794S 1) c794trl.values = true := by
  decide +kernel
theorem c794trr_closed : every (GhostNGram.checkLocal c794M c794S 1) c794trr.values = true := by
  decide +kernel
theorem c794tr_closed : every (GhostNGram.checkLocal c794M c794S 1) c794tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15603) c794trl c794trr (by decide +kernel) c794trl_closed c794trr_closed
theorem c794t_closed : every (GhostNGram.checkLocal c794M c794S 1) c794t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12350) c794tl c794tr (by decide +kernel) c794tl_closed c794tr_closed
noncomputable def c794 : VerifiedNonhalting4 := ⟨c794M,
  GhostNGram.check_neverHalts c794M c794S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c794t_closed)⟩
noncomputable def c795M : Machine 4 := unpackMachine4 16319505217
noncomputable def c795tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfff70320ff4cfdf3f4ffd0f07c010307cf000c0cf00fc3c3d
noncomputable def c795tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ffffff33fc3f330fc3fffff83fe3ff8cfe00f80fef3f80f3
noncomputable def c795t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c795tl c795tr
noncomputable def c795S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c795t⟩
theorem c795tl_closed : every (GhostNGram.checkLocal c795M c795S 1) c795tl.values = true := by
  decide +kernel
theorem c795tr_closed : every (GhostNGram.checkLocal c795M c795S 1) c795tr.values = true := by
  decide +kernel
theorem c795t_closed : every (GhostNGram.checkLocal c795M c795S 1) c795t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c795tl c795tr (by decide +kernel) c795tl_closed c795tr_closed
noncomputable def c795 : VerifiedNonhalting4 := ⟨c795M,
  GhostNGram.check_neverHalts c795M c795S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c795t_closed)⟩
noncomputable def c796M : Machine 4 := unpackMachine4 17597761257
noncomputable def c796tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cc103070c13307c0c00c30303033001
noncomputable def c796tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3f33cfcf330fc0f3f00803ec0fb0f3
noncomputable def c796t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 2) c796tl c796tr
noncomputable def c796S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c796t⟩
theorem c796tl_closed : every (GhostNGram.checkLocal c796M c796S 1) c796tl.values = true := by
  decide +kernel
theorem c796tr_closed : every (GhostNGram.checkLocal c796M c796S 1) c796tr.values = true := by
  decide +kernel
theorem c796t_closed : every (GhostNGram.checkLocal c796M c796S 1) c796t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 2) c796tl c796tr (by decide +kernel) c796tl_closed c796tr_closed
noncomputable def c796 : VerifiedNonhalting4 := ⟨c796M,
  GhostNGram.check_neverHalts c796M c796S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c796t_closed)⟩
noncomputable def c797M : Machine 4 := unpackMachine4 17597761337
noncomputable def c797t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fc03e03cc0c100c000c3033c02
noncomputable def c797S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c797t⟩
theorem c797t_closed : every (GhostNGram.checkLocal c797M c797S 1) c797t.values = true := by
  decide +kernel
noncomputable def c797 : VerifiedNonhalting4 := ⟨c797M,
  GhostNGram.check_neverHalts c797M c797S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c797t_closed)⟩
noncomputable def c798M : Machine 4 := unpackMachine4 17597761377
noncomputable def c798t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc3f00f80f303040303033c02
noncomputable def c798S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c798t⟩
theorem c798t_closed : every (GhostNGram.checkLocal c798M c798S 1) c798t.values = true := by
  decide +kernel
noncomputable def c798 : VerifiedNonhalting4 := ⟨c798M,
  GhostNGram.check_neverHalts c798M c798S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c798t_closed)⟩
noncomputable def c799M : Machine 4 := unpackMachine4 17597761537
noncomputable def c799tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3e0f07c0200f80fc00c03f030f00c1
noncomputable def c799tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffcc3f33fc0f3f3f83fefff83f3
noncomputable def c799t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c799tl c799tr
noncomputable def c799S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c799t⟩
theorem c799tl_closed : every (GhostNGram.checkLocal c799M c799S 1) c799tl.values = true := by
  decide +kernel
theorem c799tr_closed : every (GhostNGram.checkLocal c799M c799S 1) c799tr.values = true := by
  decide +kernel
theorem c799t_closed : every (GhostNGram.checkLocal c799M c799S 1) c799t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c799tl c799tr (by decide +kernel) c799tl_closed c799tr_closed
noncomputable def c799 : VerifiedNonhalting4 := ⟨c799M,
  GhostNGram.check_neverHalts c799M c799S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c799t_closed)⟩
noncomputable def c800M : Machine 4 := unpackMachine4 17597761577
noncomputable def c800t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3f33fc0fe03cc3f3f00803e00c0c3c0307c3e
noncomputable def c800S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c800t⟩
theorem c800t_closed : every (GhostNGram.checkLocal c800M c800S 1) c800t.values = true := by
  decide +kernel
noncomputable def c800 : VerifiedNonhalting4 := ⟨c800M,
  GhostNGram.check_neverHalts c800M c800S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c800t_closed)⟩
noncomputable def c801M : Machine 4 := unpackMachine4 17598625217
noncomputable def c801t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33fc333e003cc303f3c334f032000c3f03000304003e
noncomputable def c801S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 3 3 2 0xf0c0), c801t⟩
theorem c801t_closed : every (GhostNGram.checkLocal c801M c801S 2) c801t.values = true := by
  decide +kernel
noncomputable def c801 : VerifiedNonhalting4 := ⟨c801M,
  GhostNGram.check_neverHalts c801M c801S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c801t_closed)⟩
noncomputable def c802M : Machine 4 := unpackMachine4 17598697217
noncomputable def c802tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3200f83fd3ff7ffd0f04cfd00c3c300307cfd
noncomputable def c802tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffcc3f33ffcfffff80f303fbcfe0ff83f3
noncomputable def c802t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c802tl c802tr
noncomputable def c802S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c802t⟩
theorem c802tl_closed : every (GhostNGram.checkLocal c802M c802S 1) c802tl.values = true := by
  decide +kernel
theorem c802tr_closed : every (GhostNGram.checkLocal c802M c802S 1) c802tr.values = true := by
  decide +kernel
theorem c802t_closed : every (GhostNGram.checkLocal c802M c802S 1) c802t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c802tl c802tr (by decide +kernel) c802tl_closed c802tr_closed
noncomputable def c802 : VerifiedNonhalting4 := ⟨c802M,
  GhostNGram.check_neverHalts c802M c802S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c802t_closed)⟩
noncomputable def c803M : Machine 4 := unpackMachine4 17598705217
noncomputable def c803tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3f803ef0f8cfe33f7cfd00c3c300307c32
noncomputable def c803tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffcff0ffcfff0fccc3f3ffbffe03cccff
noncomputable def c803t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1022) c803tl c803tr
noncomputable def c803S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c803t⟩
theorem c803tl_closed : every (GhostNGram.checkLocal c803M c803S 1) c803tl.values = true := by
  decide +kernel
theorem c803tr_closed : every (GhostNGram.checkLocal c803M c803S 1) c803tr.values = true := by
  decide +kernel
theorem c803t_closed : every (GhostNGram.checkLocal c803M c803S 1) c803t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1022) c803tl c803tr (by decide +kernel) c803tl_closed c803tr_closed
noncomputable def c803 : VerifiedNonhalting4 := ⟨c803M,
  GhostNGram.check_neverHalts c803M c803S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c803t_closed)⟩
noncomputable def c804M : Machine 4 := unpackMachine4 17598713217
noncomputable def c804t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ffffff30ffcfe03cc3ff00fbcfdf0c80c100c3c3033f4cfe
noncomputable def c804S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c804t⟩
theorem c804t_closed : every (GhostNGram.checkLocal c804M c804S 1) c804t.values = true := by
  decide +kernel
noncomputable def c804 : VerifiedNonhalting4 := ⟨c804M,
  GhostNGram.check_neverHalts c804M c804S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c804t_closed)⟩
noncomputable def c805M : Machine 4 := unpackMachine4 17599361337
noncomputable def c805t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30fcf3f0cfbff200f80f3fcc80c1f0c8ccc00c030c3f33cf2
noncomputable def c805S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c805t⟩
theorem c805t_closed : every (GhostNGram.checkLocal c805M c805S 1) c805t.values = true := by
  decide +kernel
noncomputable def c805 : VerifiedNonhalting4 := ⟨c805M,
  GhostNGram.check_neverHalts c805M c805S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c805t_closed)⟩
noncomputable def c806M : Machine 4 := unpackMachine4 17599361377
noncomputable def c806t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3f3cfc33effc803e03cfc32fcc8fcc00c0ccc0307cf2
noncomputable def c806S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c806t⟩
theorem c806t_closed : every (GhostNGram.checkLocal c806M c806S 1) c806t.values = true := by
  decide +kernel
noncomputable def c806 : VerifiedNonhalting4 := ⟨c806M,
  GhostNGram.check_neverHalts c806M c806S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c806t_closed)⟩
noncomputable def c807M : Machine 4 := unpackMachine4 17599361537
noncomputable def c807tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3e0f07c3200f83fc00c03f033f00c1
noncomputable def c807tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffcc3f33fc0f3f3f83fefff83f3
noncomputable def c807t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c807tl c807tr
noncomputable def c807S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c807t⟩
theorem c807tl_closed : every (GhostNGram.checkLocal c807M c807S 1) c807tl.values = true := by
  decide +kernel
theorem c807tr_closed : every (GhostNGram.checkLocal c807M c807S 1) c807tr.values = true := by
  decide +kernel
theorem c807t_closed : every (GhostNGram.checkLocal c807M c807S 1) c807t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c807tl c807tr (by decide +kernel) c807tl_closed c807tr_closed
noncomputable def c807 : VerifiedNonhalting4 := ⟨c807M,
  GhostNGram.check_neverHalts c807M c807S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c807t_closed)⟩
noncomputable def c808M : Machine 4 := unpackMachine4 17599361577
noncomputable def c808t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33fcfff0fcfffe03ccc3ff3f803ef0f80c100c0cfcf0c83fe
noncomputable def c808S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c808t⟩
theorem c808t_closed : every (GhostNGram.checkLocal c808M c808S 1) c808t.values = true := by
  decide +kernel
noncomputable def c808 : VerifiedNonhalting4 := ⟨c808M,
  GhostNGram.check_neverHalts c808M c808S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c808t_closed)⟩
noncomputable def c809M : Machine 4 := unpackMachine4 21437441357
noncomputable def c809tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf080c10f040c203303cc00c00f00fc0301
noncomputable def c809tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ffc0ff33fc3ff0fcc03f03f83fe03ccc3f
noncomputable def c809t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c809tl c809tr
noncomputable def c809S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c809t⟩
theorem c809tl_closed : every (GhostNGram.checkLocal c809M c809S 1) c809tl.values = true := by
  decide +kernel
theorem c809tr_closed : every (GhostNGram.checkLocal c809M c809S 1) c809tr.values = true := by
  decide +kernel
theorem c809t_closed : every (GhostNGram.checkLocal c809M c809S 1) c809t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c809tl c809tr (by decide +kernel) c809tl_closed c809tr_closed
noncomputable def c809 : VerifiedNonhalting4 := ⟨c809M,
  GhostNGram.check_neverHalts c809M c809S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c809t_closed)⟩
noncomputable def c810M : Machine 4 := unpackMachine4 21438881357
noncomputable def c810tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3e30f83c103c83f20f3030100c03f003300c1
noncomputable def c810tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ffc0ff33fc3ff03cc3f333f83fe3ff8c3f
noncomputable def c810t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c810tl c810tr
noncomputable def c810S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c810t⟩
theorem c810tl_closed : every (GhostNGram.checkLocal c810M c810S 1) c810tl.values = true := by
  decide +kernel
theorem c810tr_closed : every (GhostNGram.checkLocal c810M c810S 1) c810tr.values = true := by
  decide +kernel
theorem c810t_closed : every (GhostNGram.checkLocal c810M c810S 1) c810t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c810tl c810tr (by decide +kernel) c810tl_closed c810tr_closed
noncomputable def c810 : VerifiedNonhalting4 := ⟨c810M,
  GhostNGram.check_neverHalts c810M c810S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c810t_closed)⟩
noncomputable def c811M : Machine 4 := unpackMachine4 21439041357
noncomputable def c811t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fc03e03cc0c100c00cc0c040f2
noncomputable def c811S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c811t⟩
theorem c811t_closed : every (GhostNGram.checkLocal c811M c811S 1) c811t.values = true := by
  decide +kernel
noncomputable def c811 : VerifiedNonhalting4 := ⟨c811M,
  GhostNGram.check_neverHalts c811M c811S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c811t_closed)⟩
noncomputable def c812M : Machine 4 := unpackMachine4 21437121377
noncomputable def c812t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc3f00f80f303040300330302
noncomputable def c812S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c812t⟩
theorem c812t_closed : every (GhostNGram.checkLocal c812M c812S 1) c812t.values = true := by
  decide +kernel
noncomputable def c812 : VerifiedNonhalting4 := ⟨c812M,
  GhostNGram.check_neverHalts c812M c812S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c812t_closed)⟩
noncomputable def c813M : Machine 4 := unpackMachine4 21437441377
noncomputable def c813t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc3f00f80f303040300330302
noncomputable def c813S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c813t⟩
theorem c813t_closed : every (GhostNGram.checkLocal c813M c813S 1) c813t.values = true := by
  decide +kernel
noncomputable def c813 : VerifiedNonhalting4 := ⟨c813M,
  GhostNGram.check_neverHalts c813M c813S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c813t_closed)⟩
noncomputable def c814M : Machine 4 := unpackMachine4 21438241377
noncomputable def c814tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff303cc3f30ccc00c03f00333ccc
noncomputable def c814tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffbf3e03f833e0f0430200f8f3e
noncomputable def c814tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c814tll c814tlr
noncomputable def c814trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcfcf30fcff3330cfc333ccc0f3
noncomputable def c814trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffffcff3ffc0fff0fcf3ffcfccff
noncomputable def c814tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3135) c814trl c814trr
noncomputable def c814t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 51) c814tl c814tr
noncomputable def c814S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c814t⟩
theorem c814tll_closed : every (GhostNGram.checkLocal c814M c814S 1) c814tll.values = true := by
  decide +kernel
theorem c814tlr_closed : every (GhostNGram.checkLocal c814M c814S 1) c814tlr.values = true := by
  decide +kernel
theorem c814tl_closed : every (GhostNGram.checkLocal c814M c814S 1) c814tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c814tll c814tlr (by decide +kernel) c814tll_closed c814tlr_closed
theorem c814trl_closed : every (GhostNGram.checkLocal c814M c814S 1) c814trl.values = true := by
  decide +kernel
theorem c814trr_closed : every (GhostNGram.checkLocal c814M c814S 1) c814trr.values = true := by
  decide +kernel
theorem c814tr_closed : every (GhostNGram.checkLocal c814M c814S 1) c814tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3135) c814trl c814trr (by decide +kernel) c814trl_closed c814trr_closed
theorem c814t_closed : every (GhostNGram.checkLocal c814M c814S 1) c814t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 51) c814tl c814tr (by decide +kernel) c814tl_closed c814tr_closed
noncomputable def c814 : VerifiedNonhalting4 := ⟨c814M,
  GhostNGram.check_neverHalts c814M c814S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c814t_closed)⟩
noncomputable def c815M : Machine 4 := unpackMachine4 21438721377
noncomputable def c815t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcffc3f3cfccf3ccf80f330ff03e0cc803e03040300330ccc330433e
noncomputable def c815S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c815t⟩
theorem c815t_closed : every (GhostNGram.checkLocal c815M c815S 1) c815t.values = true := by
  decide +kernel
noncomputable def c815 : VerifiedNonhalting4 := ⟨c815M,
  GhostNGram.check_neverHalts c815M c815S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c815t_closed)⟩
noncomputable def c816M : Machine 4 := unpackMachine4 21438881377
noncomputable def c816t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfff30fccfffffbc3ef3f80f33fc833233c83cc00c00cc030403e
noncomputable def c816S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c816t⟩
theorem c816t_closed : every (GhostNGram.checkLocal c816M c816S 1) c816t.values = true := by
  decide +kernel
noncomputable def c816 : VerifiedNonhalting4 := ⟨c816M,
  GhostNGram.check_neverHalts c816M c816S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c816t_closed)⟩
noncomputable def c817M : Machine 4 := unpackMachine4 21439041377
noncomputable def c817t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf3ffcfcc3f03cccf3f0fc33200f8ccc00c00cc030433e
noncomputable def c817S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c817t⟩
theorem c817t_closed : every (GhostNGram.checkLocal c817M c817S 1) c817t.values = true := by
  decide +kernel
noncomputable def c817 : VerifiedNonhalting4 := ⟨c817M,
  GhostNGram.check_neverHalts c817M c817S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c817t_closed)⟩
noncomputable def c818M : Machine 4 := unpackMachine4 21436801397
noncomputable def c818tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3fe0ccc33e0f0403e03f83cc3f300cc00c00f033300c1
noncomputable def c818tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fffffffcfccfff3ffc3f0cfcff333cc3f330fcf3f
noncomputable def c818t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 243) c818tl c818tr
noncomputable def c818S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c818t⟩
theorem c818tl_closed : every (GhostNGram.checkLocal c818M c818S 1) c818tl.values = true := by
  decide +kernel
theorem c818tr_closed : every (GhostNGram.checkLocal c818M c818S 1) c818tr.values = true := by
  decide +kernel
theorem c818t_closed : every (GhostNGram.checkLocal c818M c818S 1) c818t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 243) c818tl c818tr (by decide +kernel) c818tl_closed c818tr_closed
noncomputable def c818 : VerifiedNonhalting4 := ⟨c818M,
  GhostNGram.check_neverHalts c818M c818S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c818t_closed)⟩
noncomputable def c819M : Machine 4 := unpackMachine4 21436865437
noncomputable def c819t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3cfc0f330fc03e3334fcd0cf80fc30f0f3cf3c0030f0c3f30ffc00c1
noncomputable def c819S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c819t⟩
theorem c819t_closed : every (GhostNGram.checkLocal c819M c819S 1) c819t.values = true := by
  decide +kernel
noncomputable def c819 : VerifiedNonhalting4 := ⟨c819M,
  GhostNGram.check_neverHalts c819M c819S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c819t_closed)⟩
noncomputable def c820M : Machine 4 := unpackMachine4 21436945437
noncomputable def c820tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc10f04ffcf3f03fcfff3c3c03f03f000c3c3030f0cfc
noncomputable def c820tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffffffccff0fccc3f0ffcffefff80fef3f403e0ff80f3
noncomputable def c820t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c820tl c820tr
noncomputable def c820S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c820t⟩
theorem c820tl_closed : every (GhostNGram.checkLocal c820M c820S 1) c820tl.values = true := by
  decide +kernel
theorem c820tr_closed : every (GhostNGram.checkLocal c820M c820S 1) c820tr.values = true := by
  decide +kernel
theorem c820t_closed : every (GhostNGram.checkLocal c820M c820S 1) c820t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c820tl c820tr (by decide +kernel) c820tl_closed c820tr_closed
noncomputable def c820 : VerifiedNonhalting4 := ⟨c820M,
  GhostNGram.check_neverHalts c820M c820S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c820t_closed)⟩
noncomputable def c821M : Machine 4 := unpackMachine4 21438241577
noncomputable def c821tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xccc3c200f83fe0ff0ffc00c00fc33f00c1
noncomputable def c821tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff33ffcff3ffcc3f33cc3f33fcfc3f
noncomputable def c821t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 243) c821tl c821tr
noncomputable def c821S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c821t⟩
theorem c821tl_closed : every (GhostNGram.checkLocal c821M c821S 1) c821tl.values = true := by
  decide +kernel
theorem c821tr_closed : every (GhostNGram.checkLocal c821M c821S 1) c821tr.values = true := by
  decide +kernel
theorem c821t_closed : every (GhostNGram.checkLocal c821M c821S 1) c821t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 243) c821tl c821tr (by decide +kernel) c821tl_closed c821tr_closed
noncomputable def c821 : VerifiedNonhalting4 := ⟨c821M,
  GhostNGram.check_neverHalts c821M c821S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c821t_closed)⟩
noncomputable def c822M : Machine 4 := unpackMachine4 1212993257
noncomputable def c822t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc0f303083c200f80c100340cc00c000c0004002
noncomputable def c822S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c822t⟩
theorem c822t_closed : every (GhostNGram.checkLocal c822M c822S 1) c822t.values = true := by
  decide +kernel
noncomputable def c822 : VerifiedNonhalting4 := ⟨c822M,
  GhostNGram.check_neverHalts c822M c822S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c822t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part124
