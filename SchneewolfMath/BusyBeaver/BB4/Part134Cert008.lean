import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part134
noncomputable def c714M : Machine 4 := unpackMachine4 8577443597
noncomputable def c714tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xccc33fcf00c10c0bc3c0cf003c00c033030f0f3c
noncomputable def c714tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccff33cf0ffc3c0cff3ccc0f3ccff3303cfc0f
noncomputable def c714t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15411) c714tl c714tr
noncomputable def c714S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c714t⟩
theorem c714tl_closed : every (GhostNGram.checkLocal c714M c714S 1) c714tl.values = true := by
  decide +kernel
theorem c714tr_closed : every (GhostNGram.checkLocal c714M c714S 1) c714tr.values = true := by
  decide +kernel
theorem c714t_closed : every (GhostNGram.checkLocal c714M c714S 1) c714t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15411) c714tl c714tr (by decide +kernel) c714tl_closed c714tr_closed
noncomputable def c714 : VerifiedNonhalting4 := ⟨c714M,
  GhostNGram.check_neverHalts c714M c714S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c714t_closed)⟩
noncomputable def c715M : Machine 4 := unpackMachine4 9857459217
noncomputable def c715tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x2300800d3037c0d0c0730100c0001c0040c1
noncomputable def c715tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c0ffc3fcf3003cc0ff0ccf330c0803330cff33
noncomputable def c715t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c715tl c715tr
noncomputable def c715S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c715t⟩
theorem c715tl_closed : every (GhostNGram.checkLocal c715M c715S 1) c715tl.values = true := by
  decide +kernel
theorem c715tr_closed : every (GhostNGram.checkLocal c715M c715S 1) c715tr.values = true := by
  decide +kernel
theorem c715t_closed : every (GhostNGram.checkLocal c715M c715S 1) c715t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c715tl c715tr (by decide +kernel) c715tl_closed c715tr_closed
noncomputable def c715 : VerifiedNonhalting4 := ⟨c715M,
  GhostNGram.check_neverHalts c715M c715S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c715t_closed)⟩
noncomputable def c716M : Machine 4 := unpackMachine4 9857491257
noncomputable def c716tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c0d000800dcc040c13034001c004c0c00c000cf030301
noncomputable def c716tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf03ff0ff3cc00f303fc333ccc033f00830230cff33
noncomputable def c716t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c716tl c716tr
noncomputable def c716S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c716t⟩
theorem c716tl_closed : every (GhostNGram.checkLocal c716M c716S 1) c716tl.values = true := by
  decide +kernel
theorem c716tr_closed : every (GhostNGram.checkLocal c716M c716S 1) c716tr.values = true := by
  decide +kernel
theorem c716t_closed : every (GhostNGram.checkLocal c716M c716S 1) c716t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c716tl c716tr (by decide +kernel) c716tl_closed c716tr_closed
noncomputable def c716 : VerifiedNonhalting4 := ⟨c716M,
  GhostNGram.check_neverHalts c716M c716S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c716t_closed)⟩
noncomputable def c717M : Machine 4 := unpackMachine4 9857491277
noncomputable def c717tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30023037c0d000bc0c00c000c30300c1
noncomputable def c717tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f0ffccfcf3f03fc33cc0803330ccf33
noncomputable def c717t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 770) c717tl c717tr
noncomputable def c717S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c717t⟩
theorem c717tl_closed : every (GhostNGram.checkLocal c717M c717S 1) c717tl.values = true := by
  decide +kernel
theorem c717tr_closed : every (GhostNGram.checkLocal c717M c717S 1) c717tr.values = true := by
  decide +kernel
theorem c717t_closed : every (GhostNGram.checkLocal c717M c717S 1) c717t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 770) c717tl c717tr (by decide +kernel) c717tl_closed c717tr_closed
noncomputable def c717 : VerifiedNonhalting4 := ⟨c717M,
  GhostNGram.check_neverHalts c717M c717S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c717t_closed)⟩
noncomputable def c718M : Machine 4 := unpackMachine4 9857491297
noncomputable def c718tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30200304f00dfc034f00c000c0300ccc033f00c
noncomputable def c718tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc03c33333c3cff033f00cf30333c0cc0c33
noncomputable def c718t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49203) c718tl c718tr
noncomputable def c718S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 7 3 2 0x3f3f30fc300), c718t⟩
theorem c718tl_closed : every (GhostNGram.checkLocal c718M c718S 2) c718tl.values = true := by
  decide +kernel
theorem c718tr_closed : every (GhostNGram.checkLocal c718M c718S 2) c718tr.values = true := by
  decide +kernel
theorem c718t_closed : every (GhostNGram.checkLocal c718M c718S 2) c718t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49203) c718tl c718tr (by decide +kernel) c718tl_closed c718tr_closed
noncomputable def c718 : VerifiedNonhalting4 := ⟨c718M,
  GhostNGram.check_neverHalts c718M c718S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c718t_closed)⟩
noncomputable def c719M : Machine 4 := unpackMachine4 9857491337
noncomputable def c719t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfc3fcf3f03cf3330cfc33fccc3023037c0df0300300030c0c0304033
noncomputable def c719S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c719t⟩
theorem c719t_closed : every (GhostNGram.checkLocal c719M c719S 1) c719t.values = true := by
  decide +kernel
noncomputable def c719 : VerifiedNonhalting4 := ⟨c719M,
  GhostNGram.check_neverHalts c719M c719S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c719t_closed)⟩
noncomputable def c720M : Machine 4 := unpackMachine4 9857491357
noncomputable def c720tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0d030400d3037c0c00c000c3030001
noncomputable def c720tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f0ffccfcf3f03fc330c0803330ccf33
noncomputable def c720t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 2) c720tl c720tr
noncomputable def c720S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c720t⟩
theorem c720tl_closed : every (GhostNGram.checkLocal c720M c720S 1) c720tl.values = true := by
  decide +kernel
theorem c720tr_closed : every (GhostNGram.checkLocal c720M c720S 1) c720tr.values = true := by
  decide +kernel
theorem c720t_closed : every (GhostNGram.checkLocal c720M c720S 1) c720t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 2) c720tl c720tr (by decide +kernel) c720tl_closed c720tr_closed
noncomputable def c720 : VerifiedNonhalting4 := ⟨c720M,
  GhostNGram.check_neverHalts c720M c720S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c720t_closed)⟩
noncomputable def c721M : Machine 4 := unpackMachine4 9857491397
noncomputable def c721tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x800d3037c0df03000100c000c30300c1
noncomputable def c721tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc3c00f303fc0f3ccff3300ccc33f0cfcf3
noncomputable def c721t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 770) c721tl c721tr
noncomputable def c721S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c721t⟩
theorem c721tl_closed : every (GhostNGram.checkLocal c721M c721S 1) c721tl.values = true := by
  decide +kernel
theorem c721tr_closed : every (GhostNGram.checkLocal c721M c721S 1) c721tr.values = true := by
  decide +kernel
theorem c721t_closed : every (GhostNGram.checkLocal c721M c721S 1) c721t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 770) c721tl c721tr (by decide +kernel) c721tl_closed c721tr_closed
noncomputable def c721 : VerifiedNonhalting4 := ⟨c721M,
  GhostNGram.check_neverHalts c721M c721S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c721t_closed)⟩
noncomputable def c722M : Machine 4 := unpackMachine4 9857491437
noncomputable def c722tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff0fcc0cf0f3c033000c0c30f0c0f30
noncomputable def c722tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0dfcf00c1303433c00f0c3cf0f0f3c
noncomputable def c722tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16368) c722tll c722tlr
noncomputable def c722trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x333f37fcd0c0bccdfc340cd33343cd
noncomputable def c722trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcff03ff0ff33fcf3f0ccf33fccfff3
noncomputable def c722tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3123) c722trl c722trr
noncomputable def c722t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3853) c722tl c722tr
noncomputable def c722S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c722t⟩
theorem c722tll_closed : every (GhostNGram.checkLocal c722M c722S 1) c722tll.values = true := by
  decide +kernel
theorem c722tlr_closed : every (GhostNGram.checkLocal c722M c722S 1) c722tlr.values = true := by
  decide +kernel
theorem c722tl_closed : every (GhostNGram.checkLocal c722M c722S 1) c722tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16368) c722tll c722tlr (by decide +kernel) c722tll_closed c722tlr_closed
theorem c722trl_closed : every (GhostNGram.checkLocal c722M c722S 1) c722trl.values = true := by
  decide +kernel
theorem c722trr_closed : every (GhostNGram.checkLocal c722M c722S 1) c722trr.values = true := by
  decide +kernel
theorem c722tr_closed : every (GhostNGram.checkLocal c722M c722S 1) c722tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3123) c722trl c722trr (by decide +kernel) c722trl_closed c722trr_closed
theorem c722t_closed : every (GhostNGram.checkLocal c722M c722S 1) c722t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3853) c722tl c722tr (by decide +kernel) c722tl_closed c722tr_closed
noncomputable def c722 : VerifiedNonhalting4 := ⟨c722M,
  GhostNGram.check_neverHalts c722M c722S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c722t_closed)⟩
noncomputable def c723M : Machine 4 := unpackMachine4 9857491477
noncomputable def c723tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x300bc023037c0d00080010304c3c00c003cf0f000d
noncomputable def c723tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf03ff0ff3cc00f303fc333ccc0333c0bf0230cff33
noncomputable def c723t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 770) c723tl c723tr
noncomputable def c723S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c723t⟩
theorem c723tl_closed : every (GhostNGram.checkLocal c723M c723S 1) c723tl.values = true := by
  decide +kernel
theorem c723tr_closed : every (GhostNGram.checkLocal c723M c723S 1) c723tr.values = true := by
  decide +kernel
theorem c723t_closed : every (GhostNGram.checkLocal c723M c723S 1) c723t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 770) c723tl c723tr (by decide +kernel) c723tl_closed c723tr_closed
noncomputable def c723 : VerifiedNonhalting4 := ⟨c723M,
  GhostNGram.check_neverHalts c723M c723S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c723t_closed)⟩
noncomputable def c724M : Machine 4 := unpackMachine4 9857491497
noncomputable def c724t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfc3fcf3f03cf3330cfc33fccc3023037c0df0f003000f0c3c0304033
noncomputable def c724S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c724t⟩
theorem c724t_closed : every (GhostNGram.checkLocal c724M c724S 1) c724t.values = true := by
  decide +kernel
noncomputable def c724 : VerifiedNonhalting4 := ⟨c724M,
  GhostNGram.check_neverHalts c724M c724S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c724t_closed)⟩
noncomputable def c725M : Machine 4 := unpackMachine4 9857491537
noncomputable def c725tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc0d03043c13ff3cfc0ff3ffc03f0c3cf0f03f000c00f000f0cfc
noncomputable def c725tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf33ffcff03fcf3ffcff0f3cccc33f0cc3023c37f0d00cff33
noncomputable def c725t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15373) c725tl c725tr
noncomputable def c725S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c725t⟩
theorem c725tl_closed : every (GhostNGram.checkLocal c725M c725S 1) c725tl.values = true := by
  decide +kernel
theorem c725tr_closed : every (GhostNGram.checkLocal c725M c725S 1) c725tr.values = true := by
  decide +kernel
theorem c725t_closed : every (GhostNGram.checkLocal c725M c725S 1) c725t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15373) c725tl c725tr (by decide +kernel) c725tl_closed c725tr_closed
noncomputable def c725 : VerifiedNonhalting4 := ⟨c725M,
  GhostNGram.check_neverHalts c725M c725S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c725t_closed)⟩
noncomputable def c726M : Machine 4 := unpackMachine4 9857491557
noncomputable def c726tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0df034f3cfcf00c130f3c3c00c033000f033c
noncomputable def c726tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c0ffc3cf33fccfcf300ccc333337ccd0c0bc33
noncomputable def c726t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c726tl c726tr
noncomputable def c726S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c726t⟩
theorem c726tl_closed : every (GhostNGram.checkLocal c726M c726S 1) c726tl.values = true := by
  decide +kernel
theorem c726tr_closed : every (GhostNGram.checkLocal c726M c726S 1) c726tr.values = true := by
  decide +kernel
theorem c726t_closed : every (GhostNGram.checkLocal c726M c726S 1) c726t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c726tl c726tr (by decide +kernel) c726tl_closed c726tr_closed
noncomputable def c726 : VerifiedNonhalting4 := ⟨c726M,
  GhostNGram.check_neverHalts c726M c726S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c726t_closed)⟩
noncomputable def c727M : Machine 4 := unpackMachine4 9857491597
noncomputable def c727tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x83023c37c0d0c37f0d00343010304c3c00c003cf0f0c0d
noncomputable def c727tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccff33ff0ff03cf0f033c0f3f3ccf3330cfc33fcccc0f
noncomputable def c727t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 51) c727tl c727tr
noncomputable def c727S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c727t⟩
theorem c727tl_closed : every (GhostNGram.checkLocal c727M c727S 1) c727tl.values = true := by
  decide +kernel
theorem c727tr_closed : every (GhostNGram.checkLocal c727M c727S 1) c727tr.values = true := by
  decide +kernel
theorem c727t_closed : every (GhostNGram.checkLocal c727M c727S 1) c727t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 51) c727tl c727tr (by decide +kernel) c727tl_closed c727tr_closed
noncomputable def c727 : VerifiedNonhalting4 := ⟨c727M,
  GhostNGram.check_neverHalts c727M c727S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c727t_closed)⟩
noncomputable def c728M : Machine 4 := unpackMachine4 9857499217
noncomputable def c728t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfc3fcf3f03cf3330cfc33fccc302f034002003403000040c13034033
noncomputable def c728S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c728t⟩
theorem c728t_closed : every (GhostNGram.checkLocal c728M c728S 1) c728t.values = true := by
  decide +kernel
noncomputable def c728 : VerifiedNonhalting4 := ⟨c728M,
  GhostNGram.check_neverHalts c728M c728S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c728t_closed)⟩
noncomputable def c729M : Machine 4 := unpackMachine4 9857515217
noncomputable def c729tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f0340020c0800d00c00010304c0d
noncomputable def c729tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc3cc0ff03fcf3f0ccf33fccc00f
noncomputable def c729t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3123) c729tl c729tr
noncomputable def c729S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c729t⟩
theorem c729tl_closed : every (GhostNGram.checkLocal c729M c729S 1) c729tl.values = true := by
  decide +kernel
theorem c729tr_closed : every (GhostNGram.checkLocal c729M c729S 1) c729tr.values = true := by
  decide +kernel
theorem c729t_closed : every (GhostNGram.checkLocal c729M c729S 1) c729t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3123) c729tl c729tr (by decide +kernel) c729tl_closed c729tr_closed
noncomputable def c729 : VerifiedNonhalting4 := ⟨c729M,
  GhostNGram.check_neverHalts c729M c729S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c729t_closed)⟩
noncomputable def c730M : Machine 4 := unpackMachine4 9857531257
noncomputable def c730tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f0c3033c0c3c30f3000c0c30f0c3f30
noncomputable def c730tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f4c3df0f70c1c007301030403d
noncomputable def c730tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1) c730tll c730tlr
noncomputable def c730trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xccf02fc0bc02f3f40023008302
noncomputable def c730trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc3cc0ff03fcf3f0ccf33fccc00f
noncomputable def c730tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3123) c730trl c730trr
noncomputable def c730t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c730tl c730tr
noncomputable def c730S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c730t⟩
theorem c730tll_closed : every (GhostNGram.checkLocal c730M c730S 1) c730tll.values = true := by
  decide +kernel
theorem c730tlr_closed : every (GhostNGram.checkLocal c730M c730S 1) c730tlr.values = true := by
  decide +kernel
theorem c730tl_closed : every (GhostNGram.checkLocal c730M c730S 1) c730tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1) c730tll c730tlr (by decide +kernel) c730tll_closed c730tlr_closed
theorem c730trl_closed : every (GhostNGram.checkLocal c730M c730S 1) c730trl.values = true := by
  decide +kernel
theorem c730trr_closed : every (GhostNGram.checkLocal c730M c730S 1) c730trr.values = true := by
  decide +kernel
theorem c730tr_closed : every (GhostNGram.checkLocal c730M c730S 1) c730tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3123) c730trl c730trr (by decide +kernel) c730trl_closed c730trr_closed
theorem c730t_closed : every (GhostNGram.checkLocal c730M c730S 1) c730t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c730tl c730tr (by decide +kernel) c730tl_closed c730tr_closed
noncomputable def c730 : VerifiedNonhalting4 := ⟨c730M,
  GhostNGram.check_neverHalts c730M c730S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c730t_closed)⟩
noncomputable def c731M : Machine 4 := unpackMachine4 9857531277
noncomputable def c731tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfdc008c3df0f4cfdf033f0c00c3c30fcc00c1
noncomputable def c731tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc3ff33f3cfc0f30cfc33cc0b0c200ccf33
noncomputable def c731t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 770) c731tl c731tr
noncomputable def c731S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c731t⟩
theorem c731tl_closed : every (GhostNGram.checkLocal c731M c731S 1) c731tl.values = true := by
  decide +kernel
theorem c731tr_closed : every (GhostNGram.checkLocal c731M c731S 1) c731tr.values = true := by
  decide +kernel
theorem c731t_closed : every (GhostNGram.checkLocal c731M c731S 1) c731t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 770) c731tl c731tr (by decide +kernel) c731tl_closed c731tr_closed
noncomputable def c731 : VerifiedNonhalting4 := ⟨c731M,
  GhostNGram.check_neverHalts c731M c731S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c731t_closed)⟩
noncomputable def c732M : Machine 4 := unpackMachine4 9857531297
noncomputable def c732tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc3f7f03d3c3f400c1000c3f030fc030f03d
noncomputable def c732tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc03c33333c3cff033f00cf30333c0cc0c33
noncomputable def c732t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 770) c732tl c732tr
noncomputable def c732S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 6 3 2 0xfcfcc3f00), c732t⟩
theorem c732tl_closed : every (GhostNGram.checkLocal c732M c732S 2) c732tl.values = true := by
  decide +kernel
theorem c732tr_closed : every (GhostNGram.checkLocal c732M c732S 2) c732tr.values = true := by
  decide +kernel
theorem c732t_closed : every (GhostNGram.checkLocal c732M c732S 2) c732t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 770) c732tl c732tr (by decide +kernel) c732tl_closed c732tr_closed
noncomputable def c732 : VerifiedNonhalting4 := ⟨c732M,
  GhostNGram.check_neverHalts c732M c732S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c732t_closed)⟩
noncomputable def c733M : Machine 4 := unpackMachine4 9857531337
noncomputable def c733tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0f7f0c0304c3d0030c0c00c3c30fcc3c0c
noncomputable def c733tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc3ff33f3cfc0f30cfc33f3f430200ccf33
noncomputable def c733t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c733tl c733tr
noncomputable def c733S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c733t⟩
theorem c733tl_closed : every (GhostNGram.checkLocal c733M c733S 1) c733tl.values = true := by
  decide +kernel
theorem c733tr_closed : every (GhostNGram.checkLocal c733M c733S 1) c733tr.values = true := by
  decide +kernel
theorem c733t_closed : every (GhostNGram.checkLocal c733M c733S 1) c733t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c733tl c733tr (by decide +kernel) c733tl_closed c733tr_closed
noncomputable def c733 : VerifiedNonhalting4 := ⟨c733M,
  GhostNGram.check_neverHalts c733M c733S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c733t_closed)⟩
noncomputable def c734M : Machine 4 := unpackMachine4 9857531397
noncomputable def c734tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30f7c3d0307f0c000403df033f303033c3000c0c303cc0f0c
noncomputable def c734tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf03ff0f003ff33f3ccc0ff0cc03330cc00233f7cfd0c08f33
noncomputable def c734t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c734tl c734tr
noncomputable def c734S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c734t⟩
theorem c734tl_closed : every (GhostNGram.checkLocal c734M c734S 1) c734tl.values = true := by
  decide +kernel
theorem c734tr_closed : every (GhostNGram.checkLocal c734M c734S 1) c734tr.values = true := by
  decide +kernel
theorem c734t_closed : every (GhostNGram.checkLocal c734M c734S 1) c734t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c734tl c734tr (by decide +kernel) c734tl_closed c734tr_closed
noncomputable def c734 : VerifiedNonhalting4 := ⟨c734M,
  GhostNGram.check_neverHalts c734M c734S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c734t_closed)⟩
noncomputable def c735M : Machine 4 := unpackMachine4 9857531477
noncomputable def c735tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcfdf0f40fd00f7f3c0304c3df0f3f3030f3c3000c0c303cc0f3c
noncomputable def c735tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3c3ff0f303ff33f3cfc0ff0cc03330cff02f008302f308f33
noncomputable def c735t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c735tl c735tr
noncomputable def c735S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c735t⟩
theorem c735tl_closed : every (GhostNGram.checkLocal c735M c735S 1) c735tl.values = true := by
  decide +kernel
theorem c735tr_closed : every (GhostNGram.checkLocal c735M c735S 1) c735tr.values = true := by
  decide +kernel
theorem c735t_closed : every (GhostNGram.checkLocal c735M c735S 1) c735t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c735tl c735tr (by decide +kernel) c735tl_closed c735tr_closed
noncomputable def c735 : VerifiedNonhalting4 := ⟨c735M,
  GhostNGram.check_neverHalts c735M c735S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c735t_closed)⟩
noncomputable def c736M : Machine 4 := unpackMachine4 9857531537
noncomputable def c736tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcf3ff0f0f3cf000c3c30fcc03f0
noncomputable def c736tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0f43c130f7ffcf3f03fc3ff00c1
noncomputable def c736tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3324) c736tll c736tlr
noncomputable def c736trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30cc30200ccffdfcf4cfdf3f7ffd
noncomputable def c736trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3ff0ff33fff33ccff33f3cfc0f
noncomputable def c736tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15411) c736trl c736trr
noncomputable def c736t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3901) c736tl c736tr
noncomputable def c736S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c736t⟩
theorem c736tll_closed : every (GhostNGram.checkLocal c736M c736S 1) c736tll.values = true := by
  decide +kernel
theorem c736tlr_closed : every (GhostNGram.checkLocal c736M c736S 1) c736tlr.values = true := by
  decide +kernel
theorem c736tl_closed : every (GhostNGram.checkLocal c736M c736S 1) c736tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3324) c736tll c736tlr (by decide +kernel) c736tll_closed c736tlr_closed
theorem c736trl_closed : every (GhostNGram.checkLocal c736M c736S 1) c736trl.values = true := by
  decide +kernel
theorem c736trr_closed : every (GhostNGram.checkLocal c736M c736S 1) c736trr.values = true := by
  decide +kernel
theorem c736tr_closed : every (GhostNGram.checkLocal c736M c736S 1) c736tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15411) c736trl c736trr (by decide +kernel) c736trl_closed c736trr_closed
theorem c736t_closed : every (GhostNGram.checkLocal c736M c736S 1) c736t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3901) c736tl c736tr (by decide +kernel) c736tl_closed c736tr_closed
noncomputable def c736 : VerifiedNonhalting4 := ⟨c736M,
  GhostNGram.check_neverHalts c736M c736S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c736t_closed)⟩
noncomputable def c737M : Machine 4 := unpackMachine4 9857531597
noncomputable def c737tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f3ff0f0f3f3c33c3cf000c3c30fcc0ff0
noncomputable def c737tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3df0f433d3cf40c13ff3ffc0c04c3d
noncomputable def c737tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15612) c737tll c737tlr
noncomputable def c737trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ccc03330cfc33fff4002f3f43fd3ff4302
noncomputable def c737trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcff33c3cf3f3ff0ff3cfff3f03cccf
noncomputable def c737tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16179) c737trl c737trr
noncomputable def c737t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c737tl c737tr
noncomputable def c737S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c737t⟩
theorem c737tll_closed : every (GhostNGram.checkLocal c737M c737S 1) c737tll.values = true := by
  decide +kernel
theorem c737tlr_closed : every (GhostNGram.checkLocal c737M c737S 1) c737tlr.values = true := by
  decide +kernel
theorem c737tl_closed : every (GhostNGram.checkLocal c737M c737S 1) c737tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15612) c737tll c737tlr (by decide +kernel) c737tll_closed c737tlr_closed
theorem c737trl_closed : every (GhostNGram.checkLocal c737M c737S 1) c737trl.values = true := by
  decide +kernel
theorem c737trr_closed : every (GhostNGram.checkLocal c737M c737S 1) c737trr.values = true := by
  decide +kernel
theorem c737tr_closed : every (GhostNGram.checkLocal c737M c737S 1) c737tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16179) c737trl c737trr (by decide +kernel) c737trl_closed c737trr_closed
theorem c737t_closed : every (GhostNGram.checkLocal c737M c737S 1) c737t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c737tl c737tr (by decide +kernel) c737tl_closed c737tr_closed
noncomputable def c737 : VerifiedNonhalting4 := ⟨c737M,
  GhostNGram.check_neverHalts c737M c737S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c737t_closed)⟩
noncomputable def c738M : Machine 4 := unpackMachine4 9857547217
noncomputable def c738tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3023c08002300bc0200f4c3d00c00010307c3d
noncomputable def c738tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc3c00f303fc0f3ccff3300ccc33f0cfcf3
noncomputable def c738t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16130) c738tl c738tr
noncomputable def c738S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c738t⟩
theorem c738tl_closed : every (GhostNGram.checkLocal c738M c738S 1) c738tl.values = true := by
  decide +kernel
theorem c738tr_closed : every (GhostNGram.checkLocal c738M c738S 1) c738tr.values = true := by
  decide +kernel
theorem c738t_closed : every (GhostNGram.checkLocal c738M c738S 1) c738t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16130) c738tl c738tr (by decide +kernel) c738tl_closed c738tr_closed
noncomputable def c738 : VerifiedNonhalting4 := ⟨c738M,
  GhostNGram.check_neverHalts c738M c738S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c738t_closed)⟩
noncomputable def c739M : Machine 4 := unpackMachine4 9857571237
noncomputable def c739tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x300f0c33c00f30c3cc000f0c30c00330000c30030030c30330
noncomputable def c739tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xcf0cf3c33cc0c30c33c30cf00300c0cc3fc0000c30030cc0c
noncomputable def c739tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197616) c739tlll c739tllr
noncomputable def c739tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3c0c103304000100304c0c10f330fccc0c330f0ccfc333fccc
noncomputable def c739tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f03d3f0f4003d0c0f4f03df0f04cfc1f330403c130f07cfc1
noncomputable def c739tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52417) c739tlrl c739tlrr
noncomputable def c739tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 204) c739tll c739tlr
noncomputable def c739trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf020fc0833023cc0bf302ffcf400023ccf7f33d3fcf40302
noncomputable def c739trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33333cccc3c333f0cffc333c0cff033ffc0800330c0cc0c33
noncomputable def c739trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65282) c739trll c739trlr
noncomputable def c739trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xfff3fffcffcf33cfcff3f33c3cff0f30fcccff33ffcccfcf3
noncomputable def c739trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfff3ff0cfff33ff3cfff03ff30f0303c3c0f3f03fff0f
noncomputable def c739trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258063) c739trrl c739trrr
noncomputable def c739tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258867) c739trl c739trr
noncomputable def c739t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261181) c739tl c739tr
noncomputable def c739S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 6 3 2 0xfcf0fc300), c739t⟩
theorem c739tlll_closed : every (GhostNGram.checkLocal c739M c739S 2) c739tlll.values = true := by
  decide +kernel
theorem c739tllr_closed : every (GhostNGram.checkLocal c739M c739S 2) c739tllr.values = true := by
  decide +kernel
theorem c739tll_closed : every (GhostNGram.checkLocal c739M c739S 2) c739tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197616) c739tlll c739tllr (by decide +kernel) c739tlll_closed c739tllr_closed
theorem c739tlrl_closed : every (GhostNGram.checkLocal c739M c739S 2) c739tlrl.values = true := by
  decide +kernel
theorem c739tlrr_closed : every (GhostNGram.checkLocal c739M c739S 2) c739tlrr.values = true := by
  decide +kernel
theorem c739tlr_closed : every (GhostNGram.checkLocal c739M c739S 2) c739tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52417) c739tlrl c739tlrr (by decide +kernel) c739tlrl_closed c739tlrr_closed
theorem c739tl_closed : every (GhostNGram.checkLocal c739M c739S 2) c739tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 204) c739tll c739tlr (by decide +kernel) c739tll_closed c739tlr_closed
theorem c739trll_closed : every (GhostNGram.checkLocal c739M c739S 2) c739trll.values = true := by
  decide +kernel
theorem c739trlr_closed : every (GhostNGram.checkLocal c739M c739S 2) c739trlr.values = true := by
  decide +kernel
theorem c739trl_closed : every (GhostNGram.checkLocal c739M c739S 2) c739trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65282) c739trll c739trlr (by decide +kernel) c739trll_closed c739trlr_closed
theorem c739trrl_closed : every (GhostNGram.checkLocal c739M c739S 2) c739trrl.values = true := by
  decide +kernel
theorem c739trrr_closed : every (GhostNGram.checkLocal c739M c739S 2) c739trrr.values = true := by
  decide +kernel
theorem c739trr_closed : every (GhostNGram.checkLocal c739M c739S 2) c739trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258063) c739trrl c739trrr (by decide +kernel) c739trrl_closed c739trrr_closed
theorem c739tr_closed : every (GhostNGram.checkLocal c739M c739S 2) c739tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258867) c739trl c739trr (by decide +kernel) c739trl_closed c739trr_closed
theorem c739t_closed : every (GhostNGram.checkLocal c739M c739S 2) c739t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261181) c739tl c739tr (by decide +kernel) c739tl_closed c739tr_closed
noncomputable def c739 : VerifiedNonhalting4 := ⟨c739M,
  GhostNGram.check_neverHalts c739M c739S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c739t_closed)⟩
noncomputable def c740M : Machine 4 := unpackMachine4 9857571257
noncomputable def c740tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf333ff00330cccf3c03f000c00f033c0ff0
noncomputable def c740tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33dc0f4c3df0f43c13f33fcc030403d
noncomputable def c740tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 972) c740tll c740tlr
noncomputable def c740trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xccffdfff4302c3f43fd3cf7f3d03f73fd
noncomputable def c740trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcff03ff0ff33fcf3f0ccf33fccfff3
noncomputable def c740tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3123) c740trl c740trr
noncomputable def c740t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13117) c740tl c740tr
noncomputable def c740S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c740t⟩
theorem c740tll_closed : every (GhostNGram.checkLocal c740M c740S 1) c740tll.values = true := by
  decide +kernel
theorem c740tlr_closed : every (GhostNGram.checkLocal c740M c740S 1) c740tlr.values = true := by
  decide +kernel
theorem c740tl_closed : every (GhostNGram.checkLocal c740M c740S 1) c740tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 972) c740tll c740tlr (by decide +kernel) c740tll_closed c740tlr_closed
theorem c740trl_closed : every (GhostNGram.checkLocal c740M c740S 1) c740trl.values = true := by
  decide +kernel
theorem c740trr_closed : every (GhostNGram.checkLocal c740M c740S 1) c740trr.values = true := by
  decide +kernel
theorem c740tr_closed : every (GhostNGram.checkLocal c740M c740S 1) c740tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3123) c740trl c740trr (by decide +kernel) c740trl_closed c740trr_closed
theorem c740t_closed : every (GhostNGram.checkLocal c740M c740S 1) c740t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13117) c740tl c740tr (by decide +kernel) c740tl_closed c740tr_closed
noncomputable def c740 : VerifiedNonhalting4 := ⟨c740M,
  GhostNGram.check_neverHalts c740M c740S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c740t_closed)⟩
noncomputable def c741M : Machine 4 := unpackMachine4 9857571337
noncomputable def c741tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcccf330f0cfc300cc3033c0c00c0330003030c
noncomputable def c741tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c0ffc3cf33fccfcf300ccc3330f7c3d0c0bc33
noncomputable def c741t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c741tl c741tr
noncomputable def c741S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c741t⟩
theorem c741tl_closed : every (GhostNGram.checkLocal c741M c741S 1) c741tl.values = true := by
  decide +kernel
theorem c741tr_closed : every (GhostNGram.checkLocal c741M c741S 1) c741tr.values = true := by
  decide +kernel
theorem c741t_closed : every (GhostNGram.checkLocal c741M c741S 1) c741t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c741tl c741tr (by decide +kernel) c741tl_closed c741tr_closed
noncomputable def c741 : VerifiedNonhalting4 := ⟨c741M,
  GhostNGram.check_neverHalts c741M c741S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c741t_closed)⟩
noncomputable def c742M : Machine 4 := unpackMachine4 9857571357
noncomputable def c742tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf3dfcf7c3d0f04c3d0cf7ccc0c040cc00c00f033300c1
noncomputable def c742tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf33ffcfffcfc0ffc3cf33fcccc330c08033f0cfcf3
noncomputable def c742t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 2) c742tl c742tr
noncomputable def c742S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c742t⟩
theorem c742tl_closed : every (GhostNGram.checkLocal c742M c742S 1) c742tl.values = true := by
  decide +kernel
theorem c742tr_closed : every (GhostNGram.checkLocal c742M c742S 1) c742tr.values = true := by
  decide +kernel
theorem c742t_closed : every (GhostNGram.checkLocal c742M c742S 1) c742t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 2) c742tl c742tr (by decide +kernel) c742tl_closed c742tr_closed
noncomputable def c742 : VerifiedNonhalting4 := ⟨c742M,
  GhostNGram.check_neverHalts c742M c742S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c742t_closed)⟩
noncomputable def c743M : Machine 4 := unpackMachine4 9857571397
noncomputable def c743tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x302fcf4002f0f403d30f4f3d0307ccc00040cc00c00f033303c1
noncomputable def c743tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fcffc3fccf0c3fff3f03cf0ff3cff3333cc33330cfc333cccff3
noncomputable def c743t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 51) c743tl c743tr
noncomputable def c743S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c743t⟩
theorem c743tl_closed : every (GhostNGram.checkLocal c743M c743S 1) c743tl.values = true := by
  decide +kernel
theorem c743tr_closed : every (GhostNGram.checkLocal c743M c743S 1) c743tr.values = true := by
  decide +kernel
theorem c743t_closed : every (GhostNGram.checkLocal c743M c743S 1) c743t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 51) c743tl c743tr (by decide +kernel) c743tl_closed c743tr_closed
noncomputable def c743 : VerifiedNonhalting4 := ⟨c743M,
  GhostNGram.check_neverHalts c743M c743S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c743t_closed)⟩
noncomputable def c744M : Machine 4 := unpackMachine4 9857571437
noncomputable def c744tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3c30f3c3c3cf3cf000c3c30fcc3ff0
noncomputable def c744tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0f40c130f4ffc33f3cfc0ff3ffc
noncomputable def c744tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 252) c744tll c744tlr
noncomputable def c744trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30cc30200ccffdfcf4cfdf3f7ffd
noncomputable def c744trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3ff0ff33fff33ccff33f3cfc0f
noncomputable def c744tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15411) c744trl c744trr
noncomputable def c744t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3901) c744tl c744tr
noncomputable def c744S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c744t⟩
theorem c744tll_closed : every (GhostNGram.checkLocal c744M c744S 1) c744tll.values = true := by
  decide +kernel
theorem c744tlr_closed : every (GhostNGram.checkLocal c744M c744S 1) c744tlr.values = true := by
  decide +kernel
theorem c744tl_closed : every (GhostNGram.checkLocal c744M c744S 1) c744tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 252) c744tll c744tlr (by decide +kernel) c744tll_closed c744tlr_closed
theorem c744trl_closed : every (GhostNGram.checkLocal c744M c744S 1) c744trl.values = true := by
  decide +kernel
theorem c744trr_closed : every (GhostNGram.checkLocal c744M c744S 1) c744trr.values = true := by
  decide +kernel
theorem c744tr_closed : every (GhostNGram.checkLocal c744M c744S 1) c744tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15411) c744trl c744trr (by decide +kernel) c744trl_closed c744trr_closed
theorem c744t_closed : every (GhostNGram.checkLocal c744M c744S 1) c744t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3901) c744tl c744tr (by decide +kernel) c744tl_closed c744tr_closed
noncomputable def c744 : VerifiedNonhalting4 := ⟨c744M,
  GhostNGram.check_neverHalts c744M c744S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c744t_closed)⟩
noncomputable def c745M : Machine 4 := unpackMachine4 9857571457
noncomputable def c745tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3d30f7c3d3cf7cfc00c00fc33f00c1
noncomputable def c745tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc3fcf3f03cf3300ccc33f0cff33
noncomputable def c745t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 770) c745tl c745tr
noncomputable def c745S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c745t⟩
theorem c745tl_closed : every (GhostNGram.checkLocal c745M c745S 1) c745tl.values = true := by
  decide +kernel
theorem c745tr_closed : every (GhostNGram.checkLocal c745M c745S 1) c745tr.values = true := by
  decide +kernel
theorem c745t_closed : every (GhostNGram.checkLocal c745M c745S 1) c745t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 770) c745tl c745tr (by decide +kernel) c745tl_closed c745tr_closed
noncomputable def c745 : VerifiedNonhalting4 := ⟨c745M,
  GhostNGram.check_neverHalts c745M c745S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c745t_closed)⟩
noncomputable def c746M : Machine 4 := unpackMachine4 9857571497
noncomputable def c746tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f3d0c0bc3d00f4c3d3cf7cfc03040fc00c00f033f03c1
noncomputable def c746tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf33ffcff03cf0ffc3fcf3ffccf3330cfc33fcccc0f
noncomputable def c746t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 51) c746tl c746tr
noncomputable def c746S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c746t⟩
theorem c746tl_closed : every (GhostNGram.checkLocal c746M c746S 1) c746tl.values = true := by
  decide +kernel
theorem c746tr_closed : every (GhostNGram.checkLocal c746M c746S 1) c746tr.values = true := by
  decide +kernel
theorem c746t_closed : every (GhostNGram.checkLocal c746M c746S 1) c746t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 51) c746tl c746tr (by decide +kernel) c746tl_closed c746tr_closed
noncomputable def c746 : VerifiedNonhalting4 := ⟨c746M,
  GhostNGram.check_neverHalts c746M c746S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c746t_closed)⟩
noncomputable def c747M : Machine 4 := unpackMachine4 9857571537
noncomputable def c747tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c3d3cf43c1fff00c130f7cfc0ff00fc00c03f033f0ffc
noncomputable def c747tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf33ffcfffcfc0ffc3cf33fcccc330c08033f0cfcf3
noncomputable def c747t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16189) c747tl c747tr
noncomputable def c747S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c747t⟩
theorem c747tl_closed : every (GhostNGram.checkLocal c747M c747S 1) c747tl.values = true := by
  decide +kernel
theorem c747tr_closed : every (GhostNGram.checkLocal c747M c747S 1) c747tr.values = true := by
  decide +kernel
theorem c747t_closed : every (GhostNGram.checkLocal c747M c747S 1) c747t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16189) c747tl c747tr (by decide +kernel) c747tl_closed c747tr_closed
noncomputable def c747 : VerifiedNonhalting4 := ⟨c747M,
  GhostNGram.check_neverHalts c747M c747S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c747t_closed)⟩
noncomputable def c748M : Machine 4 := unpackMachine4 9857571557
noncomputable def c748tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cf7f3d30f40c10f07c3d3ff3cfc0ff00fc00c03f033f3ffc
noncomputable def c748tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf33ffcff03fcf3ffcff0f3cccc33f0cc3023ff7ffd00cff33
noncomputable def c748t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c748tl c748tr
noncomputable def c748S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c748t⟩
theorem c748tl_closed : every (GhostNGram.checkLocal c748M c748S 1) c748tl.values = true := by
  decide +kernel
theorem c748tr_closed : every (GhostNGram.checkLocal c748M c748S 1) c748tr.values = true := by
  decide +kernel
theorem c748t_closed : every (GhostNGram.checkLocal c748M c748S 1) c748t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c748tl c748tr (by decide +kernel) c748tl_closed c748tr_closed
noncomputable def c748 : VerifiedNonhalting4 := ⟨c748M,
  GhostNGram.check_neverHalts c748M c748S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c748t_closed)⟩
noncomputable def c749M : Machine 4 := unpackMachine4 9857571597
noncomputable def c749tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x302fcf40020cf4c3df0f4f3d0307cfc0c040fc00c00f033f03c1
noncomputable def c749tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f3ffcff33ff0f333c3cfffcfcf30fccf3330cfc33fccfc0f
noncomputable def c749t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 51) c749tl c749tr
noncomputable def c749S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c749t⟩
theorem c749tl_closed : every (GhostNGram.checkLocal c749M c749S 1) c749tl.values = true := by
  decide +kernel
theorem c749tr_closed : every (GhostNGram.checkLocal c749M c749S 1) c749tr.values = true := by
  decide +kernel
theorem c749t_closed : every (GhostNGram.checkLocal c749M c749S 1) c749t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 51) c749tl c749tr (by decide +kernel) c749tl_closed c749tr_closed
noncomputable def c749 : VerifiedNonhalting4 := ⟨c749M,
  GhostNGram.check_neverHalts c749M c749S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c749t_closed)⟩
noncomputable def c750M : Machine 4 := unpackMachine4 9857579217
noncomputable def c750tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xff4ffd03f4cfdf3f7c3d3cf43c100c00c130f7f3d
noncomputable def c750tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf33ffcfffcfc0ffc3cf33fcccc330c08033f0cfcf3
noncomputable def c750t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c750tl c750tr
noncomputable def c750S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c750t⟩
theorem c750tl_closed : every (GhostNGram.checkLocal c750M c750S 1) c750tl.values = true := by
  decide +kernel
theorem c750tr_closed : every (GhostNGram.checkLocal c750M c750S 1) c750tr.values = true := by
  decide +kernel
theorem c750t_closed : every (GhostNGram.checkLocal c750M c750S 1) c750t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c750tl c750tr (by decide +kernel) c750tl_closed c750tr_closed
noncomputable def c750 : VerifiedNonhalting4 := ⟨c750M,
  GhostNGram.check_neverHalts c750M c750S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c750t_closed)⟩
noncomputable def c751M : Machine 4 := unpackMachine4 9857595217
noncomputable def c751tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc080333cf7f3d0008c3df0f40c100c030100f433d
noncomputable def c751tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333fccf3c3ff0f033fcf3303ff33f0ccf3303cfc0f
noncomputable def c751t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3123) c751tl c751tr
noncomputable def c751S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c751t⟩
theorem c751tl_closed : every (GhostNGram.checkLocal c751M c751S 1) c751tl.values = true := by
  decide +kernel
theorem c751tr_closed : every (GhostNGram.checkLocal c751M c751S 1) c751tr.values = true := by
  decide +kernel
theorem c751t_closed : every (GhostNGram.checkLocal c751M c751S 1) c751t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3123) c751tl c751tr (by decide +kernel) c751tl_closed c751tr_closed
noncomputable def c751 : VerifiedNonhalting4 := ⟨c751M,
  GhostNGram.check_neverHalts c751M c751S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c751t_closed)⟩
noncomputable def c752M : Machine 4 := unpackMachine4 11156643237
noncomputable def c752tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc08c0e0304cc1f30400c303033000c3030ccc3c0c
noncomputable def c752tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c0ffc3cf33fccfcf300ccc330c38f0efc3bc33
noncomputable def c752t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15374) c752tl c752tr
noncomputable def c752S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c752t⟩
theorem c752tl_closed : every (GhostNGram.checkLocal c752M c752S 1) c752tl.values = true := by
  decide +kernel
theorem c752tr_closed : every (GhostNGram.checkLocal c752M c752S 1) c752tr.values = true := by
  decide +kernel
theorem c752t_closed : every (GhostNGram.checkLocal c752M c752S 1) c752t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15374) c752tl c752tr (by decide +kernel) c752tl_closed c752tr_closed
noncomputable def c752 : VerifiedNonhalting4 := ⟨c752M,
  GhostNGram.check_neverHalts c752M c752S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c752t_closed)⟩
noncomputable def c753M : Machine 4 := unpackMachine4 11156643257
noncomputable def c753tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c020c08002cc040c13008001c004c0c00c000cf030301
noncomputable def c753tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf03ff0ff3cc00f303fc333ccc033303bc0e30cff33
noncomputable def c753t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 14) c753tl c753tr
noncomputable def c753S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c753t⟩
theorem c753tl_closed : every (GhostNGram.checkLocal c753M c753S 1) c753tl.values = true := by
  decide +kernel
theorem c753tr_closed : every (GhostNGram.checkLocal c753M c753S 1) c753tr.values = true := by
  decide +kernel
theorem c753t_closed : every (GhostNGram.checkLocal c753M c753S 1) c753t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 14) c753tl c753tr (by decide +kernel) c753tl_closed c753tr_closed
noncomputable def c753 : VerifiedNonhalting4 := ⟨c753M,
  GhostNGram.check_neverHalts c753M c753S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c753t_closed)⟩
noncomputable def c754M : Machine 4 := unpackMachine4 11156643277
noncomputable def c754tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3302000b0020c0bc0c00c000c30300c1
noncomputable def c754tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f0ffccfcf3f03fc33f03803330ccf33
noncomputable def c754t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c754tl c754tr
noncomputable def c754S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c754t⟩
theorem c754tl_closed : every (GhostNGram.checkLocal c754M c754S 1) c754tl.values = true := by
  decide +kernel
theorem c754tr_closed : every (GhostNGram.checkLocal c754M c754S 1) c754tr.values = true := by
  decide +kernel
theorem c754t_closed : every (GhostNGram.checkLocal c754M c754S 1) c754t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c754tl c754tr (by decide +kernel) c754tl_closed c754tr_closed
noncomputable def c754 : VerifiedNonhalting4 := ⟨c754M,
  GhostNGram.check_neverHalts c754M c754S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c754t_closed)⟩
noncomputable def c755M : Machine 4 := unpackMachine4 11156643297
noncomputable def c755tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f00e0030403023c038f00c000c0300ccc033f00c
noncomputable def c755tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc03c33333c3cff033f00cf30333c0cc0c33
noncomputable def c755t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49203) c755tl c755tr
noncomputable def c755S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 7 3 2 0x3f3f30fc300), c755t⟩
theorem c755tl_closed : every (GhostNGram.checkLocal c755M c755S 2) c755tl.values = true := by
  decide +kernel
theorem c755tr_closed : every (GhostNGram.checkLocal c755M c755S 2) c755tr.values = true := by
  decide +kernel
theorem c755t_closed : every (GhostNGram.checkLocal c755M c755S 2) c755t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49203) c755tl c755tr (by decide +kernel) c755tl_closed c755tr_closed
noncomputable def c755 : VerifiedNonhalting4 := ⟨c755M,
  GhostNGram.check_neverHalts c755M c755S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c755t_closed)⟩
noncomputable def c756M : Machine 4 := unpackMachine4 11156643337
noncomputable def c756t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfc3fcf3f03cf3330cfc33fccfc0e0c08c0ef0300300030c0c0304033
noncomputable def c756S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c756t⟩
theorem c756t_closed : every (GhostNGram.checkLocal c756M c756S 1) c756t.values = true := by
  decide +kernel
noncomputable def c756 : VerifiedNonhalting4 := ⟨c756M,
  GhostNGram.check_neverHalts c756M c756S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c756t_closed)⟩
noncomputable def c757M : Machine 4 := unpackMachine4 11156643377
noncomputable def c757tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0e0008302003bc0c00c000c30300c1
noncomputable def c757tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc3fcf3f03cf3300ccc33f0cff33
noncomputable def c757t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15374) c757tl c757tr
noncomputable def c757S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c757t⟩
theorem c757tl_closed : every (GhostNGram.checkLocal c757M c757S 1) c757tl.values = true := by
  decide +kernel
theorem c757tr_closed : every (GhostNGram.checkLocal c757M c757S 1) c757tr.values = true := by
  decide +kernel
theorem c757t_closed : every (GhostNGram.checkLocal c757M c757S 1) c757t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15374) c757tl c757tr (by decide +kernel) c757tl_closed c757tr_closed
noncomputable def c757 : VerifiedNonhalting4 := ⟨c757M,
  GhostNGram.check_neverHalts c757M c757S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c757t_closed)⟩
noncomputable def c758M : Machine 4 := unpackMachine4 11156643397
noncomputable def c758tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0383020038c0ef0300c100c000c3030002
noncomputable def c758tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f0f003cc0ff03ff3330cfc333ccfcf3
noncomputable def c758t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 51) c758tl c758tr
noncomputable def c758S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c758t⟩
theorem c758tl_closed : every (GhostNGram.checkLocal c758M c758S 1) c758tl.values = true := by
  decide +kernel
theorem c758tr_closed : every (GhostNGram.checkLocal c758M c758S 1) c758tr.values = true := by
  decide +kernel
theorem c758t_closed : every (GhostNGram.checkLocal c758M c758S 1) c758t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 51) c758tl c758tr (by decide +kernel) c758tl_closed c758tr_closed
noncomputable def c758 : VerifiedNonhalting4 := ⟨c758M,
  GhostNGram.check_neverHalts c758M c758S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c758t_closed)⟩
noncomputable def c759M : Machine 4 := unpackMachine4 11156643457
noncomputable def c759tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc08f01fc040c1f0f0c0100c003c30f3c01
noncomputable def c759tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc3ff33f3cfc0f30cfc33303bc0e00ccf33
noncomputable def c759t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 14) c759tl c759tr
noncomputable def c759S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c759t⟩
theorem c759tl_closed : every (GhostNGram.checkLocal c759M c759S 1) c759tl.values = true := by
  decide +kernel
theorem c759tr_closed : every (GhostNGram.checkLocal c759M c759S 1) c759tr.values = true := by
  decide +kernel
theorem c759t_closed : every (GhostNGram.checkLocal c759M c759S 1) c759t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 14) c759tl c759tr (by decide +kernel) c759tl_closed c759tr_closed
noncomputable def c759 : VerifiedNonhalting4 := ⟨c759M,
  GhostNGram.check_neverHalts c759M c759S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c759t_closed)⟩
noncomputable def c760M : Machine 4 := unpackMachine4 11156643477
noncomputable def c760tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfc0800ef0083023c080c10008c3c00c003cf0f0c02
noncomputable def c760tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c0ffc3fcf3003cc0ff0ccf33f03803330cff33
noncomputable def c760t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c760tl c760tr
noncomputable def c760S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c760t⟩
theorem c760tl_closed : every (GhostNGram.checkLocal c760M c760S 1) c760tl.values = true := by
  decide +kernel
theorem c760tr_closed : every (GhostNGram.checkLocal c760M c760S 1) c760tr.values = true := by
  decide +kernel
theorem c760t_closed : every (GhostNGram.checkLocal c760M c760S 1) c760t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c760tl c760tr (by decide +kernel) c760tl_closed c760tr_closed
noncomputable def c760 : VerifiedNonhalting4 := ⟨c760M,
  GhostNGram.check_neverHalts c760M c760S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c760t_closed)⟩
noncomputable def c761M : Machine 4 := unpackMachine4 11156643497
noncomputable def c761t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfc3fcf3f03cf3330cfc33fccfc0e0c08c0ef0f003000f0c3c0304033
noncomputable def c761S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c761t⟩
theorem c761t_closed : every (GhostNGram.checkLocal c761M c761S 1) c761t.values = true := by
  decide +kernel
noncomputable def c761 : VerifiedNonhalting4 := ⟨c761M,
  GhostNGram.check_neverHalts c761M c761S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c761t_closed)⟩
noncomputable def c762M : Machine 4 := unpackMachine4 11156643537
noncomputable def c762tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30203043c13ff3cfc0ff3ffc03f0c3cf0f03f000c00f000f0cfc
noncomputable def c762tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf33ffcff03fcf3ffcff0f3cccc33f0cff0ef038f0e00cff33
noncomputable def c762t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c762tl c762tr
noncomputable def c762S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c762t⟩
theorem c762tl_closed : every (GhostNGram.checkLocal c762M c762S 1) c762tl.values = true := by
  decide +kernel
theorem c762tr_closed : every (GhostNGram.checkLocal c762M c762S 1) c762tr.values = true := by
  decide +kernel
theorem c762t_closed : every (GhostNGram.checkLocal c762M c762S 1) c762t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c762tl c762tr (by decide +kernel) c762tl_closed c762tr_closed
noncomputable def c762 : VerifiedNonhalting4 := ⟨c762M,
  GhostNGram.check_neverHalts c762M c762S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c762t_closed)⟩
noncomputable def c763M : Machine 4 := unpackMachine4 11156643577
noncomputable def c763tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc0ef038302fcf00c1030bc3c0cf003c00c033030f0f3c
noncomputable def c763tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf03ff0ffccccf3f3cfc330ccc033333bcce30ccf33
noncomputable def c763t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 206) c763tl c763tr
noncomputable def c763S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c763t⟩
theorem c763tl_closed : every (GhostNGram.checkLocal c763M c763S 1) c763tl.values = true := by
  decide +kernel
theorem c763tr_closed : every (GhostNGram.checkLocal c763M c763S 1) c763tr.values = true := by
  decide +kernel
theorem c763t_closed : every (GhostNGram.checkLocal c763M c763S 1) c763t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 206) c763tl c763tr (by decide +kernel) c763tl_closed c763tr_closed
noncomputable def c763 : VerifiedNonhalting4 := ⟨c763M,
  GhostNGram.check_neverHalts c763M c763S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c763t_closed)⟩
noncomputable def c764M : Machine 4 := unpackMachine4 11156643597
noncomputable def c764tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f0e00cc30e303bc0e3c380c10c08c3c00c003cf0f000e
noncomputable def c764tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333fccf3c3ff0f033fcf3303ff33f0ccf3303cfc0f
noncomputable def c764t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3123) c764tl c764tr
noncomputable def c764S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c764t⟩
theorem c764tl_closed : every (GhostNGram.checkLocal c764M c764S 1) c764tl.values = true := by
  decide +kernel
theorem c764tr_closed : every (GhostNGram.checkLocal c764M c764S 1) c764tr.values = true := by
  decide +kernel
theorem c764t_closed : every (GhostNGram.checkLocal c764M c764S 1) c764t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3123) c764tl c764tr (by decide +kernel) c764tl_closed c764tr_closed
noncomputable def c764 : VerifiedNonhalting4 := ⟨c764M,
  GhostNGram.check_neverHalts c764M c764S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c764t_closed)⟩
noncomputable def c765M : Machine 4 := unpackMachine4 11172667217
noncomputable def c765tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3ec0c0bc302fc337c0cd3c33403020033400c1c03073030000c03030fc0c300cd
noncomputable def c765tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xfc3cff00ffcccc3333cccccf0f33f0cf0c33f30cff03ef00f8f03e030cffc33
noncomputable def c765t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196670) c765tl c765tr
noncomputable def c765S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 7 3 2 0x3f3f30fcc00), c765t⟩
theorem c765tl_closed : every (GhostNGram.checkLocal c765M c765S 2) c765tl.values = true := by
  decide +kernel
theorem c765tr_closed : every (GhostNGram.checkLocal c765M c765S 2) c765tr.values = true := by
  decide +kernel
theorem c765t_closed : every (GhostNGram.checkLocal c765M c765S 2) c765t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196670) c765tl c765tr (by decide +kernel) c765tl_closed c765tr_closed
noncomputable def c765 : VerifiedNonhalting4 := ⟨c765M,
  GhostNGram.check_neverHalts c765M c765S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c765t_closed)⟩
noncomputable def c766M : Machine 4 := unpackMachine4 11172747217
noncomputable def c766t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c3cff00ffc0f80c330cccff0fd00c0800c1000c3f0303c3f4f03e
noncomputable def c766S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xfcf0c0), c766t⟩
theorem c766t_closed : every (GhostNGram.checkLocal c766M c766S 2) c766t.values = true := by
  decide +kernel
noncomputable def c766 : VerifiedNonhalting4 := ⟨c766M,
  GhostNGram.check_neverHalts c766M c766S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c766t_closed)⟩
noncomputable def c767M : Machine 4 := unpackMachine4 11188643237
noncomputable def c767tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x300f0c33c00f30c3cc000f0c30c00330000c30030030c30330
noncomputable def c767tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xcf0cf3c33cc0c30c33c30cf00300c0cc3fc0000c30030cc0c
noncomputable def c767tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197616) c767tlll c767tllr
noncomputable def c767tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xcc13330400c130307c0c10f330fccc0c330f0ccfc333fccc
noncomputable def c767tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfcc0803020cc08f30233f07cfc100f04c3c1f0f040002
noncomputable def c767tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 249025) c767tlrl c767tlrr
noncomputable def c767tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 204) c767tll c767tlr
noncomputable def c767trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf33efccfbf03e3f0fbfc3e000f8303e0fc08ff02ffc08f03e
noncomputable def c767trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33333cccc3c333f0cffc333c0cff033ffcf800330c0cc0c33
noncomputable def c767trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65342) c767trll c767trlr
noncomputable def c767trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xfff3fffcffcf33cfcff3f33c3cff0f30fcccff33ffcccfcf3
noncomputable def c767trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfff3ff0cfff33ff3cfff03ff30f0303c3c0f3f03fff0f
noncomputable def c767trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258063) c767trrl c767trrr
noncomputable def c767tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258867) c767trl c767trr
noncomputable def c767t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3842) c767tl c767tr
noncomputable def c767S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 6 3 2 0xfcf0fc300), c767t⟩
theorem c767tlll_closed : every (GhostNGram.checkLocal c767M c767S 2) c767tlll.values = true := by
  decide +kernel
theorem c767tllr_closed : every (GhostNGram.checkLocal c767M c767S 2) c767tllr.values = true := by
  decide +kernel
theorem c767tll_closed : every (GhostNGram.checkLocal c767M c767S 2) c767tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197616) c767tlll c767tllr (by decide +kernel) c767tlll_closed c767tllr_closed
theorem c767tlrl_closed : every (GhostNGram.checkLocal c767M c767S 2) c767tlrl.values = true := by
  decide +kernel
theorem c767tlrr_closed : every (GhostNGram.checkLocal c767M c767S 2) c767tlrr.values = true := by
  decide +kernel
theorem c767tlr_closed : every (GhostNGram.checkLocal c767M c767S 2) c767tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 249025) c767tlrl c767tlrr (by decide +kernel) c767tlrl_closed c767tlrr_closed
theorem c767tl_closed : every (GhostNGram.checkLocal c767M c767S 2) c767tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 204) c767tll c767tlr (by decide +kernel) c767tll_closed c767tlr_closed
theorem c767trll_closed : every (GhostNGram.checkLocal c767M c767S 2) c767trll.values = true := by
  decide +kernel
theorem c767trlr_closed : every (GhostNGram.checkLocal c767M c767S 2) c767trlr.values = true := by
  decide +kernel
theorem c767trl_closed : every (GhostNGram.checkLocal c767M c767S 2) c767trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65342) c767trll c767trlr (by decide +kernel) c767trll_closed c767trlr_closed
theorem c767trrl_closed : every (GhostNGram.checkLocal c767M c767S 2) c767trrl.values = true := by
  decide +kernel
theorem c767trrr_closed : every (GhostNGram.checkLocal c767M c767S 2) c767trrr.values = true := by
  decide +kernel
theorem c767trr_closed : every (GhostNGram.checkLocal c767M c767S 2) c767trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258063) c767trrl c767trrr (by decide +kernel) c767trrl_closed c767trrr_closed
theorem c767tr_closed : every (GhostNGram.checkLocal c767M c767S 2) c767tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258867) c767trl c767trr (by decide +kernel) c767trl_closed c767trr_closed
theorem c767t_closed : every (GhostNGram.checkLocal c767M c767S 2) c767t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3842) c767tl c767tr (by decide +kernel) c767tl_closed c767tr_closed
noncomputable def c767 : VerifiedNonhalting4 := ⟨c767M,
  GhostNGram.check_neverHalts c767M c767S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c767t_closed)⟩
noncomputable def c768M : Machine 4 := unpackMachine4 11188643297
noncomputable def c768tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcfbc3e3cf803ef00830230f800203043c1333003003c00ccf330c02
noncomputable def c768tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fcffc3fccf0c3cc0ff03f30f003fcf3ffccf3330cfc33fccf00f
noncomputable def c768t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 51) c768tl c768tr
noncomputable def c768S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c768t⟩
theorem c768tl_closed : every (GhostNGram.checkLocal c768M c768S 1) c768tl.values = true := by
  decide +kernel
theorem c768tr_closed : every (GhostNGram.checkLocal c768M c768S 1) c768tr.values = true := by
  decide +kernel
theorem c768t_closed : every (GhostNGram.checkLocal c768M c768S 1) c768t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 51) c768tl c768tr (by decide +kernel) c768tl_closed c768tr_closed
noncomputable def c768 : VerifiedNonhalting4 := ⟨c768M,
  GhostNGram.check_neverHalts c768M c768S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c768t_closed)⟩
noncomputable def c769M : Machine 4 := unpackMachine4 11188643337
noncomputable def c769tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcccf330f0cfc300cc3033c0c00c0330003030c
noncomputable def c769tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c0ffc3cf33fccfcf300ccc330c08c3ef0fbc33
noncomputable def c769t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c769tl c769tr
noncomputable def c769S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c769t⟩
theorem c769tl_closed : every (GhostNGram.checkLocal c769M c769S 1) c769tl.values = true := by
  decide +kernel
theorem c769tr_closed : every (GhostNGram.checkLocal c769M c769S 1) c769tr.values = true := by
  decide +kernel
theorem c769t_closed : every (GhostNGram.checkLocal c769M c769S 1) c769t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c769tl c769tr (by decide +kernel) c769tl_closed c769tr_closed
noncomputable def c769 : VerifiedNonhalting4 := ⟨c769M,
  GhostNGram.check_neverHalts c769M c769S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c769t_closed)⟩
noncomputable def c770M : Machine 4 := unpackMachine4 11188643377
noncomputable def c770tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcf8f3e0c08c3ef0fbccc03040cc00c00f033303c1
noncomputable def c770tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ccfff3fff3f03ff0f3ccff3300ccc33f0cfcf3
noncomputable def c770t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16190) c770tl c770tr
noncomputable def c770S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c770t⟩
theorem c770tl_closed : every (GhostNGram.checkLocal c770M c770S 1) c770tl.values = true := by
  decide +kernel
theorem c770tr_closed : every (GhostNGram.checkLocal c770M c770S 1) c770tr.values = true := by
  decide +kernel
theorem c770t_closed : every (GhostNGram.checkLocal c770M c770S 1) c770t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16190) c770tl c770tr (by decide +kernel) c770tl_closed c770tr_closed
noncomputable def c770 : VerifiedNonhalting4 := ⟨c770M,
  GhostNGram.check_neverHalts c770M c770S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c770t_closed)⟩
noncomputable def c771M : Machine 4 := unpackMachine4 11188643397
noncomputable def c771tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x333cfbf3e30f830200fbc3e0f07ccc03040cc00c00f03330002
noncomputable def c771tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf33ffcf3c3fc0f0c3ff0f3fcccf3f3ccf33f0cc333fccfff3
noncomputable def c771t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3123) c771tl c771tr
noncomputable def c771S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c771t⟩
theorem c771tl_closed : every (GhostNGram.checkLocal c771M c771S 1) c771tl.values = true := by
  decide +kernel
theorem c771tr_closed : every (GhostNGram.checkLocal c771M c771S 1) c771tr.values = true := by
  decide +kernel
theorem c771t_closed : every (GhostNGram.checkLocal c771M c771S 1) c771t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3123) c771tl c771tr (by decide +kernel) c771tl_closed c771tr_closed
noncomputable def c771 : VerifiedNonhalting4 := ⟨c771M,
  GhostNGram.check_neverHalts c771M c771S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c771t_closed)⟩
noncomputable def c772M : Machine 4 := unpackMachine4 11188643477
noncomputable def c772tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3e0c08c3ef0fbcfc00c00fc33f00c1
noncomputable def c772tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc3fcf3f03cf3300ccc33f0cff33
noncomputable def c772t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16190) c772tl c772tr
noncomputable def c772S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c772t⟩
theorem c772tl_closed : every (GhostNGram.checkLocal c772M c772S 1) c772tl.values = true := by
  decide +kernel
theorem c772tr_closed : every (GhostNGram.checkLocal c772M c772S 1) c772tr.values = true := by
  decide +kernel
theorem c772t_closed : every (GhostNGram.checkLocal c772M c772S 1) c772t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16190) c772tl c772tr (by decide +kernel) c772tl_closed c772tr_closed
noncomputable def c772 : VerifiedNonhalting4 := ⟨c772M,
  GhostNGram.check_neverHalts c772M c772S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c772t_closed)⟩
noncomputable def c773M : Machine 4 := unpackMachine4 11188643497
noncomputable def c773tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf3efcf8c3e0c0803ef0fbcfc03040fc00c00f033f03c1
noncomputable def c773tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf33ffcff03cf0ffc3fcf3ffccf3330cfc33fcccc0f
noncomputable def c773t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 51) c773tl c773tr
noncomputable def c773S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c773t⟩
theorem c773tl_closed : every (GhostNGram.checkLocal c773M c773S 1) c773tl.values = true := by
  decide +kernel
theorem c773tr_closed : every (GhostNGram.checkLocal c773M c773S 1) c773tr.values = true := by
  decide +kernel
theorem c773t_closed : every (GhostNGram.checkLocal c773M c773S 1) c773t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 51) c773tl c773tr (by decide +kernel) c773tl_closed c773tr_closed
noncomputable def c773 : VerifiedNonhalting4 := ⟨c773M,
  GhostNGram.check_neverHalts c773M c773S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c773t_closed)⟩
noncomputable def c774M : Machine 4 := unpackMachine4 11188643537
noncomputable def c774tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3ef0f83c1fff00c10c0bcfc0ff00fc00c03f033f0ffc
noncomputable def c774tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf33ffcfffcfc0ffc3cf33fcccc33fcf8033f0cfcf3
noncomputable def c774t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3902) c774tl c774tr
noncomputable def c774S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c774t⟩
theorem c774tl_closed : every (GhostNGram.checkLocal c774M c774S 1) c774tl.values = true := by
  decide +kernel
theorem c774tr_closed : every (GhostNGram.checkLocal c774M c774S 1) c774tr.values = true := by
  decide +kernel
theorem c774t_closed : every (GhostNGram.checkLocal c774M c774S 1) c774t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3902) c774tl c774tr (by decide +kernel) c774tl_closed c774tr_closed
noncomputable def c774 : VerifiedNonhalting4 := ⟨c774M,
  GhostNGram.check_neverHalts c774M c774S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c774t_closed)⟩
noncomputable def c775M : Machine 4 := unpackMachine4 11188643577
noncomputable def c775tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcfbc3e3cf83c20f0430230fbffc0ff0ffc33f00300fc00fcf3f00c1
noncomputable def c775tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff3ff0ff33fff3f3ccff3f03ff330cccf3330ccffefff8033f0cccf3
noncomputable def c775t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1022) c775tl c775tr
noncomputable def c775S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c775t⟩
theorem c775tl_closed : every (GhostNGram.checkLocal c775M c775S 1) c775tl.values = true := by
  decide +kernel
theorem c775tr_closed : every (GhostNGram.checkLocal c775M c775S 1) c775tr.values = true := by
  decide +kernel
theorem c775t_closed : every (GhostNGram.checkLocal c775M c775S 1) c775t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1022) c775tl c775tr (by decide +kernel) c775tl_closed c775tr_closed
noncomputable def c775 : VerifiedNonhalting4 := ⟨c775M,
  GhostNGram.check_neverHalts c775M c775S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c775t_closed)⟩
noncomputable def c776M : Machine 4 := unpackMachine4 11188643597
noncomputable def c776tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfcf80330cf8c3ef0f8f3e0f07cfc03040fc00c00f033f0302
noncomputable def c776tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfcfff3fccffc3cccf0f3c3f3ffcff33f0ccf33f3cfc0f
noncomputable def c776t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3123) c776tl c776tr
noncomputable def c776S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c776t⟩
theorem c776tl_closed : every (GhostNGram.checkLocal c776M c776S 1) c776tl.values = true := by
  decide +kernel
theorem c776tr_closed : every (GhostNGram.checkLocal c776M c776S 1) c776tr.values = true := by
  decide +kernel
theorem c776t_closed : every (GhostNGram.checkLocal c776M c776S 1) c776t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3123) c776tl c776tr (by decide +kernel) c776tl_closed c776tr_closed
noncomputable def c776 : VerifiedNonhalting4 := ⟨c776M,
  GhostNGram.check_neverHalts c776M c776S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c776t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part134
