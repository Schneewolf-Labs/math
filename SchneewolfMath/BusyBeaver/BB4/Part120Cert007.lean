import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part120
noncomputable def c713M : Machine 4 := unpackMachine4 17263361577
noncomputable def c713tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c3e03f83f230cbc3200fbcfc03040fc00c03f033f03c1
noncomputable def c713tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fffffff0fccfff3ffc0300ffffe0ff8ffe300cc3f
noncomputable def c713t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15614) c713tl c713tr
noncomputable def c713S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c713t⟩
theorem c713tl_closed : every (GhostNGram.checkLocal c713M c713S 1) c713tl.values = true := by
  decide +kernel
theorem c713tr_closed : every (GhostNGram.checkLocal c713M c713S 1) c713tr.values = true := by
  decide +kernel
theorem c713t_closed : every (GhostNGram.checkLocal c713M c713S 1) c713t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15614) c713tl c713tr (by decide +kernel) c713tl_closed c713tr_closed
noncomputable def c713 : VerifiedNonhalting4 := ⟨c713M,
  GhostNGram.check_neverHalts c713M c713S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c713t_closed)⟩
noncomputable def c714M : Machine 4 := unpackMachine4 17263569217
noncomputable def c714tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c8c323cc80cd00c033003043cd
noncomputable def c714tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfcfc300fcf0300f833e300ccc3
noncomputable def c714t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c714tl c714tr
noncomputable def c714S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c714t⟩
theorem c714tl_closed : every (GhostNGram.checkLocal c714M c714S 1) c714tl.values = true := by
  decide +kernel
theorem c714tr_closed : every (GhostNGram.checkLocal c714M c714S 1) c714tr.values = true := by
  decide +kernel
theorem c714t_closed : every (GhostNGram.checkLocal c714M c714S 1) c714t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c714tl c714tr (by decide +kernel) c714tl_closed c714tr_closed
noncomputable def c714 : VerifiedNonhalting4 := ⟨c714M,
  GhostNGram.check_neverHalts c714M c714S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c714t_closed)⟩
noncomputable def c715M : Machine 4 := unpackMachine4 21100809257
noncomputable def c715t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f30fc03e03f8c0303043c100c00f0033000d
noncomputable def c715S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c715t⟩
theorem c715t_closed : every (GhostNGram.checkLocal c715M c715S 1) c715t.values = true := by
  decide +kernel
noncomputable def c715 : VerifiedNonhalting4 := ⟨c715M,
  GhostNGram.check_neverHalts c715M c715S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c715t_closed)⟩
noncomputable def c716M : Machine 4 := unpackMachine4 21102881357
noncomputable def c716t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfcc3f300cc3e03fbc0303c80c10f040cc00c00f00c0403e
noncomputable def c716S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c716t⟩
theorem c716t_closed : every (GhostNGram.checkLocal c716M c716S 1) c716t.values = true := by
  decide +kernel
noncomputable def c716 : VerifiedNonhalting4 := ⟨c716M,
  GhostNGram.check_neverHalts c716M c716S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c716t_closed)⟩
noncomputable def c717M : Machine 4 := unpackMachine4 21101121377
noncomputable def c717t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f30fc03e03f8c0303043c100c00f00330302
noncomputable def c717S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c717t⟩
theorem c717t_closed : every (GhostNGram.checkLocal c717M c717S 1) c717t.values = true := by
  decide +kernel
noncomputable def c717 : VerifiedNonhalting4 := ⟨c717M,
  GhostNGram.check_neverHalts c717M c717S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c717t_closed)⟩
noncomputable def c718M : Machine 4 := unpackMachine4 21102881377
noncomputable def c718tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33e3cf803e0cc8cf2f0fbccc03040cc00c00f033303c1
noncomputable def c718tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf3ffcffc3f00fcc3f0cfff03330fc0303f8c033c0fcc3
noncomputable def c718t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16190) c718tl c718tr
noncomputable def c718S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c718t⟩
theorem c718tl_closed : every (GhostNGram.checkLocal c718M c718S 1) c718tl.values = true := by
  decide +kernel
theorem c718tr_closed : every (GhostNGram.checkLocal c718M c718S 1) c718tr.values = true := by
  decide +kernel
theorem c718t_closed : every (GhostNGram.checkLocal c718M c718S 1) c718t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16190) c718tl c718tr (by decide +kernel) c718tl_closed c718tr_closed
noncomputable def c718 : VerifiedNonhalting4 := ⟨c718M,
  GhostNGram.check_neverHalts c718M c718S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c718t_closed)⟩
noncomputable def c719M : Machine 4 := unpackMachine4 21100865437
noncomputable def c719tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcf0c3cf0f0f3c03c3cf000c3c30fcc3ff0
noncomputable def c719tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccd03043c13334ffc33f3cfc0ff3ffc
noncomputable def c719tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 252) c719tll c719tlr
noncomputable def c719trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x330c3fe300cf033cfbf3eff3403e0cf80fe
noncomputable def c719trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfff3cfff3f33fcc3f3f0ffc300fc33f
noncomputable def c719tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15555) c719trl c719trr
noncomputable def c719t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c719tl c719tr
noncomputable def c719S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c719t⟩
theorem c719tll_closed : every (GhostNGram.checkLocal c719M c719S 1) c719tll.values = true := by
  decide +kernel
theorem c719tlr_closed : every (GhostNGram.checkLocal c719M c719S 1) c719tlr.values = true := by
  decide +kernel
theorem c719tl_closed : every (GhostNGram.checkLocal c719M c719S 1) c719tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 252) c719tll c719tlr (by decide +kernel) c719tll_closed c719tlr_closed
theorem c719trl_closed : every (GhostNGram.checkLocal c719M c719S 1) c719trl.values = true := by
  decide +kernel
theorem c719trr_closed : every (GhostNGram.checkLocal c719M c719S 1) c719trr.values = true := by
  decide +kernel
theorem c719tr_closed : every (GhostNGram.checkLocal c719M c719S 1) c719tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15555) c719trl c719trr (by decide +kernel) c719trl_closed c719trr_closed
theorem c719t_closed : every (GhostNGram.checkLocal c719M c719S 1) c719t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c719tl c719tr (by decide +kernel) c719tl_closed c719tr_closed
noncomputable def c719 : VerifiedNonhalting4 := ⟨c719M,
  GhostNGram.check_neverHalts c719M c719S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c719t_closed)⟩
noncomputable def c720M : Machine 4 := unpackMachine4 21100945437
noncomputable def c720tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfff00c1f3f03fc3ff3c3c03f00f000c3c3030f0cfc
noncomputable def c720tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ffcff300c03f30fc3fe3ff803e33f7cfd03fbffe
noncomputable def c720t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c720tl c720tr
noncomputable def c720S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c720t⟩
theorem c720tl_closed : every (GhostNGram.checkLocal c720M c720S 1) c720tl.values = true := by
  decide +kernel
theorem c720tr_closed : every (GhostNGram.checkLocal c720M c720S 1) c720tr.values = true := by
  decide +kernel
theorem c720t_closed : every (GhostNGram.checkLocal c720M c720S 1) c720t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c720tl c720tr (by decide +kernel) c720tl_closed c720tr_closed
noncomputable def c720 : VerifiedNonhalting4 := ⟨c720M,
  GhostNGram.check_neverHalts c720M c720S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c720t_closed)⟩
noncomputable def c721M : Machine 4 := unpackMachine4 21100809457
noncomputable def c721tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf073c103070c13304cf003f00f000c3030c3c30fc
noncomputable def c721tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x303f30ff0fe300c03f00fb03e30343cdcf340fe
noncomputable def c721t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c721tl c721tr
noncomputable def c721S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c721t⟩
theorem c721tl_closed : every (GhostNGram.checkLocal c721M c721S 1) c721tl.values = true := by
  decide +kernel
theorem c721tr_closed : every (GhostNGram.checkLocal c721M c721S 1) c721tr.values = true := by
  decide +kernel
theorem c721t_closed : every (GhostNGram.checkLocal c721M c721S 1) c721t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c721tl c721tr (by decide +kernel) c721tl_closed c721tr_closed
noncomputable def c721 : VerifiedNonhalting4 := ⟨c721M,
  GhostNGram.check_neverHalts c721M c721S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c721t_closed)⟩
noncomputable def c722M : Machine 4 := unpackMachine4 21100801477
noncomputable def c722t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfcc3f03f8c03f00c3c100f80fc00c00f00304c3e
noncomputable def c722S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c722t⟩
theorem c722t_closed : every (GhostNGram.checkLocal c722M c722S 1) c722t.values = true := by
  decide +kernel
noncomputable def c722 : VerifiedNonhalting4 := ⟨c722M,
  GhostNGram.check_neverHalts c722M c722S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c722t_closed)⟩
noncomputable def c723M : Machine 4 := unpackMachine4 21102881577
noncomputable def c723tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3e03f80c10f043f233f03fc00c00f003f0ffc
noncomputable def c723tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffccfff3fcfff00fcc3f0ff8ffe300fc3f
noncomputable def c723t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c723tl c723tr
noncomputable def c723S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c723t⟩
theorem c723tl_closed : every (GhostNGram.checkLocal c723M c723S 1) c723tl.values = true := by
  decide +kernel
theorem c723tr_closed : every (GhostNGram.checkLocal c723M c723S 1) c723tr.values = true := by
  decide +kernel
theorem c723t_closed : every (GhostNGram.checkLocal c723M c723S 1) c723t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c723tl c723tr (by decide +kernel) c723tl_closed c723tr_closed
noncomputable def c723 : VerifiedNonhalting4 := ⟨c723M,
  GhostNGram.check_neverHalts c723M c723S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c723t_closed)⟩
noncomputable def c724M : Machine 4 := unpackMachine4 751369457
noncomputable def c724tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30c103f0c010304cf000c3030f0c303c
noncomputable def c724tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30cc03ec0fb3cd3034ccd0f37032
noncomputable def c724t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3265) c724tl c724tr
noncomputable def c724S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c724t⟩
theorem c724tl_closed : every (GhostNGram.checkLocal c724M c724S 1) c724tl.values = true := by
  decide +kernel
theorem c724tr_closed : every (GhostNGram.checkLocal c724M c724S 1) c724tr.values = true := by
  decide +kernel
theorem c724t_closed : every (GhostNGram.checkLocal c724M c724S 1) c724t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3265) c724tl c724tr (by decide +kernel) c724tl_closed c724tr_closed
noncomputable def c724 : VerifiedNonhalting4 := ⟨c724M,
  GhostNGram.check_neverHalts c724M c724S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c724t_closed)⟩
noncomputable def c725M : Machine 4 := unpackMachine4 3308809537
noncomputable def c725tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x303040fc1003f000c1c030403f0c0fc0f030000c300300c3c0c03c
noncomputable def c725tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30330c33f003e00ffb03fe00f3703cd33f04c00d0c334003e
noncomputable def c725t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 200641) c725tl c725tr
noncomputable def c725S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xccc00), c725t⟩
theorem c725tl_closed : every (GhostNGram.checkLocal c725M c725S 2) c725tl.values = true := by
  decide +kernel
theorem c725tr_closed : every (GhostNGram.checkLocal c725M c725S 2) c725tr.values = true := by
  decide +kernel
theorem c725t_closed : every (GhostNGram.checkLocal c725M c725S 2) c725t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 200641) c725tl c725tr (by decide +kernel) c725tl_closed c725tr_closed
noncomputable def c725 : VerifiedNonhalting4 := ⟨c725M,
  GhostNGram.check_neverHalts c725M c725S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c725t_closed)⟩
noncomputable def c726M : Machine 4 := unpackMachine4 4588809537
noncomputable def c726tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3f043fc1003f300fc0030403f030fc030f0000c0f030cc3c0c03c
noncomputable def c726tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc33f30cf30ff83033cc0cc003e300f803cd0c33730cd30f3403fe
noncomputable def c726t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212929) c726tl c726tr
noncomputable def c726S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xcc3300), c726t⟩
theorem c726tl_closed : every (GhostNGram.checkLocal c726M c726S 2) c726tl.values = true := by
  decide +kernel
theorem c726tr_closed : every (GhostNGram.checkLocal c726M c726S 2) c726tr.values = true := by
  decide +kernel
theorem c726t_closed : every (GhostNGram.checkLocal c726M c726S 2) c726t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212929) c726tl c726tr (by decide +kernel) c726tl_closed c726tr_closed
noncomputable def c726 : VerifiedNonhalting4 := ⟨c726M,
  GhostNGram.check_neverHalts c726M c726S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c726t_closed)⟩
noncomputable def c727M : Machine 4 := unpackMachine4 16108809537
noncomputable def c727tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf0c103f0700fc300f000fc0030730f000fc0f030000c3c0300c3c3c3f0
noncomputable def c727tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x30ffcc3fc303300ffbc3fecc0cfc3cd000fb30cd3c03430cd00f37c03e
noncomputable def c727t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65473) c727tl c727tr
noncomputable def c727S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 5 3 2 0xfcc3f00), c727t⟩
theorem c727tl_closed : every (GhostNGram.checkLocal c727M c727S 2) c727tl.values = true := by
  decide +kernel
theorem c727tr_closed : every (GhostNGram.checkLocal c727M c727S 2) c727tr.values = true := by
  decide +kernel
theorem c727t_closed : every (GhostNGram.checkLocal c727M c727S 2) c727t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65473) c727tl c727tr (by decide +kernel) c727tl_closed c727tr_closed
noncomputable def c727 : VerifiedNonhalting4 := ⟨c727M,
  GhostNGram.check_neverHalts c727M c727S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c727t_closed)⟩
noncomputable def c728M : Machine 4 := unpackMachine4 17388809537
noncomputable def c728tlll : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 10 0x9d8009bd7274402573800426f7520448026f5c2ce000243113800090c0000000c00b1c0003004470000c0042c025738
noncomputable def c728tllr : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 9 0xcb71ae16852dbeb85a22b6fae1689e5c6b85a2796fae168b6726f7d8259ebc5f60b67af17d80cb6fae168
noncomputable def c728tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 161541250912) c728tlll c728tllr
noncomputable def c728tlrl : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 9 0x22a2faf1849d8bebc610ca2faf184528bebc61256abc6b7c8adc6b85a25689beb7cb5a26fadf2d6abc6b7c
noncomputable def c728tlrr : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 9 0x42c00ce1d022af1768000000c401000bdd3044032bc5da0328c6bc6114a31af1848a8c6bc610052bc5da0
noncomputable def c728tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 169166434692) c728tlrl c728tlrr
noncomputable def c728tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 88971338088) c728tll c728tlr
noncomputable def c728trll : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 9 0x2796f7da9d000c5d8a2659eb85895b67ae16256d9c95d84500425748b40031754319672576114003176251
noncomputable def c728trlr : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 9 0x8ab868b58adc5f6a74032b868b5014ae1a2d4cb717da9d52dbdf6a762b6f7da9d9e5c5f6a754b717da9d
noncomputable def c728trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 54609304221) c728trll c728trlr
noncomputable def c728trrl : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 9 0x2d9ebc65ae96726f96bad9c9be5ae967af196b8052bc6d76967000449ad9c00112600c26fb5d808abc6d76
noncomputable def c728trrr : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 9 0x22b71ae7c78adbeb9f1e7971ae7c752dc6b9f1e796fae7c79d10001c0e7940267bf32d0099efd4b6fae7c7
noncomputable def c728trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 17918068483) c728trrl c728trrr
noncomputable def c728tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 268438286) c728trl c728trr
noncomputable def c728t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 168644627997) c728tl c728tr
noncomputable def c728S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 2 6 0xaf126fc6bbeb009000), (unpackWindows 13 2 6 0x8ad52d32db679679e50220149d100c10b004000), c728t⟩
theorem c728tlll_closed : every (GhostNGram.checkLocal c728M c728S 1) c728tlll.values = true := by
  decide +kernel
theorem c728tllr_closed : every (GhostNGram.checkLocal c728M c728S 1) c728tllr.values = true := by
  decide +kernel
theorem c728tll_closed : every (GhostNGram.checkLocal c728M c728S 1) c728tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 161541250912) c728tlll c728tllr (by decide +kernel) c728tlll_closed c728tllr_closed
theorem c728tlrl_closed : every (GhostNGram.checkLocal c728M c728S 1) c728tlrl.values = true := by
  decide +kernel
theorem c728tlrr_closed : every (GhostNGram.checkLocal c728M c728S 1) c728tlrr.values = true := by
  decide +kernel
theorem c728tlr_closed : every (GhostNGram.checkLocal c728M c728S 1) c728tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 169166434692) c728tlrl c728tlrr (by decide +kernel) c728tlrl_closed c728tlrr_closed
theorem c728tl_closed : every (GhostNGram.checkLocal c728M c728S 1) c728tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 88971338088) c728tll c728tlr (by decide +kernel) c728tll_closed c728tlr_closed
theorem c728trll_closed : every (GhostNGram.checkLocal c728M c728S 1) c728trll.values = true := by
  decide +kernel
theorem c728trlr_closed : every (GhostNGram.checkLocal c728M c728S 1) c728trlr.values = true := by
  decide +kernel
theorem c728trl_closed : every (GhostNGram.checkLocal c728M c728S 1) c728trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 54609304221) c728trll c728trlr (by decide +kernel) c728trll_closed c728trlr_closed
theorem c728trrl_closed : every (GhostNGram.checkLocal c728M c728S 1) c728trrl.values = true := by
  decide +kernel
theorem c728trrr_closed : every (GhostNGram.checkLocal c728M c728S 1) c728trrr.values = true := by
  decide +kernel
theorem c728trr_closed : every (GhostNGram.checkLocal c728M c728S 1) c728trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 17918068483) c728trrl c728trrr (by decide +kernel) c728trrl_closed c728trrr_closed
theorem c728tr_closed : every (GhostNGram.checkLocal c728M c728S 1) c728tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 268438286) c728trl c728trr (by decide +kernel) c728trl_closed c728trr_closed
theorem c728t_closed : every (GhostNGram.checkLocal c728M c728S 1) c728t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 168644627997) c728tl c728tr (by decide +kernel) c728tl_closed c728tr_closed
noncomputable def c728 : VerifiedNonhalting4 := ⟨c728M,
  GhostNGram.check_neverHalts c728M c728S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c728t_closed)⟩
noncomputable def c729M : Machine 4 := unpackMachine4 9708809597
noncomputable def c729t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x333ccf3303c0fe333403e30cc00d03043c1c0f0030f0c00f0f0f030d
noncomputable def c729S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c729t⟩
theorem c729t_closed : every (GhostNGram.checkLocal c729M c729S 1) c729t.values = true := by
  decide +kernel
noncomputable def c729 : VerifiedNonhalting4 := ⟨c729M,
  GhostNGram.check_neverHalts c729M c729S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c729t_closed)⟩
noncomputable def c730M : Machine 4 := unpackMachine4 10988809597
noncomputable def c730t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf3333c03e0cf8c33f0f00c100c3c30c0f0ccd
noncomputable def c730S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c730t⟩
theorem c730t_closed : every (GhostNGram.checkLocal c730M c730S 1) c730t.values = true := by
  decide +kernel
noncomputable def c730 : VerifiedNonhalting4 := ⟨c730M,
  GhostNGram.check_neverHalts c730M c730S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c730t_closed)⟩
noncomputable def c731M : Machine 4 := unpackMachine4 23788809597
noncomputable def c731t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf333fc03e0ff8c33f0f00c100c3c30c0f0ccd
noncomputable def c731S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c731t⟩
theorem c731t_closed : every (GhostNGram.checkLocal c731M c731S 1) c731t.values = true := by
  decide +kernel
noncomputable def c731 : VerifiedNonhalting4 := ⟨c731M,
  GhostNGram.check_neverHalts c731M c731S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c731t_closed)⟩
noncomputable def c732M : Machine 4 := unpackMachine4 2031377217
noncomputable def c732tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf040c1c304cc103c30f000c3030f0c0001
noncomputable def c732tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303c0fec3f8c3300c803e3f0700d333703e
noncomputable def c732t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13249) c732tl c732tr
noncomputable def c732S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c732t⟩
theorem c732tl_closed : every (GhostNGram.checkLocal c732M c732S 1) c732tl.values = true := by
  decide +kernel
theorem c732tr_closed : every (GhostNGram.checkLocal c732M c732S 1) c732tr.values = true := by
  decide +kernel
theorem c732t_closed : every (GhostNGram.checkLocal c732M c732S 1) c732t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13249) c732tl c732tr (by decide +kernel) c732tl_closed c732tr_closed
noncomputable def c732 : VerifiedNonhalting4 := ⟨c732M,
  GhostNGram.check_neverHalts c732M c732S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c732t_closed)⟩
noncomputable def c733M : Machine 4 := unpackMachine4 3311377217
noncomputable def c733tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c1c0040c1c3070f000c3c3003c0001
noncomputable def c733tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0f03fb0fe30cc0323f0700d333403e
noncomputable def c733t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13249) c733tl c733tr
noncomputable def c733S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c733t⟩
theorem c733tl_closed : every (GhostNGram.checkLocal c733M c733S 1) c733tl.values = true := by
  decide +kernel
theorem c733tr_closed : every (GhostNGram.checkLocal c733M c733S 1) c733tr.values = true := by
  decide +kernel
theorem c733t_closed : every (GhostNGram.checkLocal c733M c733S 1) c733t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13249) c733tl c733tr (by decide +kernel) c733tl_closed c733tr_closed
noncomputable def c733 : VerifiedNonhalting4 := ⟨c733M,
  GhostNGram.check_neverHalts c733M c733S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c733t_closed)⟩
noncomputable def c734M : Machine 4 := unpackMachine4 4591377217
noncomputable def c734tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f0400dc3043c1cf04cf000040f000c3c30c3c00c1
noncomputable def c734tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc33303c03e03fb0fecf340320334ccd0f37032
noncomputable def c734t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12301) c734tl c734tr
noncomputable def c734S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c734t⟩
theorem c734tl_closed : every (GhostNGram.checkLocal c734M c734S 1) c734tl.values = true := by
  decide +kernel
theorem c734tr_closed : every (GhostNGram.checkLocal c734M c734S 1) c734tr.values = true := by
  decide +kernel
theorem c734t_closed : every (GhostNGram.checkLocal c734M c734S 1) c734t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12301) c734tl c734tr (by decide +kernel) c734tl_closed c734tr_closed
noncomputable def c734 : VerifiedNonhalting4 := ⟨c734M,
  GhostNGram.check_neverHalts c734M c734S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c734t_closed)⟩
noncomputable def c735M : Machine 4 := unpackMachine4 5871377217
noncomputable def c735tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33c13f040c1c3043c103c30f000c0c30f0c0001
noncomputable def c735tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc33303c0fec3fb0333334032c0340cdc33403e
noncomputable def c735t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13) c735tl c735tr
noncomputable def c735S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c735t⟩
theorem c735tl_closed : every (GhostNGram.checkLocal c735M c735S 1) c735tl.values = true := by
  decide +kernel
theorem c735tr_closed : every (GhostNGram.checkLocal c735M c735S 1) c735tr.values = true := by
  decide +kernel
theorem c735t_closed : every (GhostNGram.checkLocal c735M c735S 1) c735t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13) c735tl c735tr (by decide +kernel) c735tl_closed c735tr_closed
noncomputable def c735 : VerifiedNonhalting4 := ⟨c735M,
  GhostNGram.check_neverHalts c735M c735S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c735t_closed)⟩
noncomputable def c736M : Machine 4 := unpackMachine4 9711377217
noncomputable def c736tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33c103070c10f070f000c3c3003c0001
noncomputable def c736tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0f03fb0fe30cc032003700d333403e
noncomputable def c736t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c736tl c736tr
noncomputable def c736S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c736t⟩
theorem c736tl_closed : every (GhostNGram.checkLocal c736M c736S 1) c736tl.values = true := by
  decide +kernel
theorem c736tr_closed : every (GhostNGram.checkLocal c736M c736S 1) c736tr.values = true := by
  decide +kernel
theorem c736t_closed : every (GhostNGram.checkLocal c736M c736S 1) c736t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c736tl c736tr (by decide +kernel) c736tl_closed c736tr_closed
noncomputable def c736 : VerifiedNonhalting4 := ⟨c736M,
  GhostNGram.check_neverHalts c736M c736S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c736t_closed)⟩
noncomputable def c737M : Machine 4 := unpackMachine4 10991377217
noncomputable def c737tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33c103070c10f070f000c3c3003c0001
noncomputable def c737tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0f03fb0fe30cc03ec034ccd00cb03e
noncomputable def c737t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c737tl c737tr
noncomputable def c737S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c737t⟩
theorem c737tl_closed : every (GhostNGram.checkLocal c737M c737S 1) c737tl.values = true := by
  decide +kernel
theorem c737tr_closed : every (GhostNGram.checkLocal c737M c737S 1) c737tr.values = true := by
  decide +kernel
theorem c737t_closed : every (GhostNGram.checkLocal c737M c737S 1) c737t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c737tl c737tr (by decide +kernel) c737tl_closed c737tr_closed
noncomputable def c737 : VerifiedNonhalting4 := ⟨c737M,
  GhostNGram.check_neverHalts c737M c737S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c737t_closed)⟩
noncomputable def c738M : Machine 4 := unpackMachine4 12271377217
noncomputable def c738tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xdc0373c1c3043c13f070f00007c3000c0c3003c00c1
noncomputable def c738tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc03cc0fc0ccc33003c0fec3f8032c334ccd00f8033
noncomputable def c738t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c738tl c738tr
noncomputable def c738S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c738t⟩
theorem c738tl_closed : every (GhostNGram.checkLocal c738M c738S 1) c738tl.values = true := by
  decide +kernel
theorem c738tr_closed : every (GhostNGram.checkLocal c738M c738S 1) c738tr.values = true := by
  decide +kernel
theorem c738t_closed : every (GhostNGram.checkLocal c738M c738S 1) c738t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c738tl c738tr (by decide +kernel) c738tl_closed c738tr_closed
noncomputable def c738 : VerifiedNonhalting4 := ⟨c738M,
  GhostNGram.check_neverHalts c738M c738S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c738t_closed)⟩
noncomputable def c739M : Machine 4 := unpackMachine4 14831377217
noncomputable def c739tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33c103070c10f070f000c3c3003c0001
noncomputable def c739tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30ff0fe30cc03ec034ccd00c80fe
noncomputable def c739t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c739tl c739tr
noncomputable def c739S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c739t⟩
theorem c739tl_closed : every (GhostNGram.checkLocal c739M c739S 1) c739tl.values = true := by
  decide +kernel
theorem c739tr_closed : every (GhostNGram.checkLocal c739M c739S 1) c739tr.values = true := by
  decide +kernel
theorem c739t_closed : every (GhostNGram.checkLocal c739M c739S 1) c739t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c739tl c739tr (by decide +kernel) c739tl_closed c739tr_closed
noncomputable def c739 : VerifiedNonhalting4 := ⟨c739M,
  GhostNGram.check_neverHalts c739M c739S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c739t_closed)⟩
noncomputable def c740M : Machine 4 := unpackMachine4 16111377217
noncomputable def c740tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xd3f07fc10f040c1c3073c10004cf0f3c00f000c3c30c3c3c01
noncomputable def c740tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc3fc3f8c3300f8032c0c80fe3f343cdcf34ccd03370cdf337fcd
noncomputable def c740t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12301) c740tl c740tr
noncomputable def c740S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c740t⟩
theorem c740tl_closed : every (GhostNGram.checkLocal c740M c740S 1) c740tl.values = true := by
  decide +kernel
theorem c740tr_closed : every (GhostNGram.checkLocal c740M c740S 1) c740tr.values = true := by
  decide +kernel
theorem c740t_closed : every (GhostNGram.checkLocal c740M c740S 1) c740t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12301) c740tl c740tr (by decide +kernel) c740tl_closed c740tr_closed
noncomputable def c740 : VerifiedNonhalting4 := ⟨c740M,
  GhostNGram.check_neverHalts c740M c740S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c740t_closed)⟩
noncomputable def c741M : Machine 4 := unpackMachine4 18671377217
noncomputable def c741tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f070c10f073c1c3c000100c3c3003c00c1
noncomputable def c741tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30ff0fe30cfc3300c803ec034ccdf3340fe
noncomputable def c741t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16321) c741tl c741tr
noncomputable def c741S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c741t⟩
theorem c741tl_closed : every (GhostNGram.checkLocal c741M c741S 1) c741tl.values = true := by
  decide +kernel
theorem c741tr_closed : every (GhostNGram.checkLocal c741M c741S 1) c741tr.values = true := by
  decide +kernel
theorem c741t_closed : every (GhostNGram.checkLocal c741M c741S 1) c741t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16321) c741tl c741tr (by decide +kernel) c741tl_closed c741tr_closed
noncomputable def c741 : VerifiedNonhalting4 := ⟨c741M,
  GhostNGram.check_neverHalts c741M c741S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c741t_closed)⟩
noncomputable def c742M : Machine 4 := unpackMachine4 22511377217
noncomputable def c742tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f070c10f073c1c3c000100c3c3003c00c1
noncomputable def c742tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30fc0fec3f8c333334032c0340cdc33403e
noncomputable def c742t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13) c742tl c742tr
noncomputable def c742S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c742t⟩
theorem c742tl_closed : every (GhostNGram.checkLocal c742M c742S 1) c742tl.values = true := by
  decide +kernel
theorem c742tr_closed : every (GhostNGram.checkLocal c742M c742S 1) c742tr.values = true := by
  decide +kernel
theorem c742t_closed : every (GhostNGram.checkLocal c742M c742S 1) c742t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13) c742tl c742tr (by decide +kernel) c742tl_closed c742tr_closed
noncomputable def c742 : VerifiedNonhalting4 := ⟨c742M,
  GhostNGram.check_neverHalts c742M c742S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c742t_closed)⟩
noncomputable def c743M : Machine 4 := unpackMachine4 23791377217
noncomputable def c743tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33c103070c10f070f000c3c3003c0001
noncomputable def c743tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30ff0fe30cc03ec034ccd00c80fe
noncomputable def c743t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c743tl c743tr
noncomputable def c743S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c743t⟩
theorem c743tl_closed : every (GhostNGram.checkLocal c743M c743S 1) c743tl.values = true := by
  decide +kernel
theorem c743tr_closed : every (GhostNGram.checkLocal c743M c743S 1) c743tr.values = true := by
  decide +kernel
theorem c743t_closed : every (GhostNGram.checkLocal c743M c743S 1) c743t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c743tl c743tr (by decide +kernel) c743tl_closed c743tr_closed
noncomputable def c743 : VerifiedNonhalting4 := ⟨c743M,
  GhostNGram.check_neverHalts c743M c743S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c743t_closed)⟩
noncomputable def c744M : Machine 4 := unpackMachine4 3311697217
noncomputable def c744tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf373cd03370cd33370c1003400100c3c30030700d
noncomputable def c744tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccf3f3c3fecff8c33cfc8ff203cb0f20fc803e
noncomputable def c744t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c744tl c744tr
noncomputable def c744S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c744t⟩
theorem c744tl_closed : every (GhostNGram.checkLocal c744M c744S 1) c744tl.values = true := by
  decide +kernel
theorem c744tr_closed : every (GhostNGram.checkLocal c744M c744S 1) c744tr.values = true := by
  decide +kernel
theorem c744t_closed : every (GhostNGram.checkLocal c744M c744S 1) c744t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c744tl c744tr (by decide +kernel) c744tl_closed c744tr_closed
noncomputable def c744 : VerifiedNonhalting4 := ⟨c744M,
  GhostNGram.check_neverHalts c744M c744S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c744t_closed)⟩
noncomputable def c745M : Machine 4 := unpackMachine4 4591697217
noncomputable def c745tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3c8cf200cb03203cb0c1c03400100c3c300304ccd
noncomputable def c745tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccf3f3f3fe30ccc0fc0fb0fecfc8ff200f83fe
noncomputable def c745t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c745tl c745tr
noncomputable def c745S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c745t⟩
theorem c745tl_closed : every (GhostNGram.checkLocal c745M c745S 1) c745tl.values = true := by
  decide +kernel
theorem c745tr_closed : every (GhostNGram.checkLocal c745M c745S 1) c745tr.values = true := by
  decide +kernel
theorem c745t_closed : every (GhostNGram.checkLocal c745M c745S 1) c745t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c745tl c745tr (by decide +kernel) c745tl_closed c745tr_closed
noncomputable def c745 : VerifiedNonhalting4 := ⟨c745M,
  GhostNGram.check_neverHalts c745M c745S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c745t_closed)⟩
noncomputable def c746M : Machine 4 := unpackMachine4 5871697217
noncomputable def c746tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f203cb0f233340cdc33403200340c1c307c3000c0c30000700d
noncomputable def c746tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcf3cfcf333c0cfc33c3cf003c03330cc3fe3fc803ecffb00f
noncomputable def c746t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c746tl c746tr
noncomputable def c746S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c746t⟩
theorem c746tl_closed : every (GhostNGram.checkLocal c746M c746S 1) c746tl.values = true := by
  decide +kernel
theorem c746tr_closed : every (GhostNGram.checkLocal c746M c746S 1) c746tr.values = true := by
  decide +kernel
theorem c746t_closed : every (GhostNGram.checkLocal c746M c746S 1) c746t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c746tl c746tr (by decide +kernel) c746tl_closed c746tr_closed
noncomputable def c746 : VerifiedNonhalting4 := ⟨c746M,
  GhostNGram.check_neverHalts c746M c746S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c746t_closed)⟩
noncomputable def c747M : Machine 4 := unpackMachine4 9711697217
noncomputable def c747tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3334032c03430dcc370c10f0400100c3c30030400d
noncomputable def c747tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333cfcfcff8c33303c03e03fb3f2c3c83f23fc83fe
noncomputable def c747t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c747tl c747tr
noncomputable def c747S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c747t⟩
theorem c747tl_closed : every (GhostNGram.checkLocal c747M c747S 1) c747tl.values = true := by
  decide +kernel
theorem c747tr_closed : every (GhostNGram.checkLocal c747M c747S 1) c747tr.values = true := by
  decide +kernel
theorem c747t_closed : every (GhostNGram.checkLocal c747M c747S 1) c747t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c747tl c747tr (by decide +kernel) c747tl_closed c747tr_closed
noncomputable def c747 : VerifiedNonhalting4 := ⟨c747M,
  GhostNGram.check_neverHalts c747M c747S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c747t_closed)⟩
noncomputable def c748M : Machine 4 := unpackMachine4 12271697217
noncomputable def c748tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xd00f040fc1003040001c000700c10fcc03330cccc33030000c030303c0c33f30
noncomputable def c748tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc800f2c333430cd03334cccdc03370f0d00337030d30034030d03c34c0cd
noncomputable def c748tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196621) c748tll c748tlr
noncomputable def c748trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcf003303ff800fe00ffb0ffe0ffcb0ff233fc8c3f200fcb03f203fc8003e
noncomputable def c748trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcf3c3fcfc3c3f030f03c3c30cf0c03c000fc003f0c330c0cc0c33330cc030f
noncomputable def c748tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49203) c748trl c748trr
noncomputable def c748t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196850) c748tl c748tr
noncomputable def c748S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcf0fc300), (unpackWindows 4 3 2 0xccc00), c748t⟩
theorem c748tll_closed : every (GhostNGram.checkLocal c748M c748S 2) c748tll.values = true := by
  decide +kernel
theorem c748tlr_closed : every (GhostNGram.checkLocal c748M c748S 2) c748tlr.values = true := by
  decide +kernel
theorem c748tl_closed : every (GhostNGram.checkLocal c748M c748S 2) c748tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196621) c748tll c748tlr (by decide +kernel) c748tll_closed c748tlr_closed
theorem c748trl_closed : every (GhostNGram.checkLocal c748M c748S 2) c748trl.values = true := by
  decide +kernel
theorem c748trr_closed : every (GhostNGram.checkLocal c748M c748S 2) c748trr.values = true := by
  decide +kernel
theorem c748tr_closed : every (GhostNGram.checkLocal c748M c748S 2) c748tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49203) c748trl c748trr (by decide +kernel) c748trl_closed c748trr_closed
theorem c748t_closed : every (GhostNGram.checkLocal c748M c748S 2) c748t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196850) c748tl c748tr (by decide +kernel) c748tl_closed c748tr_closed
noncomputable def c748 : VerifiedNonhalting4 := ⟨c748M,
  GhostNGram.check_neverHalts c748M c748S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c748t_closed)⟩
noncomputable def c749M : Machine 4 := unpackMachine4 16111697217
noncomputable def c749tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff343cdcf34ccd03370cdf33700dc30400dc004030f0c00010307c0d
noncomputable def c749tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffffcff3ffcc333ffbffe33fc3feffc803ecfc80f2c3c83f23fcb3fe
noncomputable def c749t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c749tl c749tr
noncomputable def c749S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c749t⟩
theorem c749tl_closed : every (GhostNGram.checkLocal c749M c749S 1) c749tl.values = true := by
  decide +kernel
theorem c749tr_closed : every (GhostNGram.checkLocal c749M c749S 1) c749tr.values = true := by
  decide +kernel
theorem c749t_closed : every (GhostNGram.checkLocal c749M c749S 1) c749t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c749tl c749tr (by decide +kernel) c749tl_closed c749tr_closed
noncomputable def c749 : VerifiedNonhalting4 := ⟨c749M,
  GhostNGram.check_neverHalts c749M c749S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c749t_closed)⟩
noncomputable def c750M : Machine 4 := unpackMachine4 17391697217
noncomputable def c750tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xff20fcb3f203c8032f0cb0f233370c1c03400100c3c300307ccd
noncomputable def c750tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ffff3fcffff0fcc33f0cccff3ff83fecff8cfe00fbc3ef3fbffe
noncomputable def c750t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c750tl c750tr
noncomputable def c750S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c750t⟩
theorem c750tl_closed : every (GhostNGram.checkLocal c750M c750S 1) c750tl.values = true := by
  decide +kernel
theorem c750tr_closed : every (GhostNGram.checkLocal c750M c750S 1) c750tr.values = true := by
  decide +kernel
theorem c750t_closed : every (GhostNGram.checkLocal c750M c750S 1) c750t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c750tl c750tr (by decide +kernel) c750tl_closed c750tr_closed
noncomputable def c750 : VerifiedNonhalting4 := ⟨c750M,
  GhostNGram.check_neverHalts c750M c750S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c750t_closed)⟩
noncomputable def c751M : Machine 4 := unpackMachine4 18671697217
noncomputable def c751tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f2cfc80f2f334032c3cb0c1c03400100c3c300304ccd
noncomputable def c751tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffffffccfff0cfc3ff3fcffefff83feffc803ecff8c33
noncomputable def c751t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c751tl c751tr
noncomputable def c751S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c751t⟩
theorem c751tl_closed : every (GhostNGram.checkLocal c751M c751S 1) c751tl.values = true := by
  decide +kernel
theorem c751tr_closed : every (GhostNGram.checkLocal c751M c751S 1) c751tr.values = true := by
  decide +kernel
theorem c751t_closed : every (GhostNGram.checkLocal c751M c751S 1) c751t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c751tl c751tr (by decide +kernel) c751tl_closed c751tr_closed
noncomputable def c751 : VerifiedNonhalting4 := ⟨c751M,
  GhostNGram.check_neverHalts c751M c751S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c751t_closed)⟩
noncomputable def c752M : Machine 4 := unpackMachine4 22511697217
noncomputable def c752tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cdcf3700d0334ccd03070c100c3c30000400d
noncomputable def c752tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcff3ffc3fecff8c33cfc8ff203cb0f20fc803e
noncomputable def c752t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c752tl c752tr
noncomputable def c752S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c752t⟩
theorem c752tl_closed : every (GhostNGram.checkLocal c752M c752S 1) c752tl.values = true := by
  decide +kernel
theorem c752tr_closed : every (GhostNGram.checkLocal c752M c752S 1) c752tr.values = true := by
  decide +kernel
theorem c752t_closed : every (GhostNGram.checkLocal c752M c752S 1) c752t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c752tl c752tr (by decide +kernel) c752tl_closed c752tr_closed
noncomputable def c752 : VerifiedNonhalting4 := ⟨c752M,
  GhostNGram.check_neverHalts c752M c752S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c752t_closed)⟩
noncomputable def c753M : Machine 4 := unpackMachine4 3311393217
noncomputable def c753tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c1c0040c1c3070f000c3c3003c0001
noncomputable def c753tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0fc3f8c33c03c03e3f04ccd00c80fe
noncomputable def c753t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13249) c753tl c753tr
noncomputable def c753S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c753t⟩
theorem c753tl_closed : every (GhostNGram.checkLocal c753M c753S 1) c753tl.values = true := by
  decide +kernel
theorem c753tr_closed : every (GhostNGram.checkLocal c753M c753S 1) c753tr.values = true := by
  decide +kernel
theorem c753t_closed : every (GhostNGram.checkLocal c753M c753S 1) c753t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13249) c753tl c753tr (by decide +kernel) c753tl_closed c753tr_closed
noncomputable def c753 : VerifiedNonhalting4 := ⟨c753M,
  GhostNGram.check_neverHalts c753M c753S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c753t_closed)⟩
noncomputable def c754M : Machine 4 := unpackMachine4 3311713217
noncomputable def c754tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf2cf3403233340cdc3343cd00340c1c307c3000c0c30000700d
noncomputable def c754tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3cfcf033c00fc03cccf00cc3fecff8ff20fcb3f200f8c33
noncomputable def c754t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c754tl c754tr
noncomputable def c754S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c754t⟩
theorem c754tl_closed : every (GhostNGram.checkLocal c754M c754S 1) c754tl.values = true := by
  decide +kernel
theorem c754tr_closed : every (GhostNGram.checkLocal c754M c754S 1) c754tr.values = true := by
  decide +kernel
theorem c754t_closed : every (GhostNGram.checkLocal c754M c754S 1) c754t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c754tl c754tr (by decide +kernel) c754tl_closed c754tr_closed
noncomputable def c754 : VerifiedNonhalting4 := ⟨c754M,
  GhostNGram.check_neverHalts c754M c754S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c754t_closed)⟩
noncomputable def c755M : Machine 4 := unpackMachine4 4591393217
noncomputable def c755tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfc133370c10f073c1c3c0cf000c3c3003c00c1
noncomputable def c755tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33cc33c03cc0f00f80fecf34032c0cb0fe
noncomputable def c755t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c755tl c755tr
noncomputable def c755S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c755t⟩
theorem c755tl_closed : every (GhostNGram.checkLocal c755M c755S 1) c755tl.values = true := by
  decide +kernel
theorem c755tr_closed : every (GhostNGram.checkLocal c755M c755S 1) c755tr.values = true := by
  decide +kernel
theorem c755t_closed : every (GhostNGram.checkLocal c755M c755S 1) c755t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c755tl c755tr (by decide +kernel) c755tl_closed c755tr_closed
noncomputable def c755 : VerifiedNonhalting4 := ⟨c755M,
  GhostNGram.check_neverHalts c755M c755S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c755t_closed)⟩
noncomputable def c756M : Machine 4 := unpackMachine4 4591713217
noncomputable def c756tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf20fcb03203cb0f2c304ccd00c3c300304032
noncomputable def c756tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccf3f3cc33c03cc0fc3f83fe3fc803ec0fb3fe
noncomputable def c756t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c756tl c756tr
noncomputable def c756S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c756t⟩
theorem c756tl_closed : every (GhostNGram.checkLocal c756M c756S 1) c756tl.values = true := by
  decide +kernel
theorem c756tr_closed : every (GhostNGram.checkLocal c756M c756S 1) c756tr.values = true := by
  decide +kernel
theorem c756t_closed : every (GhostNGram.checkLocal c756M c756S 1) c756t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c756tl c756tr (by decide +kernel) c756tl_closed c756tr_closed
noncomputable def c756 : VerifiedNonhalting4 := ⟨c756M,
  GhostNGram.check_neverHalts c756M c756S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c756t_closed)⟩
noncomputable def c757M : Machine 4 := unpackMachine4 10991713217
noncomputable def c757t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303c0fe30cf00f3334c3200c3c30030403e
noncomputable def c757S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c757t⟩
theorem c757t_closed : every (GhostNGram.checkLocal c757M c757S 1) c757t.values = true := by
  decide +kernel
noncomputable def c757 : VerifiedNonhalting4 := ⟨c757M,
  GhostNGram.check_neverHalts c757M c757S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c757t_closed)⟩
noncomputable def c758M : Machine 4 := unpackMachine4 16111393217
noncomputable def c758tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3370c130340cd33c0c0100c0c30f0c00c1
noncomputable def c758tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff30cc03fc0fc03e0f373cdc0cb033
noncomputable def c758t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c758tl c758tr
noncomputable def c758S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c758t⟩
theorem c758tl_closed : every (GhostNGram.checkLocal c758M c758S 1) c758tl.values = true := by
  decide +kernel
theorem c758tr_closed : every (GhostNGram.checkLocal c758M c758S 1) c758tr.values = true := by
  decide +kernel
theorem c758t_closed : every (GhostNGram.checkLocal c758M c758S 1) c758t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c758tl c758tr (by decide +kernel) c758tl_closed c758tr_closed
noncomputable def c758 : VerifiedNonhalting4 := ⟨c758M,
  GhostNGram.check_neverHalts c758M c758S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c758t_closed)⟩
noncomputable def c759M : Machine 4 := unpackMachine4 16111713217
noncomputable def c759tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf33703203370cd33340c1c307c3000c0c303007c0d
noncomputable def c759tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ffcff30cc03fc0fcffefff83fef3c803ecffb033
noncomputable def c759t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c759tl c759tr
noncomputable def c759S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c759t⟩
theorem c759tl_closed : every (GhostNGram.checkLocal c759M c759S 1) c759tl.values = true := by
  decide +kernel
theorem c759tr_closed : every (GhostNGram.checkLocal c759M c759S 1) c759tr.values = true := by
  decide +kernel
theorem c759t_closed : every (GhostNGram.checkLocal c759M c759S 1) c759t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c759tl c759tr (by decide +kernel) c759tl_closed c759tr_closed
noncomputable def c759 : VerifiedNonhalting4 := ⟨c759M,
  GhostNGram.check_neverHalts c759M c759S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c759t_closed)⟩
noncomputable def c760M : Machine 4 := unpackMachine4 21228833257
noncomputable def c760tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcd33343c10f300c10034cf00fc3c3000c0c3003c00cc
noncomputable def c760tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xffcfff30fc0ff33fcc3300fc3fe00f80fe00cf03f
noncomputable def c760t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c760tl c760tr
noncomputable def c760S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c760t⟩
theorem c760tl_closed : every (GhostNGram.checkLocal c760M c760S 1) c760tl.values = true := by
  decide +kernel
theorem c760tr_closed : every (GhostNGram.checkLocal c760M c760S 1) c760tr.values = true := by
  decide +kernel
theorem c760t_closed : every (GhostNGram.checkLocal c760M c760S 1) c760t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c760tl c760tr (by decide +kernel) c760tl_closed c760tr_closed
noncomputable def c760 : VerifiedNonhalting4 := ⟨c760M,
  GhostNGram.check_neverHalts c760M c760S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c760t_closed)⟩
noncomputable def c761M : Machine 4 := unpackMachine4 21228833277
noncomputable def c761tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf340c10f04ccd0fc00cc00c3c3033c03cc
noncomputable def c761tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfff03fccff0fff03f03f83fe30ccc3f
noncomputable def c761t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c761tl c761tr
noncomputable def c761S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c761t⟩
theorem c761tl_closed : every (GhostNGram.checkLocal c761M c761S 1) c761tl.values = true := by
  decide +kernel
theorem c761tr_closed : every (GhostNGram.checkLocal c761M c761S 1) c761tr.values = true := by
  decide +kernel
theorem c761t_closed : every (GhostNGram.checkLocal c761M c761S 1) c761t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c761tl c761tr (by decide +kernel) c761tl_closed c761tr_closed
noncomputable def c761 : VerifiedNonhalting4 := ⟨c761M,
  GhostNGram.check_neverHalts c761M c761S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c761t_closed)⟩
noncomputable def c762M : Machine 4 := unpackMachine4 21228833457
noncomputable def c762tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f03f0cfc0ff003c30f000c0c30f0c0cf0
noncomputable def c762tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcdcf04fc130370c10ff33fc03043c1
noncomputable def c762tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12540) c762tll c762tlr
noncomputable def c762trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0cf0fe0ffb3fe3f3403e33343cdcf340fe
noncomputable def c762trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfff33fc3ffcffc0ff00ff03f30ff0ff
noncomputable def c762tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3123) c762trl c762trr
noncomputable def c762t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c762tl c762tr
noncomputable def c762S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c762t⟩
theorem c762tll_closed : every (GhostNGram.checkLocal c762M c762S 1) c762tll.values = true := by
  decide +kernel
theorem c762tlr_closed : every (GhostNGram.checkLocal c762M c762S 1) c762tlr.values = true := by
  decide +kernel
theorem c762tl_closed : every (GhostNGram.checkLocal c762M c762S 1) c762tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12540) c762tll c762tlr (by decide +kernel) c762tll_closed c762tlr_closed
theorem c762trl_closed : every (GhostNGram.checkLocal c762M c762S 1) c762trl.values = true := by
  decide +kernel
theorem c762trr_closed : every (GhostNGram.checkLocal c762M c762S 1) c762trr.values = true := by
  decide +kernel
theorem c762tr_closed : every (GhostNGram.checkLocal c762M c762S 1) c762tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3123) c762trl c762trr (by decide +kernel) c762trl_closed c762trr_closed
theorem c762t_closed : every (GhostNGram.checkLocal c762M c762S 1) c762t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c762tl c762tr (by decide +kernel) c762tl_closed c762tr_closed
noncomputable def c762 : VerifiedNonhalting4 := ⟨c762M,
  GhostNGram.check_neverHalts c762M c762S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c762t_closed)⟩
noncomputable def c763M : Machine 4 := unpackMachine4 21228833477
noncomputable def c763tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3f3ff003f0cfcf3c03f000c3c3033c0ff0
noncomputable def c763tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf83cd3f37fcd0f04ccd3ff3ffc0307ccd
noncomputable def c763tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1020) c763tll c763tlr
noncomputable def c763trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0ffffe30cfc33f3f83fef0f80fe33f8ffe
noncomputable def c763trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff0fff3ff3ffccfff0fc0ffc3ffcff
noncomputable def c763tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3135) c763trl c763trr
noncomputable def c763t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c763tl c763tr
noncomputable def c763S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c763t⟩
theorem c763tll_closed : every (GhostNGram.checkLocal c763M c763S 1) c763tll.values = true := by
  decide +kernel
theorem c763tlr_closed : every (GhostNGram.checkLocal c763M c763S 1) c763tlr.values = true := by
  decide +kernel
theorem c763tl_closed : every (GhostNGram.checkLocal c763M c763S 1) c763tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1020) c763tll c763tlr (by decide +kernel) c763tll_closed c763tlr_closed
theorem c763trl_closed : every (GhostNGram.checkLocal c763M c763S 1) c763trl.values = true := by
  decide +kernel
theorem c763trr_closed : every (GhostNGram.checkLocal c763M c763S 1) c763trr.values = true := by
  decide +kernel
theorem c763tr_closed : every (GhostNGram.checkLocal c763M c763S 1) c763tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3135) c763trl c763trr (by decide +kernel) c763trl_closed c763trr_closed
theorem c763t_closed : every (GhostNGram.checkLocal c763M c763S 1) c763t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c763tl c763tr (by decide +kernel) c763tl_closed c763tr_closed
noncomputable def c763 : VerifiedNonhalting4 := ⟨c763M,
  GhostNGram.check_neverHalts c763M c763S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c763t_closed)⟩
noncomputable def c764M : Machine 4 := unpackMachine4 23791553217
noncomputable def c764tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3e0f34cf20fc83c100c3c300304ccd
noncomputable def c764tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffccff0ffcc3f0ff8c33c0fc0ff
noncomputable def c764t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c764tl c764tr
noncomputable def c764S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c764t⟩
theorem c764tl_closed : every (GhostNGram.checkLocal c764M c764S 1) c764tl.values = true := by
  decide +kernel
theorem c764tr_closed : every (GhostNGram.checkLocal c764M c764S 1) c764tr.values = true := by
  decide +kernel
theorem c764t_closed : every (GhostNGram.checkLocal c764M c764S 1) c764t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c764tl c764tr (by decide +kernel) c764tl_closed c764tr_closed
noncomputable def c764 : VerifiedNonhalting4 := ⟨c764M,
  GhostNGram.check_neverHalts c764M c764S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c764t_closed)⟩
noncomputable def c765M : Machine 4 := unpackMachine4 748849257
noncomputable def c765t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc33333403e0c30030f0c00c1
noncomputable def c765S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c765t⟩
theorem c765t_closed : every (GhostNGram.checkLocal c765M c765S 1) c765t.values = true := by
  decide +kernel
noncomputable def c765 : VerifiedNonhalting4 := ⟨c765M,
  GhostNGram.check_neverHalts c765M c765S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c765t_closed)⟩
noncomputable def c766M : Machine 4 := unpackMachine4 749009277
noncomputable def c766t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30cc002030803e0c300c100c3c300030ccd
noncomputable def c766S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c766t⟩
theorem c766t_closed : every (GhostNGram.checkLocal c766M c766S 1) c766t.values = true := by
  decide +kernel
noncomputable def c766 : VerifiedNonhalting4 := ⟨c766M,
  GhostNGram.check_neverHalts c766M c766S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c766t_closed)⟩
noncomputable def c767M : Machine 4 := unpackMachine4 749169277
noncomputable def c767t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3333340c200f80c100c3c300c3000d
noncomputable def c767S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c767t⟩
theorem c767t_closed : every (GhostNGram.checkLocal c767M c767S 1) c767t.values = true := by
  decide +kernel
noncomputable def c767 : VerifiedNonhalting4 := ⟨c767M,
  GhostNGram.check_neverHalts c767M c767S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c767t_closed)⟩
noncomputable def c768M : Machine 4 := unpackMachine4 749329277
noncomputable def c768t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30cc0c200f80c100c3c300c30ccd
noncomputable def c768S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c768t⟩
theorem c768t_closed : every (GhostNGram.checkLocal c768M c768S 1) c768t.values = true := by
  decide +kernel
noncomputable def c768 : VerifiedNonhalting4 := ⟨c768M,
  GhostNGram.check_neverHalts c768M c768S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c768t_closed)⟩
noncomputable def c769M : Machine 4 := unpackMachine4 749809277
noncomputable def c769t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc0cc30f3000fbc00200308033e03304030c003040330000c0f0303c03030cd
noncomputable def c769S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 3 3 2 0xf0c0), c769t⟩
theorem c769t_closed : every (GhostNGram.checkLocal c769M c769S 2) c769t.values = true := by
  decide +kernel
noncomputable def c769 : VerifiedNonhalting4 := ⟨c769M,
  GhostNGram.check_neverHalts c769M c769S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c769t_closed)⟩
noncomputable def c770M : Machine 4 := unpackMachine4 749969277
noncomputable def c770t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3333340c200f830100c3c300c300c1
noncomputable def c770S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c770t⟩
theorem c770t_closed : every (GhostNGram.checkLocal c770M c770S 1) c770t.values = true := by
  decide +kernel
noncomputable def c770 : VerifiedNonhalting4 := ⟨c770M,
  GhostNGram.check_neverHalts c770M c770S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c770t_closed)⟩
noncomputable def c771M : Machine 4 := unpackMachine4 750129277
noncomputable def c771tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x33cd0c3343ccd03c30fff000c3000c13f3c0ff303c3c0fc30000c0f0303ccc0f3f0
noncomputable def c771tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcccc3f330c0cc003e030f83c3300f0800c2033080302000080c0203c080fc2
noncomputable def c771t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16333) c771tl c771tr
noncomputable def c771S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c771t⟩
theorem c771tl_closed : every (GhostNGram.checkLocal c771M c771S 2) c771tl.values = true := by
  decide +kernel
theorem c771tr_closed : every (GhostNGram.checkLocal c771M c771S 2) c771tr.values = true := by
  decide +kernel
theorem c771t_closed : every (GhostNGram.checkLocal c771M c771S 2) c771t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16333) c771tl c771tr (by decide +kernel) c771tl_closed c771tr_closed
noncomputable def c771 : VerifiedNonhalting4 := ⟨c771M,
  GhostNGram.check_neverHalts c771M c771S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c771t_closed)⟩
noncomputable def c772M : Machine 4 := unpackMachine4 750289277
noncomputable def c772tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcf3c330f00f3c0ff30000c0f03003cc030f0
noncomputable def c772tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf33430cdcc33400c1f0c30f0cc3f3300cc1
noncomputable def c772tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 780) c772tll c772tlr
noncomputable def c772tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xccfcfc3330cfcf3033f3cf8303300ccfc03ec3308003ec030803cdf0f3400c2033080f3e
noncomputable def c772t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212173) c772tl c772tr
noncomputable def c772S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xfcc3f00), (unpackWindows 5 3 2 0xfcc3f00), c772t⟩
theorem c772tll_closed : every (GhostNGram.checkLocal c772M c772S 2) c772tll.values = true := by
  decide +kernel
theorem c772tlr_closed : every (GhostNGram.checkLocal c772M c772S 2) c772tlr.values = true := by
  decide +kernel
theorem c772tl_closed : every (GhostNGram.checkLocal c772M c772S 2) c772tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 780) c772tll c772tlr (by decide +kernel) c772tll_closed c772tlr_closed
theorem c772tr_closed : every (GhostNGram.checkLocal c772M c772S 2) c772tr.values = true := by
  decide +kernel
theorem c772t_closed : every (GhostNGram.checkLocal c772M c772S 2) c772t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212173) c772tl c772tr (by decide +kernel) c772tl_closed c772tr_closed
noncomputable def c772 : VerifiedNonhalting4 := ⟨c772M,
  GhostNGram.check_neverHalts c772M c772S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c772t_closed)⟩
noncomputable def c773M : Machine 4 := unpackMachine4 750609277
noncomputable def c773tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3c030030c0c03333303ccc3300cf0cc3033030cc0f030000c3303000cc03330
noncomputable def c773tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcf304fcc1f33070cc1333043cc1c0304f30c00304330c30c33c30cccc300cc1
noncomputable def c773tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197388) c773tll c773tlr
noncomputable def c773trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc03c8c0f2f00cb3ccd300c800f2f33370ccd3333730cdf033430cd033343ccd
noncomputable def c773trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf3cf3cf30c3cfc33e0c0cf30f3c0cf8003e00cf8ccf2033cb0cf2f33c8c33e
noncomputable def c773tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246002) c773trl c773trr
noncomputable def c773t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49357) c773tl c773tr
noncomputable def c773S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 7 3 2 0xfcc3f0cc00), c773t⟩
theorem c773tll_closed : every (GhostNGram.checkLocal c773M c773S 2) c773tll.values = true := by
  decide +kernel
theorem c773tlr_closed : every (GhostNGram.checkLocal c773M c773S 2) c773tlr.values = true := by
  decide +kernel
theorem c773tl_closed : every (GhostNGram.checkLocal c773M c773S 2) c773tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197388) c773tll c773tlr (by decide +kernel) c773tll_closed c773tlr_closed
theorem c773trl_closed : every (GhostNGram.checkLocal c773M c773S 2) c773trl.values = true := by
  decide +kernel
theorem c773trr_closed : every (GhostNGram.checkLocal c773M c773S 2) c773trr.values = true := by
  decide +kernel
theorem c773tr_closed : every (GhostNGram.checkLocal c773M c773S 2) c773tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246002) c773trl c773trr (by decide +kernel) c773trl_closed c773trr_closed
theorem c773t_closed : every (GhostNGram.checkLocal c773M c773S 2) c773t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49357) c773tl c773tr (by decide +kernel) c773tl_closed c773tr_closed
noncomputable def c773 : VerifiedNonhalting4 := ⟨c773M,
  GhostNGram.check_neverHalts c773M c773S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c773t_closed)⟩
noncomputable def c774M : Machine 4 := unpackMachine4 750769277
noncomputable def c774t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x30cc0f200f80323034ccdc0c80c1cc30c01c030030f0c000c0c330c1
noncomputable def c774S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c774t⟩
theorem c774t_closed : every (GhostNGram.checkLocal c774M c774S 1) c774t.values = true := by
  decide +kernel
noncomputable def c774 : VerifiedNonhalting4 := ⟨c774M,
  GhostNGram.check_neverHalts c774M c774S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c774t_closed)⟩
noncomputable def c775M : Machine 4 := unpackMachine4 750929277
noncomputable def c775t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0ccc3e30cf0f2f3340f200fb0c1fc300c1cc30030f0c030c3c30ccd
noncomputable def c775S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c775t⟩
theorem c775t_closed : every (GhostNGram.checkLocal c775M c775S 1) c775t.values = true := by
  decide +kernel
noncomputable def c775 : VerifiedNonhalting4 := ⟨c775M,
  GhostNGram.check_neverHalts c775M c775S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c775t_closed)⟩
noncomputable def c776M : Machine 4 := unpackMachine4 751729277
noncomputable def c776t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3303c83f200f80c100c3c300c30ccd
noncomputable def c776S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c776t⟩
theorem c776t_closed : every (GhostNGram.checkLocal c776M c776S 1) c776t.values = true := by
  decide +kernel
noncomputable def c776 : VerifiedNonhalting4 := ⟨c776M,
  GhostNGram.check_neverHalts c776M c776S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c776t_closed)⟩
noncomputable def c777M : Machine 4 := unpackMachine4 751889277
noncomputable def c777t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfcf3f3c0f80f200f8c33c304ccc030430c00c3c30cc30ccd
noncomputable def c777S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c777t⟩
theorem c777t_closed : every (GhostNGram.checkLocal c777M c777S 1) c777t.values = true := by
  decide +kernel
noncomputable def c777 : VerifiedNonhalting4 := ⟨c777M,
  GhostNGram.check_neverHalts c777M c777S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c777t_closed)⟩
noncomputable def c778M : Machine 4 := unpackMachine4 748849297
noncomputable def c778tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3c030030c0c03333303ccc3300cf0cc3033030cc0f030000c3303000cc03330
noncomputable def c778tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcf304fcc1f33070cc1333043cc1c0304f30c00304330c30c33c30cccc300cc1
noncomputable def c778tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197388) c778tll c778tlr
noncomputable def c778trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x30cfbc33e00cfb3ccd000fb033ef33370ccd3333730cdf033430cd033343ccd
noncomputable def c778trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf3cf3cf3333cc0cf3c33cfccf30c3ccc0f3f03cc00f3f00cc3033c03cf30f3
noncomputable def c778tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49203) c778trl c778trr
noncomputable def c778t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49357) c778tl c778tr
noncomputable def c778S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 7 3 2 0xfcc3f0cc00), c778t⟩
theorem c778tll_closed : every (GhostNGram.checkLocal c778M c778S 2) c778tll.values = true := by
  decide +kernel
theorem c778tlr_closed : every (GhostNGram.checkLocal c778M c778S 2) c778tlr.values = true := by
  decide +kernel
theorem c778tl_closed : every (GhostNGram.checkLocal c778M c778S 2) c778tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197388) c778tll c778tlr (by decide +kernel) c778tll_closed c778tlr_closed
theorem c778trl_closed : every (GhostNGram.checkLocal c778M c778S 2) c778trl.values = true := by
  decide +kernel
theorem c778trr_closed : every (GhostNGram.checkLocal c778M c778S 2) c778trr.values = true := by
  decide +kernel
theorem c778tr_closed : every (GhostNGram.checkLocal c778M c778S 2) c778tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49203) c778trl c778trr (by decide +kernel) c778trl_closed c778trr_closed
theorem c778t_closed : every (GhostNGram.checkLocal c778M c778S 2) c778t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49357) c778tl c778tr (by decide +kernel) c778tl_closed c778tr_closed
noncomputable def c778 : VerifiedNonhalting4 := ⟨c778M,
  GhostNGram.check_neverHalts c778M c778S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c778t_closed)⟩
noncomputable def c779M : Machine 4 := unpackMachine4 748849337
noncomputable def c779tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf0cfc30c0cf03030cf3c3ff000c3c30fcc000c
noncomputable def c779tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fccc333ccccf33f3403eff300c1333433e
noncomputable def c779t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15564) c779tl c779tr
noncomputable def c779S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c779t⟩
theorem c779tl_closed : every (GhostNGram.checkLocal c779M c779S 1) c779tl.values = true := by
  decide +kernel
theorem c779tr_closed : every (GhostNGram.checkLocal c779M c779S 1) c779tr.values = true := by
  decide +kernel
theorem c779t_closed : every (GhostNGram.checkLocal c779M c779S 1) c779t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15564) c779tl c779tr (by decide +kernel) c779tl_closed c779tr_closed
noncomputable def c779 : VerifiedNonhalting4 := ⟨c779M,
  GhostNGram.check_neverHalts c779M c779S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c779t_closed)⟩
noncomputable def c780M : Machine 4 := unpackMachine4 749169357
noncomputable def c780t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30330c3340302000f80c01000c0f03000c3000c1
noncomputable def c780S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 2 3 2 0xc0), c780t⟩
theorem c780t_closed : every (GhostNGram.checkLocal c780M c780S 2) c780t.values = true := by
  decide +kernel
noncomputable def c780 : VerifiedNonhalting4 := ⟨c780M,
  GhostNGram.check_neverHalts c780M c780S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c780t_closed)⟩
noncomputable def c781M : Machine 4 := unpackMachine4 749329357
noncomputable def c781t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc0cc030200308003e0300400c1000c0f03000c3030cd
noncomputable def c781S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 2 3 2 0xc0), c781t⟩
theorem c781t_closed : every (GhostNGram.checkLocal c781M c781S 2) c781t.values = true := by
  decide +kernel
noncomputable def c781 : VerifiedNonhalting4 := ⟨c781M,
  GhostNGram.check_neverHalts c781M c781S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c781t_closed)⟩
noncomputable def c782M : Machine 4 := unpackMachine4 749489357
noncomputable def c782tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffc0cf0f3c0ff00cc0f3000c0c30f0c3f30
noncomputable def c782tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x7ccc3f33fcc3c33f0c3033c0c0c30ccc
noncomputable def c782tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12) c782tll c782tlr
noncomputable def c782trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc083cd3f340023c340cd0034c0d0c34ccd
noncomputable def c782trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff303cccf30fcc3330cf803330ccf33
noncomputable def c782tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c782trl c782trr
noncomputable def c782t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c782tl c782tr
noncomputable def c782S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c782t⟩
theorem c782tll_closed : every (GhostNGram.checkLocal c782M c782S 1) c782tll.values = true := by
  decide +kernel
theorem c782tlr_closed : every (GhostNGram.checkLocal c782M c782S 1) c782tlr.values = true := by
  decide +kernel
theorem c782tl_closed : every (GhostNGram.checkLocal c782M c782S 1) c782tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12) c782tll c782tlr (by decide +kernel) c782tll_closed c782tlr_closed
theorem c782trl_closed : every (GhostNGram.checkLocal c782M c782S 1) c782trl.values = true := by
  decide +kernel
theorem c782trr_closed : every (GhostNGram.checkLocal c782M c782S 1) c782trr.values = true := by
  decide +kernel
theorem c782tr_closed : every (GhostNGram.checkLocal c782M c782S 1) c782tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c782trl c782trr (by decide +kernel) c782trl_closed c782trr_closed
theorem c782t_closed : every (GhostNGram.checkLocal c782M c782S 1) c782t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c782tl c782tr (by decide +kernel) c782tl_closed c782tr_closed
noncomputable def c782 : VerifiedNonhalting4 := ⟨c782M,
  GhostNGram.check_neverHalts c782M c782S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c782t_closed)⟩
noncomputable def c783M : Machine 4 := unpackMachine4 749809357
noncomputable def c783tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xff300010c33f0cf333ff00033f3000c3c30f3c3c0c
noncomputable def c783tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ccff30cf8c333ccc0020c08ccd3034f0d3f3403e
noncomputable def c783t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c783tl c783tr
noncomputable def c783S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c783t⟩
theorem c783tl_closed : every (GhostNGram.checkLocal c783M c783S 1) c783tl.values = true := by
  decide +kernel
theorem c783tr_closed : every (GhostNGram.checkLocal c783M c783S 1) c783tr.values = true := by
  decide +kernel
theorem c783t_closed : every (GhostNGram.checkLocal c783M c783S 1) c783t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c783tl c783tr (by decide +kernel) c783tl_closed c783tr_closed
noncomputable def c783 : VerifiedNonhalting4 := ⟨c783M,
  GhostNGram.check_neverHalts c783M c783S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c783t_closed)⟩
noncomputable def c784M : Machine 4 := unpackMachine4 749969357
noncomputable def c784tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xff300010c33f0cf333ff00033f3000c3c30f3c3c0c
noncomputable def c784tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ccff30cf8c333ccc0020c08ccd3034f0d3f3403e
noncomputable def c784t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c784tl c784tr
noncomputable def c784S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c784t⟩
theorem c784tl_closed : every (GhostNGram.checkLocal c784M c784S 1) c784tl.values = true := by
  decide +kernel
theorem c784tr_closed : every (GhostNGram.checkLocal c784M c784S 1) c784tr.values = true := by
  decide +kernel
theorem c784t_closed : every (GhostNGram.checkLocal c784M c784S 1) c784t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c784tl c784tr (by decide +kernel) c784tl_closed c784tr_closed
noncomputable def c784 : VerifiedNonhalting4 := ⟨c784M,
  GhostNGram.check_neverHalts c784M c784S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c784t_closed)⟩
noncomputable def c785M : Machine 4 := unpackMachine4 750129357
noncomputable def c785tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xff300010c33f0cf333ff00033f3000c3c30f3c3c0c
noncomputable def c785tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ccff30cf8c333ccc0020c08ccd3034f0d3f3403e
noncomputable def c785t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c785tl c785tr
noncomputable def c785S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c785t⟩
theorem c785tl_closed : every (GhostNGram.checkLocal c785M c785S 1) c785tl.values = true := by
  decide +kernel
theorem c785tr_closed : every (GhostNGram.checkLocal c785M c785S 1) c785tr.values = true := by
  decide +kernel
theorem c785t_closed : every (GhostNGram.checkLocal c785M c785S 1) c785t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c785tl c785tr (by decide +kernel) c785tl_closed c785tr_closed
noncomputable def c785 : VerifiedNonhalting4 := ⟨c785M,
  GhostNGram.check_neverHalts c785M c785S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c785t_closed)⟩
noncomputable def c786M : Machine 4 := unpackMachine4 750289357
noncomputable def c786tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x1f333fcc0c3000cf033f0cf3c0f30fcc3c3000c0c300cc3ff0
noncomputable def c786tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33ccff330cc33e00ccf330c08fcd00080cd3034f0d333403e
noncomputable def c786t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c786tl c786tr
noncomputable def c786S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c786t⟩
theorem c786tl_closed : every (GhostNGram.checkLocal c786M c786S 1) c786tl.values = true := by
  decide +kernel
theorem c786tr_closed : every (GhostNGram.checkLocal c786M c786S 1) c786tr.values = true := by
  decide +kernel
theorem c786t_closed : every (GhostNGram.checkLocal c786M c786S 1) c786t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c786tl c786tr (by decide +kernel) c786tl_closed c786tr_closed
noncomputable def c786 : VerifiedNonhalting4 := ⟨c786M,
  GhostNGram.check_neverHalts c786M c786S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c786t_closed)⟩
noncomputable def c787M : Machine 4 := unpackMachine4 750609357
noncomputable def c787tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff33f0cf333c0cffc000c0c33cf0fcc0cf00cc003030c3c303cc0ff0
noncomputable def c787tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xff33ccccf30cf833200f8c333f34ccd0f34f0d0304c0d0334032
noncomputable def c787t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1) c787tl c787tr
noncomputable def c787S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c787t⟩
theorem c787tl_closed : every (GhostNGram.checkLocal c787M c787S 1) c787tl.values = true := by
  decide +kernel
theorem c787tr_closed : every (GhostNGram.checkLocal c787M c787S 1) c787tr.values = true := by
  decide +kernel
theorem c787t_closed : every (GhostNGram.checkLocal c787M c787S 1) c787t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1) c787tl c787tr (by decide +kernel) c787tl_closed c787tr_closed
noncomputable def c787 : VerifiedNonhalting4 := ⟨c787M,
  GhostNGram.check_neverHalts c787M c787S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c787t_closed)⟩
noncomputable def c788M : Machine 4 := unpackMachine4 750769357
noncomputable def c788tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30c10f0073c0100304c30c000c0f03000c300c01
noncomputable def c788tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcc0ccc03e0c0ccc3320c33730cd00cc8003e
noncomputable def c788t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209089) c788tl c788tr
noncomputable def c788S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xcc3300), c788t⟩
theorem c788tl_closed : every (GhostNGram.checkLocal c788M c788S 2) c788tl.values = true := by
  decide +kernel
theorem c788tr_closed : every (GhostNGram.checkLocal c788M c788S 2) c788tr.values = true := by
  decide +kernel
theorem c788t_closed : every (GhostNGram.checkLocal c788M c788S 2) c788t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209089) c788tl c788tr (by decide +kernel) c788tl_closed c788tr_closed
noncomputable def c788 : VerifiedNonhalting4 := ⟨c788M,
  GhostNGram.check_neverHalts c788M c788S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c788t_closed)⟩
noncomputable def c789M : Machine 4 := unpackMachine4 750929357
noncomputable def c789tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x65a9282c62df6a4a0b00064a1282c62df284a0b1eb7ca1282c000801da8918b78076a240000000060089380001807a4e0000601eb78076a24
noncomputable def c789tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x16f5d25093d03163b524f40c5c25093d5bd709424f40c5d25093d5bd2000ec7400042506310000000c8040000ed46110112000ec740005250631
noncomputable def c789tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2110937180204) c789tll c789tlr
noncomputable def c789trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xc5c2507ca5bd70941f280065a925c262df6a49709eb7da925c2001928497098b7ca125c2000800012398b7800048e7ade0001239eb7ca125c2
noncomputable def c789trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x5bd20000e0c0c580037da5bd6000df680448000383001801d97498b780765d25bd74941f280c58ed47ca5bd63b51f29eb780765d2
noncomputable def c789tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 53102315466) c789trl c789trr
noncomputable def c789t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1577744943421) c789tl c789tr
noncomputable def c789S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0xec3b52d494a12a4a109400018000), (unpackWindows 9 3 5 0x3d6f62de00316f5818b5bd202240020000), c789t⟩
theorem c789tll_closed : every (GhostNGram.checkLocal c789M c789S 2) c789tll.values = true := by
  decide +kernel
theorem c789tlr_closed : every (GhostNGram.checkLocal c789M c789S 2) c789tlr.values = true := by
  decide +kernel
theorem c789tl_closed : every (GhostNGram.checkLocal c789M c789S 2) c789tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2110937180204) c789tll c789tlr (by decide +kernel) c789tll_closed c789tlr_closed
theorem c789trl_closed : every (GhostNGram.checkLocal c789M c789S 2) c789trl.values = true := by
  decide +kernel
theorem c789trr_closed : every (GhostNGram.checkLocal c789M c789S 2) c789trr.values = true := by
  decide +kernel
theorem c789tr_closed : every (GhostNGram.checkLocal c789M c789S 2) c789tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 53102315466) c789trl c789trr (by decide +kernel) c789trl_closed c789trr_closed
theorem c789t_closed : every (GhostNGram.checkLocal c789M c789S 2) c789t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1577744943421) c789tl c789tr (by decide +kernel) c789tl_closed c789tr_closed
noncomputable def c789 : VerifiedNonhalting4 := ⟨c789M,
  GhostNGram.check_neverHalts c789M c789S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c789t_closed)⟩
noncomputable def c790M : Machine 4 := unpackMachine4 751089357
noncomputable def c790tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xff300010c33f0cf333ff00033f3000c3c30f3c3c0c
noncomputable def c790tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ccff30cf8c333ccc0320cc8ccd3034f0d3f3403e
noncomputable def c790t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c790tl c790tr
noncomputable def c790S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c790t⟩
theorem c790tl_closed : every (GhostNGram.checkLocal c790M c790S 1) c790tl.values = true := by
  decide +kernel
theorem c790tr_closed : every (GhostNGram.checkLocal c790M c790S 1) c790tr.values = true := by
  decide +kernel
theorem c790t_closed : every (GhostNGram.checkLocal c790M c790S 1) c790t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c790tl c790tr (by decide +kernel) c790tl_closed c790tr_closed
noncomputable def c790 : VerifiedNonhalting4 := ⟨c790M,
  GhostNGram.check_neverHalts c790M c790S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c790t_closed)⟩
noncomputable def c791M : Machine 4 := unpackMachine4 751569357
noncomputable def c791tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xff300010c33f0cf333ff00033f3000c3c30f3c3c0c
noncomputable def c791tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ccff30cf8c333ccc0320cc8ccd3034f0d3f3403e
noncomputable def c791t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c791tl c791tr
noncomputable def c791S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c791t⟩
theorem c791tl_closed : every (GhostNGram.checkLocal c791M c791S 1) c791tl.values = true := by
  decide +kernel
theorem c791tr_closed : every (GhostNGram.checkLocal c791M c791S 1) c791tr.values = true := by
  decide +kernel
theorem c791t_closed : every (GhostNGram.checkLocal c791M c791S 1) c791t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c791tl c791tr (by decide +kernel) c791tl_closed c791tr_closed
noncomputable def c791 : VerifiedNonhalting4 := ⟨c791M,
  GhostNGram.check_neverHalts c791M c791S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c791t_closed)⟩
noncomputable def c792M : Machine 4 := unpackMachine4 751729357
noncomputable def c792tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x10307ccc0c33f0cff33ff00033f3000c3c30f3c3c0c
noncomputable def c792tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcf33fccc3300f833e3ccc33203c8fcd3c34ccd00c83f2
noncomputable def c792t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c792tl c792tr
noncomputable def c792S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c792t⟩
theorem c792tl_closed : every (GhostNGram.checkLocal c792M c792S 1) c792tl.values = true := by
  decide +kernel
theorem c792tr_closed : every (GhostNGram.checkLocal c792M c792S 1) c792tr.values = true := by
  decide +kernel
theorem c792t_closed : every (GhostNGram.checkLocal c792M c792S 1) c792t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c792tl c792tr (by decide +kernel) c792tl_closed c792tr_closed
noncomputable def c792 : VerifiedNonhalting4 := ⟨c792M,
  GhostNGram.check_neverHalts c792M c792S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c792t_closed)⟩
noncomputable def c793M : Machine 4 := unpackMachine4 751889357
noncomputable def c793tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xff30001fc3030c3c33ccc3033ff00033f3000c3c30f3c3c0c
noncomputable def c793tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33ccff33ccc33e30cc0f30cc8fcd00c8f0d0034c0d333403e
noncomputable def c793t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c793tl c793tr
noncomputable def c793S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c793t⟩
theorem c793tl_closed : every (GhostNGram.checkLocal c793M c793S 1) c793tl.values = true := by
  decide +kernel
theorem c793tr_closed : every (GhostNGram.checkLocal c793M c793S 1) c793tr.values = true := by
  decide +kernel
theorem c793t_closed : every (GhostNGram.checkLocal c793M c793S 1) c793t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c793tl c793tr (by decide +kernel) c793tl_closed c793tr_closed
noncomputable def c793 : VerifiedNonhalting4 := ⟨c793M,
  GhostNGram.check_neverHalts c793M c793S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c793t_closed)⟩
noncomputable def c794M : Machine 4 := unpackMachine4 749009377
noncomputable def c794tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3f34ccdf337fccfc33ccc030430cffc3c0cfcc0030f0c0330f3c0f0c
noncomputable def c794tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff3f3ccff3fccfc333ccccf3fcf833e3cf8c3e000803ef0f8c33
noncomputable def c794t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16333) c794tl c794tr
noncomputable def c794S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c794t⟩
theorem c794tl_closed : every (GhostNGram.checkLocal c794M c794S 1) c794tl.values = true := by
  decide +kernel
theorem c794tr_closed : every (GhostNGram.checkLocal c794M c794S 1) c794tr.values = true := by
  decide +kernel
theorem c794t_closed : every (GhostNGram.checkLocal c794M c794S 1) c794t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16333) c794tl c794tr (by decide +kernel) c794tl_closed c794tr_closed
noncomputable def c794 : VerifiedNonhalting4 := ⟨c794M,
  GhostNGram.check_neverHalts c794M c794S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c794t_closed)⟩
noncomputable def c795M : Machine 4 := unpackMachine4 749169377
noncomputable def c795t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3e0c0cc30cd0300800c200c0400c1000c0f03000c30000d
noncomputable def c795S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 2 3 2 0xc0), c795t⟩
theorem c795t_closed : every (GhostNGram.checkLocal c795M c795S 2) c795t.values = true := by
  decide +kernel
noncomputable def c795 : VerifiedNonhalting4 := ⟨c795M,
  GhostNGram.check_neverHalts c795M c795S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c795t_closed)⟩
noncomputable def c796M : Machine 4 := unpackMachine4 749329377
noncomputable def c796t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc0cc030200308003e0030430cd000c0f03000c300c02
noncomputable def c796S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 2 3 2 0xc0), c796t⟩
theorem c796t_closed : every (GhostNGram.checkLocal c796M c796S 2) c796t.values = true := by
  decide +kernel
noncomputable def c796 : VerifiedNonhalting4 := ⟨c796M,
  GhostNGram.check_neverHalts c796M c796S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c796t_closed)⟩
noncomputable def c797M : Machine 4 := unpackMachine4 749489377
noncomputable def c797tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffc0cf0f3c0ff00cc0f3000c0c30f0c3f30
noncomputable def c797tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccd03040cd3337ccc0c30f0cfc33fcc
noncomputable def c797tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15372) c797tll c797tlr
noncomputable def c797trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3ef0f833e3cf803e3f37fcd0008c3e
noncomputable def c797trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff333cfcf33fccf3330cfc330ccff33
noncomputable def c797tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 51) c797trl c797trr
noncomputable def c797t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c797tl c797tr
noncomputable def c797S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c797t⟩
theorem c797tll_closed : every (GhostNGram.checkLocal c797M c797S 1) c797tll.values = true := by
  decide +kernel
theorem c797tlr_closed : every (GhostNGram.checkLocal c797M c797S 1) c797tlr.values = true := by
  decide +kernel
theorem c797tl_closed : every (GhostNGram.checkLocal c797M c797S 1) c797tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15372) c797tll c797tlr (by decide +kernel) c797tll_closed c797tlr_closed
theorem c797trl_closed : every (GhostNGram.checkLocal c797M c797S 1) c797trl.values = true := by
  decide +kernel
theorem c797trr_closed : every (GhostNGram.checkLocal c797M c797S 1) c797trr.values = true := by
  decide +kernel
theorem c797tr_closed : every (GhostNGram.checkLocal c797M c797S 1) c797tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 51) c797trl c797trr (by decide +kernel) c797trl_closed c797trr_closed
theorem c797t_closed : every (GhostNGram.checkLocal c797M c797S 1) c797t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c797tl c797tr (by decide +kernel) c797tl_closed c797tr_closed
noncomputable def c797 : VerifiedNonhalting4 := ⟨c797M,
  GhostNGram.check_neverHalts c797M c797S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c797t_closed)⟩
noncomputable def c798M : Machine 4 := unpackMachine4 749809377
noncomputable def c798tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfcd3337ccdff33f0cf3300c10c33ff0f033f3000c3c30f3c0f0c
noncomputable def c798tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff3f3ccff3fccfc333ccccf3fcf833e3cf8c3e000803ef0f8c33
noncomputable def c798t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16333) c798tl c798tr
noncomputable def c798S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c798t⟩
theorem c798tl_closed : every (GhostNGram.checkLocal c798M c798S 1) c798tl.values = true := by
  decide +kernel
theorem c798tr_closed : every (GhostNGram.checkLocal c798M c798S 1) c798tr.values = true := by
  decide +kernel
theorem c798t_closed : every (GhostNGram.checkLocal c798M c798S 1) c798t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16333) c798tl c798tr (by decide +kernel) c798tl_closed c798tr_closed
noncomputable def c798 : VerifiedNonhalting4 := ⟨c798M,
  GhostNGram.check_neverHalts c798M c798S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c798t_closed)⟩
noncomputable def c799M : Machine 4 := unpackMachine4 749969377
noncomputable def c799tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3f34ccdf334001f333fcc0304f0cf03030cf3c0030f0c3f30ffc3f0c
noncomputable def c799tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffcfcf33fcff33f0ccf3333cff3e0cf8f3e30f80020c0803ef0f8c33
noncomputable def c799t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16333) c799tl c799tr
noncomputable def c799S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c799t⟩
theorem c799tl_closed : every (GhostNGram.checkLocal c799M c799S 1) c799tl.values = true := by
  decide +kernel
theorem c799tr_closed : every (GhostNGram.checkLocal c799M c799S 1) c799tr.values = true := by
  decide +kernel
theorem c799t_closed : every (GhostNGram.checkLocal c799M c799S 1) c799t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16333) c799tl c799tr (by decide +kernel) c799tl_closed c799tr_closed
noncomputable def c799 : VerifiedNonhalting4 := ⟨c799M,
  GhostNGram.check_neverHalts c799M c799S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c799t_closed)⟩
noncomputable def c800M : Machine 4 := unpackMachine4 750129377
noncomputable def c800tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfcd3337ccdff33f0cf3300c10c33ff0f033f3000c3c30f3c0f0c
noncomputable def c800tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff3f3ccff3fccfc333ccccf3fcf833e3cf8c3e000803ef0f8c33
noncomputable def c800t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16333) c800tl c800tr
noncomputable def c800S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c800t⟩
theorem c800tl_closed : every (GhostNGram.checkLocal c800M c800S 1) c800tl.values = true := by
  decide +kernel
theorem c800tr_closed : every (GhostNGram.checkLocal c800M c800S 1) c800tr.values = true := by
  decide +kernel
theorem c800t_closed : every (GhostNGram.checkLocal c800M c800S 1) c800t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16333) c800tl c800tr (by decide +kernel) c800tl_closed c800tr_closed
noncomputable def c800 : VerifiedNonhalting4 := ⟨c800M,
  GhostNGram.check_neverHalts c800M c800S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c800t_closed)⟩
noncomputable def c801M : Machine 4 := unpackMachine4 750289377
noncomputable def c801tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0cfcc3cf0ffc033000c0c30f0c0f30
noncomputable def c801tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3340cd3337fcc3c33f0cf3300c1
noncomputable def c801tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 780) c801tll c801tlr
noncomputable def c801trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcf833e3cf8c3eff3400200fbc3e
noncomputable def c801trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcfcf33fcff3330cfc333ccccf3
noncomputable def c801tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 51) c801trl c801trr
noncomputable def c801t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c801tl c801tr
noncomputable def c801S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c801t⟩
theorem c801tll_closed : every (GhostNGram.checkLocal c801M c801S 1) c801tll.values = true := by
  decide +kernel
theorem c801tlr_closed : every (GhostNGram.checkLocal c801M c801S 1) c801tlr.values = true := by
  decide +kernel
theorem c801tl_closed : every (GhostNGram.checkLocal c801M c801S 1) c801tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 780) c801tll c801tlr (by decide +kernel) c801tll_closed c801tlr_closed
theorem c801trl_closed : every (GhostNGram.checkLocal c801M c801S 1) c801trl.values = true := by
  decide +kernel
theorem c801trr_closed : every (GhostNGram.checkLocal c801M c801S 1) c801trr.values = true := by
  decide +kernel
theorem c801tr_closed : every (GhostNGram.checkLocal c801M c801S 1) c801tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 51) c801trl c801trr (by decide +kernel) c801trl_closed c801trr_closed
theorem c801t_closed : every (GhostNGram.checkLocal c801M c801S 1) c801t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c801tl c801tr (by decide +kernel) c801tl_closed c801tr_closed
noncomputable def c801 : VerifiedNonhalting4 := ⟨c801M,
  GhostNGram.check_neverHalts c801M c801S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c801t_closed)⟩
noncomputable def c802M : Machine 4 := unpackMachine4 750609377
noncomputable def c802tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffc3f30f3c033000c0c30f0c0f30
noncomputable def c802tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33340c10337ccc0c30f0cfc33fcc
noncomputable def c802tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15372) c802tll c802tlr
noncomputable def c802trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cfbc3e0cf803e3f37fcd00c8c3e
noncomputable def c802trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcfcf33fcff3330cfc333ccccf3
noncomputable def c802tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16190) c802trl c802trr
noncomputable def c802t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c802tl c802tr
noncomputable def c802S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c802t⟩
theorem c802tll_closed : every (GhostNGram.checkLocal c802M c802S 1) c802tll.values = true := by
  decide +kernel
theorem c802tlr_closed : every (GhostNGram.checkLocal c802M c802S 1) c802tlr.values = true := by
  decide +kernel
theorem c802tl_closed : every (GhostNGram.checkLocal c802M c802S 1) c802tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15372) c802tll c802tlr (by decide +kernel) c802tll_closed c802tlr_closed
theorem c802trl_closed : every (GhostNGram.checkLocal c802M c802S 1) c802trl.values = true := by
  decide +kernel
theorem c802trr_closed : every (GhostNGram.checkLocal c802M c802S 1) c802trr.values = true := by
  decide +kernel
theorem c802tr_closed : every (GhostNGram.checkLocal c802M c802S 1) c802tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16190) c802trl c802trr (by decide +kernel) c802trl_closed c802trr_closed
theorem c802t_closed : every (GhostNGram.checkLocal c802M c802S 1) c802t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c802tl c802tr (by decide +kernel) c802tl_closed c802tr_closed
noncomputable def c802 : VerifiedNonhalting4 := ⟨c802M,
  GhostNGram.check_neverHalts c802M c802S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c802t_closed)⟩
noncomputable def c803M : Machine 4 := unpackMachine4 750769377
noncomputable def c803tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xc33400c1cc034f301fc0043301fcc07300130c33c30cf003000303c0c0c00c00c30f001
noncomputable def c803tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3033f03c8003eff0cb3c323f0c8c0f2030c8f032fc0c83032300cbc032cc0c83c32
noncomputable def c803t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209101) c803tl c803tr
noncomputable def c803S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 7 3 2 0x3f3f30fc300), c803t⟩
theorem c803tl_closed : every (GhostNGram.checkLocal c803M c803S 2) c803tl.values = true := by
  decide +kernel
theorem c803tr_closed : every (GhostNGram.checkLocal c803M c803S 2) c803tr.values = true := by
  decide +kernel
theorem c803t_closed : every (GhostNGram.checkLocal c803M c803S 2) c803t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209101) c803tl c803tr (by decide +kernel) c803tl_closed c803tr_closed
noncomputable def c803 : VerifiedNonhalting4 := ⟨c803M,
  GhostNGram.check_neverHalts c803M c803S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c803t_closed)⟩
noncomputable def c804M : Machine 4 := unpackMachine4 751089377
noncomputable def c804tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfcd3337ccdff33f0cf3300c10c33ff0f033f3000c3c30f3c0f0c
noncomputable def c804tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff3f3ccff3fccfc333ccccf3fcf833e3cf8c3e00c803ef0f8c33
noncomputable def c804t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16333) c804tl c804tr
noncomputable def c804S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c804t⟩
theorem c804tl_closed : every (GhostNGram.checkLocal c804M c804S 1) c804tl.values = true := by
  decide +kernel
theorem c804tr_closed : every (GhostNGram.checkLocal c804M c804S 1) c804tr.values = true := by
  decide +kernel
theorem c804t_closed : every (GhostNGram.checkLocal c804M c804S 1) c804t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16333) c804tl c804tr (by decide +kernel) c804tl_closed c804tr_closed
noncomputable def c804 : VerifiedNonhalting4 := ⟨c804M,
  GhostNGram.check_neverHalts c804M c804S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c804t_closed)⟩
noncomputable def c805M : Machine 4 := unpackMachine4 751569377
noncomputable def c805tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfcd3337ccdff33f0cf3300c10c33ff0f033f3000c3c30f3c0f0c
noncomputable def c805tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff3f3ccff3fccfc333ccccf3fcf833e3cf8c3e00c803ef0f8c33
noncomputable def c805t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16333) c805tl c805tr
noncomputable def c805S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c805t⟩
theorem c805tl_closed : every (GhostNGram.checkLocal c805M c805S 1) c805tl.values = true := by
  decide +kernel
theorem c805tr_closed : every (GhostNGram.checkLocal c805M c805S 1) c805tr.values = true := by
  decide +kernel
theorem c805t_closed : every (GhostNGram.checkLocal c805M c805S 1) c805t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16333) c805tl c805tr (by decide +kernel) c805tl_closed c805tr_closed
noncomputable def c805 : VerifiedNonhalting4 := ⟨c805M,
  GhostNGram.check_neverHalts c805M c805S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c805t_closed)⟩
noncomputable def c806M : Machine 4 := unpackMachine4 751729377
noncomputable def c806tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff37ccd3f340c1f333fcc3334f0cf03030cf3c0030f0c3f30ffc3f0c
noncomputable def c806tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffcfcf33fcff33f0ccf3333cff3e0cf8f3e30f80f20fc803ef0f8c33
noncomputable def c806t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c806tl c806tr
noncomputable def c806S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c806t⟩
theorem c806tl_closed : every (GhostNGram.checkLocal c806M c806S 1) c806tl.values = true := by
  decide +kernel
theorem c806tr_closed : every (GhostNGram.checkLocal c806M c806S 1) c806tr.values = true := by
  decide +kernel
theorem c806t_closed : every (GhostNGram.checkLocal c806M c806S 1) c806t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c806tl c806tr (by decide +kernel) c806tl_closed c806tr_closed
noncomputable def c806 : VerifiedNonhalting4 := ⟨c806M,
  GhostNGram.check_neverHalts c806M c806S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c806t_closed)⟩
noncomputable def c807M : Machine 4 := unpackMachine4 751889377
noncomputable def c807tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3f34ccdf337fccfc33ccc030430c3033c0cf3c0030f0c3f30ffc0f0c
noncomputable def c807tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffcfcf33fcc0f33ccff3333ccc333cfbf3ef0f803200f8c3e0cfbc33
noncomputable def c807t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16333) c807tl c807tr
noncomputable def c807S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c807t⟩
theorem c807tl_closed : every (GhostNGram.checkLocal c807M c807S 1) c807tl.values = true := by
  decide +kernel
theorem c807tr_closed : every (GhostNGram.checkLocal c807M c807S 1) c807tr.values = true := by
  decide +kernel
theorem c807t_closed : every (GhostNGram.checkLocal c807M c807S 1) c807t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16333) c807tl c807tr (by decide +kernel) c807tl_closed c807tr_closed
noncomputable def c807 : VerifiedNonhalting4 := ⟨c807M,
  GhostNGram.check_neverHalts c807M c807S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c807t_closed)⟩
noncomputable def c808M : Machine 4 := unpackMachine4 9708849397
noncomputable def c808tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cccff3030cffc3c0cfc30f30fcc3c3000c0c300cc3cf0
noncomputable def c808tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc0f3c3ccf330ccf333fcc03e0cf8ccd00340cd3f34033
noncomputable def c808t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c808tl c808tr
noncomputable def c808S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c808t⟩
theorem c808tl_closed : every (GhostNGram.checkLocal c808M c808S 1) c808tl.values = true := by
  decide +kernel
theorem c808tr_closed : every (GhostNGram.checkLocal c808M c808S 1) c808tr.values = true := by
  decide +kernel
theorem c808t_closed : every (GhostNGram.checkLocal c808M c808S 1) c808t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c808tl c808tr (by decide +kernel) c808tl_closed c808tr_closed
noncomputable def c808 : VerifiedNonhalting4 := ⟨c808M,
  GhostNGram.check_neverHalts c808M c808S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c808t_closed)⟩
noncomputable def c809M : Machine 4 := unpackMachine4 10988849397
noncomputable def c809tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cccff3030cffc3c0cfc30f30fcc3c3000c0c300cc3cf0
noncomputable def c809tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x303cf0f3ccccf33fcc33e00ccfcd0334ccd00f8c33
noncomputable def c809t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c809tl c809tr
noncomputable def c809S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c809t⟩
theorem c809tl_closed : every (GhostNGram.checkLocal c809M c809S 1) c809tl.values = true := by
  decide +kernel
theorem c809tr_closed : every (GhostNGram.checkLocal c809M c809S 1) c809tr.values = true := by
  decide +kernel
theorem c809t_closed : every (GhostNGram.checkLocal c809M c809S 1) c809t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c809tl c809tr (by decide +kernel) c809tl_closed c809tr_closed
noncomputable def c809 : VerifiedNonhalting4 := ⟨c809M,
  GhostNGram.check_neverHalts c809M c809S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c809t_closed)⟩
noncomputable def c810M : Machine 4 := unpackMachine4 23788849397
noncomputable def c810tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cccff3030cffc3c0cfc30f30fcc3c3000c0c300cc3cf0
noncomputable def c810tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3f3cfccf330ccf333fcc33e03f8fcd0334ccd00f8033
noncomputable def c810t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c810tl c810tr
noncomputable def c810S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c810t⟩
theorem c810tl_closed : every (GhostNGram.checkLocal c810M c810S 1) c810tl.values = true := by
  decide +kernel
theorem c810tr_closed : every (GhostNGram.checkLocal c810M c810S 1) c810tr.values = true := by
  decide +kernel
theorem c810t_closed : every (GhostNGram.checkLocal c810M c810S 1) c810t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c810tl c810tr (by decide +kernel) c810tl_closed c810tr_closed
noncomputable def c810 : VerifiedNonhalting4 := ⟨c810M,
  GhostNGram.check_neverHalts c810M c810S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c810t_closed)⟩
noncomputable def c811M : Machine 4 := unpackMachine4 748849437
noncomputable def c811tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f3cf3f033cffc3c3c3cf0cf0f3c033000c3c30fcc0ff0
noncomputable def c811tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ccff30cf8c333cccfcdff37ccd0304ccd0f3403e
noncomputable def c811t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c811tl c811tr
noncomputable def c811S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c811t⟩
theorem c811tl_closed : every (GhostNGram.checkLocal c811M c811S 1) c811tl.values = true := by
  decide +kernel
theorem c811tr_closed : every (GhostNGram.checkLocal c811M c811S 1) c811tr.values = true := by
  decide +kernel
theorem c811t_closed : every (GhostNGram.checkLocal c811M c811S 1) c811t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c811tl c811tr (by decide +kernel) c811tl_closed c811tr_closed
noncomputable def c811 : VerifiedNonhalting4 := ⟨c811M,
  GhostNGram.check_neverHalts c811M c811S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c811t_closed)⟩
noncomputable def c812M : Machine 4 := unpackMachine4 748849457
noncomputable def c812t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x303e30cccc1333403eccf00c100c3c300cf30c1
noncomputable def c812S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c812t⟩
theorem c812t_closed : every (GhostNGram.checkLocal c812M c812S 1) c812t.values = true := by
  decide +kernel
noncomputable def c812 : VerifiedNonhalting4 := ⟨c812M,
  GhostNGram.check_neverHalts c812M c812S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c812t_closed)⟩
noncomputable def c813M : Machine 4 := unpackMachine4 749009477
noncomputable def c813t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc3300fb03e3008cc13334cc2030433cccf3c3000c3030c0f30c1
noncomputable def c813S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c813t⟩
theorem c813t_closed : every (GhostNGram.checkLocal c813M c813S 1) c813t.values = true := by
  decide +kernel
noncomputable def c813 : VerifiedNonhalting4 := ⟨c813M,
  GhostNGram.check_neverHalts c813M c813S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c813t_closed)⟩
noncomputable def c814M : Machine 4 := unpackMachine4 749169477
noncomputable def c814tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3fc3000cc33c30c30c03c303f0c0f030fc0c03030000c30030cc0c00c30
noncomputable def c814tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3c33c0ccf0033c3c0f0fc3cc0cf3f3303c3c33330f0cc033303ccc0fcf0
noncomputable def c814tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197424) c814tlll c814tllr
noncomputable def c814tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc1c0304030103007cc01f0c07cf3c000040f3c3ccf3f33cc3cf3c001
noncomputable def c814tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x30d30c34cc0df00340c0df3037fcc100037ccc1033070cc13f304c00d
noncomputable def c814tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245953) c814tlrl c814tlrr
noncomputable def c814tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209724) c814tll c814tlr
noncomputable def c814trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3cccd0f3370ccdfc3340ccd3333430cdcc334c0cd0033700cdf0334f0cd
noncomputable def c814trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x30302fcc0bfc020300b0c0200c080002c000833cd3f337fccdccf37f002
noncomputable def c814trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212173) c814trll c814trlr
noncomputable def c814trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33c2ccf08fcc20f30b3cc2ff30bf0c20330b30c2c030830c23c30b0cc2
noncomputable def c814trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3cf3cf3cc30f30f0cc3333cc3cf033ef0cfb0c3ec00f80c3e00cf83033
noncomputable def c814trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62) c814trrl c814trrr
noncomputable def c814tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 194) c814trl c814trr
noncomputable def c814t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246541) c814tl c814tr
noncomputable def c814S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30ccc00), (unpackWindows 7 3 2 0x3f3f30fcc00), c814t⟩
theorem c814tlll_closed : every (GhostNGram.checkLocal c814M c814S 2) c814tlll.values = true := by
  decide +kernel
theorem c814tllr_closed : every (GhostNGram.checkLocal c814M c814S 2) c814tllr.values = true := by
  decide +kernel
theorem c814tll_closed : every (GhostNGram.checkLocal c814M c814S 2) c814tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197424) c814tlll c814tllr (by decide +kernel) c814tlll_closed c814tllr_closed
theorem c814tlrl_closed : every (GhostNGram.checkLocal c814M c814S 2) c814tlrl.values = true := by
  decide +kernel
theorem c814tlrr_closed : every (GhostNGram.checkLocal c814M c814S 2) c814tlrr.values = true := by
  decide +kernel
theorem c814tlr_closed : every (GhostNGram.checkLocal c814M c814S 2) c814tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245953) c814tlrl c814tlrr (by decide +kernel) c814tlrl_closed c814tlrr_closed
theorem c814tl_closed : every (GhostNGram.checkLocal c814M c814S 2) c814tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209724) c814tll c814tlr (by decide +kernel) c814tll_closed c814tlr_closed
theorem c814trll_closed : every (GhostNGram.checkLocal c814M c814S 2) c814trll.values = true := by
  decide +kernel
theorem c814trlr_closed : every (GhostNGram.checkLocal c814M c814S 2) c814trlr.values = true := by
  decide +kernel
theorem c814trl_closed : every (GhostNGram.checkLocal c814M c814S 2) c814trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212173) c814trll c814trlr (by decide +kernel) c814trll_closed c814trlr_closed
theorem c814trrl_closed : every (GhostNGram.checkLocal c814M c814S 2) c814trrl.values = true := by
  decide +kernel
theorem c814trrr_closed : every (GhostNGram.checkLocal c814M c814S 2) c814trrr.values = true := by
  decide +kernel
theorem c814trr_closed : every (GhostNGram.checkLocal c814M c814S 2) c814trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62) c814trrl c814trrr (by decide +kernel) c814trrl_closed c814trrr_closed
theorem c814tr_closed : every (GhostNGram.checkLocal c814M c814S 2) c814tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 194) c814trl c814trr (by decide +kernel) c814trl_closed c814trr_closed
theorem c814t_closed : every (GhostNGram.checkLocal c814M c814S 2) c814t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246541) c814tl c814tr (by decide +kernel) c814tl_closed c814tr_closed
noncomputable def c814 : VerifiedNonhalting4 := ⟨c814M,
  GhostNGram.check_neverHalts c814M c814S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c814t_closed)⟩
noncomputable def c815M : Machine 4 := unpackMachine4 749329477
noncomputable def c815t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x303e30ccccd330803eccf00c100c3c300cf30c1
noncomputable def c815S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c815t⟩
theorem c815t_closed : every (GhostNGram.checkLocal c815M c815S 1) c815t.values = true := by
  decide +kernel
noncomputable def c815 : VerifiedNonhalting4 := ⟨c815M,
  GhostNGram.check_neverHalts c815M c815S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c815t_closed)⟩
noncomputable def c816M : Machine 4 := unpackMachine4 749809477
noncomputable def c816t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30cccc200f80c100c3c300cf0ccd
noncomputable def c816S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c816t⟩
theorem c816t_closed : every (GhostNGram.checkLocal c816M c816S 1) c816t.values = true := by
  decide +kernel
noncomputable def c816 : VerifiedNonhalting4 := ⟨c816M,
  GhostNGram.check_neverHalts c816M c816S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c816t_closed)⟩
noncomputable def c817M : Machine 4 := unpackMachine4 749969477
noncomputable def c817tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x304030d00cf0f3f03ffc00f3c3c3c0f3303fcc00c30000c0f0303f0c0fcf0
noncomputable def c817tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcccc3f330c0cc003e030f83c330cf0830c20f30833cd0c3343ccd0ff343fc2
noncomputable def c817t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3853) c817tl c817tr
noncomputable def c817S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c817t⟩
theorem c817tl_closed : every (GhostNGram.checkLocal c817M c817S 2) c817tl.values = true := by
  decide +kernel
theorem c817tr_closed : every (GhostNGram.checkLocal c817M c817S 2) c817tr.values = true := by
  decide +kernel
theorem c817t_closed : every (GhostNGram.checkLocal c817M c817S 2) c817t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3853) c817tl c817tr (by decide +kernel) c817tl_closed c817tr_closed
noncomputable def c817 : VerifiedNonhalting4 := ⟨c817M,
  GhostNGram.check_neverHalts c817M c817S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c817t_closed)⟩
noncomputable def c818M : Machine 4 := unpackMachine4 750129477
noncomputable def c818tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c0233080c13337ccd0cf0f3c00c3c30f0f3f3c
noncomputable def c818tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3ccc33f0cccf30cf8f3e00f8c3ef0fbf3e
noncomputable def c818t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15554) c818tl c818tr
noncomputable def c818S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c818t⟩
theorem c818tl_closed : every (GhostNGram.checkLocal c818M c818S 1) c818tl.values = true := by
  decide +kernel
theorem c818tr_closed : every (GhostNGram.checkLocal c818M c818S 1) c818tr.values = true := by
  decide +kernel
theorem c818t_closed : every (GhostNGram.checkLocal c818M c818S 1) c818t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15554) c818tl c818tr (by decide +kernel) c818tl_closed c818tr_closed
noncomputable def c818 : VerifiedNonhalting4 := ⟨c818M,
  GhostNGram.check_neverHalts c818M c818S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c818t_closed)⟩
noncomputable def c819M : Machine 4 := unpackMachine4 750609477
noncomputable def c819t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf8c3333cbccdf0cbcf20304f3cfcf3c3c00c3c300cf0ccd
noncomputable def c819S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c819t⟩
theorem c819t_closed : every (GhostNGram.checkLocal c819M c819S 1) c819t.values = true := by
  decide +kernel
noncomputable def c819 : VerifiedNonhalting4 := ⟨c819M,
  GhostNGram.check_neverHalts c819M c819S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c819t_closed)⟩
noncomputable def c820M : Machine 4 := unpackMachine4 750769477
noncomputable def c820tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf004f3cfcf0c01f0f033c00c3c3030f333c
noncomputable def c820tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30cccf2f3c803ef337032c307c0d3337c32
noncomputable def c820t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c820tl c820tr
noncomputable def c820S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c820t⟩
theorem c820tl_closed : every (GhostNGram.checkLocal c820M c820S 1) c820tl.values = true := by
  decide +kernel
theorem c820tr_closed : every (GhostNGram.checkLocal c820M c820S 1) c820tr.values = true := by
  decide +kernel
theorem c820t_closed : every (GhostNGram.checkLocal c820M c820S 1) c820t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c820tl c820tr (by decide +kernel) c820tl_closed c820tr_closed
noncomputable def c820 : VerifiedNonhalting4 := ⟨c820M,
  GhostNGram.check_neverHalts c820M c820S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c820t_closed)⟩
noncomputable def c821M : Machine 4 := unpackMachine4 750929477
noncomputable def c821t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30cfc3300f8cf2f3cbc3e3337f3c030433c00c3c303cf3ccd
noncomputable def c821S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c821t⟩
theorem c821t_closed : every (GhostNGram.checkLocal c821M c821S 1) c821t.values = true := by
  decide +kernel
noncomputable def c821 : VerifiedNonhalting4 := ⟨c821M,
  GhostNGram.check_neverHalts c821M c821S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c821t_closed)⟩
noncomputable def c822M : Machine 4 := unpackMachine4 748849497
noncomputable def c822t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33cfcf330cfccd00fbc330304f3cfcf3c3c00c3c300cf0ccd
noncomputable def c822S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c822t⟩
theorem c822t_closed : every (GhostNGram.checkLocal c822M c822S 1) c822t.values = true := by
  decide +kernel
noncomputable def c822 : VerifiedNonhalting4 := ⟨c822M,
  GhostNGram.check_neverHalts c822M c822S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c822t_closed)⟩
noncomputable def c823M : Machine 4 := unpackMachine4 3308849537
noncomputable def c823tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x112000e4754e4800391da2543945ae00000003201000128b480400200728a44a9c01ca291c93800018000000000600893800018000003945a408950e516b8
noncomputable def c823tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x11201c951d3448072547a26839452d8044800038353920000e0d2a7000048e000839452da89500037494d1328b68a489500037490008000123889a0e514b6
noncomputable def c823t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 18465610281) c823tl c823tr
noncomputable def c823S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0xe439440018000), (unpackWindows 10 3 5 0x289a11344a9d44a88952689539202240020000), c823t⟩
theorem c823tl_closed : every (GhostNGram.checkLocal c823M c823S 2) c823tl.values = true := by
  decide +kernel
theorem c823tr_closed : every (GhostNGram.checkLocal c823M c823S 2) c823tr.values = true := by
  decide +kernel
theorem c823t_closed : every (GhostNGram.checkLocal c823M c823S 2) c823t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 18465610281) c823tl c823tr (by decide +kernel) c823tl_closed c823tr_closed
noncomputable def c823 : VerifiedNonhalting4 := ⟨c823M,
  GhostNGram.check_neverHalts c823M c823S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c823t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part120
