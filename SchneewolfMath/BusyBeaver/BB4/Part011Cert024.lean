import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part011
noncomputable def c712M : Machine 4 := unpackMachine4 856305487
noncomputable def c712tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0f403d30f40013cf3f3c0c04c3c3303cc03c000003003c00fc03c3c
noncomputable def c712tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3cfc33fcccccefc380cef33bcf2fcc80f2f0c8f3dfcf40320ccbc0e
noncomputable def c712t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c712tl c712tr
noncomputable def c712S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c712t⟩
theorem c712tl_closed : every (GhostNGram.checkLocal c712M c712S 1) c712tl.values = true := by
  decide +kernel
theorem c712tr_closed : every (GhostNGram.checkLocal c712M c712S 1) c712tr.values = true := by
  decide +kernel
theorem c712t_closed : every (GhostNGram.checkLocal c712M c712S 1) c712t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c712tl c712tr (by decide +kernel) c712tl_closed c712tr_closed
noncomputable def c712 : VerifiedNonhalting4 := ⟨c712M,
  GhostNGram.check_neverHalts c712M c712S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c712t_closed)⟩
noncomputable def c713M : Machine 4 := unpackMachine4 859505487
noncomputable def c713tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3c3303cc030f0f000000c00f003f00
noncomputable def c713tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcf433d3cf4c3dfcf000100f7c3d
noncomputable def c713tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3900) c713tll c713tlr
noncomputable def c713trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03800e30380f2f0c8332fccbcf2
noncomputable def c713trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3cfc33fccccce3c3bf0e033bcce
noncomputable def c713tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 782) c713trl c713trr
noncomputable def c713t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c713tl c713tr
noncomputable def c713S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c713t⟩
theorem c713tll_closed : every (GhostNGram.checkLocal c713M c713S 1) c713tll.values = true := by
  decide +kernel
theorem c713tlr_closed : every (GhostNGram.checkLocal c713M c713S 1) c713tlr.values = true := by
  decide +kernel
theorem c713tl_closed : every (GhostNGram.checkLocal c713M c713S 1) c713tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3900) c713tll c713tlr (by decide +kernel) c713tll_closed c713tlr_closed
theorem c713trl_closed : every (GhostNGram.checkLocal c713M c713S 1) c713trl.values = true := by
  decide +kernel
theorem c713trr_closed : every (GhostNGram.checkLocal c713M c713S 1) c713trr.values = true := by
  decide +kernel
theorem c713tr_closed : every (GhostNGram.checkLocal c713M c713S 1) c713tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 782) c713trl c713trr (by decide +kernel) c713trl_closed c713trr_closed
theorem c713t_closed : every (GhostNGram.checkLocal c713M c713S 1) c713t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c713tl c713tr (by decide +kernel) c713tl_closed c713tr_closed
noncomputable def c713 : VerifiedNonhalting4 := ⟨c713M,
  GhostNGram.check_neverHalts c713M c713S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c713t_closed)⟩
noncomputable def c714M : Machine 4 := unpackMachine4 888305487
noncomputable def c714tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x20002aa50001b6dc8040006db97118cd6000aa7400880029d4000000004026b38000100011200004000000002201
noncomputable def c714tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x119800058b00015db6f18002576dcde001d5db7398000005589200222aedb363358000382000800012281198055dae
noncomputable def c714t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 115054393) c714tl c714tr
noncomputable def c714S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0xabb00ab5db40010000), (unpackWindows 5 3 5 0x233002319ac0020000), c714t⟩
theorem c714tl_closed : every (GhostNGram.checkLocal c714M c714S 2) c714tl.values = true := by
  decide +kernel
theorem c714tr_closed : every (GhostNGram.checkLocal c714M c714S 2) c714tr.values = true := by
  decide +kernel
theorem c714t_closed : every (GhostNGram.checkLocal c714M c714S 2) c714t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 115054393) c714tl c714tr (by decide +kernel) c714tl_closed c714tr_closed
noncomputable def c714 : VerifiedNonhalting4 := ⟨c714M,
  GhostNGram.check_neverHalts c714M c714S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c714t_closed)⟩
noncomputable def c715M : Machine 4 := unpackMachine4 2305905487
noncomputable def c715tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3007cfc000700130f3c3c00030003000cfc
noncomputable def c715tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf03ccf2f3cbc33c0c80f200f703d00cb0f2
noncomputable def c715t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15361) c715tl c715tr
noncomputable def c715S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c715t⟩
theorem c715tl_closed : every (GhostNGram.checkLocal c715M c715S 1) c715tl.values = true := by
  decide +kernel
theorem c715tr_closed : every (GhostNGram.checkLocal c715M c715S 1) c715tr.values = true := by
  decide +kernel
theorem c715t_closed : every (GhostNGram.checkLocal c715M c715S 1) c715t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15361) c715tl c715tr (by decide +kernel) c715tl_closed c715tr_closed
noncomputable def c715 : VerifiedNonhalting4 := ⟨c715M,
  GhostNGram.check_neverHalts c715M c715S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c715t_closed)⟩
noncomputable def c716M : Machine 4 := unpackMachine4 3585905487
noncomputable def c716tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc007cfc0007c3c0000c0030f0cfc
noncomputable def c716tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03fcf2f0cf0f2c0f403203c8cf2
noncomputable def c716t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c716tl c716tr
noncomputable def c716S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c716t⟩
theorem c716tl_closed : every (GhostNGram.checkLocal c716M c716S 1) c716tl.values = true := by
  decide +kernel
theorem c716tr_closed : every (GhostNGram.checkLocal c716M c716S 1) c716tr.values = true := by
  decide +kernel
theorem c716t_closed : every (GhostNGram.checkLocal c716M c716S 1) c716t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c716tl c716tr (by decide +kernel) c716tl_closed c716tr_closed
noncomputable def c716 : VerifiedNonhalting4 := ⟨c716M,
  GhostNGram.check_neverHalts c716M c716S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c716t_closed)⟩
noncomputable def c717M : Machine 4 := unpackMachine4 4865905487
noncomputable def c717tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3df3f0001c007c3c0000c0030f0cfc
noncomputable def c717tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03fcf2f0cf0f200cb03203c8cf2
noncomputable def c717t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12349) c717tl c717tr
noncomputable def c717S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c717t⟩
theorem c717tl_closed : every (GhostNGram.checkLocal c717M c717S 1) c717tl.values = true := by
  decide +kernel
theorem c717tr_closed : every (GhostNGram.checkLocal c717M c717S 1) c717tr.values = true := by
  decide +kernel
theorem c717t_closed : every (GhostNGram.checkLocal c717M c717S 1) c717t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12349) c717tl c717tr (by decide +kernel) c717tl_closed c717tr_closed
noncomputable def c717 : VerifiedNonhalting4 := ⟨c717M,
  GhostNGram.check_neverHalts c717M c717S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c717t_closed)⟩
noncomputable def c718M : Machine 4 := unpackMachine4 12545905487
noncomputable def c718t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c0f003cc0f00cc03203cbc330c04cfc00040c00000c0030f003d
noncomputable def c718S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c718t⟩
theorem c718t_closed : every (GhostNGram.checkLocal c718M c718S 1) c718t.values = true := by
  decide +kernel
noncomputable def c718 : VerifiedNonhalting4 := ⟨c718M,
  GhostNGram.check_neverHalts c718M c718S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c718t_closed)⟩
noncomputable def c719M : Machine 4 := unpackMachine4 16385905487
noncomputable def c719tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c01f3f0001c007c3c0000c0030f0cfc
noncomputable def c719tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3f33cbcf2f0cc0f2c0f4032c0cb0f2
noncomputable def c719t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c719tl c719tr
noncomputable def c719S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c719t⟩
theorem c719tl_closed : every (GhostNGram.checkLocal c719M c719S 1) c719tl.values = true := by
  decide +kernel
theorem c719tr_closed : every (GhostNGram.checkLocal c719M c719S 1) c719tr.values = true := by
  decide +kernel
theorem c719t_closed : every (GhostNGram.checkLocal c719M c719S 1) c719t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c719tl c719tr (by decide +kernel) c719tl_closed c719tr_closed
noncomputable def c719 : VerifiedNonhalting4 := ⟨c719M,
  GhostNGram.check_neverHalts c719M c719S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c719t_closed)⟩
noncomputable def c720M : Machine 4 := unpackMachine4 25345905487
noncomputable def c720tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc80010c0403d30f0cfc0000c000f00ffc
noncomputable def c720tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3fc3ff3fffc3f0fcbc330fcccff
noncomputable def c720t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c720tl c720tr
noncomputable def c720S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c720t⟩
theorem c720tl_closed : every (GhostNGram.checkLocal c720M c720S 1) c720tl.values = true := by
  decide +kernel
theorem c720tr_closed : every (GhostNGram.checkLocal c720M c720S 1) c720tr.values = true := by
  decide +kernel
theorem c720t_closed : every (GhostNGram.checkLocal c720M c720S 1) c720t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c720tl c720tr (by decide +kernel) c720tl_closed c720tr_closed
noncomputable def c720 : VerifiedNonhalting4 := ⟨c720M,
  GhostNGram.check_neverHalts c720M c720S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c720t_closed)⟩
noncomputable def c721M : Machine 4 := unpackMachine4 1099505487
noncomputable def c721t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3bc3303c800e033803d33f4c3c0000c000004032
noncomputable def c721S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c721t⟩
theorem c721t_closed : every (GhostNGram.checkLocal c721M c721S 1) c721t.values = true := by
  decide +kernel
noncomputable def c721 : VerifiedNonhalting4 := ⟨c721M,
  GhostNGram.check_neverHalts c721M c721S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c721t_closed)⟩
noncomputable def c722M : Machine 4 := unpackMachine4 1109105487
noncomputable def c722tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf4c3c3cf00013c00cc00000c000c00fc0
noncomputable def c722tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffcfc33fccfcf30cc80f233f4ffd00c83ce
noncomputable def c722t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c722tl c722tr
noncomputable def c722S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c722t⟩
theorem c722tl_closed : every (GhostNGram.checkLocal c722M c722S 1) c722tl.values = true := by
  decide +kernel
theorem c722tr_closed : every (GhostNGram.checkLocal c722M c722S 1) c722tr.values = true := by
  decide +kernel
theorem c722t_closed : every (GhostNGram.checkLocal c722M c722S 1) c722t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c722tl c722tr (by decide +kernel) c722tl_closed c722tr_closed
noncomputable def c722 : VerifiedNonhalting4 := ⟨c722M,
  GhostNGram.check_neverHalts c722M c722S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c722t_closed)⟩
noncomputable def c723M : Machine 4 := unpackMachine4 1115505487
noncomputable def c723tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf4f3c000403d3300fc00000c003c00c3c
noncomputable def c723tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff3f0cff33f3cc0f23ff40320cc83ce
noncomputable def c723t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c723tl c723tr
noncomputable def c723S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c723t⟩
theorem c723tl_closed : every (GhostNGram.checkLocal c723M c723S 1) c723tl.values = true := by
  decide +kernel
theorem c723tr_closed : every (GhostNGram.checkLocal c723M c723S 1) c723tr.values = true := by
  decide +kernel
theorem c723t_closed : every (GhostNGram.checkLocal c723M c723S 1) c723t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c723tl c723tr (by decide +kernel) c723tl_closed c723tr_closed
noncomputable def c723 : VerifiedNonhalting4 := ⟨c723M,
  GhostNGram.check_neverHalts c723M c723S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c723t_closed)⟩
noncomputable def c724M : Machine 4 := unpackMachine4 1118705487
noncomputable def c724tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcf4cfd00040c100f4fc030f0f000000c003300f3c
noncomputable def c724tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3cfff3f0cc333fccc30e0f380f200c83320038033
noncomputable def c724t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c724tl c724tr
noncomputable def c724S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c724t⟩
theorem c724tl_closed : every (GhostNGram.checkLocal c724M c724S 1) c724tl.values = true := by
  decide +kernel
theorem c724tr_closed : every (GhostNGram.checkLocal c724M c724S 1) c724tr.values = true := by
  decide +kernel
theorem c724t_closed : every (GhostNGram.checkLocal c724M c724S 1) c724t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c724tl c724tr (by decide +kernel) c724tl_closed c724tr_closed
noncomputable def c724 : VerifiedNonhalting4 := ⟨c724M,
  GhostNGram.check_neverHalts c724M c724S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c724t_closed)⟩
noncomputable def c725M : Machine 4 := unpackMachine4 1128305487
noncomputable def c725t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0cc03203c83fe000403d0000c0030f0cfd
noncomputable def c725S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c725t⟩
theorem c725t_closed : every (GhostNGram.checkLocal c725M c725S 1) c725t.values = true := by
  decide +kernel
noncomputable def c725 : VerifiedNonhalting4 := ⟨c725M,
  GhostNGram.check_neverHalts c725M c725S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c725t_closed)⟩
noncomputable def c726M : Machine 4 := unpackMachine4 1131505487
noncomputable def c726tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfd00c8c3df0f4cfd30f00010000c00f00003d
noncomputable def c726tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0cc3fe3ffbffe03f8cfe03c8c3ef0fbcfe
noncomputable def c726t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c726tl c726tr
noncomputable def c726S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c726t⟩
theorem c726tl_closed : every (GhostNGram.checkLocal c726M c726S 1) c726tl.values = true := by
  decide +kernel
theorem c726tr_closed : every (GhostNGram.checkLocal c726M c726S 1) c726tr.values = true := by
  decide +kernel
theorem c726t_closed : every (GhostNGram.checkLocal c726M c726S 1) c726t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c726tl c726tr (by decide +kernel) c726tl_closed c726tr_closed
noncomputable def c726 : VerifiedNonhalting4 := ⟨c726M,
  GhostNGram.check_neverHalts c726M c726S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c726t_closed)⟩
noncomputable def c727M : Machine 4 := unpackMachine4 1144305487
noncomputable def c727t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xffbc3300c80f203f83c100f4c3c0000c000004cfd
noncomputable def c727S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c727t⟩
theorem c727t_closed : every (GhostNGram.checkLocal c727M c727S 1) c727t.values = true := by
  decide +kernel
noncomputable def c727 : VerifiedNonhalting4 := ⟨c727M,
  GhostNGram.check_neverHalts c727M c727S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c727t_closed)⟩
noncomputable def c728M : Machine 4 := unpackMachine4 1150705487
noncomputable def c728t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c330fcc0fe00c80f20ff83c100f4c3c0000c000004cfd
noncomputable def c728S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c728t⟩
theorem c728t_closed : every (GhostNGram.checkLocal c728M c728S 1) c728t.values = true := by
  decide +kernel
noncomputable def c728 : VerifiedNonhalting4 := ⟨c728M,
  GhostNGram.check_neverHalts c728M c728S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c728t_closed)⟩
noncomputable def c729M : Machine 4 := unpackMachine4 1173105487
noncomputable def c729tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf433d0cf0f3c0004cc03f003000000c003c00c3c
noncomputable def c729tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff3ffcff3333cfcf30f38fce0cc80f2333bc33
noncomputable def c729t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c729tl c729tr
noncomputable def c729S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c729t⟩
theorem c729tl_closed : every (GhostNGram.checkLocal c729M c729S 1) c729tl.values = true := by
  decide +kernel
theorem c729tr_closed : every (GhostNGram.checkLocal c729M c729S 1) c729tr.values = true := by
  decide +kernel
theorem c729t_closed : every (GhostNGram.checkLocal c729M c729S 1) c729t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c729tl c729tr (by decide +kernel) c729tl_closed c729tr_closed
noncomputable def c729 : VerifiedNonhalting4 := ⟨c729M,
  GhostNGram.check_neverHalts c729M c729S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c729t_closed)⟩
noncomputable def c730M : Machine 4 := unpackMachine4 1176305487
noncomputable def c730tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3d30f0f3c0004cc00000c003c00fc0
noncomputable def c730tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff3f0cff33f3cccce00c833203c8fce
noncomputable def c730t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c730tl c730tr
noncomputable def c730S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c730t⟩
theorem c730tl_closed : every (GhostNGram.checkLocal c730M c730S 1) c730tl.values = true := by
  decide +kernel
theorem c730tr_closed : every (GhostNGram.checkLocal c730M c730S 1) c730tr.values = true := by
  decide +kernel
theorem c730t_closed : every (GhostNGram.checkLocal c730M c730S 1) c730t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c730tl c730tr (by decide +kernel) c730tl_closed c730tr_closed
noncomputable def c730 : VerifiedNonhalting4 := ⟨c730M,
  GhostNGram.check_neverHalts c730M c730S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c730t_closed)⟩
noncomputable def c731M : Machine 4 := unpackMachine4 1179505487
noncomputable def c731tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf4f3c000403d3300fc00000c003c00c3c
noncomputable def c731tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff3f0cff33f3cccce0cc80f20c38fce
noncomputable def c731t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c731tl c731tr
noncomputable def c731S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c731t⟩
theorem c731tl_closed : every (GhostNGram.checkLocal c731M c731S 1) c731tl.values = true := by
  decide +kernel
theorem c731tr_closed : every (GhostNGram.checkLocal c731M c731S 1) c731tr.values = true := by
  decide +kernel
theorem c731t_closed : every (GhostNGram.checkLocal c731M c731S 1) c731t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c731tl c731tr (by decide +kernel) c731tl_closed c731tr_closed
noncomputable def c731 : VerifiedNonhalting4 := ⟨c731M,
  GhostNGram.check_neverHalts c731M c731S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c731t_closed)⟩
noncomputable def c732M : Machine 4 := unpackMachine4 8897905487
noncomputable def c732tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf433d0cf0f3c0004cc03f003000000c003c00c3c
noncomputable def c732tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cf3f3cff3ffccccffccccf30cc80f2f0cfcf3
noncomputable def c732t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c732tl c732tr
noncomputable def c732S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c732t⟩
theorem c732tl_closed : every (GhostNGram.checkLocal c732M c732S 1) c732tl.values = true := by
  decide +kernel
theorem c732tr_closed : every (GhostNGram.checkLocal c732M c732S 1) c732tr.values = true := by
  decide +kernel
theorem c732t_closed : every (GhostNGram.checkLocal c732M c732S 1) c732t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c732tl c732tr (by decide +kernel) c732tl_closed c732tr_closed
noncomputable def c732 : VerifiedNonhalting4 := ⟨c732M,
  GhostNGram.check_neverHalts c732M c732S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c732t_closed)⟩
noncomputable def c733M : Machine 4 := unpackMachine4 10177905487
noncomputable def c733tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3d30f0f3c0004cc00000c003c00fc0
noncomputable def c733tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcff3cfff3333fc3300c833203cbf33
noncomputable def c733t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c733tl c733tr
noncomputable def c733S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c733t⟩
theorem c733tl_closed : every (GhostNGram.checkLocal c733M c733S 1) c733tl.values = true := by
  decide +kernel
theorem c733tr_closed : every (GhostNGram.checkLocal c733M c733S 1) c733tr.values = true := by
  decide +kernel
theorem c733t_closed : every (GhostNGram.checkLocal c733M c733S 1) c733t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c733tl c733tr (by decide +kernel) c733tl_closed c733tr_closed
noncomputable def c733 : VerifiedNonhalting4 := ⟨c733M,
  GhostNGram.check_neverHalts c733M c733S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c733t_closed)⟩
noncomputable def c734M : Machine 4 := unpackMachine4 21697905487
noncomputable def c734t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33fc03203cbc330ff00010000c0030f003d
noncomputable def c734S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c734t⟩
theorem c734t_closed : every (GhostNGram.checkLocal c734M c734S 1) c734t.values = true := by
  decide +kernel
noncomputable def c734 : VerifiedNonhalting4 := ⟨c734M,
  GhostNGram.check_neverHalts c734M c734S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c734t_closed)⟩
noncomputable def c735M : Machine 4 := unpackMachine4 2177905587
noncomputable def c735tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc0f4032f007001300403df0f303c30f0c00000300000f0001
noncomputable def c735tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333fccf033cc0ff03f0cf33cc0f3c3cccf203cb0f2f3cbcf3
noncomputable def c735t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c735tl c735tr
noncomputable def c735S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c735t⟩
theorem c735tl_closed : every (GhostNGram.checkLocal c735M c735S 1) c735tl.values = true := by
  decide +kernel
theorem c735tr_closed : every (GhostNGram.checkLocal c735M c735S 1) c735tr.values = true := by
  decide +kernel
theorem c735t_closed : every (GhostNGram.checkLocal c735M c735S 1) c735t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c735tl c735tr (by decide +kernel) c735tl_closed c735tr_closed
noncomputable def c735 : VerifiedNonhalting4 := ⟨c735M,
  GhostNGram.check_neverHalts c735M c735S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c735t_closed)⟩
noncomputable def c736M : Machine 4 := unpackMachine4 5889905587
noncomputable def c736tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc8c0100f703df0f00010000c0030f3001
noncomputable def c736tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccfc03c0cfc33c03303cb0f233c800f
noncomputable def c736t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c736tl c736tr
noncomputable def c736S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c736t⟩
theorem c736tl_closed : every (GhostNGram.checkLocal c736M c736S 1) c736tl.values = true := by
  decide +kernel
theorem c736tr_closed : every (GhostNGram.checkLocal c736M c736S 1) c736tr.values = true := by
  decide +kernel
theorem c736t_closed : every (GhostNGram.checkLocal c736M c736S 1) c736t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c736tl c736tr (by decide +kernel) c736tl_closed c736tr_closed
noncomputable def c736 : VerifiedNonhalting4 := ⟨c736M,
  GhostNGram.check_neverHalts c736M c736S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c736t_closed)⟩
noncomputable def c737M : Machine 4 := unpackMachine4 16645105587
noncomputable def c737tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3dc0f70013007c0130f3c3c00030003000001
noncomputable def c737tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfff3ffc0e03ff0ff33cbcf2c0c80f2c3c8c0e
noncomputable def c737t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c737tl c737tr
noncomputable def c737S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c737t⟩
theorem c737tl_closed : every (GhostNGram.checkLocal c737M c737S 1) c737tl.values = true := by
  decide +kernel
theorem c737tr_closed : every (GhostNGram.checkLocal c737M c737S 1) c737tr.values = true := by
  decide +kernel
theorem c737t_closed : every (GhostNGram.checkLocal c737M c737S 1) c737t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c737tl c737tr (by decide +kernel) c737tl_closed c737tr_closed
noncomputable def c737 : VerifiedNonhalting4 := ⟨c737M,
  GhostNGram.check_neverHalts c737M c737S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c737t_closed)⟩
noncomputable def c738M : Machine 4 := unpackMachine4 17985905587
noncomputable def c738tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0f40323007c0100f7c3c0004c00000300030f3001
noncomputable def c738tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfff3ffc3f03ff0fff3cbc0303cb0f233c8c3f
noncomputable def c738t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c738tl c738tr
noncomputable def c738S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c738t⟩
theorem c738tl_closed : every (GhostNGram.checkLocal c738M c738S 1) c738tl.values = true := by
  decide +kernel
theorem c738tr_closed : every (GhostNGram.checkLocal c738M c738S 1) c738tr.values = true := by
  decide +kernel
theorem c738t_closed : every (GhostNGram.checkLocal c738M c738S 1) c738t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c738tl c738tr (by decide +kernel) c738tl_closed c738tr_closed
noncomputable def c738 : VerifiedNonhalting4 := ⟨c738M,
  GhostNGram.check_neverHalts c738M c738S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c738t_closed)⟩
noncomputable def c739M : Machine 4 := unpackMachine4 18049905587
noncomputable def c739tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c803dc0f4032f0f00010000c0030f3001
noncomputable def c739tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cff03ff0ff33fcc3f33cbcf2f00fc3f
noncomputable def c739t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c739tl c739tr
noncomputable def c739S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c739t⟩
theorem c739tl_closed : every (GhostNGram.checkLocal c739M c739S 1) c739tl.values = true := by
  decide +kernel
theorem c739tr_closed : every (GhostNGram.checkLocal c739M c739S 1) c739tr.values = true := by
  decide +kernel
theorem c739t_closed : every (GhostNGram.checkLocal c739M c739S 1) c739t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c739tl c739tr (by decide +kernel) c739tl_closed c739tr_closed
noncomputable def c739 : VerifiedNonhalting4 := ⟨c739M,
  GhostNGram.check_neverHalts c739M c739S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c739t_closed)⟩
noncomputable def c740M : Machine 4 := unpackMachine4 18113905587
noncomputable def c740tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0c803dc0f4032f0f00010000c0030f3001
noncomputable def c740tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3fc0ffc3fccfff00cc3fc3c8cf2f3cbc3f
noncomputable def c740t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c740tl c740tr
noncomputable def c740S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c740t⟩
theorem c740tl_closed : every (GhostNGram.checkLocal c740M c740S 1) c740tl.values = true := by
  decide +kernel
theorem c740tr_closed : every (GhostNGram.checkLocal c740M c740S 1) c740tr.values = true := by
  decide +kernel
theorem c740t_closed : every (GhostNGram.checkLocal c740M c740S 1) c740t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c740tl c740tr (by decide +kernel) c740tl_closed c740tr_closed
noncomputable def c740 : VerifiedNonhalting4 := ⟨c740M,
  GhostNGram.check_neverHalts c740M c740S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c740t_closed)⟩
noncomputable def c741M : Machine 4 := unpackMachine4 18305905587
noncomputable def c741t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fc0f2f00cc3f000403d0000c0030f0032
noncomputable def c741S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c741t⟩
theorem c741t_closed : every (GhostNGram.checkLocal c741M c741S 1) c741t.values = true := by
  decide +kernel
noncomputable def c741 : VerifiedNonhalting4 := ⟨c741M,
  GhostNGram.check_neverHalts c741M c741S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c741t_closed)⟩
noncomputable def c742M : Machine 4 := unpackMachine4 18689905587
noncomputable def c742tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x32c0cbc0100f703df0f00010000c0030f3001
noncomputable def c742tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3fc0ffc3fccfff0ccc3fc3c8cf2f3cbc3f
noncomputable def c742t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c742tl c742tr
noncomputable def c742S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c742t⟩
theorem c742tl_closed : every (GhostNGram.checkLocal c742M c742S 1) c742tl.values = true := by
  decide +kernel
theorem c742tr_closed : every (GhostNGram.checkLocal c742M c742S 1) c742tr.values = true := by
  decide +kernel
theorem c742t_closed : every (GhostNGram.checkLocal c742M c742S 1) c742t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c742tl c742tr (by decide +kernel) c742tl_closed c742tr_closed
noncomputable def c742 : VerifiedNonhalting4 := ⟨c742M,
  GhostNGram.check_neverHalts c742M c742S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c742t_closed)⟩
noncomputable def c743M : Machine 4 := unpackMachine4 18945905587
noncomputable def c743tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf2000403d00c8cfc0000c0030f3cfc
noncomputable def c743tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccff30ffc3f03ffcff
noncomputable def c743t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15411) c743tl c743tr
noncomputable def c743S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c743t⟩
theorem c743tl_closed : every (GhostNGram.checkLocal c743M c743S 1) c743tl.values = true := by
  decide +kernel
theorem c743tr_closed : every (GhostNGram.checkLocal c743M c743S 1) c743tr.values = true := by
  decide +kernel
theorem c743t_closed : every (GhostNGram.checkLocal c743M c743S 1) c743t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15411) c743tl c743tr (by decide +kernel) c743tl_closed c743tr_closed
noncomputable def c743 : VerifiedNonhalting4 := ⟨c743M,
  GhostNGram.check_neverHalts c743M c743S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c743t_closed)⟩
noncomputable def c744M : Machine 4 := unpackMachine4 21806705587
noncomputable def c744tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff43c100f40fd33f0ffc0000c0030f0001
noncomputable def c744tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfff03fccff0ffc3fe03c83f203f8c3f
noncomputable def c744t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c744tl c744tr
noncomputable def c744S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c744t⟩
theorem c744tl_closed : every (GhostNGram.checkLocal c744M c744S 1) c744tl.values = true := by
  decide +kernel
theorem c744tr_closed : every (GhostNGram.checkLocal c744M c744S 1) c744tr.values = true := by
  decide +kernel
theorem c744t_closed : every (GhostNGram.checkLocal c744M c744S 1) c744t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c744tl c744tr (by decide +kernel) c744tl_closed c744tr_closed
noncomputable def c744 : VerifiedNonhalting4 := ⟨c744M,
  GhostNGram.check_neverHalts c744M c744S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c744t_closed)⟩
noncomputable def c745M : Machine 4 := unpackMachine4 65913447
noncomputable def c745t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc30ccc3c0cb03d00c80c33004001c00403c0000c00c0f003d
noncomputable def c745S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c745t⟩
theorem c745t_closed : every (GhostNGram.checkLocal c745M c745S 1) c745t.values = true := by
  decide +kernel
noncomputable def c745 : VerifiedNonhalting4 := ⟨c745M,
  GhostNGram.check_neverHalts c745M c745S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c745t_closed)⟩
noncomputable def c746M : Machine 4 := unpackMachine4 7745913467
noncomputable def c746tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x30f400100f4f3cf0f033cfcf3cc0fc00cc00c000003003c003c0003c
noncomputable def c746tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ccf033cccff3cbf3233c80c30cc8c32f0cbf3d0cf4f3d00c8f32
noncomputable def c746t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c746tl c746tr
noncomputable def c746S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c746t⟩
theorem c746tl_closed : every (GhostNGram.checkLocal c746M c746S 1) c746tl.values = true := by
  decide +kernel
theorem c746tr_closed : every (GhostNGram.checkLocal c746M c746S 1) c746tr.values = true := by
  decide +kernel
theorem c746t_closed : every (GhostNGram.checkLocal c746M c746S 1) c746t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c746tl c746tr (by decide +kernel) c746tl_closed c746tr_closed
noncomputable def c746 : VerifiedNonhalting4 := ⟨c746M,
  GhostNGram.check_neverHalts c746M c746S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c746t_closed)⟩
noncomputable def c747M : Machine 4 := unpackMachine4 9025913467
noncomputable def c747tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cc0f300f000000c00f003f00
noncomputable def c747tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30f430100f7f3cf0f033c3cf0001
noncomputable def c747tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3132) c747tll c747tlr
noncomputable def c747tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf33c0cf333fcf203c8cf2030cf32f0c833200c833d3cf7f3d30cbf32
noncomputable def c747t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c747tl c747tr
noncomputable def c747S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c747t⟩
theorem c747tll_closed : every (GhostNGram.checkLocal c747M c747S 1) c747tll.values = true := by
  decide +kernel
theorem c747tlr_closed : every (GhostNGram.checkLocal c747M c747S 1) c747tlr.values = true := by
  decide +kernel
theorem c747tl_closed : every (GhostNGram.checkLocal c747M c747S 1) c747tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3132) c747tll c747tlr (by decide +kernel) c747tll_closed c747tlr_closed
theorem c747tr_closed : every (GhostNGram.checkLocal c747M c747S 1) c747tr.values = true := by
  decide +kernel
theorem c747t_closed : every (GhostNGram.checkLocal c747M c747S 1) c747t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c747tl c747tr (by decide +kernel) c747tl_closed c747tr_closed
noncomputable def c747 : VerifiedNonhalting4 := ⟨c747M,
  GhostNGram.check_neverHalts c747M c747S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c747t_closed)⟩
noncomputable def c748M : Machine 4 := unpackMachine4 11585913467
noncomputable def c748tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c30f00c03303cc00c00f000000c00f003f00
noncomputable def c748tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cf4c3df0f433d00043010cf0f3cfcf003d
noncomputable def c748tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15420) c748tll c748tlr
noncomputable def c748trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0f233cbcf20cc8f3200c8c32f0cbf32
noncomputable def c748trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf33ff0f033cccff03c30f030c00f303cf0f
noncomputable def c748tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 771) c748trl c748trr
noncomputable def c748t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16189) c748tl c748tr
noncomputable def c748S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c748t⟩
theorem c748tll_closed : every (GhostNGram.checkLocal c748M c748S 1) c748tll.values = true := by
  decide +kernel
theorem c748tlr_closed : every (GhostNGram.checkLocal c748M c748S 1) c748tlr.values = true := by
  decide +kernel
theorem c748tl_closed : every (GhostNGram.checkLocal c748M c748S 1) c748tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15420) c748tll c748tlr (by decide +kernel) c748tll_closed c748tlr_closed
theorem c748trl_closed : every (GhostNGram.checkLocal c748M c748S 1) c748trl.values = true := by
  decide +kernel
theorem c748trr_closed : every (GhostNGram.checkLocal c748M c748S 1) c748trr.values = true := by
  decide +kernel
theorem c748tr_closed : every (GhostNGram.checkLocal c748M c748S 1) c748tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 771) c748trl c748trr (by decide +kernel) c748trl_closed c748trr_closed
theorem c748t_closed : every (GhostNGram.checkLocal c748M c748S 1) c748t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16189) c748tl c748tr (by decide +kernel) c748tl_closed c748tr_closed
noncomputable def c748 : VerifiedNonhalting4 := ⟨c748M,
  GhostNGram.check_neverHalts c748M c748S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c748t_closed)⟩
noncomputable def c749M : Machine 4 := unpackMachine4 65913487
noncomputable def c749t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x330c0c3c30f032c0f4032300cc01000700100f0000c000c00c0f003d
noncomputable def c749S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c749t⟩
theorem c749t_closed : every (GhostNGram.checkLocal c749M c749S 1) c749t.values = true := by
  decide +kernel
noncomputable def c749 : VerifiedNonhalting4 := ⟨c749M,
  GhostNGram.check_neverHalts c749M c749S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c749t_closed)⟩
noncomputable def c750M : Machine 4 := unpackMachine4 104313547
noncomputable def c750tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30c1c004c01030703c0000c0000f0001
noncomputable def c750tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcc3c0f80c3c30f03200f703d00c803e
noncomputable def c750t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3265) c750tl c750tr
noncomputable def c750S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c750t⟩
theorem c750tl_closed : every (GhostNGram.checkLocal c750M c750S 1) c750tl.values = true := by
  decide +kernel
theorem c750tr_closed : every (GhostNGram.checkLocal c750M c750S 1) c750tr.values = true := by
  decide +kernel
theorem c750t_closed : every (GhostNGram.checkLocal c750M c750S 1) c750t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3265) c750tl c750tr (by decide +kernel) c750tl_closed c750tr_closed
noncomputable def c750 : VerifiedNonhalting4 := ⟨c750M,
  GhostNGram.check_neverHalts c750M c750S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c750t_closed)⟩
noncomputable def c751M : Machine 4 := unpackMachine4 110713547
noncomputable def c751tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc30700130040c100f303c00030003000001
noncomputable def c751tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x330cc03030f0c3c0c803e00f703d00cb03e
noncomputable def c751t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3265) c751tl c751tr
noncomputable def c751S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c751t⟩
theorem c751tl_closed : every (GhostNGram.checkLocal c751M c751S 1) c751tl.values = true := by
  decide +kernel
theorem c751tr_closed : every (GhostNGram.checkLocal c751M c751S 1) c751tr.values = true := by
  decide +kernel
theorem c751t_closed : every (GhostNGram.checkLocal c751M c751S 1) c751t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3265) c751tl c751tr (by decide +kernel) c751tl_closed c751tr_closed
noncomputable def c751 : VerifiedNonhalting4 := ⟨c751M,
  GhostNGram.check_neverHalts c751M c751S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c751t_closed)⟩
noncomputable def c752M : Machine 4 := unpackMachine4 232313207
noncomputable def c752t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc30ccc3c0fb03200f80c3c0f4c0100f40010000c00c004032
noncomputable def c752S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c752t⟩
theorem c752t_closed : every (GhostNGram.checkLocal c752M c752S 1) c752t.values = true := by
  decide +kernel
noncomputable def c752 : VerifiedNonhalting4 := ⟨c752M,
  GhostNGram.check_neverHalts c752M c752S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c752t_closed)⟩
noncomputable def c753M : Machine 4 := unpackMachine4 21995513207
noncomputable def c753tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3e30cbc32fff43fd3ff403230f43c100f7c000000c000007c3d
noncomputable def c753tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fff0ffcfff33fc3c303ffcfffff83fe3ff8cfef0f80fef3f80c3
noncomputable def c753t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c753tl c753tr
noncomputable def c753S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c753t⟩
theorem c753tl_closed : every (GhostNGram.checkLocal c753M c753S 1) c753tl.values = true := by
  decide +kernel
theorem c753tr_closed : every (GhostNGram.checkLocal c753M c753S 1) c753tr.values = true := by
  decide +kernel
theorem c753t_closed : every (GhostNGram.checkLocal c753M c753S 1) c753t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c753tl c753tr (by decide +kernel) c753tl_closed c753tr_closed
noncomputable def c753 : VerifiedNonhalting4 := ⟨c753M,
  GhostNGram.check_neverHalts c753M c753S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c753t_closed)⟩
noncomputable def c754M : Machine 4 := unpackMachine4 24555513207
noncomputable def c754tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3ef0fbc3200c8c3200f803d30f7c000000c000007c3d
noncomputable def c754tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfffffffcff03fccff0fffffe030c3fe33fbcfe3ff83c3
noncomputable def c754t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c754tl c754tr
noncomputable def c754S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c754t⟩
theorem c754tl_closed : every (GhostNGram.checkLocal c754M c754S 1) c754tl.values = true := by
  decide +kernel
theorem c754tr_closed : every (GhostNGram.checkLocal c754M c754S 1) c754tr.values = true := by
  decide +kernel
theorem c754t_closed : every (GhostNGram.checkLocal c754M c754S 1) c754t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c754tl c754tr (by decide +kernel) c754tl_closed c754tr_closed
noncomputable def c754 : VerifiedNonhalting4 := ⟨c754M,
  GhostNGram.check_neverHalts c754M c754S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c754t_closed)⟩
noncomputable def c755M : Machine 4 := unpackMachine4 238713207
noncomputable def c755t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc30ccc3300c03ec0f80c300c803dc0f40010000c00c007032
noncomputable def c755S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c755t⟩
theorem c755t_closed : every (GhostNGram.checkLocal c755M c755S 1) c755t.values = true := by
  decide +kernel
noncomputable def c755 : VerifiedNonhalting4 := ⟨c755M,
  GhostNGram.check_neverHalts c755M c755S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c755t_closed)⟩
noncomputable def c756M : Machine 4 := unpackMachine4 245113227
noncomputable def c756tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3c04301cc070013c300013004cc003030c0cc00000c000c003c00c0c
noncomputable def c756tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x330c0c3c30c33e00fb03eccf80f20ccb33200cb03d0cf733dc0cb0f2
noncomputable def c756t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c756tl c756tr
noncomputable def c756S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c756t⟩
theorem c756tl_closed : every (GhostNGram.checkLocal c756M c756S 1) c756tl.values = true := by
  decide +kernel
theorem c756tr_closed : every (GhostNGram.checkLocal c756M c756S 1) c756tr.values = true := by
  decide +kernel
theorem c756t_closed : every (GhostNGram.checkLocal c756M c756S 1) c756t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c756tl c756tr (by decide +kernel) c756tl_closed c756tr_closed
noncomputable def c756 : VerifiedNonhalting4 := ⟨c756M,
  GhostNGram.check_neverHalts c756M c756S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c756t_closed)⟩
noncomputable def c757M : Machine 4 := unpackMachine4 245113247
noncomputable def c757tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3c070c10c04001c00730130330c03300f000000c000300f0c
noncomputable def c757tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc30ccc3ccfb03e0cf80c3c3c833203cb33dc0f433d00c803e
noncomputable def c757t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c757tl c757tr
noncomputable def c757S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c757t⟩
theorem c757tl_closed : every (GhostNGram.checkLocal c757M c757S 1) c757tl.values = true := by
  decide +kernel
theorem c757tr_closed : every (GhostNGram.checkLocal c757M c757S 1) c757tr.values = true := by
  decide +kernel
theorem c757t_closed : every (GhostNGram.checkLocal c757M c757S 1) c757t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c757tl c757tr (by decide +kernel) c757tl_closed c757tr_closed
noncomputable def c757 : VerifiedNonhalting4 := ⟨c757M,
  GhostNGram.check_neverHalts c757M c757S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c757t_closed)⟩
noncomputable def c758M : Machine 4 := unpackMachine4 245113267
noncomputable def c758tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x303d3c0403d0c04001c00730130330c03300f000000c000300f0c
noncomputable def c758tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc30ccc3ccfb03e0cf80c3c3cb33203cb032ccf40320cc803e
noncomputable def c758t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c758tl c758tr
noncomputable def c758S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c758t⟩
theorem c758tl_closed : every (GhostNGram.checkLocal c758M c758S 1) c758tl.values = true := by
  decide +kernel
theorem c758tr_closed : every (GhostNGram.checkLocal c758M c758S 1) c758tr.values = true := by
  decide +kernel
theorem c758t_closed : every (GhostNGram.checkLocal c758M c758S 1) c758t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c758tl c758tr (by decide +kernel) c758tl_closed c758tr_closed
noncomputable def c758 : VerifiedNonhalting4 := ⟨c758M,
  GhostNGram.check_neverHalts c758M c758S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c758t_closed)⟩
noncomputable def c759M : Machine 4 := unpackMachine4 245113287
noncomputable def c759tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x303d3c0403d0c04001c00730130330c03300f000000c000300f0c
noncomputable def c759tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc30ccc3cc0f33ec00c0c3c0fb0f200f8332ccf403203c833e
noncomputable def c759t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c759tl c759tr
noncomputable def c759S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c759t⟩
theorem c759tl_closed : every (GhostNGram.checkLocal c759M c759S 1) c759tl.values = true := by
  decide +kernel
theorem c759tr_closed : every (GhostNGram.checkLocal c759M c759S 1) c759tr.values = true := by
  decide +kernel
theorem c759t_closed : every (GhostNGram.checkLocal c759M c759S 1) c759t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c759tl c759tr (by decide +kernel) c759tl_closed c759tr_closed
noncomputable def c759 : VerifiedNonhalting4 := ⟨c759M,
  GhostNGram.check_neverHalts c759M c759S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c759t_closed)⟩
noncomputable def c760M : Machine 4 := unpackMachine4 251513227
noncomputable def c760tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3dc0f70013007c013033c0c00030003000001
noncomputable def c760tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcc3f30f03e030f0c333cbcf2c0c80f2c3c803e
noncomputable def c760t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c760tl c760tr
noncomputable def c760S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c760t⟩
theorem c760tl_closed : every (GhostNGram.checkLocal c760M c760S 1) c760tl.values = true := by
  decide +kernel
theorem c760tr_closed : every (GhostNGram.checkLocal c760M c760S 1) c760tr.values = true := by
  decide +kernel
theorem c760t_closed : every (GhostNGram.checkLocal c760M c760S 1) c760t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c760tl c760tr (by decide +kernel) c760tl_closed c760tr_closed
noncomputable def c760 : VerifiedNonhalting4 := ⟨c760M,
  GhostNGram.check_neverHalts c760M c760S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c760t_closed)⟩
noncomputable def c761M : Machine 4 := unpackMachine4 251513247
noncomputable def c761tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x32c00403dc0f7c0c0000c003030001
noncomputable def c761tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cc3030f0c3330c03ec3c8cf2f3cb03e
noncomputable def c761t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c761tl c761tr
noncomputable def c761S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c761t⟩
theorem c761tl_closed : every (GhostNGram.checkLocal c761M c761S 1) c761tl.values = true := by
  decide +kernel
theorem c761tr_closed : every (GhostNGram.checkLocal c761M c761S 1) c761tr.values = true := by
  decide +kernel
theorem c761t_closed : every (GhostNGram.checkLocal c761M c761S 1) c761t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c761tl c761tr (by decide +kernel) c761tl_closed c761tr_closed
noncomputable def c761 : VerifiedNonhalting4 := ⟨c761M,
  GhostNGram.check_neverHalts c761M c761S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c761t_closed)⟩
noncomputable def c762M : Machine 4 := unpackMachine4 251513267
noncomputable def c762tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0c803dc0f4032f0300010000c003033001
noncomputable def c762tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cc3030f0c3330c03ec3c8cf2f3cb03e
noncomputable def c762t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c762tl c762tr
noncomputable def c762S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c762t⟩
theorem c762tl_closed : every (GhostNGram.checkLocal c762M c762S 1) c762tl.values = true := by
  decide +kernel
theorem c762tr_closed : every (GhostNGram.checkLocal c762M c762S 1) c762tr.values = true := by
  decide +kernel
theorem c762t_closed : every (GhostNGram.checkLocal c762M c762S 1) c762t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c762tl c762tr (by decide +kernel) c762tl_closed c762tr_closed
noncomputable def c762 : VerifiedNonhalting4 := ⟨c762M,
  GhostNGram.check_neverHalts c762M c762S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c762t_closed)⟩
noncomputable def c763M : Machine 4 := unpackMachine4 251513287
noncomputable def c763tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c803dc0f4032f0300010000c003033001
noncomputable def c763tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cc3030f0c3330f03e33cbcf200fb003
noncomputable def c763t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c763tl c763tr
noncomputable def c763S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c763t⟩
theorem c763tl_closed : every (GhostNGram.checkLocal c763M c763S 1) c763tl.values = true := by
  decide +kernel
theorem c763tr_closed : every (GhostNGram.checkLocal c763M c763S 1) c763tr.values = true := by
  decide +kernel
theorem c763t_closed : every (GhostNGram.checkLocal c763M c763S 1) c763t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c763tl c763tr (by decide +kernel) c763tl_closed c763tr_closed
noncomputable def c763 : VerifiedNonhalting4 := ⟨c763M,
  GhostNGram.check_neverHalts c763M c763S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c763t_closed)⟩
noncomputable def c764M : Machine 4 := unpackMachine4 251513447
noncomputable def c764tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcbc0100f703df0f00010000c0030f3001
noncomputable def c764tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf30c0c3c30ccc3f3c803e03cb0f233cb03e
noncomputable def c764t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c764tl c764tr
noncomputable def c764S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c764t⟩
theorem c764tl_closed : every (GhostNGram.checkLocal c764M c764S 1) c764tl.values = true := by
  decide +kernel
theorem c764tr_closed : every (GhostNGram.checkLocal c764M c764S 1) c764tr.values = true := by
  decide +kernel
theorem c764t_closed : every (GhostNGram.checkLocal c764M c764S 1) c764t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c764tl c764tr (by decide +kernel) c764tl_closed c764tr_closed
noncomputable def c764 : VerifiedNonhalting4 := ⟨c764M,
  GhostNGram.check_neverHalts c764M c764S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c764t_closed)⟩
noncomputable def c765M : Machine 4 := unpackMachine4 251513487
noncomputable def c765tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0c803dc0f4032f0f00010000c0030f3001
noncomputable def c765tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf30c0c3c30ccc300fb03ec3c8cf2f3cbc03
noncomputable def c765t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c765tl c765tr
noncomputable def c765S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c765t⟩
theorem c765tl_closed : every (GhostNGram.checkLocal c765M c765S 1) c765tl.values = true := by
  decide +kernel
theorem c765tr_closed : every (GhostNGram.checkLocal c765M c765S 1) c765tr.values = true := by
  decide +kernel
theorem c765t_closed : every (GhostNGram.checkLocal c765M c765S 1) c765t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c765tl c765tr (by decide +kernel) c765tl_closed c765tr_closed
noncomputable def c765 : VerifiedNonhalting4 := ⟨c765M,
  GhostNGram.check_neverHalts c765M c765S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c765t_closed)⟩
noncomputable def c766M : Machine 4 := unpackMachine4 16952313207
noncomputable def c766t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfc0ff030cc3230f83c303f403d30f7c000000c000004032
noncomputable def c766S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c766t⟩
theorem c766t_closed : every (GhostNGram.checkLocal c766M c766S 1) c766t.values = true := by
  decide +kernel
noncomputable def c766 : VerifiedNonhalting4 := ⟨c766M,
  GhostNGram.check_neverHalts c766M c766S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c766t_closed)⟩
noncomputable def c767M : Machine 4 := unpackMachine4 20737913247
noncomputable def c767tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3030130c04c00100007000100c04c0c00c03000c0000003000c0303300c
noncomputable def c767tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3fc00ff00c3303c800c33030f0032003cb003dccc04003d000cb00f2
noncomputable def c767t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13057) c767tl c767tr
noncomputable def c767S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 5 3 2 0x330ccc00), c767t⟩
theorem c767tl_closed : every (GhostNGram.checkLocal c767M c767S 2) c767tl.values = true := by
  decide +kernel
theorem c767tr_closed : every (GhostNGram.checkLocal c767M c767S 2) c767tr.values = true := by
  decide +kernel
theorem c767t_closed : every (GhostNGram.checkLocal c767M c767S 2) c767t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13057) c767tl c767tr (by decide +kernel) c767tl_closed c767tr_closed
noncomputable def c767 : VerifiedNonhalting4 := ⟨c767M,
  GhostNGram.check_neverHalts c767M c767S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c767t_closed)⟩
noncomputable def c768M : Machine 4 := unpackMachine4 20737913267
noncomputable def c768tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x303d3c0403d0c04001c00730130330c03300f000000c000300f0c
noncomputable def c768tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcff33f00ff0c3330f03fc3cb33203cb032ccf40320cc80c3
noncomputable def c768t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c768tl c768tr
noncomputable def c768S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c768t⟩
theorem c768tl_closed : every (GhostNGram.checkLocal c768M c768S 1) c768tl.values = true := by
  decide +kernel
theorem c768tr_closed : every (GhostNGram.checkLocal c768M c768S 1) c768tr.values = true := by
  decide +kernel
theorem c768t_closed : every (GhostNGram.checkLocal c768M c768S 1) c768t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c768tl c768tr (by decide +kernel) c768tl_closed c768tr_closed
noncomputable def c768 : VerifiedNonhalting4 := ⟨c768M,
  GhostNGram.check_neverHalts c768M c768S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c768t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part011
