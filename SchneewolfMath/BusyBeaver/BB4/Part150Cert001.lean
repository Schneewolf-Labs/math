import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part150
noncomputable def c57M : Machine 4 := unpackMachine4 20524668657
noncomputable def c57tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xcfcd03f370fcdc03c4f031003c4f0cd0cff0f3f00c0f033f0000c3f030ccfc333fc
noncomputable def c57tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf03fcf0ff30ff803fec0ff8c0ff0c3fbc03e3c0fb30320ff373fcdfc0cb30fe
noncomputable def c57t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 249805) c57tl c57tr
noncomputable def c57S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0xfcc3f0cc00), c57t⟩
theorem c57tl_closed : every (GhostNGram.checkLocal c57M c57S 2) c57tl.values = true := by
  decide +kernel
theorem c57tr_closed : every (GhostNGram.checkLocal c57M c57S 2) c57tr.values = true := by
  decide +kernel
theorem c57t_closed : every (GhostNGram.checkLocal c57M c57S 2) c57t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 249805) c57tl c57tr (by decide +kernel) c57tl_closed c57tr_closed
noncomputable def c57 : VerifiedNonhalting4 := ⟨c57M,
  GhostNGram.check_neverHalts c57M c57S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c57t_closed)⟩
noncomputable def c58M : Machine 4 := unpackMachine4 23084668657
noncomputable def c58tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xfc0f8f0fefcfcbf0323cfcbc03efc33400f13c334303c000c3f0303c0c73032
noncomputable def c58tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xffffffffff0fff03fcf0ff0fffc3ffe3fffbf3fe0cff8f3fe03ffbfffe
noncomputable def c58t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258302) c58tl c58tr
noncomputable def c58S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 5 3 2 0x3f3c3f00), c58t⟩
theorem c58tl_closed : every (GhostNGram.checkLocal c58M c58S 2) c58tl.values = true := by
  decide +kernel
theorem c58tr_closed : every (GhostNGram.checkLocal c58M c58S 2) c58tr.values = true := by
  decide +kernel
theorem c58t_closed : every (GhostNGram.checkLocal c58M c58S 2) c58t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258302) c58tl c58tr (by decide +kernel) c58tl_closed c58tr_closed
noncomputable def c58 : VerifiedNonhalting4 := ⟨c58M,
  GhostNGram.check_neverHalts c58M c58S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c58t_closed)⟩
noncomputable def c59M : Machine 4 := unpackMachine4 9580828657
noncomputable def c59tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf1c0c4c31f0c4c3c00c0c30f0c0031
noncomputable def c59tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300fc0f8c03003fccd03370cd333403e
noncomputable def c59t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c59tl c59tr
noncomputable def c59S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c59t⟩
theorem c59tl_closed : every (GhostNGram.checkLocal c59M c59S 1) c59tl.values = true := by
  decide +kernel
theorem c59tr_closed : every (GhostNGram.checkLocal c59M c59S 1) c59tr.values = true := by
  decide +kernel
theorem c59t_closed : every (GhostNGram.checkLocal c59M c59S 1) c59t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c59tl c59tr (by decide +kernel) c59tl_closed c59tr_closed
noncomputable def c59 : VerifiedNonhalting4 := ⟨c59M,
  GhostNGram.check_neverHalts c59M c59S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c59t_closed)⟩
noncomputable def c60M : Machine 4 := unpackMachine4 1069468657
noncomputable def c60tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c70f133f3cfcf0c4c3c03f00f000c3c30c3c30fc
noncomputable def c60tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3330cfccdc00b03e3037c0dcfc4ff1ffc4ccd
noncomputable def c60t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c60tl c60tr
noncomputable def c60S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c60t⟩
theorem c60tl_closed : every (GhostNGram.checkLocal c60M c60S 1) c60tl.values = true := by
  decide +kernel
theorem c60tr_closed : every (GhostNGram.checkLocal c60M c60S 1) c60tr.values = true := by
  decide +kernel
theorem c60t_closed : every (GhostNGram.checkLocal c60M c60S 1) c60t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c60tl c60tr (by decide +kernel) c60tl_closed c60tr_closed
noncomputable def c60 : VerifiedNonhalting4 := ⟨c60M,
  GhostNGram.check_neverHalts c60M c60S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c60t_closed)⟩
noncomputable def c61M : Machine 4 := unpackMachine4 1070268657
noncomputable def c61tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf133f3cfcf0c40fc00c3c3030f30fc
noncomputable def c61tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cf03e30cfccd3037c0d3337002
noncomputable def c61t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c61tl c61tr
noncomputable def c61S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c61t⟩
theorem c61tl_closed : every (GhostNGram.checkLocal c61M c61S 1) c61tl.values = true := by
  decide +kernel
theorem c61tr_closed : every (GhostNGram.checkLocal c61M c61S 1) c61tr.values = true := by
  decide +kernel
theorem c61t_closed : every (GhostNGram.checkLocal c61M c61S 1) c61t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c61tl c61tr (by decide +kernel) c61tl_closed c61tr_closed
noncomputable def c61 : VerifiedNonhalting4 := ⟨c61M,
  GhostNGram.check_neverHalts c61M c61S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c61t_closed)⟩
noncomputable def c62M : Machine 4 := unpackMachine4 1071868657
noncomputable def c62tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0c73fc3ff3ffc03f30fc00c3c3030f03fc
noncomputable def c62tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf3c0f8c3333cfccdc3c4c0d3337032
noncomputable def c62t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c62tl c62tr
noncomputable def c62S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c62t⟩
theorem c62tl_closed : every (GhostNGram.checkLocal c62M c62S 1) c62tl.values = true := by
  decide +kernel
theorem c62tr_closed : every (GhostNGram.checkLocal c62M c62S 1) c62tr.values = true := by
  decide +kernel
theorem c62t_closed : every (GhostNGram.checkLocal c62M c62S 1) c62t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c62tl c62tr (by decide +kernel) c62tl_closed c62tr_closed
noncomputable def c62 : VerifiedNonhalting4 := ⟨c62M,
  GhostNGram.check_neverHalts c62M c62S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c62t_closed)⟩
noncomputable def c63M : Machine 4 := unpackMachine4 21740828657
noncomputable def c63tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3c33430cdcc33400f1f0ff0f031c03c703fc0c0f003fcccfc00030fc0c033f03cfc0c3fc
noncomputable def c63tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x330fff03fc30ffcc0cf03fe30ff8c0fff00fb3fcd300fbcfcdc3f34cfcd0ff3403fe
noncomputable def c63t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4045) c63tl c63tr
noncomputable def c63S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0xfcc3f0cc00), c63t⟩
theorem c63tl_closed : every (GhostNGram.checkLocal c63M c63S 2) c63tl.values = true := by
  decide +kernel
theorem c63tr_closed : every (GhostNGram.checkLocal c63M c63S 2) c63tr.values = true := by
  decide +kernel
theorem c63t_closed : every (GhostNGram.checkLocal c63M c63S 2) c63t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4045) c63tl c63tr (by decide +kernel) c63tl_closed c63tr_closed
noncomputable def c63 : VerifiedNonhalting4 := ⟨c63M,
  GhostNGram.check_neverHalts c63M c63S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c63t_closed)⟩
noncomputable def c64M : Machine 4 := unpackMachine4 51228657
noncomputable def c64tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3c40ff10fff0303c0cff0f0310ffc0f3f003fc0f0f0000c3f0300cfc0fff0
noncomputable def c64tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x33ffbcffef0ff803fe30ff80ffe303f8ffcdf00f80fcd0cf34f3cd0ff37c0fe
noncomputable def c64t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61645) c64tl c64tr
noncomputable def c64S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c64t⟩
theorem c64tl_closed : every (GhostNGram.checkLocal c64M c64S 2) c64tl.values = true := by
  decide +kernel
theorem c64tr_closed : every (GhostNGram.checkLocal c64M c64S 2) c64tr.values = true := by
  decide +kernel
theorem c64t_closed : every (GhostNGram.checkLocal c64M c64S 2) c64t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61645) c64tl c64tr (by decide +kernel) c64tl_closed c64tr_closed
noncomputable def c64 : VerifiedNonhalting4 := ⟨c64M,
  GhostNGram.check_neverHalts c64M c64S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c64t_closed)⟩
noncomputable def c65M : Machine 4 := unpackMachine4 20538268657
noncomputable def c65tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33fc0fff03ff03ffc0303c0cfc0f3f0000c3f0303c3c00ff0
noncomputable def c65tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcf083fcd3ff34f0c20cf34f3cd003c40ff13c3340fcd
noncomputable def c65tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61489) c65tll c65tlr
noncomputable def c65trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3ff803fe30ffbc3fef00f8c0fe03f083fc23ff0bc0fe
noncomputable def c65trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf3fffc3ff03ffccffff03fc03fff3ffbc03f303fcc3ff
noncomputable def c65tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53246) c65trl c65trr
noncomputable def c65t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62402) c65tl c65tr
noncomputable def c65S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c65t⟩
theorem c65tll_closed : every (GhostNGram.checkLocal c65M c65S 2) c65tll.values = true := by
  decide +kernel
theorem c65tlr_closed : every (GhostNGram.checkLocal c65M c65S 2) c65tlr.values = true := by
  decide +kernel
theorem c65tl_closed : every (GhostNGram.checkLocal c65M c65S 2) c65tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61489) c65tll c65tlr (by decide +kernel) c65tll_closed c65tlr_closed
theorem c65trl_closed : every (GhostNGram.checkLocal c65M c65S 2) c65trl.values = true := by
  decide +kernel
theorem c65trr_closed : every (GhostNGram.checkLocal c65M c65S 2) c65trr.values = true := by
  decide +kernel
theorem c65tr_closed : every (GhostNGram.checkLocal c65M c65S 2) c65tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53246) c65trl c65trr (by decide +kernel) c65trl_closed c65trr_closed
theorem c65t_closed : every (GhostNGram.checkLocal c65M c65S 2) c65t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62402) c65tl c65tr (by decide +kernel) c65tl_closed c65tr_closed
noncomputable def c65 : VerifiedNonhalting4 := ⟨c65M,
  GhostNGram.check_neverHalts c65M c65S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c65t_closed)⟩
noncomputable def c66M : Machine 4 := unpackMachine4 2619068657
noncomputable def c66t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f0fcc3cf0fc0f8cc2f30830f33340f1c3c4c3c00c3c30f0c7ccd
noncomputable def c66S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c66t⟩
theorem c66t_closed : every (GhostNGram.checkLocal c66M c66S 1) c66t.values = true := by
  decide +kernel
noncomputable def c66 : VerifiedNonhalting4 := ⟨c66M,
  GhostNGram.check_neverHalts c66M c66S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c66t_closed)⟩
noncomputable def c67M : Machine 4 := unpackMachine4 7739068657
noncomputable def c67tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3cfc3f3f0fc3c0fcf0ff3c3f330ffcc00c30000c3f030ff0c0f0f0
noncomputable def c67tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c4f0cd3ccc43f313fcc4f0313f0c40c3cfffc0303c0f0f03331
noncomputable def c67tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65520) c67tll c67tlr
noncomputable def c67trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf00fbcc3e3cf083fc23ff08f0c23f3083fcd0cf34f3cd3ff3433c2
noncomputable def c67trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c3c3f0f33ffbcffe0cc3fccfe30ffbc0fef3cf8c0fe333fbc3fe
noncomputable def c67tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246590) c67trl c67trr
noncomputable def c67t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64717) c67tl c67tr
noncomputable def c67S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c67t⟩
theorem c67tll_closed : every (GhostNGram.checkLocal c67M c67S 2) c67tll.values = true := by
  decide +kernel
theorem c67tlr_closed : every (GhostNGram.checkLocal c67M c67S 2) c67tlr.values = true := by
  decide +kernel
theorem c67tl_closed : every (GhostNGram.checkLocal c67M c67S 2) c67tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65520) c67tll c67tlr (by decide +kernel) c67tll_closed c67tlr_closed
theorem c67trl_closed : every (GhostNGram.checkLocal c67M c67S 2) c67trl.values = true := by
  decide +kernel
theorem c67trr_closed : every (GhostNGram.checkLocal c67M c67S 2) c67trr.values = true := by
  decide +kernel
theorem c67tr_closed : every (GhostNGram.checkLocal c67M c67S 2) c67tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246590) c67trl c67trr (by decide +kernel) c67trl_closed c67trr_closed
theorem c67t_closed : every (GhostNGram.checkLocal c67M c67S 2) c67t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64717) c67tl c67tr (by decide +kernel) c67tl_closed c67tr_closed
noncomputable def c67 : VerifiedNonhalting4 := ⟨c67M,
  GhostNGram.check_neverHalts c67M c67S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c67t_closed)⟩
noncomputable def c68M : Machine 4 := unpackMachine4 15419068657
noncomputable def c68t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcfc33f3cffcc2f334cc2c0fbcf103c4cf1f0f0030f0c0c3cf0c4ccd
noncomputable def c68S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c68t⟩
theorem c68t_closed : every (GhostNGram.checkLocal c68M c68S 1) c68t.values = true := by
  decide +kernel
noncomputable def c68 : VerifiedNonhalting4 := ⟨c68M,
  GhostNGram.check_neverHalts c68M c68S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c68t_closed)⟩
noncomputable def c69M : Machine 4 := unpackMachine4 16699068657
noncomputable def c69t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf3ffcff03e330bcc20cfc0f13334c3c00c3c30f0c7ccd
noncomputable def c69S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c69t⟩
theorem c69t_closed : every (GhostNGram.checkLocal c69M c69S 1) c69t.values = true := by
  decide +kernel
noncomputable def c69 : VerifiedNonhalting4 := ⟨c69M,
  GhostNGram.check_neverHalts c69M c69S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c69t_closed)⟩
noncomputable def c70M : Machine 4 := unpackMachine4 15420668657
noncomputable def c70t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfffffff03e33cbcf20ffc0f13334c3c00c3c30f0c7ccd
noncomputable def c70S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c70t⟩
theorem c70t_closed : every (GhostNGram.checkLocal c70M c70S 1) c70t.values = true := by
  decide +kernel
noncomputable def c70 : VerifiedNonhalting4 := ⟨c70M,
  GhostNGram.check_neverHalts c70M c70S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c70t_closed)⟩
noncomputable def c71M : Machine 4 := unpackMachine4 20540668657
noncomputable def c71tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xffcd3cf343fcd3c33400f103fc433cd0fff033fc03ff00ff0000c3f0300c0f0f031
noncomputable def c71tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3ffc3ffff3ffbc3fe33ff833fff03fbc03e303f83ff20cfc8f3f23ffc8c3fe
noncomputable def c71t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61682) c71tl c71tr
noncomputable def c71S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c71t⟩
theorem c71tl_closed : every (GhostNGram.checkLocal c71M c71S 2) c71tl.values = true := by
  decide +kernel
theorem c71tr_closed : every (GhostNGram.checkLocal c71M c71S 2) c71tr.values = true := by
  decide +kernel
theorem c71t_closed : every (GhostNGram.checkLocal c71M c71S 2) c71t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61682) c71tl c71tr (by decide +kernel) c71tl_closed c71tr_closed
noncomputable def c71 : VerifiedNonhalting4 := ⟨c71M,
  GhostNGram.check_neverHalts c71M c71S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c71t_closed)⟩
noncomputable def c72M : Machine 4 := unpackMachine4 20796828657
noncomputable def c72tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33fc0fff03ff03ffc0303c0cfc0f3f0000c3f0303c3c00ff0
noncomputable def c72tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x303f83fcd3ff37c03e0cf34f3cd003c40ff13c3340fcd
noncomputable def c72tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61489) c72tll c72tlr
noncomputable def c72trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3f0cf0c30cf0cf3c303ff8cffe00ff8c3fef0ffbcffe
noncomputable def c72trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf3fffc3ff03ffccffff03fc03ff3ff0fc03f303fcc3ff
noncomputable def c72tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16323) c72trl c72trr
noncomputable def c72t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246014) c72tl c72tr
noncomputable def c72S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c72t⟩
theorem c72tll_closed : every (GhostNGram.checkLocal c72M c72S 2) c72tll.values = true := by
  decide +kernel
theorem c72tlr_closed : every (GhostNGram.checkLocal c72M c72S 2) c72tlr.values = true := by
  decide +kernel
theorem c72tl_closed : every (GhostNGram.checkLocal c72M c72S 2) c72tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61489) c72tll c72tlr (by decide +kernel) c72tll_closed c72tlr_closed
theorem c72trl_closed : every (GhostNGram.checkLocal c72M c72S 2) c72trl.values = true := by
  decide +kernel
theorem c72trr_closed : every (GhostNGram.checkLocal c72M c72S 2) c72trr.values = true := by
  decide +kernel
theorem c72tr_closed : every (GhostNGram.checkLocal c72M c72S 2) c72tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16323) c72trl c72trr (by decide +kernel) c72trl_closed c72trr_closed
theorem c72t_closed : every (GhostNGram.checkLocal c72M c72S 2) c72t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246014) c72tl c72tr (by decide +kernel) c72tl_closed c72tr_closed
noncomputable def c72 : VerifiedNonhalting4 := ⟨c72M,
  GhostNGram.check_neverHalts c72M c72S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c72t_closed)⟩
noncomputable def c73M : Machine 4 := unpackMachine4 444828657
noncomputable def c73t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf30f03e330cccd33c7cf1f337c313cf3f3cf0f0030f0c0c3c0cf00f1
noncomputable def c73S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c73t⟩
theorem c73t_closed : every (GhostNGram.checkLocal c73M c73S 1) c73t.values = true := by
  decide +kernel
noncomputable def c73 : VerifiedNonhalting4 := ⟨c73M,
  GhostNGram.check_neverHalts c73M c73S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c73t_closed)⟩
noncomputable def c74M : Machine 4 := unpackMachine4 510108657
noncomputable def c74tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xfffc0303cfcfc3fcf00cfc03ff0fc3c3ff300c3c3fc30000c3f030fccc03cf0
noncomputable def c74tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3cd3cf34f0cd0cc343f0d3f3340f313fcc403313c0c4fc313ccc400f1
noncomputable def c74tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15420) c74tll c74tlr
noncomputable def c74trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3cf3e003fbcc3ef00f80c3ef0cf8ccc230f083f023ff34330230308cfc2
noncomputable def c74trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xfc33ff0c03c33c30cfcc33cf0c0ffef3ff803fe033fbccfef0ff800c3
noncomputable def c74tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246014) c74trl c74trr
noncomputable def c74t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4045) c74tl c74tr
noncomputable def c74S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c74t⟩
theorem c74tll_closed : every (GhostNGram.checkLocal c74M c74S 2) c74tll.values = true := by
  decide +kernel
theorem c74tlr_closed : every (GhostNGram.checkLocal c74M c74S 2) c74tlr.values = true := by
  decide +kernel
theorem c74tl_closed : every (GhostNGram.checkLocal c74M c74S 2) c74tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15420) c74tll c74tlr (by decide +kernel) c74tll_closed c74tlr_closed
theorem c74trl_closed : every (GhostNGram.checkLocal c74M c74S 2) c74trl.values = true := by
  decide +kernel
theorem c74trr_closed : every (GhostNGram.checkLocal c74M c74S 2) c74trr.values = true := by
  decide +kernel
theorem c74tr_closed : every (GhostNGram.checkLocal c74M c74S 2) c74tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246014) c74trl c74trr (by decide +kernel) c74trl_closed c74trr_closed
theorem c74t_closed : every (GhostNGram.checkLocal c74M c74S 2) c74t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4045) c74tl c74tr (by decide +kernel) c74tl_closed c74tr_closed
noncomputable def c74 : VerifiedNonhalting4 := ⟨c74M,
  GhostNGram.check_neverHalts c74M c74S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c74t_closed)⟩
noncomputable def c75M : Machine 4 := unpackMachine4 511708657
noncomputable def c75tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x330d3c0c40f31003c43ff0000c3f0300cfc0303c
noncomputable def c75tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3f0c0ffe3c30fc03e03f34c0f20cfc803fe
noncomputable def c75t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61645) c75tl c75tr
noncomputable def c75S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c75t⟩
theorem c75tl_closed : every (GhostNGram.checkLocal c75M c75S 2) c75tl.values = true := by
  decide +kernel
theorem c75tr_closed : every (GhostNGram.checkLocal c75M c75S 2) c75tr.values = true := by
  decide +kernel
theorem c75t_closed : every (GhostNGram.checkLocal c75M c75S 2) c75t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61645) c75tl c75tr (by decide +kernel) c75tl_closed c75tr_closed
noncomputable def c75 : VerifiedNonhalting4 := ⟨c75M,
  GhostNGram.check_neverHalts c75M c75S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c75t_closed)⟩
noncomputable def c76M : Machine 4 := unpackMachine4 1852828657
noncomputable def c76tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xf0cd0c3c730f1003c4f031fc0c700f130cf0033cc0cf0303c000c3f0303c0f3c33c
noncomputable def c76tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3fccfcf33cfccff333f0ccf3333c3ccffc30ff33e3c30f333ef00f8333e3ccf80ccf
noncomputable def c76t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258253) c76tl c76tr
noncomputable def c76S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c76t⟩
theorem c76tl_closed : every (GhostNGram.checkLocal c76M c76S 2) c76tl.values = true := by
  decide +kernel
theorem c76tr_closed : every (GhostNGram.checkLocal c76M c76S 2) c76tr.values = true := by
  decide +kernel
theorem c76t_closed : every (GhostNGram.checkLocal c76M c76S 2) c76t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258253) c76tl c76tr (by decide +kernel) c76tl_closed c76tr_closed
noncomputable def c76 : VerifiedNonhalting4 := ⟨c76M,
  GhostNGram.check_neverHalts c76M c76S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c76t_closed)⟩
noncomputable def c77M : Machine 4 := unpackMachine4 8252828657
noncomputable def c77tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfc3c430f13c3c7f031fccf0f031003c4333cfc0f0033c0c0f00030fc0c003303c0f0f33c
noncomputable def c77tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3fccf0f33cfccffc30ff33e3c30c0ccf0ccfbf0cdf00fbfcf10f3c4fcf13c334f33e
noncomputable def c77t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3313) c77tl c77tr
noncomputable def c77S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xfcf0c0), c77t⟩
theorem c77tl_closed : every (GhostNGram.checkLocal c77M c77S 2) c77tl.values = true := by
  decide +kernel
theorem c77tr_closed : every (GhostNGram.checkLocal c77M c77S 2) c77tr.values = true := by
  decide +kernel
theorem c77t_closed : every (GhostNGram.checkLocal c77M c77S 2) c77t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3313) c77tl c77tr (by decide +kernel) c77tl_closed c77tr_closed
noncomputable def c77 : VerifiedNonhalting4 := ⟨c77M,
  GhostNGram.check_neverHalts c77M c77S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c77t_closed)⟩
noncomputable def c78M : Machine 4 := unpackMachine4 14652828657
noncomputable def c78tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c3c7f0f13c0c7f031003c4333c3ccf0303c000c3f030fc0f3f33c
noncomputable def c78tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xfcffff3fff0c3033fc3cff3ccfbf33efc337c03e0ccf8f0c3
noncomputable def c78t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61645) c78tl c78tr
noncomputable def c78S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xfcf0c0), c78t⟩
theorem c78tl_closed : every (GhostNGram.checkLocal c78M c78S 2) c78tl.values = true := by
  decide +kernel
theorem c78tr_closed : every (GhostNGram.checkLocal c78M c78S 2) c78tr.values = true := by
  decide +kernel
theorem c78t_closed : every (GhostNGram.checkLocal c78M c78S 2) c78t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61645) c78tl c78tr (by decide +kernel) c78tl_closed c78tr_closed
noncomputable def c78 : VerifiedNonhalting4 := ⟨c78M,
  GhostNGram.check_neverHalts c78M c78S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c78t_closed)⟩
noncomputable def c79M : Machine 4 := unpackMachine4 17212828657
noncomputable def c79t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33ffc03e0ccf8f0c33c0c400f1000c3f0300c0f0f0cd
noncomputable def c79S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 3 3 2 0xf0c0), c79t⟩
theorem c79t_closed : every (GhostNGram.checkLocal c79M c79S 2) c79t.values = true := by
  decide +kernel
noncomputable def c79 : VerifiedNonhalting4 := ⟨c79M,
  GhostNGram.check_neverHalts c79M c79S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c79t_closed)⟩
noncomputable def c80M : Machine 4 := unpackMachine4 18492828657
noncomputable def c80t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x333f033ffc03e0ccf8f0c33c0c400f1000c3f0300c0f0f0cd
noncomputable def c80S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 3 3 2 0xf0c0), c80t⟩
theorem c80t_closed : every (GhostNGram.checkLocal c80M c80S 2) c80t.values = true := by
  decide +kernel
noncomputable def c80 : VerifiedNonhalting4 := ⟨c80M,
  GhostNGram.check_neverHalts c80M c80S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c80t_closed)⟩
noncomputable def c81M : Machine 4 := unpackMachine4 21052828657
noncomputable def c81t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x33fcf0c33f30fc33e3f337c03e0ccf80ff13c0c400f10c0f00030fc0c003f00cff0f0cd
noncomputable def c81S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xfcc3300), (unpackWindows 3 3 2 0xf0c0), c81t⟩
theorem c81t_closed : every (GhostNGram.checkLocal c81M c81S 2) c81t.values = true := by
  decide +kernel
noncomputable def c81 : VerifiedNonhalting4 := ⟨c81M,
  GhostNGram.check_neverHalts c81M c81S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c81t_closed)⟩
noncomputable def c82M : Machine 4 := unpackMachine4 3196828657
noncomputable def c82t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f0fcc3cf0ff30f03e330c30f33340f1c3c4c3c00c3c30f0c7ccd
noncomputable def c82S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c82t⟩
theorem c82t_closed : every (GhostNGram.checkLocal c82M c82S 1) c82t.values = true := by
  decide +kernel
noncomputable def c82 : VerifiedNonhalting4 := ⟨c82M,
  GhostNGram.check_neverHalts c82M c82S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c82t_closed)⟩
noncomputable def c83M : Machine 4 := unpackMachine4 8316828657
noncomputable def c83tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3cfc3f3f0fc3c0fcf0ff3c3f330ffcc00c30000c3f030ff0c0f0f0
noncomputable def c83tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c4f0cd3ccc43f313fcc4f0313f0c40c3cfffc0303c0f0f03331
noncomputable def c83tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65520) c83tll c83tlr
noncomputable def c83trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x333fbccfef3cf8c0fef03fbc03ef30f83fcd0cf34f3cd3ff37c33e
noncomputable def c83trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c3c3f0f0ff0cffc30cc3cfcc30cf0fcffef0ff8cffe3c30cf3c3
noncomputable def c83tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50174) c83trl c83trr
noncomputable def c83t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64717) c83tl c83tr
noncomputable def c83S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c83t⟩
theorem c83tll_closed : every (GhostNGram.checkLocal c83M c83S 2) c83tll.values = true := by
  decide +kernel
theorem c83tlr_closed : every (GhostNGram.checkLocal c83M c83S 2) c83tlr.values = true := by
  decide +kernel
theorem c83tl_closed : every (GhostNGram.checkLocal c83M c83S 2) c83tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65520) c83tll c83tlr (by decide +kernel) c83tll_closed c83tlr_closed
theorem c83trl_closed : every (GhostNGram.checkLocal c83M c83S 2) c83trl.values = true := by
  decide +kernel
theorem c83trr_closed : every (GhostNGram.checkLocal c83M c83S 2) c83trr.values = true := by
  decide +kernel
theorem c83tr_closed : every (GhostNGram.checkLocal c83M c83S 2) c83tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50174) c83trl c83trr (by decide +kernel) c83trl_closed c83trr_closed
theorem c83t_closed : every (GhostNGram.checkLocal c83M c83S 2) c83t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64717) c83tl c83tr (by decide +kernel) c83tl_closed c83tr_closed
noncomputable def c83 : VerifiedNonhalting4 := ⟨c83M,
  GhostNGram.check_neverHalts c83M c83S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c83t_closed)⟩
noncomputable def c84M : Machine 4 := unpackMachine4 10876828657
noncomputable def c84tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3fff0fc3c3fcf0fcfc3f330000c3f030ff0c3ff30
noncomputable def c84tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf3cd003c4f0cd3f334f3310f0f0f0313f0c4ff31
noncomputable def c84tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12348) c84tll c84tlr
noncomputable def c84trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3cffef03fbccfef0ffbc33ef00f80c3ef30fbcf3e
noncomputable def c84trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f0f3cf0cffc30cc3cf0c30300c03030030cfcc3
noncomputable def c84tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3) c84trl c84trr
noncomputable def c84t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65485) c84tl c84tr
noncomputable def c84S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c84t⟩
theorem c84tll_closed : every (GhostNGram.checkLocal c84M c84S 2) c84tll.values = true := by
  decide +kernel
theorem c84tlr_closed : every (GhostNGram.checkLocal c84M c84S 2) c84tlr.values = true := by
  decide +kernel
theorem c84tl_closed : every (GhostNGram.checkLocal c84M c84S 2) c84tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12348) c84tll c84tlr (by decide +kernel) c84tll_closed c84tlr_closed
theorem c84trl_closed : every (GhostNGram.checkLocal c84M c84S 2) c84trl.values = true := by
  decide +kernel
theorem c84trr_closed : every (GhostNGram.checkLocal c84M c84S 2) c84trr.values = true := by
  decide +kernel
theorem c84tr_closed : every (GhostNGram.checkLocal c84M c84S 2) c84tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3) c84trl c84trr (by decide +kernel) c84trl_closed c84trr_closed
theorem c84t_closed : every (GhostNGram.checkLocal c84M c84S 2) c84t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65485) c84tl c84tr (by decide +kernel) c84tl_closed c84tr_closed
noncomputable def c84 : VerifiedNonhalting4 := ⟨c84M,
  GhostNGram.check_neverHalts c84M c84S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c84t_closed)⟩
noncomputable def c85M : Machine 4 := unpackMachine4 15996828657
noncomputable def c85t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcfc33f3cfccc3f33703ef30fcf103c4cf1f0f0030f0c0c3cf0c4ccd
noncomputable def c85S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c85t⟩
theorem c85t_closed : every (GhostNGram.checkLocal c85M c85S 1) c85t.values = true := by
  decide +kernel
noncomputable def c85 : VerifiedNonhalting4 := ⟨c85M,
  GhostNGram.check_neverHalts c85M c85S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c85t_closed)⟩
noncomputable def c86M : Machine 4 := unpackMachine4 22396828657
noncomputable def c86tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc0f3fcf0fcfc3fff0fccc3ff30000c3f030ff0c3f0f0
noncomputable def c86tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf3cd3c3340ccd3f334ff313c0c4fc313ccc400f1
noncomputable def c86tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15420) c86tll c86tlr
noncomputable def c86trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf3ffbc0fef33fbc3fef0cf80f3ef00fbcc3e00cfbcf3e
noncomputable def c86trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f3f3cf0cffc30ccfc0cc30300c03033c30cfcc3
noncomputable def c86tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3) c86trl c86trr
noncomputable def c86t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65485) c86tl c86tr
noncomputable def c86S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c86t⟩
theorem c86tll_closed : every (GhostNGram.checkLocal c86M c86S 2) c86tll.values = true := by
  decide +kernel
theorem c86tlr_closed : every (GhostNGram.checkLocal c86M c86S 2) c86tlr.values = true := by
  decide +kernel
theorem c86tl_closed : every (GhostNGram.checkLocal c86M c86S 2) c86tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15420) c86tll c86tlr (by decide +kernel) c86tll_closed c86tlr_closed
theorem c86trl_closed : every (GhostNGram.checkLocal c86M c86S 2) c86trl.values = true := by
  decide +kernel
theorem c86trr_closed : every (GhostNGram.checkLocal c86M c86S 2) c86trr.values = true := by
  decide +kernel
theorem c86tr_closed : every (GhostNGram.checkLocal c86M c86S 2) c86tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3) c86trl c86trr (by decide +kernel) c86trl_closed c86trr_closed
theorem c86t_closed : every (GhostNGram.checkLocal c86M c86S 2) c86t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65485) c86tl c86tr (by decide +kernel) c86tl_closed c86tr_closed
noncomputable def c86 : VerifiedNonhalting4 := ⟨c86M,
  GhostNGram.check_neverHalts c86M c86S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c86t_closed)⟩
noncomputable def c87M : Machine 4 := unpackMachine4 23676828657
noncomputable def c87tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3fff0fc3c3fcf0fcfc3f330000c3f030ff0c3ff30
noncomputable def c87tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf3cd003c4f0cd3f334f3310f0f0f0313f0c4ff31
noncomputable def c87tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12348) c87tll c87tlr
noncomputable def c87trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3cffe033fbccfef0ffbcf3ef00fbcc3ef0cfbc0fe
noncomputable def c87trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f3f3cf0cffc30ccfcfcc30300c0f033c30c03c3
noncomputable def c87tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3) c87trl c87trr
noncomputable def c87t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65485) c87tl c87tr
noncomputable def c87S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c87t⟩
theorem c87tll_closed : every (GhostNGram.checkLocal c87M c87S 2) c87tll.values = true := by
  decide +kernel
theorem c87tlr_closed : every (GhostNGram.checkLocal c87M c87S 2) c87tlr.values = true := by
  decide +kernel
theorem c87tl_closed : every (GhostNGram.checkLocal c87M c87S 2) c87tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12348) c87tll c87tlr (by decide +kernel) c87tll_closed c87tlr_closed
theorem c87trl_closed : every (GhostNGram.checkLocal c87M c87S 2) c87trl.values = true := by
  decide +kernel
theorem c87trr_closed : every (GhostNGram.checkLocal c87M c87S 2) c87trr.values = true := by
  decide +kernel
theorem c87tr_closed : every (GhostNGram.checkLocal c87M c87S 2) c87tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3) c87trl c87trr (by decide +kernel) c87trl_closed c87trr_closed
theorem c87t_closed : every (GhostNGram.checkLocal c87M c87S 2) c87t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65485) c87tl c87tr (by decide +kernel) c87tl_closed c87tr_closed
noncomputable def c87 : VerifiedNonhalting4 := ⟨c87M,
  GhostNGram.check_neverHalts c87M c87S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c87t_closed)⟩
noncomputable def c88M : Machine 4 := unpackMachine4 8572828657
noncomputable def c88tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf13cf3f3cf0c7c3c00c3c3030f033c
noncomputable def c88tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccf33cfcf3333f03ef3c4ccdf337c3e
noncomputable def c88t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3313) c88tl c88tr
noncomputable def c88S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c88t⟩
theorem c88tl_closed : every (GhostNGram.checkLocal c88M c88S 1) c88tl.values = true := by
  decide +kernel
theorem c88tr_closed : every (GhostNGram.checkLocal c88M c88S 1) c88tr.values = true := by
  decide +kernel
theorem c88t_closed : every (GhostNGram.checkLocal c88M c88S 1) c88t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3313) c88tl c88tr (by decide +kernel) c88tl_closed c88tr_closed
noncomputable def c88 : VerifiedNonhalting4 := ⟨c88M,
  GhostNGram.check_neverHalts c88M c88S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c88t_closed)⟩
noncomputable def c89M : Machine 4 := unpackMachine4 21372828657
noncomputable def c89t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3ffcf333ffc3ef33703e33cc0f1fff3c310ff0030f0c0c3c3ff0ccd
noncomputable def c89S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c89t⟩
theorem c89t_closed : every (GhostNGram.checkLocal c89M c89S 1) c89t.values = true := by
  decide +kernel
noncomputable def c89 : VerifiedNonhalting4 := ⟨c89M,
  GhostNGram.check_neverHalts c89M c89S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c89t_closed)⟩
noncomputable def c90M : Machine 4 := unpackMachine4 22652828657
noncomputable def c90tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33cd3cf3400f103fc4f0cd0cff03ffc000c3f0300c0f0f031
noncomputable def c90tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x30ff8f0fefc3f803fefc0f8c0fe0ff34ffcdf00fbc0fe
noncomputable def c90tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4045) c90tll c90tlr
noncomputable def c90trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c3cc3ffe3fffbfffe03ff8cffe0cff8f3fefcffbcffe
noncomputable def c90trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3fffcf3ff03ffc3fff3ffccf0ff3cfcc0ff30ffcc33ff
noncomputable def c90tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13299) c90trl c90trr
noncomputable def c90t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246782) c90tl c90tr
noncomputable def c90S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c90t⟩
theorem c90tll_closed : every (GhostNGram.checkLocal c90M c90S 2) c90tll.values = true := by
  decide +kernel
theorem c90tlr_closed : every (GhostNGram.checkLocal c90M c90S 2) c90tlr.values = true := by
  decide +kernel
theorem c90tl_closed : every (GhostNGram.checkLocal c90M c90S 2) c90tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4045) c90tll c90tlr (by decide +kernel) c90tll_closed c90tlr_closed
theorem c90trl_closed : every (GhostNGram.checkLocal c90M c90S 2) c90trl.values = true := by
  decide +kernel
theorem c90trr_closed : every (GhostNGram.checkLocal c90M c90S 2) c90trr.values = true := by
  decide +kernel
theorem c90tr_closed : every (GhostNGram.checkLocal c90M c90S 2) c90tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13299) c90trl c90trr (by decide +kernel) c90trl_closed c90trr_closed
theorem c90t_closed : every (GhostNGram.checkLocal c90M c90S 2) c90t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246782) c90tl c90tr (by decide +kernel) c90tl_closed c90tr_closed
noncomputable def c90 : VerifiedNonhalting4 := ⟨c90M,
  GhostNGram.check_neverHalts c90M c90S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c90t_closed)⟩
noncomputable def c91M : Machine 4 := unpackMachine4 11196828657
noncomputable def c91tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3f0c4303c0f0f0f031fccc3f0f0000c3f030ff0c3fcf0
noncomputable def c91tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3cc3ef00f8f03e030f8f3cd003c4f0cd3f334003e
noncomputable def c91tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62257) c91tll c91tlr
noncomputable def c91trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3cfccf0f3033ccfcf3f03fbccfe00cfbc33e3ccf800f3
noncomputable def c91trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3fccf0c33ff0cf0f33c330ffc03c3c0fff03ff30f
noncomputable def c91tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12303) c91trl c91trr
noncomputable def c91t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64574) c91tl c91tr
noncomputable def c91S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 3 3 2 0xf0c0), c91t⟩
theorem c91tll_closed : every (GhostNGram.checkLocal c91M c91S 2) c91tll.values = true := by
  decide +kernel
theorem c91tlr_closed : every (GhostNGram.checkLocal c91M c91S 2) c91tlr.values = true := by
  decide +kernel
theorem c91tl_closed : every (GhostNGram.checkLocal c91M c91S 2) c91tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62257) c91tll c91tlr (by decide +kernel) c91tll_closed c91tlr_closed
theorem c91trl_closed : every (GhostNGram.checkLocal c91M c91S 2) c91trl.values = true := by
  decide +kernel
theorem c91trr_closed : every (GhostNGram.checkLocal c91M c91S 2) c91trr.values = true := by
  decide +kernel
theorem c91tr_closed : every (GhostNGram.checkLocal c91M c91S 2) c91tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12303) c91trl c91trr (by decide +kernel) c91trl_closed c91trr_closed
theorem c91t_closed : every (GhostNGram.checkLocal c91M c91S 2) c91t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64574) c91tl c91tr (by decide +kernel) c91tl_closed c91tr_closed
noncomputable def c91 : VerifiedNonhalting4 := ⟨c91M,
  GhostNGram.check_neverHalts c91M c91S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c91t_closed)⟩
noncomputable def c92M : Machine 4 := unpackMachine4 23996828657
noncomputable def c92t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcffc3fff03fcc0ffe3c3cff03ff00f800f13c334303c000c3f0303c0c4f0fe
noncomputable def c92S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c92t⟩
theorem c92t_closed : every (GhostNGram.checkLocal c92M c92S 2) c92t.values = true := by
  decide +kernel
noncomputable def c92 : VerifiedNonhalting4 := ⟨c92M,
  GhostNGram.check_neverHalts c92M c92S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c92t_closed)⟩
noncomputable def c93M : Machine 4 := unpackMachine4 1084828657
noncomputable def c93t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcf3f3cfccd03c4ccdc0f8ffcfff0c3c00c3c300ff3c31
noncomputable def c93S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c93t⟩
theorem c93t_closed : every (GhostNGram.checkLocal c93M c93S 1) c93t.values = true := by
  decide +kernel
noncomputable def c93 : VerifiedNonhalting4 := ⟨c93M,
  GhostNGram.check_neverHalts c93M c93S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c93t_closed)⟩
noncomputable def c94M : Machine 4 := unpackMachine4 1148828657
noncomputable def c94tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xff34ffcd3cf34f0cd0cf340fcd003c43ffc3c0c4303c000c3f0300cff00ff1
noncomputable def c94tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xffccfff33cfccf0f30cfcc0ff333ffbc3fe03ff803fe303fbc0fe30ffbcffe
noncomputable def c94t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245822) c94tl c94tr
noncomputable def c94S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c94t⟩
theorem c94tl_closed : every (GhostNGram.checkLocal c94M c94S 2) c94tl.values = true := by
  decide +kernel
theorem c94tr_closed : every (GhostNGram.checkLocal c94M c94S 2) c94tr.values = true := by
  decide +kernel
theorem c94t_closed : every (GhostNGram.checkLocal c94M c94S 2) c94t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245822) c94tl c94tr (by decide +kernel) c94tl_closed c94tr_closed
noncomputable def c94 : VerifiedNonhalting4 := ⟨c94M,
  GhostNGram.check_neverHalts c94M c94S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c94t_closed)⟩
noncomputable def c95M : Machine 4 := unpackMachine4 8892828657
noncomputable def c95tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x29f604cead0002cdb059c000b36c16b0002800038c00000000600a728000180000136c0600002cdb038c
noncomputable def c95tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x15699b77040538003715014e99b7704000000328129f60bcead0abd82f3ab4014e0000a040003603281
noncomputable def c95tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 738064546484) c95tll c95tlr
noncomputable def c95trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xdd700002e98a77000048e000a04cda78fba8017c4d015779b7704fba8009c4d5eea00271357ba8017c4d
noncomputable def c95trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x15779b61bd7ba80179e3014f79b61bc05380099bb2af60bcdb5b75c0000bde000099b605cfba80179e3
noncomputable def c95tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 720886511318) c95trl c95trr
noncomputable def c95t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22513376705) c95tl c95tr
noncomputable def c95S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0x2e0bcc099cdb0bcda99b40048000), (unpackWindows 8 3 5 0x2af653ed7ba9f750156029c0028000), c95t⟩
theorem c95tll_closed : every (GhostNGram.checkLocal c95M c95S 2) c95tll.values = true := by
  decide +kernel
theorem c95tlr_closed : every (GhostNGram.checkLocal c95M c95S 2) c95tlr.values = true := by
  decide +kernel
theorem c95tl_closed : every (GhostNGram.checkLocal c95M c95S 2) c95tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 738064546484) c95tll c95tlr (by decide +kernel) c95tll_closed c95tlr_closed
theorem c95trl_closed : every (GhostNGram.checkLocal c95M c95S 2) c95trl.values = true := by
  decide +kernel
theorem c95trr_closed : every (GhostNGram.checkLocal c95M c95S 2) c95trr.values = true := by
  decide +kernel
theorem c95tr_closed : every (GhostNGram.checkLocal c95M c95S 2) c95tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 720886511318) c95trl c95trr (by decide +kernel) c95trl_closed c95trr_closed
theorem c95t_closed : every (GhostNGram.checkLocal c95M c95S 2) c95t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22513376705) c95tl c95tr (by decide +kernel) c95tl_closed c95tr_closed
noncomputable def c95 : VerifiedNonhalting4 := ⟨c95M,
  GhostNGram.check_neverHalts c95M c95S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c95t_closed)⟩
noncomputable def c96M : Machine 4 := unpackMachine4 15292828657
noncomputable def c96t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf0f303ffcf0cdf00f833fe0cff0f031000c3f0300c0f000f1
noncomputable def c96S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0xf0c0), c96t⟩
theorem c96t_closed : every (GhostNGram.checkLocal c96M c96S 2) c96t.values = true := by
  decide +kernel
noncomputable def c96 : VerifiedNonhalting4 := ⟨c96M,
  GhostNGram.check_neverHalts c96M c96S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c96t_closed)⟩
noncomputable def c97M : Machine 4 := unpackMachine4 17852828657
noncomputable def c97t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3fffc03e0cff8f0f33c0c400f1000c3f0300c0f0f0cd
noncomputable def c97S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0xf0c0), c97t⟩
theorem c97t_closed : every (GhostNGram.checkLocal c97M c97S 2) c97t.values = true := by
  decide +kernel
noncomputable def c97 : VerifiedNonhalting4 := ⟨c97M,
  GhostNGram.check_neverHalts c97M c97S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c97t_closed)⟩
noncomputable def c98M : Machine 4 := unpackMachine4 19132828657
noncomputable def c98tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf3fefcffbf0fef00f8f0fe0cff800f13c334303c000c3f0303c0c7f0cd
noncomputable def c98tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3fffffffffcffc0fff0fffff0ff0cffff03f3c3cff0f33c3fcf3ff
noncomputable def c98t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258099) c98tl c98tr
noncomputable def c98S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c98t⟩
theorem c98tl_closed : every (GhostNGram.checkLocal c98M c98S 2) c98tl.values = true := by
  decide +kernel
theorem c98tr_closed : every (GhostNGram.checkLocal c98M c98S 2) c98tr.values = true := by
  decide +kernel
theorem c98t_closed : every (GhostNGram.checkLocal c98M c98S 2) c98t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258099) c98tl c98tr (by decide +kernel) c98tl_closed c98tr_closed
noncomputable def c98 : VerifiedNonhalting4 := ⟨c98M,
  GhostNGram.check_neverHalts c98M c98S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c98t_closed)⟩
noncomputable def c99M : Machine 4 := unpackMachine4 21692828657
noncomputable def c99tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf0cd3cf34f031003c40ff10c0f033fc000c3f03003fc03ffc
noncomputable def c99tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3ffcf0f33cfccfff30cffbcffef00fbc0fef0ff83ffe
noncomputable def c99t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65485) c99tl c99tr
noncomputable def c99S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c99t⟩
theorem c99tl_closed : every (GhostNGram.checkLocal c99M c99S 2) c99tl.values = true := by
  decide +kernel
theorem c99tr_closed : every (GhostNGram.checkLocal c99M c99S 2) c99tr.values = true := by
  decide +kernel
theorem c99t_closed : every (GhostNGram.checkLocal c99M c99S 2) c99t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65485) c99tl c99tr (by decide +kernel) c99tl_closed c99tr_closed
noncomputable def c99 : VerifiedNonhalting4 := ⟨c99M,
  GhostNGram.check_neverHalts c99M c99S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c99t_closed)⟩
noncomputable def c100M : Machine 4 := unpackMachine4 22972828657
noncomputable def c100tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3cf3400f103fc4f0cd0cff03ffc000c3f0300c0f0f031
noncomputable def c100tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3ffcf0f33cfccfff30cffbcffef00fbc0fef0ff83ffe
noncomputable def c100t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65485) c100tl c100tr
noncomputable def c100S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c100t⟩
theorem c100tl_closed : every (GhostNGram.checkLocal c100M c100S 2) c100tl.values = true := by
  decide +kernel
theorem c100tr_closed : every (GhostNGram.checkLocal c100M c100S 2) c100tr.values = true := by
  decide +kernel
theorem c100t_closed : every (GhostNGram.checkLocal c100M c100S 2) c100t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65485) c100tl c100tr (by decide +kernel) c100tl_closed c100tr_closed
noncomputable def c100 : VerifiedNonhalting4 := ⟨c100M,
  GhostNGram.check_neverHalts c100M c100S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c100t_closed)⟩
noncomputable def c101M : Machine 4 := unpackMachine4 3836828657
noncomputable def c101tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfb03e0f34ccdf3373cd03340f1c3c4c3c00c3c30f0c70cd
noncomputable def c101tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfcfff3c3cf3fcfff3cf3fcf30fcf0f30ff80f333cf3f3
noncomputable def c101t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c101tl c101tr
noncomputable def c101S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c101t⟩
theorem c101tl_closed : every (GhostNGram.checkLocal c101M c101S 1) c101tl.values = true := by
  decide +kernel
theorem c101tr_closed : every (GhostNGram.checkLocal c101M c101S 1) c101tr.values = true := by
  decide +kernel
theorem c101t_closed : every (GhostNGram.checkLocal c101M c101S 1) c101t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c101tl c101tr (by decide +kernel) c101tl_closed c101tr_closed
noncomputable def c101 : VerifiedNonhalting4 := ⟨c101M,
  GhostNGram.check_neverHalts c101M c101S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c101t_closed)⟩
noncomputable def c102M : Machine 4 := unpackMachine4 11516828657
noncomputable def c102t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xff30cf3c0cf303cf8f0f300fcc00f13c334303c000c3f0303c0c7c03e
noncomputable def c102S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0xf0c0), c102t⟩
theorem c102t_closed : every (GhostNGram.checkLocal c102M c102S 2) c102t.values = true := by
  decide +kernel
noncomputable def c102 : VerifiedNonhalting4 := ⟨c102M,
  GhostNGram.check_neverHalts c102M c102S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c102t_closed)⟩
noncomputable def c103M : Machine 4 := unpackMachine4 16636828657
noncomputable def c103t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfffffffcf3c0f8cf30ffc0f13334c3c00c3c30f0c7ccd
noncomputable def c103S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c103t⟩
theorem c103t_closed : every (GhostNGram.checkLocal c103M c103S 1) c103t.values = true := by
  decide +kernel
noncomputable def c103 : VerifiedNonhalting4 := ⟨c103M,
  GhostNGram.check_neverHalts c103M c103S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c103t_closed)⟩
noncomputable def c104M : Machine 4 := unpackMachine4 21756828657
noncomputable def c104tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xffcd3cf343fcd3c33400f103fc433cd0fff033fc03ff00ff0000c3f0300c0f0f031
noncomputable def c104tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3ffc3fff3ffccf3f30ffcc33ff3c3cccffef3ff8c3fe303fbc0fef0ff833f3
noncomputable def c104t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245822) c104tl c104tr
noncomputable def c104S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c104t⟩
theorem c104tl_closed : every (GhostNGram.checkLocal c104M c104S 2) c104tl.values = true := by
  decide +kernel
theorem c104tr_closed : every (GhostNGram.checkLocal c104M c104S 2) c104tr.values = true := by
  decide +kernel
theorem c104t_closed : every (GhostNGram.checkLocal c104M c104S 2) c104t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245822) c104tl c104tr (by decide +kernel) c104tl_closed c104tr_closed
noncomputable def c104 : VerifiedNonhalting4 := ⟨c104M,
  GhostNGram.check_neverHalts c104M c104S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c104t_closed)⟩
noncomputable def c105M : Machine 4 := unpackMachine4 23036828657
noncomputable def c105t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xff30cffc0ffef00f803fe3c3cc00f13c334303c000c3f0303c0c40fcd
noncomputable def c105S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c105t⟩
theorem c105t_closed : every (GhostNGram.checkLocal c105M c105S 2) c105t.values = true := by
  decide +kernel
noncomputable def c105 : VerifiedNonhalting4 := ⟨c105M,
  GhostNGram.check_neverHalts c105M c105S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c105t_closed)⟩
noncomputable def c106M : Machine 4 := unpackMachine4 24316828657
noncomputable def c106t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xff30cfffc03e03ff8f0f33c0c400f1000c3f0300c0f0f0cd
noncomputable def c106S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c106t⟩
theorem c106t_closed : every (GhostNGram.checkLocal c106M c106S 2) c106t.values = true := by
  decide +kernel
noncomputable def c106 : VerifiedNonhalting4 := ⟨c106M,
  GhostNGram.check_neverHalts c106M c106S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c106t_closed)⟩
noncomputable def c107M : Machine 4 := unpackMachine4 3268657
noncomputable def c107tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c4cf133f3cfcf0c70f030f3c3000c303003c3c3c
noncomputable def c107tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf0efc38c0ef03830ef034ccd0fc4ff1ffc7ccd
noncomputable def c107t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c107tl c107tr
noncomputable def c107S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c107t⟩
theorem c107tl_closed : every (GhostNGram.checkLocal c107M c107S 1) c107tl.values = true := by
  decide +kernel
theorem c107tr_closed : every (GhostNGram.checkLocal c107M c107S 1) c107tr.values = true := by
  decide +kernel
theorem c107t_closed : every (GhostNGram.checkLocal c107M c107S 1) c107t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c107tl c107tr (by decide +kernel) c107tl_closed c107tr_closed
noncomputable def c107 : VerifiedNonhalting4 := ⟨c107M,
  GhostNGram.check_neverHalts c107M c107S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c107t_closed)⟩
noncomputable def c108M : Machine 4 := unpackMachine4 6468657
noncomputable def c108t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c3bf0ef33430ecc380f1c3c4c3c00c3c30f0c4ccd
noncomputable def c108S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c108t⟩
theorem c108t_closed : every (GhostNGram.checkLocal c108M c108S 1) c108t.values = true := by
  decide +kernel
noncomputable def c108 : VerifiedNonhalting4 := ⟨c108M,
  GhostNGram.check_neverHalts c108M c108S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c108t_closed)⟩
noncomputable def c109M : Machine 4 := unpackMachine4 1290308657
noncomputable def c109t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf3c3bf0e0c380c2c30b30e33340f1c3c4c3c00c3c30f0c7ccd
noncomputable def c109S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c109t⟩
theorem c109t_closed : every (GhostNGram.checkLocal c109M c109S 1) c109t.values = true := by
  decide +kernel
noncomputable def c109 : VerifiedNonhalting4 := ⟨c109M,
  GhostNGram.check_neverHalts c109M c109S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c109t_closed)⟩
noncomputable def c110M : Machine 4 := unpackMachine4 7690308657
noncomputable def c110tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf1f0c40f1c3c4c3c00c3030f0c3c3c
noncomputable def c110tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcc38f0efc3b0c23337ccd030830e
noncomputable def c110t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c110tl c110tr
noncomputable def c110S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c110t⟩
theorem c110tl_closed : every (GhostNGram.checkLocal c110M c110S 1) c110tl.values = true := by
  decide +kernel
theorem c110tr_closed : every (GhostNGram.checkLocal c110M c110S 1) c110tr.values = true := by
  decide +kernel
theorem c110t_closed : every (GhostNGram.checkLocal c110M c110S 1) c110t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c110tl c110tr (by decide +kernel) c110tl_closed c110tr_closed
noncomputable def c110 : VerifiedNonhalting4 := ⟨c110M,
  GhostNGram.check_neverHalts c110M c110S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c110t_closed)⟩
noncomputable def c111M : Machine 4 := unpackMachine4 15370308657
noncomputable def c111t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcf0efc3830e030b0c2cc38ccd03c70f130c4030f0c0c3cf0c7ccd
noncomputable def c111S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c111t⟩
theorem c111t_closed : every (GhostNGram.checkLocal c111M c111S 1) c111t.values = true := by
  decide +kernel
noncomputable def c111 : VerifiedNonhalting4 := ⟨c111M,
  GhostNGram.check_neverHalts c111M c111S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c111t_closed)⟩
noncomputable def c112M : Machine 4 := unpackMachine4 21770308657
noncomputable def c112t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f3c3bf0e0c380c2c30b30e33340f1c3c4c3c00c3c30f0c7ccd
noncomputable def c112S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c112t⟩
theorem c112t_closed : every (GhostNGram.checkLocal c112M c112S 1) c112t.values = true := by
  decide +kernel
noncomputable def c112 : VerifiedNonhalting4 := ⟨c112M,
  GhostNGram.check_neverHalts c112M c112S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c112t_closed)⟩
noncomputable def c113M : Machine 4 := unpackMachine4 23050308657
noncomputable def c113t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f3c3bf0e0c380c2c30b30e33340f1c3c4c3c00c3c30f0c7ccd
noncomputable def c113S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c113t⟩
theorem c113t_closed : every (GhostNGram.checkLocal c113M c113S 1) c113t.values = true := by
  decide +kernel
noncomputable def c113 : VerifiedNonhalting4 := ⟨c113M,
  GhostNGram.check_neverHalts c113M c113S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c113t_closed)⟩
noncomputable def c114M : Machine 4 := unpackMachine4 75108657
noncomputable def c114tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffc43f13fc4cf1f0c40f1f3c4cfc30f3c3c03c0030c0c3c30c3c3cfc
noncomputable def c114tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f030c0cf03300cf0efc3bc03f03b0c2303b0023337ccd030830e
noncomputable def c114t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15373) c114tl c114tr
noncomputable def c114S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c114t⟩
theorem c114tl_closed : every (GhostNGram.checkLocal c114M c114S 1) c114tl.values = true := by
  decide +kernel
theorem c114tr_closed : every (GhostNGram.checkLocal c114M c114S 1) c114tr.values = true := by
  decide +kernel
theorem c114t_closed : every (GhostNGram.checkLocal c114M c114S 1) c114t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15373) c114tl c114tr (by decide +kernel) c114tl_closed c114tr_closed
noncomputable def c114 : VerifiedNonhalting4 := ⟨c114M,
  GhostNGram.check_neverHalts c114M c114S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c114t_closed)⟩
noncomputable def c115M : Machine 4 := unpackMachine4 139108657
noncomputable def c115tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc2c3c4ccdf337c3100c3c3030f00f1
noncomputable def c115tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc0f3033c0ff0e0c3b30e3c38303
noncomputable def c115t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12482) c115tl c115tr
noncomputable def c115S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c115t⟩
theorem c115tl_closed : every (GhostNGram.checkLocal c115M c115S 1) c115tl.values = true := by
  decide +kernel
theorem c115tr_closed : every (GhostNGram.checkLocal c115M c115S 1) c115tr.values = true := by
  decide +kernel
theorem c115t_closed : every (GhostNGram.checkLocal c115M c115S 1) c115t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12482) c115tl c115tr (by decide +kernel) c115tl_closed c115tr_closed
noncomputable def c115 : VerifiedNonhalting4 := ⟨c115M,
  GhostNGram.check_neverHalts c115M c115S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c115t_closed)⟩
noncomputable def c116M : Machine 4 := unpackMachine4 203108657
noncomputable def c116t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f030c0cf033c3b0c20c3bf0ef3340f13334c3c00c3c30f0c40c2
noncomputable def c116S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c116t⟩
theorem c116t_closed : every (GhostNGram.checkLocal c116M c116S 1) c116t.values = true := by
  decide +kernel
noncomputable def c116 : VerifiedNonhalting4 := ⟨c116M,
  GhostNGram.check_neverHalts c116M c116S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c116t_closed)⟩
noncomputable def c117M : Machine 4 := unpackMachine4 395108657
noncomputable def c117tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcf0c3cf0f0f3cf3c3ff000c3c30fcc003c
noncomputable def c117tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0d03c7cf1ffc4f31fff0c31f0c7f31
noncomputable def c117tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15612) c117tll c117tlr
noncomputable def c117trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf080c2c3083c2ff370023337ccd3f37302
noncomputable def c117trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f03f00c3033c0ff0ef03830e3c38c03
noncomputable def c117tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c117trl c117trr
noncomputable def c117t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16141) c117tl c117tr
noncomputable def c117S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c117t⟩
theorem c117tll_closed : every (GhostNGram.checkLocal c117M c117S 1) c117tll.values = true := by
  decide +kernel
theorem c117tlr_closed : every (GhostNGram.checkLocal c117M c117S 1) c117tlr.values = true := by
  decide +kernel
theorem c117tl_closed : every (GhostNGram.checkLocal c117M c117S 1) c117tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15612) c117tll c117tlr (by decide +kernel) c117tll_closed c117tlr_closed
theorem c117trl_closed : every (GhostNGram.checkLocal c117M c117S 1) c117trl.values = true := by
  decide +kernel
theorem c117trr_closed : every (GhostNGram.checkLocal c117M c117S 1) c117trr.values = true := by
  decide +kernel
theorem c117tr_closed : every (GhostNGram.checkLocal c117M c117S 1) c117tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c117trl c117trr (by decide +kernel) c117trl_closed c117trr_closed
theorem c117t_closed : every (GhostNGram.checkLocal c117M c117S 1) c117t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16141) c117tl c117tr (by decide +kernel) c117tl_closed c117tr_closed
noncomputable def c117 : VerifiedNonhalting4 := ⟨c117M,
  GhostNGram.check_neverHalts c117M c117S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c117t_closed)⟩
noncomputable def c118M : Machine 4 := unpackMachine4 459108657
noncomputable def c118tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfcf3cfc30f3c3c3cf3f30f3c3c3000c0c303cc3ff0
noncomputable def c118tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f0d033400d3037c0d03c7cf100c7c31fcc7ff1
noncomputable def c118tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c118tll c118tlr
noncomputable def c118trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c2cf0b302030b0c2000b002f334fcdff34302
noncomputable def c118trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf03fc0cc03f00c3033c3bf0e303bc0e0c38003
noncomputable def c118tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 14) c118trl c118trr
noncomputable def c118t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c118tl c118tr
noncomputable def c118S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c118t⟩
theorem c118tll_closed : every (GhostNGram.checkLocal c118M c118S 1) c118tll.values = true := by
  decide +kernel
theorem c118tlr_closed : every (GhostNGram.checkLocal c118M c118S 1) c118tlr.values = true := by
  decide +kernel
theorem c118tl_closed : every (GhostNGram.checkLocal c118M c118S 1) c118tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c118tll c118tlr (by decide +kernel) c118tll_closed c118tlr_closed
theorem c118trl_closed : every (GhostNGram.checkLocal c118M c118S 1) c118trl.values = true := by
  decide +kernel
theorem c118trr_closed : every (GhostNGram.checkLocal c118M c118S 1) c118trr.values = true := by
  decide +kernel
theorem c118tr_closed : every (GhostNGram.checkLocal c118M c118S 1) c118tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 14) c118trl c118trr (by decide +kernel) c118trl_closed c118trr_closed
theorem c118t_closed : every (GhostNGram.checkLocal c118M c118S 1) c118t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c118tl c118tr (by decide +kernel) c118tl_closed c118tr_closed
noncomputable def c118 : VerifiedNonhalting4 := ⟨c118M,
  GhostNGram.check_neverHalts c118M c118S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c118t_closed)⟩
noncomputable def c119M : Machine 4 := unpackMachine4 523108657
noncomputable def c119tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3f3c3c3cf3f3cf3c3ff000c3c30fcc0c3c
noncomputable def c119tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f37f0d3337ccdf3c7ff1f0c7f3103c7c0d
noncomputable def c119tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c119tll c119tlr
noncomputable def c119trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30383c2cf0800ecc080c2000b0020c0b0c2
noncomputable def c119trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f03f00c3033c0c0030c38f0efc38c03
noncomputable def c119tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15374) c119trl c119trr
noncomputable def c119t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16333) c119tl c119tr
noncomputable def c119S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c119t⟩
theorem c119tll_closed : every (GhostNGram.checkLocal c119M c119S 1) c119tll.values = true := by
  decide +kernel
theorem c119tlr_closed : every (GhostNGram.checkLocal c119M c119S 1) c119tlr.values = true := by
  decide +kernel
theorem c119tl_closed : every (GhostNGram.checkLocal c119M c119S 1) c119tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c119tll c119tlr (by decide +kernel) c119tll_closed c119tlr_closed
theorem c119trl_closed : every (GhostNGram.checkLocal c119M c119S 1) c119trl.values = true := by
  decide +kernel
theorem c119trr_closed : every (GhostNGram.checkLocal c119M c119S 1) c119trr.values = true := by
  decide +kernel
theorem c119tr_closed : every (GhostNGram.checkLocal c119M c119S 1) c119tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15374) c119trl c119trr (by decide +kernel) c119trl_closed c119trr_closed
theorem c119t_closed : every (GhostNGram.checkLocal c119M c119S 1) c119t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16333) c119tl c119tr (by decide +kernel) c119tl_closed c119tr_closed
noncomputable def c119 : VerifiedNonhalting4 := ⟨c119M,
  GhostNGram.check_neverHalts c119M c119S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c119t_closed)⟩
noncomputable def c120M : Machine 4 := unpackMachine4 715108657
noncomputable def c120tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3cf0f3cf03fc3ff03cc3f3000c0c30f0c0cf0
noncomputable def c120tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f0d0337cf1ffc7c0df0c7f31fcf3cfcfff00f1
noncomputable def c120tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3900) c120tll c120tlr
noncomputable def c120trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c2cf0b302030b0c2ff37002f3343cd3f34302
noncomputable def c120trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfccfc330cccf33fc38033f03830e3c38c33
noncomputable def c120tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c120trl c120trr
noncomputable def c120t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c120tl c120tr
noncomputable def c120S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c120t⟩
theorem c120tll_closed : every (GhostNGram.checkLocal c120M c120S 1) c120tll.values = true := by
  decide +kernel
theorem c120tlr_closed : every (GhostNGram.checkLocal c120M c120S 1) c120tlr.values = true := by
  decide +kernel
theorem c120tl_closed : every (GhostNGram.checkLocal c120M c120S 1) c120tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3900) c120tll c120tlr (by decide +kernel) c120tll_closed c120tlr_closed
theorem c120trl_closed : every (GhostNGram.checkLocal c120M c120S 1) c120trl.values = true := by
  decide +kernel
theorem c120trr_closed : every (GhostNGram.checkLocal c120M c120S 1) c120trr.values = true := by
  decide +kernel
theorem c120tr_closed : every (GhostNGram.checkLocal c120M c120S 1) c120tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c120trl c120trr (by decide +kernel) c120trl_closed c120trr_closed
theorem c120t_closed : every (GhostNGram.checkLocal c120M c120S 1) c120t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c120tl c120tr (by decide +kernel) c120tl_closed c120tr_closed
noncomputable def c120 : VerifiedNonhalting4 := ⟨c120M,
  GhostNGram.check_neverHalts c120M c120S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c120t_closed)⟩
noncomputable def c121M : Machine 4 := unpackMachine4 779108657
noncomputable def c121tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccd03c4cf1f3c7c3c00c3c3030f3c31
noncomputable def c121tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfccc3333cccf0e030b0c20c3bf0e
noncomputable def c121t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c121tl c121tr
noncomputable def c121S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c121t⟩
theorem c121tl_closed : every (GhostNGram.checkLocal c121M c121S 1) c121tl.values = true := by
  decide +kernel
theorem c121tr_closed : every (GhostNGram.checkLocal c121M c121S 1) c121tr.values = true := by
  decide +kernel
theorem c121t_closed : every (GhostNGram.checkLocal c121M c121S 1) c121t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c121tl c121tr (by decide +kernel) c121tl_closed c121tr_closed
noncomputable def c121 : VerifiedNonhalting4 := ⟨c121M,
  GhostNGram.check_neverHalts c121M c121S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c121t_closed)⟩
noncomputable def c122M : Machine 4 := unpackMachine4 1035108657
noncomputable def c122tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f0cfcf0f0f3cfcf3cf0ffc3f3000c3c3003c0c3c
noncomputable def c122tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c0d3c343f1ffc4c0dfcc40f13ff3ffcf0c7cf1
noncomputable def c122tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15612) c122tll c122tlr
noncomputable def c122trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0b3c2cc080c2c308002c008fcd3337ccdff34302
noncomputable def c122trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf33fcccc33f0cc3333c3bf0e303bc0e0c38033
noncomputable def c122tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 14) c122trl c122trr
noncomputable def c122t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16141) c122tl c122tr
noncomputable def c122S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c122t⟩
theorem c122tll_closed : every (GhostNGram.checkLocal c122M c122S 1) c122tll.values = true := by
  decide +kernel
theorem c122tlr_closed : every (GhostNGram.checkLocal c122M c122S 1) c122tlr.values = true := by
  decide +kernel
theorem c122tl_closed : every (GhostNGram.checkLocal c122M c122S 1) c122tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15612) c122tll c122tlr (by decide +kernel) c122tll_closed c122tlr_closed
theorem c122trl_closed : every (GhostNGram.checkLocal c122M c122S 1) c122trl.values = true := by
  decide +kernel
theorem c122trr_closed : every (GhostNGram.checkLocal c122M c122S 1) c122trr.values = true := by
  decide +kernel
theorem c122tr_closed : every (GhostNGram.checkLocal c122M c122S 1) c122tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 14) c122trl c122trr (by decide +kernel) c122trl_closed c122trr_closed
theorem c122t_closed : every (GhostNGram.checkLocal c122M c122S 1) c122t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16141) c122tl c122tr (by decide +kernel) c122tl_closed c122tr_closed
noncomputable def c122 : VerifiedNonhalting4 := ⟨c122M,
  GhostNGram.check_neverHalts c122M c122S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c122t_closed)⟩
noncomputable def c123M : Machine 4 := unpackMachine4 1099108657
noncomputable def c123tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3f3c3c3cf3f3cf3c3ff000c3c30fcc0c3c
noncomputable def c123tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccdf037f0d0337cf1f0c7f3103c7ff1
noncomputable def c123tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c123tll c123tlr
noncomputable def c123trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303b0c20f0b3c20c0b3023f37fcdc0080c2
noncomputable def c123trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f33f0cc3333ccc0330c38f0efc38c33
noncomputable def c123tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15374) c123trl c123trr
noncomputable def c123t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c123tl c123tr
noncomputable def c123S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c123t⟩
theorem c123tll_closed : every (GhostNGram.checkLocal c123M c123S 1) c123tll.values = true := by
  decide +kernel
theorem c123tlr_closed : every (GhostNGram.checkLocal c123M c123S 1) c123tlr.values = true := by
  decide +kernel
theorem c123tl_closed : every (GhostNGram.checkLocal c123M c123S 1) c123tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c123tll c123tlr (by decide +kernel) c123tll_closed c123tlr_closed
theorem c123trl_closed : every (GhostNGram.checkLocal c123M c123S 1) c123trl.values = true := by
  decide +kernel
theorem c123trr_closed : every (GhostNGram.checkLocal c123M c123S 1) c123trr.values = true := by
  decide +kernel
theorem c123tr_closed : every (GhostNGram.checkLocal c123M c123S 1) c123tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15374) c123trl c123trr (by decide +kernel) c123trl_closed c123trr_closed
theorem c123t_closed : every (GhostNGram.checkLocal c123M c123S 1) c123t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c123tl c123tr (by decide +kernel) c123tl_closed c123tr_closed
noncomputable def c123 : VerifiedNonhalting4 := ⟨c123M,
  GhostNGram.check_neverHalts c123M c123S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c123t_closed)⟩
noncomputable def c124M : Machine 4 := unpackMachine4 1163108657
noncomputable def c124t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x333303338033300c380cc233308330e0030800f13c334303c000c3f0303c0c4c0c2
noncomputable def c124S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 3 3 2 0xf0c0), c124t⟩
theorem c124t_closed : every (GhostNGram.checkLocal c124M c124S 2) c124t.values = true := by
  decide +kernel
noncomputable def c124 : VerifiedNonhalting4 := ⟨c124M,
  GhostNGram.check_neverHalts c124M c124S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c124t_closed)⟩
noncomputable def c125M : Machine 4 := unpackMachine4 1291908657
noncomputable def c125tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf1f0c40f1c3c4c3c00c3030f0c3c3c
noncomputable def c125tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0fcc38f0efc3b0f23337ccd03c830e
noncomputable def c125t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c125tl c125tr
noncomputable def c125S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c125t⟩
theorem c125tl_closed : every (GhostNGram.checkLocal c125M c125S 1) c125tl.values = true := by
  decide +kernel
theorem c125tr_closed : every (GhostNGram.checkLocal c125M c125S 1) c125tr.values = true := by
  decide +kernel
theorem c125t_closed : every (GhostNGram.checkLocal c125M c125S 1) c125t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c125tl c125tr (by decide +kernel) c125tl_closed c125tr_closed
noncomputable def c125 : VerifiedNonhalting4 := ⟨c125M,
  GhostNGram.check_neverHalts c125M c125S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c125t_closed)⟩
noncomputable def c126M : Machine 4 := unpackMachine4 7691908657
noncomputable def c126tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f130c7c3103c703c00c3c3000f0c3c
noncomputable def c126tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303cf0efc3830ef3340f2c3cb30e
noncomputable def c126t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c126tl c126tr
noncomputable def c126S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c126t⟩
theorem c126tl_closed : every (GhostNGram.checkLocal c126M c126S 1) c126tl.values = true := by
  decide +kernel
theorem c126tr_closed : every (GhostNGram.checkLocal c126M c126S 1) c126tr.values = true := by
  decide +kernel
theorem c126t_closed : every (GhostNGram.checkLocal c126M c126S 1) c126t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c126tl c126tr (by decide +kernel) c126tl_closed c126tr_closed
noncomputable def c126 : VerifiedNonhalting4 := ⟨c126M,
  GhostNGram.check_neverHalts c126M c126S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c126t_closed)⟩
noncomputable def c127M : Machine 4 := unpackMachine4 14091908657
noncomputable def c127t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc3f3c3bf0e0c380f2c3cb30e33340f1c3c4c3c00c3c30f0c7ccd
noncomputable def c127S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c127t⟩
theorem c127t_closed : every (GhostNGram.checkLocal c127M c127S 1) c127t.values = true := by
  decide +kernel
noncomputable def c127 : VerifiedNonhalting4 := ⟨c127M,
  GhostNGram.check_neverHalts c127M c127S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c127t_closed)⟩
noncomputable def c128M : Machine 4 := unpackMachine4 15371908657
noncomputable def c128t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc3f3c3bf0e0c380f2c3cb30e33340f1c3c4c3c00c3c30f0c7ccd
noncomputable def c128S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c128t⟩
theorem c128t_closed : every (GhostNGram.checkLocal c128M c128S 1) c128t.values = true := by
  decide +kernel
noncomputable def c128 : VerifiedNonhalting4 := ⟨c128M,
  GhostNGram.check_neverHalts c128M c128S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c128t_closed)⟩
noncomputable def c129M : Machine 4 := unpackMachine4 76708657
noncomputable def c129tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf33403230340f1c3c4ccd30c40fcc3f003c00c3c3030f3c31
noncomputable def c129tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfc3ff0c3c3030f0c3cf0f30e3c3b00ec3c800e0c3bf0e
noncomputable def c129t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c129tl c129tr
noncomputable def c129S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c129t⟩
theorem c129tl_closed : every (GhostNGram.checkLocal c129M c129S 1) c129tl.values = true := by
  decide +kernel
theorem c129tr_closed : every (GhostNGram.checkLocal c129M c129S 1) c129tr.values = true := by
  decide +kernel
theorem c129t_closed : every (GhostNGram.checkLocal c129M c129S 1) c129t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c129tl c129tr (by decide +kernel) c129tl_closed c129tr_closed
noncomputable def c129 : VerifiedNonhalting4 := ⟨c129M,
  GhostNGram.check_neverHalts c129M c129S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c129t_closed)⟩
noncomputable def c130M : Machine 4 := unpackMachine4 204708657
noncomputable def c130tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3c800ef33403203c80f1c3c4c3c00c3c30f0c4ccd
noncomputable def c130tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfc3ff0f0c30f0f3c3033b0cecc38f0efc380c3
noncomputable def c130t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 782) c130tl c130tr
noncomputable def c130S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c130t⟩
theorem c130tl_closed : every (GhostNGram.checkLocal c130M c130S 1) c130tl.values = true := by
  decide +kernel
theorem c130tr_closed : every (GhostNGram.checkLocal c130M c130S 1) c130tr.values = true := by
  decide +kernel
theorem c130t_closed : every (GhostNGram.checkLocal c130M c130S 1) c130t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 782) c130tl c130tr (by decide +kernel) c130tl_closed c130tr_closed
noncomputable def c130 : VerifiedNonhalting4 := ⟨c130M,
  GhostNGram.check_neverHalts c130M c130S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c130t_closed)⟩
noncomputable def c131M : Machine 4 := unpackMachine4 396708657
noncomputable def c131tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cf0c3cf0f033cfcc3cf000c3c300cc3ff0
noncomputable def c131tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf037cf13fc7ff1fcc40f1f3f3ffcf0c4cf1
noncomputable def c131tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16188) c131tll c131tlr
noncomputable def c131trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfc80f2c3c83f2ff370323337ccd3f37332
noncomputable def c131trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fc3f30c3c33f0ff0ef03830e3c38cc3
noncomputable def c131tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c131trl c131trr
noncomputable def c131t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16141) c131tl c131tr
noncomputable def c131S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c131t⟩
theorem c131tll_closed : every (GhostNGram.checkLocal c131M c131S 1) c131tll.values = true := by
  decide +kernel
theorem c131tlr_closed : every (GhostNGram.checkLocal c131M c131S 1) c131tlr.values = true := by
  decide +kernel
theorem c131tl_closed : every (GhostNGram.checkLocal c131M c131S 1) c131tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16188) c131tll c131tlr (by decide +kernel) c131tll_closed c131tlr_closed
theorem c131trl_closed : every (GhostNGram.checkLocal c131M c131S 1) c131trl.values = true := by
  decide +kernel
theorem c131trr_closed : every (GhostNGram.checkLocal c131M c131S 1) c131trr.values = true := by
  decide +kernel
theorem c131tr_closed : every (GhostNGram.checkLocal c131M c131S 1) c131tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c131trl c131trr (by decide +kernel) c131trl_closed c131trr_closed
theorem c131t_closed : every (GhostNGram.checkLocal c131M c131S 1) c131t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16141) c131tl c131tr (by decide +kernel) c131tl_closed c131tr_closed
noncomputable def c131 : VerifiedNonhalting4 := ⟨c131M,
  GhostNGram.check_neverHalts c131M c131S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c131t_closed)⟩
noncomputable def c132M : Machine 4 := unpackMachine4 460708657
noncomputable def c132tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfcf3cfc30f3c3c3cf3cf03fc3f3000c3c3033c3ff0
noncomputable def c132tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f0d3337c0d0c34f0d03c7cf1f0c4331fcc7ff1
noncomputable def c132tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c132tll c132tlr
noncomputable def c132trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f2cfcb33203cb0f200cb0320f34fcdff34332
noncomputable def c132trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfc3ff0ccc3f30c3c33c3bf0e303bc0e0c380c3
noncomputable def c132tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 14) c132trl c132trr
noncomputable def c132t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c132tl c132tr
noncomputable def c132S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c132t⟩
theorem c132tll_closed : every (GhostNGram.checkLocal c132M c132S 1) c132tll.values = true := by
  decide +kernel
theorem c132tlr_closed : every (GhostNGram.checkLocal c132M c132S 1) c132tlr.values = true := by
  decide +kernel
theorem c132tl_closed : every (GhostNGram.checkLocal c132M c132S 1) c132tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c132tll c132tlr (by decide +kernel) c132tll_closed c132tlr_closed
theorem c132trl_closed : every (GhostNGram.checkLocal c132M c132S 1) c132trl.values = true := by
  decide +kernel
theorem c132trr_closed : every (GhostNGram.checkLocal c132M c132S 1) c132trr.values = true := by
  decide +kernel
theorem c132tr_closed : every (GhostNGram.checkLocal c132M c132S 1) c132tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 14) c132trl c132trr (by decide +kernel) c132trl_closed c132trr_closed
theorem c132t_closed : every (GhostNGram.checkLocal c132M c132S 1) c132t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c132tl c132tr (by decide +kernel) c132tl_closed c132tr_closed
noncomputable def c132 : VerifiedNonhalting4 := ⟨c132M,
  GhostNGram.check_neverHalts c132M c132S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c132t_closed)⟩
noncomputable def c133M : Machine 4 := unpackMachine4 524708657
noncomputable def c133tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3f3c3c3cf3f3cf3c3ff000c3c30fcc0c3c
noncomputable def c133tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccdf037f0d3337cf1f0c7f3103c7ff1
noncomputable def c133tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c133tll c133tlr
noncomputable def c133trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0ec3c83f2cfcb332ff370320cc80f2
noncomputable def c133trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fc3f30c3c33f0c0c30c38f0efc38cc3
noncomputable def c133tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15374) c133trl c133trr
noncomputable def c133t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c133tl c133tr
noncomputable def c133S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c133t⟩
theorem c133tll_closed : every (GhostNGram.checkLocal c133M c133S 1) c133tll.values = true := by
  decide +kernel
theorem c133tlr_closed : every (GhostNGram.checkLocal c133M c133S 1) c133tlr.values = true := by
  decide +kernel
theorem c133tl_closed : every (GhostNGram.checkLocal c133M c133S 1) c133tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c133tll c133tlr (by decide +kernel) c133tll_closed c133tlr_closed
theorem c133trl_closed : every (GhostNGram.checkLocal c133M c133S 1) c133trl.values = true := by
  decide +kernel
theorem c133trr_closed : every (GhostNGram.checkLocal c133M c133S 1) c133trr.values = true := by
  decide +kernel
theorem c133tr_closed : every (GhostNGram.checkLocal c133M c133S 1) c133tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15374) c133trl c133trr (by decide +kernel) c133trl_closed c133trr_closed
theorem c133t_closed : every (GhostNGram.checkLocal c133M c133S 1) c133t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c133tl c133tr (by decide +kernel) c133tl_closed c133tr_closed
noncomputable def c133 : VerifiedNonhalting4 := ⟨c133M,
  GhostNGram.check_neverHalts c133M c133S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c133t_closed)⟩
noncomputable def c134M : Machine 4 := unpackMachine4 716708657
noncomputable def c134tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf33703203c7c0d3334cfcf3f0c3c00c3c30f0f3c31
noncomputable def c134tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff3ffcccf3f3cc3f30c38f0ec3c8c0ef03bf0e
noncomputable def c134t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c134tl c134tr
noncomputable def c134S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c134t⟩
theorem c134tl_closed : every (GhostNGram.checkLocal c134M c134S 1) c134tl.values = true := by
  decide +kernel
theorem c134tr_closed : every (GhostNGram.checkLocal c134M c134S 1) c134tr.values = true := by
  decide +kernel
theorem c134t_closed : every (GhostNGram.checkLocal c134M c134S 1) c134t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c134tl c134tr (by decide +kernel) c134tl_closed c134tr_closed
noncomputable def c134 : VerifiedNonhalting4 := ⟨c134M,
  GhostNGram.check_neverHalts c134M c134S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c134t_closed)⟩
noncomputable def c135M : Machine 4 := unpackMachine4 780708657
noncomputable def c135t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff30fccff33c3b0f20c3bf0ef3340f13334c3c00c3c30f0c40f2
noncomputable def c135S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c135t⟩
theorem c135t_closed : every (GhostNGram.checkLocal c135M c135S 1) c135t.values = true := by
  decide +kernel
noncomputable def c135 : VerifiedNonhalting4 := ⟨c135M,
  GhostNGram.check_neverHalts c135M c135S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c135t_closed)⟩
noncomputable def c136M : Machine 4 := unpackMachine4 844708657
noncomputable def c136tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc038c0e03c8032c0cb0f233340f1c3c4c3c00c3c30f0c7ccd
noncomputable def c136tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fcfff30fcccf3f3cf3f303ccccef338f0e0c3b30efc3b0f3
noncomputable def c136t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15374) c136tl c136tr
noncomputable def c136S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c136t⟩
theorem c136tl_closed : every (GhostNGram.checkLocal c136M c136S 1) c136tl.values = true := by
  decide +kernel
theorem c136tr_closed : every (GhostNGram.checkLocal c136M c136S 1) c136tr.values = true := by
  decide +kernel
theorem c136t_closed : every (GhostNGram.checkLocal c136M c136S 1) c136t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15374) c136tl c136tr (by decide +kernel) c136tl_closed c136tr_closed
noncomputable def c136 : VerifiedNonhalting4 := ⟨c136M,
  GhostNGram.check_neverHalts c136M c136S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c136t_closed)⟩
noncomputable def c137M : Machine 4 := unpackMachine4 1036708657
noncomputable def c137tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfcd3337ccd0fc7c3103c7c0d3ff0cfc0ff03f000c3c3030f3ffc
noncomputable def c137tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff30fccff333ccf0efc3bcf3f03b3f2303b0f2c0c80f20fc830e
noncomputable def c137t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16333) c137tl c137tr
noncomputable def c137S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c137t⟩
theorem c137tl_closed : every (GhostNGram.checkLocal c137M c137S 1) c137tl.values = true := by
  decide +kernel
theorem c137tr_closed : every (GhostNGram.checkLocal c137M c137S 1) c137tr.values = true := by
  decide +kernel
theorem c137t_closed : every (GhostNGram.checkLocal c137M c137S 1) c137t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16333) c137tl c137tr (by decide +kernel) c137tl_closed c137tr_closed
noncomputable def c137 : VerifiedNonhalting4 := ⟨c137M,
  GhostNGram.check_neverHalts c137M c137S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c137t_closed)⟩
noncomputable def c138M : Machine 4 := unpackMachine4 1100708657
noncomputable def c138tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfcf3f3c3c3cf3f3cf3c3ff000c3c30fcc0c3c
noncomputable def c138tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3337ff1f037f0d03c7cf1fff3c31fcc43f1
noncomputable def c138tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4092) c138tll c138tlr
noncomputable def c138trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfc80f2c3c83f2c0c83320f34fcdff37332
noncomputable def c138trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffcfcf30fccff3fc380f3f03830e3c38cf3
noncomputable def c138tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c138trl c138trr
noncomputable def c138t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c138tl c138tr
noncomputable def c138S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c138t⟩
theorem c138tll_closed : every (GhostNGram.checkLocal c138M c138S 1) c138tll.values = true := by
  decide +kernel
theorem c138tlr_closed : every (GhostNGram.checkLocal c138M c138S 1) c138tlr.values = true := by
  decide +kernel
theorem c138tl_closed : every (GhostNGram.checkLocal c138M c138S 1) c138tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4092) c138tll c138tlr (by decide +kernel) c138tll_closed c138tlr_closed
theorem c138trl_closed : every (GhostNGram.checkLocal c138M c138S 1) c138trl.values = true := by
  decide +kernel
theorem c138trr_closed : every (GhostNGram.checkLocal c138M c138S 1) c138trr.values = true := by
  decide +kernel
theorem c138tr_closed : every (GhostNGram.checkLocal c138M c138S 1) c138tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c138trl c138trr (by decide +kernel) c138trl_closed c138trr_closed
theorem c138t_closed : every (GhostNGram.checkLocal c138M c138S 1) c138t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c138tl c138tr (by decide +kernel) c138tl_closed c138tr_closed
noncomputable def c138 : VerifiedNonhalting4 := ⟨c138M,
  GhostNGram.check_neverHalts c138M c138S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c138t_closed)⟩
noncomputable def c139M : Machine 4 := unpackMachine4 1164708657
noncomputable def c139tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f23c3340032303c8f031000c3f0300c0f000f1
noncomputable def c139tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3fcc00f30cfcc03ce00038330e003380fce
noncomputable def c139t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4082) c139tl c139tr
noncomputable def c139S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c139t⟩
theorem c139tl_closed : every (GhostNGram.checkLocal c139M c139S 2) c139tl.values = true := by
  decide +kernel
theorem c139tr_closed : every (GhostNGram.checkLocal c139M c139S 2) c139tr.values = true := by
  decide +kernel
theorem c139t_closed : every (GhostNGram.checkLocal c139M c139S 2) c139t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4082) c139tl c139tr (by decide +kernel) c139tl_closed c139tr_closed
noncomputable def c139 : VerifiedNonhalting4 := ⟨c139M,
  GhostNGram.check_neverHalts c139M c139S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c139t_closed)⟩
noncomputable def c140M : Machine 4 := unpackMachine4 76868657
noncomputable def c140t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc30ff0e030f30ef33430e3c3b0f1f0c40f130f0030f0c003c30c4ccd
noncomputable def c140S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c140t⟩
theorem c140t_closed : every (GhostNGram.checkLocal c140M c140S 1) c140t.values = true := by
  decide +kernel
noncomputable def c140 : VerifiedNonhalting4 := ⟨c140M,
  GhostNGram.check_neverHalts c140M c140S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c140t_closed)⟩
noncomputable def c141M : Machine 4 := unpackMachine4 141348657
noncomputable def c141tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33370f10037c3100c3c3030f00f1
noncomputable def c141tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc30ff0e030f30e000b0020c38f0e
noncomputable def c141t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c141tl c141tr
noncomputable def c141S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c141t⟩
theorem c141tl_closed : every (GhostNGram.checkLocal c141M c141S 1) c141tl.values = true := by
  decide +kernel
theorem c141tr_closed : every (GhostNGram.checkLocal c141M c141S 1) c141tr.values = true := by
  decide +kernel
theorem c141t_closed : every (GhostNGram.checkLocal c141M c141S 1) c141t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c141tl c141tr (by decide +kernel) c141tl_closed c141tr_closed
noncomputable def c141 : VerifiedNonhalting4 := ⟨c141M,
  GhostNGram.check_neverHalts c141M c141S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c141t_closed)⟩
noncomputable def c142M : Machine 4 := unpackMachine4 142948657
noncomputable def c142tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccdc3c400d3337c3100c3c3030f00f1
noncomputable def c142tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30c33c3bf0e030c30ec0c8c32f0cb30e
noncomputable def c142t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c142tl c142tr
noncomputable def c142S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c142t⟩
theorem c142tl_closed : every (GhostNGram.checkLocal c142M c142S 1) c142tl.values = true := by
  decide +kernel
theorem c142tr_closed : every (GhostNGram.checkLocal c142M c142S 1) c142tr.values = true := by
  decide +kernel
theorem c142t_closed : every (GhostNGram.checkLocal c142M c142S 1) c142t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c142tl c142tr (by decide +kernel) c142tl_closed c142tr_closed
noncomputable def c142 : VerifiedNonhalting4 := ⟨c142M,
  GhostNGram.check_neverHalts c142M c142S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c142t_closed)⟩
noncomputable def c143M : Machine 4 := unpackMachine4 205028657
noncomputable def c143tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3370f13337c3100c3c3030f00f1
noncomputable def c143tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc30c003030cf0e003830ecc3bf0e
noncomputable def c143t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 2) c143tl c143tr
noncomputable def c143S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c143t⟩
theorem c143tl_closed : every (GhostNGram.checkLocal c143M c143S 1) c143tl.values = true := by
  decide +kernel
theorem c143tr_closed : every (GhostNGram.checkLocal c143M c143S 1) c143tr.values = true := by
  decide +kernel
theorem c143t_closed : every (GhostNGram.checkLocal c143M c143S 1) c143t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 2) c143tl c143tr (by decide +kernel) c143tl_closed c143tr_closed
noncomputable def c143 : VerifiedNonhalting4 := ⟨c143M,
  GhostNGram.check_neverHalts c143M c143S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c143t_closed)⟩
noncomputable def c144M : Machine 4 := unpackMachine4 205188657
noncomputable def c144tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3337ccdc3c40cdc334031f0c7c3000c0c3030f00f1
noncomputable def c144tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30f0c33c3bf0e000c00e0c38f020c0b302fc0b30e
noncomputable def c144t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 2) c144tl c144tr
noncomputable def c144S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c144t⟩
theorem c144tl_closed : every (GhostNGram.checkLocal c144M c144S 1) c144tl.values = true := by
  decide +kernel
theorem c144tr_closed : every (GhostNGram.checkLocal c144M c144S 1) c144tr.values = true := by
  decide +kernel
theorem c144t_closed : every (GhostNGram.checkLocal c144M c144S 1) c144t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 2) c144tl c144tr (by decide +kernel) c144tl_closed c144tr_closed
noncomputable def c144 : VerifiedNonhalting4 := ⟨c144M,
  GhostNGram.check_neverHalts c144M c144S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c144t_closed)⟩
noncomputable def c145M : Machine 4 := unpackMachine4 205348657
noncomputable def c145tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3370f13337c3100c3c3030f00f1
noncomputable def c145tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc30c003030cf0e003830ecc3bf0e
noncomputable def c145t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 2) c145tl c145tr
noncomputable def c145S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c145t⟩
theorem c145tl_closed : every (GhostNGram.checkLocal c145M c145S 1) c145tl.values = true := by
  decide +kernel
theorem c145tr_closed : every (GhostNGram.checkLocal c145M c145S 1) c145tr.values = true := by
  decide +kernel
theorem c145t_closed : every (GhostNGram.checkLocal c145M c145S 1) c145t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 2) c145tl c145tr (by decide +kernel) c145tl_closed c145tr_closed
noncomputable def c145 : VerifiedNonhalting4 := ⟨c145M,
  GhostNGram.check_neverHalts c145M c145S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c145t_closed)⟩
noncomputable def c146M : Machine 4 := unpackMachine4 205508657
noncomputable def c146tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3370f13337c3100c3c3030f00f1
noncomputable def c146tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc30c003030cf0e003830ecc3bf0e
noncomputable def c146t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 2) c146tl c146tr
noncomputable def c146S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c146t⟩
theorem c146tl_closed : every (GhostNGram.checkLocal c146M c146S 1) c146tl.values = true := by
  decide +kernel
theorem c146tr_closed : every (GhostNGram.checkLocal c146M c146S 1) c146tr.values = true := by
  decide +kernel
theorem c146t_closed : every (GhostNGram.checkLocal c146M c146S 1) c146t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 2) c146tl c146tr (by decide +kernel) c146tl_closed c146tr_closed
noncomputable def c146 : VerifiedNonhalting4 := ⟨c146M,
  GhostNGram.check_neverHalts c146M c146S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c146t_closed)⟩
noncomputable def c147M : Machine 4 := unpackMachine4 205828657
noncomputable def c147tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3c40f1c3c4cf130f3c3c00c3030f0c3c31
noncomputable def c147tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc30ff0e000c0c30c3b30ef3340020038f0e
noncomputable def c147t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c147tl c147tr
noncomputable def c147S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c147t⟩
theorem c147tl_closed : every (GhostNGram.checkLocal c147M c147S 1) c147tl.values = true := by
  decide +kernel
theorem c147tr_closed : every (GhostNGram.checkLocal c147M c147S 1) c147tr.values = true := by
  decide +kernel
theorem c147t_closed : every (GhostNGram.checkLocal c147M c147S 1) c147t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c147tl c147tr (by decide +kernel) c147tl_closed c147tr_closed
noncomputable def c147 : VerifiedNonhalting4 := ⟨c147M,
  GhostNGram.check_neverHalts c147M c147S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c147t_closed)⟩
noncomputable def c148M : Machine 4 := unpackMachine4 205988657
noncomputable def c148tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x561581500016818a0405580038150000000ca04aecc2b0ad801560000a040005606281000b0b42a6000282b0a98000b0ac2a60002800058c00000000600ab2800018093320002a60aec82b0ad8
noncomputable def c148tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x7498000100c05700039432ba40ac2cc8ae9000060e000a01c1cb8002c2b0b3a00010ac0c08057561586593100000c080575616cc90001585a055d260006ca17498005619400042d0302
noncomputable def c148t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 94459925) c148tl c148tr
noncomputable def c148S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x5616b42b585400ac2d085600ac00018000), (unpackWindows 6 3 5 0xae900ae749802ac0028000), c148t⟩
theorem c148tl_closed : every (GhostNGram.checkLocal c148M c148S 2) c148tl.values = true := by
  decide +kernel
theorem c148tr_closed : every (GhostNGram.checkLocal c148M c148S 2) c148tr.values = true := by
  decide +kernel
theorem c148t_closed : every (GhostNGram.checkLocal c148M c148S 2) c148t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 94459925) c148tl c148tr (by decide +kernel) c148tl_closed c148tr_closed
noncomputable def c148 : VerifiedNonhalting4 := ⟨c148M,
  GhostNGram.check_neverHalts c148M c148S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c148t_closed)⟩
noncomputable def c149M : Machine 4 := unpackMachine4 206148657
noncomputable def c149tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x300bc02f334002c0080f1c3c4c3c00c3c30f0c4ccd
noncomputable def c149tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3c30ff0e000f0030c3b30ec038c0ef038f0e
noncomputable def c149t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 14) c149tl c149tr
noncomputable def c149S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c149t⟩
theorem c149tl_closed : every (GhostNGram.checkLocal c149M c149S 1) c149tl.values = true := by
  decide +kernel
theorem c149tr_closed : every (GhostNGram.checkLocal c149M c149S 1) c149tr.values = true := by
  decide +kernel
theorem c149t_closed : every (GhostNGram.checkLocal c149M c149S 1) c149t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 14) c149tl c149tr (by decide +kernel) c149tl_closed c149tr_closed
noncomputable def c149 : VerifiedNonhalting4 := ⟨c149M,
  GhostNGram.check_neverHalts c149M c149S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c149t_closed)⟩
noncomputable def c150M : Machine 4 := unpackMachine4 206308657
noncomputable def c150tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x2c3c4ccdf337c3100c3c3030f00f1
noncomputable def c150tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc30f003030ff0e0c3b30e3c38003
noncomputable def c150t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 14) c150tl c150tr
noncomputable def c150S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c150t⟩
theorem c150tl_closed : every (GhostNGram.checkLocal c150M c150S 1) c150tl.values = true := by
  decide +kernel
theorem c150tr_closed : every (GhostNGram.checkLocal c150M c150S 1) c150tr.values = true := by
  decide +kernel
theorem c150t_closed : every (GhostNGram.checkLocal c150M c150S 1) c150t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 14) c150tl c150tr (by decide +kernel) c150tl_closed c150tr_closed
noncomputable def c150 : VerifiedNonhalting4 := ⟨c150M,
  GhostNGram.check_neverHalts c150M c150S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c150t_closed)⟩
noncomputable def c151M : Machine 4 := unpackMachine4 206788657
noncomputable def c151tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccd03c70f13334c3100c3c3030f3c31
noncomputable def c151tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc30c003030cf0e003830ecc3bf0e
noncomputable def c151t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c151tl c151tr
noncomputable def c151S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c151t⟩
theorem c151tl_closed : every (GhostNGram.checkLocal c151M c151S 1) c151tl.values = true := by
  decide +kernel
theorem c151tr_closed : every (GhostNGram.checkLocal c151M c151S 1) c151tr.values = true := by
  decide +kernel
theorem c151t_closed : every (GhostNGram.checkLocal c151M c151S 1) c151t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c151tl c151tr (by decide +kernel) c151tl_closed c151tr_closed
noncomputable def c151 : VerifiedNonhalting4 := ⟨c151M,
  GhostNGram.check_neverHalts c151M c151S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c151t_closed)⟩
noncomputable def c152M : Machine 4 := unpackMachine4 206948657
noncomputable def c152tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x32c3c4ccdf337c3100c3c3030f00f1
noncomputable def c152tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30c3fc38003030f30ef0c800e0c38f0e
noncomputable def c152t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c152tl c152tr
noncomputable def c152S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c152t⟩
theorem c152tl_closed : every (GhostNGram.checkLocal c152M c152S 1) c152tl.values = true := by
  decide +kernel
theorem c152tr_closed : every (GhostNGram.checkLocal c152M c152S 1) c152tr.values = true := by
  decide +kernel
theorem c152t_closed : every (GhostNGram.checkLocal c152M c152S 1) c152t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c152tl c152tr (by decide +kernel) c152tl_closed c152tr_closed
noncomputable def c152 : VerifiedNonhalting4 := ⟨c152M,
  GhostNGram.check_neverHalts c152M c152S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c152t_closed)⟩
noncomputable def c153M : Machine 4 := unpackMachine4 207108657
noncomputable def c153tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x32c3c4ccdf337c3100c3c3030f00f1
noncomputable def c153tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30c3000cc03030cf0e003830ecc3bf0e
noncomputable def c153t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c153tl c153tr
noncomputable def c153S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c153t⟩
theorem c153tl_closed : every (GhostNGram.checkLocal c153M c153S 1) c153tl.values = true := by
  decide +kernel
theorem c153tr_closed : every (GhostNGram.checkLocal c153M c153S 1) c153tr.values = true := by
  decide +kernel
theorem c153t_closed : every (GhostNGram.checkLocal c153M c153S 1) c153t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c153tl c153tr (by decide +kernel) c153tl_closed c153tr_closed
noncomputable def c153 : VerifiedNonhalting4 := ⟨c153M,
  GhostNGram.check_neverHalts c153M c153S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c153t_closed)⟩
noncomputable def c154M : Machine 4 := unpackMachine4 207428657
noncomputable def c154tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fc7ff10fc40f1c3c73f1f3f0c3c33f00f000c3c30c3c3c31
noncomputable def c154tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30f0c3000cf0efc3b0030c38c0ef0380323337ccd003b30e
noncomputable def c154t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15373) c154tl c154tr
noncomputable def c154S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c154t⟩
theorem c154tl_closed : every (GhostNGram.checkLocal c154M c154S 1) c154tl.values = true := by
  decide +kernel
theorem c154tr_closed : every (GhostNGram.checkLocal c154M c154S 1) c154tr.values = true := by
  decide +kernel
theorem c154t_closed : every (GhostNGram.checkLocal c154M c154S 1) c154t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15373) c154tl c154tr (by decide +kernel) c154tl_closed c154tr_closed
noncomputable def c154 : VerifiedNonhalting4 := ⟨c154M,
  GhostNGram.check_neverHalts c154M c154S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c154t_closed)⟩
noncomputable def c155M : Machine 4 := unpackMachine4 207588657
noncomputable def c155tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3370f13337c3100c3c3030f00f1
noncomputable def c155tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc30c003030cf0e003830ecc3bf0e
noncomputable def c155t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c155tl c155tr
noncomputable def c155S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c155t⟩
theorem c155tl_closed : every (GhostNGram.checkLocal c155M c155S 1) c155tl.values = true := by
  decide +kernel
theorem c155tr_closed : every (GhostNGram.checkLocal c155M c155S 1) c155tr.values = true := by
  decide +kernel
theorem c155t_closed : every (GhostNGram.checkLocal c155M c155S 1) c155t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c155tl c155tr (by decide +kernel) c155tl_closed c155tr_closed
noncomputable def c155 : VerifiedNonhalting4 := ⟨c155M,
  GhostNGram.check_neverHalts c155M c155S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c155t_closed)⟩
noncomputable def c156M : Machine 4 := unpackMachine4 207908657
noncomputable def c156tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3370f13337c3100c3c3030f00f1
noncomputable def c156tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc30c003030cf0e003830ecc3bf0e
noncomputable def c156t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c156tl c156tr
noncomputable def c156S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c156t⟩
theorem c156tl_closed : every (GhostNGram.checkLocal c156M c156S 1) c156tl.values = true := by
  decide +kernel
theorem c156tr_closed : every (GhostNGram.checkLocal c156M c156S 1) c156tr.values = true := by
  decide +kernel
theorem c156t_closed : every (GhostNGram.checkLocal c156M c156S 1) c156t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c156tl c156tr (by decide +kernel) c156tl_closed c156tr_closed
noncomputable def c156 : VerifiedNonhalting4 := ⟨c156M,
  GhostNGram.check_neverHalts c156M c156S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c156t_closed)⟩
noncomputable def c157M : Machine 4 := unpackMachine4 1548868657
noncomputable def c157t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf030f0c33c3830ecc3bf0e33340f1c3c4c3c00c3c30f0c7ccd
noncomputable def c157S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c157t⟩
theorem c157t_closed : every (GhostNGram.checkLocal c157M c157S 1) c157t.values = true := by
  decide +kernel
noncomputable def c157 : VerifiedNonhalting4 := ⟨c157M,
  GhostNGram.check_neverHalts c157M c157S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c157t_closed)⟩
noncomputable def c158M : Machine 4 := unpackMachine4 5388868657
noncomputable def c158t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3c0c3c30ff0ecc38f0e000fccdc3c4ccdf0c4030f0c0c3c03c430e
noncomputable def c158S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c158t⟩
theorem c158t_closed : every (GhostNGram.checkLocal c158M c158S 1) c158t.values = true := by
  decide +kernel
noncomputable def c158 : VerifiedNonhalting4 := ⟨c158M,
  GhostNGram.check_neverHalts c158M c158S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c158t_closed)⟩
noncomputable def c159M : Machine 4 := unpackMachine4 7948868657
noncomputable def c159tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf1f0c40f1c3c4c3c00c3030f0c3c3c
noncomputable def c159tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xffc380c3c30f30e3337ccd0c38f0e
noncomputable def c159t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c159tl c159tr
noncomputable def c159S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c159t⟩
theorem c159tl_closed : every (GhostNGram.checkLocal c159M c159S 1) c159tl.values = true := by
  decide +kernel
theorem c159tr_closed : every (GhostNGram.checkLocal c159M c159S 1) c159tr.values = true := by
  decide +kernel
theorem c159t_closed : every (GhostNGram.checkLocal c159M c159S 1) c159t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c159tl c159tr (by decide +kernel) c159tl_closed c159tr_closed
noncomputable def c159 : VerifiedNonhalting4 := ⟨c159M,
  GhostNGram.check_neverHalts c159M c159S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c159t_closed)⟩
noncomputable def c160M : Machine 4 := unpackMachine4 11788868657
noncomputable def c160tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3370f13337c3100c3c3030f00f1
noncomputable def c160tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c0c3c30c003cc38f0efc3b003
noncomputable def c160t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 782) c160tl c160tr
noncomputable def c160S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c160t⟩
theorem c160tl_closed : every (GhostNGram.checkLocal c160M c160S 1) c160tl.values = true := by
  decide +kernel
theorem c160tr_closed : every (GhostNGram.checkLocal c160M c160S 1) c160tr.values = true := by
  decide +kernel
theorem c160t_closed : every (GhostNGram.checkLocal c160M c160S 1) c160t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 782) c160tl c160tr (by decide +kernel) c160tl_closed c160tr_closed
noncomputable def c160 : VerifiedNonhalting4 := ⟨c160M,
  GhostNGram.check_neverHalts c160M c160S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c160t_closed)⟩
noncomputable def c161M : Machine 4 := unpackMachine4 15628868657
noncomputable def c161t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfc0c3c30cf0e0c3b30efc38ccd03c70f130c4030f0c0c3cf0c7ccd
noncomputable def c161S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c161t⟩
theorem c161t_closed : every (GhostNGram.checkLocal c161M c161S 1) c161t.values = true := by
  decide +kernel
noncomputable def c161 : VerifiedNonhalting4 := ⟨c161M,
  GhostNGram.check_neverHalts c161M c161S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c161t_closed)⟩
noncomputable def c162M : Machine 4 := unpackMachine4 18188868657
noncomputable def c162tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30ec3c4ccdf337c3100c3c3030f00f1
noncomputable def c162tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc0c3c30f0033c3bf0e000cc03
noncomputable def c162t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13070) c162tl c162tr
noncomputable def c162S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c162t⟩
theorem c162tl_closed : every (GhostNGram.checkLocal c162M c162S 1) c162tl.values = true := by
  decide +kernel
theorem c162tr_closed : every (GhostNGram.checkLocal c162M c162S 1) c162tr.values = true := by
  decide +kernel
theorem c162t_closed : every (GhostNGram.checkLocal c162M c162S 1) c162t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13070) c162tl c162tr (by decide +kernel) c162tl_closed c162tr_closed
noncomputable def c162 : VerifiedNonhalting4 := ⟨c162M,
  GhostNGram.check_neverHalts c162M c162S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c162t_closed)⟩
noncomputable def c163M : Machine 4 := unpackMachine4 20748868657
noncomputable def c163tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fc7ff10fc40f1c3c73f1f3f0c3c33f00f000c3c30c3c3c31
noncomputable def c163tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30c300ff003fc38003030c30ecc38c0e3337ccdf038f0e
noncomputable def c163t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15373) c163tl c163tr
noncomputable def c163S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c163t⟩
theorem c163tl_closed : every (GhostNGram.checkLocal c163M c163S 1) c163tl.values = true := by
  decide +kernel
theorem c163tr_closed : every (GhostNGram.checkLocal c163M c163S 1) c163tr.values = true := by
  decide +kernel
theorem c163t_closed : every (GhostNGram.checkLocal c163M c163S 1) c163t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15373) c163tl c163tr (by decide +kernel) c163tl_closed c163tr_closed
noncomputable def c163 : VerifiedNonhalting4 := ⟨c163M,
  GhostNGram.check_neverHalts c163M c163S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c163t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part150
