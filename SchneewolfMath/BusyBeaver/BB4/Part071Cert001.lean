import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part071
noncomputable def c143M : Machine 4 := unpackMachine4 15130343207
noncomputable def c143tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3133c403130c433133003c00000c003c00fc0
noncomputable def c143tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfc0f30fcc03f03080ce00f433d0c083ce
noncomputable def c143t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c143tl c143tr
noncomputable def c143S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c143t⟩
theorem c143tl_closed : every (GhostNGram.checkLocal c143M c143S 1) c143tl.values = true := by
  decide +kernel
theorem c143tr_closed : every (GhostNGram.checkLocal c143M c143S 1) c143tr.values = true := by
  decide +kernel
theorem c143t_closed : every (GhostNGram.checkLocal c143M c143S 1) c143t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c143tl c143tr (by decide +kernel) c143tl_closed c143tr_closed
noncomputable def c143 : VerifiedNonhalting4 := ⟨c143M,
  GhostNGram.check_neverHalts c143M c143S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c143t_closed)⟩
noncomputable def c144M : Machine 4 := unpackMachine4 14173543207
noncomputable def c144tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc4fc000c4c310300cc00000c003c003c0
noncomputable def c144tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfc3ce0c0c03f0cf40c233c4ff100f40ce
noncomputable def c144t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3889) c144tl c144tr
noncomputable def c144S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c144t⟩
theorem c144tl_closed : every (GhostNGram.checkLocal c144M c144S 1) c144tl.values = true := by
  decide +kernel
theorem c144tr_closed : every (GhostNGram.checkLocal c144M c144S 1) c144tr.values = true := by
  decide +kernel
theorem c144t_closed : every (GhostNGram.checkLocal c144M c144S 1) c144t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3889) c144tl c144tr (by decide +kernel) c144tl_closed c144tr_closed
noncomputable def c144 : VerifiedNonhalting4 := ⟨c144M,
  GhostNGram.check_neverHalts c144M c144S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c144t_closed)⟩
noncomputable def c145M : Machine 4 := unpackMachine4 14301543207
noncomputable def c145t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f03080ce0c0cc310000c0000c403d
noncomputable def c145S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c145t⟩
theorem c145t_closed : every (GhostNGram.checkLocal c145M c145S 1) c145t.values = true := by
  decide +kernel
noncomputable def c145 : VerifiedNonhalting4 := ⟨c145M,
  GhostNGram.check_neverHalts c145M c145S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c145t_closed)⟩
noncomputable def c146M : Machine 4 := unpackMachine4 14365543207
noncomputable def c146t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc0ce0c0c0c330c403d0000c0000c40c2
noncomputable def c146S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c146t⟩
theorem c146t_closed : every (GhostNGram.checkLocal c146M c146S 1) c146t.values = true := by
  decide +kernel
noncomputable def c146 : VerifiedNonhalting4 := ⟨c146M,
  GhostNGram.check_neverHalts c146M c146S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c146t_closed)⟩
noncomputable def c147M : Machine 4 := unpackMachine4 14493543207
noncomputable def c147tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf100c4c313cc4cc00000c003c00fc0
noncomputable def c147tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfc30300fc0ce00f433d03083ce
noncomputable def c147t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c147tl c147tr
noncomputable def c147S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c147t⟩
theorem c147tl_closed : every (GhostNGram.checkLocal c147M c147S 1) c147tl.values = true := by
  decide +kernel
theorem c147tr_closed : every (GhostNGram.checkLocal c147M c147S 1) c147tr.values = true := by
  decide +kernel
theorem c147t_closed : every (GhostNGram.checkLocal c147M c147S 1) c147t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c147tl c147tr (by decide +kernel) c147tl_closed c147tr_closed
noncomputable def c147 : VerifiedNonhalting4 := ⟨c147M,
  GhostNGram.check_neverHalts c147M c147S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c147t_closed)⟩
noncomputable def c148M : Machine 4 := unpackMachine4 14557543207
noncomputable def c148tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf100c4c313cc4cc00000c003c00fc0
noncomputable def c148tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfc30300fc0ce00f433d03083ce
noncomputable def c148t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c148tl c148tr
noncomputable def c148S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c148t⟩
theorem c148tl_closed : every (GhostNGram.checkLocal c148M c148S 1) c148tl.values = true := by
  decide +kernel
theorem c148tr_closed : every (GhostNGram.checkLocal c148M c148S 1) c148tr.values = true := by
  decide +kernel
theorem c148t_closed : every (GhostNGram.checkLocal c148M c148S 1) c148t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c148tl c148tr (by decide +kernel) c148tl_closed c148tr_closed
noncomputable def c148 : VerifiedNonhalting4 := ⟨c148M,
  GhostNGram.check_neverHalts c148M c148S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c148t_closed)⟩
noncomputable def c149M : Machine 4 := unpackMachine4 14941543207
noncomputable def c149tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30c200f703d030b0310000c0000c4c31
noncomputable def c149tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303f3ccff3300fc333f3080cec33b333
noncomputable def c149t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3266) c149tl c149tr
noncomputable def c149S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c149t⟩
theorem c149tl_closed : every (GhostNGram.checkLocal c149M c149S 1) c149tl.values = true := by
  decide +kernel
theorem c149tr_closed : every (GhostNGram.checkLocal c149M c149S 1) c149tr.values = true := by
  decide +kernel
theorem c149t_closed : every (GhostNGram.checkLocal c149M c149S 1) c149t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3266) c149tl c149tr (by decide +kernel) c149tl_closed c149tr_closed
noncomputable def c149 : VerifiedNonhalting4 := ⟨c149M,
  GhostNGram.check_neverHalts c149M c149S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c149t_closed)⟩
noncomputable def c150M : Machine 4 := unpackMachine4 15133543207
noncomputable def c150tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cc403130c43310300cc00000c003c00fc0
noncomputable def c150tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f0f3833300fc0c23fc403d0cf40ce
noncomputable def c150t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3313) c150tl c150tr
noncomputable def c150S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c150t⟩
theorem c150tl_closed : every (GhostNGram.checkLocal c150M c150S 1) c150tl.values = true := by
  decide +kernel
theorem c150tr_closed : every (GhostNGram.checkLocal c150M c150S 1) c150tr.values = true := by
  decide +kernel
theorem c150t_closed : every (GhostNGram.checkLocal c150M c150S 1) c150t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3313) c150tl c150tr (by decide +kernel) c150tl_closed c150tr_closed
noncomputable def c150 : VerifiedNonhalting4 := ⟨c150M,
  GhostNGram.check_neverHalts c150M c150S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c150t_closed)⟩
noncomputable def c151M : Machine 4 := unpackMachine4 15261543207
noncomputable def c151tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf100c4c313cc4cc00000c003c00fc0
noncomputable def c151tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfc33300fc0ce00f433d03083ce
noncomputable def c151t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c151tl c151tr
noncomputable def c151S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c151t⟩
theorem c151tl_closed : every (GhostNGram.checkLocal c151M c151S 1) c151tl.values = true := by
  decide +kernel
theorem c151tr_closed : every (GhostNGram.checkLocal c151M c151S 1) c151tr.values = true := by
  decide +kernel
theorem c151t_closed : every (GhostNGram.checkLocal c151M c151S 1) c151t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c151tl c151tr (by decide +kernel) c151tl_closed c151tr_closed
noncomputable def c151 : VerifiedNonhalting4 := ⟨c151M,
  GhostNGram.check_neverHalts c151M c151S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c151t_closed)⟩
noncomputable def c152M : Machine 4 := unpackMachine4 15146343207
noncomputable def c152tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cf7f3df3c403d0cf403130c4cc00000c00f300cf1
noncomputable def c152tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x303300fc3fe3ffbffe03f8cfe0308c3ef0fbcfe
noncomputable def c152t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c152tl c152tr
noncomputable def c152S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c152t⟩
theorem c152tl_closed : every (GhostNGram.checkLocal c152M c152S 1) c152tl.values = true := by
  decide +kernel
theorem c152tr_closed : every (GhostNGram.checkLocal c152M c152S 1) c152tr.values = true := by
  decide +kernel
theorem c152t_closed : every (GhostNGram.checkLocal c152M c152S 1) c152t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c152tl c152tr (by decide +kernel) c152tl_closed c152tr_closed
noncomputable def c152 : VerifiedNonhalting4 := ⟨c152M,
  GhostNGram.check_neverHalts c152M c152S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c152t_closed)⟩
noncomputable def c153M : Machine 4 := unpackMachine4 15210343207
noncomputable def c153tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc2f3c403df008c310000c0000c4cf1
noncomputable def c153tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3ffbffec0cfcfef0f80fe33f83fe
noncomputable def c153t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c153tl c153tr
noncomputable def c153S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c153t⟩
theorem c153tl_closed : every (GhostNGram.checkLocal c153M c153S 1) c153tl.values = true := by
  decide +kernel
theorem c153tr_closed : every (GhostNGram.checkLocal c153M c153S 1) c153tr.values = true := by
  decide +kernel
theorem c153t_closed : every (GhostNGram.checkLocal c153M c153S 1) c153t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c153tl c153tr (by decide +kernel) c153tl_closed c153tr_closed
noncomputable def c153 : VerifiedNonhalting4 := ⟨c153M,
  GhostNGram.check_neverHalts c153M c153S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c153t_closed)⟩
noncomputable def c154M : Machine 4 := unpackMachine4 14131943207
noncomputable def c154tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3313f0003130c4cc00000c003c003c0
noncomputable def c154tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f03f83fe00fc33d33c4ff100f40c2
noncomputable def c154t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3889) c154tl c154tr
noncomputable def c154S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c154t⟩
theorem c154tl_closed : every (GhostNGram.checkLocal c154M c154S 1) c154tl.values = true := by
  decide +kernel
theorem c154tr_closed : every (GhostNGram.checkLocal c154M c154S 1) c154tr.values = true := by
  decide +kernel
theorem c154t_closed : every (GhostNGram.checkLocal c154M c154S 1) c154t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3889) c154tl c154tr (by decide +kernel) c154tl_closed c154tr_closed
noncomputable def c154 : VerifiedNonhalting4 := ⟨c154M,
  GhostNGram.check_neverHalts c154M c154S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c154t_closed)⟩
noncomputable def c155M : Machine 4 := unpackMachine4 14135143267
noncomputable def c155tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3fc43ff10c3c403f10cfc43fcc000c430cc0000030000cf303031
noncomputable def c155tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xffc0fff03ff8cffe000fcc0fe00ff8c03e003080fc2003f8c3fe
noncomputable def c155t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61) c155tl c155tr
noncomputable def c155S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 2 3 2 0xc0), c155t⟩
theorem c155tl_closed : every (GhostNGram.checkLocal c155M c155S 2) c155tl.values = true := by
  decide +kernel
theorem c155tr_closed : every (GhostNGram.checkLocal c155M c155S 2) c155tr.values = true := by
  decide +kernel
theorem c155t_closed : every (GhostNGram.checkLocal c155M c155S 2) c155t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61) c155tl c155tr (by decide +kernel) c155tl_closed c155tr_closed
noncomputable def c155 : VerifiedNonhalting4 := ⟨c155M,
  GhostNGram.check_neverHalts c155M c155S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c155t_closed)⟩
noncomputable def c156M : Machine 4 := unpackMachine4 14135143287
noncomputable def c156tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x7d2e00016240000171999019edcb6991f47b72da6400000008a05f47800ba44019eb8b6990067800040800000000401f478000100019e002e911f47ae2da64
noncomputable def c156tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x67e5b96d17d1f96e5b45f4781716d1019f16e5b45f47c5b96d1a3e8000aef40030008bbd000196e666406b80005a133e8000aef406781716d1
noncomputable def c156tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 73111961) c156tll c156tlr
noncomputable def c156trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xcfa000b8dea3e8002e378cfa372dcbea3e8dcb72f8003000b8de33e8b8b72fa8fa2e2dcbe0000b8ccc080003733302000cb8b72f8003372dcbe
noncomputable def c156trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x345b97cf000d96e5f3ccfa65b97b7a3e996e5edc00301717cfa3e805c5edccfa45b97b733e80001ebe8fa00007af33e805c5ede8fa45b97b7
noncomputable def c156tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 805316503) c156trl c156trr
noncomputable def c156t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 283394) c156tl c156tr
noncomputable def c156S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0xcb7316e40b8b72d5c5a002c0010000), (unpackWindows 6 3 5 0x28fa19f47d1e033c0030000), c156t⟩
theorem c156tll_closed : every (GhostNGram.checkLocal c156M c156S 2) c156tll.values = true := by
  decide +kernel
theorem c156tlr_closed : every (GhostNGram.checkLocal c156M c156S 2) c156tlr.values = true := by
  decide +kernel
theorem c156tl_closed : every (GhostNGram.checkLocal c156M c156S 2) c156tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 73111961) c156tll c156tlr (by decide +kernel) c156tll_closed c156tlr_closed
theorem c156trl_closed : every (GhostNGram.checkLocal c156M c156S 2) c156trl.values = true := by
  decide +kernel
theorem c156trr_closed : every (GhostNGram.checkLocal c156M c156S 2) c156trr.values = true := by
  decide +kernel
theorem c156tr_closed : every (GhostNGram.checkLocal c156M c156S 2) c156tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 805316503) c156trl c156trr (by decide +kernel) c156trl_closed c156trr_closed
theorem c156t_closed : every (GhostNGram.checkLocal c156M c156S 2) c156t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 283394) c156tl c156tr (by decide +kernel) c156tl_closed c156tr_closed
noncomputable def c156 : VerifiedNonhalting4 := ⟨c156M,
  GhostNGram.check_neverHalts c156M c156S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c156t_closed)⟩
noncomputable def c157M : Machine 4 := unpackMachine4 14135143467
noncomputable def c157tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc3f4f0fd000f4f03dfc0f43031fc0c430fc000003000000c403f1
noncomputable def c157tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f00ffc00fe3c3fbf0fe003080fc20cff4f3fdfcff4f03e
noncomputable def c157t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258301) c157tl c157tr
noncomputable def c157S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c157t⟩
theorem c157tl_closed : every (GhostNGram.checkLocal c157M c157S 2) c157tl.values = true := by
  decide +kernel
theorem c157tr_closed : every (GhostNGram.checkLocal c157M c157S 2) c157tr.values = true := by
  decide +kernel
theorem c157t_closed : every (GhostNGram.checkLocal c157M c157S 2) c157t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258301) c157tl c157tr (by decide +kernel) c157tl_closed c157tr_closed
noncomputable def c157 : VerifiedNonhalting4 := ⟨c157M,
  GhostNGram.check_neverHalts c157M c157S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c157t_closed)⟩
noncomputable def c158M : Machine 4 := unpackMachine4 14135143487
noncomputable def c158tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfc0f4f0fd00fc4003d3c0f400310c0c7f0000000030000c3f3f031
noncomputable def c158tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf03f00ffcf0fefc3f8003f003080fc20cff4f3fdfcff400fe
noncomputable def c158t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258301) c158tl c158tr
noncomputable def c158S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c158t⟩
theorem c158tl_closed : every (GhostNGram.checkLocal c158M c158S 2) c158tl.values = true := by
  decide +kernel
theorem c158tr_closed : every (GhostNGram.checkLocal c158M c158S 2) c158tr.values = true := by
  decide +kernel
theorem c158t_closed : every (GhostNGram.checkLocal c158M c158S 2) c158t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258301) c158tl c158tr (by decide +kernel) c158tl_closed c158tr_closed
noncomputable def c158 : VerifiedNonhalting4 := ⟨c158M,
  GhostNGram.check_neverHalts c158M c158S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c158t_closed)⟩
noncomputable def c159M : Machine 4 := unpackMachine4 14525543207
noncomputable def c159tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf313f0003130c4f000000c000c00cc0
noncomputable def c159tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f0ff83c300fc0c23fc403d0cf40fe
noncomputable def c159t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3313) c159tl c159tr
noncomputable def c159S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c159t⟩
theorem c159tl_closed : every (GhostNGram.checkLocal c159M c159S 1) c159tl.values = true := by
  decide +kernel
theorem c159tr_closed : every (GhostNGram.checkLocal c159M c159S 1) c159tr.values = true := by
  decide +kernel
theorem c159t_closed : every (GhostNGram.checkLocal c159M c159S 1) c159t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3313) c159tl c159tr (by decide +kernel) c159tl_closed c159tr_closed
noncomputable def c159 : VerifiedNonhalting4 := ⟨c159M,
  GhostNGram.check_neverHalts c159M c159S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c159t_closed)⟩
noncomputable def c160M : Machine 4 := unpackMachine4 14589543207
noncomputable def c160tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3100c4c310cc4cc00000c003c00fc0
noncomputable def c160tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f0ff83c300fc0c23fc403d0cf40fe
noncomputable def c160t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3313) c160tl c160tr
noncomputable def c160S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c160t⟩
theorem c160tl_closed : every (GhostNGram.checkLocal c160M c160S 1) c160tl.values = true := by
  decide +kernel
theorem c160tr_closed : every (GhostNGram.checkLocal c160M c160S 1) c160tr.values = true := by
  decide +kernel
theorem c160t_closed : every (GhostNGram.checkLocal c160M c160S 1) c160t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3313) c160tl c160tr (by decide +kernel) c160tl_closed c160tr_closed
noncomputable def c160 : VerifiedNonhalting4 := ⟨c160M,
  GhostNGram.check_neverHalts c160M c160S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c160t_closed)⟩
noncomputable def c161M : Machine 4 := unpackMachine4 15165543207
noncomputable def c161tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cc403130c433133003c00000c003c00fc0
noncomputable def c161tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f0ff83f300fc0c23fc403d0cf40fe
noncomputable def c161t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3313) c161tl c161tr
noncomputable def c161S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c161t⟩
theorem c161tl_closed : every (GhostNGram.checkLocal c161M c161S 1) c161tl.values = true := by
  decide +kernel
theorem c161tr_closed : every (GhostNGram.checkLocal c161M c161S 1) c161tr.values = true := by
  decide +kernel
theorem c161t_closed : every (GhostNGram.checkLocal c161M c161S 1) c161t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3313) c161tl c161tr (by decide +kernel) c161tl_closed c161tr_closed
noncomputable def c161 : VerifiedNonhalting4 := ⟨c161M,
  GhostNGram.check_neverHalts c161M c161S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c161t_closed)⟩
noncomputable def c162M : Machine 4 := unpackMachine4 14144751207
noncomputable def c162t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3fc0fccc2030b0c2c00c03dc0f40310000c00c0c4c02
noncomputable def c162S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c162t⟩
theorem c162t_closed : every (GhostNGram.checkLocal c162M c162S 1) c162t.values = true := by
  decide +kernel
noncomputable def c162 : VerifiedNonhalting4 := ⟨c162M,
  GhostNGram.check_neverHalts c162M c162S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c162t_closed)⟩
noncomputable def c163M : Machine 4 := unpackMachine4 14464751207
noncomputable def c163t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc0c2c00c03d0000c0000c4c02
noncomputable def c163S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c163t⟩
theorem c163t_closed : every (GhostNGram.checkLocal c163M c163S 1) c163t.values = true := by
  decide +kernel
noncomputable def c163 : VerifiedNonhalting4 := ⟨c163M,
  GhostNGram.check_neverHalts c163M c163S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c163t_closed)⟩
noncomputable def c164M : Machine 4 := unpackMachine4 14547951207
noncomputable def c164tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcf733d00f4c313cc703d00c4f0033003000000c00cc03031
noncomputable def c164tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33fccfc03fcc0f0c3c0fc0cec33b0c23c080c2330b003
noncomputable def c164t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c164tl c164tr
noncomputable def c164S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c164t⟩
theorem c164tl_closed : every (GhostNGram.checkLocal c164M c164S 1) c164tl.values = true := by
  decide +kernel
theorem c164tr_closed : every (GhostNGram.checkLocal c164M c164S 1) c164tr.values = true := by
  decide +kernel
theorem c164t_closed : every (GhostNGram.checkLocal c164M c164S 1) c164t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c164tl c164tr (by decide +kernel) c164tl_closed c164tr_closed
noncomputable def c164 : VerifiedNonhalting4 := ⟨c164M,
  GhostNGram.check_neverHalts c164M c164S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c164t_closed)⟩
noncomputable def c165M : Machine 4 := unpackMachine4 14551151207
noncomputable def c165tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcf733d00f73313cc703d30c4031c0c4f000000c003300331
noncomputable def c165tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33fccfc03fcc0f0c3c0fc0cec33b0c23c080c2330b003
noncomputable def c165t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c165tl c165tr
noncomputable def c165S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c165t⟩
theorem c165tl_closed : every (GhostNGram.checkLocal c165M c165S 1) c165tl.values = true := by
  decide +kernel
theorem c165tr_closed : every (GhostNGram.checkLocal c165M c165S 1) c165tr.values = true := by
  decide +kernel
theorem c165t_closed : every (GhostNGram.checkLocal c165M c165S 1) c165t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c165tl c165tr (by decide +kernel) c165tl_closed c165tr_closed
noncomputable def c165 : VerifiedNonhalting4 := ⟨c165M,
  GhostNGram.check_neverHalts c165M c165S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c165t_closed)⟩
noncomputable def c166M : Machine 4 := unpackMachine4 14554351207
noncomputable def c166tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc020cf733d00f73313cc703d30c4031c0c4f000000c003300331
noncomputable def c166tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x333fc0fc33fc30f303030c03fc338cc203380c2cc08f02c30b003
noncomputable def c166t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 770) c166tl c166tr
noncomputable def c166S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c166t⟩
theorem c166tl_closed : every (GhostNGram.checkLocal c166M c166S 1) c166tl.values = true := by
  decide +kernel
theorem c166tr_closed : every (GhostNGram.checkLocal c166M c166S 1) c166tr.values = true := by
  decide +kernel
theorem c166t_closed : every (GhostNGram.checkLocal c166M c166S 1) c166t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 770) c166tl c166tr (by decide +kernel) c166tl_closed c166tr_closed
noncomputable def c166 : VerifiedNonhalting4 := ⟨c166M,
  GhostNGram.check_neverHalts c166M c166S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c166t_closed)⟩
noncomputable def c167M : Machine 4 := unpackMachine4 14557551207
noncomputable def c167tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3008f020cf403dc0f733d30c4031c0c4f000000c003300f31
noncomputable def c167tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33fccfc03f3c0f0c3c0ff0030c0c0cec308cc2c33b303
noncomputable def c167t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c167tl c167tr
noncomputable def c167S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c167t⟩
theorem c167tl_closed : every (GhostNGram.checkLocal c167M c167S 1) c167tl.values = true := by
  decide +kernel
theorem c167tr_closed : every (GhostNGram.checkLocal c167M c167S 1) c167tr.values = true := by
  decide +kernel
theorem c167t_closed : every (GhostNGram.checkLocal c167M c167S 1) c167t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c167tl c167tr (by decide +kernel) c167tl_closed c167tr_closed
noncomputable def c167 : VerifiedNonhalting4 := ⟨c167M,
  GhostNGram.check_neverHalts c167M c167S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c167t_closed)⟩
noncomputable def c168M : Machine 4 := unpackMachine4 14867951207
noncomputable def c168tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3cc3d0f0f40c3d000f7303d330f4f300000c43300000003000ccc033031
noncomputable def c168tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3c0f3000ffc033f0338c033303ccf3020030833020c008f002ccc08c0ce
noncomputable def c168t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212029) c168tl c168tr
noncomputable def c168S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 6 3 2 0x3f30fc300), c168t⟩
theorem c168tl_closed : every (GhostNGram.checkLocal c168M c168S 2) c168tl.values = true := by
  decide +kernel
theorem c168tr_closed : every (GhostNGram.checkLocal c168M c168S 2) c168tr.values = true := by
  decide +kernel
theorem c168t_closed : every (GhostNGram.checkLocal c168M c168S 2) c168t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212029) c168tl c168tr (by decide +kernel) c168tl_closed c168tr_closed
noncomputable def c168 : VerifiedNonhalting4 := ⟨c168M,
  GhostNGram.check_neverHalts c168M c168S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c168t_closed)⟩
noncomputable def c169M : Machine 4 := unpackMachine4 14871151207
noncomputable def c169tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x30cf4c03d00cf7333100cc43331000f400310f3033cc00c30000000c0033000cc3033031
noncomputable def c169tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xc33f300fc033f300cc0cce33338003fcf3080cc20f30830c2cc00800c2cc308c0ce
noncomputable def c169t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12290) c169tl c169tr
noncomputable def c169S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c169t⟩
theorem c169tl_closed : every (GhostNGram.checkLocal c169M c169S 2) c169tl.values = true := by
  decide +kernel
theorem c169tr_closed : every (GhostNGram.checkLocal c169M c169S 2) c169tr.values = true := by
  decide +kernel
theorem c169t_closed : every (GhostNGram.checkLocal c169M c169S 2) c169t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12290) c169tl c169tr (by decide +kernel) c169tl_closed c169tr_closed
noncomputable def c169 : VerifiedNonhalting4 := ⟨c169M,
  GhostNGram.check_neverHalts c169M c169S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c169t_closed)⟩
noncomputable def c170M : Machine 4 := unpackMachine4 14874351207
noncomputable def c170tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0b30230f4c02f008c3100f40310000c00c0c703d
noncomputable def c170tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xff03fc0cc0f3c3cfcc2033b0c2fc080c2330b0ce
noncomputable def c170t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3842) c170tl c170tr
noncomputable def c170S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c170t⟩
theorem c170tl_closed : every (GhostNGram.checkLocal c170M c170S 1) c170tl.values = true := by
  decide +kernel
theorem c170tr_closed : every (GhostNGram.checkLocal c170M c170S 1) c170tr.values = true := by
  decide +kernel
theorem c170t_closed : every (GhostNGram.checkLocal c170M c170S 1) c170t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3842) c170tl c170tr (by decide +kernel) c170tl_closed c170tr_closed
noncomputable def c170 : VerifiedNonhalting4 := ⟨c170M,
  GhostNGram.check_neverHalts c170M c170S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c170t_closed)⟩
noncomputable def c171M : Machine 4 := unpackMachine4 15104751207
noncomputable def c171t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0ff03300ff0c230080c2330833d00f703d00c40003000cc0c0c733d
noncomputable def c171S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c171t⟩
theorem c171t_closed : every (GhostNGram.checkLocal c171M c171S 1) c171t.values = true := by
  decide +kernel
noncomputable def c171 : VerifiedNonhalting4 := ⟨c171M,
  GhostNGram.check_neverHalts c171M c171S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c171t_closed)⟩
noncomputable def c172M : Machine 4 := unpackMachine4 15175151207
noncomputable def c172tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0200f703d03f70310000c0000c4cf1
noncomputable def c172tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0ff03300fc3cec308cc2303b3ce
noncomputable def c172t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c172tl c172tr
noncomputable def c172S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c172t⟩
theorem c172tl_closed : every (GhostNGram.checkLocal c172M c172S 1) c172tl.values = true := by
  decide +kernel
theorem c172tr_closed : every (GhostNGram.checkLocal c172M c172S 1) c172tr.values = true := by
  decide +kernel
theorem c172t_closed : every (GhostNGram.checkLocal c172M c172S 1) c172t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c172tl c172tr (by decide +kernel) c172tl_closed c172tr_closed
noncomputable def c172 : VerifiedNonhalting4 := ⟨c172M,
  GhostNGram.check_neverHalts c172M c172S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c172t_closed)⟩
noncomputable def c173M : Machine 4 := unpackMachine4 15187951207
noncomputable def c173tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf40c3d0c3c43cf10ffc43f00000c43c0000000300003c000c31
noncomputable def c173tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfc0c3f33cccc3f333fcc0fce300cc00c20f0083f0200f38cc33
noncomputable def c173t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12290) c173tl c173tr
noncomputable def c173S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 2 3 2 0xc0), c173t⟩
theorem c173tl_closed : every (GhostNGram.checkLocal c173M c173S 2) c173tl.values = true := by
  decide +kernel
theorem c173tr_closed : every (GhostNGram.checkLocal c173M c173S 2) c173tr.values = true := by
  decide +kernel
theorem c173t_closed : every (GhostNGram.checkLocal c173M c173S 2) c173t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12290) c173tl c173tr (by decide +kernel) c173tl_closed c173tr_closed
noncomputable def c173 : VerifiedNonhalting4 := ⟨c173M,
  GhostNGram.check_neverHalts c173M c173S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c173t_closed)⟩
noncomputable def c174M : Machine 4 := unpackMachine4 15207151207
noncomputable def c174tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3f403df0f4cfdf0c4cf10000c0000c7cf1
noncomputable def c174tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcffefffb03333fbcfef0080c2f0f83fe
noncomputable def c174t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c174tl c174tr
noncomputable def c174S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c174t⟩
theorem c174tl_closed : every (GhostNGram.checkLocal c174M c174S 1) c174tl.values = true := by
  decide +kernel
theorem c174tr_closed : every (GhostNGram.checkLocal c174M c174S 1) c174tr.values = true := by
  decide +kernel
theorem c174t_closed : every (GhostNGram.checkLocal c174M c174S 1) c174t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c174tl c174tr (by decide +kernel) c174tl_closed c174tr_closed
noncomputable def c174 : VerifiedNonhalting4 := ⟨c174M,
  GhostNGram.check_neverHalts c174M c174S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c174t_closed)⟩
noncomputable def c175M : Machine 4 := unpackMachine4 15210351207
noncomputable def c175tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf00803d3008cf10000c0000c7cf1
noncomputable def c175tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffffec0cc3fef0f8cfef3f8ffe
noncomputable def c175t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c175tl c175tr
noncomputable def c175S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c175t⟩
theorem c175tl_closed : every (GhostNGram.checkLocal c175M c175S 1) c175tl.values = true := by
  decide +kernel
theorem c175tr_closed : every (GhostNGram.checkLocal c175M c175S 1) c175tr.values = true := by
  decide +kernel
theorem c175t_closed : every (GhostNGram.checkLocal c175M c175S 1) c175t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c175tl c175tr (by decide +kernel) c175tl_closed c175tr_closed
noncomputable def c175 : VerifiedNonhalting4 := ⟨c175M,
  GhostNGram.check_neverHalts c175M c175S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c175t_closed)⟩
noncomputable def c176M : Machine 4 := unpackMachine4 15296751227
noncomputable def c176tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc02c0c403dc0f4ccc0000c00c030031
noncomputable def c176tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfff03f0ffccf3c308cc2c0cc03f
noncomputable def c176t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c176tl c176tr
noncomputable def c176S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c176t⟩
theorem c176tl_closed : every (GhostNGram.checkLocal c176M c176S 1) c176tl.values = true := by
  decide +kernel
theorem c176tr_closed : every (GhostNGram.checkLocal c176M c176S 1) c176tr.values = true := by
  decide +kernel
theorem c176t_closed : every (GhostNGram.checkLocal c176M c176S 1) c176t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c176tl c176tr (by decide +kernel) c176tl_closed c176tr_closed
noncomputable def c176 : VerifiedNonhalting4 := ⟨c176M,
  GhostNGram.check_neverHalts c176M c176S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c176t_closed)⟩
noncomputable def c177M : Machine 4 := unpackMachine4 15296751247
noncomputable def c177tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x300803dc0f40310000c003333031
noncomputable def c177tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfff03f0ffccf3c308cc2c0cc03f
noncomputable def c177t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c177tl c177tr
noncomputable def c177S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c177t⟩
theorem c177tl_closed : every (GhostNGram.checkLocal c177M c177S 1) c177tl.values = true := by
  decide +kernel
theorem c177tr_closed : every (GhostNGram.checkLocal c177M c177S 1) c177tr.values = true := by
  decide +kernel
theorem c177t_closed : every (GhostNGram.checkLocal c177M c177S 1) c177t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c177tl c177tr (by decide +kernel) c177tl_closed c177tr_closed
noncomputable def c177 : VerifiedNonhalting4 := ⟨c177M,
  GhostNGram.check_neverHalts c177M c177S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c177t_closed)⟩
noncomputable def c178M : Machine 4 := unpackMachine4 15296751327
noncomputable def c178tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30cc0fc00030c03c303c00000003000030003300
noncomputable def c178tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcc0830020f008003d0cf303fcc000c40c3d
noncomputable def c178tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15564) c178tll c178tlr
noncomputable def c178trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x333ccc0f30c3ccc33300308c033330cccf33
noncomputable def c178trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3ffc0c3f00ffc3ff330fcc33f333fcc003f
noncomputable def c178tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15603) c178trl c178trr
noncomputable def c178t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16130) c178tl c178tr
noncomputable def c178S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c178t⟩
theorem c178tll_closed : every (GhostNGram.checkLocal c178M c178S 2) c178tll.values = true := by
  decide +kernel
theorem c178tlr_closed : every (GhostNGram.checkLocal c178M c178S 2) c178tlr.values = true := by
  decide +kernel
theorem c178tl_closed : every (GhostNGram.checkLocal c178M c178S 2) c178tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15564) c178tll c178tlr (by decide +kernel) c178tll_closed c178tlr_closed
theorem c178trl_closed : every (GhostNGram.checkLocal c178M c178S 2) c178trl.values = true := by
  decide +kernel
theorem c178trr_closed : every (GhostNGram.checkLocal c178M c178S 2) c178trr.values = true := by
  decide +kernel
theorem c178tr_closed : every (GhostNGram.checkLocal c178M c178S 2) c178tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15603) c178trl c178trr (by decide +kernel) c178trl_closed c178trr_closed
theorem c178t_closed : every (GhostNGram.checkLocal c178M c178S 2) c178t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16130) c178tl c178tr (by decide +kernel) c178tl_closed c178tr_closed
noncomputable def c178 : VerifiedNonhalting4 := ⟨c178M,
  GhostNGram.check_neverHalts c178M c178S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c178t_closed)⟩
noncomputable def c179M : Machine 4 := unpackMachine4 15296751447
noncomputable def c179tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x300803df0f7cfc0000c0033f0031
noncomputable def c179tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3fffcf3030b03333cc03f
noncomputable def c179t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c179tl c179tr
noncomputable def c179S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c179t⟩
theorem c179tl_closed : every (GhostNGram.checkLocal c179M c179S 1) c179tl.values = true := by
  decide +kernel
theorem c179tr_closed : every (GhostNGram.checkLocal c179M c179S 1) c179tr.values = true := by
  decide +kernel
theorem c179t_closed : every (GhostNGram.checkLocal c179M c179S 1) c179t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c179tl c179tr (by decide +kernel) c179tl_closed c179tr_closed
noncomputable def c179 : VerifiedNonhalting4 := ⟨c179M,
  GhostNGram.check_neverHalts c179M c179S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c179t_closed)⟩
noncomputable def c180M : Machine 4 := unpackMachine4 15296751527
noncomputable def c180tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3133ff33ffc30ff330fc00ff333fc303f03fc0cc0f033c000000300003f0030fc
noncomputable def c180tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xcfff00ffcc3ff03cfc30f3000fcc0ff0ff080cc20cf083002000f40f3d00308c033
noncomputable def c180t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3889) c180tl c180tr
noncomputable def c180S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x3f3c3f00), (unpackWindows 3 3 2 0x3300), c180t⟩
theorem c180tl_closed : every (GhostNGram.checkLocal c180M c180S 2) c180tl.values = true := by
  decide +kernel
theorem c180tr_closed : every (GhostNGram.checkLocal c180M c180S 2) c180tr.values = true := by
  decide +kernel
theorem c180t_closed : every (GhostNGram.checkLocal c180M c180S 2) c180t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3889) c180tl c180tr (by decide +kernel) c180tl_closed c180tr_closed
noncomputable def c180 : VerifiedNonhalting4 := ⟨c180M,
  GhostNGram.check_neverHalts c180M c180S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c180t_closed)⟩
noncomputable def c181M : Machine 4 := unpackMachine4 14163959207
noncomputable def c181tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc430310cc00c0c0333003c0000c00300000000c00033000c300
noncomputable def c181tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfc0c3f0c00c3c030cc0c00c200338003d0f0c43331030f40cce
noncomputable def c181t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3121) c181tl c181tr
noncomputable def c181S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 2 3 2 0xc0), c181t⟩
theorem c181tl_closed : every (GhostNGram.checkLocal c181M c181S 2) c181tl.values = true := by
  decide +kernel
theorem c181tr_closed : every (GhostNGram.checkLocal c181M c181S 2) c181tr.values = true := by
  decide +kernel
theorem c181t_closed : every (GhostNGram.checkLocal c181M c181S 2) c181t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3121) c181tl c181tr (by decide +kernel) c181tl_closed c181tr_closed
noncomputable def c181 : VerifiedNonhalting4 := ⟨c181M,
  GhostNGram.check_neverHalts c181M c181S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c181t_closed)⟩
noncomputable def c182M : Machine 4 := unpackMachine4 14464759467
noncomputable def c182t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc0c2c00cc0300c403d0000c0000f0c02
noncomputable def c182S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c182t⟩
theorem c182t_closed : every (GhostNGram.checkLocal c182M c182S 1) c182t.values = true := by
  decide +kernel
noncomputable def c182 : VerifiedNonhalting4 := ⟨c182M,
  GhostNGram.check_neverHalts c182M c182S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c182t_closed)⟩
noncomputable def c183M : Machine 4 := unpackMachine4 14464759547
noncomputable def c183tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf403103c403c0000c00f000c3c
noncomputable def c183tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc03f30fcc0303f40c20f0bc03
noncomputable def c183t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c183tl c183tr
noncomputable def c183S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c183t⟩
theorem c183tl_closed : every (GhostNGram.checkLocal c183M c183S 1) c183tl.values = true := by
  decide +kernel
theorem c183tr_closed : every (GhostNGram.checkLocal c183M c183S 1) c183tr.values = true := by
  decide +kernel
theorem c183t_closed : every (GhostNGram.checkLocal c183M c183S 1) c183t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c183tl c183tr (by decide +kernel) c183tl_closed c183tr_closed
noncomputable def c183 : VerifiedNonhalting4 := ⟨c183M,
  GhostNGram.check_neverHalts c183M c183S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c183t_closed)⟩
noncomputable def c184M : Machine 4 := unpackMachine4 14643959207
noncomputable def c184tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf40310cc40c00000c003c00cc0
noncomputable def c184tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfccc300fcc03030803e0cf8f03
noncomputable def c184t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c184tl c184tr
noncomputable def c184S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c184t⟩
theorem c184tl_closed : every (GhostNGram.checkLocal c184M c184S 1) c184tl.values = true := by
  decide +kernel
theorem c184tr_closed : every (GhostNGram.checkLocal c184M c184S 1) c184tr.values = true := by
  decide +kernel
theorem c184t_closed : every (GhostNGram.checkLocal c184M c184S 1) c184t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c184tl c184tr (by decide +kernel) c184tl_closed c184tr_closed
noncomputable def c184 : VerifiedNonhalting4 := ⟨c184M,
  GhostNGram.check_neverHalts c184M c184S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c184t_closed)⟩
noncomputable def c185M : Machine 4 := unpackMachine4 14871159207
noncomputable def c185tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cf7c3d0cf7c310000c0000c403d
noncomputable def c185tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfccf3f3ccc330308ccef33bc33
noncomputable def c185t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16189) c185tl c185tr
noncomputable def c185S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c185t⟩
theorem c185tl_closed : every (GhostNGram.checkLocal c185M c185S 1) c185tl.values = true := by
  decide +kernel
theorem c185tr_closed : every (GhostNGram.checkLocal c185M c185S 1) c185tr.values = true := by
  decide +kernel
theorem c185t_closed : every (GhostNGram.checkLocal c185M c185S 1) c185t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16189) c185tl c185tr (by decide +kernel) c185tl_closed c185tr_closed
noncomputable def c185 : VerifiedNonhalting4 := ⟨c185M,
  GhostNGram.check_neverHalts c185M c185S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c185t_closed)⟩
noncomputable def c186M : Machine 4 := unpackMachine4 14874359207
noncomputable def c186tllll : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 11 0x600008dbd6ddb701710ac10000000002281bb6ed00002dbd04aed00002dbd000cf0000040801b6b0000028100000000001006ddaf0000010095daf00000100bb76b00000281
noncomputable def c186tlllr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 11 0x257ae218ac16ddb7016b8ac10025786218ac16ddb7ae218ac195db7ae218ac100257c4218ac16ddb786218ac10025701710ac16ddb7c4218ac195db7c4218ac195db786218ac1
noncomputable def c186tlll : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 2636315374979777) c186tllll c186tlllr
noncomputable def c186tllrl : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 11 0x257ae2b8ac16ddb7000056d500257862b8ac16ddb7ae2b8ac195db7ae2b8ac100257c42b8ac16ddb7862b8ac100257016b8ac16ddb7c42b8ac195db7c42b8ac195db7862b8ac1
noncomputable def c186tllrr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 11 0x257862186d56ddb7ae2186d500257c42186d56ddb7862186d595db7862186d500257017106d56ddb7c42186d500257000056d56ddb7017106d595db7017106d595db7c42186d5
noncomputable def c186tllr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 2636315350816469) c186tllrl c186tllrr
noncomputable def c186tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 2636315374619329) c186tlll c186tllr
noncomputable def c186tlrll : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 11 0x257862b86d56ddb7ae2b86d500257c42b86d56ddb7862b86d595db7862b86d500257016b86d56ddb7c42b86d500257ae2186d56ddb7016b86d595db7016b86d595db7c42b86d5
noncomputable def c186tlrlr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 11 0x6ddb70171083695db701710836000db00005c2e6ddbb00005c2e95dbb00005c2e0025700005ae1000000004530200257ae2b86d56ddb700005ae195db700005ae1000000171091a
noncomputable def c186tlrl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 2636318272882389) c186tlrll c186tlrlr
noncomputable def c186tlrrl : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 11 0x6ddb7016b883695db7016b88366ddb7ae21883695db7ae21883600257ae2188366ddb78621883695db7862188366ddb7c421883695db7c421883600257c42188360025786218836
noncomputable def c186tlrrr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 11 0xc421894a000008621894a6ddb7ae2b883695db7ae2b883600257ae2b88366ddb7862b883695db7862b88366ddb7c42b883695db7c42b883600257c42b883600257862b8836
noncomputable def c186tlrr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 2572709234742) c186tlrrl c186tlrrr
noncomputable def c186tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 2572709595190) c186tlrl c186tlrr
noncomputable def c186tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 2636318272227029) c186tll c186tlr
noncomputable def c186trlll : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 11 0x1284310c5ebb6edc4310c5e000122e210c5ebb6ed84310c5e04aed84310c5e00000ae2b894abb6ed2e210c5e00000016b894a00000c42b894a00000862b894a04aed2e210c5e
noncomputable def c186trllr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 11 0x12c5710c5ebb6ed000b5c5e0001285710c5ebb6edc5710c5e04aedc5710c5e000122d710c5ebb6ed85710c5e00012c4310c5ebb6ed2d710c5e04aed2d710c5e04aed85710c5e
noncomputable def c186trll : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 82385059253342) c186trlll c186trllr
noncomputable def c186trlrl : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 11 0x12c4315c5ebb6ed2d715c5e0001284315c5ebb6edc4315c5e04aedc4315c5e000122e215c5ebb6ed84315c5e00012000b5c5ebb6ed2e215c5e04aed2e215c5e04aed84315c5e
noncomputable def c186trlrr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 11 0x4aed000b886e6ddbb0000058b00012c5715c5e00006000b886ebb6ed000b886e0001285715c5ebb6edc5715c5e000122d715c5ebb6ed85715c5e04aed85715c5e04aedc5715c5e
noncomputable def c186trlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 82382530108510) c186trlrl c186trlrr
noncomputable def c186trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 82381768449118) c186trll c186trlr
noncomputable def c186trrll : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 11 0x122e210be3bb6ed84310be300012000b8bc3bb6ed2e210be304aed2e210be3000db000005a3bb6ed000b8bc3bb6ed0000079704aed00000797000060000279704aed000b8bc3
noncomputable def c186trrlr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 11 0x1285710be3bb6edc5710be3000122d710be3bb6ed85710be304aed85710be300012c4310be3bb6ed2d710be30001284310be3bb6edc4310be304aedc4310be304aed2d710be3
noncomputable def c186trrl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 82383985511395) c186trrll c186trrlr
noncomputable def c186trrrl : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 11 0x1284315be3bb6edc4315be3000122e215be3bb6ed84315be304aed84315be300012000b5be3bb6ed2e215be300012c5710be3bb6ed000b5be304aed000b5be304aed2e215be3
noncomputable def c186trrrr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 10 0x12c5715be30001285715be3bb6edc5715be304aedc5715be3000122d715be3bb6ed85715be300012c4315be3bb6ed2d715be304aed2d715be304aed85715be3
noncomputable def c186trrr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 82385059273699) c186trrrl c186trrrr
noncomputable def c186trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 82385080224739) c186trrl c186trrr
noncomputable def c186tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 2636332530664843) c186trl c186trr
noncomputable def c186t : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 2921433418) c186tl c186tr
noncomputable def c186S : GhostNGram.Certificate 4 := ⟨(unpackWindows 25 4 5 0xae2b8862b8c42b8016b8ae21886218c4218000b8c5715857152d715c4315843152e215000b5c5710857102d710c431084310017102e210000050000200000), (unpackWindows 11 4 5 0x95dbb6ddbb000db0025795db76ddb70001204aedbb6ed0000600000), c186t⟩
theorem c186tllll_closed : every (GhostNGram.checkLocal c186M c186S 3) c186tllll.values = true := by
  decide +kernel
theorem c186tlllr_closed : every (GhostNGram.checkLocal c186M c186S 3) c186tlllr.values = true := by
  decide +kernel
theorem c186tlll_closed : every (GhostNGram.checkLocal c186M c186S 3) c186tlll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 2636315374979777) c186tllll c186tlllr (by decide +kernel) c186tllll_closed c186tlllr_closed
theorem c186tllrl_closed : every (GhostNGram.checkLocal c186M c186S 3) c186tllrl.values = true := by
  decide +kernel
theorem c186tllrr_closed : every (GhostNGram.checkLocal c186M c186S 3) c186tllrr.values = true := by
  decide +kernel
theorem c186tllr_closed : every (GhostNGram.checkLocal c186M c186S 3) c186tllr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 2636315350816469) c186tllrl c186tllrr (by decide +kernel) c186tllrl_closed c186tllrr_closed
theorem c186tll_closed : every (GhostNGram.checkLocal c186M c186S 3) c186tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 2636315374619329) c186tlll c186tllr (by decide +kernel) c186tlll_closed c186tllr_closed
theorem c186tlrll_closed : every (GhostNGram.checkLocal c186M c186S 3) c186tlrll.values = true := by
  decide +kernel
theorem c186tlrlr_closed : every (GhostNGram.checkLocal c186M c186S 3) c186tlrlr.values = true := by
  decide +kernel
theorem c186tlrl_closed : every (GhostNGram.checkLocal c186M c186S 3) c186tlrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 2636318272882389) c186tlrll c186tlrlr (by decide +kernel) c186tlrll_closed c186tlrlr_closed
theorem c186tlrrl_closed : every (GhostNGram.checkLocal c186M c186S 3) c186tlrrl.values = true := by
  decide +kernel
theorem c186tlrrr_closed : every (GhostNGram.checkLocal c186M c186S 3) c186tlrrr.values = true := by
  decide +kernel
theorem c186tlrr_closed : every (GhostNGram.checkLocal c186M c186S 3) c186tlrr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 2572709234742) c186tlrrl c186tlrrr (by decide +kernel) c186tlrrl_closed c186tlrrr_closed
theorem c186tlr_closed : every (GhostNGram.checkLocal c186M c186S 3) c186tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 2572709595190) c186tlrl c186tlrr (by decide +kernel) c186tlrl_closed c186tlrr_closed
theorem c186tl_closed : every (GhostNGram.checkLocal c186M c186S 3) c186tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 2636318272227029) c186tll c186tlr (by decide +kernel) c186tll_closed c186tlr_closed
theorem c186trlll_closed : every (GhostNGram.checkLocal c186M c186S 3) c186trlll.values = true := by
  decide +kernel
theorem c186trllr_closed : every (GhostNGram.checkLocal c186M c186S 3) c186trllr.values = true := by
  decide +kernel
theorem c186trll_closed : every (GhostNGram.checkLocal c186M c186S 3) c186trll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 82385059253342) c186trlll c186trllr (by decide +kernel) c186trlll_closed c186trllr_closed
theorem c186trlrl_closed : every (GhostNGram.checkLocal c186M c186S 3) c186trlrl.values = true := by
  decide +kernel
theorem c186trlrr_closed : every (GhostNGram.checkLocal c186M c186S 3) c186trlrr.values = true := by
  decide +kernel
theorem c186trlr_closed : every (GhostNGram.checkLocal c186M c186S 3) c186trlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 82382530108510) c186trlrl c186trlrr (by decide +kernel) c186trlrl_closed c186trlrr_closed
theorem c186trl_closed : every (GhostNGram.checkLocal c186M c186S 3) c186trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 82381768449118) c186trll c186trlr (by decide +kernel) c186trll_closed c186trlr_closed
theorem c186trrll_closed : every (GhostNGram.checkLocal c186M c186S 3) c186trrll.values = true := by
  decide +kernel
theorem c186trrlr_closed : every (GhostNGram.checkLocal c186M c186S 3) c186trrlr.values = true := by
  decide +kernel
theorem c186trrl_closed : every (GhostNGram.checkLocal c186M c186S 3) c186trrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 82383985511395) c186trrll c186trrlr (by decide +kernel) c186trrll_closed c186trrlr_closed
theorem c186trrrl_closed : every (GhostNGram.checkLocal c186M c186S 3) c186trrrl.values = true := by
  decide +kernel
theorem c186trrrr_closed : every (GhostNGram.checkLocal c186M c186S 3) c186trrrr.values = true := by
  decide +kernel
theorem c186trrr_closed : every (GhostNGram.checkLocal c186M c186S 3) c186trrr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 82385059273699) c186trrrl c186trrrr (by decide +kernel) c186trrrl_closed c186trrrr_closed
theorem c186trr_closed : every (GhostNGram.checkLocal c186M c186S 3) c186trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 82385080224739) c186trrl c186trrr (by decide +kernel) c186trrl_closed c186trrr_closed
theorem c186tr_closed : every (GhostNGram.checkLocal c186M c186S 3) c186tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 2636332530664843) c186trl c186trr (by decide +kernel) c186trl_closed c186trr_closed
theorem c186t_closed : every (GhostNGram.checkLocal c186M c186S 3) c186t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 2921433418) c186tl c186tr (by decide +kernel) c186tl_closed c186tr_closed
noncomputable def c186 : VerifiedNonhalting4 := ⟨c186M,
  GhostNGram.check_neverHalts c186M c186S 3
    (ghost_check_of_parts _ _ _ (by decide +kernel) c186t_closed)⟩
noncomputable def c187M : Machine 4 := unpackMachine4 14877559207
noncomputable def c187tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3dfcf403df0f433df3000310000c003303c31
noncomputable def c187tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcfc03f0cfcf3ff0cccf3333bcce30cfcf3
noncomputable def c187t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c187tl c187tr
noncomputable def c187S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c187t⟩
theorem c187tl_closed : every (GhostNGram.checkLocal c187M c187S 1) c187tl.values = true := by
  decide +kernel
theorem c187tr_closed : every (GhostNGram.checkLocal c187M c187S 1) c187tr.values = true := by
  decide +kernel
theorem c187t_closed : every (GhostNGram.checkLocal c187M c187S 1) c187t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c187tl c187tr (by decide +kernel) c187tl_closed c187tr_closed
noncomputable def c187 : VerifiedNonhalting4 := ⟨c187M,
  GhostNGram.check_neverHalts c187M c187S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c187t_closed)⟩
noncomputable def c188M : Machine 4 := unpackMachine4 15104759367
noncomputable def c188tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33100f40cc0f3003133003c00000c003c00fc0
noncomputable def c188tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfc3f33fcc03f3ccc0f30c080c230cccf3
noncomputable def c188t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c188tl c188tr
noncomputable def c188S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c188t⟩
theorem c188tl_closed : every (GhostNGram.checkLocal c188M c188S 1) c188tl.values = true := by
  decide +kernel
theorem c188tr_closed : every (GhostNGram.checkLocal c188M c188S 1) c188tr.values = true := by
  decide +kernel
theorem c188t_closed : every (GhostNGram.checkLocal c188M c188S 1) c188t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c188tl c188tr (by decide +kernel) c188tl_closed c188tr_closed
noncomputable def c188 : VerifiedNonhalting4 := ⟨c188M,
  GhostNGram.check_neverHalts c188M c188S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c188t_closed)⟩
noncomputable def c189M : Machine 4 := unpackMachine4 15104759547
noncomputable def c189tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3f00fc33f0c3c0000c00f003c3c
noncomputable def c189tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33f7c3d03f403dfff00310fc4c3d
noncomputable def c189tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4092) c189tll c189tlr
noncomputable def c189tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfffc3ff3ffccfff0fc0fff3fc03f30cfc3303083fd3ff7ffd0f08c3f
noncomputable def c189t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c189tl c189tr
noncomputable def c189S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c189t⟩
theorem c189tll_closed : every (GhostNGram.checkLocal c189M c189S 1) c189tll.values = true := by
  decide +kernel
theorem c189tlr_closed : every (GhostNGram.checkLocal c189M c189S 1) c189tlr.values = true := by
  decide +kernel
theorem c189tl_closed : every (GhostNGram.checkLocal c189M c189S 1) c189tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4092) c189tll c189tlr (by decide +kernel) c189tll_closed c189tlr_closed
theorem c189tr_closed : every (GhostNGram.checkLocal c189M c189S 1) c189tr.values = true := by
  decide +kernel
theorem c189t_closed : every (GhostNGram.checkLocal c189M c189S 1) c189t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c189tl c189tr (by decide +kernel) c189tl_closed c189tr_closed
noncomputable def c189 : VerifiedNonhalting4 := ⟨c189M,
  GhostNGram.check_neverHalts c189M c189S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c189t_closed)⟩
noncomputable def c190M : Machine 4 := unpackMachine4 15251959207
noncomputable def c190tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33d3f0003100f4f000000c000c00cc0
noncomputable def c190tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfcff300fcf3303383ce30cccf3
noncomputable def c190t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c190tl c190tr
noncomputable def c190S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c190t⟩
theorem c190tl_closed : every (GhostNGram.checkLocal c190M c190S 1) c190tl.values = true := by
  decide +kernel
theorem c190tr_closed : every (GhostNGram.checkLocal c190M c190S 1) c190tr.values = true := by
  decide +kernel
theorem c190t_closed : every (GhostNGram.checkLocal c190M c190S 1) c190t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c190tl c190tr (by decide +kernel) c190tl_closed c190tr_closed
noncomputable def c190 : VerifiedNonhalting4 := ⟨c190M,
  GhostNGram.check_neverHalts c190M c190S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c190t_closed)⟩
noncomputable def c191M : Machine 4 := unpackMachine4 15255159207
noncomputable def c191tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33d00c433100f4cc00000c003c00fc0
noncomputable def c191tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfcff300fcf3303383ce30cccf3
noncomputable def c191t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c191tl c191tr
noncomputable def c191S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c191t⟩
theorem c191tl_closed : every (GhostNGram.checkLocal c191M c191S 1) c191tl.values = true := by
  decide +kernel
theorem c191tr_closed : every (GhostNGram.checkLocal c191M c191S 1) c191tr.values = true := by
  decide +kernel
theorem c191t_closed : every (GhostNGram.checkLocal c191M c191S 1) c191t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c191tl c191tr (by decide +kernel) c191tl_closed c191tr_closed
noncomputable def c191 : VerifiedNonhalting4 := ⟨c191M,
  GhostNGram.check_neverHalts c191M c191S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c191t_closed)⟩
noncomputable def c192M : Machine 4 := unpackMachine4 15261559207
noncomputable def c192tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc200c403d0cf4cc00000c003c00fc0
noncomputable def c192tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfcff300fcf330f38c330ccccf3
noncomputable def c192t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 206) c192tl c192tr
noncomputable def c192S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c192t⟩
theorem c192tl_closed : every (GhostNGram.checkLocal c192M c192S 1) c192tl.values = true := by
  decide +kernel
theorem c192tr_closed : every (GhostNGram.checkLocal c192M c192S 1) c192tr.values = true := by
  decide +kernel
theorem c192t_closed : every (GhostNGram.checkLocal c192M c192S 1) c192t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 206) c192tl c192tr (by decide +kernel) c192tl_closed c192tr_closed
noncomputable def c192 : VerifiedNonhalting4 := ⟨c192M,
  GhostNGram.check_neverHalts c192M c192S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c192t_closed)⟩
noncomputable def c193M : Machine 4 := unpackMachine4 15283959207
noncomputable def c193tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3d3f000310cc4cc00000c003c003c0
noncomputable def c193tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f33ccff300fcc3303080fe0ff8f33
noncomputable def c193t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c193tl c193tr
noncomputable def c193S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c193t⟩
theorem c193tl_closed : every (GhostNGram.checkLocal c193M c193S 1) c193tl.values = true := by
  decide +kernel
theorem c193tr_closed : every (GhostNGram.checkLocal c193M c193S 1) c193tr.values = true := by
  decide +kernel
theorem c193t_closed : every (GhostNGram.checkLocal c193M c193S 1) c193t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c193tl c193tr (by decide +kernel) c193tl_closed c193tr_closed
noncomputable def c193 : VerifiedNonhalting4 := ⟨c193M,
  GhostNGram.check_neverHalts c193M c193S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c193t_closed)⟩
noncomputable def c194M : Machine 4 := unpackMachine4 14080775207
noncomputable def c194t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfc33f00f433d0308cc000c4f000000c000300331
noncomputable def c194S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c194t⟩
theorem c194t_closed : every (GhostNGram.checkLocal c194M c194S 1) c194t.values = true := by
  decide +kernel
noncomputable def c194 : VerifiedNonhalting4 := ⟨c194M,
  GhostNGram.check_neverHalts c194M c194S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c194t_closed)⟩
noncomputable def c195M : Machine 4 := unpackMachine4 14144783267
noncomputable def c195tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc00200308003dc03c4c0f1c00f40031c00c4300c000003000cc03000f1
noncomputable def c195tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc03fcc0ff000ff003f003fc33c2ccf0b03c23030803c230f0b0003
noncomputable def c195t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196802) c195tl c195tr
noncomputable def c195S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 5 3 2 0x330ccc00), c195t⟩
theorem c195tl_closed : every (GhostNGram.checkLocal c195M c195S 2) c195tl.values = true := by
  decide +kernel
theorem c195tr_closed : every (GhostNGram.checkLocal c195M c195S 2) c195tr.values = true := by
  decide +kernel
theorem c195t_closed : every (GhostNGram.checkLocal c195M c195S 2) c195t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196802) c195tl c195tr (by decide +kernel) c195tl_closed c195tr_closed
noncomputable def c195 : VerifiedNonhalting4 := ⟨c195M,
  GhostNGram.check_neverHalts c195M c195S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c195t_closed)⟩
noncomputable def c196M : Machine 4 := unpackMachine4 14208783267
noncomputable def c196tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc00200308003dc03c4c0f1c00f40031c00c4300c000003000cc03000f1
noncomputable def c196tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc03fcc0ff000ff003f003fc33c2ccf0b03c23030803c230f0b0003
noncomputable def c196t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196802) c196tl c196tr
noncomputable def c196S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 5 3 2 0x330ccc00), c196t⟩
theorem c196tl_closed : every (GhostNGram.checkLocal c196M c196S 2) c196tl.values = true := by
  decide +kernel
theorem c196tr_closed : every (GhostNGram.checkLocal c196M c196S 2) c196tr.values = true := by
  decide +kernel
theorem c196t_closed : every (GhostNGram.checkLocal c196M c196S 2) c196t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196802) c196tl c196tr (by decide +kernel) c196tl_closed c196tr_closed
noncomputable def c196 : VerifiedNonhalting4 := ⟨c196M,
  GhostNGram.check_neverHalts c196M c196S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c196t_closed)⟩
noncomputable def c197M : Machine 4 := unpackMachine4 14272783267
noncomputable def c197tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3000800c2c00f4c0f1000f40002003c40031c00c4300c000003000cc03300f1
noncomputable def c197tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x300ff303ff003fc000c003f003fc33c2ccf0b03c23030803c230f080003
noncomputable def c197t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196802) c197tl c197tr
noncomputable def c197S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 5 3 2 0x330ccc00), c197t⟩
theorem c197tl_closed : every (GhostNGram.checkLocal c197M c197S 2) c197tl.values = true := by
  decide +kernel
theorem c197tr_closed : every (GhostNGram.checkLocal c197M c197S 2) c197tr.values = true := by
  decide +kernel
theorem c197t_closed : every (GhostNGram.checkLocal c197M c197S 2) c197t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196802) c197tl c197tr (by decide +kernel) c197tl_closed c197tr_closed
noncomputable def c197 : VerifiedNonhalting4 := ⟨c197M,
  GhostNGram.check_neverHalts c197M c197S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c197t_closed)⟩
noncomputable def c198M : Machine 4 := unpackMachine4 14336783267
noncomputable def c198tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc00200308003dc03c4c0f1c00f40031c00c4300c000003000cc03000f1
noncomputable def c198tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x300ff303ff003fc000c003f003fc33c2ccf0b03c23030803c230f080003
noncomputable def c198t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196802) c198tl c198tr
noncomputable def c198S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 5 3 2 0x330ccc00), c198t⟩
theorem c198tl_closed : every (GhostNGram.checkLocal c198M c198S 2) c198tl.values = true := by
  decide +kernel
theorem c198tr_closed : every (GhostNGram.checkLocal c198M c198S 2) c198tr.values = true := by
  decide +kernel
theorem c198t_closed : every (GhostNGram.checkLocal c198M c198S 2) c198t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196802) c198tl c198tr (by decide +kernel) c198tl_closed c198tr_closed
noncomputable def c198 : VerifiedNonhalting4 := ⟨c198M,
  GhostNGram.check_neverHalts c198M c198S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c198t_closed)⟩
noncomputable def c199M : Machine 4 := unpackMachine4 14592783267
noncomputable def c199t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfc00ff0030803c2c000c00f1000f4300c000003000000c4c002
noncomputable def c199S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0x3300), c199t⟩
theorem c199t_closed : every (GhostNGram.checkLocal c199M c199S 2) c199t.values = true := by
  decide +kernel
noncomputable def c199 : VerifiedNonhalting4 := ⟨c199M,
  GhostNGram.check_neverHalts c199M c199S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c199t_closed)⟩
noncomputable def c200M : Machine 4 := unpackMachine4 14656783267
noncomputable def c200t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xfc00ff3000c03c2c000c30033000800f1000f4300c000003000000c400c2
noncomputable def c200S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0x3300), c200t⟩
theorem c200t_closed : every (GhostNGram.checkLocal c200M c200S 2) c200t.values = true := by
  decide +kernel
noncomputable def c200 : VerifiedNonhalting4 := ⟨c200M,
  GhostNGram.check_neverHalts c200M c200S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c200t_closed)⟩
noncomputable def c201M : Machine 4 := unpackMachine4 14784783267
noncomputable def c201tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc00200308003dc03c4c0f1c00f40031c00c4300c000003000cc03000f1
noncomputable def c201tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc03fcc0ff000ff003f003fc33c2ccf0b03c23030803c230f0b0033
noncomputable def c201t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196802) c201tl c201tr
noncomputable def c201S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 5 3 2 0x330ccc00), c201t⟩
theorem c201tl_closed : every (GhostNGram.checkLocal c201M c201S 2) c201tl.values = true := by
  decide +kernel
theorem c201tr_closed : every (GhostNGram.checkLocal c201M c201S 2) c201tr.values = true := by
  decide +kernel
theorem c201t_closed : every (GhostNGram.checkLocal c201M c201S 2) c201t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196802) c201tl c201tr (by decide +kernel) c201tl_closed c201tr_closed
noncomputable def c201 : VerifiedNonhalting4 := ⟨c201M,
  GhostNGram.check_neverHalts c201M c201S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c201t_closed)⟩
noncomputable def c202M : Machine 4 := unpackMachine4 14912783267
noncomputable def c202tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc00b3002c00f4c0f1000f4c002003c40031c00c4300c000003000cc03300f1
noncomputable def c202tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc03fcc0ffc00fcc033000fc00ffccf08c3c20cf0803c2c0308c0c2c0f0b0033
noncomputable def c202t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 194) c202tl c202tr
noncomputable def c202S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 5 3 2 0x330ccc00), c202t⟩
theorem c202tl_closed : every (GhostNGram.checkLocal c202M c202S 2) c202tl.values = true := by
  decide +kernel
theorem c202tr_closed : every (GhostNGram.checkLocal c202M c202S 2) c202tr.values = true := by
  decide +kernel
theorem c202t_closed : every (GhostNGram.checkLocal c202M c202S 2) c202t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 194) c202tl c202tr (by decide +kernel) c202tl_closed c202tr_closed
noncomputable def c202 : VerifiedNonhalting4 := ⟨c202M,
  GhostNGram.check_neverHalts c202M c202S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c202t_closed)⟩
noncomputable def c203M : Machine 4 := unpackMachine4 14976783267
noncomputable def c203tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x30b00c2c00f4c0f1000f4c002003c40031c00c4300c000003000cc03300f1
noncomputable def c203tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc03fcc0ffc00fff033000fc00ff0c0cf33c2c00ccc3c200f0b03c20cf08f033
noncomputable def c203t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49346) c203tl c203tr
noncomputable def c203S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 7 3 2 0x3f3f30ccc00), c203t⟩
theorem c203tl_closed : every (GhostNGram.checkLocal c203M c203S 2) c203tl.values = true := by
  decide +kernel
theorem c203tr_closed : every (GhostNGram.checkLocal c203M c203S 2) c203tr.values = true := by
  decide +kernel
theorem c203t_closed : every (GhostNGram.checkLocal c203M c203S 2) c203t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49346) c203tl c203tr (by decide +kernel) c203tl_closed c203tr_closed
noncomputable def c203 : VerifiedNonhalting4 := ⟨c203M,
  GhostNGram.check_neverHalts c203M c203S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c203t_closed)⟩
noncomputable def c204M : Machine 4 := unpackMachine4 15168783267
noncomputable def c204tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf400f1303c7300c0000030000c0300031
noncomputable def c204tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x303fc003f003ff33c20030803c20cf0b0033
noncomputable def c204t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49154) c204tl c204tr
noncomputable def c204S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0xcc3300), c204t⟩
theorem c204tl_closed : every (GhostNGram.checkLocal c204M c204S 2) c204tl.values = true := by
  decide +kernel
theorem c204tr_closed : every (GhostNGram.checkLocal c204M c204S 2) c204tr.values = true := by
  decide +kernel
theorem c204t_closed : every (GhostNGram.checkLocal c204M c204S 2) c204t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49154) c204tl c204tr (by decide +kernel) c204tl_closed c204tr_closed
noncomputable def c204 : VerifiedNonhalting4 := ⟨c204M,
  GhostNGram.check_neverHalts c204M c204S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c204t_closed)⟩
noncomputable def c205M : Machine 4 := unpackMachine4 15232783267
noncomputable def c205tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc00200308003dc03c4c0f1c00f40031c00c4300c000003000cc03000f1
noncomputable def c205tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc03fcc0ff000ff003f003fc33c2ccf0b03c23030803c230f0b0033
noncomputable def c205t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196802) c205tl c205tr
noncomputable def c205S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 5 3 2 0x330ccc00), c205t⟩
theorem c205tl_closed : every (GhostNGram.checkLocal c205M c205S 2) c205tl.values = true := by
  decide +kernel
theorem c205tr_closed : every (GhostNGram.checkLocal c205M c205S 2) c205tr.values = true := by
  decide +kernel
theorem c205t_closed : every (GhostNGram.checkLocal c205M c205S 2) c205t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196802) c205tl c205tr (by decide +kernel) c205tl_closed c205tr_closed
noncomputable def c205 : VerifiedNonhalting4 := ⟨c205M,
  GhostNGram.check_neverHalts c205M c205S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c205t_closed)⟩
noncomputable def c206M : Machine 4 := unpackMachine4 14208783287
noncomputable def c206tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc00f400c2c03c4c0f1000f40031c00c4300c000003000cc03000f1
noncomputable def c206tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc03fcc0ff000ff003f003fc33c2ccf0b03c23030803c230f08c003
noncomputable def c206t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196802) c206tl c206tr
noncomputable def c206S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 5 3 2 0x330ccc00), c206t⟩
theorem c206tl_closed : every (GhostNGram.checkLocal c206M c206S 2) c206tl.values = true := by
  decide +kernel
theorem c206tr_closed : every (GhostNGram.checkLocal c206M c206S 2) c206tr.values = true := by
  decide +kernel
theorem c206t_closed : every (GhostNGram.checkLocal c206M c206S 2) c206t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196802) c206tl c206tr (by decide +kernel) c206tl_closed c206tr_closed
noncomputable def c206 : VerifiedNonhalting4 := ⟨c206M,
  GhostNGram.check_neverHalts c206M c206S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c206t_closed)⟩
noncomputable def c207M : Machine 4 := unpackMachine4 14272783287
noncomputable def c207tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc000800c2c00f4c0f1000f40002003c40031c00c4300c000003000cc03300f1
noncomputable def c207tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x300ff303ff003f3000c003f003fc33c2ccf0b03c23030803c230f080003
noncomputable def c207t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196802) c207tl c207tr
noncomputable def c207S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 5 3 2 0x330ccc00), c207t⟩
theorem c207tl_closed : every (GhostNGram.checkLocal c207M c207S 2) c207tl.values = true := by
  decide +kernel
theorem c207tr_closed : every (GhostNGram.checkLocal c207M c207S 2) c207tr.values = true := by
  decide +kernel
theorem c207t_closed : every (GhostNGram.checkLocal c207M c207S 2) c207t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196802) c207tl c207tr (by decide +kernel) c207tl_closed c207tr_closed
noncomputable def c207 : VerifiedNonhalting4 := ⟨c207M,
  GhostNGram.check_neverHalts c207M c207S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c207t_closed)⟩
noncomputable def c208M : Machine 4 := unpackMachine4 14336783287
noncomputable def c208tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc2c0308003dc03c4c0f1c00f40031c00c4300c000003000cc03000f1
noncomputable def c208tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x300ff303ff003f3000c003f003ff33c20000cc3c200f0b03c20cf0b0003
noncomputable def c208t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49346) c208tl c208tr
noncomputable def c208S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 5 3 2 0x330ccc00), c208t⟩
theorem c208tl_closed : every (GhostNGram.checkLocal c208M c208S 2) c208tl.values = true := by
  decide +kernel
theorem c208tr_closed : every (GhostNGram.checkLocal c208M c208S 2) c208tr.values = true := by
  decide +kernel
theorem c208t_closed : every (GhostNGram.checkLocal c208M c208S 2) c208t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49346) c208tl c208tr (by decide +kernel) c208tl_closed c208tr_closed
noncomputable def c208 : VerifiedNonhalting4 := ⟨c208M,
  GhostNGram.check_neverHalts c208M c208S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c208t_closed)⟩
noncomputable def c209M : Machine 4 := unpackMachine4 14464783287
noncomputable def c209t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f03fc0c20f0b00300c40f10000c00303003d
noncomputable def c209S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c209t⟩
theorem c209t_closed : every (GhostNGram.checkLocal c209M c209S 1) c209t.values = true := by
  decide +kernel
noncomputable def c209 : VerifiedNonhalting4 := ⟨c209M,
  GhostNGram.check_neverHalts c209M c209S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c209t_closed)⟩
noncomputable def c210M : Machine 4 := unpackMachine4 14592783287
noncomputable def c210t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfc0ff03083c2c00c0f100f4c0c0000c0000c4c02
noncomputable def c210S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c210t⟩
theorem c210t_closed : every (GhostNGram.checkLocal c210M c210S 1) c210t.values = true := by
  decide +kernel
noncomputable def c210 : VerifiedNonhalting4 := ⟨c210M,
  GhostNGram.check_neverHalts c210M c210S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c210t_closed)⟩
noncomputable def c211M : Machine 4 := unpackMachine4 14656783287
noncomputable def c211t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfc0ff0f0b003300c0f100f4c0c0000c0000c40c2
noncomputable def c211S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c211t⟩
theorem c211t_closed : every (GhostNGram.checkLocal c211M c211S 1) c211t.values = true := by
  decide +kernel
noncomputable def c211 : VerifiedNonhalting4 := ⟨c211M,
  GhostNGram.check_neverHalts c211M c211S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c211t_closed)⟩
noncomputable def c212M : Machine 4 := unpackMachine4 14912783287
noncomputable def c212t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfc00ff0030803c2300cc00f1000f4300c000003000000c73002
noncomputable def c212S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0xcc3300), c212t⟩
theorem c212t_closed : every (GhostNGram.checkLocal c212M c212S 2) c212t.values = true := by
  decide +kernel
noncomputable def c212 : VerifiedNonhalting4 := ⟨c212M,
  GhostNGram.check_neverHalts c212M c212S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c212t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part071
