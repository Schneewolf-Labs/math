import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part188
noncomputable def c1999M : Machine 4 := unpackMachine4 15859879217
noncomputable def c1999tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf373cd30373f13fc4ccdc3c4c3103c73f000c03f03fc03f1
noncomputable def c1999tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ffcffc0ffc00f03fc3ff0fe0ff8fc20f0b3c203fb3fe
noncomputable def c1999t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c1999tl c1999tr
noncomputable def c1999S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c1999t⟩
theorem c1999tl_closed : every (GhostNGram.checkLocal c1999M c1999S 1) c1999tl.values = true := by
  decide +kernel
theorem c1999tr_closed : every (GhostNGram.checkLocal c1999M c1999S 1) c1999tr.values = true := by
  decide +kernel
theorem c1999t_closed : every (GhostNGram.checkLocal c1999M c1999S 1) c1999t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c1999tl c1999tr (by decide +kernel) c1999tl_closed c1999tr_closed
noncomputable def c1999 : VerifiedNonhalting4 := ⟨c1999M,
  GhostNGram.check_neverHalts c1999M c1999S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1999t_closed)⟩
noncomputable def c2000M : Machine 4 := unpackMachine4 15872679217
noncomputable def c2000t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xff0f0b003303403003c4c02
noncomputable def c2000S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2000t⟩
theorem c2000t_closed : every (GhostNGram.checkLocal c2000M c2000S 1) c2000t.values = true := by
  decide +kernel
noncomputable def c2000 : VerifiedNonhalting4 := ⟨c2000M,
  GhostNGram.check_neverHalts c2000M c2000S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2000t_closed)⟩
noncomputable def c2001M : Machine 4 := unpackMachine4 15955879217
noncomputable def c2001t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ff0c300ff303c00cc033c0c3c23034f0d3cc40300cc0c3103c40ce
noncomputable def c2001S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2001t⟩
theorem c2001t_closed : every (GhostNGram.checkLocal c2001M c2001S 1) c2001t.values = true := by
  decide +kernel
noncomputable def c2001 : VerifiedNonhalting4 := ⟨c2001M,
  GhostNGram.check_neverHalts c2001M c2001S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2001t_closed)⟩
noncomputable def c2002M : Machine 4 := unpackMachine4 15987879217
noncomputable def c2002tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfcd0f373cd30373f13fc4ccdc3c4c3103c73f000c03f03fc03f1
noncomputable def c2002tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfff3ff03fc03fc0ff0ffc00c3fecff80fecf08fc2c3f8c03
noncomputable def c2002t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c2002tl c2002tr
noncomputable def c2002S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c2002t⟩
theorem c2002tl_closed : every (GhostNGram.checkLocal c2002M c2002S 1) c2002tl.values = true := by
  decide +kernel
theorem c2002tr_closed : every (GhostNGram.checkLocal c2002M c2002S 1) c2002tr.values = true := by
  decide +kernel
theorem c2002t_closed : every (GhostNGram.checkLocal c2002M c2002S 1) c2002t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c2002tl c2002tr (by decide +kernel) c2002tl_closed c2002tr_closed
noncomputable def c2002 : VerifiedNonhalting4 := ⟨c2002M,
  GhostNGram.check_neverHalts c2002M c2002S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2002t_closed)⟩
noncomputable def c2003M : Machine 4 := unpackMachine4 16071079217
noncomputable def c2003tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30cd0034c0d03340f100c0c3030c70f1
noncomputable def c2003tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30ffc0cc03f03ff0cecf08fc20338033
noncomputable def c2003t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c2003tl c2003tr
noncomputable def c2003S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2003t⟩
theorem c2003tl_closed : every (GhostNGram.checkLocal c2003M c2003S 1) c2003tl.values = true := by
  decide +kernel
theorem c2003tr_closed : every (GhostNGram.checkLocal c2003M c2003S 1) c2003tr.values = true := by
  decide +kernel
theorem c2003t_closed : every (GhostNGram.checkLocal c2003M c2003S 1) c2003t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c2003tl c2003tr (by decide +kernel) c2003tl_closed c2003tr_closed
noncomputable def c2003 : VerifiedNonhalting4 := ⟨c2003M,
  GhostNGram.check_neverHalts c2003M c2003S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2003t_closed)⟩
noncomputable def c2004M : Machine 4 := unpackMachine4 16074279217
noncomputable def c2004tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf080cdc33400203c70f100c0c3030c4c0d
noncomputable def c2004tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30ffc0cc03f03ff0ce3f0800e0338033
noncomputable def c2004t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13250) c2004tl c2004tr
noncomputable def c2004S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2004t⟩
theorem c2004tl_closed : every (GhostNGram.checkLocal c2004M c2004S 1) c2004tl.values = true := by
  decide +kernel
theorem c2004tr_closed : every (GhostNGram.checkLocal c2004M c2004S 1) c2004tr.values = true := by
  decide +kernel
theorem c2004t_closed : every (GhostNGram.checkLocal c2004M c2004S 1) c2004t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13250) c2004tl c2004tr (by decide +kernel) c2004tl_closed c2004tr_closed
noncomputable def c2004 : VerifiedNonhalting4 := ⟨c2004M,
  GhostNGram.check_neverHalts c2004M c2004S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2004t_closed)⟩
noncomputable def c2005M : Machine 4 := unpackMachine4 16077479217
noncomputable def c2005tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc334c0d03340f100c0c3030c70f1
noncomputable def c2005tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3fc03f03ff0cecf08fc2033b033
noncomputable def c2005t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c2005tl c2005tr
noncomputable def c2005S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2005t⟩
theorem c2005tl_closed : every (GhostNGram.checkLocal c2005M c2005S 1) c2005tl.values = true := by
  decide +kernel
theorem c2005tr_closed : every (GhostNGram.checkLocal c2005M c2005S 1) c2005tr.values = true := by
  decide +kernel
theorem c2005t_closed : every (GhostNGram.checkLocal c2005M c2005S 1) c2005t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c2005tl c2005tr (by decide +kernel) c2005tl_closed c2005tr_closed
noncomputable def c2005 : VerifiedNonhalting4 := ⟨c2005M,
  GhostNGram.check_neverHalts c2005M c2005S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2005t_closed)⟩
noncomputable def c2006M : Machine 4 := unpackMachine4 16087079217
noncomputable def c2006tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xcf50003c250001aaeaa6400056faa9900017beaa64000000328100000000601ea48000180561a0000a04067800050d
noncomputable def c2006tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x19f7bdefa406796f7be9019f5bdefa406780b7be933d402ea385f278005be9019f7d56fa4067eab7be9
noncomputable def c2006tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 27807165129) c2006tll c2006tlr
noncomputable def c2006trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x356f7d3e33e402df4f80036ab7d3e000c5bdf4f9eac0005d3600015d54c080005f55302019e5d464a80035f55d3e
noncomputable def c2006trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xd7be9f5c00316fa7d7000d5be9f5ccf900ba7c733d4000120deac000068f000c000de5c0036aba7d7
noncomputable def c2006tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 904887614) c2006trl c2006trr
noncomputable def c2006t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 414466) c2006tl c2006tr
noncomputable def c2006S : GhostNGram.Certificate 4 := ⟨(unpackWindows 14 3 5 0x2f7d56fa2df5aae805d5ef7adee5bdf55b80b7beaa00140018000), (unpackWindows 6 3 5 0x1eac19f2019e67a80030000), c2006t⟩
theorem c2006tll_closed : every (GhostNGram.checkLocal c2006M c2006S 2) c2006tll.values = true := by
  decide +kernel
theorem c2006tlr_closed : every (GhostNGram.checkLocal c2006M c2006S 2) c2006tlr.values = true := by
  decide +kernel
theorem c2006tl_closed : every (GhostNGram.checkLocal c2006M c2006S 2) c2006tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 27807165129) c2006tll c2006tlr (by decide +kernel) c2006tll_closed c2006tlr_closed
theorem c2006trl_closed : every (GhostNGram.checkLocal c2006M c2006S 2) c2006trl.values = true := by
  decide +kernel
theorem c2006trr_closed : every (GhostNGram.checkLocal c2006M c2006S 2) c2006trr.values = true := by
  decide +kernel
theorem c2006tr_closed : every (GhostNGram.checkLocal c2006M c2006S 2) c2006tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 904887614) c2006trl c2006trr (by decide +kernel) c2006trl_closed c2006trr_closed
theorem c2006t_closed : every (GhostNGram.checkLocal c2006M c2006S 2) c2006t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 414466) c2006tl c2006tr (by decide +kernel) c2006tl_closed c2006tr_closed
noncomputable def c2006 : VerifiedNonhalting4 := ⟨c2006M,
  GhostNGram.check_neverHalts c2006M c2006S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2006t_closed)⟩
noncomputable def c2007M : Machine 4 := unpackMachine4 16093479217
noncomputable def c2007tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf373cd30340cdc334c3103c4cf000c0c30f3c30f1
noncomputable def c2007tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ff0ffccccf3300ff0cec0ccfc20f0b3c20338333
noncomputable def c2007t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c2007tl c2007tr
noncomputable def c2007S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2007t⟩
theorem c2007tl_closed : every (GhostNGram.checkLocal c2007M c2007S 1) c2007tl.values = true := by
  decide +kernel
theorem c2007tr_closed : every (GhostNGram.checkLocal c2007M c2007S 1) c2007tr.values = true := by
  decide +kernel
theorem c2007t_closed : every (GhostNGram.checkLocal c2007M c2007S 1) c2007t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c2007tl c2007tr (by decide +kernel) c2007tl_closed c2007tr_closed
noncomputable def c2007 : VerifiedNonhalting4 := ⟨c2007M,
  GhostNGram.check_neverHalts c2007M c2007S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2007t_closed)⟩
noncomputable def c2008M : Machine 4 := unpackMachine4 16103079217
noncomputable def c2008tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc334c0d03340f100c0c3030c70f1
noncomputable def c2008tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3fc03f03ff0fecf08fc203fb033
noncomputable def c2008t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c2008tl c2008tr
noncomputable def c2008S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2008t⟩
theorem c2008tl_closed : every (GhostNGram.checkLocal c2008M c2008S 1) c2008tl.values = true := by
  decide +kernel
theorem c2008tr_closed : every (GhostNGram.checkLocal c2008M c2008S 1) c2008tr.values = true := by
  decide +kernel
theorem c2008t_closed : every (GhostNGram.checkLocal c2008M c2008S 1) c2008t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c2008tl c2008tr (by decide +kernel) c2008tl_closed c2008tr_closed
noncomputable def c2008 : VerifiedNonhalting4 := ⟨c2008M,
  GhostNGram.check_neverHalts c2008M c2008S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2008t_closed)⟩
noncomputable def c2009M : Machine 4 := unpackMachine4 16106279217
noncomputable def c2009tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf080cdc337c0203c70f100c0c3030c4c0d
noncomputable def c2009tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30ffc0cc03f03fc0fe3f0bfc230fb0fe
noncomputable def c2009t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13250) c2009tl c2009tr
noncomputable def c2009S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2009t⟩
theorem c2009tl_closed : every (GhostNGram.checkLocal c2009M c2009S 1) c2009tl.values = true := by
  decide +kernel
theorem c2009tr_closed : every (GhostNGram.checkLocal c2009M c2009S 1) c2009tr.values = true := by
  decide +kernel
theorem c2009t_closed : every (GhostNGram.checkLocal c2009M c2009S 1) c2009t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13250) c2009tl c2009tr (by decide +kernel) c2009tl_closed c2009tr_closed
noncomputable def c2009 : VerifiedNonhalting4 := ⟨c2009M,
  GhostNGram.check_neverHalts c2009M c2009S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2009t_closed)⟩
noncomputable def c2010M : Machine 4 := unpackMachine4 16109479217
noncomputable def c2010tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c2cf08c0d03370cdf0c40f100c0c3030c70f1
noncomputable def c2010tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffc3fc03f30ffc3f33fbcfeff080fec3fb033
noncomputable def c2010t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4034) c2010tl c2010tr
noncomputable def c2010S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2010t⟩
theorem c2010tl_closed : every (GhostNGram.checkLocal c2010M c2010S 1) c2010tl.values = true := by
  decide +kernel
theorem c2010tr_closed : every (GhostNGram.checkLocal c2010M c2010S 1) c2010tr.values = true := by
  decide +kernel
theorem c2010t_closed : every (GhostNGram.checkLocal c2010M c2010S 1) c2010t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4034) c2010tl c2010tr (by decide +kernel) c2010tl_closed c2010tr_closed
noncomputable def c2010 : VerifiedNonhalting4 := ⟨c2010M,
  GhostNGram.check_neverHalts c2010M c2010S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2010t_closed)⟩
noncomputable def c2011M : Machine 4 := unpackMachine4 16115879217
noncomputable def c2011tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf370cd3334c0dcfc4ff103370f130c40f1cfc003030c03f03fc03f1
noncomputable def c2011tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33ffc3fc3ffc0ff03300fc0ff0ff80fec3fb3c23f343c23f0b3fe
noncomputable def c2011t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13261) c2011tl c2011tr
noncomputable def c2011S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c2011t⟩
theorem c2011tl_closed : every (GhostNGram.checkLocal c2011M c2011S 1) c2011tl.values = true := by
  decide +kernel
theorem c2011tr_closed : every (GhostNGram.checkLocal c2011M c2011S 1) c2011tr.values = true := by
  decide +kernel
theorem c2011t_closed : every (GhostNGram.checkLocal c2011M c2011S 1) c2011t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13261) c2011tl c2011tr (by decide +kernel) c2011tl_closed c2011tr_closed
noncomputable def c2011 : VerifiedNonhalting4 := ⟨c2011M,
  GhostNGram.check_neverHalts c2011M c2011S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2011t_closed)⟩
noncomputable def c2012M : Machine 4 := unpackMachine4 16119079217
noncomputable def c2012tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccd3f340cd3fc4c0dc3370f10fc4c3100c0c3003c73f1
noncomputable def c2012tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ffcffc0ff00ff03fc3fc3fecff80fecf08fc2c3fb033
noncomputable def c2012t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c2012tl c2012tr
noncomputable def c2012S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c2012t⟩
theorem c2012tl_closed : every (GhostNGram.checkLocal c2012M c2012S 1) c2012tl.values = true := by
  decide +kernel
theorem c2012tr_closed : every (GhostNGram.checkLocal c2012M c2012S 1) c2012tr.values = true := by
  decide +kernel
theorem c2012t_closed : every (GhostNGram.checkLocal c2012M c2012S 1) c2012t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c2012tl c2012tr (by decide +kernel) c2012tl_closed c2012tr_closed
noncomputable def c2012 : VerifiedNonhalting4 := ⟨c2012M,
  GhostNGram.check_neverHalts c2012M c2012S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2012t_closed)⟩
noncomputable def c2013M : Machine 4 := unpackMachine4 16122279217
noncomputable def c2013tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc334c0d03340f100c0c3030c70f1
noncomputable def c2013tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3fc03f03ff0fecf08fc203fb033
noncomputable def c2013t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c2013tl c2013tr
noncomputable def c2013S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2013t⟩
theorem c2013tl_closed : every (GhostNGram.checkLocal c2013M c2013S 1) c2013tl.values = true := by
  decide +kernel
theorem c2013tr_closed : every (GhostNGram.checkLocal c2013M c2013S 1) c2013tr.values = true := by
  decide +kernel
theorem c2013t_closed : every (GhostNGram.checkLocal c2013M c2013S 1) c2013t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c2013tl c2013tr (by decide +kernel) c2013tl_closed c2013tr_closed
noncomputable def c2013 : VerifiedNonhalting4 := ⟨c2013M,
  GhostNGram.check_neverHalts c2013M c2013S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2013t_closed)⟩
noncomputable def c2014M : Machine 4 := unpackMachine4 16147879217
noncomputable def c2014tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3c4f3103c4f3000c0330ccc0c31
noncomputable def c2014tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf08ccd3f340cd3fc4c0d3c370cd
noncomputable def c2014tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3313) c2014tll c2014tlr
noncomputable def c2014trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3cf033cccc3ce3f080cec33b3ce
noncomputable def c2014trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfff0ff0fff33f00ff03f0cfc0ff
noncomputable def c2014tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13299) c2014trl c2014trr
noncomputable def c2014t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13250) c2014tl c2014tr
noncomputable def c2014S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c2014t⟩
theorem c2014tll_closed : every (GhostNGram.checkLocal c2014M c2014S 1) c2014tll.values = true := by
  decide +kernel
theorem c2014tlr_closed : every (GhostNGram.checkLocal c2014M c2014S 1) c2014tlr.values = true := by
  decide +kernel
theorem c2014tl_closed : every (GhostNGram.checkLocal c2014M c2014S 1) c2014tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3313) c2014tll c2014tlr (by decide +kernel) c2014tll_closed c2014tlr_closed
theorem c2014trl_closed : every (GhostNGram.checkLocal c2014M c2014S 1) c2014trl.values = true := by
  decide +kernel
theorem c2014trr_closed : every (GhostNGram.checkLocal c2014M c2014S 1) c2014trr.values = true := by
  decide +kernel
theorem c2014tr_closed : every (GhostNGram.checkLocal c2014M c2014S 1) c2014tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13299) c2014trl c2014trr (by decide +kernel) c2014trl_closed c2014trr_closed
theorem c2014t_closed : every (GhostNGram.checkLocal c2014M c2014S 1) c2014t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13250) c2014tl c2014tr (by decide +kernel) c2014tl_closed c2014tr_closed
noncomputable def c2014 : VerifiedNonhalting4 := ⟨c2014M,
  GhostNGram.check_neverHalts c2014M c2014S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2014t_closed)⟩
noncomputable def c2015M : Machine 4 := unpackMachine4 16179879217
noncomputable def c2015tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf373cd30373f13fc4ccdc3c4c3103c73f000c03f03fc03f1
noncomputable def c2015tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ffcffc0ffc0cf03fc3ff0fe0ff8fc20f0b3c203fb3fe
noncomputable def c2015t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c2015tl c2015tr
noncomputable def c2015S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c2015t⟩
theorem c2015tl_closed : every (GhostNGram.checkLocal c2015M c2015S 1) c2015tl.values = true := by
  decide +kernel
theorem c2015tr_closed : every (GhostNGram.checkLocal c2015M c2015S 1) c2015tr.values = true := by
  decide +kernel
theorem c2015t_closed : every (GhostNGram.checkLocal c2015M c2015S 1) c2015t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c2015tl c2015tr (by decide +kernel) c2015tl_closed c2015tr_closed
noncomputable def c2015 : VerifiedNonhalting4 := ⟨c2015M,
  GhostNGram.check_neverHalts c2015M c2015S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2015t_closed)⟩
noncomputable def c2016M : Machine 4 := unpackMachine4 16192679217
noncomputable def c2016t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffc3ff3c23f0b0333034c0200c00f1c3c43c2
noncomputable def c2016S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2016t⟩
theorem c2016t_closed : every (GhostNGram.checkLocal c2016M c2016S 1) c2016t.values = true := by
  decide +kernel
noncomputable def c2016 : VerifiedNonhalting4 := ⟨c2016M,
  GhostNGram.check_neverHalts c2016M c2016S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2016t_closed)⟩
noncomputable def c2017M : Machine 4 := unpackMachine4 16256679217
noncomputable def c2017t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffc3fcc33ff0b033f0cc3c2cf0b0f100c00f13034fc2
noncomputable def c2017S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2017t⟩
theorem c2017t_closed : every (GhostNGram.checkLocal c2017M c2017S 1) c2017t.values = true := by
  decide +kernel
noncomputable def c2017 : VerifiedNonhalting4 := ⟨c2017M,
  GhostNGram.check_neverHalts c2017M c2017S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2017t_closed)⟩
noncomputable def c2018M : Machine 4 := unpackMachine4 16384679217
noncomputable def c2018t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc3c2c0ccc0d00c0cf003c43cd
noncomputable def c2018S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2018t⟩
theorem c2018t_closed : every (GhostNGram.checkLocal c2018M c2018S 1) c2018t.values = true := by
  decide +kernel
noncomputable def c2018 : VerifiedNonhalting4 := ⟨c2018M,
  GhostNGram.check_neverHalts c2018M c2018S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2018t_closed)⟩
noncomputable def c2019M : Machine 4 := unpackMachine4 16467879217
noncomputable def c2019tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3c4f3103c4f3000c0330ccc0c31
noncomputable def c2019tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf08ccd3f340cd3fc4c0d3c370cd
noncomputable def c2019tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3313) c2019tll c2019tlr
noncomputable def c2019trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3cf033cccc3ce3f080cec33b3ce
noncomputable def c2019trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfff0ff0fff33f00ff03f0cfc0ff
noncomputable def c2019tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13299) c2019trl c2019trr
noncomputable def c2019t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13250) c2019tl c2019tr
noncomputable def c2019S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c2019t⟩
theorem c2019tll_closed : every (GhostNGram.checkLocal c2019M c2019S 1) c2019tll.values = true := by
  decide +kernel
theorem c2019tlr_closed : every (GhostNGram.checkLocal c2019M c2019S 1) c2019tlr.values = true := by
  decide +kernel
theorem c2019tl_closed : every (GhostNGram.checkLocal c2019M c2019S 1) c2019tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3313) c2019tll c2019tlr (by decide +kernel) c2019tll_closed c2019tlr_closed
theorem c2019trl_closed : every (GhostNGram.checkLocal c2019M c2019S 1) c2019trl.values = true := by
  decide +kernel
theorem c2019trr_closed : every (GhostNGram.checkLocal c2019M c2019S 1) c2019trr.values = true := by
  decide +kernel
theorem c2019tr_closed : every (GhostNGram.checkLocal c2019M c2019S 1) c2019tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13299) c2019trl c2019trr (by decide +kernel) c2019trl_closed c2019trr_closed
theorem c2019t_closed : every (GhostNGram.checkLocal c2019M c2019S 1) c2019t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13250) c2019tl c2019tr (by decide +kernel) c2019tl_closed c2019tr_closed
noncomputable def c2019 : VerifiedNonhalting4 := ⟨c2019M,
  GhostNGram.check_neverHalts c2019M c2019S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2019t_closed)⟩
noncomputable def c2020M : Machine 4 := unpackMachine4 16499879217
noncomputable def c2020tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33343cd3fc43f1cfc4c0dc3c4c3103c73f000c03f03fc0cf1
noncomputable def c2020tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfff3ff03ff033c0ff0ff0ff80fec3fb3c23f343c23f0b3fe
noncomputable def c2020t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13261) c2020tl c2020tr
noncomputable def c2020S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c2020t⟩
theorem c2020tl_closed : every (GhostNGram.checkLocal c2020M c2020S 1) c2020tl.values = true := by
  decide +kernel
theorem c2020tr_closed : every (GhostNGram.checkLocal c2020M c2020S 1) c2020tr.values = true := by
  decide +kernel
theorem c2020t_closed : every (GhostNGram.checkLocal c2020M c2020S 1) c2020t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13261) c2020tl c2020tr (by decide +kernel) c2020tl_closed c2020tr_closed
noncomputable def c2020 : VerifiedNonhalting4 := ⟨c2020M,
  GhostNGram.check_neverHalts c2020M c2020S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2020t_closed)⟩
noncomputable def c2021M : Machine 4 := unpackMachine4 16531879217
noncomputable def c2021tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf13cc40f1c3c4f3000c0330ccc0c31
noncomputable def c2021tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf08fcd330b0cd3034f0d0334ccd
noncomputable def c2021tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c2021tll c2021tlr
noncomputable def c2021trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3cf033cccc3ce3f080cec33b3ce
noncomputable def c2021trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfff0ff0fff33f00ff03f0cfc0ff
noncomputable def c2021tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13299) c2021trl c2021trr
noncomputable def c2021t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13250) c2021tl c2021tr
noncomputable def c2021S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c2021t⟩
theorem c2021tll_closed : every (GhostNGram.checkLocal c2021M c2021S 1) c2021tll.values = true := by
  decide +kernel
theorem c2021tlr_closed : every (GhostNGram.checkLocal c2021M c2021S 1) c2021tlr.values = true := by
  decide +kernel
theorem c2021tl_closed : every (GhostNGram.checkLocal c2021M c2021S 1) c2021tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c2021tll c2021tlr (by decide +kernel) c2021tll_closed c2021tlr_closed
theorem c2021trl_closed : every (GhostNGram.checkLocal c2021M c2021S 1) c2021trl.values = true := by
  decide +kernel
theorem c2021trr_closed : every (GhostNGram.checkLocal c2021M c2021S 1) c2021trr.values = true := by
  decide +kernel
theorem c2021tr_closed : every (GhostNGram.checkLocal c2021M c2021S 1) c2021tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13299) c2021trl c2021trr (by decide +kernel) c2021trl_closed c2021trr_closed
theorem c2021t_closed : every (GhostNGram.checkLocal c2021M c2021S 1) c2021t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13250) c2021tl c2021tr (by decide +kernel) c2021tl_closed c2021tr_closed
noncomputable def c2021 : VerifiedNonhalting4 := ⟨c2021M,
  GhostNGram.check_neverHalts c2021M c2021S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2021t_closed)⟩
noncomputable def c2022M : Machine 4 := unpackMachine4 16563879217
noncomputable def c2022tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf373cd30373f13fc4ccdc3c4c3103c73f000c03f03fc03f1
noncomputable def c2022tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfff3ff03ff033c0ff0ff0ff80fec3fb3c233083c23f0b3fe
noncomputable def c2022t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c2022tl c2022tr
noncomputable def c2022S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c2022t⟩
theorem c2022tl_closed : every (GhostNGram.checkLocal c2022M c2022S 1) c2022tl.values = true := by
  decide +kernel
theorem c2022tr_closed : every (GhostNGram.checkLocal c2022M c2022S 1) c2022tr.values = true := by
  decide +kernel
theorem c2022t_closed : every (GhostNGram.checkLocal c2022M c2022S 1) c2022t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c2022tl c2022tr (by decide +kernel) c2022tl_closed c2022tr_closed
noncomputable def c2022 : VerifiedNonhalting4 := ⟨c2022M,
  GhostNGram.check_neverHalts c2022M c2022S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2022t_closed)⟩
noncomputable def c2023M : Machine 4 := unpackMachine4 16595879217
noncomputable def c2023tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf13cc40f1c3c4f3000c0330ccc0c31
noncomputable def c2023tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf08fcd0f0b0cd3034f0d0334ccd
noncomputable def c2023tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c2023tll c2023tlr
noncomputable def c2023trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f3cccf0f333cf3ce033b0ce0f3b033
noncomputable def c2023trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfff0ff0fff33f00ff03f0cfc0ff
noncomputable def c2023tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4083) c2023trl c2023trr
noncomputable def c2023t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4034) c2023tl c2023tr
noncomputable def c2023S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c2023t⟩
theorem c2023tll_closed : every (GhostNGram.checkLocal c2023M c2023S 1) c2023tll.values = true := by
  decide +kernel
theorem c2023tlr_closed : every (GhostNGram.checkLocal c2023M c2023S 1) c2023tlr.values = true := by
  decide +kernel
theorem c2023tl_closed : every (GhostNGram.checkLocal c2023M c2023S 1) c2023tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c2023tll c2023tlr (by decide +kernel) c2023tll_closed c2023tlr_closed
theorem c2023trl_closed : every (GhostNGram.checkLocal c2023M c2023S 1) c2023trl.values = true := by
  decide +kernel
theorem c2023trr_closed : every (GhostNGram.checkLocal c2023M c2023S 1) c2023trr.values = true := by
  decide +kernel
theorem c2023tr_closed : every (GhostNGram.checkLocal c2023M c2023S 1) c2023tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4083) c2023trl c2023trr (by decide +kernel) c2023trl_closed c2023trr_closed
theorem c2023t_closed : every (GhostNGram.checkLocal c2023M c2023S 1) c2023t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4034) c2023tl c2023tr (by decide +kernel) c2023tl_closed c2023tr_closed
noncomputable def c2023 : VerifiedNonhalting4 := ⟨c2023M,
  GhostNGram.check_neverHalts c2023M c2023S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2023t_closed)⟩
noncomputable def c2024M : Machine 4 := unpackMachine4 16627879217
noncomputable def c2024tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf373cd30373f13fc4ccdc3c4c3103c73f000c03f03fc03f1
noncomputable def c2024tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfff3ff03fccf3c0ff0ffcffb0fe0ff8fc20f0b3c203fb033
noncomputable def c2024t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c2024tl c2024tr
noncomputable def c2024S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c2024t⟩
theorem c2024tl_closed : every (GhostNGram.checkLocal c2024M c2024S 1) c2024tl.values = true := by
  decide +kernel
theorem c2024tr_closed : every (GhostNGram.checkLocal c2024M c2024S 1) c2024tr.values = true := by
  decide +kernel
theorem c2024t_closed : every (GhostNGram.checkLocal c2024M c2024S 1) c2024t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c2024tl c2024tr (by decide +kernel) c2024tl_closed c2024tr_closed
noncomputable def c2024 : VerifiedNonhalting4 := ⟨c2024M,
  GhostNGram.check_neverHalts c2024M c2024S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2024t_closed)⟩
noncomputable def c2025M : Machine 4 := unpackMachine4 15360695237
noncomputable def c2025t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 6 0xf080ff03c40300030c0d
noncomputable def c2025S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2025t⟩
theorem c2025t_closed : every (GhostNGram.checkLocal c2025M c2025S 1) c2025t.values = true := by
  decide +kernel
noncomputable def c2025 : VerifiedNonhalting4 := ⟨c2025M,
  GhostNGram.check_neverHalts c2025M c2025S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2025t_closed)⟩
noncomputable def c2026M : Machine 4 := unpackMachine4 15424695277
noncomputable def c2026t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc3c2000cc0d00c000c03c4002
noncomputable def c2026S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2026t⟩
theorem c2026t_closed : every (GhostNGram.checkLocal c2026M c2026S 1) c2026t.values = true := by
  decide +kernel
noncomputable def c2026 : VerifiedNonhalting4 := ⟨c2026M,
  GhostNGram.check_neverHalts c2026M c2026S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2026t_closed)⟩
noncomputable def c2027M : Machine 4 := unpackMachine4 15552695277
noncomputable def c2027t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc3c2000cc0d00c000c03c4002
noncomputable def c2027S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2027t⟩
theorem c2027t_closed : every (GhostNGram.checkLocal c2027M c2027S 1) c2027t.values = true := by
  decide +kernel
noncomputable def c2027 : VerifiedNonhalting4 := ⟨c2027M,
  GhostNGram.check_neverHalts c2027M c2027S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2027t_closed)⟩
noncomputable def c2028M : Machine 4 := unpackMachine4 15616695277
noncomputable def c2028t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc3c2000cc0d00c000c03c4002
noncomputable def c2028S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2028t⟩
theorem c2028t_closed : every (GhostNGram.checkLocal c2028M c2028S 1) c2028t.values = true := by
  decide +kernel
noncomputable def c2028 : VerifiedNonhalting4 := ⟨c2028M,
  GhostNGram.check_neverHalts c2028M c2028S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2028t_closed)⟩
noncomputable def c2029M : Machine 4 := unpackMachine4 15744695277
noncomputable def c2029t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc3c2000cc0d00c000c03c4002
noncomputable def c2029S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2029t⟩
theorem c2029t_closed : every (GhostNGram.checkLocal c2029M c2029S 1) c2029t.values = true := by
  decide +kernel
noncomputable def c2029 : VerifiedNonhalting4 := ⟨c2029M,
  GhostNGram.check_neverHalts c2029M c2029S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2029t_closed)⟩
noncomputable def c2030M : Machine 4 := unpackMachine4 15872695277
noncomputable def c2030t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc3c2000cc0d00c000c03c4002
noncomputable def c2030S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2030t⟩
theorem c2030t_closed : every (GhostNGram.checkLocal c2030M c2030S 1) c2030t.values = true := by
  decide +kernel
noncomputable def c2030 : VerifiedNonhalting4 := ⟨c2030M,
  GhostNGram.check_neverHalts c2030M c2030S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2030t_closed)⟩
noncomputable def c2031M : Machine 4 := unpackMachine4 15936695277
noncomputable def c2031t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc3c2000cc0d00c000c03c4002
noncomputable def c2031S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2031t⟩
theorem c2031t_closed : every (GhostNGram.checkLocal c2031M c2031S 1) c2031t.values = true := by
  decide +kernel
noncomputable def c2031 : VerifiedNonhalting4 := ⟨c2031M,
  GhostNGram.check_neverHalts c2031M c2031S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2031t_closed)⟩
noncomputable def c2032M : Machine 4 := unpackMachine4 16192695277
noncomputable def c2032t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30ffc0cc0ff3f083c2cf08033000b0f1303700c00c000c03c4c02
noncomputable def c2032S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2032t⟩
theorem c2032t_closed : every (GhostNGram.checkLocal c2032M c2032S 1) c2032t.values = true := by
  decide +kernel
noncomputable def c2032 : VerifiedNonhalting4 := ⟨c2032M,
  GhostNGram.check_neverHalts c2032M c2032S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2032t_closed)⟩
noncomputable def c2033M : Machine 4 := unpackMachine4 16256695277
noncomputable def c2033t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fc03330cfc33303400200c000c03c43c2
noncomputable def c2033S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2033t⟩
theorem c2033t_closed : every (GhostNGram.checkLocal c2033M c2033S 1) c2033t.values = true := by
  decide +kernel
noncomputable def c2033 : VerifiedNonhalting4 := ⟨c2033M,
  GhostNGram.check_neverHalts c2033M c2033S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2033t_closed)⟩
noncomputable def c2034M : Machine 4 := unpackMachine4 16448695277
noncomputable def c2034t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc3c200ccc0d00c000c03c4002
noncomputable def c2034S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2034t⟩
theorem c2034t_closed : every (GhostNGram.checkLocal c2034M c2034S 1) c2034t.values = true := by
  decide +kernel
noncomputable def c2034 : VerifiedNonhalting4 := ⟨c2034M,
  GhostNGram.check_neverHalts c2034M c2034S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2034t_closed)⟩
noncomputable def c2035M : Machine 4 := unpackMachine4 16576695277
noncomputable def c2035t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xff3003fc0033003cc03f30c0340002000c0000c003c403c2
noncomputable def c2035S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 1 3 2 0x0), c2035t⟩
theorem c2035t_closed : every (GhostNGram.checkLocal c2035M c2035S 2) c2035t.values = true := by
  decide +kernel
noncomputable def c2035 : VerifiedNonhalting4 := ⟨c2035M,
  GhostNGram.check_neverHalts c2035M c2035S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2035t_closed)⟩
noncomputable def c2036M : Machine 4 := unpackMachine4 15424695297
noncomputable def c2036t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xff0f0800303c40300030c0d
noncomputable def c2036S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2036t⟩
theorem c2036t_closed : every (GhostNGram.checkLocal c2036M c2036S 1) c2036t.values = true := by
  decide +kernel
noncomputable def c2036 : VerifiedNonhalting4 := ⟨c2036M,
  GhostNGram.check_neverHalts c2036M c2036S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2036t_closed)⟩
noncomputable def c2037M : Machine 4 := unpackMachine4 15552695297
noncomputable def c2037t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc3c2000cc0d00c000c03c4002
noncomputable def c2037S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2037t⟩
theorem c2037t_closed : every (GhostNGram.checkLocal c2037M c2037S 1) c2037t.values = true := by
  decide +kernel
noncomputable def c2037 : VerifiedNonhalting4 := ⟨c2037M,
  GhostNGram.check_neverHalts c2037M c2037S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2037t_closed)⟩
noncomputable def c2038M : Machine 4 := unpackMachine4 15616695297
noncomputable def c2038t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xff0f0800303c40300030c0d
noncomputable def c2038S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2038t⟩
theorem c2038t_closed : every (GhostNGram.checkLocal c2038M c2038S 1) c2038t.values = true := by
  decide +kernel
noncomputable def c2038 : VerifiedNonhalting4 := ⟨c2038M,
  GhostNGram.check_neverHalts c2038M c2038S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2038t_closed)⟩
noncomputable def c2039M : Machine 4 := unpackMachine4 15744695297
noncomputable def c2039t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xff0f0800303c40300030c0d
noncomputable def c2039S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2039t⟩
theorem c2039t_closed : every (GhostNGram.checkLocal c2039M c2039S 1) c2039t.values = true := by
  decide +kernel
noncomputable def c2039 : VerifiedNonhalting4 := ⟨c2039M,
  GhostNGram.check_neverHalts c2039M c2039S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2039t_closed)⟩
noncomputable def c2040M : Machine 4 := unpackMachine4 15872695297
noncomputable def c2040t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc3c2000cc0d00c000c03c4002
noncomputable def c2040S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2040t⟩
theorem c2040t_closed : every (GhostNGram.checkLocal c2040M c2040S 1) c2040t.values = true := by
  decide +kernel
noncomputable def c2040 : VerifiedNonhalting4 := ⟨c2040M,
  GhostNGram.check_neverHalts c2040M c2040S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2040t_closed)⟩
noncomputable def c2041M : Machine 4 := unpackMachine4 15936695297
noncomputable def c2041t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xff0f0800303c40300030c0d
noncomputable def c2041S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2041t⟩
theorem c2041t_closed : every (GhostNGram.checkLocal c2041M c2041S 1) c2041t.values = true := by
  decide +kernel
noncomputable def c2041 : VerifiedNonhalting4 := ⟨c2041M,
  GhostNGram.check_neverHalts c2041M c2041S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2041t_closed)⟩
noncomputable def c2042M : Machine 4 := unpackMachine4 16064695297
noncomputable def c2042tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c40cf10ffc0000c0303030f00f3c00330000c0303003cc033f0
noncomputable def c2042tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xff033fc003300ccc0f3300f340fcd0cc343f0d0033403c2
noncomputable def c2042t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12301) c2042tl c2042tr
noncomputable def c2042S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 1 3 2 0x0), c2042t⟩
theorem c2042tl_closed : every (GhostNGram.checkLocal c2042M c2042S 2) c2042tl.values = true := by
  decide +kernel
theorem c2042tr_closed : every (GhostNGram.checkLocal c2042M c2042S 2) c2042tr.values = true := by
  decide +kernel
theorem c2042t_closed : every (GhostNGram.checkLocal c2042M c2042S 2) c2042t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12301) c2042tl c2042tr (by decide +kernel) c2042tl_closed c2042tr_closed
noncomputable def c2042 : VerifiedNonhalting4 := ⟨c2042M,
  GhostNGram.check_neverHalts c2042M c2042S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2042t_closed)⟩
noncomputable def c2043M : Machine 4 := unpackMachine4 16192695297
noncomputable def c2043t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ff0ff00cf3c23f0b033300b0f1303700c00c000c03c43c2
noncomputable def c2043S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2043t⟩
theorem c2043t_closed : every (GhostNGram.checkLocal c2043M c2043S 1) c2043t.values = true := by
  decide +kernel
noncomputable def c2043 : VerifiedNonhalting4 := ⟨c2043M,
  GhostNGram.check_neverHalts c2043M c2043S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2043t_closed)⟩
noncomputable def c2044M : Machine 4 := unpackMachine4 16256695297
noncomputable def c2044t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff00ccc33f0ccc0d00c000c03c43c2
noncomputable def c2044S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2044t⟩
theorem c2044t_closed : every (GhostNGram.checkLocal c2044M c2044S 1) c2044t.values = true := by
  decide +kernel
noncomputable def c2044 : VerifiedNonhalting4 := ⟨c2044M,
  GhostNGram.check_neverHalts c2044M c2044S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2044t_closed)⟩
noncomputable def c2045M : Machine 4 := unpackMachine4 16384695297
noncomputable def c2045t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffc3f303fc0333f343c203ccc0d03c43f1003003003c03f00c30ccd
noncomputable def c2045S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c2045t⟩
theorem c2045t_closed : every (GhostNGram.checkLocal c2045M c2045S 1) c2045t.values = true := by
  decide +kernel
noncomputable def c2045 : VerifiedNonhalting4 := ⟨c2045M,
  GhostNGram.check_neverHalts c2045M c2045S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2045t_closed)⟩
noncomputable def c2046M : Machine 4 := unpackMachine4 16448695297
noncomputable def c2046t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xff0f0803303c40300030c0d
noncomputable def c2046S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2046t⟩
theorem c2046t_closed : every (GhostNGram.checkLocal c2046M c2046S 1) c2046t.values = true := by
  decide +kernel
noncomputable def c2046 : VerifiedNonhalting4 := ⟨c2046M,
  GhostNGram.check_neverHalts c2046M c2046S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2046t_closed)⟩
noncomputable def c2047M : Machine 4 := unpackMachine4 16576695297
noncomputable def c2047t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xff0ffc0f30f080330fccc0d333430c00c000c03c4fcd
noncomputable def c2047S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c2047t⟩
theorem c2047t_closed : every (GhostNGram.checkLocal c2047M c2047S 1) c2047t.values = true := by
  decide +kernel
noncomputable def c2047 : VerifiedNonhalting4 := ⟨c2047M,
  GhostNGram.check_neverHalts c2047M c2047S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2047t_closed)⟩
noncomputable def c2048M : Machine 4 := unpackMachine4 15360695337
noncomputable def c2048t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 6 0xf080ff03c40300030c0d
noncomputable def c2048S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2048t⟩
theorem c2048t_closed : every (GhostNGram.checkLocal c2048M c2048S 1) c2048t.values = true := by
  decide +kernel
noncomputable def c2048 : VerifiedNonhalting4 := ⟨c2048M,
  GhostNGram.check_neverHalts c2048M c2048S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2048t_closed)⟩
noncomputable def c2049M : Machine 4 := unpackMachine4 15424695377
noncomputable def c2049t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc3c2000cc0d00c000c03c4002
noncomputable def c2049S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2049t⟩
theorem c2049t_closed : every (GhostNGram.checkLocal c2049M c2049S 1) c2049t.values = true := by
  decide +kernel
noncomputable def c2049 : VerifiedNonhalting4 := ⟨c2049M,
  GhostNGram.check_neverHalts c2049M c2049S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2049t_closed)⟩
noncomputable def c2050M : Machine 4 := unpackMachine4 15552695377
noncomputable def c2050t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc3c2000cc0d00c000c03c4002
noncomputable def c2050S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2050t⟩
theorem c2050t_closed : every (GhostNGram.checkLocal c2050M c2050S 1) c2050t.values = true := by
  decide +kernel
noncomputable def c2050 : VerifiedNonhalting4 := ⟨c2050M,
  GhostNGram.check_neverHalts c2050M c2050S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2050t_closed)⟩
noncomputable def c2051M : Machine 4 := unpackMachine4 15616695377
noncomputable def c2051t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc3c2000cc0d00c000c03c4002
noncomputable def c2051S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2051t⟩
theorem c2051t_closed : every (GhostNGram.checkLocal c2051M c2051S 1) c2051t.values = true := by
  decide +kernel
noncomputable def c2051 : VerifiedNonhalting4 := ⟨c2051M,
  GhostNGram.check_neverHalts c2051M c2051S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2051t_closed)⟩
noncomputable def c2052M : Machine 4 := unpackMachine4 15744695377
noncomputable def c2052t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc3c2000cc0d00c000c03c4002
noncomputable def c2052S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2052t⟩
theorem c2052t_closed : every (GhostNGram.checkLocal c2052M c2052S 1) c2052t.values = true := by
  decide +kernel
noncomputable def c2052 : VerifiedNonhalting4 := ⟨c2052M,
  GhostNGram.check_neverHalts c2052M c2052S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2052t_closed)⟩
noncomputable def c2053M : Machine 4 := unpackMachine4 15872695377
noncomputable def c2053t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc3c2000cc0d00c000c03c4002
noncomputable def c2053S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2053t⟩
theorem c2053t_closed : every (GhostNGram.checkLocal c2053M c2053S 1) c2053t.values = true := by
  decide +kernel
noncomputable def c2053 : VerifiedNonhalting4 := ⟨c2053M,
  GhostNGram.check_neverHalts c2053M c2053S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2053t_closed)⟩
noncomputable def c2054M : Machine 4 := unpackMachine4 15936695377
noncomputable def c2054t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc3c2000cc0d00c000c03c4002
noncomputable def c2054S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2054t⟩
theorem c2054t_closed : every (GhostNGram.checkLocal c2054M c2054S 1) c2054t.values = true := by
  decide +kernel
noncomputable def c2054 : VerifiedNonhalting4 := ⟨c2054M,
  GhostNGram.check_neverHalts c2054M c2054S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2054t_closed)⟩
noncomputable def c2055M : Machine 4 := unpackMachine4 16064695377
noncomputable def c2055tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303400c0c300f13cc0cf000c0c300cc0ff0
noncomputable def c2055tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffc0330ccc0ff3f340020334ccd0f343c2
noncomputable def c2055t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3853) c2055tl c2055tr
noncomputable def c2055S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c2055t⟩
theorem c2055tl_closed : every (GhostNGram.checkLocal c2055M c2055S 1) c2055tl.values = true := by
  decide +kernel
theorem c2055tr_closed : every (GhostNGram.checkLocal c2055M c2055S 1) c2055tr.values = true := by
  decide +kernel
theorem c2055t_closed : every (GhostNGram.checkLocal c2055M c2055S 1) c2055t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3853) c2055tl c2055tr (by decide +kernel) c2055tl_closed c2055tr_closed
noncomputable def c2055 : VerifiedNonhalting4 := ⟨c2055M,
  GhostNGram.check_neverHalts c2055M c2055S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2055t_closed)⟩
noncomputable def c2056M : Machine 4 := unpackMachine4 16192695377
noncomputable def c2056t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3ff03303fcfc20f0b3c200cf002303400203c4030003300cc3c4c02
noncomputable def c2056S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2056t⟩
theorem c2056t_closed : every (GhostNGram.checkLocal c2056M c2056S 1) c2056t.values = true := by
  decide +kernel
noncomputable def c2056 : VerifiedNonhalting4 := ⟨c2056M,
  GhostNGram.check_neverHalts c2056M c2056S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2056t_closed)⟩
noncomputable def c2057M : Machine 4 := unpackMachine4 16256695377
noncomputable def c2057t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fc03330cfc33303400200c000c03c43c2
noncomputable def c2057S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2057t⟩
theorem c2057t_closed : every (GhostNGram.checkLocal c2057M c2057S 1) c2057t.values = true := by
  decide +kernel
noncomputable def c2057 : VerifiedNonhalting4 := ⟨c2057M,
  GhostNGram.check_neverHalts c2057M c2057S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2057t_closed)⟩
noncomputable def c2058M : Machine 4 := unpackMachine4 16384695377
noncomputable def c2058t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffc33303fc3c23f3400200ccf0d0fc4c0d0c3003003c000c03c4ccd
noncomputable def c2058S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c2058t⟩
theorem c2058t_closed : every (GhostNGram.checkLocal c2058M c2058S 1) c2058t.values = true := by
  decide +kernel
noncomputable def c2058 : VerifiedNonhalting4 := ⟨c2058M,
  GhostNGram.check_neverHalts c2058M c2058S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2058t_closed)⟩
noncomputable def c2059M : Machine 4 := unpackMachine4 16448695377
noncomputable def c2059t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc3c200ccc0d00c000c03c4002
noncomputable def c2059S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2059t⟩
theorem c2059t_closed : every (GhostNGram.checkLocal c2059M c2059S 1) c2059t.values = true := by
  decide +kernel
noncomputable def c2059 : VerifiedNonhalting4 := ⟨c2059M,
  GhostNGram.check_neverHalts c2059M c2059S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2059t_closed)⟩
noncomputable def c2060M : Machine 4 := unpackMachine4 16576695377
noncomputable def c2060t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffc3f303fc3330f0803303ccfcd3c34ccd03c4030003030c3034002
noncomputable def c2060S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c2060t⟩
theorem c2060t_closed : every (GhostNGram.checkLocal c2060M c2060S 1) c2060t.values = true := by
  decide +kernel
noncomputable def c2060 : VerifiedNonhalting4 := ⟨c2060M,
  GhostNGram.check_neverHalts c2060M c2060S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2060t_closed)⟩
noncomputable def c2061M : Machine 4 := unpackMachine4 15424695397
noncomputable def c2061t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xff0f0800303c40300030c0d
noncomputable def c2061S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2061t⟩
theorem c2061t_closed : every (GhostNGram.checkLocal c2061M c2061S 1) c2061t.values = true := by
  decide +kernel
noncomputable def c2061 : VerifiedNonhalting4 := ⟨c2061M,
  GhostNGram.check_neverHalts c2061M c2061S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2061t_closed)⟩
noncomputable def c2062M : Machine 4 := unpackMachine4 15552695397
noncomputable def c2062t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc3c2000cc0d00c000c03c4002
noncomputable def c2062S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2062t⟩
theorem c2062t_closed : every (GhostNGram.checkLocal c2062M c2062S 1) c2062t.values = true := by
  decide +kernel
noncomputable def c2062 : VerifiedNonhalting4 := ⟨c2062M,
  GhostNGram.check_neverHalts c2062M c2062S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2062t_closed)⟩
noncomputable def c2063M : Machine 4 := unpackMachine4 15616695397
noncomputable def c2063t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xff0f0800303c40300030c0d
noncomputable def c2063S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2063t⟩
theorem c2063t_closed : every (GhostNGram.checkLocal c2063M c2063S 1) c2063t.values = true := by
  decide +kernel
noncomputable def c2063 : VerifiedNonhalting4 := ⟨c2063M,
  GhostNGram.check_neverHalts c2063M c2063S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2063t_closed)⟩
noncomputable def c2064M : Machine 4 := unpackMachine4 15744695397
noncomputable def c2064t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xff0f0800303c40300030c0d
noncomputable def c2064S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2064t⟩
theorem c2064t_closed : every (GhostNGram.checkLocal c2064M c2064S 1) c2064t.values = true := by
  decide +kernel
noncomputable def c2064 : VerifiedNonhalting4 := ⟨c2064M,
  GhostNGram.check_neverHalts c2064M c2064S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2064t_closed)⟩
noncomputable def c2065M : Machine 4 := unpackMachine4 15872695397
noncomputable def c2065t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc3c2000cc0d00c000c03c4002
noncomputable def c2065S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2065t⟩
theorem c2065t_closed : every (GhostNGram.checkLocal c2065M c2065S 1) c2065t.values = true := by
  decide +kernel
noncomputable def c2065 : VerifiedNonhalting4 := ⟨c2065M,
  GhostNGram.check_neverHalts c2065M c2065S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2065t_closed)⟩
noncomputable def c2066M : Machine 4 := unpackMachine4 15936695397
noncomputable def c2066t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xff0f0800303c40300030c0d
noncomputable def c2066S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2066t⟩
theorem c2066t_closed : every (GhostNGram.checkLocal c2066M c2066S 1) c2066t.values = true := by
  decide +kernel
noncomputable def c2066 : VerifiedNonhalting4 := ⟨c2066M,
  GhostNGram.check_neverHalts c2066M c2066S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2066t_closed)⟩
noncomputable def c2067M : Machine 4 := unpackMachine4 16064695397
noncomputable def c2067t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc0ff3c340cd0f0800c03c433000c0c303cc0c0d
noncomputable def c2067S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c2067t⟩
theorem c2067t_closed : every (GhostNGram.checkLocal c2067M c2067S 1) c2067t.values = true := by
  decide +kernel
noncomputable def c2067 : VerifiedNonhalting4 := ⟨c2067M,
  GhostNGram.check_neverHalts c2067M c2067S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2067t_closed)⟩
noncomputable def c2068M : Machine 4 := unpackMachine4 16192695397
noncomputable def c2068tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c23034c02f0080f100c000cc0330f1
noncomputable def c2068tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3ffc3303ff0333f0bfc200ccc33
noncomputable def c2068t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13250) c2068tl c2068tr
noncomputable def c2068S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2068t⟩
theorem c2068tl_closed : every (GhostNGram.checkLocal c2068M c2068S 1) c2068tl.values = true := by
  decide +kernel
theorem c2068tr_closed : every (GhostNGram.checkLocal c2068M c2068S 1) c2068tr.values = true := by
  decide +kernel
theorem c2068t_closed : every (GhostNGram.checkLocal c2068M c2068S 1) c2068t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13250) c2068tl c2068tr (by decide +kernel) c2068tl_closed c2068tr_closed
noncomputable def c2068 : VerifiedNonhalting4 := ⟨c2068M,
  GhostNGram.check_neverHalts c2068M c2068S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2068t_closed)⟩
noncomputable def c2069M : Machine 4 := unpackMachine4 16256695397
noncomputable def c2069t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff00ccc33f0ccc0d00c000c03c43c2
noncomputable def c2069S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2069t⟩
theorem c2069t_closed : every (GhostNGram.checkLocal c2069M c2069S 1) c2069t.values = true := by
  decide +kernel
noncomputable def c2069 : VerifiedNonhalting4 := ⟨c2069M,
  GhostNGram.check_neverHalts c2069M c2069S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2069t_closed)⟩
noncomputable def c2070M : Machine 4 := unpackMachine4 16384695397
noncomputable def c2070t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fc3ff0f08ccd3f3403330340f10fc400c00c00f00c30f0d
noncomputable def c2070S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c2070t⟩
theorem c2070t_closed : every (GhostNGram.checkLocal c2070M c2070S 1) c2070t.values = true := by
  decide +kernel
noncomputable def c2070 : VerifiedNonhalting4 := ⟨c2070M,
  GhostNGram.check_neverHalts c2070M c2070S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2070t_closed)⟩
noncomputable def c2071M : Machine 4 := unpackMachine4 16448695397
noncomputable def c2071t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xff0f0803303c40300030c0d
noncomputable def c2071S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2071t⟩
theorem c2071t_closed : every (GhostNGram.checkLocal c2071M c2071S 1) c2071t.values = true := by
  decide +kernel
noncomputable def c2071 : VerifiedNonhalting4 := ⟨c2071M,
  GhostNGram.check_neverHalts c2071M c2071S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2071t_closed)⟩
noncomputable def c2072M : Machine 4 := unpackMachine4 16576695397
noncomputable def c2072t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fc3ff03cc3c200cc3f33334c0d3c3430c00c000c03c4fcd
noncomputable def c2072S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c2072t⟩
theorem c2072t_closed : every (GhostNGram.checkLocal c2072M c2072S 1) c2072t.values = true := by
  decide +kernel
noncomputable def c2072 : VerifiedNonhalting4 := ⟨c2072M,
  GhostNGram.check_neverHalts c2072M c2072S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2072t_closed)⟩
noncomputable def c2073M : Machine 4 := unpackMachine4 15360695437
noncomputable def c2073t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c203fcc0d3c340cd3cc003c00c0c300cc00f1
noncomputable def c2073S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c2073t⟩
theorem c2073t_closed : every (GhostNGram.checkLocal c2073M c2073S 1) c2073t.values = true := by
  decide +kernel
noncomputable def c2073 : VerifiedNonhalting4 := ⟨c2073M,
  GhostNGram.check_neverHalts c2073M c2073S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2073t_closed)⟩
noncomputable def c2074M : Machine 4 := unpackMachine4 15424695477
noncomputable def c2074t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffc3fcfc20f0b3c2c00f0f1303703c00c003c03c4c02
noncomputable def c2074S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2074t⟩
theorem c2074t_closed : every (GhostNGram.checkLocal c2074M c2074S 1) c2074t.values = true := by
  decide +kernel
noncomputable def c2074 : VerifiedNonhalting4 := ⟨c2074M,
  GhostNGram.check_neverHalts c2074M c2074S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2074t_closed)⟩
noncomputable def c2075M : Machine 4 := unpackMachine4 15552695477
noncomputable def c2075t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30ffc00c0ff3f083c2cf08003000b0f1303703c00c003c03c4c02
noncomputable def c2075S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2075t⟩
theorem c2075t_closed : every (GhostNGram.checkLocal c2075M c2075S 1) c2075t.values = true := by
  decide +kernel
noncomputable def c2075 : VerifiedNonhalting4 := ⟨c2075M,
  GhostNGram.check_neverHalts c2075M c2075S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2075t_closed)⟩
noncomputable def c2076M : Machine 4 := unpackMachine4 15616695477
noncomputable def c2076t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ff0ff000f3c23f0b003300b0f1303703c00c003c03c43c2
noncomputable def c2076S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2076t⟩
theorem c2076t_closed : every (GhostNGram.checkLocal c2076M c2076S 1) c2076t.values = true := by
  decide +kernel
noncomputable def c2076 : VerifiedNonhalting4 := ⟨c2076M,
  GhostNGram.check_neverHalts c2076M c2076S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2076t_closed)⟩
noncomputable def c2077M : Machine 4 := unpackMachine4 15744695477
noncomputable def c2077t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ff303c30c3c23008f02c00cf0d03c4c0d3cc003030c033000f00cd
noncomputable def c2077S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2077t⟩
theorem c2077t_closed : every (GhostNGram.checkLocal c2077M c2077S 1) c2077t.values = true := by
  decide +kernel
noncomputable def c2077 : VerifiedNonhalting4 := ⟨c2077M,
  GhostNGram.check_neverHalts c2077M c2077S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2077t_closed)⟩
noncomputable def c2078M : Machine 4 := unpackMachine4 15872695477
noncomputable def c2078t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc3c2c00cc0d00c003c03c4c02
noncomputable def c2078S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2078t⟩
theorem c2078t_closed : every (GhostNGram.checkLocal c2078M c2078S 1) c2078t.values = true := by
  decide +kernel
noncomputable def c2078 : VerifiedNonhalting4 := ⟨c2078M,
  GhostNGram.check_neverHalts c2078M c2078S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2078t_closed)⟩
noncomputable def c2079M : Machine 4 := unpackMachine4 16192695477
noncomputable def c2079t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffc3fcfc20f0b3c2c0cf0f1303703c00c003c03c4c02
noncomputable def c2079S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2079t⟩
theorem c2079t_closed : every (GhostNGram.checkLocal c2079M c2079S 1) c2079t.values = true := by
  decide +kernel
noncomputable def c2079 : VerifiedNonhalting4 := ⟨c2079M,
  GhostNGram.check_neverHalts c2079M c2079S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2079t_closed)⟩
noncomputable def c2080M : Machine 4 := unpackMachine4 16256695477
noncomputable def c2080t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3ffc3303ff0333f0bfc230cc3c23034c0203c403000f303cc3c73c2
noncomputable def c2080S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2080t⟩
theorem c2080t_closed : every (GhostNGram.checkLocal c2080M c2080S 1) c2080t.values = true := by
  decide +kernel
noncomputable def c2080 : VerifiedNonhalting4 := ⟨c2080M,
  GhostNGram.check_neverHalts c2080M c2080S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2080t_closed)⟩
noncomputable def c2081M : Machine 4 := unpackMachine4 16384695477
noncomputable def c2081tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc3400f1033c4300d0ffc0003c000c00f300c3c00c3c
noncomputable def c2081tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcff30fcccff3003fc03c203f3430020fc08c033
noncomputable def c2081t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 973) c2081tl c2081tr
noncomputable def c2081S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 2 3 2 0xc0), c2081t⟩
theorem c2081tl_closed : every (GhostNGram.checkLocal c2081M c2081S 2) c2081tl.values = true := by
  decide +kernel
theorem c2081tr_closed : every (GhostNGram.checkLocal c2081M c2081S 2) c2081tr.values = true := by
  decide +kernel
theorem c2081t_closed : every (GhostNGram.checkLocal c2081M c2081S 2) c2081t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 973) c2081tl c2081tr (by decide +kernel) c2081tl_closed c2081tr_closed
noncomputable def c2081 : VerifiedNonhalting4 := ⟨c2081M,
  GhostNGram.check_neverHalts c2081M c2081S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2081t_closed)⟩
noncomputable def c2082M : Machine 4 := unpackMachine4 15552695497
noncomputable def c2082t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30ff300c0ff3f083c2cf08003000b0f1303703c00c003c03c7002
noncomputable def c2082S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2082t⟩
theorem c2082t_closed : every (GhostNGram.checkLocal c2082M c2082S 1) c2082t.values = true := by
  decide +kernel
noncomputable def c2082 : VerifiedNonhalting4 := ⟨c2082M,
  GhostNGram.check_neverHalts c2082M c2082S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2082t_closed)⟩
noncomputable def c2083M : Machine 4 := unpackMachine4 15616695497
noncomputable def c2083t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ff0ffc00cfc2000cc030f0b0f1303703c00c003c03c73c2
noncomputable def c2083S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2083t⟩
theorem c2083t_closed : every (GhostNGram.checkLocal c2083M c2083S 1) c2083t.values = true := by
  decide +kernel
noncomputable def c2083 : VerifiedNonhalting4 := ⟨c2083M,
  GhostNGram.check_neverHalts c2083M c2083S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2083t_closed)⟩
noncomputable def c2084M : Machine 4 := unpackMachine4 15744695497
noncomputable def c2084t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xff0f08c0303c403000f0c0d
noncomputable def c2084S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2084t⟩
theorem c2084t_closed : every (GhostNGram.checkLocal c2084M c2084S 1) c2084t.values = true := by
  decide +kernel
noncomputable def c2084 : VerifiedNonhalting4 := ⟨c2084M,
  GhostNGram.check_neverHalts c2084M c2084S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2084t_closed)⟩
noncomputable def c2085M : Machine 4 := unpackMachine4 15808695497
noncomputable def c2085t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc3c2300c00d00c003c03c4c0d
noncomputable def c2085S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2085t⟩
theorem c2085t_closed : every (GhostNGram.checkLocal c2085M c2085S 1) c2085t.values = true := by
  decide +kernel
noncomputable def c2085 : VerifiedNonhalting4 := ⟨c2085M,
  GhostNGram.check_neverHalts c2085M c2085S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2085t_closed)⟩
noncomputable def c2086M : Machine 4 := unpackMachine4 16064695497
noncomputable def c2086tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c4f3cfcf3c3c00c3c3000f033c
noncomputable def c2086tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fccf3f3ccc333337ccd0f0bc33
noncomputable def c2086t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c2086tl c2086tr
noncomputable def c2086S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2086t⟩
theorem c2086tl_closed : every (GhostNGram.checkLocal c2086M c2086S 1) c2086tl.values = true := by
  decide +kernel
theorem c2086tr_closed : every (GhostNGram.checkLocal c2086M c2086S 1) c2086tr.values = true := by
  decide +kernel
theorem c2086t_closed : every (GhostNGram.checkLocal c2086M c2086S 1) c2086t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c2086tl c2086tr (by decide +kernel) c2086tl_closed c2086tr_closed
noncomputable def c2086 : VerifiedNonhalting4 := ⟨c2086M,
  GhostNGram.check_neverHalts c2086M c2086S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2086t_closed)⟩
noncomputable def c2087M : Machine 4 := unpackMachine4 16192695497
noncomputable def c2087t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3fcc3303fffc2cf08fc2c0cfc023034c0203c403000f303cc3c43c2
noncomputable def c2087S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2087t⟩
theorem c2087t_closed : every (GhostNGram.checkLocal c2087M c2087S 1) c2087t.values = true := by
  decide +kernel
noncomputable def c2087 : VerifiedNonhalting4 := ⟨c2087M,
  GhostNGram.check_neverHalts c2087M c2087S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2087t_closed)⟩
noncomputable def c2088M : Machine 4 := unpackMachine4 16256695497
noncomputable def c2088t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcc33f0ccc0d00c003c03c43c2
noncomputable def c2088S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2088t⟩
theorem c2088t_closed : every (GhostNGram.checkLocal c2088M c2088S 1) c2088t.values = true := by
  decide +kernel
noncomputable def c2088 : VerifiedNonhalting4 := ⟨c2088M,
  GhostNGram.check_neverHalts c2088M c2088S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2088t_closed)⟩
noncomputable def c2089M : Machine 4 := unpackMachine4 16448695497
noncomputable def c2089t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3303fc0cd0f08c3303c4c0d00c033000f0f0d
noncomputable def c2089S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c2089t⟩
theorem c2089t_closed : every (GhostNGram.checkLocal c2089M c2089S 1) c2089t.values = true := by
  decide +kernel
noncomputable def c2089 : VerifiedNonhalting4 := ⟨c2089M,
  GhostNGram.check_neverHalts c2089M c2089S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2089t_closed)⟩
noncomputable def c2090M : Machine 4 := unpackMachine4 16576695497
noncomputable def c2090t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xff0f08c3303c403000f0c0d
noncomputable def c2090S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2090t⟩
theorem c2090t_closed : every (GhostNGram.checkLocal c2090M c2090S 1) c2090t.values = true := by
  decide +kernel
noncomputable def c2090 : VerifiedNonhalting4 := ⟨c2090M,
  GhostNGram.check_neverHalts c2090M c2090S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2090t_closed)⟩
noncomputable def c2091M : Machine 4 := unpackMachine4 15360695537
noncomputable def c2091t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xff0ffcfcd3c34ccd0f080f10fc403c00c00f00cf0c0d
noncomputable def c2091S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c2091t⟩
theorem c2091t_closed : every (GhostNGram.checkLocal c2091M c2091S 1) c2091t.values = true := by
  decide +kernel
noncomputable def c2091 : VerifiedNonhalting4 := ⟨c2091M,
  GhostNGram.check_neverHalts c2091M c2091S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2091t_closed)⟩
noncomputable def c2092M : Machine 4 := unpackMachine4 15360695557
noncomputable def c2092t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 6 0xf080ff03c403000f0c0d
noncomputable def c2092S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2092t⟩
theorem c2092t_closed : every (GhostNGram.checkLocal c2092M c2092S 1) c2092t.values = true := by
  decide +kernel
noncomputable def c2092 : VerifiedNonhalting4 := ⟨c2092M,
  GhostNGram.check_neverHalts c2092M c2092S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2092t_closed)⟩
noncomputable def c2093M : Machine 4 := unpackMachine4 15424695597
noncomputable def c2093t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xff0f080c303c403000f0c0d
noncomputable def c2093S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2093t⟩
theorem c2093t_closed : every (GhostNGram.checkLocal c2093M c2093S 1) c2093t.values = true := by
  decide +kernel
noncomputable def c2093 : VerifiedNonhalting4 := ⟨c2093M,
  GhostNGram.check_neverHalts c2093M c2093S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2093t_closed)⟩
noncomputable def c2094M : Machine 4 := unpackMachine4 15488695597
noncomputable def c2094t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc3c2030c00d00c003c03c4c0d
noncomputable def c2094S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2094t⟩
theorem c2094t_closed : every (GhostNGram.checkLocal c2094M c2094S 1) c2094t.values = true := by
  decide +kernel
noncomputable def c2094 : VerifiedNonhalting4 := ⟨c2094M,
  GhostNGram.check_neverHalts c2094M c2094S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2094t_closed)⟩
noncomputable def c2095M : Machine 4 := unpackMachine4 15744695597
noncomputable def c2095t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff3c343c2030c0f100c033000f0c0d
noncomputable def c2095S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c2095t⟩
theorem c2095t_closed : every (GhostNGram.checkLocal c2095M c2095S 1) c2095t.values = true := by
  decide +kernel
noncomputable def c2095 : VerifiedNonhalting4 := ⟨c2095M,
  GhostNGram.check_neverHalts c2095M c2095S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2095t_closed)⟩
noncomputable def c2096M : Machine 4 := unpackMachine4 15872695597
noncomputable def c2096t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc3c2030cc0d00c003c03c4302
noncomputable def c2096S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2096t⟩
theorem c2096t_closed : every (GhostNGram.checkLocal c2096M c2096S 1) c2096t.values = true := by
  decide +kernel
noncomputable def c2096 : VerifiedNonhalting4 := ⟨c2096M,
  GhostNGram.check_neverHalts c2096M c2096S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2096t_closed)⟩
noncomputable def c2097M : Machine 4 := unpackMachine4 15936695597
noncomputable def c2097t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fc0030c0c0c33034f0d00c003c03c43c2
noncomputable def c2097S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c2097t⟩
theorem c2097t_closed : every (GhostNGram.checkLocal c2097M c2097S 1) c2097t.values = true := by
  decide +kernel
noncomputable def c2097 : VerifiedNonhalting4 := ⟨c2097M,
  GhostNGram.check_neverHalts c2097M c2097S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2097t_closed)⟩
noncomputable def c2098M : Machine 4 := unpackMachine4 16064695597
noncomputable def c2098t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc3c203cc0f100c003c30f0c0d
noncomputable def c2098S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2098t⟩
theorem c2098t_closed : every (GhostNGram.checkLocal c2098M c2098S 1) c2098t.values = true := by
  decide +kernel
noncomputable def c2098 : VerifiedNonhalting4 := ⟨c2098M,
  GhostNGram.check_neverHalts c2098M c2098S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2098t_closed)⟩
noncomputable def c2099M : Machine 4 := unpackMachine4 16128695597
noncomputable def c2099t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xff0f080f303c403000f0c0d
noncomputable def c2099S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2099t⟩
theorem c2099t_closed : every (GhostNGram.checkLocal c2099M c2099S 1) c2099t.values = true := by
  decide +kernel
noncomputable def c2099 : VerifiedNonhalting4 := ⟨c2099M,
  GhostNGram.check_neverHalts c2099M c2099S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2099t_closed)⟩
noncomputable def c2100M : Machine 4 := unpackMachine4 16384695597
noncomputable def c2100t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fc3ff0f08ccd3f340f330340f10fc403c00c03f00cf0f0d
noncomputable def c2100S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c2100t⟩
theorem c2100t_closed : every (GhostNGram.checkLocal c2100M c2100S 1) c2100t.values = true := by
  decide +kernel
noncomputable def c2100 : VerifiedNonhalting4 := ⟨c2100M,
  GhostNGram.check_neverHalts c2100M c2100S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2100t_closed)⟩
noncomputable def c2101M : Machine 4 := unpackMachine4 16448695597
noncomputable def c2101t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xff0ffc3c23334fcd03cc3f1303433c00c003c03c4f0d
noncomputable def c2101S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c2101t⟩
theorem c2101t_closed : every (GhostNGram.checkLocal c2101M c2101S 1) c2101t.values = true := by
  decide +kernel
noncomputable def c2101 : VerifiedNonhalting4 := ⟨c2101M,
  GhostNGram.check_neverHalts c2101M c2101S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2101t_closed)⟩
noncomputable def c2102M : Machine 4 := unpackMachine4 16512695597
noncomputable def c2102t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xff0f080f303c403000f0c0d
noncomputable def c2102S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2102t⟩
theorem c2102t_closed : every (GhostNGram.checkLocal c2102M c2102S 1) c2102t.values = true := by
  decide +kernel
noncomputable def c2102 : VerifiedNonhalting4 := ⟨c2102M,
  GhostNGram.check_neverHalts c2102M c2102S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2102t_closed)⟩
noncomputable def c2103M : Machine 4 := unpackMachine4 16576695597
noncomputable def c2103t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xff0ffc0f33f343c20fccc0d3c3433c00c003c03c4ccd
noncomputable def c2103S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c2103t⟩
theorem c2103t_closed : every (GhostNGram.checkLocal c2103M c2103S 1) c2103t.values = true := by
  decide +kernel
noncomputable def c2103 : VerifiedNonhalting4 := ⟨c2103M,
  GhostNGram.check_neverHalts c2103M c2103S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2103t_closed)⟩
noncomputable def c2104M : Machine 4 := unpackMachine4 15434303217
noncomputable def c2104t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfc0ff03383c20038003000800d3034c3100c003103c40c2
noncomputable def c2104S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2104t⟩
theorem c2104t_closed : every (GhostNGram.checkLocal c2104M c2104S 1) c2104t.values = true := by
  decide +kernel
noncomputable def c2104 : VerifiedNonhalting4 := ⟨c2104M,
  GhostNGram.check_neverHalts c2104M c2104S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2104t_closed)⟩
noncomputable def c2105M : Machine 4 := unpackMachine4 16074303217
noncomputable def c2105tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33430f100034300d0c0c40331000c03030000c400f1
noncomputable def c2105tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3fc0033000fc033f0003800ce003080cc200f0803ce
noncomputable def c2105t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 2) c2105tl c2105tr
noncomputable def c2105S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 1 3 2 0x0), c2105t⟩
theorem c2105tl_closed : every (GhostNGram.checkLocal c2105M c2105S 2) c2105tl.values = true := by
  decide +kernel
theorem c2105tr_closed : every (GhostNGram.checkLocal c2105M c2105S 2) c2105tr.values = true := by
  decide +kernel
theorem c2105t_closed : every (GhostNGram.checkLocal c2105M c2105S 2) c2105t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 2) c2105tl c2105tr (by decide +kernel) c2105tl_closed c2105tr_closed
noncomputable def c2105 : VerifiedNonhalting4 := ⟨c2105M,
  GhostNGram.check_neverHalts c2105M c2105S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2105t_closed)⟩
noncomputable def c2106M : Machine 4 := unpackMachine4 15466303217
noncomputable def c2106tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cc2c308cc2f00b00d30340c2c3c7c3103c703100c003130c400d
noncomputable def c2106tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ff0ff00ffcfec00f03fc3fbc3e03fbfc2cf08fc230f8cfe
noncomputable def c2106t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c2106tl c2106tr
noncomputable def c2106S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2106t⟩
theorem c2106tl_closed : every (GhostNGram.checkLocal c2106M c2106S 1) c2106tl.values = true := by
  decide +kernel
theorem c2106tr_closed : every (GhostNGram.checkLocal c2106M c2106S 1) c2106tr.values = true := by
  decide +kernel
theorem c2106t_closed : every (GhostNGram.checkLocal c2106M c2106S 1) c2106t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c2106tl c2106tr (by decide +kernel) c2106tl_closed c2106tr_closed
noncomputable def c2106 : VerifiedNonhalting4 := ⟨c2106M,
  GhostNGram.check_neverHalts c2106M c2106S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2106t_closed)⟩
noncomputable def c2107M : Machine 4 := unpackMachine4 16106303217
noncomputable def c2107tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x30bf0c2f0334000d0c034f002fccc730313ccc40031000c330300c0c400f1
noncomputable def c2107tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf00fc00fff00ccfcfeff3f8003f0f3f800fef03f8f33e0c0fb303efccfb3cfe
noncomputable def c2107t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 962) c2107tl c2107tr
noncomputable def c2107S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 6 3 2 0xfcfcc3f00), c2107t⟩
theorem c2107tl_closed : every (GhostNGram.checkLocal c2107M c2107S 2) c2107tl.values = true := by
  decide +kernel
theorem c2107tr_closed : every (GhostNGram.checkLocal c2107M c2107S 2) c2107tr.values = true := by
  decide +kernel
theorem c2107t_closed : every (GhostNGram.checkLocal c2107M c2107S 2) c2107t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 962) c2107tl c2107tr (by decide +kernel) c2107tl_closed c2107tr_closed
noncomputable def c2107 : VerifiedNonhalting4 := ⟨c2107M,
  GhostNGram.check_neverHalts c2107M c2107S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2107t_closed)⟩
noncomputable def c2108M : Machine 4 := unpackMachine4 15363911217
noncomputable def c2108t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 6 0x380ff303403003c43c2
noncomputable def c2108S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2108t⟩
theorem c2108t_closed : every (GhostNGram.checkLocal c2108M c2108S 1) c2108t.values = true := by
  decide +kernel
noncomputable def c2108 : VerifiedNonhalting4 := ⟨c2108M,
  GhostNGram.check_neverHalts c2108M c2108S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2108t_closed)⟩
noncomputable def c2109M : Machine 4 := unpackMachine4 15431111217
noncomputable def c2109t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfc0ff03383c20038003000800d3034c3100c003103c40c2
noncomputable def c2109S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2109t⟩
theorem c2109t_closed : every (GhostNGram.checkLocal c2109M c2109S 1) c2109t.values = true := by
  decide +kernel
noncomputable def c2109 : VerifiedNonhalting4 := ⟨c2109M,
  GhostNGram.check_neverHalts c2109M c2109S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2109t_closed)⟩
noncomputable def c2110M : Machine 4 := unpackMachine4 15434311217
noncomputable def c2110t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc00e000c00200c00f130343c2
noncomputable def c2110S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2110t⟩
theorem c2110t_closed : every (GhostNGram.checkLocal c2110M c2110S 1) c2110t.values = true := by
  decide +kernel
noncomputable def c2110 : VerifiedNonhalting4 := ⟨c2110M,
  GhostNGram.check_neverHalts c2110M c2110S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2110t_closed)⟩
noncomputable def c2111M : Machine 4 := unpackMachine4 15437511217
noncomputable def c2111t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xff0038003303403003c43c2
noncomputable def c2111S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2111t⟩
theorem c2111t_closed : every (GhostNGram.checkLocal c2111M c2111S 1) c2111t.values = true := by
  decide +kernel
noncomputable def c2111 : VerifiedNonhalting4 := ⟨c2111M,
  GhostNGram.check_neverHalts c2111M c2111S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2111t_closed)⟩
noncomputable def c2112M : Machine 4 := unpackMachine4 15450311217
noncomputable def c2112t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc00e000c00200c00f130343c2
noncomputable def c2112S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2112t⟩
theorem c2112t_closed : every (GhostNGram.checkLocal c2112M c2112S 1) c2112t.values = true := by
  decide +kernel
noncomputable def c2112 : VerifiedNonhalting4 := ⟨c2112M,
  GhostNGram.check_neverHalts c2112M c2112S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2112t_closed)⟩
noncomputable def c2113M : Machine 4 := unpackMachine4 15587911217
noncomputable def c2113t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fc3c200f80c330340cd00c0c3003c4302
noncomputable def c2113S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2113t⟩
theorem c2113t_closed : every (GhostNGram.checkLocal c2113M c2113S 1) c2113t.values = true := by
  decide +kernel
noncomputable def c2113 : VerifiedNonhalting4 := ⟨c2113M,
  GhostNGram.check_neverHalts c2113M c2113S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2113t_closed)⟩
noncomputable def c2114M : Machine 4 := unpackMachine4 15779911217
noncomputable def c2114t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc303fc3c2033430200f80f1303433000c0c303cc0f0d
noncomputable def c2114S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c2114t⟩
theorem c2114t_closed : every (GhostNGram.checkLocal c2114M c2114S 1) c2114t.values = true := by
  decide +kernel
noncomputable def c2114 : VerifiedNonhalting4 := ⟨c2114M,
  GhostNGram.check_neverHalts c2114M c2114S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2114t_closed)⟩
noncomputable def c2115M : Machine 4 := unpackMachine4 15907911217
noncomputable def c2115t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fc3c200f80c330340cd00c0c3003c4302
noncomputable def c2115S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2115t⟩
theorem c2115t_closed : every (GhostNGram.checkLocal c2115M c2115S 1) c2115t.values = true := by
  decide +kernel
noncomputable def c2115 : VerifiedNonhalting4 := ⟨c2115M,
  GhostNGram.check_neverHalts c2115M c2115S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2115t_closed)⟩
noncomputable def c2116M : Machine 4 := unpackMachine4 15971911217
noncomputable def c2116t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30c0ff000c3c200f83030334c0d3c34f3000c0c3003c4302
noncomputable def c2116S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c2116t⟩
theorem c2116t_closed : every (GhostNGram.checkLocal c2116M c2116S 1) c2116t.values = true := by
  decide +kernel
noncomputable def c2116 : VerifiedNonhalting4 := ⟨c2116M,
  GhostNGram.check_neverHalts c2116M c2116S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2116t_closed)⟩
noncomputable def c2117M : Machine 4 := unpackMachine4 16163911217
noncomputable def c2117t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fc3c200f80f330340cd00c0c3003c4302
noncomputable def c2117S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2117t⟩
theorem c2117t_closed : every (GhostNGram.checkLocal c2117M c2117S 1) c2117t.values = true := by
  decide +kernel
noncomputable def c2117 : VerifiedNonhalting4 := ⟨c2117M,
  GhostNGram.check_neverHalts c2117M c2117S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2117t_closed)⟩
noncomputable def c2118M : Machine 4 := unpackMachine4 16419911217
noncomputable def c2118tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33343f130340cd0fc0ff000c0c3033c00f1
noncomputable def c2118tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff03cc3f303fc03e3f343020f0833e
noncomputable def c2118t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c2118tl c2118tr
noncomputable def c2118S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c2118t⟩
theorem c2118tl_closed : every (GhostNGram.checkLocal c2118M c2118S 1) c2118tl.values = true := by
  decide +kernel
theorem c2118tr_closed : every (GhostNGram.checkLocal c2118M c2118S 1) c2118tr.values = true := by
  decide +kernel
theorem c2118t_closed : every (GhostNGram.checkLocal c2118M c2118S 1) c2118t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c2118tl c2118tr (by decide +kernel) c2118tl_closed c2118tr_closed
noncomputable def c2118 : VerifiedNonhalting4 := ⟨c2118M,
  GhostNGram.check_neverHalts c2118M c2118S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2118t_closed)⟩
noncomputable def c2119M : Machine 4 := unpackMachine4 16483911217
noncomputable def c2119tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccd0fc4c0d0334ff000c0c3033c00f1
noncomputable def c2119tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff03cc3f303fc03e3f343020f0833e
noncomputable def c2119t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c2119tl c2119tr
noncomputable def c2119S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c2119t⟩
theorem c2119tl_closed : every (GhostNGram.checkLocal c2119M c2119S 1) c2119tl.values = true := by
  decide +kernel
theorem c2119tr_closed : every (GhostNGram.checkLocal c2119M c2119S 1) c2119tr.values = true := by
  decide +kernel
theorem c2119t_closed : every (GhostNGram.checkLocal c2119M c2119S 1) c2119t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c2119tl c2119tr (by decide +kernel) c2119tl_closed c2119tr_closed
noncomputable def c2119 : VerifiedNonhalting4 := ⟨c2119M,
  GhostNGram.check_neverHalts c2119M c2119S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2119t_closed)⟩
noncomputable def c2120M : Machine 4 := unpackMachine4 16547911217
noncomputable def c2120t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fc3c200f80f330340cd00c0c3003c4302
noncomputable def c2120S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2120t⟩
theorem c2120t_closed : every (GhostNGram.checkLocal c2120M c2120S 1) c2120t.values = true := by
  decide +kernel
noncomputable def c2120 : VerifiedNonhalting4 := ⟨c2120M,
  GhostNGram.check_neverHalts c2120M c2120S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2120t_closed)⟩
noncomputable def c2121M : Machine 4 := unpackMachine4 16611911217
noncomputable def c2121tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cd30340cd3334ff000c0c3033c00f1
noncomputable def c2121tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffc3f303fc33e0c083c200f80f3
noncomputable def c2121t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c2121tl c2121tr
noncomputable def c2121S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c2121t⟩
theorem c2121tl_closed : every (GhostNGram.checkLocal c2121M c2121S 1) c2121tl.values = true := by
  decide +kernel
theorem c2121tr_closed : every (GhostNGram.checkLocal c2121M c2121S 1) c2121tr.values = true := by
  decide +kernel
theorem c2121t_closed : every (GhostNGram.checkLocal c2121M c2121S 1) c2121t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c2121tl c2121tr (by decide +kernel) c2121tl_closed c2121tr_closed
noncomputable def c2121 : VerifiedNonhalting4 := ⟨c2121M,
  GhostNGram.check_neverHalts c2121M c2121S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2121t_closed)⟩
noncomputable def c2122M : Machine 4 := unpackMachine4 15466311217
noncomputable def c2122t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffc3ff03e3f0803ec00cc020f0b0f100c00f130373c2
noncomputable def c2122S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2122t⟩
theorem c2122t_closed : every (GhostNGram.checkLocal c2122M c2122S 1) c2122t.values = true := by
  decide +kernel
noncomputable def c2122 : VerifiedNonhalting4 := ⟨c2122M,
  GhostNGram.check_neverHalts c2122M c2122S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2122t_closed)⟩
noncomputable def c2123M : Machine 4 := unpackMachine4 15469511217
noncomputable def c2123tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3e3037c0d0f08cf100c303003c7cf1
noncomputable def c2123tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfff00c0ff33ffffef0f83fe3ff8c03
noncomputable def c2123t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c2123tl c2123tr
noncomputable def c2123S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2123t⟩
theorem c2123tl_closed : every (GhostNGram.checkLocal c2123M c2123S 1) c2123tl.values = true := by
  decide +kernel
theorem c2123tr_closed : every (GhostNGram.checkLocal c2123M c2123S 1) c2123tr.values = true := by
  decide +kernel
theorem c2123t_closed : every (GhostNGram.checkLocal c2123M c2123S 1) c2123t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c2123tl c2123tr (by decide +kernel) c2123tl_closed c2123tr_closed
noncomputable def c2123 : VerifiedNonhalting4 := ⟨c2123M,
  GhostNGram.check_neverHalts c2123M c2123S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2123t_closed)⟩
noncomputable def c2124M : Machine 4 := unpackMachine4 15363919257
noncomputable def c2124t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f03fc0c20f080ce30c40f100c000c00c4c0d
noncomputable def c2124S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2124t⟩
theorem c2124t_closed : every (GhostNGram.checkLocal c2124M c2124S 1) c2124t.values = true := by
  decide +kernel
noncomputable def c2124 : VerifiedNonhalting4 := ⟨c2124M,
  GhostNGram.check_neverHalts c2124M c2124S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2124t_closed)⟩
noncomputable def c2125M : Machine 4 := unpackMachine4 15434319217
noncomputable def c2125t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f03fc00e0338003303400200c0c3103c43c2
noncomputable def c2125S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2125t⟩
theorem c2125t_closed : every (GhostNGram.checkLocal c2125M c2125S 1) c2125t.values = true := by
  decide +kernel
noncomputable def c2125 : VerifiedNonhalting4 := ⟨c2125M,
  GhostNGram.check_neverHalts c2125M c2125S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2125t_closed)⟩
noncomputable def c2126M : Machine 4 := unpackMachine4 16074319217
noncomputable def c2126tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33343cd3fc4c0d0334c3103c4cf000c0c303fc0cf1
noncomputable def c2126tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff0ffc33300fc33f03383ce00083c20038033
noncomputable def c2126t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c2126tl c2126tr
noncomputable def c2126S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c2126t⟩
theorem c2126tl_closed : every (GhostNGram.checkLocal c2126M c2126S 1) c2126tl.values = true := by
  decide +kernel
theorem c2126tr_closed : every (GhostNGram.checkLocal c2126M c2126S 1) c2126tr.values = true := by
  decide +kernel
theorem c2126t_closed : every (GhostNGram.checkLocal c2126M c2126S 1) c2126t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c2126tl c2126tr (by decide +kernel) c2126tl_closed c2126tr_closed
noncomputable def c2126 : VerifiedNonhalting4 := ⟨c2126M,
  GhostNGram.check_neverHalts c2126M c2126S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2126t_closed)⟩
noncomputable def c2127M : Machine 4 := unpackMachine4 15395919257
noncomputable def c2127tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x330b0f13034c3100c0c0cc0c40f1
noncomputable def c2127tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3ff03f03ff0fecf08fc203f803f
noncomputable def c2127t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c2127tl c2127tr
noncomputable def c2127S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2127t⟩
theorem c2127tl_closed : every (GhostNGram.checkLocal c2127M c2127S 1) c2127tl.values = true := by
  decide +kernel
theorem c2127tr_closed : every (GhostNGram.checkLocal c2127M c2127S 1) c2127tr.values = true := by
  decide +kernel
theorem c2127t_closed : every (GhostNGram.checkLocal c2127M c2127S 1) c2127t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c2127tl c2127tr (by decide +kernel) c2127tl_closed c2127tr_closed
noncomputable def c2127 : VerifiedNonhalting4 := ⟨c2127M,
  GhostNGram.check_neverHalts c2127M c2127S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2127t_closed)⟩
noncomputable def c2128M : Machine 4 := unpackMachine4 15395919437
noncomputable def c2128tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cf13034c3103c4cf1f0f0cfc00c3c3030f3cfc
noncomputable def c2128tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f3f03fc03f0cfcf3f0ff8ffef3343c203fbffe
noncomputable def c2128t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c2128tl c2128tr
noncomputable def c2128S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2128t⟩
theorem c2128tl_closed : every (GhostNGram.checkLocal c2128M c2128S 1) c2128tl.values = true := by
  decide +kernel
theorem c2128tr_closed : every (GhostNGram.checkLocal c2128M c2128S 1) c2128tr.values = true := by
  decide +kernel
theorem c2128t_closed : every (GhostNGram.checkLocal c2128M c2128S 1) c2128t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c2128tl c2128tr (by decide +kernel) c2128tl_closed c2128tr_closed
noncomputable def c2128 : VerifiedNonhalting4 := ⟨c2128M,
  GhostNGram.check_neverHalts c2128M c2128S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2128t_closed)⟩
noncomputable def c2129M : Machine 4 := unpackMachine4 15466319217
noncomputable def c2129tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfc2f0083c2cf0b0f100c0c3103c4c0d
noncomputable def c2129tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3ff03f03ff00330f80fec3f803f
noncomputable def c2129t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16322) c2129tl c2129tr
noncomputable def c2129S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2129t⟩
theorem c2129tl_closed : every (GhostNGram.checkLocal c2129M c2129S 1) c2129tl.values = true := by
  decide +kernel
theorem c2129tr_closed : every (GhostNGram.checkLocal c2129M c2129S 1) c2129tr.values = true := by
  decide +kernel
theorem c2129t_closed : every (GhostNGram.checkLocal c2129M c2129S 1) c2129t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16322) c2129tl c2129tr (by decide +kernel) c2129tl_closed c2129tr_closed
noncomputable def c2129 : VerifiedNonhalting4 := ⟨c2129M,
  GhostNGram.check_neverHalts c2129M c2129S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2129t_closed)⟩
noncomputable def c2130M : Machine 4 := unpackMachine4 15786319217
noncomputable def c2130tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xc0fbf00200f0bf0cd0c334f0cd3c00bf0f10c3c4f0f10c0c400303c0c3f030003c4300d
noncomputable def c2130tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3fcf33ffccfc033ff000c003f0ccfcf3fe00ff833fe3c3fbf03e003f830fefc3fbf3fe
noncomputable def c2130t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61502) c2130tl c2130tr
noncomputable def c2130S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0xfcf0c0), c2130t⟩
theorem c2130tl_closed : every (GhostNGram.checkLocal c2130M c2130S 2) c2130tl.values = true := by
  decide +kernel
theorem c2130tr_closed : every (GhostNGram.checkLocal c2130M c2130S 2) c2130tr.values = true := by
  decide +kernel
theorem c2130t_closed : every (GhostNGram.checkLocal c2130M c2130S 2) c2130t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61502) c2130tl c2130tr (by decide +kernel) c2130tl_closed c2130tr_closed
noncomputable def c2130 : VerifiedNonhalting4 := ⟨c2130M,
  GhostNGram.check_neverHalts c2130M c2130S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2130t_closed)⟩
noncomputable def c2131M : Machine 4 := unpackMachine4 16106319217
noncomputable def c2131tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3c4ff103c70f133c4ff0ffc0cf000c0c30f3c0c31
noncomputable def c2131tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcf08fc2ff37c020f083cdcf370cd30340cd3334fcd
noncomputable def c2131tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c2131tll c2131tlr
noncomputable def c2131trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0cc333cff8ffefff8cfef3f80fe30fbc3ec3f83fe
noncomputable def c2131trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfff3fffcfc0ffc3fc33fccfc03f3ccff33c0fcf3f
noncomputable def c2131tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13107) c2131trl c2131trr
noncomputable def c2131t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16322) c2131tl c2131tr
noncomputable def c2131S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2131t⟩
theorem c2131tll_closed : every (GhostNGram.checkLocal c2131M c2131S 1) c2131tll.values = true := by
  decide +kernel
theorem c2131tlr_closed : every (GhostNGram.checkLocal c2131M c2131S 1) c2131tlr.values = true := by
  decide +kernel
theorem c2131tl_closed : every (GhostNGram.checkLocal c2131M c2131S 1) c2131tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c2131tll c2131tlr (by decide +kernel) c2131tll_closed c2131tlr_closed
theorem c2131trl_closed : every (GhostNGram.checkLocal c2131M c2131S 1) c2131trl.values = true := by
  decide +kernel
theorem c2131trr_closed : every (GhostNGram.checkLocal c2131M c2131S 1) c2131trr.values = true := by
  decide +kernel
theorem c2131tr_closed : every (GhostNGram.checkLocal c2131M c2131S 1) c2131tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13107) c2131trl c2131trr (by decide +kernel) c2131trl_closed c2131trr_closed
theorem c2131t_closed : every (GhostNGram.checkLocal c2131M c2131S 1) c2131t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16322) c2131tl c2131tr (by decide +kernel) c2131tl_closed c2131tr_closed
noncomputable def c2131 : VerifiedNonhalting4 := ⟨c2131M,
  GhostNGram.check_neverHalts c2131M c2131S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2131t_closed)⟩
noncomputable def c2132M : Machine 4 := unpackMachine4 16426319217
noncomputable def c2132tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfcfc433f13cfc43031000c0f0f0fc3c000f1
noncomputable def c2132tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc0f803c20c0f8f0020cf34f3cdfcf37f002
noncomputable def c2132tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12301) c2132tll c2132tlr
noncomputable def c2132tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3fcff3fffcfc0f3ff00cc003f0fcfcfffe03ff83ffe3cff8f0fefc3f833fefcffbfffe
noncomputable def c2132t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 254) c2132tl c2132tr
noncomputable def c2132S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c2132t⟩
theorem c2132tll_closed : every (GhostNGram.checkLocal c2132M c2132S 2) c2132tll.values = true := by
  decide +kernel
theorem c2132tlr_closed : every (GhostNGram.checkLocal c2132M c2132S 2) c2132tlr.values = true := by
  decide +kernel
theorem c2132tl_closed : every (GhostNGram.checkLocal c2132M c2132S 2) c2132tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12301) c2132tll c2132tlr (by decide +kernel) c2132tll_closed c2132tlr_closed
theorem c2132tr_closed : every (GhostNGram.checkLocal c2132M c2132S 2) c2132tr.values = true := by
  decide +kernel
theorem c2132t_closed : every (GhostNGram.checkLocal c2132M c2132S 2) c2132t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 254) c2132tl c2132tr (by decide +kernel) c2132tl_closed c2132tr_closed
noncomputable def c2132 : VerifiedNonhalting4 := ⟨c2132M,
  GhostNGram.check_neverHalts c2132M c2132S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2132t_closed)⟩
noncomputable def c2133M : Machine 4 := unpackMachine4 15421535237
noncomputable def c2133tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc0f7303d003c7c0f13c3c7c00c3c033c030000c300303c0c0f0cc
noncomputable def c2133tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xffff3fff33fe003ffc0ff00f08f3c2cc3f433fdccff433fe
noncomputable def c2133t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12541) c2133tl c2133tr
noncomputable def c2133S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 5 3 2 0xfcc3f00), c2133t⟩
theorem c2133tl_closed : every (GhostNGram.checkLocal c2133M c2133S 2) c2133tl.values = true := by
  decide +kernel
theorem c2133tr_closed : every (GhostNGram.checkLocal c2133M c2133S 2) c2133tr.values = true := by
  decide +kernel
theorem c2133t_closed : every (GhostNGram.checkLocal c2133M c2133S 2) c2133t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12541) c2133tl c2133tr (by decide +kernel) c2133tl_closed c2133tr_closed
noncomputable def c2133 : VerifiedNonhalting4 := ⟨c2133M,
  GhostNGram.check_neverHalts c2133M c2133S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2133t_closed)⟩
noncomputable def c2134M : Machine 4 := unpackMachine4 15424735277
noncomputable def c2134t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3fc00303fcfc20f0b3c2ff0bcfd30f4cfd03c4030f0c3c0cc3c7002
noncomputable def c2134S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2134t⟩
theorem c2134t_closed : every (GhostNGram.checkLocal c2134M c2134S 1) c2134t.values = true := by
  decide +kernel
noncomputable def c2134 : VerifiedNonhalting4 := ⟨c2134M,
  GhostNGram.check_neverHalts c2134M c2134S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2134t_closed)⟩
noncomputable def c2135M : Machine 4 := unpackMachine4 15552735277
noncomputable def c2135tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3f4c3d33f40f100c3c30f0330f1
noncomputable def c2135tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3fc00303fcfc2c0083c2cf0bfc2
noncomputable def c2135t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 2) c2135tl c2135tr
noncomputable def c2135S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2135t⟩
theorem c2135tl_closed : every (GhostNGram.checkLocal c2135M c2135S 1) c2135tl.values = true := by
  decide +kernel
theorem c2135tr_closed : every (GhostNGram.checkLocal c2135M c2135S 1) c2135tr.values = true := by
  decide +kernel
theorem c2135t_closed : every (GhostNGram.checkLocal c2135M c2135S 1) c2135t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 2) c2135tl c2135tr (by decide +kernel) c2135tl_closed c2135tr_closed
noncomputable def c2135 : VerifiedNonhalting4 := ⟨c2135M,
  GhostNGram.check_neverHalts c2135M c2135S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2135t_closed)⟩
noncomputable def c2136M : Machine 4 := unpackMachine4 15616735277
noncomputable def c2136t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3fc00303fcfc20f0b3c2ff0bcfd30f4cfd03c4030f0c3c0cc3c7002
noncomputable def c2136S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2136t⟩
theorem c2136t_closed : every (GhostNGram.checkLocal c2136M c2136S 1) c2136t.values = true := by
  decide +kernel
noncomputable def c2136 : VerifiedNonhalting4 := ⟨c2136M,
  GhostNGram.check_neverHalts c2136M c2136S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2136t_closed)⟩
noncomputable def c2137M : Machine 4 := unpackMachine4 15872735277
noncomputable def c2137tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3f4c3d33f40f100c3c30f0330f1
noncomputable def c2137tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3fc00303fcfc2c0083c2cf0bfc2
noncomputable def c2137t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 2) c2137tl c2137tr
noncomputable def c2137S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2137t⟩
theorem c2137tl_closed : every (GhostNGram.checkLocal c2137M c2137S 1) c2137tl.values = true := by
  decide +kernel
theorem c2137tr_closed : every (GhostNGram.checkLocal c2137M c2137S 1) c2137tr.values = true := by
  decide +kernel
theorem c2137t_closed : every (GhostNGram.checkLocal c2137M c2137S 1) c2137t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 2) c2137tl c2137tr (by decide +kernel) c2137tl_closed c2137tr_closed
noncomputable def c2137 : VerifiedNonhalting4 := ⟨c2137M,
  GhostNGram.check_neverHalts c2137M c2137S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2137t_closed)⟩
noncomputable def c2138M : Machine 4 := unpackMachine4 16064735277
noncomputable def c2138tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3f70f130f40fd3033c0c00c0c30f0c00f1
noncomputable def c2138tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30ffff0803303ff3c2f3f70020f08fc2
noncomputable def c2138t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c2138tl c2138tr
noncomputable def c2138S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2138t⟩
theorem c2138tl_closed : every (GhostNGram.checkLocal c2138M c2138S 1) c2138tl.values = true := by
  decide +kernel
theorem c2138tr_closed : every (GhostNGram.checkLocal c2138M c2138S 1) c2138tr.values = true := by
  decide +kernel
theorem c2138t_closed : every (GhostNGram.checkLocal c2138M c2138S 1) c2138t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c2138tl c2138tr (by decide +kernel) c2138tl_closed c2138tr_closed
noncomputable def c2138 : VerifiedNonhalting4 := ⟨c2138M,
  GhostNGram.check_neverHalts c2138M c2138S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2138t_closed)⟩
noncomputable def c2139M : Machine 4 := unpackMachine4 16192735277
noncomputable def c2139tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300230f4cfdf3f40f100c3c30f0330f1
noncomputable def c2139tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3ff03303fffc20f0b3c23f08033
noncomputable def c2139t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c2139tl c2139tr
noncomputable def c2139S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2139t⟩
theorem c2139tl_closed : every (GhostNGram.checkLocal c2139M c2139S 1) c2139tl.values = true := by
  decide +kernel
theorem c2139tr_closed : every (GhostNGram.checkLocal c2139M c2139S 1) c2139tr.values = true := by
  decide +kernel
theorem c2139t_closed : every (GhostNGram.checkLocal c2139M c2139S 1) c2139t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c2139tl c2139tr (by decide +kernel) c2139tl_closed c2139tr_closed
noncomputable def c2139 : VerifiedNonhalting4 := ⟨c2139M,
  GhostNGram.check_neverHalts c2139M c2139S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2139t_closed)⟩
noncomputable def c2140M : Machine 4 := unpackMachine4 16256735277
noncomputable def c2140tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300230f4cfdf3f40f100c3c30f0330f1
noncomputable def c2140tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3ffc3303fc033cf08fc2ff08c33
noncomputable def c2140t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c2140tl c2140tr
noncomputable def c2140S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2140t⟩
theorem c2140tl_closed : every (GhostNGram.checkLocal c2140M c2140S 1) c2140tl.values = true := by
  decide +kernel
theorem c2140tr_closed : every (GhostNGram.checkLocal c2140M c2140S 1) c2140tr.values = true := by
  decide +kernel
theorem c2140t_closed : every (GhostNGram.checkLocal c2140M c2140S 1) c2140t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c2140tl c2140tr (by decide +kernel) c2140tl_closed c2140tr_closed
noncomputable def c2140 : VerifiedNonhalting4 := ⟨c2140M,
  GhostNGram.check_neverHalts c2140M c2140S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2140t_closed)⟩
noncomputable def c2141M : Machine 4 := unpackMachine4 16448735277
noncomputable def c2141t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3fc03303fcfc20f0b3c2ff0bcfd30f4cfd03c4030f0c3c0cc3c7002
noncomputable def c2141S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2141t⟩
theorem c2141t_closed : every (GhostNGram.checkLocal c2141M c2141S 1) c2141t.values = true := by
  decide +kernel
noncomputable def c2141 : VerifiedNonhalting4 := ⟨c2141M,
  GhostNGram.check_neverHalts c2141M c2141S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2141t_closed)⟩
noncomputable def c2142M : Machine 4 := unpackMachine4 15424735297
noncomputable def c2142t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30ffc00c0ff3f083c2cf0bfc233f70f130f7c0c00c3c3003c7cfd
noncomputable def c2142S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2142t⟩
theorem c2142t_closed : every (GhostNGram.checkLocal c2142M c2142S 1) c2142t.values = true := by
  decide +kernel
noncomputable def c2142 : VerifiedNonhalting4 := ⟨c2142M,
  GhostNGram.check_neverHalts c2142M c2142S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2142t_closed)⟩
noncomputable def c2143M : Machine 4 := unpackMachine4 15552735297
noncomputable def c2143tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3f4c3d33f40f100c3c30f0330f1
noncomputable def c2143tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3ff00303fffc20f0b3c23f08003
noncomputable def c2143t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 2) c2143tl c2143tr
noncomputable def c2143S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2143t⟩
theorem c2143tl_closed : every (GhostNGram.checkLocal c2143M c2143S 1) c2143tl.values = true := by
  decide +kernel
theorem c2143tr_closed : every (GhostNGram.checkLocal c2143M c2143S 1) c2143tr.values = true := by
  decide +kernel
theorem c2143t_closed : every (GhostNGram.checkLocal c2143M c2143S 1) c2143t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 2) c2143tl c2143tr (by decide +kernel) c2143tl_closed c2143tr_closed
noncomputable def c2143 : VerifiedNonhalting4 := ⟨c2143M,
  GhostNGram.check_neverHalts c2143M c2143S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2143t_closed)⟩
noncomputable def c2144M : Machine 4 := unpackMachine4 15616735297
noncomputable def c2144t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3ff00303fffc2cf08fc2000fcfd30f4cfd03c4030f0c3c0cc3c43c2
noncomputable def c2144S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2144t⟩
theorem c2144t_closed : every (GhostNGram.checkLocal c2144M c2144S 1) c2144t.values = true := by
  decide +kernel
noncomputable def c2144 : VerifiedNonhalting4 := ⟨c2144M,
  GhostNGram.check_neverHalts c2144M c2144S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2144t_closed)⟩
noncomputable def c2145M : Machine 4 := unpackMachine4 15744735297
noncomputable def c2145t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x300303ffcfd03f4cfd0f0bc0c03c7c3000c0c303030c3d
noncomputable def c2145S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2145t⟩
theorem c2145t_closed : every (GhostNGram.checkLocal c2145M c2145S 1) c2145t.values = true := by
  decide +kernel
noncomputable def c2145 : VerifiedNonhalting4 := ⟨c2145M,
  GhostNGram.check_neverHalts c2145M c2145S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2145t_closed)⟩
noncomputable def c2146M : Machine 4 := unpackMachine4 15872735297
noncomputable def c2146t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc00c0ff300bc020f08c3d33f7c0c00c3c3003c7cfd
noncomputable def c2146S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2146t⟩
theorem c2146t_closed : every (GhostNGram.checkLocal c2146M c2146S 1) c2146t.values = true := by
  decide +kernel
noncomputable def c2146 : VerifiedNonhalting4 := ⟨c2146M,
  GhostNGram.check_neverHalts c2146M c2146S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2146t_closed)⟩
noncomputable def c2147M : Machine 4 := unpackMachine4 16064735297
noncomputable def c2147tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfd03c70f130f4c0c00c0c30f0c3c0c
noncomputable def c2147tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30ffff0b03303ff3c233f7cfd0f08fc2
noncomputable def c2147t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c2147tl c2147tr
noncomputable def c2147S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2147t⟩
theorem c2147tl_closed : every (GhostNGram.checkLocal c2147M c2147S 1) c2147tl.values = true := by
  decide +kernel
theorem c2147tr_closed : every (GhostNGram.checkLocal c2147M c2147S 1) c2147tr.values = true := by
  decide +kernel
theorem c2147t_closed : every (GhostNGram.checkLocal c2147M c2147S 1) c2147t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c2147tl c2147tr (by decide +kernel) c2147tl_closed c2147tr_closed
noncomputable def c2147 : VerifiedNonhalting4 := ⟨c2147M,
  GhostNGram.check_neverHalts c2147M c2147S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2147t_closed)⟩
noncomputable def c2148M : Machine 4 := unpackMachine4 16192735297
noncomputable def c2148t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3ff03303fcfc20f0b3c2ff0bcfd30f4cfd03c4030f0c3c0cc3c4c02
noncomputable def c2148S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2148t⟩
theorem c2148t_closed : every (GhostNGram.checkLocal c2148M c2148S 1) c2148t.values = true := by
  decide +kernel
noncomputable def c2148 : VerifiedNonhalting4 := ⟨c2148M,
  GhostNGram.check_neverHalts c2148M c2148S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2148t_closed)⟩
noncomputable def c2149M : Machine 4 := unpackMachine4 16256735297
noncomputable def c2149tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3f4c3d33f40f100c3c30f0330f1
noncomputable def c2149tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3ffc3303ff033cf08fc2ff08c33
noncomputable def c2149t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c2149tl c2149tr
noncomputable def c2149S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2149t⟩
theorem c2149tl_closed : every (GhostNGram.checkLocal c2149M c2149S 1) c2149tl.values = true := by
  decide +kernel
theorem c2149tr_closed : every (GhostNGram.checkLocal c2149M c2149S 1) c2149tr.values = true := by
  decide +kernel
theorem c2149t_closed : every (GhostNGram.checkLocal c2149M c2149S 1) c2149t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c2149tl c2149tr (by decide +kernel) c2149tl_closed c2149tr_closed
noncomputable def c2149 : VerifiedNonhalting4 := ⟨c2149M,
  GhostNGram.check_neverHalts c2149M c2149S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2149t_closed)⟩
noncomputable def c2150M : Machine 4 := unpackMachine4 16576735297
noncomputable def c2150t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fff0ffcffff3cf03333cc0fff3f4c3d33f7c0c00c3c3003c43c2
noncomputable def c2150S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2150t⟩
theorem c2150t_closed : every (GhostNGram.checkLocal c2150M c2150S 1) c2150t.values = true := by
  decide +kernel
noncomputable def c2150 : VerifiedNonhalting4 := ⟨c2150M,
  GhostNGram.check_neverHalts c2150M c2150S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2150t_closed)⟩
noncomputable def c2151M : Machine 4 := unpackMachine4 15360735337
noncomputable def c2151t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fcc3d33f43c23033c0c00c3c3000300f1
noncomputable def c2151S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2151t⟩
theorem c2151t_closed : every (GhostNGram.checkLocal c2151M c2151S 1) c2151t.values = true := by
  decide +kernel
noncomputable def c2151 : VerifiedNonhalting4 := ⟨c2151M,
  GhostNGram.check_neverHalts c2151M c2151S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2151t_closed)⟩
noncomputable def c2152M : Machine 4 := unpackMachine4 15360735357
noncomputable def c2152t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fccfd0f080f100c3c30f030c3d
noncomputable def c2152S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2152t⟩
theorem c2152t_closed : every (GhostNGram.checkLocal c2152M c2152S 1) c2152t.values = true := by
  decide +kernel
noncomputable def c2152 : VerifiedNonhalting4 := ⟨c2152M,
  GhostNGram.check_neverHalts c2152M c2152S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2152t_closed)⟩
noncomputable def c2153M : Machine 4 := unpackMachine4 15421535377
noncomputable def c2153t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff33f43c230f80f100c3c30f030c3d
noncomputable def c2153S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2153t⟩
theorem c2153t_closed : every (GhostNGram.checkLocal c2153M c2153S 1) c2153t.values = true := by
  decide +kernel
noncomputable def c2153 : VerifiedNonhalting4 := ⟨c2153M,
  GhostNGram.check_neverHalts c2153M c2153S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2153t_closed)⟩
noncomputable def c2154M : Machine 4 := unpackMachine4 15421535397
noncomputable def c2154t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fc3ff0f08cfe30fc0f130f7c0c00c3c30f0c4cfd
noncomputable def c2154S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2154t⟩
theorem c2154t_closed : every (GhostNGram.checkLocal c2154M c2154S 1) c2154t.values = true := by
  decide +kernel
noncomputable def c2154 : VerifiedNonhalting4 := ⟨c2154M,
  GhostNGram.check_neverHalts c2154M c2154S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2154t_closed)⟩
noncomputable def c2155M : Machine 4 := unpackMachine4 15360735437
noncomputable def c2155t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff33f7cfd0f080f100c3c30f0f0c3d
noncomputable def c2155S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2155t⟩
theorem c2155t_closed : every (GhostNGram.checkLocal c2155M c2155S 1) c2155t.values = true := by
  decide +kernel
noncomputable def c2155 : VerifiedNonhalting4 := ⟨c2155M,
  GhostNGram.check_neverHalts c2155M c2155S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2155t_closed)⟩
noncomputable def c2156M : Machine 4 := unpackMachine4 15421535457
noncomputable def c2156t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fff0ffcffff3f83c233f80ff33f40f130f7c3c00c3c30f0c7cfd
noncomputable def c2156S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2156t⟩
theorem c2156t_closed : every (GhostNGram.checkLocal c2156M c2156S 1) c2156t.values = true := by
  decide +kernel
noncomputable def c2156 : VerifiedNonhalting4 := ⟨c2156M,
  GhostNGram.check_neverHalts c2156M c2156S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2156t_closed)⟩
noncomputable def c2157M : Machine 4 := unpackMachine4 15424735477
noncomputable def c2157t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3ff00303fcfc20f0b3c2ff0bcfd30f4cfd03c4030f0c3c3cc3c7c02
noncomputable def c2157S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2157t⟩
theorem c2157t_closed : every (GhostNGram.checkLocal c2157M c2157S 1) c2157t.values = true := by
  decide +kernel
noncomputable def c2157 : VerifiedNonhalting4 := ⟨c2157M,
  GhostNGram.check_neverHalts c2157M c2157S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2157t_closed)⟩
noncomputable def c2158M : Machine 4 := unpackMachine4 15552735477
noncomputable def c2158tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x230f4cfdf3f40f100c3c30f0f30f1
noncomputable def c2158tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3ff00303fffc20f0b3c23f08003
noncomputable def c2158t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c2158tl c2158tr
noncomputable def c2158S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2158t⟩
theorem c2158tl_closed : every (GhostNGram.checkLocal c2158M c2158S 1) c2158tl.values = true := by
  decide +kernel
theorem c2158tr_closed : every (GhostNGram.checkLocal c2158M c2158S 1) c2158tr.values = true := by
  decide +kernel
theorem c2158t_closed : every (GhostNGram.checkLocal c2158M c2158S 1) c2158t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c2158tl c2158tr (by decide +kernel) c2158tl_closed c2158tr_closed
noncomputable def c2158 : VerifiedNonhalting4 := ⟨c2158M,
  GhostNGram.check_neverHalts c2158M c2158S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2158t_closed)⟩
noncomputable def c2159M : Machine 4 := unpackMachine4 15616735477
noncomputable def c2159tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3f4c3d33f40f100c3c30f0f30f1
noncomputable def c2159tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3ff00303fffc20f0b3c23f08003
noncomputable def c2159t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c2159tl c2159tr
noncomputable def c2159S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2159t⟩
theorem c2159tl_closed : every (GhostNGram.checkLocal c2159M c2159S 1) c2159tl.values = true := by
  decide +kernel
theorem c2159tr_closed : every (GhostNGram.checkLocal c2159M c2159S 1) c2159tr.values = true := by
  decide +kernel
theorem c2159t_closed : every (GhostNGram.checkLocal c2159M c2159S 1) c2159t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c2159tl c2159tr (by decide +kernel) c2159tl_closed c2159tr_closed
noncomputable def c2159 : VerifiedNonhalting4 := ⟨c2159M,
  GhostNGram.check_neverHalts c2159M c2159S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2159t_closed)⟩
noncomputable def c2160M : Machine 4 := unpackMachine4 15744735477
noncomputable def c2160t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc00c0fff008cfdf3f43c230f7c3c03c7c3000c0c3030f00fd
noncomputable def c2160S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2160t⟩
theorem c2160t_closed : every (GhostNGram.checkLocal c2160M c2160S 1) c2160t.values = true := by
  decide +kernel
noncomputable def c2160 : VerifiedNonhalting4 := ⟨c2160M,
  GhostNGram.check_neverHalts c2160M c2160S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2160t_closed)⟩
noncomputable def c2161M : Machine 4 := unpackMachine4 15872735477
noncomputable def c2161t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc00c0ff300bc020f08c3d33f7c3c00c3c3003c7cfd
noncomputable def c2161S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2161t⟩
theorem c2161t_closed : every (GhostNGram.checkLocal c2161M c2161S 1) c2161t.values = true := by
  decide +kernel
noncomputable def c2161 : VerifiedNonhalting4 := ⟨c2161M,
  GhostNGram.check_neverHalts c2161M c2161S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2161t_closed)⟩
noncomputable def c2162M : Machine 4 := unpackMachine4 16064735477
noncomputable def c2162tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3f70f130f40fd30f3c3c00c0c30f0c00f1
noncomputable def c2162tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30ffff0b03303ff3c2f3f7c020f08fc2
noncomputable def c2162t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c2162tl c2162tr
noncomputable def c2162S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2162t⟩
theorem c2162tl_closed : every (GhostNGram.checkLocal c2162M c2162S 1) c2162tl.values = true := by
  decide +kernel
theorem c2162tr_closed : every (GhostNGram.checkLocal c2162M c2162S 1) c2162tr.values = true := by
  decide +kernel
theorem c2162t_closed : every (GhostNGram.checkLocal c2162M c2162S 1) c2162t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c2162tl c2162tr (by decide +kernel) c2162tl_closed c2162tr_closed
noncomputable def c2162 : VerifiedNonhalting4 := ⟨c2162M,
  GhostNGram.check_neverHalts c2162M c2162S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2162t_closed)⟩
noncomputable def c2163M : Machine 4 := unpackMachine4 16192735477
noncomputable def c2163tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3f4c3d33f40f100c3c30f0f30f1
noncomputable def c2163tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3ff03303fcfc2f0083c2cf0bfc2
noncomputable def c2163t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c2163tl c2163tr
noncomputable def c2163S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2163t⟩
theorem c2163tl_closed : every (GhostNGram.checkLocal c2163M c2163S 1) c2163tl.values = true := by
  decide +kernel
theorem c2163tr_closed : every (GhostNGram.checkLocal c2163M c2163S 1) c2163tr.values = true := by
  decide +kernel
theorem c2163t_closed : every (GhostNGram.checkLocal c2163M c2163S 1) c2163t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c2163tl c2163tr (by decide +kernel) c2163tl_closed c2163tr_closed
noncomputable def c2163 : VerifiedNonhalting4 := ⟨c2163M,
  GhostNGram.check_neverHalts c2163M c2163S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2163t_closed)⟩
noncomputable def c2164M : Machine 4 := unpackMachine4 16256735477
noncomputable def c2164tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0230f4cfdf3f40f100c3c30f0f30f1
noncomputable def c2164tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3ffc3303ff033cf08fc2ff08c33
noncomputable def c2164t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c2164tl c2164tr
noncomputable def c2164S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2164t⟩
theorem c2164tl_closed : every (GhostNGram.checkLocal c2164M c2164S 1) c2164tl.values = true := by
  decide +kernel
theorem c2164tr_closed : every (GhostNGram.checkLocal c2164M c2164S 1) c2164tr.values = true := by
  decide +kernel
theorem c2164t_closed : every (GhostNGram.checkLocal c2164M c2164S 1) c2164t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c2164tl c2164tr (by decide +kernel) c2164tl_closed c2164tr_closed
noncomputable def c2164 : VerifiedNonhalting4 := ⟨c2164M,
  GhostNGram.check_neverHalts c2164M c2164S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2164t_closed)⟩
noncomputable def c2165M : Machine 4 := unpackMachine4 16576735477
noncomputable def c2165t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfffc3ff3fffcf3c0cccf303ffc0233f7cfd03c4030f0c3c3c30f43c2
noncomputable def c2165S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2165t⟩
theorem c2165t_closed : every (GhostNGram.checkLocal c2165M c2165S 1) c2165t.values = true := by
  decide +kernel
noncomputable def c2165 : VerifiedNonhalting4 := ⟨c2165M,
  GhostNGram.check_neverHalts c2165M c2165S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2165t_closed)⟩
noncomputable def c2166M : Machine 4 := unpackMachine4 15552735497
noncomputable def c2166tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x230f4cfdf3f40f100c3c30f0f30f1
noncomputable def c2166tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3ffc0303fffc20f0b3c23f08003
noncomputable def c2166t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12290) c2166tl c2166tr
noncomputable def c2166S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2166t⟩
theorem c2166tl_closed : every (GhostNGram.checkLocal c2166M c2166S 1) c2166tl.values = true := by
  decide +kernel
theorem c2166tr_closed : every (GhostNGram.checkLocal c2166M c2166S 1) c2166tr.values = true := by
  decide +kernel
theorem c2166t_closed : every (GhostNGram.checkLocal c2166M c2166S 1) c2166t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12290) c2166tl c2166tr (by decide +kernel) c2166tl_closed c2166tr_closed
noncomputable def c2166 : VerifiedNonhalting4 := ⟨c2166M,
  GhostNGram.check_neverHalts c2166M c2166S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2166t_closed)⟩
noncomputable def c2167M : Machine 4 := unpackMachine4 15616735497
noncomputable def c2167tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3f4c3d33f40f100c3c30f0f30f1
noncomputable def c2167tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3ffc0303fc003cf08fc2ff0b003
noncomputable def c2167t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c2167tl c2167tr
noncomputable def c2167S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2167t⟩
theorem c2167tl_closed : every (GhostNGram.checkLocal c2167M c2167S 1) c2167tl.values = true := by
  decide +kernel
theorem c2167tr_closed : every (GhostNGram.checkLocal c2167M c2167S 1) c2167tr.values = true := by
  decide +kernel
theorem c2167t_closed : every (GhostNGram.checkLocal c2167M c2167S 1) c2167t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c2167tl c2167tr (by decide +kernel) c2167tl_closed c2167tr_closed
noncomputable def c2167 : VerifiedNonhalting4 := ⟨c2167M,
  GhostNGram.check_neverHalts c2167M c2167S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2167t_closed)⟩
noncomputable def c2168M : Machine 4 := unpackMachine4 15744735497
noncomputable def c2168t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c0303fccfdf3f43c2f0f00f100c3c3030f0c3d
noncomputable def c2168S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2168t⟩
theorem c2168t_closed : every (GhostNGram.checkLocal c2168M c2168S 1) c2168t.values = true := by
  decide +kernel
noncomputable def c2168 : VerifiedNonhalting4 := ⟨c2168M,
  GhostNGram.check_neverHalts c2168M c2168S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2168t_closed)⟩
noncomputable def c2169M : Machine 4 := unpackMachine4 15808735497
noncomputable def c2169t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c0303fccfdf3f43c203c4c3d00c3c30f0f3c3d
noncomputable def c2169S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2169t⟩
theorem c2169t_closed : every (GhostNGram.checkLocal c2169M c2169S 1) c2169t.values = true := by
  decide +kernel
noncomputable def c2169 : VerifiedNonhalting4 := ⟨c2169M,
  GhostNGram.check_neverHalts c2169M c2169S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2169t_closed)⟩
noncomputable def c2170M : Machine 4 := unpackMachine4 16064735497
noncomputable def c2170t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ffcfd0f0bc3303c4c3d00c3c30f0f0cfd
noncomputable def c2170S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2170t⟩
theorem c2170t_closed : every (GhostNGram.checkLocal c2170M c2170S 1) c2170t.values = true := by
  decide +kernel
noncomputable def c2170 : VerifiedNonhalting4 := ⟨c2170M,
  GhostNGram.check_neverHalts c2170M c2170S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2170t_closed)⟩
noncomputable def c2171M : Machine 4 := unpackMachine4 16192735497
noncomputable def c2171tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0230f4cfdf3f40f100c3c30f0f30f1
noncomputable def c2171tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3ffc3303fffc20f0b3c23f0b033
noncomputable def c2171t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c2171tl c2171tr
noncomputable def c2171S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2171t⟩
theorem c2171tl_closed : every (GhostNGram.checkLocal c2171M c2171S 1) c2171tl.values = true := by
  decide +kernel
theorem c2171tr_closed : every (GhostNGram.checkLocal c2171M c2171S 1) c2171tr.values = true := by
  decide +kernel
theorem c2171t_closed : every (GhostNGram.checkLocal c2171M c2171S 1) c2171t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c2171tl c2171tr (by decide +kernel) c2171tl_closed c2171tr_closed
noncomputable def c2171 : VerifiedNonhalting4 := ⟨c2171M,
  GhostNGram.check_neverHalts c2171M c2171S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2171t_closed)⟩
noncomputable def c2172M : Machine 4 := unpackMachine4 16256735497
noncomputable def c2172t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ffcfd0f0bc3303c4c3d00c3c30f0f0cfd
noncomputable def c2172S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2172t⟩
theorem c2172t_closed : every (GhostNGram.checkLocal c2172M c2172S 1) c2172t.values = true := by
  decide +kernel
noncomputable def c2172 : VerifiedNonhalting4 := ⟨c2172M,
  GhostNGram.check_neverHalts c2172M c2172S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2172t_closed)⟩
noncomputable def c2173M : Machine 4 := unpackMachine4 16448735497
noncomputable def c2173t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ffcfd0f0bc3303c4c3d00c3c30f0f0cfd
noncomputable def c2173S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2173t⟩
theorem c2173t_closed : every (GhostNGram.checkLocal c2173M c2173S 1) c2173t.values = true := by
  decide +kernel
noncomputable def c2173 : VerifiedNonhalting4 := ⟨c2173M,
  GhostNGram.check_neverHalts c2173M c2173S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2173t_closed)⟩
noncomputable def c2174M : Machine 4 := unpackMachine4 16576735497
noncomputable def c2174t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfff3ffc33f3f43c203fcc3df0f7c3c00c3c3003c4cfd
noncomputable def c2174S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2174t⟩
theorem c2174t_closed : every (GhostNGram.checkLocal c2174M c2174S 1) c2174t.values = true := by
  decide +kernel
noncomputable def c2174 : VerifiedNonhalting4 := ⟨c2174M,
  GhostNGram.check_neverHalts c2174M c2174S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2174t_closed)⟩
noncomputable def c2175M : Machine 4 := unpackMachine4 15360735537
noncomputable def c2175tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ff3cfc0ff3c3c00c3c300fc0cfc
noncomputable def c2175tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffc3c203fccfd03c43f130f4ffd
noncomputable def c2175t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c2175tl c2175tr
noncomputable def c2175S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2175t⟩
theorem c2175tl_closed : every (GhostNGram.checkLocal c2175M c2175S 1) c2175tl.values = true := by
  decide +kernel
theorem c2175tr_closed : every (GhostNGram.checkLocal c2175M c2175S 1) c2175tr.values = true := by
  decide +kernel
theorem c2175t_closed : every (GhostNGram.checkLocal c2175M c2175S 1) c2175t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c2175tl c2175tr (by decide +kernel) c2175tl_closed c2175tr_closed
noncomputable def c2175 : VerifiedNonhalting4 := ⟨c2175M,
  GhostNGram.check_neverHalts c2175M c2175S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2175t_closed)⟩
noncomputable def c2176M : Machine 4 := unpackMachine4 15360735557
noncomputable def c2176t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fccfd0f080f100c3c30f0f0c3d
noncomputable def c2176S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2176t⟩
theorem c2176t_closed : every (GhostNGram.checkLocal c2176M c2176S 1) c2176t.values = true := by
  decide +kernel
noncomputable def c2176 : VerifiedNonhalting4 := ⟨c2176M,
  GhostNGram.check_neverHalts c2176M c2176S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2176t_closed)⟩
noncomputable def c2177M : Machine 4 := unpackMachine4 15421535577
noncomputable def c2177t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffc3c233f80ff03c4c3d00c3c30f0f0cfd
noncomputable def c2177S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2177t⟩
theorem c2177t_closed : every (GhostNGram.checkLocal c2177M c2177S 1) c2177t.values = true := by
  decide +kernel
noncomputable def c2177 : VerifiedNonhalting4 := ⟨c2177M,
  GhostNGram.check_neverHalts c2177M c2177S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2177t_closed)⟩
noncomputable def c2178M : Machine 4 := unpackMachine4 15360735597
noncomputable def c2178t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ffcfff3f43c203fcc3df0f7c3c00c3c3003c4cfd
noncomputable def c2178S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2178t⟩
theorem c2178t_closed : every (GhostNGram.checkLocal c2178M c2178S 1) c2178t.values = true := by
  decide +kernel
noncomputable def c2178 : VerifiedNonhalting4 := ⟨c2178M,
  GhostNGram.check_neverHalts c2178M c2178S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2178t_closed)⟩
noncomputable def c2179M : Machine 4 := unpackMachine4 15434343217
noncomputable def c2179t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ff0ff3338fc2c0380030f08c3d00080f100c3c31c3c73c2
noncomputable def c2179S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2179t⟩
theorem c2179t_closed : every (GhostNGram.checkLocal c2179M c2179S 1) c2179t.values = true := by
  decide +kernel
noncomputable def c2179 : VerifiedNonhalting4 := ⟨c2179M,
  GhostNGram.check_neverHalts c2179M c2179S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2179t_closed)⟩
noncomputable def c2180M : Machine 4 := unpackMachine4 16074343217
noncomputable def c2180tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3f4c3d03f40f100c0c30f0c70f1
noncomputable def c2180tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3fc03303ff00e0f0b3c23f08cce
noncomputable def c2180t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 2) c2180tl c2180tr
noncomputable def c2180S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2180t⟩
theorem c2180tl_closed : every (GhostNGram.checkLocal c2180M c2180S 1) c2180tl.values = true := by
  decide +kernel
theorem c2180tr_closed : every (GhostNGram.checkLocal c2180M c2180S 1) c2180tr.values = true := by
  decide +kernel
theorem c2180t_closed : every (GhostNGram.checkLocal c2180M c2180S 1) c2180t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 2) c2180tl c2180tr (by decide +kernel) c2180tl_closed c2180tr_closed
noncomputable def c2180 : VerifiedNonhalting4 := ⟨c2180M,
  GhostNGram.check_neverHalts c2180M c2180S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2180t_closed)⟩
noncomputable def c2181M : Machine 4 := unpackMachine4 15379943277
noncomputable def c2181tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0c4f313c33f0c30c7f300c3333000c03303cc330c
noncomputable def c2181tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f3d03f4c3df0f4f3df3c4ff103c70f133c7ff1
noncomputable def c2181tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16177) c2181tll c2181tlr
noncomputable def c2181trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33b0cecf08fc2ff080c2c308ffd33f7cfdfff43c2
noncomputable def c2181trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffcffc33f03ff0ff3f3bfcef3383cecf3803f
noncomputable def c2181tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3278) c2181trl c2181trr
noncomputable def c2181t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c2181tl c2181tr
noncomputable def c2181S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c2181t⟩
theorem c2181tll_closed : every (GhostNGram.checkLocal c2181M c2181S 1) c2181tll.values = true := by
  decide +kernel
theorem c2181tlr_closed : every (GhostNGram.checkLocal c2181M c2181S 1) c2181tlr.values = true := by
  decide +kernel
theorem c2181tl_closed : every (GhostNGram.checkLocal c2181M c2181S 1) c2181tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16177) c2181tll c2181tlr (by decide +kernel) c2181tll_closed c2181tlr_closed
theorem c2181trl_closed : every (GhostNGram.checkLocal c2181M c2181S 1) c2181trl.values = true := by
  decide +kernel
theorem c2181trr_closed : every (GhostNGram.checkLocal c2181M c2181S 1) c2181trr.values = true := by
  decide +kernel
theorem c2181tr_closed : every (GhostNGram.checkLocal c2181M c2181S 1) c2181tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3278) c2181trl c2181trr (by decide +kernel) c2181trl_closed c2181trr_closed
theorem c2181t_closed : every (GhostNGram.checkLocal c2181M c2181S 1) c2181t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c2181tl c2181tr (by decide +kernel) c2181tl_closed c2181tr_closed
noncomputable def c2181 : VerifiedNonhalting4 := ⟨c2181M,
  GhostNGram.check_neverHalts c2181M c2181S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2181t_closed)⟩
noncomputable def c2182M : Machine 4 := unpackMachine4 15379943477
noncomputable def c2182tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0c4f313cf3f3c30c7f300cf333000c03303cc333c
noncomputable def c2182tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f3d03f4c3df0f4f3df3c4ff103c70f133c7ff1
noncomputable def c2182tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16177) c2182tll c2182tlr
noncomputable def c2182trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33b0cecf08fc2ff08cc2f308ffd33f7cfdfff43c2
noncomputable def c2182trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffcfff33f03ff0ff3f3bfcef3383cecf3b03f
noncomputable def c2182tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3278) c2182trl c2182trr
noncomputable def c2182t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c2182tl c2182tr
noncomputable def c2182S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c2182t⟩
theorem c2182tll_closed : every (GhostNGram.checkLocal c2182M c2182S 1) c2182tll.values = true := by
  decide +kernel
theorem c2182tlr_closed : every (GhostNGram.checkLocal c2182M c2182S 1) c2182tlr.values = true := by
  decide +kernel
theorem c2182tl_closed : every (GhostNGram.checkLocal c2182M c2182S 1) c2182tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16177) c2182tll c2182tlr (by decide +kernel) c2182tll_closed c2182tlr_closed
theorem c2182trl_closed : every (GhostNGram.checkLocal c2182M c2182S 1) c2182trl.values = true := by
  decide +kernel
theorem c2182trr_closed : every (GhostNGram.checkLocal c2182M c2182S 1) c2182trr.values = true := by
  decide +kernel
theorem c2182tr_closed : every (GhostNGram.checkLocal c2182M c2182S 1) c2182tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3278) c2182trl c2182trr (by decide +kernel) c2182trl_closed c2182trr_closed
theorem c2182t_closed : every (GhostNGram.checkLocal c2182M c2182S 1) c2182t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c2182tl c2182tr (by decide +kernel) c2182tl_closed c2182tr_closed
noncomputable def c2182 : VerifiedNonhalting4 := ⟨c2182M,
  GhostNGram.check_neverHalts c2182M c2182S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2182t_closed)⟩
noncomputable def c2183M : Machine 4 := unpackMachine4 15450343217
noncomputable def c2183tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c7f3103c43f000c033003c3c31
noncomputable def c2183tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ff4cfdf3f4f3dffc4c3df0f7f3d
noncomputable def c2183tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c2183tll c2183tlr
noncomputable def c2183tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffc30303fffcef338fce000ff0e0c38f0e30380020f0800ef038cce
noncomputable def c2183t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c2183tl c2183tr
noncomputable def c2183S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2183t⟩
theorem c2183tll_closed : every (GhostNGram.checkLocal c2183M c2183S 1) c2183tll.values = true := by
  decide +kernel
theorem c2183tlr_closed : every (GhostNGram.checkLocal c2183M c2183S 1) c2183tlr.values = true := by
  decide +kernel
theorem c2183tl_closed : every (GhostNGram.checkLocal c2183M c2183S 1) c2183tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c2183tll c2183tlr (by decide +kernel) c2183tll_closed c2183tlr_closed
theorem c2183tr_closed : every (GhostNGram.checkLocal c2183M c2183S 1) c2183tr.values = true := by
  decide +kernel
theorem c2183t_closed : every (GhostNGram.checkLocal c2183M c2183S 1) c2183t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c2183tl c2183tr (by decide +kernel) c2183tl_closed c2183tr_closed
noncomputable def c2183 : VerifiedNonhalting4 := ⟨c2183M,
  GhostNGram.check_neverHalts c2183M c2183S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2183t_closed)⟩
noncomputable def c2184M : Machine 4 := unpackMachine4 16090343217
noncomputable def c2184tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf1f0c7f3103c4cf000c0c303cc0ff0
noncomputable def c2184tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff4cfdf3f7f3d30f7c3d3cf40fd
noncomputable def c2184tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c2184tll c2184tlr
noncomputable def c2184trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c3bc0e0c3800efff40020f08c0e
noncomputable def c2184trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffc33303fffce333bcce3f38033
noncomputable def c2184tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16142) c2184trl c2184trr
noncomputable def c2184t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c2184tl c2184tr
noncomputable def c2184S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2184t⟩
theorem c2184tll_closed : every (GhostNGram.checkLocal c2184M c2184S 1) c2184tll.values = true := by
  decide +kernel
theorem c2184tlr_closed : every (GhostNGram.checkLocal c2184M c2184S 1) c2184tlr.values = true := by
  decide +kernel
theorem c2184tl_closed : every (GhostNGram.checkLocal c2184M c2184S 1) c2184tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c2184tll c2184tlr (by decide +kernel) c2184tll_closed c2184tlr_closed
theorem c2184trl_closed : every (GhostNGram.checkLocal c2184M c2184S 1) c2184trl.values = true := by
  decide +kernel
theorem c2184trr_closed : every (GhostNGram.checkLocal c2184M c2184S 1) c2184trr.values = true := by
  decide +kernel
theorem c2184tr_closed : every (GhostNGram.checkLocal c2184M c2184S 1) c2184tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16142) c2184trl c2184trr (by decide +kernel) c2184trl_closed c2184trr_closed
theorem c2184t_closed : every (GhostNGram.checkLocal c2184M c2184S 1) c2184t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c2184tl c2184tr (by decide +kernel) c2184tl_closed c2184tr_closed
noncomputable def c2184 : VerifiedNonhalting4 := ⟨c2184M,
  GhostNGram.check_neverHalts c2184M c2184S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2184t_closed)⟩
noncomputable def c2185M : Machine 4 := unpackMachine4 15773543217
noncomputable def c2185tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33f7cfd3cf4c3df0f7f3d3fc4cf1f3c7f3100c3c3103c7ff1
noncomputable def c2185tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xff0ffcf3f0c0c33ffcfc3ce3f38ccefff43c2f33bfce
noncomputable def c2185t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c2185tl c2185tr
noncomputable def c2185S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2185t⟩
theorem c2185tl_closed : every (GhostNGram.checkLocal c2185M c2185S 1) c2185tl.values = true := by
  decide +kernel
theorem c2185tr_closed : every (GhostNGram.checkLocal c2185M c2185S 1) c2185tr.values = true := by
  decide +kernel
theorem c2185t_closed : every (GhostNGram.checkLocal c2185M c2185S 1) c2185t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c2185tl c2185tr (by decide +kernel) c2185tl_closed c2185tr_closed
noncomputable def c2185 : VerifiedNonhalting4 := ⟨c2185M,
  GhostNGram.check_neverHalts c2185M c2185S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2185t_closed)⟩
noncomputable def c2186M : Machine 4 := unpackMachine4 16413543217
noncomputable def c2186tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcfd3cf7f3d30f4ff1ffc7c3df3c40f133c7c3100c00f0fcc43f1
noncomputable def c2186tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fc3ff3cfc3330cfff3f3f3bcce0f383c23ff7ffd333bfce
noncomputable def c2186t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c2186tl c2186tr
noncomputable def c2186S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2186t⟩
theorem c2186tl_closed : every (GhostNGram.checkLocal c2186M c2186S 1) c2186tl.values = true := by
  decide +kernel
theorem c2186tr_closed : every (GhostNGram.checkLocal c2186M c2186S 1) c2186tr.values = true := by
  decide +kernel
theorem c2186t_closed : every (GhostNGram.checkLocal c2186M c2186S 1) c2186t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c2186tl c2186tr (by decide +kernel) c2186tl_closed c2186tr_closed
noncomputable def c2186 : VerifiedNonhalting4 := ⟨c2186M,
  GhostNGram.check_neverHalts c2186M c2186S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2186t_closed)⟩
noncomputable def c2187M : Machine 4 := unpackMachine4 15466343217
noncomputable def c2187t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3ff00303fccfeff0bc3ef3fb3c2f0083c2c3c4030f0c40f130f4fc2
noncomputable def c2187S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2187t⟩
theorem c2187t_closed : every (GhostNGram.checkLocal c2187M c2187S 1) c2187t.values = true := by
  decide +kernel
noncomputable def c2187 : VerifiedNonhalting4 := ⟨c2187M,
  GhostNGram.check_neverHalts c2187M c2187S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2187t_closed)⟩
noncomputable def c2188M : Machine 4 := unpackMachine4 16106343217
noncomputable def c2188tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0230f40fdc3f40f100c0c30f0c70f1
noncomputable def c2188tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30fff3fb03303ffc3ecf08fc2ff08cfe
noncomputable def c2188t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c2188tl c2188tr
noncomputable def c2188S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2188t⟩
theorem c2188tl_closed : every (GhostNGram.checkLocal c2188M c2188S 1) c2188tl.values = true := by
  decide +kernel
theorem c2188tr_closed : every (GhostNGram.checkLocal c2188M c2188S 1) c2188tr.values = true := by
  decide +kernel
theorem c2188t_closed : every (GhostNGram.checkLocal c2188M c2188S 1) c2188t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c2188tl c2188tr (by decide +kernel) c2188tl_closed c2188tr_closed
noncomputable def c2188 : VerifiedNonhalting4 := ⟨c2188M,
  GhostNGram.check_neverHalts c2188M c2188S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2188t_closed)⟩
noncomputable def c2189M : Machine 4 := unpackMachine4 15421543217
noncomputable def c2189t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ffffff03fccfef3f83fff3f7c3d33f40f100c3c3130f43c2
noncomputable def c2189S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2189t⟩
theorem c2189t_closed : every (GhostNGram.checkLocal c2189M c2189S 1) c2189t.values = true := by
  decide +kernel
noncomputable def c2189 : VerifiedNonhalting4 := ⟨c2189M,
  GhostNGram.check_neverHalts c2189M c2189S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2189t_closed)⟩
noncomputable def c2190M : Machine 4 := unpackMachine4 15424751217
noncomputable def c2190t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ff0ff3f0bfc2c00fc020f0b0f100c00f130f73c2
noncomputable def c2190S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2190t⟩
theorem c2190t_closed : every (GhostNGram.checkLocal c2190M c2190S 1) c2190t.values = true := by
  decide +kernel
noncomputable def c2190 : VerifiedNonhalting4 := ⟨c2190M,
  GhostNGram.check_neverHalts c2190M c2190S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2190t_closed)⟩
noncomputable def c2191M : Machine 4 := unpackMachine4 15552751217
noncomputable def c2191t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ff0ff000cfc2ff0b0030f08002f00b0f100c00f130f73c2
noncomputable def c2191S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2191t⟩
theorem c2191t_closed : every (GhostNGram.checkLocal c2191M c2191S 1) c2191t.values = true := by
  decide +kernel
noncomputable def c2191 : VerifiedNonhalting4 := ⟨c2191M,
  GhostNGram.check_neverHalts c2191M c2191S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2191t_closed)⟩
noncomputable def c2192M : Machine 4 := unpackMachine4 15616751217
noncomputable def c2192t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffc3fc0033f0bfc2c00fc020f0b0f100c00f130f73c2
noncomputable def c2192S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2192t⟩
theorem c2192t_closed : every (GhostNGram.checkLocal c2192M c2192S 1) c2192t.values = true := by
  decide +kernel
noncomputable def c2192 : VerifiedNonhalting4 := ⟨c2192M,
  GhostNGram.check_neverHalts c2192M c2192S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2192t_closed)⟩
noncomputable def c2193M : Machine 4 := unpackMachine4 15773551217
noncomputable def c2193tll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 8 0x63d97962c3400007960c5010063c00002c3463cb659695700000000000c00000065e5830018f2c0008546000000000c501
noncomputable def c2193tlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 8 0x160c5180863cb000006020000000c5180801a1008659790063d969544b463d30002193118f4d965a64c401a165a65979
noncomputable def c2193tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 1713700688173) c2193tll c2193tlr
noncomputable def c2193tr : GhostNGram.LocalTree 4 := unpackTree4 3 6 5 16 0x3cb71a65969ec018f65a313473cb70865969ec00066997a13f00001965e586c00062197a13f0063c020c4d1c00060000cf1700019a6597a18f2c60000080318f2d965e7168018f65a65e4e18f440008315863d165968c560001886597a1800067960cf17
noncomputable def c2193t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 1713700757070) c2193tl c2193tr
noncomputable def c2193S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 6 0x1965e65969969969964865900865979600021e5830000c0000), (unpackWindows 4 3 6 0x63c63cb000180000), c2193t⟩
theorem c2193tll_closed : every (GhostNGram.checkLocal c2193M c2193S 2) c2193tll.values = true := by
  decide +kernel
theorem c2193tlr_closed : every (GhostNGram.checkLocal c2193M c2193S 2) c2193tlr.values = true := by
  decide +kernel
theorem c2193tl_closed : every (GhostNGram.checkLocal c2193M c2193S 2) c2193tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 1713700688173) c2193tll c2193tlr (by decide +kernel) c2193tll_closed c2193tlr_closed
theorem c2193tr_closed : every (GhostNGram.checkLocal c2193M c2193S 2) c2193tr.values = true := by
  decide +kernel
theorem c2193t_closed : every (GhostNGram.checkLocal c2193M c2193S 2) c2193t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 1713700757070) c2193tl c2193tr (by decide +kernel) c2193tl_closed c2193tr_closed
noncomputable def c2193 : VerifiedNonhalting4 := ⟨c2193M,
  GhostNGram.check_neverHalts c2193M c2193S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2193t_closed)⟩
noncomputable def c2194M : Machine 4 := unpackMachine4 15779951217
noncomputable def c2194t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc00c0ff30fbc020f0bc3e33f4c3d03f7c3000c0c3003c7cfd
noncomputable def c2194S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2194t⟩
theorem c2194t_closed : every (GhostNGram.checkLocal c2194M c2194S 1) c2194t.values = true := by
  decide +kernel
noncomputable def c2194 : VerifiedNonhalting4 := ⟨c2194M,
  GhostNGram.check_neverHalts c2194M c2194S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2194t_closed)⟩
noncomputable def c2195M : Machine 4 := unpackMachine4 15805551217
noncomputable def c2195tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33f7c3d03f40f100c0c30f0c0c3d
noncomputable def c2195tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3fc0ff33ffc3ef0083c230fb003
noncomputable def c2195t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c2195tl c2195tr
noncomputable def c2195S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2195t⟩
theorem c2195tl_closed : every (GhostNGram.checkLocal c2195M c2195S 1) c2195tl.values = true := by
  decide +kernel
theorem c2195tr_closed : every (GhostNGram.checkLocal c2195M c2195S 1) c2195tr.values = true := by
  decide +kernel
theorem c2195t_closed : every (GhostNGram.checkLocal c2195M c2195S 1) c2195t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c2195tl c2195tr (by decide +kernel) c2195tl_closed c2195tr_closed
noncomputable def c2195 : VerifiedNonhalting4 := ⟨c2195M,
  GhostNGram.check_neverHalts c2195M c2195S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2195t_closed)⟩
noncomputable def c2196M : Machine 4 := unpackMachine4 15872751217
noncomputable def c2196t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc3c2c00cc0200c00f130f7c02
noncomputable def c2196S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2196t⟩
theorem c2196t_closed : every (GhostNGram.checkLocal c2196M c2196S 1) c2196t.values = true := by
  decide +kernel
noncomputable def c2196 : VerifiedNonhalting4 := ⟨c2196M,
  GhostNGram.check_neverHalts c2196M c2196S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2196t_closed)⟩
noncomputable def c2197M : Machine 4 := unpackMachine4 16071151217
noncomputable def c2197tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x300bc0230f40fdc3f40f1c3c703100c0c3030c403d
noncomputable def c2197tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ff0ffc33b033c0fffc2303b3c2f3083c23f080ce
noncomputable def c2197t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3266) c2197tl c2197tr
noncomputable def c2197S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2197t⟩
theorem c2197tl_closed : every (GhostNGram.checkLocal c2197M c2197S 1) c2197tl.values = true := by
  decide +kernel
theorem c2197tr_closed : every (GhostNGram.checkLocal c2197M c2197S 1) c2197tr.values = true := by
  decide +kernel
theorem c2197t_closed : every (GhostNGram.checkLocal c2197M c2197S 1) c2197t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3266) c2197tl c2197tr (by decide +kernel) c2197tl_closed c2197tr_closed
noncomputable def c2197 : VerifiedNonhalting4 := ⟨c2197M,
  GhostNGram.check_neverHalts c2197M c2197S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2197t_closed)⟩
noncomputable def c2198M : Machine 4 := unpackMachine4 16074351217
noncomputable def c2198tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0203f70fdc00b0f100c0c3003c4c3d
noncomputable def c2198tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3ff03303fcc0ecf08fc2ff08033
noncomputable def c2198t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c2198tl c2198tr
noncomputable def c2198S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2198t⟩
theorem c2198tl_closed : every (GhostNGram.checkLocal c2198M c2198S 1) c2198tl.values = true := by
  decide +kernel
theorem c2198tr_closed : every (GhostNGram.checkLocal c2198M c2198S 1) c2198tr.values = true := by
  decide +kernel
theorem c2198t_closed : every (GhostNGram.checkLocal c2198M c2198S 1) c2198t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c2198tl c2198tr (by decide +kernel) c2198tl_closed c2198tr_closed
noncomputable def c2198 : VerifiedNonhalting4 := ⟨c2198M,
  GhostNGram.check_neverHalts c2198M c2198S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2198t_closed)⟩
noncomputable def c2199M : Machine 4 := unpackMachine4 16077551217
noncomputable def c2199t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3ff03303fffc2cf08fc2303bc0203f70fdc3c403030c00f130f43c2
noncomputable def c2199S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2199t⟩
theorem c2199t_closed : every (GhostNGram.checkLocal c2199M c2199S 1) c2199t.values = true := by
  decide +kernel
noncomputable def c2199 : VerifiedNonhalting4 := ⟨c2199M,
  GhostNGram.check_neverHalts c2199M c2199S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2199t_closed)⟩
noncomputable def c2200M : Machine 4 := unpackMachine4 16087151217
noncomputable def c2200tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30fdc0f4c3d03f70f100c0c3003c403d
noncomputable def c2200tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30ff303b03303fcfc2f0083c2cf0bfc2
noncomputable def c2200t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c2200tl c2200tr
noncomputable def c2200S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2200t⟩
theorem c2200tl_closed : every (GhostNGram.checkLocal c2200M c2200S 1) c2200tl.values = true := by
  decide +kernel
theorem c2200tr_closed : every (GhostNGram.checkLocal c2200M c2200S 1) c2200tr.values = true := by
  decide +kernel
theorem c2200t_closed : every (GhostNGram.checkLocal c2200M c2200S 1) c2200t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c2200tl c2200tr (by decide +kernel) c2200tl_closed c2200tr_closed
noncomputable def c2200 : VerifiedNonhalting4 := ⟨c2200M,
  GhostNGram.check_neverHalts c2200M c2200S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2200t_closed)⟩
noncomputable def c2201M : Machine 4 := unpackMachine4 16090351217
noncomputable def c2201tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc02f00b0fd000b002c3c4c3d00c0c3003c40fd
noncomputable def c2201tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3fc033c0cc0ff003b00ecf08fc2ff08c0e
noncomputable def c2201t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c2201tl c2201tr
noncomputable def c2201S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2201t⟩
theorem c2201tl_closed : every (GhostNGram.checkLocal c2201M c2201S 1) c2201tl.values = true := by
  decide +kernel
theorem c2201tr_closed : every (GhostNGram.checkLocal c2201M c2201S 1) c2201tr.values = true := by
  decide +kernel
theorem c2201t_closed : every (GhostNGram.checkLocal c2201M c2201S 1) c2201t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c2201tl c2201tr (by decide +kernel) c2201tl_closed c2201tr_closed
noncomputable def c2201 : VerifiedNonhalting4 := ⟨c2201M,
  GhostNGram.check_neverHalts c2201M c2201S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2201t_closed)⟩
noncomputable def c2202M : Machine 4 := unpackMachine4 16093551217
noncomputable def c2202tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cf13fc70f1f0c40f133c4ff0ffc0cf000c0c30f3c0c31
noncomputable def c2202tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfc2ff083c2fff7c02cf083fdcff70fd30f40fd33f4ffd
noncomputable def c2202tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c2202tll c2202tlr
noncomputable def c2202trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33333ccf0333f3bfce0ccfcce0f3b0cef0380ce333b3ce
noncomputable def c2202trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfff3fffcfc0ffc3fc33fccfcc3f00ff03ff0fcf3f
noncomputable def c2202tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16179) c2202trl c2202trr
noncomputable def c2202t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c2202tl c2202tr
noncomputable def c2202S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2202t⟩
theorem c2202tll_closed : every (GhostNGram.checkLocal c2202M c2202S 1) c2202tll.values = true := by
  decide +kernel
theorem c2202tlr_closed : every (GhostNGram.checkLocal c2202M c2202S 1) c2202tlr.values = true := by
  decide +kernel
theorem c2202tl_closed : every (GhostNGram.checkLocal c2202M c2202S 1) c2202tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c2202tll c2202tlr (by decide +kernel) c2202tll_closed c2202tlr_closed
theorem c2202trl_closed : every (GhostNGram.checkLocal c2202M c2202S 1) c2202trl.values = true := by
  decide +kernel
theorem c2202trr_closed : every (GhostNGram.checkLocal c2202M c2202S 1) c2202trr.values = true := by
  decide +kernel
theorem c2202tr_closed : every (GhostNGram.checkLocal c2202M c2202S 1) c2202tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16179) c2202trl c2202trr (by decide +kernel) c2202trl_closed c2202trr_closed
theorem c2202t_closed : every (GhostNGram.checkLocal c2202M c2202S 1) c2202t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c2202tl c2202tr (by decide +kernel) c2202tl_closed c2202tr_closed
noncomputable def c2202 : VerifiedNonhalting4 := ⟨c2202M,
  GhostNGram.check_neverHalts c2202M c2202S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2202t_closed)⟩
noncomputable def c2203M : Machine 4 := unpackMachine4 16099951217
noncomputable def c2203tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3f40fdc3f4cfd03c70f100c0c30f0c0c3d
noncomputable def c2203tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30fff0fb03303fffc20f0b3c23f08c3e
noncomputable def c2203t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c2203tl c2203tr
noncomputable def c2203S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2203t⟩
theorem c2203tl_closed : every (GhostNGram.checkLocal c2203M c2203S 1) c2203tl.values = true := by
  decide +kernel
theorem c2203tr_closed : every (GhostNGram.checkLocal c2203M c2203S 1) c2203tr.values = true := by
  decide +kernel
theorem c2203t_closed : every (GhostNGram.checkLocal c2203M c2203S 1) c2203t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c2203tl c2203tr (by decide +kernel) c2203tl_closed c2203tr_closed
noncomputable def c2203 : VerifiedNonhalting4 := ⟨c2203M,
  GhostNGram.check_neverHalts c2203M c2203S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2203t_closed)⟩
noncomputable def c2204M : Machine 4 := unpackMachine4 16103151217
noncomputable def c2204tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf00bc3d03f70fd03c70f100c0c30f0c4c3d
noncomputable def c2204tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30fff3fb03303fcc3ecf08fc2ff08cfe
noncomputable def c2204t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c2204tl c2204tr
noncomputable def c2204S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2204t⟩
theorem c2204tl_closed : every (GhostNGram.checkLocal c2204M c2204S 1) c2204tl.values = true := by
  decide +kernel
theorem c2204tr_closed : every (GhostNGram.checkLocal c2204M c2204S 1) c2204tr.values = true := by
  decide +kernel
theorem c2204t_closed : every (GhostNGram.checkLocal c2204M c2204S 1) c2204t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c2204tl c2204tr (by decide +kernel) c2204tl_closed c2204tr_closed
noncomputable def c2204 : VerifiedNonhalting4 := ⟨c2204M,
  GhostNGram.check_neverHalts c2204M c2204S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2204t_closed)⟩
noncomputable def c2205M : Machine 4 := unpackMachine4 16106351217
noncomputable def c2205t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3ff03303fffc2cf08fc230fbc0203f70fdc3c403030c00f130f43c2
noncomputable def c2205S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2205t⟩
theorem c2205t_closed : every (GhostNGram.checkLocal c2205M c2205S 1) c2205t.values = true := by
  decide +kernel
noncomputable def c2205 : VerifiedNonhalting4 := ⟨c2205M,
  GhostNGram.check_neverHalts c2205M c2205S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2205t_closed)⟩
noncomputable def c2206M : Machine 4 := unpackMachine4 16109551217
noncomputable def c2206tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3f40fdc3f4cfd03c70f100c0c30f0c0c3d
noncomputable def c2206tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3ff033f0cc0ffff08c3e0f0b3c23f0bc3e
noncomputable def c2206t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c2206tl c2206tr
noncomputable def c2206S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2206t⟩
theorem c2206tl_closed : every (GhostNGram.checkLocal c2206M c2206S 1) c2206tl.values = true := by
  decide +kernel
theorem c2206tr_closed : every (GhostNGram.checkLocal c2206M c2206S 1) c2206tr.values = true := by
  decide +kernel
theorem c2206t_closed : every (GhostNGram.checkLocal c2206M c2206S 1) c2206t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c2206tl c2206tr (by decide +kernel) c2206tl_closed c2206tr_closed
noncomputable def c2206 : VerifiedNonhalting4 := ⟨c2206M,
  GhostNGram.check_neverHalts c2206M c2206S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2206t_closed)⟩
noncomputable def c2207M : Machine 4 := unpackMachine4 16119151217
noncomputable def c2207t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3ff03303fffc2cf08fc230fbc0203f70fdc3c403030c00f130f43c2
noncomputable def c2207S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2207t⟩
theorem c2207t_closed : every (GhostNGram.checkLocal c2207M c2207S 1) c2207t.values = true := by
  decide +kernel
noncomputable def c2207 : VerifiedNonhalting4 := ⟨c2207M,
  GhostNGram.check_neverHalts c2207M c2207S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2207t_closed)⟩
noncomputable def c2208M : Machine 4 := unpackMachine4 16122351217
noncomputable def c2208tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c203f70fdf00b0f100c0c3003c4c3d
noncomputable def c2208tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3ff03303fc0fe3f0bfc230fb0fe
noncomputable def c2208t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13250) c2208tl c2208tr
noncomputable def c2208S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2208t⟩
theorem c2208tl_closed : every (GhostNGram.checkLocal c2208M c2208S 1) c2208tl.values = true := by
  decide +kernel
theorem c2208tr_closed : every (GhostNGram.checkLocal c2208M c2208S 1) c2208tr.values = true := by
  decide +kernel
theorem c2208t_closed : every (GhostNGram.checkLocal c2208M c2208S 1) c2208t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13250) c2208tl c2208tr (by decide +kernel) c2208tl_closed c2208tr_closed
noncomputable def c2208 : VerifiedNonhalting4 := ⟨c2208M,
  GhostNGram.check_neverHalts c2208M c2208S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2208t_closed)⟩
noncomputable def c2209M : Machine 4 := unpackMachine4 16125551217
noncomputable def c2209t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3ff03303fffc2cf08fc230fbc0203f70fdc3c403030c00f130f43c2
noncomputable def c2209S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2209t⟩
theorem c2209t_closed : every (GhostNGram.checkLocal c2209M c2209S 1) c2209t.values = true := by
  decide +kernel
noncomputable def c2209 : VerifiedNonhalting4 := ⟨c2209M,
  GhostNGram.check_neverHalts c2209M c2209S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2209t_closed)⟩
noncomputable def c2210M : Machine 4 := unpackMachine4 16192751217
noncomputable def c2210t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffc3fffc2cf08fc2c0ccc02f00b0f100c00f130f43c2
noncomputable def c2210S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2210t⟩
theorem c2210t_closed : every (GhostNGram.checkLocal c2210M c2210S 1) c2210t.values = true := by
  decide +kernel
noncomputable def c2210 : VerifiedNonhalting4 := ⟨c2210M,
  GhostNGram.check_neverHalts c2210M c2210S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2210t_closed)⟩
noncomputable def c2211M : Machine 4 := unpackMachine4 16256751217
noncomputable def c2211t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ff0ff30cffc2c0cfc33cf0bc020f0b0f100c00f130f4fc2
noncomputable def c2211S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2211t⟩
theorem c2211t_closed : every (GhostNGram.checkLocal c2211M c2211S 1) c2211t.values = true := by
  decide +kernel
noncomputable def c2211 : VerifiedNonhalting4 := ⟨c2211M,
  GhostNGram.check_neverHalts c2211M c2211S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2211t_closed)⟩
noncomputable def c2212M : Machine 4 := unpackMachine4 16413551217
noncomputable def c2212tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x33d60000c08000006530201be04e73c4cf98009cb133e79cf33a406fe799cf1019f9e5d63400072e3281019e0001634cf58009a980000000060000067971800000000ca0406781358ad
noncomputable def c2212tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xdccf3efc067812c9c7019f9e6a6bc00372e379700019cf2e6c003273cfbf7acc000120c0032739e7e000dcce79f8cf88009656019e04e7938067e799e4e33d79cf35780030003797
noncomputable def c2212t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 96883458) c2212tl c2212tr
noncomputable def c2212S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x339e6799e6729ce409ce7970013cb8c0018000), (unpackWindows 4 3 5 0x19e67ac0030000), c2212t⟩
theorem c2212tl_closed : every (GhostNGram.checkLocal c2212M c2212S 2) c2212tl.values = true := by
  decide +kernel
theorem c2212tr_closed : every (GhostNGram.checkLocal c2212M c2212S 2) c2212tr.values = true := by
  decide +kernel
theorem c2212t_closed : every (GhostNGram.checkLocal c2212M c2212S 2) c2212t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 96883458) c2212tl c2212tr (by decide +kernel) c2212tl_closed c2212tr_closed
noncomputable def c2212 : VerifiedNonhalting4 := ⟨c2212M,
  GhostNGram.check_neverHalts c2212M c2212S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2212t_closed)⟩
noncomputable def c2213M : Machine 4 := unpackMachine4 16429551217
noncomputable def c2213t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ff033f0fccfef0083c2f3f8ffd30f43fdf0c403033c3cf003c7ffd
noncomputable def c2213S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2213t⟩
theorem c2213t_closed : every (GhostNGram.checkLocal c2213M c2213S 1) c2213t.values = true := by
  decide +kernel
noncomputable def c2213 : VerifiedNonhalting4 := ⟨c2213M,
  GhostNGram.check_neverHalts c2213M c2213S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2213t_closed)⟩
noncomputable def c2214M : Machine 4 := unpackMachine4 16445551217
noncomputable def c2214tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffdfff4cfdf3f43fd03c4c3d00c0cf0f3c3c3d
noncomputable def c2214tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffccfff3fc3fff3fb0330f0bc3e33f80ff
noncomputable def c2214t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c2214tl c2214tr
noncomputable def c2214S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2214t⟩
theorem c2214tl_closed : every (GhostNGram.checkLocal c2214M c2214S 1) c2214tl.values = true := by
  decide +kernel
theorem c2214tr_closed : every (GhostNGram.checkLocal c2214M c2214S 1) c2214tr.values = true := by
  decide +kernel
theorem c2214t_closed : every (GhostNGram.checkLocal c2214M c2214S 1) c2214t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c2214tl c2214tr (by decide +kernel) c2214tl_closed c2214tr_closed
noncomputable def c2214 : VerifiedNonhalting4 := ⟨c2214M,
  GhostNGram.check_neverHalts c2214M c2214S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2214t_closed)⟩
noncomputable def c2215M : Machine 4 := unpackMachine4 16611951217
noncomputable def c2215t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfffc3ff3fffcf3c0cccf303fc3c2f3f7c0230f4030f0c00f133f7c3e
noncomputable def c2215S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2215t⟩
theorem c2215t_closed : every (GhostNGram.checkLocal c2215M c2215S 1) c2215t.values = true := by
  decide +kernel
noncomputable def c2215 : VerifiedNonhalting4 := ⟨c2215M,
  GhostNGram.check_neverHalts c2215M c2215S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2215t_closed)⟩
noncomputable def c2216M : Machine 4 := unpackMachine4 15431159217
noncomputable def c2216tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c2cf080fdc0f4c3dc3f70f133c7c3100c303003c7cf1
noncomputable def c2216tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ff0ff300fc0330ff3ce3f3bcceff08cce0f3bfce
noncomputable def c2216t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4034) c2216tl c2216tr
noncomputable def c2216S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2216t⟩
theorem c2216tl_closed : every (GhostNGram.checkLocal c2216M c2216S 1) c2216tl.values = true := by
  decide +kernel
theorem c2216tr_closed : every (GhostNGram.checkLocal c2216M c2216S 1) c2216tr.values = true := by
  decide +kernel
theorem c2216t_closed : every (GhostNGram.checkLocal c2216M c2216S 1) c2216t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4034) c2216tl c2216tr (by decide +kernel) c2216tl_closed c2216tr_closed
noncomputable def c2216 : VerifiedNonhalting4 := ⟨c2216M,
  GhostNGram.check_neverHalts c2216M c2216S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2216t_closed)⟩
noncomputable def c2217M : Machine 4 := unpackMachine4 15434359217
noncomputable def c2217tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33c23f08c3d00083c2c3c4cf100c303003c7cf1
noncomputable def c2217tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffc3fffce000fc030f3b3ce00380cec338fce
noncomputable def c2217t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16322) c2217tl c2217tr
noncomputable def c2217S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2217t⟩
theorem c2217tl_closed : every (GhostNGram.checkLocal c2217M c2217S 1) c2217tl.values = true := by
  decide +kernel
theorem c2217tr_closed : every (GhostNGram.checkLocal c2217M c2217S 1) c2217tr.values = true := by
  decide +kernel
theorem c2217t_closed : every (GhostNGram.checkLocal c2217M c2217S 1) c2217t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16322) c2217tl c2217tr (by decide +kernel) c2217tl_closed c2217tr_closed
noncomputable def c2217 : VerifiedNonhalting4 := ⟨c2217M,
  GhostNGram.check_neverHalts c2217M c2217S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2217t_closed)⟩
noncomputable def c2218M : Machine 4 := unpackMachine4 15437559217
noncomputable def c2218tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33c2f3c4c3d0f0b0f100c303003c4cf1
noncomputable def c2218tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3ffc0303fcfceff083cecf3bfce
noncomputable def c2218t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4034) c2218tl c2218tr
noncomputable def c2218S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2218t⟩
theorem c2218tl_closed : every (GhostNGram.checkLocal c2218M c2218S 1) c2218tl.values = true := by
  decide +kernel
theorem c2218tr_closed : every (GhostNGram.checkLocal c2218M c2218S 1) c2218tr.values = true := by
  decide +kernel
theorem c2218t_closed : every (GhostNGram.checkLocal c2218M c2218S 1) c2218t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4034) c2218tl c2218tr (by decide +kernel) c2218tl_closed c2218tr_closed
noncomputable def c2218 : VerifiedNonhalting4 := ⟨c2218M,
  GhostNGram.check_neverHalts c2218M c2218S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2218t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part188
