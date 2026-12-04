import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part175
noncomputable def c1998M : Machine 4 := unpackMachine4 14629197217
noncomputable def c1998tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3cd0c337f0cd0fcc4fff0fffc000f1fcfc033f03cfc030f0000c0f030fc3c03ff0
noncomputable def c1998tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xff3f03cfc3f3f00cfc303e03c0cf33f3cfcbffcd030c83fcdfcf340fcd3ff34fff2
noncomputable def c1998t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62413) c1998tl c1998tr
noncomputable def c1998S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x3f3c3f00), (unpackWindows 3 3 2 0xf0c0), c1998t⟩
theorem c1998tl_closed : every (GhostNGram.checkLocal c1998M c1998S 2) c1998tl.values = true := by
  decide +kernel
theorem c1998tr_closed : every (GhostNGram.checkLocal c1998M c1998S 2) c1998tr.values = true := by
  decide +kernel
theorem c1998t_closed : every (GhostNGram.checkLocal c1998M c1998S 2) c1998t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62413) c1998tl c1998tr (by decide +kernel) c1998tl_closed c1998tr_closed
noncomputable def c1998 : VerifiedNonhalting4 := ⟨c1998M,
  GhostNGram.check_neverHalts c1998M c1998S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1998t_closed)⟩
noncomputable def c1999M : Machine 4 := unpackMachine4 14629997217
noncomputable def c1999t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcfcf3e0c0c0320f34fcd30f80f13fc3ff033c0030f0c3f30f3c0ccd
noncomputable def c1999S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1999t⟩
theorem c1999t_closed : every (GhostNGram.checkLocal c1999M c1999S 1) c1999t.values = true := by
  decide +kernel
noncomputable def c1999 : VerifiedNonhalting4 := ⟨c1999M,
  GhostNGram.check_neverHalts c1999M c1999S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1999t_closed)⟩
noncomputable def c2000M : Machine 4 := unpackMachine4 14630157217
noncomputable def c2000tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccd3fc3ff003c4cf000c3c30fcc3cf0
noncomputable def c2000tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfcf3e0c0c3f23f3403203c8c3e
noncomputable def c2000t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c2000tl c2000tr
noncomputable def c2000S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2000t⟩
theorem c2000tl_closed : every (GhostNGram.checkLocal c2000M c2000S 1) c2000tl.values = true := by
  decide +kernel
theorem c2000tr_closed : every (GhostNGram.checkLocal c2000M c2000S 1) c2000tr.values = true := by
  decide +kernel
theorem c2000t_closed : every (GhostNGram.checkLocal c2000M c2000S 1) c2000t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c2000tl c2000tr (by decide +kernel) c2000tl_closed c2000tr_closed
noncomputable def c2000 : VerifiedNonhalting4 := ⟨c2000M,
  GhostNGram.check_neverHalts c2000M c2000S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2000t_closed)⟩
noncomputable def c2001M : Machine 4 := unpackMachine4 14630317217
noncomputable def c2001tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccd3fc3ff003c4cf000c3c30fcc3cf0
noncomputable def c2001tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfc303030cc3e3f340320cc8f3e
noncomputable def c2001t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c2001tl c2001tr
noncomputable def c2001S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2001t⟩
theorem c2001tl_closed : every (GhostNGram.checkLocal c2001M c2001S 1) c2001tl.values = true := by
  decide +kernel
theorem c2001tr_closed : every (GhostNGram.checkLocal c2001M c2001S 1) c2001tr.values = true := by
  decide +kernel
theorem c2001t_closed : every (GhostNGram.checkLocal c2001M c2001S 1) c2001t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c2001tl c2001tr (by decide +kernel) c2001tl_closed c2001tr_closed
noncomputable def c2001 : VerifiedNonhalting4 := ⟨c2001M,
  GhostNGram.check_neverHalts c2001M c2001S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2001t_closed)⟩
noncomputable def c2002M : Machine 4 := unpackMachine4 14883277237
noncomputable def c2002tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf033ff0003300c33c3cf000c3030f0c0ff0
noncomputable def c2002tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf103c70f133c73ccc333ccc0f33fcc
noncomputable def c2002tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 204) c2002tll c2002tlr
noncomputable def c2002trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3e3f37fcd30f83cdffc4ccdf3373cd
noncomputable def c2002trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3f0cff33f3cfcf33fff8333cccff33
noncomputable def c2002tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15614) c2002trl c2002trr
noncomputable def c2002t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c2002tl c2002tr
noncomputable def c2002S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2002t⟩
theorem c2002tll_closed : every (GhostNGram.checkLocal c2002M c2002S 1) c2002tll.values = true := by
  decide +kernel
theorem c2002tlr_closed : every (GhostNGram.checkLocal c2002M c2002S 1) c2002tlr.values = true := by
  decide +kernel
theorem c2002tl_closed : every (GhostNGram.checkLocal c2002M c2002S 1) c2002tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 204) c2002tll c2002tlr (by decide +kernel) c2002tll_closed c2002tlr_closed
theorem c2002trl_closed : every (GhostNGram.checkLocal c2002M c2002S 1) c2002trl.values = true := by
  decide +kernel
theorem c2002trr_closed : every (GhostNGram.checkLocal c2002M c2002S 1) c2002trr.values = true := by
  decide +kernel
theorem c2002tr_closed : every (GhostNGram.checkLocal c2002M c2002S 1) c2002tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15614) c2002trl c2002trr (by decide +kernel) c2002trl_closed c2002trr_closed
theorem c2002t_closed : every (GhostNGram.checkLocal c2002M c2002S 1) c2002t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c2002tl c2002tr (by decide +kernel) c2002tl_closed c2002tr_closed
noncomputable def c2002 : VerifiedNonhalting4 := ⟨c2002M,
  GhostNGram.check_neverHalts c2002M c2002S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2002t_closed)⟩
noncomputable def c2003M : Machine 4 := unpackMachine4 14883277337
noncomputable def c2003tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x33c7fcc03c7f0cf030f0cf33000c3fc3ff033c0030f0c3f30f3c0c0c
noncomputable def c2003tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f3f0cfcf3ffffbf3ef3f8333f0fbfcd30f83cd3337ccd3f34f3e
noncomputable def c2003t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c2003tl c2003tr
noncomputable def c2003S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2003t⟩
theorem c2003tl_closed : every (GhostNGram.checkLocal c2003M c2003S 1) c2003tl.values = true := by
  decide +kernel
theorem c2003tr_closed : every (GhostNGram.checkLocal c2003M c2003S 1) c2003tr.values = true := by
  decide +kernel
theorem c2003t_closed : every (GhostNGram.checkLocal c2003M c2003S 1) c2003t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c2003tl c2003tr (by decide +kernel) c2003tl_closed c2003tr_closed
noncomputable def c2003 : VerifiedNonhalting4 := ⟨c2003M,
  GhostNGram.check_neverHalts c2003M c2003S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2003t_closed)⟩
noncomputable def c2004M : Machine 4 := unpackMachine4 14883277357
noncomputable def c2004tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff033c3cf03fc0f3000c0c30f0c3f30
noncomputable def c2004tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf0d3fc4c0df0340f1fc33cccff30cf1
noncomputable def c2004tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15372) c2004tll c2004tlr
noncomputable def c2004trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3eff34c3ef0f83cd0334ccdf334fcd
noncomputable def c2004trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3ff0fc33f3cfc03ff3fbffe0cccc3f
noncomputable def c2004tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16190) c2004trl c2004trr
noncomputable def c2004t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16141) c2004tl c2004tr
noncomputable def c2004S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2004t⟩
theorem c2004tll_closed : every (GhostNGram.checkLocal c2004M c2004S 1) c2004tll.values = true := by
  decide +kernel
theorem c2004tlr_closed : every (GhostNGram.checkLocal c2004M c2004S 1) c2004tlr.values = true := by
  decide +kernel
theorem c2004tl_closed : every (GhostNGram.checkLocal c2004M c2004S 1) c2004tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15372) c2004tll c2004tlr (by decide +kernel) c2004tll_closed c2004tlr_closed
theorem c2004trl_closed : every (GhostNGram.checkLocal c2004M c2004S 1) c2004trl.values = true := by
  decide +kernel
theorem c2004trr_closed : every (GhostNGram.checkLocal c2004M c2004S 1) c2004trr.values = true := by
  decide +kernel
theorem c2004tr_closed : every (GhostNGram.checkLocal c2004M c2004S 1) c2004tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16190) c2004trl c2004trr (by decide +kernel) c2004trl_closed c2004trr_closed
theorem c2004t_closed : every (GhostNGram.checkLocal c2004M c2004S 1) c2004t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16141) c2004tl c2004tr (by decide +kernel) c2004tl_closed c2004tr_closed
noncomputable def c2004 : VerifiedNonhalting4 := ⟨c2004M,
  GhostNGram.check_neverHalts c2004M c2004S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2004t_closed)⟩
noncomputable def c2005M : Machine 4 := unpackMachine4 14883277377
noncomputable def c2005tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xff133340f1f333fcc33c4ff0ffc0cf000c3c30f3c3c0c
noncomputable def c2005tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf3ffcfc333f3fbffe0cffc3e3cfbfcd0f34fcd30fbf3e
noncomputable def c2005t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c2005tl c2005tr
noncomputable def c2005S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2005t⟩
theorem c2005tl_closed : every (GhostNGram.checkLocal c2005M c2005S 1) c2005tl.values = true := by
  decide +kernel
theorem c2005tr_closed : every (GhostNGram.checkLocal c2005M c2005S 1) c2005tr.values = true := by
  decide +kernel
theorem c2005t_closed : every (GhostNGram.checkLocal c2005M c2005S 1) c2005t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c2005tl c2005tr (by decide +kernel) c2005tl_closed c2005tr_closed
noncomputable def c2005 : VerifiedNonhalting4 := ⟨c2005M,
  GhostNGram.check_neverHalts c2005M c2005S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2005t_closed)⟩
noncomputable def c2006M : Machine 4 := unpackMachine4 14883277397
noncomputable def c2006tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xff133340f1f333fcc33c4ff0ffc0cf000c3c30f3c3c0c
noncomputable def c2006tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf3ffcffc3f0cccc3f0cffc3ef3fbfcd0f34fcd30fbffe
noncomputable def c2006t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c2006tl c2006tr
noncomputable def c2006S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2006t⟩
theorem c2006tl_closed : every (GhostNGram.checkLocal c2006M c2006S 1) c2006tl.values = true := by
  decide +kernel
theorem c2006tr_closed : every (GhostNGram.checkLocal c2006M c2006S 1) c2006tr.values = true := by
  decide +kernel
theorem c2006t_closed : every (GhostNGram.checkLocal c2006M c2006S 1) c2006t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c2006tl c2006tr (by decide +kernel) c2006tl_closed c2006tr_closed
noncomputable def c2006 : VerifiedNonhalting4 := ⟨c2006M,
  GhostNGram.check_neverHalts c2006M c2006S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2006t_closed)⟩
noncomputable def c2007M : Machine 4 := unpackMachine4 14883277437
noncomputable def c2007tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33c4ff1f3f3ffc03c4ff0ffc0cf000c3c30f3c3c3c
noncomputable def c2007tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cfff3ffff83330cfcc3ef0f8fcdf3343cdff37cfe
noncomputable def c2007t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c2007tl c2007tr
noncomputable def c2007S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2007t⟩
theorem c2007tl_closed : every (GhostNGram.checkLocal c2007M c2007S 1) c2007tl.values = true := by
  decide +kernel
theorem c2007tr_closed : every (GhostNGram.checkLocal c2007M c2007S 1) c2007tr.values = true := by
  decide +kernel
theorem c2007t_closed : every (GhostNGram.checkLocal c2007M c2007S 1) c2007t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c2007tl c2007tr (by decide +kernel) c2007tl_closed c2007tr_closed
noncomputable def c2007 : VerifiedNonhalting4 := ⟨c2007M,
  GhostNGram.check_neverHalts c2007M c2007S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2007t_closed)⟩
noncomputable def c2008M : Machine 4 := unpackMachine4 14883277537
noncomputable def c2008tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfc40f133c4ffcf3f03fcfff3c3c3fc3ff0f3c0030f0c0cf00fc0cfc
noncomputable def c2008tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f3f0cfcf3ffffbcfe3ff8333f0fbfcd30f83cd3337ccd3f34cfe
noncomputable def c2008t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c2008tl c2008tr
noncomputable def c2008S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2008t⟩
theorem c2008tl_closed : every (GhostNGram.checkLocal c2008M c2008S 1) c2008tl.values = true := by
  decide +kernel
theorem c2008tr_closed : every (GhostNGram.checkLocal c2008M c2008S 1) c2008tr.values = true := by
  decide +kernel
theorem c2008t_closed : every (GhostNGram.checkLocal c2008M c2008S 1) c2008t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c2008tl c2008tr (by decide +kernel) c2008tl_closed c2008tr_closed
noncomputable def c2008 : VerifiedNonhalting4 := ⟨c2008M,
  GhostNGram.check_neverHalts c2008M c2008S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2008t_closed)⟩
noncomputable def c2009M : Machine 4 := unpackMachine4 14883277557
noncomputable def c2009tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33c4ff1f3f3ffc03c4ff0ffc0cf000c3c30f3c3c3c
noncomputable def c2009tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cfff3ffff83330cfcc3ef0f8fcdf3343cdff37cfe
noncomputable def c2009t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c2009tl c2009tr
noncomputable def c2009S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2009t⟩
theorem c2009tl_closed : every (GhostNGram.checkLocal c2009M c2009S 1) c2009tl.values = true := by
  decide +kernel
theorem c2009tr_closed : every (GhostNGram.checkLocal c2009M c2009S 1) c2009tr.values = true := by
  decide +kernel
theorem c2009t_closed : every (GhostNGram.checkLocal c2009M c2009S 1) c2009t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c2009tl c2009tr (by decide +kernel) c2009tl_closed c2009tr_closed
noncomputable def c2009 : VerifiedNonhalting4 := ⟨c2009M,
  GhostNGram.check_neverHalts c2009M c2009S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2009t_closed)⟩
noncomputable def c2010M : Machine 4 := unpackMachine4 14883277577
noncomputable def c2010tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xff133340f1f3f3ffc33c4ff0ffc0cf000c3c30f3c3c3c
noncomputable def c2010tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf3ffcfc3333ffbffe0cffc3e33fbfcd0f34fcd30fbcfe
noncomputable def c2010t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c2010tl c2010tr
noncomputable def c2010S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2010t⟩
theorem c2010tl_closed : every (GhostNGram.checkLocal c2010M c2010S 1) c2010tl.values = true := by
  decide +kernel
theorem c2010tr_closed : every (GhostNGram.checkLocal c2010M c2010S 1) c2010tr.values = true := by
  decide +kernel
theorem c2010t_closed : every (GhostNGram.checkLocal c2010M c2010S 1) c2010t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c2010tl c2010tr (by decide +kernel) c2010tl_closed c2010tr_closed
noncomputable def c2010 : VerifiedNonhalting4 := ⟨c2010M,
  GhostNGram.check_neverHalts c2010M c2010S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2010t_closed)⟩
noncomputable def c2011M : Machine 4 := unpackMachine4 14883277597
noncomputable def c2011tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3337ccd33c7ffc03c4ff1f0f0ff0ffc0cf000c3c30f3c3cfc
noncomputable def c2011tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ffffff33fcf3ffcffcff0ccfcfefff8c3e3f37fcdf0f833f
noncomputable def c2011t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c2011tl c2011tr
noncomputable def c2011S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2011t⟩
theorem c2011tl_closed : every (GhostNGram.checkLocal c2011M c2011S 1) c2011tl.values = true := by
  decide +kernel
theorem c2011tr_closed : every (GhostNGram.checkLocal c2011M c2011S 1) c2011tr.values = true := by
  decide +kernel
theorem c2011t_closed : every (GhostNGram.checkLocal c2011M c2011S 1) c2011t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c2011tl c2011tr (by decide +kernel) c2011tl_closed c2011tr_closed
noncomputable def c2011 : VerifiedNonhalting4 := ⟨c2011M,
  GhostNGram.check_neverHalts c2011M c2011S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2011t_closed)⟩
noncomputable def c2012M : Machine 4 := unpackMachine4 14947597217
noncomputable def c2012tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c7ff0c0c7cf000c3c3033c0ff0
noncomputable def c2012tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff373cd3f37ccdc0370cd33343cd
noncomputable def c2012tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c2012tll c2012tlr
noncomputable def c2012tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcff33f3cfff33ccccf330cffc3330f8c333f0bc02330bcc2ff08333
noncomputable def c2012t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c2012tl c2012tr
noncomputable def c2012S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2012t⟩
theorem c2012tll_closed : every (GhostNGram.checkLocal c2012M c2012S 1) c2012tll.values = true := by
  decide +kernel
theorem c2012tlr_closed : every (GhostNGram.checkLocal c2012M c2012S 1) c2012tlr.values = true := by
  decide +kernel
theorem c2012tl_closed : every (GhostNGram.checkLocal c2012M c2012S 1) c2012tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c2012tll c2012tlr (by decide +kernel) c2012tll_closed c2012tlr_closed
theorem c2012tr_closed : every (GhostNGram.checkLocal c2012M c2012S 1) c2012tr.values = true := by
  decide +kernel
theorem c2012t_closed : every (GhostNGram.checkLocal c2012M c2012S 1) c2012t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c2012tl c2012tr (by decide +kernel) c2012tl_closed c2012tr_closed
noncomputable def c2012 : VerifiedNonhalting4 := ⟨c2012M,
  GhostNGram.check_neverHalts c2012M c2012S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2012t_closed)⟩
noncomputable def c2013M : Machine 4 := unpackMachine4 14949197217
noncomputable def c2013tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3340f1f034ccdf3c0ff000c3c3033c3ff0
noncomputable def c2013tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3f0cccc3f0cfcff23f37fcd33c8c3e
noncomputable def c2013t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c2013tl c2013tr
noncomputable def c2013S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2013t⟩
theorem c2013tl_closed : every (GhostNGram.checkLocal c2013M c2013S 1) c2013tl.values = true := by
  decide +kernel
theorem c2013tr_closed : every (GhostNGram.checkLocal c2013M c2013S 1) c2013tr.values = true := by
  decide +kernel
theorem c2013t_closed : every (GhostNGram.checkLocal c2013M c2013S 1) c2013t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c2013tl c2013tr (by decide +kernel) c2013tl_closed c2013tr_closed
noncomputable def c2013 : VerifiedNonhalting4 := ⟨c2013M,
  GhostNGram.check_neverHalts c2013M c2013S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2013t_closed)⟩
noncomputable def c2014M : Machine 4 := unpackMachine4 15139277357
noncomputable def c2014tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf333fccf030ff0ffc3f0c33c3f3003c3c3000c0c303cc3cf0
noncomputable def c2014tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfc33f3ff8f3e33f83333f34ccd0f34f0d0fc4c0d0334c3e
noncomputable def c2014t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c2014tl c2014tr
noncomputable def c2014S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2014t⟩
theorem c2014tl_closed : every (GhostNGram.checkLocal c2014M c2014S 1) c2014tl.values = true := by
  decide +kernel
theorem c2014tr_closed : every (GhostNGram.checkLocal c2014M c2014S 1) c2014tr.values = true := by
  decide +kernel
theorem c2014t_closed : every (GhostNGram.checkLocal c2014M c2014S 1) c2014t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c2014tl c2014tr (by decide +kernel) c2014tl_closed c2014tr_closed
noncomputable def c2014 : VerifiedNonhalting4 := ⟨c2014M,
  GhostNGram.check_neverHalts c2014M c2014S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2014t_closed)⟩
noncomputable def c2015M : Machine 4 := unpackMachine4 15139277377
noncomputable def c2015tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f0cf330ff0ffc3c0c03c0cf000c3c30fcc3cf0
noncomputable def c2015tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3330cfcf3e33f8ffe0f34fcd03c43f13334c3e
noncomputable def c2015t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16332) c2015tl c2015tr
noncomputable def c2015S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2015t⟩
theorem c2015tl_closed : every (GhostNGram.checkLocal c2015M c2015S 1) c2015tl.values = true := by
  decide +kernel
theorem c2015tr_closed : every (GhostNGram.checkLocal c2015M c2015S 1) c2015tr.values = true := by
  decide +kernel
theorem c2015t_closed : every (GhostNGram.checkLocal c2015M c2015S 1) c2015t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16332) c2015tl c2015tr (by decide +kernel) c2015tl_closed c2015tr_closed
noncomputable def c2015 : VerifiedNonhalting4 := ⟨c2015M,
  GhostNGram.check_neverHalts c2015M c2015S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2015t_closed)⟩
noncomputable def c2016M : Machine 4 := unpackMachine4 15139277577
noncomputable def c2016tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f3cf3f0ff0ffc3c3c03c0cf000c3c30fcc3cf0
noncomputable def c2016tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3330cfcf3e33f8ffe0f34fcd03c43f13334c3e
noncomputable def c2016t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c2016tl c2016tr
noncomputable def c2016S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2016t⟩
theorem c2016tl_closed : every (GhostNGram.checkLocal c2016M c2016S 1) c2016tl.values = true := by
  decide +kernel
theorem c2016tr_closed : every (GhostNGram.checkLocal c2016M c2016S 1) c2016tr.values = true := by
  decide +kernel
theorem c2016t_closed : every (GhostNGram.checkLocal c2016M c2016S 1) c2016t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c2016tl c2016tr (by decide +kernel) c2016tl_closed c2016tr_closed
noncomputable def c2016 : VerifiedNonhalting4 := ⟨c2016M,
  GhostNGram.check_neverHalts c2016M c2016S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2016t_closed)⟩
noncomputable def c2017M : Machine 4 := unpackMachine4 15203277217
noncomputable def c2017t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33f3cf83333f34ccd0f34c3effc3cf03fc3f3000c3c3033c00f1
noncomputable def c2017S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2017t⟩
theorem c2017t_closed : every (GhostNGram.checkLocal c2017M c2017S 1) c2017t.values = true := by
  decide +kernel
noncomputable def c2017 : VerifiedNonhalting4 := ⟨c2017M,
  GhostNGram.check_neverHalts c2017M c2017S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2017t_closed)⟩
noncomputable def c2018M : Machine 4 := unpackMachine4 15267597217
noncomputable def c2018tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xd3fc3ff003c4cf000c3c30fcc3cf0
noncomputable def c2018tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f3cf80330ccc0c233343cd3f34c3e
noncomputable def c2018t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 781) c2018tl c2018tr
noncomputable def c2018S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2018t⟩
theorem c2018tl_closed : every (GhostNGram.checkLocal c2018M c2018S 1) c2018tl.values = true := by
  decide +kernel
theorem c2018tr_closed : every (GhostNGram.checkLocal c2018M c2018S 1) c2018tr.values = true := by
  decide +kernel
theorem c2018t_closed : every (GhostNGram.checkLocal c2018M c2018S 1) c2018t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 781) c2018tl c2018tr (by decide +kernel) c2018tl_closed c2018tr_closed
noncomputable def c2018 : VerifiedNonhalting4 := ⟨c2018M,
  GhostNGram.check_neverHalts c2018M c2018S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2018t_closed)⟩
noncomputable def c2019M : Machine 4 := unpackMachine4 15267757217
noncomputable def c2019tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c7cf03fc3ff03cc3f3000c0c30f0c0cf0
noncomputable def c2019tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfc33e3cf8333030803e33343cd3f34c3e
noncomputable def c2019t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c2019tl c2019tr
noncomputable def c2019S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2019t⟩
theorem c2019tl_closed : every (GhostNGram.checkLocal c2019M c2019S 1) c2019tl.values = true := by
  decide +kernel
theorem c2019tr_closed : every (GhostNGram.checkLocal c2019M c2019S 1) c2019tr.values = true := by
  decide +kernel
theorem c2019t_closed : every (GhostNGram.checkLocal c2019M c2019S 1) c2019t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c2019tl c2019tr (by decide +kernel) c2019tl_closed c2019tr_closed
noncomputable def c2019 : VerifiedNonhalting4 := ⟨c2019M,
  GhostNGram.check_neverHalts c2019M c2019S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2019t_closed)⟩
noncomputable def c2020M : Machine 4 := unpackMachine4 15267917217
noncomputable def c2020tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c7cf03fc3ff03cc3f3000c0c30f0c0cf0
noncomputable def c2020tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f3cf833300fc0c233343cd3f34c3e
noncomputable def c2020t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c2020tl c2020tr
noncomputable def c2020S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2020t⟩
theorem c2020tl_closed : every (GhostNGram.checkLocal c2020M c2020S 1) c2020tl.values = true := by
  decide +kernel
theorem c2020tr_closed : every (GhostNGram.checkLocal c2020M c2020S 1) c2020tr.values = true := by
  decide +kernel
theorem c2020t_closed : every (GhostNGram.checkLocal c2020M c2020S 1) c2020t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c2020tl c2020tr (by decide +kernel) c2020tl_closed c2020tr_closed
noncomputable def c2020 : VerifiedNonhalting4 := ⟨c2020M,
  GhostNGram.check_neverHalts c2020M c2020S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2020t_closed)⟩
noncomputable def c2021M : Machine 4 := unpackMachine4 15268237217
noncomputable def c2021tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffc3cf03fc3f3000c3c300cc0cf0
noncomputable def c2021tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfcf3e0ccc0c233343cd3f34c3e
noncomputable def c2021t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c2021tl c2021tr
noncomputable def c2021S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2021t⟩
theorem c2021tl_closed : every (GhostNGram.checkLocal c2021M c2021S 1) c2021tl.values = true := by
  decide +kernel
theorem c2021tr_closed : every (GhostNGram.checkLocal c2021M c2021S 1) c2021tr.values = true := by
  decide +kernel
theorem c2021t_closed : every (GhostNGram.checkLocal c2021M c2021S 1) c2021t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c2021tl c2021tr (by decide +kernel) c2021tl_closed c2021tr_closed
noncomputable def c2021 : VerifiedNonhalting4 := ⟨c2021M,
  GhostNGram.check_neverHalts c2021M c2021S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2021t_closed)⟩
noncomputable def c2022M : Machine 4 := unpackMachine4 15268397217
noncomputable def c2022tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc37ff00cc40f133c3cf000c3c30fcc0ff0
noncomputable def c2022tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfcf3e00cc3333308fc20f34fcd0308c3e
noncomputable def c2022t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c2022tl c2022tr
noncomputable def c2022S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2022t⟩
theorem c2022tl_closed : every (GhostNGram.checkLocal c2022M c2022S 1) c2022tl.values = true := by
  decide +kernel
theorem c2022tr_closed : every (GhostNGram.checkLocal c2022M c2022S 1) c2022tr.values = true := by
  decide +kernel
theorem c2022t_closed : every (GhostNGram.checkLocal c2022M c2022S 1) c2022t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c2022tl c2022tr (by decide +kernel) c2022tl_closed c2022tr_closed
noncomputable def c2022 : VerifiedNonhalting4 := ⟨c2022M,
  GhostNGram.check_neverHalts c2022M c2022S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2022t_closed)⟩
noncomputable def c2023M : Machine 4 := unpackMachine4 15268557217
noncomputable def c2023tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccd3fc3ff003c4cf000c3c30fcc3cf0
noncomputable def c2023tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfcf3e0ccc0c23f340020c08c3e
noncomputable def c2023t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c2023tl c2023tr
noncomputable def c2023S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2023t⟩
theorem c2023tl_closed : every (GhostNGram.checkLocal c2023M c2023S 1) c2023tl.values = true := by
  decide +kernel
theorem c2023tr_closed : every (GhostNGram.checkLocal c2023M c2023S 1) c2023tr.values = true := by
  decide +kernel
theorem c2023t_closed : every (GhostNGram.checkLocal c2023M c2023S 1) c2023t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c2023tl c2023tr (by decide +kernel) c2023tl_closed c2023tr_closed
noncomputable def c2023 : VerifiedNonhalting4 := ⟨c2023M,
  GhostNGram.check_neverHalts c2023M c2023S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2023t_closed)⟩
noncomputable def c2024M : Machine 4 := unpackMachine4 15268717217
noncomputable def c2024t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcfcf3e0ccc0c20f34fcd30f80f13fc3ff033c0030f0c3f30f3c0ccd
noncomputable def c2024S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2024t⟩
theorem c2024t_closed : every (GhostNGram.checkLocal c2024M c2024S 1) c2024t.values = true := by
  decide +kernel
noncomputable def c2024 : VerifiedNonhalting4 := ⟨c2024M,
  GhostNGram.check_neverHalts c2024M c2024S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2024t_closed)⟩
noncomputable def c2025M : Machine 4 := unpackMachine4 15269197217
noncomputable def c2025tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf13037cf03fc3ff03cc3f3000c0c30f0c0cf0
noncomputable def c2025tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfcf3e0ccc03f3f340f20334ccd0f34c3e
noncomputable def c2025t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3853) c2025tl c2025tr
noncomputable def c2025S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2025t⟩
theorem c2025tl_closed : every (GhostNGram.checkLocal c2025M c2025S 1) c2025tl.values = true := by
  decide +kernel
theorem c2025tr_closed : every (GhostNGram.checkLocal c2025M c2025S 1) c2025tr.values = true := by
  decide +kernel
theorem c2025t_closed : every (GhostNGram.checkLocal c2025M c2025S 1) c2025t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3853) c2025tl c2025tr (by decide +kernel) c2025tl_closed c2025tr_closed
noncomputable def c2025 : VerifiedNonhalting4 := ⟨c2025M,
  GhostNGram.check_neverHalts c2025M c2025S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2025t_closed)⟩
noncomputable def c2026M : Machine 4 := unpackMachine4 15269357217
noncomputable def c2026t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcfcf3e0ccc0f20f34fcd30f80f13fc3ff033c0030f0c3f30f3c0ccd
noncomputable def c2026S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2026t⟩
theorem c2026t_closed : every (GhostNGram.checkLocal c2026M c2026S 1) c2026t.values = true := by
  decide +kernel
noncomputable def c2026 : VerifiedNonhalting4 := ⟨c2026M,
  GhostNGram.check_neverHalts c2026M c2026S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2026t_closed)⟩
noncomputable def c2027M : Machine 4 := unpackMachine4 15269517217
noncomputable def c2027tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccd3fc3ff003c4cf000c3c30fcc3cf0
noncomputable def c2027tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cfcc3f0cfcf3e3f340f230f8333
noncomputable def c2027t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c2027tl c2027tr
noncomputable def c2027S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2027t⟩
theorem c2027tl_closed : every (GhostNGram.checkLocal c2027M c2027S 1) c2027tl.values = true := by
  decide +kernel
theorem c2027tr_closed : every (GhostNGram.checkLocal c2027M c2027S 1) c2027tr.values = true := by
  decide +kernel
theorem c2027t_closed : every (GhostNGram.checkLocal c2027M c2027S 1) c2027t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c2027tl c2027tr (by decide +kernel) c2027tl_closed c2027tr_closed
noncomputable def c2027 : VerifiedNonhalting4 := ⟨c2027M,
  GhostNGram.check_neverHalts c2027M c2027S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2027t_closed)⟩
noncomputable def c2028M : Machine 4 := unpackMachine4 15270157217
noncomputable def c2028tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c4ff0ffc0cf000c3c30fcc3cf0
noncomputable def c2028tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfcf3e0ccc3f20f34fcd03c8c3e
noncomputable def c2028t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c2028tl c2028tr
noncomputable def c2028S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2028t⟩
theorem c2028tl_closed : every (GhostNGram.checkLocal c2028M c2028S 1) c2028tl.values = true := by
  decide +kernel
theorem c2028tr_closed : every (GhostNGram.checkLocal c2028M c2028S 1) c2028tr.values = true := by
  decide +kernel
theorem c2028t_closed : every (GhostNGram.checkLocal c2028M c2028S 1) c2028t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c2028tl c2028tr (by decide +kernel) c2028tl_closed c2028tr_closed
noncomputable def c2028 : VerifiedNonhalting4 := ⟨c2028M,
  GhostNGram.check_neverHalts c2028M c2028S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2028t_closed)⟩
noncomputable def c2029M : Machine 4 := unpackMachine4 15270317217
noncomputable def c2029tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccd3fc3ff003c4cf000c3c30fcc3cf0
noncomputable def c2029tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfc3330fccc3e3f340f20fc8f3e
noncomputable def c2029t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c2029tl c2029tr
noncomputable def c2029S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2029t⟩
theorem c2029tl_closed : every (GhostNGram.checkLocal c2029M c2029S 1) c2029tl.values = true := by
  decide +kernel
theorem c2029tr_closed : every (GhostNGram.checkLocal c2029M c2029S 1) c2029tr.values = true := by
  decide +kernel
theorem c2029t_closed : every (GhostNGram.checkLocal c2029M c2029S 1) c2029t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c2029tl c2029tr (by decide +kernel) c2029tl_closed c2029tr_closed
noncomputable def c2029 : VerifiedNonhalting4 := ⟨c2029M,
  GhostNGram.check_neverHalts c2029M c2029S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2029t_closed)⟩
noncomputable def c2030M : Machine 4 := unpackMachine4 15331277217
noncomputable def c2030tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c4ff0ffc0cf000c3c30fcc3cf0
noncomputable def c2030tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfc0f30fccf3e0f34fcd30f8333
noncomputable def c2030t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c2030tl c2030tr
noncomputable def c2030S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2030t⟩
theorem c2030tl_closed : every (GhostNGram.checkLocal c2030M c2030S 1) c2030tl.values = true := by
  decide +kernel
theorem c2030tr_closed : every (GhostNGram.checkLocal c2030M c2030S 1) c2030tr.values = true := by
  decide +kernel
theorem c2030t_closed : every (GhostNGram.checkLocal c2030M c2030S 1) c2030t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c2030tl c2030tr (by decide +kernel) c2030tl_closed c2030tr_closed
noncomputable def c2030 : VerifiedNonhalting4 := ⟨c2030M,
  GhostNGram.check_neverHalts c2030M c2030S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2030t_closed)⟩
noncomputable def c2031M : Machine 4 := unpackMachine4 15395277217
noncomputable def c2031t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cfff3f30fbc3e0cffcf133340f100c3c3033c7ccd
noncomputable def c2031S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2031t⟩
theorem c2031t_closed : every (GhostNGram.checkLocal c2031M c2031S 1) c2031t.values = true := by
  decide +kernel
noncomputable def c2031 : VerifiedNonhalting4 := ⟨c2031M,
  GhostNGram.check_neverHalts c2031M c2031S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2031t_closed)⟩
noncomputable def c2032M : Machine 4 := unpackMachine4 16675437237
noncomputable def c2032t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xccfccc230f833f03c70f100c3c30c030ccd
noncomputable def c2032S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2032t⟩
theorem c2032t_closed : every (GhostNGram.checkLocal c2032M c2032S 1) c2032t.values = true := by
  decide +kernel
noncomputable def c2032 : VerifiedNonhalting4 := ⟨c2032M,
  GhostNGram.check_neverHalts c2032M c2032S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2032t_closed)⟩
noncomputable def c2033M : Machine 4 := unpackMachine4 16675437257
noncomputable def c2033tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33370f133c7cf1c03003100c3030f0c00f1
noncomputable def c2033tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3f0cff33f3cfcc3e3008cc2f30bc3e
noncomputable def c2033t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c2033tl c2033tr
noncomputable def c2033S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2033t⟩
theorem c2033tl_closed : every (GhostNGram.checkLocal c2033M c2033S 1) c2033tl.values = true := by
  decide +kernel
theorem c2033tr_closed : every (GhostNGram.checkLocal c2033M c2033S 1) c2033tr.values = true := by
  decide +kernel
theorem c2033t_closed : every (GhostNGram.checkLocal c2033M c2033S 1) c2033t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c2033tl c2033tr (by decide +kernel) c2033tl_closed c2033tr_closed
noncomputable def c2033 : VerifiedNonhalting4 := ⟨c2033M,
  GhostNGram.check_neverHalts c2033M c2033S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2033t_closed)⟩
noncomputable def c2034M : Machine 4 := unpackMachine4 16675437277
noncomputable def c2034t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33fccfc0023308c3e03c70f100c3c30c030ccd
noncomputable def c2034S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2034t⟩
theorem c2034t_closed : every (GhostNGram.checkLocal c2034M c2034S 1) c2034t.values = true := by
  decide +kernel
noncomputable def c2034 : VerifiedNonhalting4 := ⟨c2034M,
  GhostNGram.check_neverHalts c2034M c2034S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2034t_closed)⟩
noncomputable def c2035M : Machine 4 := unpackMachine4 16675437357
noncomputable def c2035tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf1f0c40f133c700c00c3030f0c0c31
noncomputable def c2035tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3ff0f833f3cffcc2f337c023308c3e
noncomputable def c2035t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c2035tl c2035tr
noncomputable def c2035S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2035t⟩
theorem c2035tl_closed : every (GhostNGram.checkLocal c2035M c2035S 1) c2035tl.values = true := by
  decide +kernel
theorem c2035tr_closed : every (GhostNGram.checkLocal c2035M c2035S 1) c2035tr.values = true := by
  decide +kernel
theorem c2035t_closed : every (GhostNGram.checkLocal c2035M c2035S 1) c2035t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c2035tl c2035tr (by decide +kernel) c2035tl_closed c2035tr_closed
noncomputable def c2035 : VerifiedNonhalting4 := ⟨c2035M,
  GhostNGram.check_neverHalts c2035M c2035S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2035t_closed)⟩
noncomputable def c2036M : Machine 4 := unpackMachine4 16675437377
noncomputable def c2036tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccd33c7cf1333700c00c3030f0c00f1
noncomputable def c2036tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcfc33f3cfcc3ef008cc2f30bc3e
noncomputable def c2036t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c2036tl c2036tr
noncomputable def c2036S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2036t⟩
theorem c2036tl_closed : every (GhostNGram.checkLocal c2036M c2036S 1) c2036tl.values = true := by
  decide +kernel
theorem c2036tr_closed : every (GhostNGram.checkLocal c2036M c2036S 1) c2036tr.values = true := by
  decide +kernel
theorem c2036t_closed : every (GhostNGram.checkLocal c2036M c2036S 1) c2036t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c2036tl c2036tr (by decide +kernel) c2036tl_closed c2036tr_closed
noncomputable def c2036 : VerifiedNonhalting4 := ⟨c2036M,
  GhostNGram.check_neverHalts c2036M c2036S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2036t_closed)⟩
noncomputable def c2037M : Machine 4 := unpackMachine4 16675437457
noncomputable def c2037tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33370f133c7cf1c0f0c3100c3030f0c00f1
noncomputable def c2037tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3f0cff33f3cfcc3ef008cc2f30bc3e
noncomputable def c2037t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c2037tl c2037tr
noncomputable def c2037S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2037t⟩
theorem c2037tl_closed : every (GhostNGram.checkLocal c2037M c2037S 1) c2037tl.values = true := by
  decide +kernel
theorem c2037tr_closed : every (GhostNGram.checkLocal c2037M c2037S 1) c2037tr.values = true := by
  decide +kernel
theorem c2037t_closed : every (GhostNGram.checkLocal c2037M c2037S 1) c2037t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c2037tl c2037tr (by decide +kernel) c2037tl_closed c2037tr_closed
noncomputable def c2037 : VerifiedNonhalting4 := ⟨c2037M,
  GhostNGram.check_neverHalts c2037M c2037S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2037t_closed)⟩
noncomputable def c2038M : Machine 4 := unpackMachine4 16675437477
noncomputable def c2038tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccdc3c4cf1f3c703c00c3030f0c00f1
noncomputable def c2038tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3f0cff33f3cfcc3e3008cc2f30bc3e
noncomputable def c2038t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c2038tl c2038tr
noncomputable def c2038S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2038t⟩
theorem c2038tl_closed : every (GhostNGram.checkLocal c2038M c2038S 1) c2038tl.values = true := by
  decide +kernel
theorem c2038tr_closed : every (GhostNGram.checkLocal c2038M c2038S 1) c2038tr.values = true := by
  decide +kernel
theorem c2038t_closed : every (GhostNGram.checkLocal c2038M c2038S 1) c2038t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c2038tl c2038tr (by decide +kernel) c2038tl_closed c2038tr_closed
noncomputable def c2038 : VerifiedNonhalting4 := ⟨c2038M,
  GhostNGram.check_neverHalts c2038M c2038S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2038t_closed)⟩
noncomputable def c2039M : Machine 4 := unpackMachine4 16675437557
noncomputable def c2039t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f3f0cfcf3f30f8cc2f30bc3e3334cf1f3c703c00c3c3003c7ccd
noncomputable def c2039S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2039t⟩
theorem c2039t_closed : every (GhostNGram.checkLocal c2039M c2039S 1) c2039t.values = true := by
  decide +kernel
noncomputable def c2039 : VerifiedNonhalting4 := ⟨c2039M,
  GhostNGram.check_neverHalts c2039M c2039S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2039t_closed)⟩
noncomputable def c2040M : Machine 4 := unpackMachine4 16675437577
noncomputable def c2040t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfccc230f80f100c3c30c0f0ccd
noncomputable def c2040S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2040t⟩
theorem c2040t_closed : every (GhostNGram.checkLocal c2040M c2040S 1) c2040t.values = true := by
  decide +kernel
noncomputable def c2040 : VerifiedNonhalting4 := ⟨c2040M,
  GhostNGram.check_neverHalts c2040M c2040S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2040t_closed)⟩
noncomputable def c2041M : Machine 4 := unpackMachine4 16739597217
noncomputable def c2041tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccdf3c700d33340f100c3030f0c0cf1
noncomputable def c2041tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcfc33f3cfcc03f308c3ef0fbc03
noncomputable def c2041t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3266) c2041tl c2041tr
noncomputable def c2041S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2041t⟩
theorem c2041tl_closed : every (GhostNGram.checkLocal c2041M c2041S 1) c2041tl.values = true := by
  decide +kernel
theorem c2041tr_closed : every (GhostNGram.checkLocal c2041M c2041S 1) c2041tr.values = true := by
  decide +kernel
theorem c2041t_closed : every (GhostNGram.checkLocal c2041M c2041S 1) c2041t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3266) c2041tl c2041tr (by decide +kernel) c2041tl_closed c2041tr_closed
noncomputable def c2041 : VerifiedNonhalting4 := ⟨c2041M,
  GhostNGram.check_neverHalts c2041M c2041S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2041t_closed)⟩
noncomputable def c2042M : Machine 4 := unpackMachine4 16803597217
noncomputable def c2042t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33fccfcc3e3008cc2300f0f1c03703100c3c3003c4ccd
noncomputable def c2042S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2042t⟩
theorem c2042t_closed : every (GhostNGram.checkLocal c2042M c2042S 1) c2042t.values = true := by
  decide +kernel
noncomputable def c2042 : VerifiedNonhalting4 := ⟨c2042M,
  GhostNGram.check_neverHalts c2042M c2042S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2042t_closed)⟩
noncomputable def c2043M : Machine 4 := unpackMachine4 16867597217
noncomputable def c2043t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x333f300c33f330b0023008c3ec0340f1c3c403100c3c30c0c4ccd
noncomputable def c2043S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2043t⟩
theorem c2043t_closed : every (GhostNGram.checkLocal c2043M c2043S 1) c2043t.values = true := by
  decide +kernel
noncomputable def c2043 : VerifiedNonhalting4 := ⟨c2043M,
  GhostNGram.check_neverHalts c2043M c2043S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2043t_closed)⟩
noncomputable def c2044M : Machine 4 := unpackMachine4 16931597217
noncomputable def c2044t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33fccff00330f8003300f00d33340f100c3c30c3c4cc2
noncomputable def c2044S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2044t⟩
theorem c2044t_closed : every (GhostNGram.checkLocal c2044M c2044S 1) c2044t.values = true := by
  decide +kernel
noncomputable def c2044 : VerifiedNonhalting4 := ⟨c2044M,
  GhostNGram.check_neverHalts c2044M c2044S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2044t_closed)⟩
noncomputable def c2045M : Machine 4 := unpackMachine4 17123597217
noncomputable def c2045tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc023337ccd303400dc037c0d03c4c31f0c403100c3c30c0c70f1
noncomputable def c2045tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f3fccfcf3ff0ff03f30fc33ff00f003300cc3e330bcc2000c03f
noncomputable def c2045t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c2045tl c2045tr
noncomputable def c2045S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2045t⟩
theorem c2045tl_closed : every (GhostNGram.checkLocal c2045M c2045S 1) c2045tl.values = true := by
  decide +kernel
theorem c2045tr_closed : every (GhostNGram.checkLocal c2045M c2045S 1) c2045tr.values = true := by
  decide +kernel
theorem c2045t_closed : every (GhostNGram.checkLocal c2045M c2045S 1) c2045t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c2045tl c2045tr (by decide +kernel) c2045tl_closed c2045tr_closed
noncomputable def c2045 : VerifiedNonhalting4 := ⟨c2045M,
  GhostNGram.check_neverHalts c2045M c2045S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2045t_closed)⟩
noncomputable def c2046M : Machine 4 := unpackMachine4 17187597217
noncomputable def c2046t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x33f0c00c0303000f80c020c308303e0033400f130034f030000c0303000cc430cd
noncomputable def c2046S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 2 3 2 0xc0), c2046t⟩
theorem c2046t_closed : every (GhostNGram.checkLocal c2046M c2046S 2) c2046t.values = true := by
  decide +kernel
noncomputable def c2046 : VerifiedNonhalting4 := ⟨c2046M,
  GhostNGram.check_neverHalts c2046M c2046S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2046t_closed)⟩
noncomputable def c2047M : Machine 4 := unpackMachine4 17251597217
noncomputable def c2047t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x333fc0fc33f300ccc230f803f33370f1c03703100c3c3003c4c02
noncomputable def c2047S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2047t⟩
theorem c2047t_closed : every (GhostNGram.checkLocal c2047M c2047S 1) c2047t.values = true := by
  decide +kernel
noncomputable def c2047 : VerifiedNonhalting4 := ⟨c2047M,
  GhostNGram.check_neverHalts c2047M c2047S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2047t_closed)⟩
noncomputable def c2048M : Machine 4 := unpackMachine4 17379597217
noncomputable def c2048t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f3308c3e30cf00d00c3c3003c4ccd
noncomputable def c2048S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2048t⟩
theorem c2048t_closed : every (GhostNGram.checkLocal c2048M c2048S 1) c2048t.values = true := by
  decide +kernel
noncomputable def c2048 : VerifiedNonhalting4 := ⟨c2048M,
  GhostNGram.check_neverHalts c2048M c2048S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2048t_closed)⟩
noncomputable def c2049M : Machine 4 := unpackMachine4 17443597217
noncomputable def c2049tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x300b00d3337ccdf0c40f100c3c30c0c70f1
noncomputable def c2049tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3f0cff33f3cfcc33330bcc230fbc33
noncomputable def c2049t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c2049tl c2049tr
noncomputable def c2049S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2049t⟩
theorem c2049tl_closed : every (GhostNGram.checkLocal c2049M c2049S 1) c2049tl.values = true := by
  decide +kernel
theorem c2049tr_closed : every (GhostNGram.checkLocal c2049M c2049S 1) c2049tr.values = true := by
  decide +kernel
theorem c2049t_closed : every (GhostNGram.checkLocal c2049M c2049S 1) c2049t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c2049tl c2049tr (by decide +kernel) c2049tl_closed c2049tr_closed
noncomputable def c2049 : VerifiedNonhalting4 := ⟨c2049M,
  GhostNGram.check_neverHalts c2049M c2049S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2049t_closed)⟩
noncomputable def c2050M : Machine 4 := unpackMachine4 17507597217
noncomputable def c2050tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc02c034ccdf3340f100c3c30c0c70f1
noncomputable def c2050tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3f0cff33f3cfcc33330bcc230fbc33
noncomputable def c2050t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c2050tl c2050tr
noncomputable def c2050S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2050t⟩
theorem c2050tl_closed : every (GhostNGram.checkLocal c2050M c2050S 1) c2050tl.values = true := by
  decide +kernel
theorem c2050tr_closed : every (GhostNGram.checkLocal c2050M c2050S 1) c2050tr.values = true := by
  decide +kernel
theorem c2050t_closed : every (GhostNGram.checkLocal c2050M c2050S 1) c2050t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c2050tl c2050tr (by decide +kernel) c2050tl_closed c2050tr_closed
noncomputable def c2050 : VerifiedNonhalting4 := ⟨c2050M,
  GhostNGram.check_neverHalts c2050M c2050S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2050t_closed)⟩
noncomputable def c2051M : Machine 4 := unpackMachine4 17571597217
noncomputable def c2051t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cfff3ff0ccc3e30cc33f3308ccdf3340f100c3c30c037cc2
noncomputable def c2051S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2051t⟩
theorem c2051t_closed : every (GhostNGram.checkLocal c2051M c2051S 1) c2051t.values = true := by
  decide +kernel
noncomputable def c2051 : VerifiedNonhalting4 := ⟨c2051M,
  GhostNGram.check_neverHalts c2051M c2051S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2051t_closed)⟩
noncomputable def c2052M : Machine 4 := unpackMachine4 17763597217
noncomputable def c2052tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc33700dcc340cdf3c3ff000c3c30fcc00f1
noncomputable def c2052tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfcc330cccf333f08c3ecf34fcd3308f3e
noncomputable def c2052t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c2052tl c2052tr
noncomputable def c2052S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2052t⟩
theorem c2052tl_closed : every (GhostNGram.checkLocal c2052M c2052S 1) c2052tl.values = true := by
  decide +kernel
theorem c2052tr_closed : every (GhostNGram.checkLocal c2052M c2052S 1) c2052tr.values = true := by
  decide +kernel
theorem c2052t_closed : every (GhostNGram.checkLocal c2052M c2052S 1) c2052t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c2052tl c2052tr (by decide +kernel) c2052tl_closed c2052tr_closed
noncomputable def c2052 : VerifiedNonhalting4 := ⟨c2052M,
  GhostNGram.check_neverHalts c2052M c2052S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2052t_closed)⟩
noncomputable def c2053M : Machine 4 := unpackMachine4 17891597217
noncomputable def c2053t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fcc3e30cc33fc034ccd00c3c3003c4cc2
noncomputable def c2053S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2053t⟩
theorem c2053t_closed : every (GhostNGram.checkLocal c2053M c2053S 1) c2053t.values = true := by
  decide +kernel
noncomputable def c2053 : VerifiedNonhalting4 := ⟨c2053M,
  GhostNGram.check_neverHalts c2053M c2053S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2053t_closed)⟩
noncomputable def c2054M : Machine 4 := unpackMachine4 16803757217
noncomputable def c2054t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xccfcf030cfc303c0f8c3ecc0cccd03370cd03c403030c3c30c3c4cc2
noncomputable def c2054S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2054t⟩
theorem c2054t_closed : every (GhostNGram.checkLocal c2054M c2054S 1) c2054t.values = true := by
  decide +kernel
noncomputable def c2054 : VerifiedNonhalting4 := ⟨c2054M,
  GhostNGram.check_neverHalts c2054M c2054S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2054t_closed)⟩
noncomputable def c2055M : Machine 4 := unpackMachine4 16867757217
noncomputable def c2055tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc203370cd33340f100c0c30f0c30f1
noncomputable def c2055tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x333fcc0cf030cfcc3e330803ec0f8303
noncomputable def c2055t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12482) c2055tl c2055tr
noncomputable def c2055S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2055t⟩
theorem c2055tl_closed : every (GhostNGram.checkLocal c2055M c2055S 1) c2055tl.values = true := by
  decide +kernel
theorem c2055tr_closed : every (GhostNGram.checkLocal c2055M c2055S 1) c2055tr.values = true := by
  decide +kernel
theorem c2055t_closed : every (GhostNGram.checkLocal c2055M c2055S 1) c2055t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12482) c2055tl c2055tr (by decide +kernel) c2055tl_closed c2055tr_closed
noncomputable def c2055 : VerifiedNonhalting4 := ⟨c2055M,
  GhostNGram.check_neverHalts c2055M c2055S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2055t_closed)⟩
noncomputable def c2056M : Machine 4 := unpackMachine4 16931757217
noncomputable def c2056tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3002300b0cd333400203c70f100c0c30f0c00cd
noncomputable def c2056tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xccff0c300fc33fcc0cf03c0f8c3e0c0c0c3
noncomputable def c2056t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3266) c2056tl c2056tr
noncomputable def c2056S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2056t⟩
theorem c2056tl_closed : every (GhostNGram.checkLocal c2056M c2056S 1) c2056tl.values = true := by
  decide +kernel
theorem c2056tr_closed : every (GhostNGram.checkLocal c2056M c2056S 1) c2056tr.values = true := by
  decide +kernel
theorem c2056t_closed : every (GhostNGram.checkLocal c2056M c2056S 1) c2056t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3266) c2056tl c2056tr (by decide +kernel) c2056tl_closed c2056tr_closed
noncomputable def c2056 : VerifiedNonhalting4 := ⟨c2056M,
  GhostNGram.check_neverHalts c2056M c2056S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2056t_closed)⟩
noncomputable def c2057M : Machine 4 := unpackMachine4 17123757217
noncomputable def c2057tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x194600039257d18000e494002800392502d8000e494b460003925a312000060000000032810000000060005480001805b12000060000042c6281
noncomputable def c2057tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2800048e02d80001238af78e507d163de3941f45ef78e507d17d183941f440578e507d1000a3941f44b460e507d165183941f468c78e507d1
noncomputable def c2057tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 15010605) c2057tll c2057tlr
noncomputable def c2057trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x28ca000364a2be8000d9298f78072a427bde01ca908005800364a015e01ca90a8c78072a427d180001238002ca16a1a2d1801ca908af78072a42
noncomputable def c2057trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x7be801ca0ce8ca00728332be801ca0cd8fa0072833000001c965c00580728337be8000d92805a0e5065a00012858c0c05a0072833
noncomputable def c2057tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1716376319562) c2057trl c2057trr
noncomputable def c2057t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1736777401486) c2057tl c2057tr
noncomputable def c2057S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x4a1600e439400018000), (unpackWindows 17 3 5 0x3df463e857d28ca00b47bdec7bcaf7d18f015efa31946168c02d8002c0028000), c2057t⟩
theorem c2057tll_closed : every (GhostNGram.checkLocal c2057M c2057S 2) c2057tll.values = true := by
  decide +kernel
theorem c2057tlr_closed : every (GhostNGram.checkLocal c2057M c2057S 2) c2057tlr.values = true := by
  decide +kernel
theorem c2057tl_closed : every (GhostNGram.checkLocal c2057M c2057S 2) c2057tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 15010605) c2057tll c2057tlr (by decide +kernel) c2057tll_closed c2057tlr_closed
theorem c2057trl_closed : every (GhostNGram.checkLocal c2057M c2057S 2) c2057trl.values = true := by
  decide +kernel
theorem c2057trr_closed : every (GhostNGram.checkLocal c2057M c2057S 2) c2057trr.values = true := by
  decide +kernel
theorem c2057tr_closed : every (GhostNGram.checkLocal c2057M c2057S 2) c2057tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1716376319562) c2057trl c2057trr (by decide +kernel) c2057trl_closed c2057trr_closed
theorem c2057t_closed : every (GhostNGram.checkLocal c2057M c2057S 2) c2057t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1736777401486) c2057tl c2057tr (by decide +kernel) c2057tl_closed c2057tr_closed
noncomputable def c2057 : VerifiedNonhalting4 := ⟨c2057M,
  GhostNGram.check_neverHalts c2057M c2057S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2057t_closed)⟩
noncomputable def c2058M : Machine 4 := unpackMachine4 17251757217
noncomputable def c2058tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x2105000038e9c140000e38002800038e8414000dc76705000371d02540000e380000003281000a000dc752a38000180000000006000538000180828e0000600095000371d
noncomputable def c2058tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x2637320ca108006e832842037320ca7080dcc83204e037320ca708398c83204e0e6320c8009b18c8329c20c6320c8138318c8328420e6320c8009b98c832
noncomputable def c2058tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2269942171698) c2058tll c2058tlr
noncomputable def c2058trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x138006e62b8420c63190e108006e62b0000373269c004806e62b9c2001b98ae708000353a04e0000d4e8004800353a04e001ba0c8009806e8328420000d4e8000006e497
noncomputable def c2058trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xc63273c000398c9cf9c20373190c1380dcc6430026373190c138398c6430026e63190e108398c64304e0c63190c009b18c6439c20e63190e1080dcc643
noncomputable def c2058tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2682259031619) c2058trl c2058trr
noncomputable def c2058t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2682207529010) c2058tl c2058tr
noncomputable def c2058S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x370dcc7318c6300018000), (unpackWindows 10 3 5 0x982709c210842705420a025400240028000), c2058t⟩
theorem c2058tll_closed : every (GhostNGram.checkLocal c2058M c2058S 2) c2058tll.values = true := by
  decide +kernel
theorem c2058tlr_closed : every (GhostNGram.checkLocal c2058M c2058S 2) c2058tlr.values = true := by
  decide +kernel
theorem c2058tl_closed : every (GhostNGram.checkLocal c2058M c2058S 2) c2058tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2269942171698) c2058tll c2058tlr (by decide +kernel) c2058tll_closed c2058tlr_closed
theorem c2058trl_closed : every (GhostNGram.checkLocal c2058M c2058S 2) c2058trl.values = true := by
  decide +kernel
theorem c2058trr_closed : every (GhostNGram.checkLocal c2058M c2058S 2) c2058trr.values = true := by
  decide +kernel
theorem c2058tr_closed : every (GhostNGram.checkLocal c2058M c2058S 2) c2058tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2682259031619) c2058trl c2058trr (by decide +kernel) c2058trl_closed c2058trr_closed
theorem c2058t_closed : every (GhostNGram.checkLocal c2058M c2058S 2) c2058t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2682207529010) c2058tl c2058tr (by decide +kernel) c2058tl_closed c2058tr_closed
noncomputable def c2058 : VerifiedNonhalting4 := ⟨c2058M,
  GhostNGram.check_neverHalts c2058M c2058S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2058t_closed)⟩
noncomputable def c2059M : Machine 4 := unpackMachine4 17443757217
noncomputable def c2059tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf334cc203370cd33370f133c7c3000c0c3003c7cf1
noncomputable def c2059tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3ffcfff330cff33f0ccf333c0f8c3ef0f8f33
noncomputable def c2059t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15554) c2059tl c2059tr
noncomputable def c2059S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2059t⟩
theorem c2059tl_closed : every (GhostNGram.checkLocal c2059M c2059S 1) c2059tl.values = true := by
  decide +kernel
theorem c2059tr_closed : every (GhostNGram.checkLocal c2059M c2059S 1) c2059tr.values = true := by
  decide +kernel
theorem c2059t_closed : every (GhostNGram.checkLocal c2059M c2059S 1) c2059t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15554) c2059tl c2059tr (by decide +kernel) c2059tl_closed c2059tr_closed
noncomputable def c2059 : VerifiedNonhalting4 := ⟨c2059M,
  GhostNGram.check_neverHalts c2059M c2059S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2059t_closed)⟩
noncomputable def c2060M : Machine 4 := unpackMachine4 17507757217
noncomputable def c2060tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x330b0cd3337ccd03c70f100c0c30f0c00cd
noncomputable def c2060tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcfc33fccfcf3fccccf33c0f8c3e0ccff33
noncomputable def c2060t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15554) c2060tl c2060tr
noncomputable def c2060S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2060t⟩
theorem c2060tl_closed : every (GhostNGram.checkLocal c2060M c2060S 1) c2060tl.values = true := by
  decide +kernel
theorem c2060tr_closed : every (GhostNGram.checkLocal c2060M c2060S 1) c2060tr.values = true := by
  decide +kernel
theorem c2060t_closed : every (GhostNGram.checkLocal c2060M c2060S 1) c2060t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15554) c2060tl c2060tr (by decide +kernel) c2060tl_closed c2060tr_closed
noncomputable def c2060 : VerifiedNonhalting4 := ⟨c2060M,
  GhostNGram.check_neverHalts c2060M c2060S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2060t_closed)⟩
noncomputable def c2061M : Machine 4 := unpackMachine4 17571757217
noncomputable def c2061tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c0233080023337ccdc00b0f10337c3000c0c3003c70cd
noncomputable def c2061tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf3ffcfc33ff3cfc3fccfcf33fccc333c0f8c3ecccccf3
noncomputable def c2061t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15554) c2061tl c2061tr
noncomputable def c2061S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2061t⟩
theorem c2061tl_closed : every (GhostNGram.checkLocal c2061M c2061S 1) c2061tl.values = true := by
  decide +kernel
theorem c2061tr_closed : every (GhostNGram.checkLocal c2061M c2061S 1) c2061tr.values = true := by
  decide +kernel
theorem c2061t_closed : every (GhostNGram.checkLocal c2061M c2061S 1) c2061t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15554) c2061tl c2061tr (by decide +kernel) c2061tl_closed c2061tr_closed
noncomputable def c2061 : VerifiedNonhalting4 := ⟨c2061M,
  GhostNGram.check_neverHalts c2061M c2061S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2061t_closed)⟩
noncomputable def c2062M : Machine 4 := unpackMachine4 16739917217
noncomputable def c2062t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcff33f30fb003c0fcccd30080f100c3c30c3c4cc2
noncomputable def c2062S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2062t⟩
theorem c2062t_closed : every (GhostNGram.checkLocal c2062M c2062S 1) c2062t.values = true := by
  decide +kernel
noncomputable def c2062 : VerifiedNonhalting4 := ⟨c2062M,
  GhostNGram.check_neverHalts c2062M c2062S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2062t_closed)⟩
noncomputable def c2063M : Machine 4 := unpackMachine4 16803917217
noncomputable def c2063t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33fccff0033308c3ec0ff0f1333403100c3c3003c4c02
noncomputable def c2063S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2063t⟩
theorem c2063t_closed : every (GhostNGram.checkLocal c2063M c2063S 1) c2063t.values = true := by
  decide +kernel
noncomputable def c2063 : VerifiedNonhalting4 := ⟨c2063M,
  GhostNGram.check_neverHalts c2063M c2063S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2063t_closed)⟩
noncomputable def c2064M : Machine 4 := unpackMachine4 16867917217
noncomputable def c2064t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcff33fc00cc3e000f03f3008ccd00080f100c3c30c3c4cc2
noncomputable def c2064S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2064t⟩
theorem c2064t_closed : every (GhostNGram.checkLocal c2064M c2064S 1) c2064t.values = true := by
  decide +kernel
noncomputable def c2064 : VerifiedNonhalting4 := ⟨c2064M,
  GhostNGram.check_neverHalts c2064M c2064S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2064t_closed)⟩
noncomputable def c2065M : Machine 4 := unpackMachine4 16931917217
noncomputable def c2065t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33fccff00330f8003c0fcccd30080f100c3c30c3c4cc2
noncomputable def c2065S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2065t⟩
theorem c2065t_closed : every (GhostNGram.checkLocal c2065M c2065S 1) c2065t.values = true := by
  decide +kernel
noncomputable def c2065 : VerifiedNonhalting4 := ⟨c2065M,
  GhostNGram.check_neverHalts c2065M c2065S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2065t_closed)⟩
noncomputable def c2066M : Machine 4 := unpackMachine4 17123917217
noncomputable def c2066tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc02c3c4ccdf337c3100c3c3030c40f1
noncomputable def c2066tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3f0cff33f3cff003330bcc230fb03f
noncomputable def c2066t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c2066tl c2066tr
noncomputable def c2066S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2066t⟩
theorem c2066tl_closed : every (GhostNGram.checkLocal c2066M c2066S 1) c2066tl.values = true := by
  decide +kernel
theorem c2066tr_closed : every (GhostNGram.checkLocal c2066M c2066S 1) c2066tr.values = true := by
  decide +kernel
theorem c2066t_closed : every (GhostNGram.checkLocal c2066M c2066S 1) c2066t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c2066tl c2066tr (by decide +kernel) c2066tl_closed c2066tr_closed
noncomputable def c2066 : VerifiedNonhalting4 := ⟨c2066M,
  GhostNGram.check_neverHalts c2066M c2066S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2066t_closed)⟩
noncomputable def c2067M : Machine 4 := unpackMachine4 17187917217
noncomputable def c2067t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcff33f30fb003c0fcccd30080f100c3c30c3c4cc2
noncomputable def c2067S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2067t⟩
theorem c2067t_closed : every (GhostNGram.checkLocal c2067M c2067S 1) c2067t.values = true := by
  decide +kernel
noncomputable def c2067 : VerifiedNonhalting4 := ⟨c2067M,
  GhostNGram.check_neverHalts c2067M c2067S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2067t_closed)⟩
noncomputable def c2068M : Machine 4 := unpackMachine4 17251917217
noncomputable def c2068t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcff33f00ff003300f03f3308ccd30080f100c3c30c3c4c3e
noncomputable def c2068S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2068t⟩
theorem c2068t_closed : every (GhostNGram.checkLocal c2068M c2068S 1) c2068t.values = true := by
  decide +kernel
noncomputable def c2068 : VerifiedNonhalting4 := ⟨c2068M,
  GhostNGram.check_neverHalts c2068M c2068S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2068t_closed)⟩
noncomputable def c2069M : Machine 4 := unpackMachine4 17379917217
noncomputable def c2069tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x30c2cc30b33cdcc33433cdcc00800f130334f030000c330303c3c030cd
noncomputable def c2069tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x33cfcc0ff00cfcc33f03cfc3333ccccf303eccf08303e300ccc03f
noncomputable def c2069t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13250) c2069tl c2069tr
noncomputable def c2069S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xcc3300), c2069t⟩
theorem c2069tl_closed : every (GhostNGram.checkLocal c2069M c2069S 2) c2069tl.values = true := by
  decide +kernel
theorem c2069tr_closed : every (GhostNGram.checkLocal c2069M c2069S 2) c2069tr.values = true := by
  decide +kernel
theorem c2069t_closed : every (GhostNGram.checkLocal c2069M c2069S 2) c2069t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13250) c2069tl c2069tr (by decide +kernel) c2069tl_closed c2069tr_closed
noncomputable def c2069 : VerifiedNonhalting4 := ⟨c2069M,
  GhostNGram.check_neverHalts c2069M c2069S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2069t_closed)⟩
noncomputable def c2070M : Machine 4 := unpackMachine4 17443917217
noncomputable def c2070tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c023337ccd30080f100c3c3030c70f1
noncomputable def c2070tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcff33f3cff03ff308c3ec0cc33f
noncomputable def c2070t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3266) c2070tl c2070tr
noncomputable def c2070S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2070t⟩
theorem c2070tl_closed : every (GhostNGram.checkLocal c2070M c2070S 1) c2070tl.values = true := by
  decide +kernel
theorem c2070tr_closed : every (GhostNGram.checkLocal c2070M c2070S 1) c2070tr.values = true := by
  decide +kernel
theorem c2070t_closed : every (GhostNGram.checkLocal c2070M c2070S 1) c2070t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3266) c2070tl c2070tr (by decide +kernel) c2070tl_closed c2070tr_closed
noncomputable def c2070 : VerifiedNonhalting4 := ⟨c2070M,
  GhostNGram.check_neverHalts c2070M c2070S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2070t_closed)⟩
noncomputable def c2071M : Machine 4 := unpackMachine4 17507917217
noncomputable def c2071t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcff33f30fb033c0fcccd30080f100c3c30c3c4cc2
noncomputable def c2071S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2071t⟩
theorem c2071t_closed : every (GhostNGram.checkLocal c2071M c2071S 1) c2071t.values = true := by
  decide +kernel
noncomputable def c2071 : VerifiedNonhalting4 := ⟨c2071M,
  GhostNGram.check_neverHalts c2071M c2071S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2071t_closed)⟩
noncomputable def c2072M : Machine 4 := unpackMachine4 17571917217
noncomputable def c2072tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cc2f334c02330b0f100c3c3003c4ccd
noncomputable def c2072tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcff33f3cff03fc0ccc33f0cc33f
noncomputable def c2072t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c2072tl c2072tr
noncomputable def c2072S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2072t⟩
theorem c2072tl_closed : every (GhostNGram.checkLocal c2072M c2072S 1) c2072tl.values = true := by
  decide +kernel
theorem c2072tr_closed : every (GhostNGram.checkLocal c2072M c2072S 1) c2072tr.values = true := by
  decide +kernel
theorem c2072t_closed : every (GhostNGram.checkLocal c2072M c2072S 1) c2072t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c2072tl c2072tr (by decide +kernel) c2072tl_closed c2072tr_closed
noncomputable def c2072 : VerifiedNonhalting4 := ⟨c2072M,
  GhostNGram.check_neverHalts c2072M c2072S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2072t_closed)⟩
noncomputable def c2073M : Machine 4 := unpackMachine4 17763917217
noncomputable def c2073tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc02f3c4ccdf3370f100c3c3003c4cf1
noncomputable def c2073tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3f0cff33f3cff033f308c3ef0fb03f
noncomputable def c2073t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3266) c2073tl c2073tr
noncomputable def c2073S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2073t⟩
theorem c2073tl_closed : every (GhostNGram.checkLocal c2073M c2073S 1) c2073tl.values = true := by
  decide +kernel
theorem c2073tr_closed : every (GhostNGram.checkLocal c2073M c2073S 1) c2073tr.values = true := by
  decide +kernel
theorem c2073t_closed : every (GhostNGram.checkLocal c2073M c2073S 1) c2073t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3266) c2073tl c2073tr (by decide +kernel) c2073tl_closed c2073tr_closed
noncomputable def c2073 : VerifiedNonhalting4 := ⟨c2073M,
  GhostNGram.check_neverHalts c2073M c2073S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2073t_closed)⟩
noncomputable def c2074M : Machine 4 := unpackMachine4 17827917217
noncomputable def c2074t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcff33f30fb033c0fcccd30080f100c3c30c3c4cc2
noncomputable def c2074S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2074t⟩
theorem c2074t_closed : every (GhostNGram.checkLocal c2074M c2074S 1) c2074t.values = true := by
  decide +kernel
noncomputable def c2074 : VerifiedNonhalting4 := ⟨c2074M,
  GhostNGram.check_neverHalts c2074M c2074S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2074t_closed)⟩
noncomputable def c2075M : Machine 4 := unpackMachine4 16676237237
noncomputable def c2075tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cf10fc40f13c33f0c33c70f0f033c3000c303003c030c
noncomputable def c2075tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cfff3f33fbcfe0cffcc230fbccdffc4ccd330bc3e
noncomputable def c2075t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c2075tl c2075tr
noncomputable def c2075S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2075t⟩
theorem c2075tl_closed : every (GhostNGram.checkLocal c2075M c2075S 1) c2075tl.values = true := by
  decide +kernel
theorem c2075tr_closed : every (GhostNGram.checkLocal c2075M c2075S 1) c2075tr.values = true := by
  decide +kernel
theorem c2075t_closed : every (GhostNGram.checkLocal c2075M c2075S 1) c2075t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c2075tl c2075tr (by decide +kernel) c2075tl_closed c2075tr_closed
noncomputable def c2075 : VerifiedNonhalting4 := ⟨c2075M,
  GhostNGram.check_neverHalts c2075M c2075S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2075t_closed)⟩
noncomputable def c2076M : Machine 4 := unpackMachine4 16676237257
noncomputable def c2076t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfccc230f80f100c3c300c30ccd
noncomputable def c2076S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2076t⟩
theorem c2076t_closed : every (GhostNGram.checkLocal c2076M c2076S 1) c2076t.values = true := by
  decide +kernel
noncomputable def c2076 : VerifiedNonhalting4 := ⟨c2076M,
  GhostNGram.check_neverHalts c2076M c2076S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2076t_closed)⟩
noncomputable def c2077M : Machine 4 := unpackMachine4 16676237277
noncomputable def c2077tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c7ff00c33f3000c3c300cc3cf0
noncomputable def c2077tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfcc3e3cf83c23f340c23308fc2
noncomputable def c2077t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c2077tl c2077tr
noncomputable def c2077S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2077t⟩
theorem c2077tl_closed : every (GhostNGram.checkLocal c2077M c2077S 1) c2077tl.values = true := by
  decide +kernel
theorem c2077tr_closed : every (GhostNGram.checkLocal c2077M c2077S 1) c2077tr.values = true := by
  decide +kernel
theorem c2077t_closed : every (GhostNGram.checkLocal c2077M c2077S 1) c2077t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c2077tl c2077tr (by decide +kernel) c2077tl_closed c2077tr_closed
noncomputable def c2077 : VerifiedNonhalting4 := ⟨c2077M,
  GhostNGram.check_neverHalts c2077M c2077S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2077t_closed)⟩
noncomputable def c2078M : Machine 4 := unpackMachine4 16676237337
noncomputable def c2078t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cf833f3f08fcd3308c3e03c7ff00c33f3000c3c30f3c0ccd
noncomputable def c2078S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2078t⟩
theorem c2078t_closed : every (GhostNGram.checkLocal c2078M c2078S 1) c2078t.values = true := by
  decide +kernel
noncomputable def c2078 : VerifiedNonhalting4 := ⟨c2078M,
  GhostNGram.check_neverHalts c2078M c2078S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2078t_closed)⟩
noncomputable def c2079M : Machine 4 := unpackMachine4 16676237357
noncomputable def c2079tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf1003030c00c7cf000c3c30fcc3ff0
noncomputable def c2079tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfcc3e3cf8cc23f34c023c08fc2
noncomputable def c2079t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c2079tl c2079tr
noncomputable def c2079S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2079t⟩
theorem c2079tl_closed : every (GhostNGram.checkLocal c2079M c2079S 1) c2079tl.values = true := by
  decide +kernel
theorem c2079tr_closed : every (GhostNGram.checkLocal c2079M c2079S 1) c2079tr.values = true := by
  decide +kernel
theorem c2079t_closed : every (GhostNGram.checkLocal c2079M c2079S 1) c2079t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c2079tl c2079tr (by decide +kernel) c2079tl_closed c2079tr_closed
noncomputable def c2079 : VerifiedNonhalting4 := ⟨c2079M,
  GhostNGram.check_neverHalts c2079M c2079S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2079t_closed)⟩
noncomputable def c2080M : Machine 4 := unpackMachine4 16676237377
noncomputable def c2080t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33f30f8f3e3308fcd0008fc203c7ff00c33f3000c3c30f3c0ccd
noncomputable def c2080S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2080t⟩
theorem c2080t_closed : every (GhostNGram.checkLocal c2080M c2080S 1) c2080t.values = true := by
  decide +kernel
noncomputable def c2080 : VerifiedNonhalting4 := ⟨c2080M,
  GhostNGram.check_neverHalts c2080M c2080S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2080t_closed)⟩
noncomputable def c2081M : Machine 4 := unpackMachine4 16676237457
noncomputable def c2081tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c40f133c4f3c00c3c300cf3f3c
noncomputable def c2081tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcfc33f3cfcc3ef334cc2f30bc3e
noncomputable def c2081t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c2081tl c2081tr
noncomputable def c2081S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2081t⟩
theorem c2081tl_closed : every (GhostNGram.checkLocal c2081M c2081S 1) c2081tl.values = true := by
  decide +kernel
theorem c2081tr_closed : every (GhostNGram.checkLocal c2081M c2081S 1) c2081tr.values = true := by
  decide +kernel
theorem c2081t_closed : every (GhostNGram.checkLocal c2081M c2081S 1) c2081t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c2081tl c2081tr (by decide +kernel) c2081tl_closed c2081tr_closed
noncomputable def c2081 : VerifiedNonhalting4 := ⟨c2081M,
  GhostNGram.check_neverHalts c2081M c2081S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2081t_closed)⟩
noncomputable def c2082M : Machine 4 := unpackMachine4 16676237477
noncomputable def c2082t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfccc230f80f100c3c300cf0ccd
noncomputable def c2082S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2082t⟩
theorem c2082t_closed : every (GhostNGram.checkLocal c2082M c2082S 1) c2082t.values = true := by
  decide +kernel
noncomputable def c2082 : VerifiedNonhalting4 := ⟨c2082M,
  GhostNGram.check_neverHalts c2082M c2082S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2082t_closed)⟩
noncomputable def c2083M : Machine 4 := unpackMachine4 16676237537
noncomputable def c2083tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cfc0ff3f3cf0f033c33f3cf00fc3f3000c3c3003c3ff0
noncomputable def c2083tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ff833f30f8f3e33f8fcd33083f1fff00f13334fc2
noncomputable def c2083t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4092) c2083tl c2083tr
noncomputable def c2083S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2083t⟩
theorem c2083tl_closed : every (GhostNGram.checkLocal c2083M c2083S 1) c2083tl.values = true := by
  decide +kernel
theorem c2083tr_closed : every (GhostNGram.checkLocal c2083M c2083S 1) c2083tr.values = true := by
  decide +kernel
theorem c2083t_closed : every (GhostNGram.checkLocal c2083M c2083S 1) c2083t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4092) c2083tl c2083tr (by decide +kernel) c2083tl_closed c2083tr_closed
noncomputable def c2083 : VerifiedNonhalting4 := ⟨c2083M,
  GhostNGram.check_neverHalts c2083M c2083S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2083t_closed)⟩
noncomputable def c2084M : Machine 4 := unpackMachine4 16676237557
noncomputable def c2084t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cf833f3f08fcd3308c3e03c7ff00cf3f3000c3c30f3c0ccd
noncomputable def c2084S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2084t⟩
theorem c2084t_closed : every (GhostNGram.checkLocal c2084M c2084S 1) c2084t.values = true := by
  decide +kernel
noncomputable def c2084 : VerifiedNonhalting4 := ⟨c2084M,
  GhostNGram.check_neverHalts c2084M c2084S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2084t_closed)⟩
noncomputable def c2085M : Machine 4 := unpackMachine4 16676237577
noncomputable def c2085t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcfcc3e3cf8cc23f340c23f080f1ffc033cfcc0030f0c0330f3c0ccd
noncomputable def c2085S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2085t⟩
theorem c2085t_closed : every (GhostNGram.checkLocal c2085M c2085S 1) c2085t.values = true := by
  decide +kernel
noncomputable def c2085 : VerifiedNonhalting4 := ⟨c2085M,
  GhostNGram.check_neverHalts c2085M c2085S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2085t_closed)⟩
noncomputable def c2086M : Machine 4 := unpackMachine4 16740397217
noncomputable def c2086t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcfcf3e000cfc23f34cc230f830dffc00f1fcc0030f0c0330f3c0ccd
noncomputable def c2086S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2086t⟩
theorem c2086t_closed : every (GhostNGram.checkLocal c2086M c2086S 1) c2086t.values = true := by
  decide +kernel
noncomputable def c2086 : VerifiedNonhalting4 := ⟨c2086M,
  GhostNGram.check_neverHalts c2086M c2086S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2086t_closed)⟩
noncomputable def c2087M : Machine 4 := unpackMachine4 16804397217
noncomputable def c2087tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3433103c400df3c3ff000c3c30fcc0031
noncomputable def c2087tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f30f8f3e000ccc23f34c023c08fc2
noncomputable def c2087t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c2087tl c2087tr
noncomputable def c2087S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2087t⟩
theorem c2087tl_closed : every (GhostNGram.checkLocal c2087M c2087S 1) c2087tl.values = true := by
  decide +kernel
theorem c2087tr_closed : every (GhostNGram.checkLocal c2087M c2087S 1) c2087tr.values = true := by
  decide +kernel
theorem c2087t_closed : every (GhostNGram.checkLocal c2087M c2087S 1) c2087t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c2087tl c2087tr (by decide +kernel) c2087tl_closed c2087tr_closed
noncomputable def c2087 : VerifiedNonhalting4 := ⟨c2087M,
  GhostNGram.check_neverHalts c2087M c2087S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2087t_closed)⟩
noncomputable def c2088M : Machine 4 := unpackMachine4 16932397217
noncomputable def c2088t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x33f0030c003f0300c303e0000c03030c008030d0c33400f1000c0f0300003430c2
noncomputable def c2088S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 2 3 2 0xc0), c2088t⟩
theorem c2088t_closed : every (GhostNGram.checkLocal c2088M c2088S 2) c2088t.values = true := by
  decide +kernel
noncomputable def c2088 : VerifiedNonhalting4 := ⟨c2088M,
  GhostNGram.check_neverHalts c2088M c2088S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2088t_closed)⟩
noncomputable def c2089M : Machine 4 := unpackMachine4 17060397217
noncomputable def c2089t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33f3cf80033f08fcd3308c3e0c37ff003c7f3000c3c30f3c0ccd
noncomputable def c2089S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2089t⟩
theorem c2089t_closed : every (GhostNGram.checkLocal c2089M c2089S 1) c2089t.values = true := by
  decide +kernel
noncomputable def c2089 : VerifiedNonhalting4 := ⟨c2089M,
  GhostNGram.check_neverHalts c2089M c2089S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2089t_closed)⟩
noncomputable def c2090M : Machine 4 := unpackMachine4 17444397217
noncomputable def c2090tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf0d3334c0d03c400d0c37ff030c7f3000c3c30f3c0f31
noncomputable def c2090tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f0cfcf3eff08c3e00cccc2f308f02300bc02fc08fc2
noncomputable def c2090t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c2090tl c2090tr
noncomputable def c2090S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2090t⟩
theorem c2090tl_closed : every (GhostNGram.checkLocal c2090M c2090S 1) c2090tl.values = true := by
  decide +kernel
theorem c2090tr_closed : every (GhostNGram.checkLocal c2090M c2090S 1) c2090tr.values = true := by
  decide +kernel
theorem c2090t_closed : every (GhostNGram.checkLocal c2090M c2090S 1) c2090t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c2090tl c2090tr (by decide +kernel) c2090tl_closed c2090tr_closed
noncomputable def c2090 : VerifiedNonhalting4 := ⟨c2090M,
  GhostNGram.check_neverHalts c2090M c2090S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2090t_closed)⟩
noncomputable def c2091M : Machine 4 := unpackMachine4 17572397217
noncomputable def c2091tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f0020c308300200c3430cd3c008300d3c03400f1000c0f03000037f00d
noncomputable def c2091tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfc0fc033f000fc303f3c0fc0c330ccccf033000cc3033fc0ccf0f3
noncomputable def c2091t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12350) c2091tl c2091tr
noncomputable def c2091S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xfcf0c0), c2091t⟩
theorem c2091tl_closed : every (GhostNGram.checkLocal c2091M c2091S 2) c2091tl.values = true := by
  decide +kernel
theorem c2091tr_closed : every (GhostNGram.checkLocal c2091M c2091S 2) c2091tr.values = true := by
  decide +kernel
theorem c2091t_closed : every (GhostNGram.checkLocal c2091M c2091S 2) c2091t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12350) c2091tl c2091tr (by decide +kernel) c2091tl_closed c2091tr_closed
noncomputable def c2091 : VerifiedNonhalting4 := ⟨c2091M,
  GhostNGram.check_neverHalts c2091M c2091S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2091t_closed)⟩
noncomputable def c2092M : Machine 4 := unpackMachine4 17764397217
noncomputable def c2092t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33f3cf80333f08fcd3308c3e0c37ff003c7f3000c3c30f3c0ccd
noncomputable def c2092S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2092t⟩
theorem c2092t_closed : every (GhostNGram.checkLocal c2092M c2092S 1) c2092t.values = true := by
  decide +kernel
noncomputable def c2092 : VerifiedNonhalting4 := ⟨c2092M,
  GhostNGram.check_neverHalts c2092M c2092S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2092t_closed)⟩
noncomputable def c2093M : Machine 4 := unpackMachine4 17828397217
noncomputable def c2093tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3433103c7cf000c3c30fcc3ff0
noncomputable def c2093tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfcf3e00ccfc23f340c23308c3e
noncomputable def c2093t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c2093tl c2093tr
noncomputable def c2093S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2093t⟩
theorem c2093tl_closed : every (GhostNGram.checkLocal c2093M c2093S 1) c2093tl.values = true := by
  decide +kernel
theorem c2093tr_closed : every (GhostNGram.checkLocal c2093M c2093S 1) c2093tr.values = true := by
  decide +kernel
theorem c2093t_closed : every (GhostNGram.checkLocal c2093M c2093S 1) c2093t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c2093tl c2093tr (by decide +kernel) c2093tl_closed c2093tr_closed
noncomputable def c2093 : VerifiedNonhalting4 := ⟨c2093M,
  GhostNGram.check_neverHalts c2093M c2093S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2093t_closed)⟩
noncomputable def c2094M : Machine 4 := unpackMachine4 17892397217
noncomputable def c2094tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33340f10c37cf000c3c30fcc3ff0
noncomputable def c2094tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfc0f30fccf3e3308fc230f8033
noncomputable def c2094t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c2094tl c2094tr
noncomputable def c2094S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2094t⟩
theorem c2094tl_closed : every (GhostNGram.checkLocal c2094M c2094S 1) c2094tl.values = true := by
  decide +kernel
theorem c2094tr_closed : every (GhostNGram.checkLocal c2094M c2094S 1) c2094tr.values = true := by
  decide +kernel
theorem c2094t_closed : every (GhostNGram.checkLocal c2094M c2094S 1) c2094t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c2094tl c2094tr (by decide +kernel) c2094tl_closed c2094tr_closed
noncomputable def c2094 : VerifiedNonhalting4 := ⟨c2094M,
  GhostNGram.check_neverHalts c2094M c2094S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2094t_closed)⟩
noncomputable def c2095M : Machine 4 := unpackMachine4 16932557217
noncomputable def c2095t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33f003fc0f030c0f8033e00f0c30cd00f3430f0000c0f030003c430c2
noncomputable def c2095S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 2 3 2 0xc0), c2095t⟩
theorem c2095t_closed : every (GhostNGram.checkLocal c2095M c2095S 2) c2095t.values = true := by
  decide +kernel
noncomputable def c2095 : VerifiedNonhalting4 := ⟨c2095M,
  GhostNGram.check_neverHalts c2095M c2095S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2095t_closed)⟩
noncomputable def c2096M : Machine 4 := unpackMachine4 17060557217
noncomputable def c2096tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccd3fc3ff003c4cf000c3c30fcc3cf0
noncomputable def c2096tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfcf3e0c0cc3e3f34cc23f0833e
noncomputable def c2096t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c2096tl c2096tr
noncomputable def c2096S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2096t⟩
theorem c2096tl_closed : every (GhostNGram.checkLocal c2096M c2096S 1) c2096tl.values = true := by
  decide +kernel
theorem c2096tr_closed : every (GhostNGram.checkLocal c2096M c2096S 1) c2096tr.values = true := by
  decide +kernel
theorem c2096t_closed : every (GhostNGram.checkLocal c2096M c2096S 1) c2096t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c2096tl c2096tr (by decide +kernel) c2096tl_closed c2096tr_closed
noncomputable def c2096 : VerifiedNonhalting4 := ⟨c2096M,
  GhostNGram.check_neverHalts c2096M c2096S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2096t_closed)⟩
noncomputable def c2097M : Machine 4 := unpackMachine4 17764557217
noncomputable def c2097tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccd3fc3ff003c4cf000c3c30fcc3cf0
noncomputable def c2097tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfcf3e0cccc3e3f34cc23f0833e
noncomputable def c2097t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c2097tl c2097tr
noncomputable def c2097S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2097t⟩
theorem c2097tl_closed : every (GhostNGram.checkLocal c2097M c2097S 1) c2097tl.values = true := by
  decide +kernel
theorem c2097tr_closed : every (GhostNGram.checkLocal c2097M c2097S 1) c2097tr.values = true := by
  decide +kernel
theorem c2097t_closed : every (GhostNGram.checkLocal c2097M c2097S 1) c2097t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c2097tl c2097tr (by decide +kernel) c2097tl_closed c2097tr_closed
noncomputable def c2097 : VerifiedNonhalting4 := ⟨c2097M,
  GhostNGram.check_neverHalts c2097M c2097S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2097t_closed)⟩
noncomputable def c2098M : Machine 4 := unpackMachine4 17828557217
noncomputable def c2098tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf37ff003c4ccd33c3cf000c3c30fcc0ff0
noncomputable def c2098tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfc33e3cf83333308fc200083020308c3e
noncomputable def c2098t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c2098tl c2098tr
noncomputable def c2098S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2098t⟩
theorem c2098tl_closed : every (GhostNGram.checkLocal c2098M c2098S 1) c2098tl.values = true := by
  decide +kernel
theorem c2098tr_closed : every (GhostNGram.checkLocal c2098M c2098S 1) c2098tr.values = true := by
  decide +kernel
theorem c2098t_closed : every (GhostNGram.checkLocal c2098M c2098S 1) c2098t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c2098tl c2098tr (by decide +kernel) c2098tl_closed c2098tr_closed
noncomputable def c2098 : VerifiedNonhalting4 := ⟨c2098M,
  GhostNGram.check_neverHalts c2098M c2098S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2098t_closed)⟩
noncomputable def c2099M : Machine 4 := unpackMachine4 17892557217
noncomputable def c2099tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf37ff003c4ccd33c3cf000c3c30fcc0ff0
noncomputable def c2099tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f0ccc0f30fcc33e3308fc230f8f3e
noncomputable def c2099t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c2099tl c2099tr
noncomputable def c2099S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2099t⟩
theorem c2099tl_closed : every (GhostNGram.checkLocal c2099M c2099S 1) c2099tl.values = true := by
  decide +kernel
theorem c2099tr_closed : every (GhostNGram.checkLocal c2099M c2099S 1) c2099tr.values = true := by
  decide +kernel
theorem c2099t_closed : every (GhostNGram.checkLocal c2099M c2099S 1) c2099t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c2099tl c2099tr (by decide +kernel) c2099tl_closed c2099tr_closed
noncomputable def c2099 : VerifiedNonhalting4 := ⟨c2099M,
  GhostNGram.check_neverHalts c2099M c2099S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2099t_closed)⟩
noncomputable def c2100M : Machine 4 := unpackMachine4 16676717217
noncomputable def c2100t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x33f3308c3e03c4030f0c0ccd
noncomputable def c2100S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2100t⟩
theorem c2100t_closed : every (GhostNGram.checkLocal c2100M c2100S 1) c2100t.values = true := by
  decide +kernel
noncomputable def c2100 : VerifiedNonhalting4 := ⟨c2100M,
  GhostNGram.check_neverHalts c2100M c2100S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2100t_closed)⟩
noncomputable def c2101M : Machine 4 := unpackMachine4 16677037237
noncomputable def c2101t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcfc33f3cfcc3e33cbcf2f0f8ccd33c7cf1f030030c0c3c3003c7ccd
noncomputable def c2101S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2101t⟩
theorem c2101t_closed : every (GhostNGram.checkLocal c2101M c2101S 1) c2101t.values = true := by
  decide +kernel
noncomputable def c2101 : VerifiedNonhalting4 := ⟨c2101M,
  GhostNGram.check_neverHalts c2101M c2101S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2101t_closed)⟩
noncomputable def c2102M : Machine 4 := unpackMachine4 16677037257
noncomputable def c2102t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcff33f3cfcc3e33cbcf20cffccdc3c4ccdc0c4030f0c3c0c03c4c32
noncomputable def c2102S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2102t⟩
theorem c2102t_closed : every (GhostNGram.checkLocal c2102M c2102S 1) c2102t.values = true := by
  decide +kernel
noncomputable def c2102 : VerifiedNonhalting4 := ⟨c2102M,
  GhostNGram.check_neverHalts c2102M c2102S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2102t_closed)⟩
noncomputable def c2103M : Machine 4 := unpackMachine4 16677037337
noncomputable def c2103t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfcccd33c8c3e3033c0c00c3c3000300f1
noncomputable def c2103S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2103t⟩
theorem c2103t_closed : every (GhostNGram.checkLocal c2103M c2103S 1) c2103t.values = true := by
  decide +kernel
noncomputable def c2103 : VerifiedNonhalting4 := ⟨c2103M,
  GhostNGram.check_neverHalts c2103M c2103S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2103t_closed)⟩
noncomputable def c2104M : Machine 4 := unpackMachine4 16677037357
noncomputable def c2104t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f0cfcc3233c8c3e03c4c0d00c3c30f030ccd
noncomputable def c2104S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2104t⟩
theorem c2104t_closed : every (GhostNGram.checkLocal c2104M c2104S 1) c2104t.values = true := by
  decide +kernel
noncomputable def c2104 : VerifiedNonhalting4 := ⟨c2104M,
  GhostNGram.check_neverHalts c2104M c2104S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2104t_closed)⟩
noncomputable def c2105M : Machine 4 := unpackMachine4 16677037377
noncomputable def c2105t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfccf230f80f100c3c30f030ccd
noncomputable def c2105S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2105t⟩
theorem c2105t_closed : every (GhostNGram.checkLocal c2105M c2105S 1) c2105t.values = true := by
  decide +kernel
noncomputable def c2105 : VerifiedNonhalting4 := ⟨c2105M,
  GhostNGram.check_neverHalts c2105M c2105S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2105t_closed)⟩
noncomputable def c2106M : Machine 4 := unpackMachine4 16677037397
noncomputable def c2106t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f3f0cfcf3f30ffcf230fbc3ff0c8ccdf337c0c00c3c3003c4cf2
noncomputable def c2106S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2106t⟩
theorem c2106t_closed : every (GhostNGram.checkLocal c2106M c2106S 1) c2106t.values = true := by
  decide +kernel
noncomputable def c2106 : VerifiedNonhalting4 := ⟨c2106M,
  GhostNGram.check_neverHalts c2106M c2106S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2106t_closed)⟩
noncomputable def c2107M : Machine 4 := unpackMachine4 16677037437
noncomputable def c2107t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cfff3ff3c8c3e0cfcccdf337c3c00c3c3003c4cf2
noncomputable def c2107S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2107t⟩
theorem c2107t_closed : every (GhostNGram.checkLocal c2107M c2107S 1) c2107t.values = true := by
  decide +kernel
noncomputable def c2107 : VerifiedNonhalting4 := ⟨c2107M,
  GhostNGram.check_neverHalts c2107M c2107S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2107t_closed)⟩
noncomputable def c2108M : Machine 4 := unpackMachine4 16677037457
noncomputable def c2108t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cfff3f30f8cf2f3c833ff3340f13337c3c00c3c30f0c7c32
noncomputable def c2108S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2108t⟩
theorem c2108t_closed : every (GhostNGram.checkLocal c2108M c2108S 1) c2108t.values = true := by
  decide +kernel
noncomputable def c2108 : VerifiedNonhalting4 := ⟨c2108M,
  GhostNGram.check_neverHalts c2108M c2108S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2108t_closed)⟩
noncomputable def c2109M : Machine 4 := unpackMachine4 16677037477
noncomputable def c2109t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf3ffcfcc3e33cbcf20cfcccdf337c3c00c3c3003c7c32
noncomputable def c2109S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2109t⟩
theorem c2109t_closed : every (GhostNGram.checkLocal c2109M c2109S 1) c2109t.values = true := by
  decide +kernel
noncomputable def c2109 : VerifiedNonhalting4 := ⟨c2109M,
  GhostNGram.check_neverHalts c2109M c2109S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2109t_closed)⟩
noncomputable def c2110M : Machine 4 := unpackMachine4 16677037537
noncomputable def c2110tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffcf3f03fc3ff3c3c00c3c300fc0cfc
noncomputable def c2110tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfccfe3ff8ff20fc4ccd33c8c3e
noncomputable def c2110t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c2110tl c2110tr
noncomputable def c2110S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2110t⟩
theorem c2110tl_closed : every (GhostNGram.checkLocal c2110M c2110S 1) c2110tl.values = true := by
  decide +kernel
theorem c2110tr_closed : every (GhostNGram.checkLocal c2110M c2110S 1) c2110tr.values = true := by
  decide +kernel
theorem c2110t_closed : every (GhostNGram.checkLocal c2110M c2110S 1) c2110t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c2110tl c2110tr (by decide +kernel) c2110tl_closed c2110tr_closed
noncomputable def c2110 : VerifiedNonhalting4 := ⟨c2110M,
  GhostNGram.check_neverHalts c2110M c2110S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2110t_closed)⟩
noncomputable def c2111M : Machine 4 := unpackMachine4 16677037557
noncomputable def c2111t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfccf230f80f100c3c30f0f0ccd
noncomputable def c2111S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2111t⟩
theorem c2111t_closed : every (GhostNGram.checkLocal c2111M c2111S 1) c2111t.values = true := by
  decide +kernel
noncomputable def c2111 : VerifiedNonhalting4 := ⟨c2111M,
  GhostNGram.check_neverHalts c2111M c2111S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2111t_closed)⟩
noncomputable def c2112M : Machine 4 := unpackMachine4 16677037577
noncomputable def c2112t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f33c8c3e33f80f100c3c30f0f0ccd
noncomputable def c2112S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2112t⟩
theorem c2112t_closed : every (GhostNGram.checkLocal c2112M c2112S 1) c2112t.values = true := by
  decide +kernel
noncomputable def c2112 : VerifiedNonhalting4 := ⟨c2112M,
  GhostNGram.check_neverHalts c2112M c2112S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2112t_closed)⟩
noncomputable def c2113M : Machine 4 := unpackMachine4 16677037597
noncomputable def c2113t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cfffcfccff0cfcc3ef0f8f3f33c8ccdf337c3c00c3c3003c7cf2
noncomputable def c2113S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2113t⟩
theorem c2113t_closed : every (GhostNGram.checkLocal c2113M c2113S 1) c2113t.values = true := by
  decide +kernel
noncomputable def c2113 : VerifiedNonhalting4 := ⟨c2113M,
  GhostNGram.check_neverHalts c2113M c2113S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2113t_closed)⟩
noncomputable def c2114M : Machine 4 := unpackMachine4 16677197217
noncomputable def c2114t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcfc33f3cfcc3ff3c8c3ef0ffc323337ccd03c4030f0c3c31f034cf2
noncomputable def c2114S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2114t⟩
theorem c2114t_closed : every (GhostNGram.checkLocal c2114M c2114S 1) c2114t.values = true := by
  decide +kernel
noncomputable def c2114 : VerifiedNonhalting4 := ⟨c2114M,
  GhostNGram.check_neverHalts c2114M c2114S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2114t_closed)⟩
noncomputable def c2115M : Machine 4 := unpackMachine4 16677357217
noncomputable def c2115t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cfff3f30fbc3e0cffccd33c80f100c3c303337cf2
noncomputable def c2115S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2115t⟩
theorem c2115t_closed : every (GhostNGram.checkLocal c2115M c2115S 1) c2115t.values = true := by
  decide +kernel
noncomputable def c2115 : VerifiedNonhalting4 := ⟨c2115M,
  GhostNGram.check_neverHalts c2115M c2115S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2115t_closed)⟩
noncomputable def c2116M : Machine 4 := unpackMachine4 16741517217
noncomputable def c2116tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c32f3c4ccdf3340f100c3030f0c0cf1
noncomputable def c2116tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcfc33f3cffc03f3c8c3ef0fbc3f
noncomputable def c2116t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c2116tl c2116tr
noncomputable def c2116S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2116t⟩
theorem c2116tl_closed : every (GhostNGram.checkLocal c2116M c2116S 1) c2116tl.values = true := by
  decide +kernel
theorem c2116tr_closed : every (GhostNGram.checkLocal c2116M c2116S 1) c2116tr.values = true := by
  decide +kernel
theorem c2116t_closed : every (GhostNGram.checkLocal c2116M c2116S 1) c2116t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c2116tl c2116tr (by decide +kernel) c2116tl_closed c2116tr_closed
noncomputable def c2116 : VerifiedNonhalting4 := ⟨c2116M,
  GhostNGram.check_neverHalts c2116M c2116S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2116t_closed)⟩
noncomputable def c2117M : Machine 4 := unpackMachine4 16805517217
noncomputable def c2117tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c323337ccd30c80f100c3c30c0c70f1
noncomputable def c2117tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcff33f3cffc3ff3c8c3ef00c33f
noncomputable def c2117t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c2117tl c2117tr
noncomputable def c2117S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2117t⟩
theorem c2117tl_closed : every (GhostNGram.checkLocal c2117M c2117S 1) c2117tl.values = true := by
  decide +kernel
theorem c2117tr_closed : every (GhostNGram.checkLocal c2117M c2117S 1) c2117tr.values = true := by
  decide +kernel
theorem c2117t_closed : every (GhostNGram.checkLocal c2117M c2117S 1) c2117t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c2117tl c2117tr (by decide +kernel) c2117tl_closed c2117tr_closed
noncomputable def c2117 : VerifiedNonhalting4 := ⟨c2117M,
  GhostNGram.check_neverHalts c2117M c2117S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2117t_closed)⟩
noncomputable def c2118M : Machine 4 := unpackMachine4 16869517217
noncomputable def c2118tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf2f337032f0cb0f100c3c3003c4ccd
noncomputable def c2118tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcff33f3cffc3f30f8c03f00c33f
noncomputable def c2118t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c2118tl c2118tr
noncomputable def c2118S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2118t⟩
theorem c2118tl_closed : every (GhostNGram.checkLocal c2118M c2118S 1) c2118tl.values = true := by
  decide +kernel
theorem c2118tr_closed : every (GhostNGram.checkLocal c2118M c2118S 1) c2118tr.values = true := by
  decide +kernel
theorem c2118t_closed : every (GhostNGram.checkLocal c2118M c2118S 1) c2118t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c2118tl c2118tr (by decide +kernel) c2118tl_closed c2118tr_closed
noncomputable def c2118 : VerifiedNonhalting4 := ⟨c2118M,
  GhostNGram.check_neverHalts c2118M c2118S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2118t_closed)⟩
noncomputable def c2119M : Machine 4 := unpackMachine4 16933517217
noncomputable def c2119tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf2f337c3233cb0f100c3c3003c4ccd
noncomputable def c2119tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcff33f3cffc3f000f003f00c33f
noncomputable def c2119t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c2119tl c2119tr
noncomputable def c2119S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2119t⟩
theorem c2119tl_closed : every (GhostNGram.checkLocal c2119M c2119S 1) c2119tl.values = true := by
  decide +kernel
theorem c2119tr_closed : every (GhostNGram.checkLocal c2119M c2119S 1) c2119tr.values = true := by
  decide +kernel
theorem c2119t_closed : every (GhostNGram.checkLocal c2119M c2119S 1) c2119t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c2119tl c2119tr (by decide +kernel) c2119tl_closed c2119tr_closed
noncomputable def c2119 : VerifiedNonhalting4 := ⟨c2119M,
  GhostNGram.check_neverHalts c2119M c2119S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2119t_closed)⟩
noncomputable def c2120M : Machine 4 := unpackMachine4 17125517217
noncomputable def c2120tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c323337ccd30c8c0d00c3c3003c7c0d
noncomputable def c2120tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3ff0fc33f3cfc03ff3c8c3ef00cc3f
noncomputable def c2120t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c2120tl c2120tr
noncomputable def c2120S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2120t⟩
theorem c2120tl_closed : every (GhostNGram.checkLocal c2120M c2120S 1) c2120tl.values = true := by
  decide +kernel
theorem c2120tr_closed : every (GhostNGram.checkLocal c2120M c2120S 1) c2120tr.values = true := by
  decide +kernel
theorem c2120t_closed : every (GhostNGram.checkLocal c2120M c2120S 1) c2120t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c2120tl c2120tr (by decide +kernel) c2120tl_closed c2120tr_closed
noncomputable def c2120 : VerifiedNonhalting4 := ⟨c2120M,
  GhostNGram.check_neverHalts c2120M c2120S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2120t_closed)⟩
noncomputable def c2121M : Machine 4 := unpackMachine4 17189517217
noncomputable def c2121t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f3f0cfcf3ff00cc3ef0fbc3f33cbccdf0c80f100c3c303337cf2
noncomputable def c2121S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2121t⟩
theorem c2121t_closed : every (GhostNGram.checkLocal c2121M c2121S 1) c2121t.values = true := by
  decide +kernel
noncomputable def c2121 : VerifiedNonhalting4 := ⟨c2121M,
  GhostNGram.check_neverHalts c2121M c2121S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2121t_closed)⟩
noncomputable def c2122M : Machine 4 := unpackMachine4 17253517217
noncomputable def c2122t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f3f0cfcf3f30fcc3ef00fc3f33cbccdf0c80f100c3c303337cf2
noncomputable def c2122S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2122t⟩
theorem c2122t_closed : every (GhostNGram.checkLocal c2122M c2122S 1) c2122t.values = true := by
  decide +kernel
noncomputable def c2122 : VerifiedNonhalting4 := ⟨c2122M,
  GhostNGram.check_neverHalts c2122M c2122S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2122t_closed)⟩
noncomputable def c2123M : Machine 4 := unpackMachine4 17381517217
noncomputable def c2123t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cfff3ff0fcc3ef0cc33f33cbccdf0c80f100c3c303337cf2
noncomputable def c2123S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2123t⟩
theorem c2123t_closed : every (GhostNGram.checkLocal c2123M c2123S 1) c2123t.values = true := by
  decide +kernel
noncomputable def c2123 : VerifiedNonhalting4 := ⟨c2123M,
  GhostNGram.check_neverHalts c2123M c2123S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2123t_closed)⟩
noncomputable def c2124M : Machine 4 := unpackMachine4 17445517217
noncomputable def c2124t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f3f0cfcf3ff0cfcf230fbc3ff0c8ccdf337c3100c3c3003c4cf2
noncomputable def c2124S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2124t⟩
theorem c2124t_closed : every (GhostNGram.checkLocal c2124M c2124S 1) c2124t.values = true := by
  decide +kernel
noncomputable def c2124 : VerifiedNonhalting4 := ⟨c2124M,
  GhostNGram.check_neverHalts c2124M c2124S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2124t_closed)⟩
noncomputable def c2125M : Machine 4 := unpackMachine4 17509517217
noncomputable def c2125t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cfff3ff0fcc3ef0cc33f33cbccdf0c80f100c3c303337cf2
noncomputable def c2125S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2125t⟩
theorem c2125t_closed : every (GhostNGram.checkLocal c2125M c2125S 1) c2125t.values = true := by
  decide +kernel
noncomputable def c2125 : VerifiedNonhalting4 := ⟨c2125M,
  GhostNGram.check_neverHalts c2125M c2125S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2125t_closed)⟩
noncomputable def c2126M : Machine 4 := unpackMachine4 17573517217
noncomputable def c2126t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cfff3ff0fcc3ef0cc33f33cbccdf0c80f100c3c303337cf2
noncomputable def c2126S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2126t⟩
theorem c2126t_closed : every (GhostNGram.checkLocal c2126M c2126S 1) c2126t.values = true := by
  decide +kernel
noncomputable def c2126 : VerifiedNonhalting4 := ⟨c2126M,
  GhostNGram.check_neverHalts c2126M c2126S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2126t_closed)⟩
noncomputable def c2127M : Machine 4 := unpackMachine4 17765517217
noncomputable def c2127t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cfff3ff0fcc3ef0cc33f33cbccdf0c80f100c3c303337cf2
noncomputable def c2127S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2127t⟩
theorem c2127t_closed : every (GhostNGram.checkLocal c2127M c2127S 1) c2127t.values = true := by
  decide +kernel
noncomputable def c2127 : VerifiedNonhalting4 := ⟨c2127M,
  GhostNGram.check_neverHalts c2127M c2127S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2127t_closed)⟩
noncomputable def c2128M : Machine 4 := unpackMachine4 17893517217
noncomputable def c2128tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3cbc3233c8ccd00c3c3003c7ccd
noncomputable def c2128tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3fff3f33fc33ff0fbc33f0fcf3f
noncomputable def c2128t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c2128tl c2128tr
noncomputable def c2128S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2128t⟩
theorem c2128tl_closed : every (GhostNGram.checkLocal c2128M c2128S 1) c2128tl.values = true := by
  decide +kernel
theorem c2128tr_closed : every (GhostNGram.checkLocal c2128M c2128S 1) c2128tr.values = true := by
  decide +kernel
theorem c2128t_closed : every (GhostNGram.checkLocal c2128M c2128S 1) c2128t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c2128tl c2128tr (by decide +kernel) c2128tl_closed c2128tr_closed
noncomputable def c2128 : VerifiedNonhalting4 := ⟨c2128M,
  GhostNGram.check_neverHalts c2128M c2128S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2128t_closed)⟩
noncomputable def c2129M : Machine 4 := unpackMachine4 16677837237
noncomputable def c2129t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfcccd33c8c3e03303cc00c3c3000300f1
noncomputable def c2129S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2129t⟩
theorem c2129t_closed : every (GhostNGram.checkLocal c2129M c2129S 1) c2129t.values = true := by
  decide +kernel
noncomputable def c2129 : VerifiedNonhalting4 := ⟨c2129M,
  GhostNGram.check_neverHalts c2129M c2129S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2129t_closed)⟩
noncomputable def c2130M : Machine 4 := unpackMachine4 16677837297
noncomputable def c2130t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff33c8c3e0cfc0f100c3c300f30ccd
noncomputable def c2130S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2130t⟩
theorem c2130t_closed : every (GhostNGram.checkLocal c2130M c2130S 1) c2130t.values = true := by
  decide +kernel
noncomputable def c2130 : VerifiedNonhalting4 := ⟨c2130M,
  GhostNGram.check_neverHalts c2130M c2130S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2130t_closed)⟩
noncomputable def c2131M : Machine 4 := unpackMachine4 16677837337
noncomputable def c2131t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33f30f8f3e33c8ccd3f34ff20f33cf0ffc033000c3c30fcc00f1
noncomputable def c2131S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2131t⟩
theorem c2131t_closed : every (GhostNGram.checkLocal c2131M c2131S 1) c2131t.values = true := by
  decide +kernel
noncomputable def c2131 : VerifiedNonhalting4 := ⟨c2131M,
  GhostNGram.check_neverHalts c2131M c2131S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2131t_closed)⟩
noncomputable def c2132M : Machine 4 := unpackMachine4 16677837357
noncomputable def c2132t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfccf23fc8c3e0cc40f100c3c300f30ccd
noncomputable def c2132S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2132t⟩
theorem c2132t_closed : every (GhostNGram.checkLocal c2132M c2132S 1) c2132t.values = true := by
  decide +kernel
noncomputable def c2132 : VerifiedNonhalting4 := ⟨c2132M,
  GhostNGram.check_neverHalts c2132M c2132S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2132t_closed)⟩
noncomputable def c2133M : Machine 4 := unpackMachine4 16677837377
noncomputable def c2133tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ccff33c0cfc33ccc03c3cf000c3c30fcc3ff0
noncomputable def c2133tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffe0cfcc3e3cf8cfe0cc8cf20fc4ccd3f34ff2
noncomputable def c2133t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c2133tl c2133tr
noncomputable def c2133S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2133t⟩
theorem c2133tl_closed : every (GhostNGram.checkLocal c2133M c2133S 1) c2133tl.values = true := by
  decide +kernel
theorem c2133tr_closed : every (GhostNGram.checkLocal c2133M c2133S 1) c2133tr.values = true := by
  decide +kernel
theorem c2133t_closed : every (GhostNGram.checkLocal c2133M c2133S 1) c2133t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c2133tl c2133tr (by decide +kernel) c2133tl_closed c2133tr_closed
noncomputable def c2133 : VerifiedNonhalting4 := ⟨c2133M,
  GhostNGram.check_neverHalts c2133M c2133S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2133t_closed)⟩
noncomputable def c2134M : Machine 4 := unpackMachine4 16677837437
noncomputable def c2134tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfff03fc3ff0cfc00c3c30f0f3cfc
noncomputable def c2134tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcfc33f3cffcf23337ccd33c8c3e
noncomputable def c2134t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c2134tl c2134tr
noncomputable def c2134S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2134t⟩
theorem c2134tl_closed : every (GhostNGram.checkLocal c2134M c2134S 1) c2134tl.values = true := by
  decide +kernel
theorem c2134tr_closed : every (GhostNGram.checkLocal c2134M c2134S 1) c2134tr.values = true := by
  decide +kernel
theorem c2134t_closed : every (GhostNGram.checkLocal c2134M c2134S 1) c2134t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c2134tl c2134tr (by decide +kernel) c2134tl_closed c2134tr_closed
noncomputable def c2134 : VerifiedNonhalting4 := ⟨c2134M,
  GhostNGram.check_neverHalts c2134M c2134S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2134t_closed)⟩
noncomputable def c2135M : Machine 4 := unpackMachine4 16677837457
noncomputable def c2135t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfccf230f80f100c3c300ff0ccd
noncomputable def c2135S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2135t⟩
theorem c2135t_closed : every (GhostNGram.checkLocal c2135M c2135S 1) c2135t.values = true := by
  decide +kernel
noncomputable def c2135 : VerifiedNonhalting4 := ⟨c2135M,
  GhostNGram.check_neverHalts c2135M c2135S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2135t_closed)⟩
noncomputable def c2136M : Machine 4 := unpackMachine4 16677837477
noncomputable def c2136tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3334ffcfff00f133f3cfc00c3c30f0f03fc
noncomputable def c2136tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcffcfe0cfcf3f30fbc3ef0c8cf2f3c8cfe
noncomputable def c2136t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c2136tl c2136tr
noncomputable def c2136S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2136t⟩
theorem c2136tl_closed : every (GhostNGram.checkLocal c2136M c2136S 1) c2136tl.values = true := by
  decide +kernel
theorem c2136tr_closed : every (GhostNGram.checkLocal c2136M c2136S 1) c2136tr.values = true := by
  decide +kernel
theorem c2136t_closed : every (GhostNGram.checkLocal c2136M c2136S 1) c2136t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c2136tl c2136tr (by decide +kernel) c2136tl_closed c2136tr_closed
noncomputable def c2136 : VerifiedNonhalting4 := ⟨c2136M,
  GhostNGram.check_neverHalts c2136M c2136S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2136t_closed)⟩
noncomputable def c2137M : Machine 4 := unpackMachine4 16677837497
noncomputable def c2137tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3340f13334ffc00c3c300ff3ffc
noncomputable def c2137tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3fff3f33fc33ff3c8c3ef0f8f3f
noncomputable def c2137t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c2137tl c2137tr
noncomputable def c2137S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2137t⟩
theorem c2137tl_closed : every (GhostNGram.checkLocal c2137M c2137S 1) c2137tl.values = true := by
  decide +kernel
theorem c2137tr_closed : every (GhostNGram.checkLocal c2137M c2137S 1) c2137tr.values = true := by
  decide +kernel
theorem c2137t_closed : every (GhostNGram.checkLocal c2137M c2137S 1) c2137t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c2137tl c2137tr (by decide +kernel) c2137tl_closed c2137tr_closed
noncomputable def c2137 : VerifiedNonhalting4 := ⟨c2137M,
  GhostNGram.check_neverHalts c2137M c2137S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2137t_closed)⟩
noncomputable def c2138M : Machine 4 := unpackMachine4 16677837537
noncomputable def c2138tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffcf3f03fc3ff3c3c00c3c300fc0cfc
noncomputable def c2138tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfccfe3ff8ff20fc4ccd33c8c3e
noncomputable def c2138t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c2138tl c2138tr
noncomputable def c2138S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2138t⟩
theorem c2138tl_closed : every (GhostNGram.checkLocal c2138M c2138S 1) c2138tl.values = true := by
  decide +kernel
theorem c2138tr_closed : every (GhostNGram.checkLocal c2138M c2138S 1) c2138tr.values = true := by
  decide +kernel
theorem c2138t_closed : every (GhostNGram.checkLocal c2138M c2138S 1) c2138t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c2138tl c2138tr (by decide +kernel) c2138tl_closed c2138tr_closed
noncomputable def c2138 : VerifiedNonhalting4 := ⟨c2138M,
  GhostNGram.check_neverHalts c2138M c2138S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2138t_closed)⟩
noncomputable def c2139M : Machine 4 := unpackMachine4 16677837557
noncomputable def c2139t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcfccfe3ff8ff23f34cf230f83f1fff00f1f3f0030f0c3c3c0ff0ccd
noncomputable def c2139S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2139t⟩
theorem c2139t_closed : every (GhostNGram.checkLocal c2139M c2139S 1) c2139t.values = true := by
  decide +kernel
noncomputable def c2139 : VerifiedNonhalting4 := ⟨c2139M,
  GhostNGram.check_neverHalts c2139M c2139S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2139t_closed)⟩
noncomputable def c2140M : Machine 4 := unpackMachine4 16677837577
noncomputable def c2140tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c43fcfff3c3c00c3c300fc3cfc
noncomputable def c2140tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfccfe3ff8ff23334cf20fc8c3e
noncomputable def c2140t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c2140tl c2140tr
noncomputable def c2140S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2140t⟩
theorem c2140tl_closed : every (GhostNGram.checkLocal c2140M c2140S 1) c2140tl.values = true := by
  decide +kernel
theorem c2140tr_closed : every (GhostNGram.checkLocal c2140M c2140S 1) c2140tr.values = true := by
  decide +kernel
theorem c2140t_closed : every (GhostNGram.checkLocal c2140M c2140S 1) c2140t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c2140tl c2140tr (by decide +kernel) c2140tl_closed c2140tr_closed
noncomputable def c2140 : VerifiedNonhalting4 := ⟨c2140M,
  GhostNGram.check_neverHalts c2140M c2140S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2140t_closed)⟩
noncomputable def c2141M : Machine 4 := unpackMachine4 16933997217
noncomputable def c2141t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33f003fc303e03c0c03c30c33403cd000c0f030003c430f2
noncomputable def c2141S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 2 3 2 0xc0), c2141t⟩
theorem c2141t_closed : every (GhostNGram.checkLocal c2141M c2141S 2) c2141t.values = true := by
  decide +kernel
noncomputable def c2141 : VerifiedNonhalting4 := ⟨c2141M,
  GhostNGram.check_neverHalts c2141M c2141S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2141t_closed)⟩
noncomputable def c2142M : Machine 4 := unpackMachine4 17061997217
noncomputable def c2142t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33f3cf83033fc8fcd33c8c3e3337ff003c7f3000c3c30f3c03cd
noncomputable def c2142S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2142t⟩
theorem c2142t_closed : every (GhostNGram.checkLocal c2142M c2142S 1) c2142t.values = true := by
  decide +kernel
noncomputable def c2142 : VerifiedNonhalting4 := ⟨c2142M,
  GhostNGram.check_neverHalts c2142M c2142S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2142t_closed)⟩
noncomputable def c2143M : Machine 4 := unpackMachine4 17189997217
noncomputable def c2143t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcfcf3e0c0cff200c8cf230f83cd03c4ccdf3c0030f0c3f30ffc0fcd
noncomputable def c2143S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2143t⟩
theorem c2143t_closed : every (GhostNGram.checkLocal c2143M c2143S 1) c2143t.values = true := by
  decide +kernel
noncomputable def c2143 : VerifiedNonhalting4 := ⟨c2143M,
  GhostNGram.check_neverHalts c2143M c2143S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2143t_closed)⟩
noncomputable def c2144M : Machine 4 := unpackMachine4 17765997217
noncomputable def c2144t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33f3cf83333fc8fcd33c8c3e3337ff003c7f3000c3c30f3c03cd
noncomputable def c2144S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2144t⟩
theorem c2144t_closed : every (GhostNGram.checkLocal c2144M c2144S 1) c2144t.values = true := by
  decide +kernel
noncomputable def c2144 : VerifiedNonhalting4 := ⟨c2144M,
  GhostNGram.check_neverHalts c2144M c2144S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2144t_closed)⟩
noncomputable def c2145M : Machine 4 := unpackMachine4 17893997217
noncomputable def c2145tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf340f13337cf000c3c30fcc3ff0
noncomputable def c2145tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfc0f30fccf3e33c8ff230f8333
noncomputable def c2145t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c2145tl c2145tr
noncomputable def c2145S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2145t⟩
theorem c2145tl_closed : every (GhostNGram.checkLocal c2145M c2145S 1) c2145tl.values = true := by
  decide +kernel
theorem c2145tr_closed : every (GhostNGram.checkLocal c2145M c2145S 1) c2145tr.values = true := by
  decide +kernel
theorem c2145t_closed : every (GhostNGram.checkLocal c2145M c2145S 1) c2145t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c2145tl c2145tr (by decide +kernel) c2145tl_closed c2145tr_closed
noncomputable def c2145 : VerifiedNonhalting4 := ⟨c2145M,
  GhostNGram.check_neverHalts c2145M c2145S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2145t_closed)⟩
noncomputable def c2146M : Machine 4 := unpackMachine4 16678157237
noncomputable def c2146t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33fccfc3fe33c8c3ecff80f1c3c700c00c3c303330ccd
noncomputable def c2146S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2146t⟩
theorem c2146t_closed : every (GhostNGram.checkLocal c2146M c2146S 1) c2146t.values = true := by
  decide +kernel
noncomputable def c2146 : VerifiedNonhalting4 := ⟨c2146M,
  GhostNGram.check_neverHalts c2146M c2146S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2146t_closed)⟩
noncomputable def c2147M : Machine 4 := unpackMachine4 16678157337
noncomputable def c2147tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f3030c3333cf000c3c30fcc3ff0
noncomputable def c2147tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfcf3e0ff8ff23334fcd33c8c3e
noncomputable def c2147t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c2147tl c2147tr
noncomputable def c2147S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2147t⟩
theorem c2147tl_closed : every (GhostNGram.checkLocal c2147M c2147S 1) c2147tl.values = true := by
  decide +kernel
theorem c2147tr_closed : every (GhostNGram.checkLocal c2147M c2147S 1) c2147tr.values = true := by
  decide +kernel
theorem c2147t_closed : every (GhostNGram.checkLocal c2147M c2147S 1) c2147t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c2147tl c2147tr (by decide +kernel) c2147tl_closed c2147tr_closed
noncomputable def c2147 : VerifiedNonhalting4 := ⟨c2147M,
  GhostNGram.check_neverHalts c2147M c2147S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2147t_closed)⟩
noncomputable def c2148M : Machine 4 := unpackMachine4 16678157397
noncomputable def c2148t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f33c8c3e0ff80f100c3c303330ccd
noncomputable def c2148S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2148t⟩
theorem c2148t_closed : every (GhostNGram.checkLocal c2148M c2148S 1) c2148t.values = true := by
  decide +kernel
noncomputable def c2148 : VerifiedNonhalting4 := ⟨c2148M,
  GhostNGram.check_neverHalts c2148M c2148S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2148t_closed)⟩
noncomputable def c2149M : Machine 4 := unpackMachine4 16678157437
noncomputable def c2149tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3340f13334cfc00c3c30f0f3cfc
noncomputable def c2149tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcfc33f3cfcffef3c8c3e0ffbffe
noncomputable def c2149t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c2149tl c2149tr
noncomputable def c2149S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2149t⟩
theorem c2149tl_closed : every (GhostNGram.checkLocal c2149M c2149S 1) c2149tl.values = true := by
  decide +kernel
theorem c2149tr_closed : every (GhostNGram.checkLocal c2149M c2149S 1) c2149tr.values = true := by
  decide +kernel
theorem c2149t_closed : every (GhostNGram.checkLocal c2149M c2149S 1) c2149t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c2149tl c2149tr (by decide +kernel) c2149tl_closed c2149tr_closed
noncomputable def c2149 : VerifiedNonhalting4 := ⟨c2149M,
  GhostNGram.check_neverHalts c2149M c2149S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2149t_closed)⟩
noncomputable def c2150M : Machine 4 := unpackMachine4 16678157457
noncomputable def c2150tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0c8cf2f034ccdf337cfcf0c7c3c00c3c3033f00f1
noncomputable def c2150tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3ffcfcc3ff0fc33f0ff8ffe30f8cfef3fbffe
noncomputable def c2150t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c2150tl c2150tr
noncomputable def c2150S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2150t⟩
theorem c2150tl_closed : every (GhostNGram.checkLocal c2150M c2150S 1) c2150tl.values = true := by
  decide +kernel
theorem c2150tr_closed : every (GhostNGram.checkLocal c2150M c2150S 1) c2150tr.values = true := by
  decide +kernel
theorem c2150t_closed : every (GhostNGram.checkLocal c2150M c2150S 1) c2150t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c2150tl c2150tr (by decide +kernel) c2150tl_closed c2150tr_closed
noncomputable def c2150 : VerifiedNonhalting4 := ⟨c2150M,
  GhostNGram.check_neverHalts c2150M c2150S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2150t_closed)⟩
noncomputable def c2151M : Machine 4 := unpackMachine4 16678157477
noncomputable def c2151tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c8ccdf337cfc00c3c3033f00f1
noncomputable def c2151tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcfc33f3cfcffe30fbc3e0ffbffe
noncomputable def c2151t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c2151tl c2151tr
noncomputable def c2151S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2151t⟩
theorem c2151tl_closed : every (GhostNGram.checkLocal c2151M c2151S 1) c2151tl.values = true := by
  decide +kernel
theorem c2151tr_closed : every (GhostNGram.checkLocal c2151M c2151S 1) c2151tr.values = true := by
  decide +kernel
theorem c2151t_closed : every (GhostNGram.checkLocal c2151M c2151S 1) c2151t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c2151tl c2151tr (by decide +kernel) c2151tl_closed c2151tr_closed
noncomputable def c2151 : VerifiedNonhalting4 := ⟨c2151M,
  GhostNGram.check_neverHalts c2151M c2151S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2151t_closed)⟩
noncomputable def c2152M : Machine 4 := unpackMachine4 16678157537
noncomputable def c2152tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffcf3f03fc3ff3c3c00c3c300fc0cfc
noncomputable def c2152tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f33f83fe3ff8ff20fc4ccd33c8c3e
noncomputable def c2152t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c2152tl c2152tr
noncomputable def c2152S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2152t⟩
theorem c2152tl_closed : every (GhostNGram.checkLocal c2152M c2152S 1) c2152tl.values = true := by
  decide +kernel
theorem c2152tr_closed : every (GhostNGram.checkLocal c2152M c2152S 1) c2152tr.values = true := by
  decide +kernel
theorem c2152t_closed : every (GhostNGram.checkLocal c2152M c2152S 1) c2152t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c2152tl c2152tr (by decide +kernel) c2152tl_closed c2152tr_closed
noncomputable def c2152 : VerifiedNonhalting4 := ⟨c2152M,
  GhostNGram.check_neverHalts c2152M c2152S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2152t_closed)⟩
noncomputable def c2153M : Machine 4 := unpackMachine4 16678157577
noncomputable def c2153t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f33c8c3e0ff80f100c3c3033f0ccd
noncomputable def c2153S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2153t⟩
theorem c2153t_closed : every (GhostNGram.checkLocal c2153M c2153S 1) c2153t.values = true := by
  decide +kernel
noncomputable def c2153 : VerifiedNonhalting4 := ⟨c2153M,
  GhostNGram.check_neverHalts c2153M c2153S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2153t_closed)⟩
noncomputable def c2154M : Machine 4 := unpackMachine4 16678157597
noncomputable def c2154tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30fbc3ef334cf2f3cbcfc03c7c3c00c3c3033f0ccd
noncomputable def c2154tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ffffff33ffcff0ffc33f3cfcffef3f83fefffbf3f
noncomputable def c2154t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c2154tl c2154tr
noncomputable def c2154S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2154t⟩
theorem c2154tl_closed : every (GhostNGram.checkLocal c2154M c2154S 1) c2154tl.values = true := by
  decide +kernel
theorem c2154tr_closed : every (GhostNGram.checkLocal c2154M c2154S 1) c2154tr.values = true := by
  decide +kernel
theorem c2154t_closed : every (GhostNGram.checkLocal c2154M c2154S 1) c2154t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c2154tl c2154tr (by decide +kernel) c2154tl_closed c2154tr_closed
noncomputable def c2154 : VerifiedNonhalting4 := ⟨c2154M,
  GhostNGram.check_neverHalts c2154M c2154S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2154t_closed)⟩
noncomputable def c2155M : Machine 4 := unpackMachine4 16678317237
noncomputable def c2155tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33cbcf13337ccdf0300f100c3030f0c0cf1
noncomputable def c2155tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffff3f0ffcffff3f833f30fbc3e33f8f3f
noncomputable def c2155t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c2155tl c2155tr
noncomputable def c2155S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2155t⟩
theorem c2155tl_closed : every (GhostNGram.checkLocal c2155M c2155S 1) c2155tl.values = true := by
  decide +kernel
theorem c2155tr_closed : every (GhostNGram.checkLocal c2155M c2155S 1) c2155tr.values = true := by
  decide +kernel
theorem c2155t_closed : every (GhostNGram.checkLocal c2155M c2155S 1) c2155t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c2155tl c2155tr (by decide +kernel) c2155tl_closed c2155tr_closed
noncomputable def c2155 : VerifiedNonhalting4 := ⟨c2155M,
  GhostNGram.check_neverHalts c2155M c2155S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2155t_closed)⟩
noncomputable def c2156M : Machine 4 := unpackMachine4 16678317257
noncomputable def c2156tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3c8c3ef334c3233c80f1c3c7c0c00c3c30c0c4ccd
noncomputable def c2156tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfffffff0ff0fff3ff3cfff3ff3f833fccfc0ff
noncomputable def c2156t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c2156tl c2156tr
noncomputable def c2156S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2156t⟩
theorem c2156tl_closed : every (GhostNGram.checkLocal c2156M c2156S 1) c2156tl.values = true := by
  decide +kernel
theorem c2156tr_closed : every (GhostNGram.checkLocal c2156M c2156S 1) c2156tr.values = true := by
  decide +kernel
theorem c2156t_closed : every (GhostNGram.checkLocal c2156M c2156S 1) c2156t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c2156tl c2156tr (by decide +kernel) c2156tl_closed c2156tr_closed
noncomputable def c2156 : VerifiedNonhalting4 := ⟨c2156M,
  GhostNGram.check_neverHalts c2156M c2156S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2156t_closed)⟩
noncomputable def c2157M : Machine 4 := unpackMachine4 16678317337
noncomputable def c2157t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcfc3ff33c8c3e33fbc0c03c400c00c3c303030ccd
noncomputable def c2157S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2157t⟩
theorem c2157t_closed : every (GhostNGram.checkLocal c2157M c2157S 1) c2157t.values = true := by
  decide +kernel
noncomputable def c2157 : VerifiedNonhalting4 := ⟨c2157M,
  GhostNGram.check_neverHalts c2157M c2157S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2157t_closed)⟩
noncomputable def c2158M : Machine 4 := unpackMachine4 16678317357
noncomputable def c2158t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fc3ff00fcc3e33f833f30c8c0d3337c0c00c3c3003c4cf2
noncomputable def c2158S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2158t⟩
theorem c2158t_closed : every (GhostNGram.checkLocal c2158M c2158S 1) c2158t.values = true := by
  decide +kernel
noncomputable def c2158 : VerifiedNonhalting4 := ⟨c2158M,
  GhostNGram.check_neverHalts c2158M c2158S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2158t_closed)⟩
noncomputable def c2159M : Machine 4 := unpackMachine4 16678317377
noncomputable def c2159t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffcc3e33f833f03c4ccd00c3c30f030cf2
noncomputable def c2159S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2159t⟩
theorem c2159t_closed : every (GhostNGram.checkLocal c2159M c2159S 1) c2159t.values = true := by
  decide +kernel
noncomputable def c2159 : VerifiedNonhalting4 := ⟨c2159M,
  GhostNGram.check_neverHalts c2159M c2159S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2159t_closed)⟩
noncomputable def c2160M : Machine 4 := unpackMachine4 16678317397
noncomputable def c2160tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3ef0fbc3233cbcf203c4ccd00c3c30f033ccd
noncomputable def c2160tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffccfff3fc3ff0cfcf3ff3f8c3ff0fff3f
noncomputable def c2160t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c2160tl c2160tr
noncomputable def c2160S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2160t⟩
theorem c2160tl_closed : every (GhostNGram.checkLocal c2160M c2160S 1) c2160tl.values = true := by
  decide +kernel
theorem c2160tr_closed : every (GhostNGram.checkLocal c2160M c2160S 1) c2160tr.values = true := by
  decide +kernel
theorem c2160t_closed : every (GhostNGram.checkLocal c2160M c2160S 1) c2160t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c2160tl c2160tr (by decide +kernel) c2160tl_closed c2160tr_closed
noncomputable def c2160 : VerifiedNonhalting4 := ⟨c2160M,
  GhostNGram.check_neverHalts c2160M c2160S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2160t_closed)⟩
noncomputable def c2161M : Machine 4 := unpackMachine4 16678317437
noncomputable def c2161tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3cbccd33c80f100c3c30f0f0ccd
noncomputable def c2161tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffcf3f33fbcfe0cfff3f
noncomputable def c2161t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c2161tl c2161tr
noncomputable def c2161S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2161t⟩
theorem c2161tl_closed : every (GhostNGram.checkLocal c2161M c2161S 1) c2161tl.values = true := by
  decide +kernel
theorem c2161tr_closed : every (GhostNGram.checkLocal c2161M c2161S 1) c2161tr.values = true := by
  decide +kernel
theorem c2161t_closed : every (GhostNGram.checkLocal c2161M c2161S 1) c2161t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c2161tl c2161tr (by decide +kernel) c2161tl_closed c2161tr_closed
noncomputable def c2161 : VerifiedNonhalting4 := ⟨c2161M,
  GhostNGram.check_neverHalts c2161M c2161S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2161t_closed)⟩
noncomputable def c2162M : Machine 4 := unpackMachine4 16678317457
noncomputable def c2162tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cf230fbccdf0c8cf2f0c40f100c3c30f0f0ccd
noncomputable def c2162tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffcff0ffcfff3cfff3f33fbcfe0cfccff
noncomputable def c2162t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c2162tl c2162tr
noncomputable def c2162S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2162t⟩
theorem c2162tl_closed : every (GhostNGram.checkLocal c2162M c2162S 1) c2162tl.values = true := by
  decide +kernel
theorem c2162tr_closed : every (GhostNGram.checkLocal c2162M c2162S 1) c2162tr.values = true := by
  decide +kernel
theorem c2162t_closed : every (GhostNGram.checkLocal c2162M c2162S 1) c2162t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c2162tl c2162tr (by decide +kernel) c2162tl_closed c2162tr_closed
noncomputable def c2162 : VerifiedNonhalting4 := ⟨c2162M,
  GhostNGram.check_neverHalts c2162M c2162S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2162t_closed)⟩
noncomputable def c2163M : Machine 4 := unpackMachine4 16678317477
noncomputable def c2163tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30fbc3233cbcf203c4ccd00c3c30f0f3ccd
noncomputable def c2163tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffcff0ffcfff3cfff3f33fbcfe0cfccff
noncomputable def c2163t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c2163tl c2163tr
noncomputable def c2163S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2163t⟩
theorem c2163tl_closed : every (GhostNGram.checkLocal c2163M c2163S 1) c2163tl.values = true := by
  decide +kernel
theorem c2163tr_closed : every (GhostNGram.checkLocal c2163M c2163S 1) c2163tr.values = true := by
  decide +kernel
theorem c2163t_closed : every (GhostNGram.checkLocal c2163M c2163S 1) c2163t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c2163tl c2163tr (by decide +kernel) c2163tl_closed c2163tr_closed
noncomputable def c2163 : VerifiedNonhalting4 := ⟨c2163M,
  GhostNGram.check_neverHalts c2163M c2163S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2163t_closed)⟩
noncomputable def c2164M : Machine 4 := unpackMachine4 16678317537
noncomputable def c2164tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffcf3f03fc3ff3c3c00c3c300fc0cfc
noncomputable def c2164tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff33f8ffe0cfcff20fc4ccd33c8c3e
noncomputable def c2164t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c2164tl c2164tr
noncomputable def c2164S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2164t⟩
theorem c2164tl_closed : every (GhostNGram.checkLocal c2164M c2164S 1) c2164tl.values = true := by
  decide +kernel
theorem c2164tr_closed : every (GhostNGram.checkLocal c2164M c2164S 1) c2164tr.values = true := by
  decide +kernel
theorem c2164t_closed : every (GhostNGram.checkLocal c2164M c2164S 1) c2164t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c2164tl c2164tr (by decide +kernel) c2164tl_closed c2164tr_closed
noncomputable def c2164 : VerifiedNonhalting4 := ⟨c2164M,
  GhostNGram.check_neverHalts c2164M c2164S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2164t_closed)⟩
noncomputable def c2165M : Machine 4 := unpackMachine4 16678317557
noncomputable def c2165t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffcc3e33f833f03c4ccd00c3c30f0f0cf2
noncomputable def c2165S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2165t⟩
theorem c2165t_closed : every (GhostNGram.checkLocal c2165M c2165S 1) c2165t.values = true := by
  decide +kernel
noncomputable def c2165 : VerifiedNonhalting4 := ⟨c2165M,
  GhostNGram.check_neverHalts c2165M c2165S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2165t_closed)⟩
noncomputable def c2166M : Machine 4 := unpackMachine4 16678317577
noncomputable def c2166t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffcc3e33f833f03c4ccd00c3c30f0f0cf2
noncomputable def c2166S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2166t⟩
theorem c2166t_closed : every (GhostNGram.checkLocal c2166M c2166S 1) c2166t.values = true := by
  decide +kernel
noncomputable def c2166 : VerifiedNonhalting4 := ⟨c2166M,
  GhostNGram.check_neverHalts c2166M c2166S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2166t_closed)⟩
noncomputable def c2167M : Machine 4 := unpackMachine4 16678317597
noncomputable def c2167tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0f8cf2f3c8c3e03c4ccd00c3c30f0f3ccd
noncomputable def c2167tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3fc3ff3ffff3ff3f833f3cfccff
noncomputable def c2167t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c2167tl c2167tr
noncomputable def c2167S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2167t⟩
theorem c2167tl_closed : every (GhostNGram.checkLocal c2167M c2167S 1) c2167tl.values = true := by
  decide +kernel
theorem c2167tr_closed : every (GhostNGram.checkLocal c2167M c2167S 1) c2167tr.values = true := by
  decide +kernel
theorem c2167t_closed : every (GhostNGram.checkLocal c2167M c2167S 1) c2167t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c2167tl c2167tr (by decide +kernel) c2167tl_closed c2167tr_closed
noncomputable def c2167 : VerifiedNonhalting4 := ⟨c2167M,
  GhostNGram.check_neverHalts c2167M c2167S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2167t_closed)⟩
noncomputable def c2168M : Machine 4 := unpackMachine4 18083437217
noncomputable def c2168tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccdf334cf1f3c700dc0c40f100c3030f0c30f1
noncomputable def c2168tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcfc33fccfcf3ff00ccc330fbc3e300fcc3
noncomputable def c2168t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c2168tl c2168tr
noncomputable def c2168S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2168t⟩
theorem c2168tl_closed : every (GhostNGram.checkLocal c2168M c2168S 1) c2168tl.values = true := by
  decide +kernel
theorem c2168tr_closed : every (GhostNGram.checkLocal c2168M c2168S 1) c2168tr.values = true := by
  decide +kernel
theorem c2168t_closed : every (GhostNGram.checkLocal c2168M c2168S 1) c2168t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c2168tl c2168tr (by decide +kernel) c2168tl_closed c2168tr_closed
noncomputable def c2168 : VerifiedNonhalting4 := ⟨c2168M,
  GhostNGram.check_neverHalts c2168M c2168S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2168t_closed)⟩
noncomputable def c2169M : Machine 4 := unpackMachine4 18083597217
noncomputable def c2169t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33fccfcc033008c3e330f0f1c03703100c3c3003c4ccd
noncomputable def c2169S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2169t⟩
theorem c2169t_closed : every (GhostNGram.checkLocal c2169M c2169S 1) c2169t.values = true := by
  decide +kernel
noncomputable def c2169 : VerifiedNonhalting4 := ⟨c2169M,
  GhostNGram.check_neverHalts c2169M c2169S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2169t_closed)⟩
noncomputable def c2170M : Machine 4 := unpackMachine4 18083757217
noncomputable def c2170t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x333f330c33f30fb0023008c0333370f1c03703100c3c3003c4002
noncomputable def c2170S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2170t⟩
theorem c2170t_closed : every (GhostNGram.checkLocal c2170M c2170S 1) c2170t.values = true := by
  decide +kernel
noncomputable def c2170 : VerifiedNonhalting4 := ⟨c2170M,
  GhostNGram.check_neverHalts c2170M c2170S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2170t_closed)⟩
noncomputable def c2171M : Machine 4 := unpackMachine4 18083917217
noncomputable def c2171t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x333f330c33fc00cc0230f8c03c0340f1c3c403100c3c30c0c4ccd
noncomputable def c2171S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2171t⟩
theorem c2171t_closed : every (GhostNGram.checkLocal c2171M c2171S 1) c2171t.values = true := by
  decide +kernel
noncomputable def c2171 : VerifiedNonhalting4 := ⟨c2171M,
  GhostNGram.check_neverHalts c2171M c2171S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2171t_closed)⟩
noncomputable def c2172M : Machine 4 := unpackMachine4 18084397217
noncomputable def c2172tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0370f1003703100c3c3000c40f1
noncomputable def c2172tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xccfccc30cff0033008c3e000cc03
noncomputable def c2172t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c2172tl c2172tr
noncomputable def c2172S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2172t⟩
theorem c2172tl_closed : every (GhostNGram.checkLocal c2172M c2172S 1) c2172tl.values = true := by
  decide +kernel
theorem c2172tr_closed : every (GhostNGram.checkLocal c2172M c2172S 1) c2172tr.values = true := by
  decide +kernel
theorem c2172t_closed : every (GhostNGram.checkLocal c2172M c2172S 1) c2172t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c2172tl c2172tr (by decide +kernel) c2172tl_closed c2172tr_closed
noncomputable def c2172 : VerifiedNonhalting4 := ⟨c2172M,
  GhostNGram.check_neverHalts c2172M c2172S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2172t_closed)⟩
noncomputable def c2173M : Machine 4 := unpackMachine4 18084557217
noncomputable def c2173tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x333700d03370cdc0c40f100c0c30f0c30f1
noncomputable def c2173tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xccfcf03330c33f300c30300fb03e30fb303
noncomputable def c2173t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c2173tl c2173tr
noncomputable def c2173S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2173t⟩
theorem c2173tl_closed : every (GhostNGram.checkLocal c2173M c2173S 1) c2173tl.values = true := by
  decide +kernel
theorem c2173tr_closed : every (GhostNGram.checkLocal c2173M c2173S 1) c2173tr.values = true := by
  decide +kernel
theorem c2173t_closed : every (GhostNGram.checkLocal c2173M c2173S 1) c2173t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c2173tl c2173tr (by decide +kernel) c2173tl_closed c2173tr_closed
noncomputable def c2173 : VerifiedNonhalting4 := ⟨c2173M,
  GhostNGram.check_neverHalts c2173M c2173S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2173t_closed)⟩
noncomputable def c2174M : Machine 4 := unpackMachine4 18084717217
noncomputable def c2174t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x333fc0fc33f330cc3e300c03f33370f1c03703100c3c3003c4c02
noncomputable def c2174S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2174t⟩
theorem c2174t_closed : every (GhostNGram.checkLocal c2174M c2174S 1) c2174t.values = true := by
  decide +kernel
noncomputable def c2174 : VerifiedNonhalting4 := ⟨c2174M,
  GhostNGram.check_neverHalts c2174M c2174S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2174t_closed)⟩
noncomputable def c2175M : Machine 4 := unpackMachine4 18085037217
noncomputable def c2175t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33fccfcc0330c8c3e330f0f1c03703100c3c3003c4ccd
noncomputable def c2175S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2175t⟩
theorem c2175t_closed : every (GhostNGram.checkLocal c2175M c2175S 1) c2175t.values = true := by
  decide +kernel
noncomputable def c2175 : VerifiedNonhalting4 := ⟨c2175M,
  GhostNGram.check_neverHalts c2175M c2175S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2175t_closed)⟩
noncomputable def c2176M : Machine 4 := unpackMachine4 18085197217
noncomputable def c2176tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30cb00d3337ccdf0c40f100c3c30c0c70f1
noncomputable def c2176tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3f0cff33f3cfccc330f8c03f00fcc3
noncomputable def c2176t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c2176tl c2176tr
noncomputable def c2176S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2176t⟩
theorem c2176tl_closed : every (GhostNGram.checkLocal c2176M c2176S 1) c2176tl.values = true := by
  decide +kernel
theorem c2176tr_closed : every (GhostNGram.checkLocal c2176M c2176S 1) c2176tr.values = true := by
  decide +kernel
theorem c2176t_closed : every (GhostNGram.checkLocal c2176M c2176S 1) c2176t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c2176tl c2176tr (by decide +kernel) c2176tl_closed c2176tr_closed
noncomputable def c2176 : VerifiedNonhalting4 := ⟨c2176M,
  GhostNGram.check_neverHalts c2176M c2176S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2176t_closed)⟩
noncomputable def c2177M : Machine 4 := unpackMachine4 18085357217
noncomputable def c2177tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc32c034ccdf3340f100c3c30c0c70f1
noncomputable def c2177tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3f0cff33f3cfccc330f8c03f00fcc3
noncomputable def c2177t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c2177tl c2177tr
noncomputable def c2177S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2177t⟩
theorem c2177tl_closed : every (GhostNGram.checkLocal c2177M c2177S 1) c2177tl.values = true := by
  decide +kernel
theorem c2177tr_closed : every (GhostNGram.checkLocal c2177M c2177S 1) c2177tr.values = true := by
  decide +kernel
theorem c2177t_closed : every (GhostNGram.checkLocal c2177M c2177S 1) c2177t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c2177tl c2177tr (by decide +kernel) c2177tl_closed c2177tr_closed
noncomputable def c2177 : VerifiedNonhalting4 := ⟨c2177M,
  GhostNGram.check_neverHalts c2177M c2177S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2177t_closed)⟩
noncomputable def c2178M : Machine 4 := unpackMachine4 18085517217
noncomputable def c2178tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc32c034ccdf3340f100c3c30c0c70f1
noncomputable def c2178tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcff33f3cffcc3300fc03330c33f
noncomputable def c2178t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c2178tl c2178tr
noncomputable def c2178S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2178t⟩
theorem c2178tl_closed : every (GhostNGram.checkLocal c2178M c2178S 1) c2178tl.values = true := by
  decide +kernel
theorem c2178tr_closed : every (GhostNGram.checkLocal c2178M c2178S 1) c2178tr.values = true := by
  decide +kernel
theorem c2178t_closed : every (GhostNGram.checkLocal c2178M c2178S 1) c2178t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c2178tl c2178tr (by decide +kernel) c2178tl_closed c2178tr_closed
noncomputable def c2178 : VerifiedNonhalting4 := ⟨c2178M,
  GhostNGram.check_neverHalts c2178M c2178S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2178t_closed)⟩
noncomputable def c2179M : Machine 4 := unpackMachine4 18085997217
noncomputable def c2179tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccdc0340cdc3340f100c3c30c0c70f1
noncomputable def c2179tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xccfccc30cff30330f8c030c0cf03
noncomputable def c2179t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c2179tl c2179tr
noncomputable def c2179S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2179t⟩
theorem c2179tl_closed : every (GhostNGram.checkLocal c2179M c2179S 1) c2179tl.values = true := by
  decide +kernel
theorem c2179tr_closed : every (GhostNGram.checkLocal c2179M c2179S 1) c2179tr.values = true := by
  decide +kernel
theorem c2179t_closed : every (GhostNGram.checkLocal c2179M c2179S 1) c2179t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c2179tl c2179tr (by decide +kernel) c2179tl_closed c2179tr_closed
noncomputable def c2179 : VerifiedNonhalting4 := ⟨c2179M,
  GhostNGram.check_neverHalts c2179M c2179S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2179t_closed)⟩
noncomputable def c2180M : Machine 4 := unpackMachine4 18086317217
noncomputable def c2180tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30f8ccdf334c3203c70f100c3c30c0c700d
noncomputable def c2180tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3fcf3ffcfc0ff30fc33ff00ccc3f30f33f
noncomputable def c2180t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3075) c2180tl c2180tr
noncomputable def c2180S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2180t⟩
theorem c2180tl_closed : every (GhostNGram.checkLocal c2180M c2180S 1) c2180tl.values = true := by
  decide +kernel
theorem c2180tr_closed : every (GhostNGram.checkLocal c2180M c2180S 1) c2180tr.values = true := by
  decide +kernel
theorem c2180t_closed : every (GhostNGram.checkLocal c2180M c2180S 1) c2180t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3075) c2180tl c2180tr (by decide +kernel) c2180tl_closed c2180tr_closed
noncomputable def c2180 : VerifiedNonhalting4 := ⟨c2180M,
  GhostNGram.check_neverHalts c2180M c2180S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2180t_closed)⟩
noncomputable def c2181M : Machine 4 := unpackMachine4 18147597217
noncomputable def c2181tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333400200340cdc33703103c7c3000c0c3000c70f1
noncomputable def c2181tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcff33fcc0cf03330c003c00f03e030b0c230f8303
noncomputable def c2181t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c2181tl c2181tr
noncomputable def c2181S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2181t⟩
theorem c2181tl_closed : every (GhostNGram.checkLocal c2181M c2181S 1) c2181tl.values = true := by
  decide +kernel
theorem c2181tr_closed : every (GhostNGram.checkLocal c2181M c2181S 1) c2181tr.values = true := by
  decide +kernel
theorem c2181t_closed : every (GhostNGram.checkLocal c2181M c2181S 1) c2181t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c2181tl c2181tr (by decide +kernel) c2181tl_closed c2181tr_closed
noncomputable def c2181 : VerifiedNonhalting4 := ⟨c2181M,
  GhostNGram.check_neverHalts c2181M c2181S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2181t_closed)⟩
noncomputable def c2182M : Machine 4 := unpackMachine4 18147757217
noncomputable def c2182tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc203370cd33340f100c0c30f0c30f1
noncomputable def c2182tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x333f3c0ccc30cfc30300fb03e30fb303
noncomputable def c2182t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12482) c2182tl c2182tr
noncomputable def c2182S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2182t⟩
theorem c2182tl_closed : every (GhostNGram.checkLocal c2182M c2182S 1) c2182tl.values = true := by
  decide +kernel
theorem c2182tr_closed : every (GhostNGram.checkLocal c2182M c2182S 1) c2182tr.values = true := by
  decide +kernel
theorem c2182t_closed : every (GhostNGram.checkLocal c2182M c2182S 1) c2182t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12482) c2182tl c2182tr (by decide +kernel) c2182tl_closed c2182tr_closed
noncomputable def c2182 : VerifiedNonhalting4 := ⟨c2182M,
  GhostNGram.check_neverHalts c2182M c2182S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2182t_closed)⟩
noncomputable def c2183M : Machine 4 := unpackMachine4 18147917217
noncomputable def c2183tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3002030b0cd333400203c70f100c0c30f0c00cd
noncomputable def c2183tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33fccfcf03330c03f300c303c0f8c3e000f303
noncomputable def c2183t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12482) c2183tl c2183tr
noncomputable def c2183S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2183t⟩
theorem c2183tl_closed : every (GhostNGram.checkLocal c2183M c2183S 1) c2183tl.values = true := by
  decide +kernel
theorem c2183tr_closed : every (GhostNGram.checkLocal c2183M c2183S 1) c2183tr.values = true := by
  decide +kernel
theorem c2183t_closed : every (GhostNGram.checkLocal c2183M c2183S 1) c2183t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12482) c2183tl c2183tr (by decide +kernel) c2183tl_closed c2183tr_closed
noncomputable def c2183 : VerifiedNonhalting4 := ⟨c2183M,
  GhostNGram.check_neverHalts c2183M c2183S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2183t_closed)⟩
noncomputable def c2184M : Machine 4 := unpackMachine4 18148397217
noncomputable def c2184t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xcfc30c3030fc303e3c308c03e0cc0c30cd0cc34c0cd0ccc40030cc0c0f030003c4c0c2
noncomputable def c2184S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 3 3 2 0x3300), c2184t⟩
theorem c2184t_closed : every (GhostNGram.checkLocal c2184M c2184S 2) c2184t.values = true := by
  decide +kernel
noncomputable def c2184 : VerifiedNonhalting4 := ⟨c2184M,
  GhostNGram.check_neverHalts c2184M c2184S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2184t_closed)⟩
noncomputable def c2185M : Machine 4 := unpackMachine4 18148557217
noncomputable def c2185tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33f303fcc333303ccc03f30cf0c0fc30000c330303c0c03330
noncomputable def c2185tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc3cd33f340ccd333343ccd003c4c0cdcf3c333f0cffc030cd
noncomputable def c2185tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209136) c2185tll c2185tlr
noncomputable def c2185trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xcfc2300f80cc233308c3c20fc0800c20300803020cc08c0c2
noncomputable def c2185trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3cc300cfc33030fc0c30c330cf8cf3e030f8cc3e0f0f80303
noncomputable def c2185tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12350) c2185trl c2185trr
noncomputable def c2185t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 2) c2185tl c2185tr
noncomputable def c2185S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c2185t⟩
theorem c2185tll_closed : every (GhostNGram.checkLocal c2185M c2185S 2) c2185tll.values = true := by
  decide +kernel
theorem c2185tlr_closed : every (GhostNGram.checkLocal c2185M c2185S 2) c2185tlr.values = true := by
  decide +kernel
theorem c2185tl_closed : every (GhostNGram.checkLocal c2185M c2185S 2) c2185tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209136) c2185tll c2185tlr (by decide +kernel) c2185tll_closed c2185tlr_closed
theorem c2185trl_closed : every (GhostNGram.checkLocal c2185M c2185S 2) c2185trl.values = true := by
  decide +kernel
theorem c2185trr_closed : every (GhostNGram.checkLocal c2185M c2185S 2) c2185trr.values = true := by
  decide +kernel
theorem c2185tr_closed : every (GhostNGram.checkLocal c2185M c2185S 2) c2185tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12350) c2185trl c2185trr (by decide +kernel) c2185trl_closed c2185trr_closed
theorem c2185t_closed : every (GhostNGram.checkLocal c2185M c2185S 2) c2185t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 2) c2185tl c2185tr (by decide +kernel) c2185tl_closed c2185tr_closed
noncomputable def c2185 : VerifiedNonhalting4 := ⟨c2185M,
  GhostNGram.check_neverHalts c2185M c2185S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2185t_closed)⟩
noncomputable def c2186M : Machine 4 := unpackMachine4 18148717217
noncomputable def c2186tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc203370cd33340f100c0c30f0c30f1
noncomputable def c2186tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xccfccc30cff303c0f8c3e0c0cf03
noncomputable def c2186t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12482) c2186tl c2186tr
noncomputable def c2186S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2186t⟩
theorem c2186tl_closed : every (GhostNGram.checkLocal c2186M c2186S 1) c2186tl.values = true := by
  decide +kernel
theorem c2186tr_closed : every (GhostNGram.checkLocal c2186M c2186S 1) c2186tr.values = true := by
  decide +kernel
theorem c2186t_closed : every (GhostNGram.checkLocal c2186M c2186S 1) c2186t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12482) c2186tl c2186tr (by decide +kernel) c2186tl_closed c2186tr_closed
noncomputable def c2186 : VerifiedNonhalting4 := ⟨c2186M,
  GhostNGram.check_neverHalts c2186M c2186S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2186t_closed)⟩
noncomputable def c2187M : Machine 4 := unpackMachine4 18149197217
noncomputable def c2187tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf2c0cbc3233340cdc337ccdc3c7c3103c7c3000c0c3030c4c0d
noncomputable def c2187tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f3fccfcf3fc0ffcc300fc33ffc0f3033c0cc03c0f8c3e0c0ccc3
noncomputable def c2187t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c2187tl c2187tr
noncomputable def c2187S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2187t⟩
theorem c2187tl_closed : every (GhostNGram.checkLocal c2187M c2187S 1) c2187tl.values = true := by
  decide +kernel
theorem c2187tr_closed : every (GhostNGram.checkLocal c2187M c2187S 1) c2187tr.values = true := by
  decide +kernel
theorem c2187t_closed : every (GhostNGram.checkLocal c2187M c2187S 1) c2187t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c2187tl c2187tr (by decide +kernel) c2187tl_closed c2187tr_closed
noncomputable def c2187 : VerifiedNonhalting4 := ⟨c2187M,
  GhostNGram.check_neverHalts c2187M c2187S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2187t_closed)⟩
noncomputable def c2188M : Machine 4 := unpackMachine4 18149357217
noncomputable def c2188tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf203370cd33340f100c0c30f0c30f1
noncomputable def c2188tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xccfccc30cff303c0f8c3e0c0cf03
noncomputable def c2188t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c2188tl c2188tr
noncomputable def c2188S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2188t⟩
theorem c2188tl_closed : every (GhostNGram.checkLocal c2188M c2188S 1) c2188tl.values = true := by
  decide +kernel
theorem c2188tr_closed : every (GhostNGram.checkLocal c2188M c2188S 1) c2188tr.values = true := by
  decide +kernel
theorem c2188t_closed : every (GhostNGram.checkLocal c2188M c2188S 1) c2188t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c2188tl c2188tr (by decide +kernel) c2188tl_closed c2188tr_closed
noncomputable def c2188 : VerifiedNonhalting4 := ⟨c2188M,
  GhostNGram.check_neverHalts c2188M c2188S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2188t_closed)⟩
noncomputable def c2189M : Machine 4 := unpackMachine4 18149517217
noncomputable def c2189tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30f2c0fb0323337ccd03cb0f10337c3000c0c3003c70cd
noncomputable def c2189tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf3ffcfc33ff30cc3fccfcf03fc0c303300fc03cc0ccc3
noncomputable def c2189t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c2189tl c2189tr
noncomputable def c2189S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2189t⟩
theorem c2189tl_closed : every (GhostNGram.checkLocal c2189M c2189S 1) c2189tl.values = true := by
  decide +kernel
theorem c2189tr_closed : every (GhostNGram.checkLocal c2189M c2189S 1) c2189tr.values = true := by
  decide +kernel
theorem c2189t_closed : every (GhostNGram.checkLocal c2189M c2189S 1) c2189t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c2189tl c2189tr (by decide +kernel) c2189tl_closed c2189tr_closed
noncomputable def c2189 : VerifiedNonhalting4 := ⟨c2189M,
  GhostNGram.check_neverHalts c2189M c2189S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2189t_closed)⟩
noncomputable def c2190M : Machine 4 := unpackMachine4 18339277257
noncomputable def c2190t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfcc3e330c0f100c3c300c30ccd
noncomputable def c2190S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2190t⟩
theorem c2190t_closed : every (GhostNGram.checkLocal c2190M c2190S 1) c2190t.values = true := by
  decide +kernel
noncomputable def c2190 : VerifiedNonhalting4 := ⟨c2190M,
  GhostNGram.check_neverHalts c2190M c2190S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2190t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part175
