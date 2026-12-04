import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part135
noncomputable def c2004M : Machine 4 := unpackMachine4 16846667217
noncomputable def c2004tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3fdcff4cfd03f70fdf3f7cf00307c3000c0c3033c30c1
noncomputable def c2004tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3003c0fccce303bc0ef33b3323cc8c32fff40320ccbf32
noncomputable def c2004t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c2004tl c2004tr
noncomputable def c2004S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2004t⟩
theorem c2004tl_closed : every (GhostNGram.checkLocal c2004M c2004S 1) c2004tl.values = true := by
  decide +kernel
theorem c2004tr_closed : every (GhostNGram.checkLocal c2004M c2004S 1) c2004tr.values = true := by
  decide +kernel
theorem c2004t_closed : every (GhostNGram.checkLocal c2004M c2004S 1) c2004t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c2004tl c2004tr (by decide +kernel) c2004tl_closed c2004tr_closed
noncomputable def c2004 : VerifiedNonhalting4 := ⟨c2004M,
  GhostNGram.check_neverHalts c2004M c2004S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2004t_closed)⟩
noncomputable def c2005M : Machine 4 := unpackMachine4 16910667217
noncomputable def c2005tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33fd3ff4cfdf3f43fdf3c00c100c3c3033c30c1
noncomputable def c2005tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3003c0fcccef3380033ccbf3230c8332cccbc0e
noncomputable def c2005t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c2005tl c2005tr
noncomputable def c2005S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2005t⟩
theorem c2005tl_closed : every (GhostNGram.checkLocal c2005M c2005S 1) c2005tl.values = true := by
  decide +kernel
theorem c2005tr_closed : every (GhostNGram.checkLocal c2005M c2005S 1) c2005tr.values = true := by
  decide +kernel
theorem c2005t_closed : every (GhostNGram.checkLocal c2005M c2005S 1) c2005t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c2005tl c2005tr (by decide +kernel) c2005tl_closed c2005tr_closed
noncomputable def c2005 : VerifiedNonhalting4 := ⟨c2005M,
  GhostNGram.check_neverHalts c2005M c2005S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2005t_closed)⟩
noncomputable def c2006M : Machine 4 := unpackMachine4 17038667217
noncomputable def c2006tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3fdcff4cfd03f70fdf3f7cf00307c3000c0c3033c30c1
noncomputable def c2006tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc00f03ff038ccef338f32fcc8332fff4c32ccc8c0e
noncomputable def c2006t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c2006tl c2006tr
noncomputable def c2006S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2006t⟩
theorem c2006tl_closed : every (GhostNGram.checkLocal c2006M c2006S 1) c2006tl.values = true := by
  decide +kernel
theorem c2006tr_closed : every (GhostNGram.checkLocal c2006M c2006S 1) c2006tr.values = true := by
  decide +kernel
theorem c2006t_closed : every (GhostNGram.checkLocal c2006M c2006S 1) c2006t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c2006tl c2006tr (by decide +kernel) c2006tl_closed c2006tr_closed
noncomputable def c2006 : VerifiedNonhalting4 := ⟨c2006M,
  GhostNGram.check_neverHalts c2006M c2006S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2006t_closed)⟩
noncomputable def c2007M : Machine 4 := unpackMachine4 17102667217
noncomputable def c2007tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0100070013004cf000c0c30f0c3cf0
noncomputable def c2007tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ff43fdcff4cfdc3040fdc3f7cfd
noncomputable def c2007tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c2007tll c2007tlr
noncomputable def c2007trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfccb3323ccbc3200cb03230c8332
noncomputable def c2007trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0fc003c00cccec038c0ef03bcce
noncomputable def c2007tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 14) c2007trl c2007trr
noncomputable def c2007t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c2007tl c2007tr
noncomputable def c2007S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2007t⟩
theorem c2007tll_closed : every (GhostNGram.checkLocal c2007M c2007S 1) c2007tll.values = true := by
  decide +kernel
theorem c2007tlr_closed : every (GhostNGram.checkLocal c2007M c2007S 1) c2007tlr.values = true := by
  decide +kernel
theorem c2007tl_closed : every (GhostNGram.checkLocal c2007M c2007S 1) c2007tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c2007tll c2007tlr (by decide +kernel) c2007tll_closed c2007tlr_closed
theorem c2007trl_closed : every (GhostNGram.checkLocal c2007M c2007S 1) c2007trl.values = true := by
  decide +kernel
theorem c2007trr_closed : every (GhostNGram.checkLocal c2007M c2007S 1) c2007trr.values = true := by
  decide +kernel
theorem c2007tr_closed : every (GhostNGram.checkLocal c2007M c2007S 1) c2007tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 14) c2007trl c2007trr (by decide +kernel) c2007trl_closed c2007trr_closed
theorem c2007t_closed : every (GhostNGram.checkLocal c2007M c2007S 1) c2007t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c2007tl c2007tr (by decide +kernel) c2007tl_closed c2007tr_closed
noncomputable def c2007 : VerifiedNonhalting4 := ⟨c2007M,
  GhostNGram.check_neverHalts c2007M c2007S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2007t_closed)⟩
noncomputable def c2008M : Machine 4 := unpackMachine4 17166667217
noncomputable def c2008tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33fd3ff4cfdf3f43fdf3c00c100c3c3033c30c1
noncomputable def c2008tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3003c0ffc0e333bcceccc8f3230cbc320ccbf32
noncomputable def c2008t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c2008tl c2008tr
noncomputable def c2008S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2008t⟩
theorem c2008tl_closed : every (GhostNGram.checkLocal c2008M c2008S 1) c2008tl.values = true := by
  decide +kernel
theorem c2008tr_closed : every (GhostNGram.checkLocal c2008M c2008S 1) c2008tr.values = true := by
  decide +kernel
theorem c2008t_closed : every (GhostNGram.checkLocal c2008M c2008S 1) c2008t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c2008tl c2008tr (by decide +kernel) c2008tl_closed c2008tr_closed
noncomputable def c2008 : VerifiedNonhalting4 := ⟨c2008M,
  GhostNGram.check_neverHalts c2008M c2008S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2008t_closed)⟩
noncomputable def c2009M : Machine 4 := unpackMachine4 17230667217
noncomputable def c2009tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30cbc323ff43fdcff7ffd33f40c1c304cf000c3c30f3c3cfd
noncomputable def c2009tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3ff0fc03f300fc03c0fcccef33bf32ccc8f32f03b003
noncomputable def c2009t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c2009tl c2009tr
noncomputable def c2009S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2009t⟩
theorem c2009tl_closed : every (GhostNGram.checkLocal c2009M c2009S 1) c2009tl.values = true := by
  decide +kernel
theorem c2009tr_closed : every (GhostNGram.checkLocal c2009M c2009S 1) c2009tr.values = true := by
  decide +kernel
theorem c2009t_closed : every (GhostNGram.checkLocal c2009M c2009S 1) c2009t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c2009tl c2009tr (by decide +kernel) c2009tl_closed c2009tr_closed
noncomputable def c2009 : VerifiedNonhalting4 := ⟨c2009M,
  GhostNGram.check_neverHalts c2009M c2009S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2009t_closed)⟩
noncomputable def c2010M : Machine 4 := unpackMachine4 17358667217
noncomputable def c2010tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3fdcff4cfd03f70fdf3f7cf00307c3000c0c3033c30c1
noncomputable def c2010tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0cf03ff038ccef338f32fcc8332fff4c32ccc8c0e
noncomputable def c2010t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c2010tl c2010tr
noncomputable def c2010S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2010t⟩
theorem c2010tl_closed : every (GhostNGram.checkLocal c2010M c2010S 1) c2010tl.values = true := by
  decide +kernel
theorem c2010tr_closed : every (GhostNGram.checkLocal c2010M c2010S 1) c2010tr.values = true := by
  decide +kernel
theorem c2010t_closed : every (GhostNGram.checkLocal c2010M c2010S 1) c2010t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c2010tl c2010tr (by decide +kernel) c2010tl_closed c2010tr_closed
noncomputable def c2010 : VerifiedNonhalting4 := ⟨c2010M,
  GhostNGram.check_neverHalts c2010M c2010S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2010t_closed)⟩
noncomputable def c2011M : Machine 4 := unpackMachine4 17422667217
noncomputable def c2011tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffdfff43fd33f7cfdcff4c010304cf000c3c30f3c30c1
noncomputable def c2011tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0cf03f333bcce00cc00ec038f320ccb332fccbc0e
noncomputable def c2011t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c2011tl c2011tr
noncomputable def c2011S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2011t⟩
theorem c2011tl_closed : every (GhostNGram.checkLocal c2011M c2011S 1) c2011tl.values = true := by
  decide +kernel
theorem c2011tr_closed : every (GhostNGram.checkLocal c2011M c2011S 1) c2011tr.values = true := by
  decide +kernel
theorem c2011t_closed : every (GhostNGram.checkLocal c2011M c2011S 1) c2011t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c2011tl c2011tr (by decide +kernel) c2011tl_closed c2011tr_closed
noncomputable def c2011 : VerifiedNonhalting4 := ⟨c2011M,
  GhostNGram.check_neverHalts c2011M c2011S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2011t_closed)⟩
noncomputable def c2012M : Machine 4 := unpackMachine4 17486667217
noncomputable def c2012tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33fd3ff4cfdf3f43fdf3c00c100c3c3033c30c1
noncomputable def c2012tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0fcccef33b0333ccbf3230c8332cccbc0e
noncomputable def c2012t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c2012tl c2012tr
noncomputable def c2012S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2012t⟩
theorem c2012tl_closed : every (GhostNGram.checkLocal c2012M c2012S 1) c2012tl.values = true := by
  decide +kernel
theorem c2012tr_closed : every (GhostNGram.checkLocal c2012M c2012S 1) c2012tr.values = true := by
  decide +kernel
theorem c2012t_closed : every (GhostNGram.checkLocal c2012M c2012S 1) c2012t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c2012tl c2012tr (by decide +kernel) c2012tl_closed c2012tr_closed
noncomputable def c2012 : VerifiedNonhalting4 := ⟨c2012M,
  GhostNGram.check_neverHalts c2012M c2012S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2012t_closed)⟩
noncomputable def c2013M : Machine 4 := unpackMachine4 17550667217
noncomputable def c2013tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ff7ffdf3f43fdcff40c1c304cf000c3c30f3c0cfd
noncomputable def c2013tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c33c0ffccec0ccc33fccbc0e0ccb3323cc8cce
noncomputable def c2013t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c2013tl c2013tr
noncomputable def c2013S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2013t⟩
theorem c2013tl_closed : every (GhostNGram.checkLocal c2013M c2013S 1) c2013tl.values = true := by
  decide +kernel
theorem c2013tr_closed : every (GhostNGram.checkLocal c2013M c2013S 1) c2013tr.values = true := by
  decide +kernel
theorem c2013t_closed : every (GhostNGram.checkLocal c2013M c2013S 1) c2013t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c2013tl c2013tr (by decide +kernel) c2013tl_closed c2013tr_closed
noncomputable def c2013 : VerifiedNonhalting4 := ⟨c2013M,
  GhostNGram.check_neverHalts c2013M c2013S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2013t_closed)⟩
noncomputable def c2014M : Machine 4 := unpackMachine4 17678667217
noncomputable def c2014tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33fd3ff4cfdf3f43fdf3c00c100c3c3033c30c1
noncomputable def c2014tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0fcccef33b0333ccbf3230c8332cccbc0e
noncomputable def c2014t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c2014tl c2014tr
noncomputable def c2014S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2014t⟩
theorem c2014tl_closed : every (GhostNGram.checkLocal c2014M c2014S 1) c2014tl.values = true := by
  decide +kernel
theorem c2014tr_closed : every (GhostNGram.checkLocal c2014M c2014S 1) c2014tr.values = true := by
  decide +kernel
theorem c2014t_closed : every (GhostNGram.checkLocal c2014M c2014S 1) c2014t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c2014tl c2014tr (by decide +kernel) c2014tl_closed c2014tr_closed
noncomputable def c2014 : VerifiedNonhalting4 := ⟨c2014M,
  GhostNGram.check_neverHalts c2014M c2014S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2014t_closed)⟩
noncomputable def c2015M : Machine 4 := unpackMachine4 17742667217
noncomputable def c2015tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3040c1c304cc1f3c0ff000c3c3033c3ff0
noncomputable def c2015tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30cb3fd3ff7ffd33f7cfdcf04fc1ff043fd
noncomputable def c2015tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c2015tll c2015tlr
noncomputable def c2015trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x333b30e3c3bf0e303bc0eccc8f32fcc830e
noncomputable def c2015trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfff3f3c0ff0ff03cf0f33f3bfcec0cc3f3
noncomputable def c2015tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15566) c2015trl c2015trr
noncomputable def c2015t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c2015tl c2015tr
noncomputable def c2015S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2015t⟩
theorem c2015tll_closed : every (GhostNGram.checkLocal c2015M c2015S 1) c2015tll.values = true := by
  decide +kernel
theorem c2015tlr_closed : every (GhostNGram.checkLocal c2015M c2015S 1) c2015tlr.values = true := by
  decide +kernel
theorem c2015tl_closed : every (GhostNGram.checkLocal c2015M c2015S 1) c2015tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c2015tll c2015tlr (by decide +kernel) c2015tll_closed c2015tlr_closed
theorem c2015trl_closed : every (GhostNGram.checkLocal c2015M c2015S 1) c2015trl.values = true := by
  decide +kernel
theorem c2015trr_closed : every (GhostNGram.checkLocal c2015M c2015S 1) c2015trr.values = true := by
  decide +kernel
theorem c2015tr_closed : every (GhostNGram.checkLocal c2015M c2015S 1) c2015tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15566) c2015trl c2015trr (by decide +kernel) c2015trl_closed c2015trr_closed
theorem c2015t_closed : every (GhostNGram.checkLocal c2015M c2015S 1) c2015t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c2015tl c2015tr (by decide +kernel) c2015tl_closed c2015tr_closed
noncomputable def c2015 : VerifiedNonhalting4 := ⟨c2015M,
  GhostNGram.check_neverHalts c2015M c2015S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2015t_closed)⟩
noncomputable def c2016M : Machine 4 := unpackMachine4 17870667217
noncomputable def c2016tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30c83323ff43fdcff7ffd33f40c1c304cf000c3c30f3c3cfd
noncomputable def c2016tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffffffc3fff3cf03fcfffccec0cfc0e3ccbf323338cf3
noncomputable def c2016t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c2016tl c2016tr
noncomputable def c2016S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2016t⟩
theorem c2016tl_closed : every (GhostNGram.checkLocal c2016M c2016S 1) c2016tl.values = true := by
  decide +kernel
theorem c2016tr_closed : every (GhostNGram.checkLocal c2016M c2016S 1) c2016tr.values = true := by
  decide +kernel
theorem c2016t_closed : every (GhostNGram.checkLocal c2016M c2016S 1) c2016t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c2016tl c2016tr (by decide +kernel) c2016tl_closed c2016tr_closed
noncomputable def c2016 : VerifiedNonhalting4 := ⟨c2016M,
  GhostNGram.check_neverHalts c2016M c2016S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2016t_closed)⟩
noncomputable def c2017M : Machine 4 := unpackMachine4 18062667217
noncomputable def c2017tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ff43fdcff4cfd03f70fdf3f40c1000700133c003030c3c30f3c30c1
noncomputable def c2017tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x303fc00cc033338c0ef03bcce3cc8332ccc8c3200cb032f0cbf32
noncomputable def c2017t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c2017tl c2017tr
noncomputable def c2017S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2017t⟩
theorem c2017tl_closed : every (GhostNGram.checkLocal c2017M c2017S 1) c2017tl.values = true := by
  decide +kernel
theorem c2017tr_closed : every (GhostNGram.checkLocal c2017M c2017S 1) c2017tr.values = true := by
  decide +kernel
theorem c2017t_closed : every (GhostNGram.checkLocal c2017M c2017S 1) c2017t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c2017tl c2017tr (by decide +kernel) c2017tl_closed c2017tr_closed
noncomputable def c2017 : VerifiedNonhalting4 := ⟨c2017M,
  GhostNGram.check_neverHalts c2017M c2017S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2017t_closed)⟩
noncomputable def c2018M : Machine 4 := unpackMachine4 18126667217
noncomputable def c2018tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ff7ffdc3f43fdcff40c1c304cf000c0c30f3c00fd
noncomputable def c2018tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc03c0fcccef33b0033ccbf32c0c8332ccc8c0e
noncomputable def c2018t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c2018tl c2018tr
noncomputable def c2018S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2018t⟩
theorem c2018tl_closed : every (GhostNGram.checkLocal c2018M c2018S 1) c2018tl.values = true := by
  decide +kernel
theorem c2018tr_closed : every (GhostNGram.checkLocal c2018M c2018S 1) c2018tr.values = true := by
  decide +kernel
theorem c2018t_closed : every (GhostNGram.checkLocal c2018M c2018S 1) c2018t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c2018tl c2018tr (by decide +kernel) c2018tl_closed c2018tr_closed
noncomputable def c2018 : VerifiedNonhalting4 := ⟨c2018M,
  GhostNGram.check_neverHalts c2018M c2018S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2018t_closed)⟩
noncomputable def c2019M : Machine 4 := unpackMachine4 18382667217
noncomputable def c2019tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0100070013004cf000c0c30f0c3cf0
noncomputable def c2019tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33fd33f7cfd0ff40fdc30403dc0f70fd
noncomputable def c2019tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c2019tll c2019tlr
noncomputable def c2019trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f320ccb3323cc8c32fff4032c0cbc32
noncomputable def c2019trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303f000f003300cccec038c0ef03bcce
noncomputable def c2019tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 14) c2019trl c2019trr
noncomputable def c2019t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c2019tl c2019tr
noncomputable def c2019S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2019t⟩
theorem c2019tll_closed : every (GhostNGram.checkLocal c2019M c2019S 1) c2019tll.values = true := by
  decide +kernel
theorem c2019tlr_closed : every (GhostNGram.checkLocal c2019M c2019S 1) c2019tlr.values = true := by
  decide +kernel
theorem c2019tl_closed : every (GhostNGram.checkLocal c2019M c2019S 1) c2019tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c2019tll c2019tlr (by decide +kernel) c2019tll_closed c2019tlr_closed
theorem c2019trl_closed : every (GhostNGram.checkLocal c2019M c2019S 1) c2019trl.values = true := by
  decide +kernel
theorem c2019trr_closed : every (GhostNGram.checkLocal c2019M c2019S 1) c2019trr.values = true := by
  decide +kernel
theorem c2019tr_closed : every (GhostNGram.checkLocal c2019M c2019S 1) c2019tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 14) c2019trl c2019trr (by decide +kernel) c2019trl_closed c2019trr_closed
theorem c2019t_closed : every (GhostNGram.checkLocal c2019M c2019S 1) c2019t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c2019tl c2019tr (by decide +kernel) c2019tl_closed c2019tr_closed
noncomputable def c2019 : VerifiedNonhalting4 := ⟨c2019M,
  GhostNGram.check_neverHalts c2019M c2019S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2019t_closed)⟩
noncomputable def c2020M : Machine 4 := unpackMachine4 18638667217
noncomputable def c2020tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3fdcff4cfd03f70fdf3f7cf00307c3000c0c3033c30c1
noncomputable def c2020tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30cf03f333bccec0cff32303b332fff43323ccbc0e
noncomputable def c2020t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c2020tl c2020tr
noncomputable def c2020S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2020t⟩
theorem c2020tl_closed : every (GhostNGram.checkLocal c2020M c2020S 1) c2020tl.values = true := by
  decide +kernel
theorem c2020tr_closed : every (GhostNGram.checkLocal c2020M c2020S 1) c2020tr.values = true := by
  decide +kernel
theorem c2020t_closed : every (GhostNGram.checkLocal c2020M c2020S 1) c2020t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c2020tl c2020tr (by decide +kernel) c2020tl_closed c2020tr_closed
noncomputable def c2020 : VerifiedNonhalting4 := ⟨c2020M,
  GhostNGram.check_neverHalts c2020M c2020S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2020t_closed)⟩
noncomputable def c2021M : Machine 4 := unpackMachine4 18702667217
noncomputable def c2021tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfff43320ff73fd3ff7c010307cf000c0cf030070c1
noncomputable def c2021tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30cf03ff338033c0ccc0ef03800e3ccbf32c038cce
noncomputable def c2021t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c2021tl c2021tr
noncomputable def c2021S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2021t⟩
theorem c2021tl_closed : every (GhostNGram.checkLocal c2021M c2021S 1) c2021tl.values = true := by
  decide +kernel
theorem c2021tr_closed : every (GhostNGram.checkLocal c2021M c2021S 1) c2021tr.values = true := by
  decide +kernel
theorem c2021t_closed : every (GhostNGram.checkLocal c2021M c2021S 1) c2021t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c2021tl c2021tr (by decide +kernel) c2021tl_closed c2021tr_closed
noncomputable def c2021 : VerifiedNonhalting4 := ⟨c2021M,
  GhostNGram.check_neverHalts c2021M c2021S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2021t_closed)⟩
noncomputable def c2022M : Machine 4 := unpackMachine4 18766667217
noncomputable def c2022tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ff7ffdf3f43fdcff40c1c304cf000c3c30f3c0cfd
noncomputable def c2022tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc33c0fcccef33b0333ccbf32f0c8332cccbc0e
noncomputable def c2022t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c2022tl c2022tr
noncomputable def c2022S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2022t⟩
theorem c2022tl_closed : every (GhostNGram.checkLocal c2022M c2022S 1) c2022tl.values = true := by
  decide +kernel
theorem c2022tr_closed : every (GhostNGram.checkLocal c2022M c2022S 1) c2022tr.values = true := by
  decide +kernel
theorem c2022t_closed : every (GhostNGram.checkLocal c2022M c2022S 1) c2022t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c2022tl c2022tr (by decide +kernel) c2022tl_closed c2022tr_closed
noncomputable def c2022 : VerifiedNonhalting4 := ⟨c2022M,
  GhostNGram.check_neverHalts c2022M c2022S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2022t_closed)⟩
noncomputable def c2023M : Machine 4 := unpackMachine4 19086667217
noncomputable def c2023tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xccb3fd3ff7ffd03070c100c0cf0f3c03fd
noncomputable def c2023tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303ff338c3300ff0ce3ccbf320338cce
noncomputable def c2023t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c2023tl c2023tr
noncomputable def c2023S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2023t⟩
theorem c2023tl_closed : every (GhostNGram.checkLocal c2023M c2023S 1) c2023tl.values = true := by
  decide +kernel
theorem c2023tr_closed : every (GhostNGram.checkLocal c2023M c2023S 1) c2023tr.values = true := by
  decide +kernel
theorem c2023t_closed : every (GhostNGram.checkLocal c2023M c2023S 1) c2023t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c2023tl c2023tr (by decide +kernel) c2023tl_closed c2023tr_closed
noncomputable def c2023 : VerifiedNonhalting4 := ⟨c2023M,
  GhostNGram.check_neverHalts c2023M c2023S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2023t_closed)⟩
noncomputable def c2024M : Machine 4 := unpackMachine4 20494667217
noncomputable def c2024t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x303f0cc8cce030403033c03fd
noncomputable def c2024S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2024t⟩
theorem c2024t_closed : every (GhostNGram.checkLocal c2024M c2024S 1) c2024t.values = true := by
  decide +kernel
noncomputable def c2024 : VerifiedNonhalting4 := ⟨c2024M,
  GhostNGram.check_neverHalts c2024M c2024S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2024t_closed)⟩
noncomputable def c2025M : Machine 4 := unpackMachine4 21902667217
noncomputable def c2025tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcc100040c1c304cf000c0c30f0c3cf0
noncomputable def c2025tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffd0ff73fd3ff4cfd00f40fdc3f7cfd
noncomputable def c2025tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15553) c2025tll c2025tlr
noncomputable def c2025trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30efcc8c0ef03b332c0c8c320cc8f32
noncomputable def c2025trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0fc0c3c30fcce3c3bf0e333b003
noncomputable def c2025tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13070) c2025trl c2025trr
noncomputable def c2025t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c2025tl c2025tr
noncomputable def c2025S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2025t⟩
theorem c2025tll_closed : every (GhostNGram.checkLocal c2025M c2025S 1) c2025tll.values = true := by
  decide +kernel
theorem c2025tlr_closed : every (GhostNGram.checkLocal c2025M c2025S 1) c2025tlr.values = true := by
  decide +kernel
theorem c2025tl_closed : every (GhostNGram.checkLocal c2025M c2025S 1) c2025tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15553) c2025tll c2025tlr (by decide +kernel) c2025tll_closed c2025tlr_closed
theorem c2025trl_closed : every (GhostNGram.checkLocal c2025M c2025S 1) c2025trl.values = true := by
  decide +kernel
theorem c2025trr_closed : every (GhostNGram.checkLocal c2025M c2025S 1) c2025trr.values = true := by
  decide +kernel
theorem c2025tr_closed : every (GhostNGram.checkLocal c2025M c2025S 1) c2025tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13070) c2025trl c2025trr (by decide +kernel) c2025trl_closed c2025trr_closed
theorem c2025t_closed : every (GhostNGram.checkLocal c2025M c2025S 1) c2025t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c2025tl c2025tr (by decide +kernel) c2025tl_closed c2025tr_closed
noncomputable def c2025 : VerifiedNonhalting4 := ⟨c2025M,
  GhostNGram.check_neverHalts c2025M c2025S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2025t_closed)⟩
noncomputable def c2026M : Machine 4 := unpackMachine4 21966667217
noncomputable def c2026tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xccbffd00cb3fdc3f43fd3ff7cc1c304cc1f3c003030c0cf003040fd
noncomputable def c2026tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x303f030f0c3000cccef33b0033c3830ecc3800e3ccbf32303bf0e
noncomputable def c2026t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c2026tl c2026tr
noncomputable def c2026S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2026t⟩
theorem c2026tl_closed : every (GhostNGram.checkLocal c2026M c2026S 1) c2026tl.values = true := by
  decide +kernel
theorem c2026tr_closed : every (GhostNGram.checkLocal c2026M c2026S 1) c2026tr.values = true := by
  decide +kernel
theorem c2026t_closed : every (GhostNGram.checkLocal c2026M c2026S 1) c2026t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c2026tl c2026tr (by decide +kernel) c2026tl_closed c2026tr_closed
noncomputable def c2026 : VerifiedNonhalting4 := ⟨c2026M,
  GhostNGram.check_neverHalts c2026M c2026S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2026t_closed)⟩
noncomputable def c2027M : Machine 4 := unpackMachine4 22542667217
noncomputable def c2027tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33040c1c307cf000c3c3033c0c01
noncomputable def c2027tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0c8ffdfff43fd30f4cfdf3f73fd
noncomputable def c2027tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15553) c2027tll c2027tlr
noncomputable def c2027trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc3bc0e0c3800eccc8f32fccb00e
noncomputable def c2027trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0fc0f3c3cc033fc38ccef33b033
noncomputable def c2027tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3854) c2027trl c2027trr
noncomputable def c2027t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c2027tl c2027tr
noncomputable def c2027S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2027t⟩
theorem c2027tll_closed : every (GhostNGram.checkLocal c2027M c2027S 1) c2027tll.values = true := by
  decide +kernel
theorem c2027tlr_closed : every (GhostNGram.checkLocal c2027M c2027S 1) c2027tlr.values = true := by
  decide +kernel
theorem c2027tl_closed : every (GhostNGram.checkLocal c2027M c2027S 1) c2027tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15553) c2027tll c2027tlr (by decide +kernel) c2027tll_closed c2027tlr_closed
theorem c2027trl_closed : every (GhostNGram.checkLocal c2027M c2027S 1) c2027trl.values = true := by
  decide +kernel
theorem c2027trr_closed : every (GhostNGram.checkLocal c2027M c2027S 1) c2027trr.values = true := by
  decide +kernel
theorem c2027tr_closed : every (GhostNGram.checkLocal c2027M c2027S 1) c2027tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3854) c2027trl c2027trr (by decide +kernel) c2027trl_closed c2027trr_closed
theorem c2027t_closed : every (GhostNGram.checkLocal c2027M c2027S 1) c2027t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c2027tl c2027tr (by decide +kernel) c2027tl_closed c2027tr_closed
noncomputable def c2027 : VerifiedNonhalting4 := ⟨c2027M,
  GhostNGram.check_neverHalts c2027M c2027S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2027t_closed)⟩
noncomputable def c2028M : Machine 4 := unpackMachine4 22606667217
noncomputable def c2028tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc323ff7ffd0ff4cfdf3f73fd33040c1c304cf000c3c30f3c3cc1
noncomputable def c2028tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x303f03cf0f3f33bf0e333b033cc3bc0e0c3bf32ccc8f323038f0e
noncomputable def c2028t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c2028tl c2028tr
noncomputable def c2028S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2028t⟩
theorem c2028tl_closed : every (GhostNGram.checkLocal c2028M c2028S 1) c2028tl.values = true := by
  decide +kernel
theorem c2028tr_closed : every (GhostNGram.checkLocal c2028M c2028S 1) c2028tr.values = true := by
  decide +kernel
theorem c2028t_closed : every (GhostNGram.checkLocal c2028M c2028S 1) c2028t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c2028tl c2028tr (by decide +kernel) c2028tl_closed c2028tr_closed
noncomputable def c2028 : VerifiedNonhalting4 := ⟨c2028M,
  GhostNGram.check_neverHalts c2028M c2028S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2028t_closed)⟩
noncomputable def c2029M : Machine 4 := unpackMachine4 23054667337
noncomputable def c2029t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccec0fc3fd0cc8cf23033c0c00c0cf000300c1
noncomputable def c2029S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2029t⟩
theorem c2029t_closed : every (GhostNGram.checkLocal c2029M c2029S 1) c2029t.values = true := by
  decide +kernel
noncomputable def c2029 : VerifiedNonhalting4 := ⟨c2029M,
  GhostNGram.check_neverHalts c2029M c2029S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2029t_closed)⟩
noncomputable def c2030M : Machine 4 := unpackMachine4 23054667397
noncomputable def c2030t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc0fcc3f3338cf2033803f0cc80c10ff4c0c00c0cf0f0300f2
noncomputable def c2030S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2030t⟩
theorem c2030t_closed : every (GhostNGram.checkLocal c2030M c2030S 1) c2030t.values = true := by
  decide +kernel
noncomputable def c2030 : VerifiedNonhalting4 := ⟨c2030M,
  GhostNGram.check_neverHalts c2030M c2030S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2030t_closed)⟩
noncomputable def c2031M : Machine 4 := unpackMachine4 23054667537
noncomputable def c2031tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfff3cfc0ff0ffc3fc3c3c00c0cf00fc0cfc
noncomputable def c2031tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcffcfcec0ff0ff33c8ff20f043fd0cc8cce
noncomputable def c2031t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c2031tl c2031tr
noncomputable def c2031S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2031t⟩
theorem c2031tl_closed : every (GhostNGram.checkLocal c2031M c2031S 1) c2031tl.values = true := by
  decide +kernel
theorem c2031tr_closed : every (GhostNGram.checkLocal c2031M c2031S 1) c2031tr.values = true := by
  decide +kernel
theorem c2031t_closed : every (GhostNGram.checkLocal c2031M c2031S 1) c2031t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c2031tl c2031tr (by decide +kernel) c2031tl_closed c2031tr_closed
noncomputable def c2031 : VerifiedNonhalting4 := ⟨c2031M,
  GhostNGram.check_neverHalts c2031M c2031S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2031t_closed)⟩
noncomputable def c2032M : Machine 4 := unpackMachine4 23054667577
noncomputable def c2032t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303f0cc8cf233380c100c0cf0f0f03fd
noncomputable def c2032S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2032t⟩
theorem c2032t_closed : every (GhostNGram.checkLocal c2032M c2032S 1) c2032t.values = true := by
  decide +kernel
noncomputable def c2032 : VerifiedNonhalting4 := ⟨c2032M,
  GhostNGram.check_neverHalts c2032M c2032S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2032t_closed)⟩
noncomputable def c2033M : Machine 4 := unpackMachine4 23054667597
noncomputable def c2033tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc8cf2fff00c10ff4cfcf3f0ff000c0cf0f0f0ffc
noncomputable def c2033tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33ff3fff0ff33fc3ff3f3b03f3fc8cce0f380ff
noncomputable def c2033t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c2033tl c2033tr
noncomputable def c2033S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2033t⟩
theorem c2033tl_closed : every (GhostNGram.checkLocal c2033M c2033S 1) c2033tl.values = true := by
  decide +kernel
theorem c2033tr_closed : every (GhostNGram.checkLocal c2033M c2033S 1) c2033tr.values = true := by
  decide +kernel
theorem c2033t_closed : every (GhostNGram.checkLocal c2033M c2033S 1) c2033t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c2033tl c2033tr (by decide +kernel) c2033tl_closed c2033tr_closed
noncomputable def c2033 : VerifiedNonhalting4 := ⟨c2033M,
  GhostNGram.check_neverHalts c2033M c2033S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2033t_closed)⟩
noncomputable def c2034M : Machine 4 := unpackMachine4 24462667217
noncomputable def c2034tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ff43fdcff4cfd03f70fdf3f70c100040c133c003030c3c30f3c303d
noncomputable def c2034tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x303f330fcc3f33bc0e333b003fccb3323cc8c3200cb0320cc8c0e
noncomputable def c2034t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c2034tl c2034tr
noncomputable def c2034S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2034t⟩
theorem c2034tl_closed : every (GhostNGram.checkLocal c2034M c2034S 1) c2034tl.values = true := by
  decide +kernel
theorem c2034tr_closed : every (GhostNGram.checkLocal c2034M c2034S 1) c2034tr.values = true := by
  decide +kernel
theorem c2034t_closed : every (GhostNGram.checkLocal c2034M c2034S 1) c2034t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c2034tl c2034tr (by decide +kernel) c2034tl_closed c2034tr_closed
noncomputable def c2034 : VerifiedNonhalting4 := ⟨c2034M,
  GhostNGram.check_neverHalts c2034M c2034S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2034t_closed)⟩
noncomputable def c2035M : Machine 4 := unpackMachine4 24526667217
noncomputable def c2035tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ffd00cb3fdc3f43fd3ff40c1c304cf000c0c30f3c00fd
noncomputable def c2035tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf30f03f000f003330cc0e333bf32ccc8f32c03bcce
noncomputable def c2035t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c2035tl c2035tr
noncomputable def c2035S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2035t⟩
theorem c2035tl_closed : every (GhostNGram.checkLocal c2035M c2035S 1) c2035tl.values = true := by
  decide +kernel
theorem c2035tr_closed : every (GhostNGram.checkLocal c2035M c2035S 1) c2035tr.values = true := by
  decide +kernel
theorem c2035t_closed : every (GhostNGram.checkLocal c2035M c2035S 1) c2035t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c2035tl c2035tr (by decide +kernel) c2035tl_closed c2035tr_closed
noncomputable def c2035 : VerifiedNonhalting4 := ⟨c2035M,
  GhostNGram.check_neverHalts c2035M c2035S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2035t_closed)⟩
noncomputable def c2036M : Machine 4 := unpackMachine4 25102667217
noncomputable def c2036tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ff7ffd0ff4cfdf3f73fdc304c010304cf000c3c30f3c3c3d
noncomputable def c2036tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3cf03fc0cfcce00cccf3f03800ec038f320ccb332fcc8cce
noncomputable def c2036t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c2036tl c2036tr
noncomputable def c2036S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2036t⟩
theorem c2036tl_closed : every (GhostNGram.checkLocal c2036M c2036S 1) c2036tl.values = true := by
  decide +kernel
theorem c2036tr_closed : every (GhostNGram.checkLocal c2036M c2036S 1) c2036tr.values = true := by
  decide +kernel
theorem c2036t_closed : every (GhostNGram.checkLocal c2036M c2036S 1) c2036t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c2036tl c2036tr (by decide +kernel) c2036tl_closed c2036tr_closed
noncomputable def c2036 : VerifiedNonhalting4 := ⟨c2036M,
  GhostNGram.check_neverHalts c2036M c2036S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2036t_closed)⟩
noncomputable def c2037M : Machine 4 := unpackMachine4 25166667217
noncomputable def c2037tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ff7ffdf3f43fdcff40c1c304cf000c3c30f3c0cfd
noncomputable def c2037tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cf3c0ffccec0cccf3fccbc0e0ccb3323cc8cce
noncomputable def c2037t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c2037tl c2037tr
noncomputable def c2037S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2037t⟩
theorem c2037tl_closed : every (GhostNGram.checkLocal c2037M c2037S 1) c2037tl.values = true := by
  decide +kernel
theorem c2037tr_closed : every (GhostNGram.checkLocal c2037M c2037S 1) c2037tr.values = true := by
  decide +kernel
theorem c2037t_closed : every (GhostNGram.checkLocal c2037M c2037S 1) c2037t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c2037tl c2037tr (by decide +kernel) c2037tl_closed c2037tr_closed
noncomputable def c2037 : VerifiedNonhalting4 := ⟨c2037M,
  GhostNGram.check_neverHalts c2037M c2037S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2037t_closed)⟩
noncomputable def c2038M : Machine 4 := unpackMachine4 85067297
noncomputable def c2038t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30c33233380030c300c100c0cf000303fd
noncomputable def c2038S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2038t⟩
theorem c2038t_closed : every (GhostNGram.checkLocal c2038M c2038S 1) c2038t.values = true := by
  decide +kernel
noncomputable def c2038 : VerifiedNonhalting4 := ⟨c2038M,
  GhostNGram.check_neverHalts c2038M c2038S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2038t_closed)⟩
noncomputable def c2039M : Machine 4 := unpackMachine4 149067297
noncomputable def c2039tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303000cc030cf000c0c30f0c3cf0
noncomputable def c2039tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3f403d03f40c1cc30f0c00070c1
noncomputable def c2039tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 780) c2039tll c2039tlr
noncomputable def c2039trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xccc8c320cc80320ff73fd3ff7032
noncomputable def c2039trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc30f003030fcce303bc0e3338003
noncomputable def c2039tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c2039trl c2039trr
noncomputable def c2039t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c2039tl c2039tr
noncomputable def c2039S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2039t⟩
theorem c2039tll_closed : every (GhostNGram.checkLocal c2039M c2039S 1) c2039tll.values = true := by
  decide +kernel
theorem c2039tlr_closed : every (GhostNGram.checkLocal c2039M c2039S 1) c2039tlr.values = true := by
  decide +kernel
theorem c2039tl_closed : every (GhostNGram.checkLocal c2039M c2039S 1) c2039tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 780) c2039tll c2039tlr (by decide +kernel) c2039tll_closed c2039tlr_closed
theorem c2039trl_closed : every (GhostNGram.checkLocal c2039M c2039S 1) c2039trl.values = true := by
  decide +kernel
theorem c2039trr_closed : every (GhostNGram.checkLocal c2039M c2039S 1) c2039trr.values = true := by
  decide +kernel
theorem c2039tr_closed : every (GhostNGram.checkLocal c2039M c2039S 1) c2039tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c2039trl c2039trr (by decide +kernel) c2039trl_closed c2039trr_closed
theorem c2039t_closed : every (GhostNGram.checkLocal c2039M c2039S 1) c2039t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c2039tl c2039tr (by decide +kernel) c2039tl_closed c2039tr_closed
noncomputable def c2039 : VerifiedNonhalting4 := ⟨c2039M,
  GhostNGram.check_neverHalts c2039M c2039S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2039t_closed)⟩
noncomputable def c2040M : Machine 4 := unpackMachine4 213067297
noncomputable def c2040t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc30cc800e33380c100c0cf00c303fd
noncomputable def c2040S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2040t⟩
theorem c2040t_closed : every (GhostNGram.checkLocal c2040M c2040S 1) c2040t.values = true := by
  decide +kernel
noncomputable def c2040 : VerifiedNonhalting4 := ⟨c2040M,
  GhostNGram.check_neverHalts c2040M c2040S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2040t_closed)⟩
noncomputable def c2041M : Machine 4 := unpackMachine4 725067297
noncomputable def c2041tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30c103f4f0c0c3330c030400cc030cf000c0c30f3c0c0c
noncomputable def c2041tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf3c3cc033333bccec0cf3323cc8ffd0ff73fd0cc8c0e
noncomputable def c2041t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c2041tl c2041tr
noncomputable def c2041S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2041t⟩
theorem c2041tl_closed : every (GhostNGram.checkLocal c2041M c2041S 1) c2041tl.values = true := by
  decide +kernel
theorem c2041tr_closed : every (GhostNGram.checkLocal c2041M c2041S 1) c2041tr.values = true := by
  decide +kernel
theorem c2041t_closed : every (GhostNGram.checkLocal c2041M c2041S 1) c2041t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c2041tl c2041tr (by decide +kernel) c2041tl_closed c2041tr_closed
noncomputable def c2041 : VerifiedNonhalting4 := ⟨c2041M,
  GhostNGram.check_neverHalts c2041M c2041S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2041t_closed)⟩
noncomputable def c2042M : Machine 4 := unpackMachine4 789067297
noncomputable def c2042tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30ccc30c0c003300cf033f3033c0c3000c3030f0c3cf0
noncomputable def c2042tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3f4cfd30f4f3d03f70c13304f01fc30c010307cc1
noncomputable def c2042tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3852) c2042tll c2042tlr
noncomputable def c2042trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x300e303bcf23ccbf32003bc320cc8ffd0ff73fdfff7332
noncomputable def c2042trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cf0f3c0cc333ccccccef338f0e0c3b30efc38033
noncomputable def c2042tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15374) c2042trl c2042trr
noncomputable def c2042t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c2042tl c2042tr
noncomputable def c2042S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c2042t⟩
theorem c2042tll_closed : every (GhostNGram.checkLocal c2042M c2042S 1) c2042tll.values = true := by
  decide +kernel
theorem c2042tlr_closed : every (GhostNGram.checkLocal c2042M c2042S 1) c2042tlr.values = true := by
  decide +kernel
theorem c2042tl_closed : every (GhostNGram.checkLocal c2042M c2042S 1) c2042tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3852) c2042tll c2042tlr (by decide +kernel) c2042tll_closed c2042tlr_closed
theorem c2042trl_closed : every (GhostNGram.checkLocal c2042M c2042S 1) c2042trl.values = true := by
  decide +kernel
theorem c2042trr_closed : every (GhostNGram.checkLocal c2042M c2042S 1) c2042trr.values = true := by
  decide +kernel
theorem c2042tr_closed : every (GhostNGram.checkLocal c2042M c2042S 1) c2042tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15374) c2042trl c2042trr (by decide +kernel) c2042trl_closed c2042trr_closed
theorem c2042t_closed : every (GhostNGram.checkLocal c2042M c2042S 1) c2042t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c2042tl c2042tr (by decide +kernel) c2042tl_closed c2042tr_closed
noncomputable def c2042 : VerifiedNonhalting4 := ⟨c2042M,
  GhostNGram.check_neverHalts c2042M c2042S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2042t_closed)⟩
noncomputable def c2043M : Machine 4 := unpackMachine4 853067297
noncomputable def c2043tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33f43fd030730c3c330c1303000cc030cf000c3c30f3c030c
noncomputable def c2043tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf3c3cc033333bccec0ccf3230383323ff4c32cccbc0e
noncomputable def c2043t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c2043tl c2043tr
noncomputable def c2043S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2043t⟩
theorem c2043tl_closed : every (GhostNGram.checkLocal c2043M c2043S 1) c2043tl.values = true := by
  decide +kernel
theorem c2043tr_closed : every (GhostNGram.checkLocal c2043M c2043S 1) c2043tr.values = true := by
  decide +kernel
theorem c2043t_closed : every (GhostNGram.checkLocal c2043M c2043S 1) c2043t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c2043tl c2043tr (by decide +kernel) c2043tl_closed c2043tr_closed
noncomputable def c2043 : VerifiedNonhalting4 := ⟨c2043M,
  GhostNGram.check_neverHalts c2043M c2043S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2043t_closed)⟩
noncomputable def c2044M : Machine 4 := unpackMachine4 213067397
noncomputable def c2044t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33c38cce0cc83fd00c8c0e030400c0c30f3000c0c3033c00fd
noncomputable def c2044S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c2044t⟩
theorem c2044t_closed : every (GhostNGram.checkLocal c2044M c2044S 1) c2044t.values = true := by
  decide +kernel
noncomputable def c2044 : VerifiedNonhalting4 := ⟨c2044M,
  GhostNGram.check_neverHalts c2044M c2044S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2044t_closed)⟩
noncomputable def c2045M : Machine 4 := unpackMachine4 85067497
noncomputable def c2045tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x1b2b7015d667ecc00575ecfb30015d0e7ecc00001e832af015d007ecc0057539fb300003800399005753f4163015d67d058c057400016300000000180d2d0000060000067d018005743f41630003fa03990
noncomputable def c2045tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x4073b9d0001e80c8040000073b9dd2f59f667e34bd0fd99f8d2f53f667e00000003201d2f599ce7e34bd0e739f8d2f539ce7e34bd00039f8002a3f43ba000acfd0ee8d2f401ce7e34bd7b339f8
noncomputable def c2045tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 67554012) c2045tll c2045tlr
noncomputable def c2045trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x2e000d93815d4e7e82e057599fa0b815d007e82e00000190e080004064382057439fa0b800acfd9f69ae97eccfda400a8fd9f69ae9739cfda40007a1d7d5ae9601cfda6ba58e73f69ae9799cfda400ae7d9f69
noncomputable def c2045trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x2ba5fb3ed43ae9739fb50eba5e67ed43ae9601fb50c00acfd0d33002b9f434ceba58e7ed43002be80f4ceba58000403002a000f4cc007cfd06760001ecfa1580078fd0676001f9f419d800a8fd0d33
noncomputable def c2045tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3214947918) c2045trl c2045trr
noncomputable def c2045t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2999363583777) c2045tl c2045tr
noncomputable def c2045S : GhostNGram.Certificate 4 := ⟨(unpackWindows 19 3 5 0x1ecfb33f4e7e1cfc01fb3eccfd91fb3eccf339ce731ce601cf3e84fd01fa1e80c0018000), (unpackWindows 4 3 5 0x5740056ba58000), c2045t⟩
theorem c2045tll_closed : every (GhostNGram.checkLocal c2045M c2045S 2) c2045tll.values = true := by
  decide +kernel
theorem c2045tlr_closed : every (GhostNGram.checkLocal c2045M c2045S 2) c2045tlr.values = true := by
  decide +kernel
theorem c2045tl_closed : every (GhostNGram.checkLocal c2045M c2045S 2) c2045tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 67554012) c2045tll c2045tlr (by decide +kernel) c2045tll_closed c2045tlr_closed
theorem c2045trl_closed : every (GhostNGram.checkLocal c2045M c2045S 2) c2045trl.values = true := by
  decide +kernel
theorem c2045trr_closed : every (GhostNGram.checkLocal c2045M c2045S 2) c2045trr.values = true := by
  decide +kernel
theorem c2045tr_closed : every (GhostNGram.checkLocal c2045M c2045S 2) c2045tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3214947918) c2045trl c2045trr (by decide +kernel) c2045trl_closed c2045trr_closed
theorem c2045t_closed : every (GhostNGram.checkLocal c2045M c2045S 2) c2045t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2999363583777) c2045tl c2045tr (by decide +kernel) c2045tl_closed c2045tr_closed
noncomputable def c2045 : VerifiedNonhalting4 := ⟨c2045M,
  GhostNGram.check_neverHalts c2045M c2045S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2045t_closed)⟩
noncomputable def c2046M : Machine 4 := unpackMachine4 149067497
noncomputable def c2046tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3f703d33f40c1fcf3001c30733cf0f033cf3c0030f0c0cf030f0f3c
noncomputable def c2046tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cc3f00ccc3333bf32f03bccecccbc320ccbffdcff4ffd30c8f32
noncomputable def c2046t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c2046tl c2046tr
noncomputable def c2046S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2046t⟩
theorem c2046tl_closed : every (GhostNGram.checkLocal c2046M c2046S 1) c2046tl.values = true := by
  decide +kernel
theorem c2046tr_closed : every (GhostNGram.checkLocal c2046M c2046S 1) c2046tr.values = true := by
  decide +kernel
theorem c2046t_closed : every (GhostNGram.checkLocal c2046M c2046S 1) c2046t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c2046tl c2046tr (by decide +kernel) c2046tl_closed c2046tr_closed
noncomputable def c2046 : VerifiedNonhalting4 := ⟨c2046M,
  GhostNGram.check_neverHalts c2046M c2046S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2046t_closed)⟩
noncomputable def c2047M : Machine 4 := unpackMachine4 213067497
noncomputable def c2047tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3c00f303c30f0cf000c0c30f0c3cf0
noncomputable def c2047tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33f40fdc3f40c1ccf0f3cfcf30c1
noncomputable def c2047tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 828) c2047tll c2047tlr
noncomputable def c2047trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f320ccb3323ccbffd0ff73fd3ff7032
noncomputable def c2047trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf30fc03330fcce303bc0e3338c03
noncomputable def c2047tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12302) c2047trl c2047trr
noncomputable def c2047t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c2047tl c2047tr
noncomputable def c2047S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2047t⟩
theorem c2047tll_closed : every (GhostNGram.checkLocal c2047M c2047S 1) c2047tll.values = true := by
  decide +kernel
theorem c2047tlr_closed : every (GhostNGram.checkLocal c2047M c2047S 1) c2047tlr.values = true := by
  decide +kernel
theorem c2047tl_closed : every (GhostNGram.checkLocal c2047M c2047S 1) c2047tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 828) c2047tll c2047tlr (by decide +kernel) c2047tll_closed c2047tlr_closed
theorem c2047trl_closed : every (GhostNGram.checkLocal c2047M c2047S 1) c2047trl.values = true := by
  decide +kernel
theorem c2047trr_closed : every (GhostNGram.checkLocal c2047M c2047S 1) c2047trr.values = true := by
  decide +kernel
theorem c2047tr_closed : every (GhostNGram.checkLocal c2047M c2047S 1) c2047tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12302) c2047trl c2047trr (by decide +kernel) c2047trl_closed c2047trr_closed
theorem c2047t_closed : every (GhostNGram.checkLocal c2047M c2047S 1) c2047t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c2047tl c2047tr (by decide +kernel) c2047tl_closed c2047tr_closed
noncomputable def c2047 : VerifiedNonhalting4 := ⟨c2047M,
  GhostNGram.check_neverHalts c2047M c2047S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2047t_closed)⟩
noncomputable def c2048M : Machine 4 := unpackMachine4 469067497
noncomputable def c2048tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf40c130f7c3d30f3c3c00c3c3033c033c
noncomputable def c2048tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcc3f038ccef00c332f3f43fdf0c8cf2
noncomputable def c2048t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c2048tl c2048tr
noncomputable def c2048S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2048t⟩
theorem c2048tl_closed : every (GhostNGram.checkLocal c2048M c2048S 1) c2048tl.values = true := by
  decide +kernel
theorem c2048tr_closed : every (GhostNGram.checkLocal c2048M c2048S 1) c2048tr.values = true := by
  decide +kernel
theorem c2048t_closed : every (GhostNGram.checkLocal c2048M c2048S 1) c2048t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c2048tl c2048tr (by decide +kernel) c2048tl_closed c2048tr_closed
noncomputable def c2048 : VerifiedNonhalting4 := ⟨c2048M,
  GhostNGram.check_neverHalts c2048M c2048S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2048t_closed)⟩
noncomputable def c2049M : Machine 4 := unpackMachine4 725067497
noncomputable def c2049t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcf3333bc330ccbcfd0ff7c0e0307c3c0cf0cf000c3c3030f0cfd
noncomputable def c2049S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2049t⟩
theorem c2049t_closed : every (GhostNGram.checkLocal c2049M c2049S 1) c2049t.values = true := by
  decide +kernel
noncomputable def c2049 : VerifiedNonhalting4 := ⟨c2049M,
  GhostNGram.check_neverHalts c2049M c2049S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2049t_closed)⟩
noncomputable def c2050M : Machine 4 := unpackMachine4 789067497
noncomputable def c2050tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0f433cf0040c100f0c3c00c3c3033c3c3c
noncomputable def c2050tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33cccce30cfc330cc8c0ef3f43fdf0cbc0e
noncomputable def c2050t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c2050tl c2050tr
noncomputable def c2050S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2050t⟩
theorem c2050tl_closed : every (GhostNGram.checkLocal c2050M c2050S 1) c2050tl.values = true := by
  decide +kernel
theorem c2050tr_closed : every (GhostNGram.checkLocal c2050M c2050S 1) c2050tr.values = true := by
  decide +kernel
theorem c2050t_closed : every (GhostNGram.checkLocal c2050M c2050S 1) c2050t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c2050tl c2050tr (by decide +kernel) c2050tl_closed c2050tr_closed
noncomputable def c2050 : VerifiedNonhalting4 := ⟨c2050M,
  GhostNGram.check_neverHalts c2050M c2050S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2050t_closed)⟩
noncomputable def c2051M : Machine 4 := unpackMachine4 853067497
noncomputable def c2051t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x33ccccef0cc3320ff7c32f038cfd0cf00c130f0030f0c0cf0f0f3cfd
noncomputable def c2051S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2051t⟩
theorem c2051t_closed : every (GhostNGram.checkLocal c2051M c2051S 1) c2051t.values = true := by
  decide +kernel
noncomputable def c2051 : VerifiedNonhalting4 := ⟨c2051M,
  GhostNGram.check_neverHalts c2051M c2051S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2051t_closed)⟩
noncomputable def c2052M : Machine 4 := unpackMachine4 88267297
noncomputable def c2052tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f3d0ff433dccf4f3df0300c100c0cf0f3c30c1
noncomputable def c2052tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ccec00ccf2f3c8cceccc8f323ff7ffd0ccbf32
noncomputable def c2052t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c2052tl c2052tr
noncomputable def c2052S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2052t⟩
theorem c2052tl_closed : every (GhostNGram.checkLocal c2052M c2052S 1) c2052tl.values = true := by
  decide +kernel
theorem c2052tr_closed : every (GhostNGram.checkLocal c2052M c2052S 1) c2052tr.values = true := by
  decide +kernel
theorem c2052t_closed : every (GhostNGram.checkLocal c2052M c2052S 1) c2052t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c2052tl c2052tr (by decide +kernel) c2052tl_closed c2052tr_closed
noncomputable def c2052 : VerifiedNonhalting4 := ⟨c2052M,
  GhostNGram.check_neverHalts c2052M c2052S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2052t_closed)⟩
noncomputable def c2053M : Machine 4 := unpackMachine4 152267297
noncomputable def c2053tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf400103070c133c3cf000c0c30f0c3c0c
noncomputable def c2053tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfdfcf40fdc3f733d30f7c3d0cf4f3d
noncomputable def c2053tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12349) c2053tll c2053tlr
noncomputable def c2053trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x332c0c8c32f0cbffd0ff73fd3ff4032
noncomputable def c2053trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3003f038ccef33bcf23ccbf3233c8c0e
noncomputable def c2053tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c2053trl c2053trr
noncomputable def c2053t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c2053tl c2053tr
noncomputable def c2053S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2053t⟩
theorem c2053tll_closed : every (GhostNGram.checkLocal c2053M c2053S 1) c2053tll.values = true := by
  decide +kernel
theorem c2053tlr_closed : every (GhostNGram.checkLocal c2053M c2053S 1) c2053tlr.values = true := by
  decide +kernel
theorem c2053tl_closed : every (GhostNGram.checkLocal c2053M c2053S 1) c2053tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12349) c2053tll c2053tlr (by decide +kernel) c2053tll_closed c2053tlr_closed
theorem c2053trl_closed : every (GhostNGram.checkLocal c2053M c2053S 1) c2053trl.values = true := by
  decide +kernel
theorem c2053trr_closed : every (GhostNGram.checkLocal c2053M c2053S 1) c2053trr.values = true := by
  decide +kernel
theorem c2053tr_closed : every (GhostNGram.checkLocal c2053M c2053S 1) c2053tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c2053trl c2053trr (by decide +kernel) c2053trl_closed c2053trr_closed
theorem c2053t_closed : every (GhostNGram.checkLocal c2053M c2053S 1) c2053t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c2053tl c2053tr (by decide +kernel) c2053tl_closed c2053tr_closed
noncomputable def c2053 : VerifiedNonhalting4 := ⟨c2053M,
  GhostNGram.check_neverHalts c2053M c2053S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2053t_closed)⟩
noncomputable def c2054M : Machine 4 := unpackMachine4 216267297
noncomputable def c2054tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3df0300c1c304cf000c0c30f0c3cf0
noncomputable def c2054tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfdfcf40fdc3f733d30f7c3d0cf4f3d
noncomputable def c2054tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12349) c2054tll c2054tlr
noncomputable def c2054trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x333230cbc320ccbffd0ff73fd3ff4032
noncomputable def c2054trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc00cccef338c0efcc8cf2f3cbc0e
noncomputable def c2054tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c2054trl c2054trr
noncomputable def c2054t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c2054tl c2054tr
noncomputable def c2054S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2054t⟩
theorem c2054tll_closed : every (GhostNGram.checkLocal c2054M c2054S 1) c2054tll.values = true := by
  decide +kernel
theorem c2054tlr_closed : every (GhostNGram.checkLocal c2054M c2054S 1) c2054tlr.values = true := by
  decide +kernel
theorem c2054tl_closed : every (GhostNGram.checkLocal c2054M c2054S 1) c2054tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12349) c2054tll c2054tlr (by decide +kernel) c2054tll_closed c2054tlr_closed
theorem c2054trl_closed : every (GhostNGram.checkLocal c2054M c2054S 1) c2054trl.values = true := by
  decide +kernel
theorem c2054trr_closed : every (GhostNGram.checkLocal c2054M c2054S 1) c2054trr.values = true := by
  decide +kernel
theorem c2054tr_closed : every (GhostNGram.checkLocal c2054M c2054S 1) c2054tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c2054trl c2054trr (by decide +kernel) c2054trl_closed c2054trr_closed
theorem c2054t_closed : every (GhostNGram.checkLocal c2054M c2054S 1) c2054t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c2054tl c2054tr (by decide +kernel) c2054tl_closed c2054tr_closed
noncomputable def c2054 : VerifiedNonhalting4 := ⟨c2054M,
  GhostNGram.check_neverHalts c2054M c2054S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2054t_closed)⟩
noncomputable def c2055M : Machine 4 := unpackMachine4 280267297
noncomputable def c2055tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xff73fdccf4f3dfcf40c1c307cf000c0cf0f03033d
noncomputable def c2055tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c00fcf2333bcce3ccbf32fff4332ccc8cf2
noncomputable def c2055t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c2055tl c2055tr
noncomputable def c2055S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2055t⟩
theorem c2055tl_closed : every (GhostNGram.checkLocal c2055M c2055S 1) c2055tl.values = true := by
  decide +kernel
theorem c2055tr_closed : every (GhostNGram.checkLocal c2055M c2055S 1) c2055tr.values = true := by
  decide +kernel
theorem c2055t_closed : every (GhostNGram.checkLocal c2055M c2055S 1) c2055t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c2055tl c2055tr (by decide +kernel) c2055tl_closed c2055tr_closed
noncomputable def c2055 : VerifiedNonhalting4 := ⟨c2055M,
  GhostNGram.check_neverHalts c2055M c2055S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2055t_closed)⟩
noncomputable def c2056M : Machine 4 := unpackMachine4 408267297
noncomputable def c2056tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33d03f403d30f7c3d33c3c0c00c0c30f0c00c1
noncomputable def c2056tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc00cc0ef038ccef0c8332f3f43fd30c8cf2
noncomputable def c2056t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c2056tl c2056tr
noncomputable def c2056S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2056t⟩
theorem c2056tl_closed : every (GhostNGram.checkLocal c2056M c2056S 1) c2056tl.values = true := by
  decide +kernel
theorem c2056tr_closed : every (GhostNGram.checkLocal c2056M c2056S 1) c2056tr.values = true := by
  decide +kernel
theorem c2056t_closed : every (GhostNGram.checkLocal c2056M c2056S 1) c2056t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c2056tl c2056tr (by decide +kernel) c2056tl_closed c2056tr_closed
noncomputable def c2056 : VerifiedNonhalting4 := ⟨c2056M,
  GhostNGram.check_neverHalts c2056M c2056S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2056t_closed)⟩
noncomputable def c2057M : Machine 4 := unpackMachine4 472267297
noncomputable def c2057tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c3d0cf403df0040c130f7c0c0007c3000c0c3033c0c01
noncomputable def c2057tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccec00cc0e33c800ef038c32f0c83fd33f7cfd00c8332
noncomputable def c2057t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c2057tl c2057tr
noncomputable def c2057S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2057t⟩
theorem c2057tl_closed : every (GhostNGram.checkLocal c2057M c2057S 1) c2057tl.values = true := by
  decide +kernel
theorem c2057tr_closed : every (GhostNGram.checkLocal c2057M c2057S 1) c2057tr.values = true := by
  decide +kernel
theorem c2057t_closed : every (GhostNGram.checkLocal c2057M c2057S 1) c2057t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c2057tl c2057tr (by decide +kernel) c2057tl_closed c2057tr_closed
noncomputable def c2057 : VerifiedNonhalting4 := ⟨c2057M,
  GhostNGram.check_neverHalts c2057M c2057S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2057t_closed)⟩
noncomputable def c2058M : Machine 4 := unpackMachine4 536267297
noncomputable def c2058tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfd30f7c3d0cf7c0c00c3c3033c00c1
noncomputable def c2058tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc00fc0e33383320ff4c32f0c8cf2
noncomputable def c2058t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c2058tl c2058tr
noncomputable def c2058S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2058t⟩
theorem c2058tl_closed : every (GhostNGram.checkLocal c2058M c2058S 1) c2058tl.values = true := by
  decide +kernel
theorem c2058tr_closed : every (GhostNGram.checkLocal c2058M c2058S 1) c2058tr.values = true := by
  decide +kernel
theorem c2058t_closed : every (GhostNGram.checkLocal c2058M c2058S 1) c2058t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c2058tl c2058tr (by decide +kernel) c2058tl_closed c2058tr_closed
noncomputable def c2058 : VerifiedNonhalting4 := ⟨c2058M,
  GhostNGram.check_neverHalts c2058M c2058S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2058t_closed)⟩
noncomputable def c2059M : Machine 4 := unpackMachine4 728267297
noncomputable def c2059tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3df0300c1c304cf000c0c30f0c3cf0
noncomputable def c2059tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3f7f3d03f733d30f7c3d0cf4f3d
noncomputable def c2059tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12349) c2059tll c2059tlr
noncomputable def c2059trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x333230cbc320cc8ffdf3f43fdcff7ffd
noncomputable def c2059trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0ccccef338c0efcc8cf2f3cbc0e
noncomputable def c2059tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c2059trl c2059trr
noncomputable def c2059t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c2059tl c2059tr
noncomputable def c2059S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2059t⟩
theorem c2059tll_closed : every (GhostNGram.checkLocal c2059M c2059S 1) c2059tll.values = true := by
  decide +kernel
theorem c2059tlr_closed : every (GhostNGram.checkLocal c2059M c2059S 1) c2059tlr.values = true := by
  decide +kernel
theorem c2059tl_closed : every (GhostNGram.checkLocal c2059M c2059S 1) c2059tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12349) c2059tll c2059tlr (by decide +kernel) c2059tll_closed c2059tlr_closed
theorem c2059trl_closed : every (GhostNGram.checkLocal c2059M c2059S 1) c2059trl.values = true := by
  decide +kernel
theorem c2059trr_closed : every (GhostNGram.checkLocal c2059M c2059S 1) c2059trr.values = true := by
  decide +kernel
theorem c2059tr_closed : every (GhostNGram.checkLocal c2059M c2059S 1) c2059tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c2059trl c2059trr (by decide +kernel) c2059trl_closed c2059trr_closed
theorem c2059t_closed : every (GhostNGram.checkLocal c2059M c2059S 1) c2059t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c2059tl c2059tr (by decide +kernel) c2059tl_closed c2059tr_closed
noncomputable def c2059 : VerifiedNonhalting4 := ⟨c2059M,
  GhostNGram.check_neverHalts c2059M c2059S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2059t_closed)⟩
noncomputable def c2060M : Machine 4 := unpackMachine4 792267297
noncomputable def c2060tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c010304001c004c0133c3cf000c0c30f0c3c0c
noncomputable def c2060tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3f4f3dfcf40fdf0f433d00f703d30f733d
noncomputable def c2060tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12481) c2060tll c2060tlr
noncomputable def c2060trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x332cccb03230cbc323ff7ffdf3f43fdcff4032
noncomputable def c2060trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0cfc0e333bcce003b00efcc8cf2f3c8c0e
noncomputable def c2060tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c2060trl c2060trr
noncomputable def c2060t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c2060tl c2060tr
noncomputable def c2060S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2060t⟩
theorem c2060tll_closed : every (GhostNGram.checkLocal c2060M c2060S 1) c2060tll.values = true := by
  decide +kernel
theorem c2060tlr_closed : every (GhostNGram.checkLocal c2060M c2060S 1) c2060tlr.values = true := by
  decide +kernel
theorem c2060tl_closed : every (GhostNGram.checkLocal c2060M c2060S 1) c2060tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12481) c2060tll c2060tlr (by decide +kernel) c2060tll_closed c2060tlr_closed
theorem c2060trl_closed : every (GhostNGram.checkLocal c2060M c2060S 1) c2060trl.values = true := by
  decide +kernel
theorem c2060trr_closed : every (GhostNGram.checkLocal c2060M c2060S 1) c2060trr.values = true := by
  decide +kernel
theorem c2060tr_closed : every (GhostNGram.checkLocal c2060M c2060S 1) c2060tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c2060trl c2060trr (by decide +kernel) c2060trl_closed c2060trr_closed
theorem c2060t_closed : every (GhostNGram.checkLocal c2060M c2060S 1) c2060t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c2060tl c2060tr (by decide +kernel) c2060tl_closed c2060tr_closed
noncomputable def c2060 : VerifiedNonhalting4 := ⟨c2060M,
  GhostNGram.check_neverHalts c2060M c2060S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2060t_closed)⟩
noncomputable def c2061M : Machine 4 := unpackMachine4 856267297
noncomputable def c2061tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cfdfcf4cfdccf7c3d0cf4f3dc307c0c0304cf000c3c30f3c0c3d
noncomputable def c2061tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3033333bccef3cbf3233cbc0ecccbc320ccbffdcff4ffd30c8f32
noncomputable def c2061t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c2061tl c2061tr
noncomputable def c2061S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2061t⟩
theorem c2061tl_closed : every (GhostNGram.checkLocal c2061M c2061S 1) c2061tl.values = true := by
  decide +kernel
theorem c2061tr_closed : every (GhostNGram.checkLocal c2061M c2061S 1) c2061tr.values = true := by
  decide +kernel
theorem c2061t_closed : every (GhostNGram.checkLocal c2061M c2061S 1) c2061t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c2061tl c2061tr (by decide +kernel) c2061tl_closed c2061tr_closed
noncomputable def c2061 : VerifiedNonhalting4 := ⟨c2061M,
  GhostNGram.check_neverHalts c2061M c2061S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2061t_closed)⟩
noncomputable def c2062M : Machine 4 := unpackMachine4 920267297
noncomputable def c2062tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xff73fdccf4f3dfcf40c1c307cf000c0cf0f03033d
noncomputable def c2062tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30cfc33333bccec0cff3233cb332fff43323ccbcf2
noncomputable def c2062t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c2062tl c2062tr
noncomputable def c2062S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2062t⟩
theorem c2062tl_closed : every (GhostNGram.checkLocal c2062M c2062S 1) c2062tl.values = true := by
  decide +kernel
theorem c2062tr_closed : every (GhostNGram.checkLocal c2062M c2062S 1) c2062tr.values = true := by
  decide +kernel
theorem c2062t_closed : every (GhostNGram.checkLocal c2062M c2062S 1) c2062t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c2062tl c2062tr (by decide +kernel) c2062tl_closed c2062tr_closed
noncomputable def c2062 : VerifiedNonhalting4 := ⟨c2062M,
  GhostNGram.check_neverHalts c2062M c2062S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2062t_closed)⟩
noncomputable def c2063M : Machine 4 := unpackMachine4 1048267297
noncomputable def c2063tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcf433d3cf7c0c00c0cf0f3c00c1
noncomputable def c2063tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0ccccef338cf23ff7ffd0ccbcf2
noncomputable def c2063t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c2063tl c2063tr
noncomputable def c2063S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2063t⟩
theorem c2063tl_closed : every (GhostNGram.checkLocal c2063M c2063S 1) c2063tl.values = true := by
  decide +kernel
theorem c2063tr_closed : every (GhostNGram.checkLocal c2063M c2063S 1) c2063tr.values = true := by
  decide +kernel
theorem c2063t_closed : every (GhostNGram.checkLocal c2063M c2063S 1) c2063t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c2063tl c2063tr (by decide +kernel) c2063tl_closed c2063tr_closed
noncomputable def c2063 : VerifiedNonhalting4 := ⟨c2063M,
  GhostNGram.check_neverHalts c2063M c2063S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2063t_closed)⟩
noncomputable def c2064M : Machine 4 := unpackMachine4 1112267297
noncomputable def c2064tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c307f00c00307f0f0000c030f03c3c0f00c
noncomputable def c2064tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfccf4333d3ccf7fc3d030f43c3d3f0f4033d
noncomputable def c2064tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258241) c2064tll c2064tlr
noncomputable def c2064trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc3c8f332fccc803320cff4f3fdfcff43332
noncomputable def c2064trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf00ccf0cefc33bf30efc3c8330e3cc3830ce
noncomputable def c2064tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61682) c2064trl c2064trr
noncomputable def c2064t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1021) c2064tl c2064tr
noncomputable def c2064S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xfcf0c0), c2064t⟩
theorem c2064tll_closed : every (GhostNGram.checkLocal c2064M c2064S 2) c2064tll.values = true := by
  decide +kernel
theorem c2064tlr_closed : every (GhostNGram.checkLocal c2064M c2064S 2) c2064tlr.values = true := by
  decide +kernel
theorem c2064tl_closed : every (GhostNGram.checkLocal c2064M c2064S 2) c2064tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258241) c2064tll c2064tlr (by decide +kernel) c2064tll_closed c2064tlr_closed
theorem c2064trl_closed : every (GhostNGram.checkLocal c2064M c2064S 2) c2064trl.values = true := by
  decide +kernel
theorem c2064trr_closed : every (GhostNGram.checkLocal c2064M c2064S 2) c2064trr.values = true := by
  decide +kernel
theorem c2064tr_closed : every (GhostNGram.checkLocal c2064M c2064S 2) c2064tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61682) c2064trl c2064trr (by decide +kernel) c2064trl_closed c2064trr_closed
theorem c2064t_closed : every (GhostNGram.checkLocal c2064M c2064S 2) c2064t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1021) c2064tl c2064tr (by decide +kernel) c2064tl_closed c2064tr_closed
noncomputable def c2064 : VerifiedNonhalting4 := ⟨c2064M,
  GhostNGram.check_neverHalts c2064M c2064S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2064t_closed)⟩
noncomputable def c2065M : Machine 4 := unpackMachine4 1176267297
noncomputable def c2065t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccec0cc33233cbcf2030433d00c0cf0f0303fd
noncomputable def c2065S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2065t⟩
theorem c2065t_closed : every (GhostNGram.checkLocal c2065M c2065S 1) c2065t.values = true := by
  decide +kernel
noncomputable def c2065 : VerifiedNonhalting4 := ⟨c2065M,
  GhostNGram.check_neverHalts c2065M c2065S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2065t_closed)⟩
noncomputable def c2066M : Machine 4 := unpackMachine4 88267497
noncomputable def c2066tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf0c13c0f3f03c00304f0f0000c3c0300c3c3f0f0
noncomputable def c2066tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfccf4333d3ccf7fc3d030f43c3d3f0f4033d
noncomputable def c2066tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258241) c2066tll c2066tlr
noncomputable def c2066trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc3c8f332fccc803320cff4f3fdfcff43332
noncomputable def c2066trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc00cf0cefc33bf30efc3c8330e3cc3830ce
noncomputable def c2066tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61682) c2066trl c2066trr
noncomputable def c2066t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1021) c2066tl c2066tr
noncomputable def c2066S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xfcf0c0), c2066t⟩
theorem c2066tll_closed : every (GhostNGram.checkLocal c2066M c2066S 2) c2066tll.values = true := by
  decide +kernel
theorem c2066tlr_closed : every (GhostNGram.checkLocal c2066M c2066S 2) c2066tlr.values = true := by
  decide +kernel
theorem c2066tl_closed : every (GhostNGram.checkLocal c2066M c2066S 2) c2066tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258241) c2066tll c2066tlr (by decide +kernel) c2066tll_closed c2066tlr_closed
theorem c2066trl_closed : every (GhostNGram.checkLocal c2066M c2066S 2) c2066trl.values = true := by
  decide +kernel
theorem c2066trr_closed : every (GhostNGram.checkLocal c2066M c2066S 2) c2066trr.values = true := by
  decide +kernel
theorem c2066tr_closed : every (GhostNGram.checkLocal c2066M c2066S 2) c2066tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61682) c2066trl c2066trr (by decide +kernel) c2066trl_closed c2066trr_closed
theorem c2066t_closed : every (GhostNGram.checkLocal c2066M c2066S 2) c2066t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1021) c2066tl c2066tr (by decide +kernel) c2066tl_closed c2066tr_closed
noncomputable def c2066 : VerifiedNonhalting4 := ⟨c2066M,
  GhostNGram.check_neverHalts c2066M c2066S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2066t_closed)⟩
noncomputable def c2067M : Machine 4 := unpackMachine4 152267497
noncomputable def c2067tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33d0304c3df0f7c3c00c3c3033c3001
noncomputable def c2067tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0333cbc0e333bc32f3f43fd30c8332
noncomputable def c2067t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c2067tl c2067tr
noncomputable def c2067S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2067t⟩
theorem c2067tl_closed : every (GhostNGram.checkLocal c2067M c2067S 1) c2067tl.values = true := by
  decide +kernel
theorem c2067tr_closed : every (GhostNGram.checkLocal c2067M c2067S 1) c2067tr.values = true := by
  decide +kernel
theorem c2067t_closed : every (GhostNGram.checkLocal c2067M c2067S 1) c2067t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c2067tl c2067tr (by decide +kernel) c2067tl_closed c2067tr_closed
noncomputable def c2067 : VerifiedNonhalting4 := ⟨c2067M,
  GhostNGram.check_neverHalts c2067M c2067S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2067t_closed)⟩
noncomputable def c2068M : Machine 4 := unpackMachine4 216267497
noncomputable def c2068tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3df0f00c1c304cf000c0c30f0c3cf0
noncomputable def c2068tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfdfcf40fdc3f733d30f7c3d0cf4f3d
noncomputable def c2068tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12349) c2068tll c2068tlr
noncomputable def c2068trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x333230cbc320ccbffd0ff73fd3ff7032
noncomputable def c2068trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf00cccef338c0efcc8cf2f3cbc0e
noncomputable def c2068tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c2068trl c2068trr
noncomputable def c2068t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c2068tl c2068tr
noncomputable def c2068S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2068t⟩
theorem c2068tll_closed : every (GhostNGram.checkLocal c2068M c2068S 1) c2068tll.values = true := by
  decide +kernel
theorem c2068tlr_closed : every (GhostNGram.checkLocal c2068M c2068S 1) c2068tlr.values = true := by
  decide +kernel
theorem c2068tl_closed : every (GhostNGram.checkLocal c2068M c2068S 1) c2068tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12349) c2068tll c2068tlr (by decide +kernel) c2068tll_closed c2068tlr_closed
theorem c2068trl_closed : every (GhostNGram.checkLocal c2068M c2068S 1) c2068trl.values = true := by
  decide +kernel
theorem c2068trr_closed : every (GhostNGram.checkLocal c2068M c2068S 1) c2068trr.values = true := by
  decide +kernel
theorem c2068tr_closed : every (GhostNGram.checkLocal c2068M c2068S 1) c2068tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c2068trl c2068trr (by decide +kernel) c2068trl_closed c2068trr_closed
theorem c2068t_closed : every (GhostNGram.checkLocal c2068M c2068S 1) c2068t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c2068tl c2068tr (by decide +kernel) c2068tl_closed c2068tr_closed
noncomputable def c2068 : VerifiedNonhalting4 := ⟨c2068M,
  GhostNGram.check_neverHalts c2068M c2068S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2068t_closed)⟩
noncomputable def c2069M : Machine 4 := unpackMachine4 280267497
noncomputable def c2069tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xff73fdccf4f3dfcf40c1c307cf000c0cf0f0f033d
noncomputable def c2069tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc00fc03333bcce000ff3233cb332fff43323ccbcf2
noncomputable def c2069t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c2069tl c2069tr
noncomputable def c2069S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2069t⟩
theorem c2069tl_closed : every (GhostNGram.checkLocal c2069M c2069S 1) c2069tl.values = true := by
  decide +kernel
theorem c2069tr_closed : every (GhostNGram.checkLocal c2069M c2069S 1) c2069tr.values = true := by
  decide +kernel
theorem c2069t_closed : every (GhostNGram.checkLocal c2069M c2069S 1) c2069t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c2069tl c2069tr (by decide +kernel) c2069tl_closed c2069tr_closed
noncomputable def c2069 : VerifiedNonhalting4 := ⟨c2069M,
  GhostNGram.check_neverHalts c2069M c2069S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2069t_closed)⟩
noncomputable def c2070M : Machine 4 := unpackMachine4 408267497
noncomputable def c2070t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccef00c3fd0cc8cf2f0f00c100c0cf030f033d
noncomputable def c2070S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2070t⟩
theorem c2070t_closed : every (GhostNGram.checkLocal c2070M c2070S 1) c2070t.values = true := by
  decide +kernel
noncomputable def c2070 : VerifiedNonhalting4 := ⟨c2070M,
  GhostNGram.check_neverHalts c2070M c2070S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2070t_closed)⟩
noncomputable def c2071M : Machine 4 := unpackMachine4 472267497
noncomputable def c2071tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf4c3df0f7c3c00c3c3033c00c1
noncomputable def c2071tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf00fc0e3338332f3f43fdf0c8cf2
noncomputable def c2071t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c2071tl c2071tr
noncomputable def c2071S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2071t⟩
theorem c2071tl_closed : every (GhostNGram.checkLocal c2071M c2071S 1) c2071tl.values = true := by
  decide +kernel
theorem c2071tr_closed : every (GhostNGram.checkLocal c2071M c2071S 1) c2071tr.values = true := by
  decide +kernel
theorem c2071t_closed : every (GhostNGram.checkLocal c2071M c2071S 1) c2071t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c2071tl c2071tr (by decide +kernel) c2071tl_closed c2071tr_closed
noncomputable def c2071 : VerifiedNonhalting4 := ⟨c2071M,
  GhostNGram.check_neverHalts c2071M c2071S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2071t_closed)⟩
noncomputable def c2072M : Machine 4 := unpackMachine4 536267497
noncomputable def c2072tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f4c3df0f433df0f00c100c3c3033c003d
noncomputable def c2072tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c03303bc0e33383320ff4c32f0c8cf2
noncomputable def c2072t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c2072tl c2072tr
noncomputable def c2072S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2072t⟩
theorem c2072tl_closed : every (GhostNGram.checkLocal c2072M c2072S 1) c2072tl.values = true := by
  decide +kernel
theorem c2072tr_closed : every (GhostNGram.checkLocal c2072M c2072S 1) c2072tr.values = true := by
  decide +kernel
theorem c2072t_closed : every (GhostNGram.checkLocal c2072M c2072S 1) c2072t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c2072tl c2072tr (by decide +kernel) c2072tl_closed c2072tr_closed
noncomputable def c2072 : VerifiedNonhalting4 := ⟨c2072M,
  GhostNGram.check_neverHalts c2072M c2072S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2072t_closed)⟩
noncomputable def c2073M : Machine 4 := unpackMachine4 728267497
noncomputable def c2073tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf4c3df0f7c3c00c3c3033c00c1
noncomputable def c2073tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cfc0e3338332f3f43fdf0c8cf2
noncomputable def c2073t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c2073tl c2073tr
noncomputable def c2073S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2073t⟩
theorem c2073tl_closed : every (GhostNGram.checkLocal c2073M c2073S 1) c2073tl.values = true := by
  decide +kernel
theorem c2073tr_closed : every (GhostNGram.checkLocal c2073M c2073S 1) c2073tr.values = true := by
  decide +kernel
theorem c2073t_closed : every (GhostNGram.checkLocal c2073M c2073S 1) c2073t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c2073tl c2073tr (by decide +kernel) c2073tl_closed c2073tr_closed
noncomputable def c2073 : VerifiedNonhalting4 := ⟨c2073M,
  GhostNGram.check_neverHalts c2073M c2073S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2073t_closed)⟩
noncomputable def c2074M : Machine 4 := unpackMachine4 792267497
noncomputable def c2074tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf403d30f7c3df0f3c0100c3c3033c00c1
noncomputable def c2074tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0ccc0ef038ccef0c8332f3f43fd30c8cf2
noncomputable def c2074t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c2074tl c2074tr
noncomputable def c2074S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2074t⟩
theorem c2074tl_closed : every (GhostNGram.checkLocal c2074M c2074S 1) c2074tl.values = true := by
  decide +kernel
theorem c2074tr_closed : every (GhostNGram.checkLocal c2074M c2074S 1) c2074tr.values = true := by
  decide +kernel
theorem c2074t_closed : every (GhostNGram.checkLocal c2074M c2074S 1) c2074t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c2074tl c2074tr (by decide +kernel) c2074tl_closed c2074tr_closed
noncomputable def c2074 : VerifiedNonhalting4 := ⟨c2074M,
  GhostNGram.check_neverHalts c2074M c2074S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2074t_closed)⟩
noncomputable def c2075M : Machine 4 := unpackMachine4 856267497
noncomputable def c2075tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf4c3df0f7c3c00c3c3033c00c1
noncomputable def c2075tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cfc0e3338332f3f43fdf0c8cf2
noncomputable def c2075t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c2075tl c2075tr
noncomputable def c2075S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2075t⟩
theorem c2075tl_closed : every (GhostNGram.checkLocal c2075M c2075S 1) c2075tl.values = true := by
  decide +kernel
theorem c2075tr_closed : every (GhostNGram.checkLocal c2075M c2075S 1) c2075tr.values = true := by
  decide +kernel
theorem c2075t_closed : every (GhostNGram.checkLocal c2075M c2075S 1) c2075t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c2075tl c2075tr (by decide +kernel) c2075tl_closed c2075tr_closed
noncomputable def c2075 : VerifiedNonhalting4 := ⟨c2075M,
  GhostNGram.check_neverHalts c2075M c2075S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2075t_closed)⟩
noncomputable def c2076M : Machine 4 := unpackMachine4 920267497
noncomputable def c2076t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0cc33233c8cce030433d00c0cf0f0f03fd
noncomputable def c2076S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2076t⟩
theorem c2076t_closed : every (GhostNGram.checkLocal c2076M c2076S 1) c2076t.values = true := by
  decide +kernel
noncomputable def c2076 : VerifiedNonhalting4 := ⟨c2076M,
  GhostNGram.check_neverHalts c2076M c2076S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2076t_closed)⟩
noncomputable def c2077M : Machine 4 := unpackMachine4 1112267497
noncomputable def c2077tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf4c3df0f7c3c00c3c3033c00c1
noncomputable def c2077tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cfc0e3338332f3f43fdf0c8cf2
noncomputable def c2077t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c2077tl c2077tr
noncomputable def c2077S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2077t⟩
theorem c2077tl_closed : every (GhostNGram.checkLocal c2077M c2077S 1) c2077tl.values = true := by
  decide +kernel
theorem c2077tr_closed : every (GhostNGram.checkLocal c2077M c2077S 1) c2077tr.values = true := by
  decide +kernel
theorem c2077t_closed : every (GhostNGram.checkLocal c2077M c2077S 1) c2077t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c2077tl c2077tr (by decide +kernel) c2077tl_closed c2077tr_closed
noncomputable def c2077 : VerifiedNonhalting4 := ⟨c2077M,
  GhostNGram.check_neverHalts c2077M c2077S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2077t_closed)⟩
noncomputable def c2078M : Machine 4 := unpackMachine4 1176267497
noncomputable def c2078t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf33bc33f3c833233c8ccefcf433d3cf7c3c00c0cf003043fd
noncomputable def c2078S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2078t⟩
theorem c2078t_closed : every (GhostNGram.checkLocal c2078M c2078S 1) c2078t.values = true := by
  decide +kernel
noncomputable def c2078 : VerifiedNonhalting4 := ⟨c2078M,
  GhostNGram.check_neverHalts c2078M c2078S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2078t_closed)⟩
noncomputable def c2079M : Machine 4 := unpackMachine4 3870667277
noncomputable def c2079tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffd00c83fd03f70fdcff4c0c0304cf000c0c30f3c30c1
noncomputable def c2079tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x330f3c3f00ff33800f0c3f0f23038f320ccb33203c8cce
noncomputable def c2079t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c2079tl c2079tr
noncomputable def c2079S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2079t⟩
theorem c2079tl_closed : every (GhostNGram.checkLocal c2079M c2079S 1) c2079tl.values = true := by
  decide +kernel
theorem c2079tr_closed : every (GhostNGram.checkLocal c2079M c2079S 1) c2079tr.values = true := by
  decide +kernel
theorem c2079t_closed : every (GhostNGram.checkLocal c2079M c2079S 1) c2079t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c2079tl c2079tr (by decide +kernel) c2079tl_closed c2079tr_closed
noncomputable def c2079 : VerifiedNonhalting4 := ⟨c2079M,
  GhostNGram.check_neverHalts c2079M c2079S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2079t_closed)⟩
noncomputable def c2080M : Machine 4 := unpackMachine4 3870667457
noncomputable def c2080t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30f333800f03c80320cc8c0e03f7c010304cf000c0c3030f03fd
noncomputable def c2080S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2080t⟩
theorem c2080t_closed : every (GhostNGram.checkLocal c2080M c2080S 1) c2080t.values = true := by
  decide +kernel
noncomputable def c2080 : VerifiedNonhalting4 := ⟨c2080M,
  GhostNGram.check_neverHalts c2080M c2080S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2080t_closed)⟩
noncomputable def c2081M : Machine 4 := unpackMachine4 5278667217
noncomputable def c2081tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3040010304cf000c0c30f0c3cf0
noncomputable def c2081tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0c8ffd00c83fd03f70fd33f73fd
noncomputable def c2081tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c2081tll c2081tlr
noncomputable def c2081trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcccef338c0e0ccb3323ccbc0e
noncomputable def c2081trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c3c30fcc3f00f030f0c3003cc0f
noncomputable def c2081tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12291) c2081trl c2081trr
noncomputable def c2081t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c2081tl c2081tr
noncomputable def c2081S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2081t⟩
theorem c2081tll_closed : every (GhostNGram.checkLocal c2081M c2081S 1) c2081tll.values = true := by
  decide +kernel
theorem c2081tlr_closed : every (GhostNGram.checkLocal c2081M c2081S 1) c2081tlr.values = true := by
  decide +kernel
theorem c2081tl_closed : every (GhostNGram.checkLocal c2081M c2081S 1) c2081tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c2081tll c2081tlr (by decide +kernel) c2081tll_closed c2081tlr_closed
theorem c2081trl_closed : every (GhostNGram.checkLocal c2081M c2081S 1) c2081trl.values = true := by
  decide +kernel
theorem c2081trr_closed : every (GhostNGram.checkLocal c2081M c2081S 1) c2081trr.values = true := by
  decide +kernel
theorem c2081tr_closed : every (GhostNGram.checkLocal c2081M c2081S 1) c2081tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12291) c2081trl c2081trr (by decide +kernel) c2081trl_closed c2081trr_closed
theorem c2081t_closed : every (GhostNGram.checkLocal c2081M c2081S 1) c2081t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c2081tl c2081tr (by decide +kernel) c2081tl_closed c2081tr_closed
noncomputable def c2081 : VerifiedNonhalting4 := ⟨c2081M,
  GhostNGram.check_neverHalts c2081M c2081S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2081t_closed)⟩
noncomputable def c2082M : Machine 4 := unpackMachine4 5342667217
noncomputable def c2082t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30f030c00f333800e303800300c80fd0ff4cf000c0c300304332
noncomputable def c2082S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2082t⟩
theorem c2082t_closed : every (GhostNGram.checkLocal c2082M c2082S 1) c2082t.values = true := by
  decide +kernel
noncomputable def c2082 : VerifiedNonhalting4 := ⟨c2082M,
  GhostNGram.check_neverHalts c2082M c2082S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2082t_closed)⟩
noncomputable def c2083M : Machine 4 := unpackMachine4 5918667217
noncomputable def c2083tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f40c1c304c3df3c0c0100c3c3033c3c01
noncomputable def c2083tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f320ccb3323ccbffd0ff73fd3ff7c32
noncomputable def c2083tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c2083tll c2083tlr
noncomputable def c2083trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3300cf03330ccccec038c0ef03bcce
noncomputable def c2083trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f0f0c3f30f3c3cc0fc3cc00fc03fc0f
noncomputable def c2083tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 243) c2083trl c2083trr
noncomputable def c2083t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 14) c2083tl c2083tr
noncomputable def c2083S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2083t⟩
theorem c2083tll_closed : every (GhostNGram.checkLocal c2083M c2083S 1) c2083tll.values = true := by
  decide +kernel
theorem c2083tlr_closed : every (GhostNGram.checkLocal c2083M c2083S 1) c2083tlr.values = true := by
  decide +kernel
theorem c2083tl_closed : every (GhostNGram.checkLocal c2083M c2083S 1) c2083tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c2083tll c2083tlr (by decide +kernel) c2083tll_closed c2083tlr_closed
theorem c2083trl_closed : every (GhostNGram.checkLocal c2083M c2083S 1) c2083trl.values = true := by
  decide +kernel
theorem c2083trr_closed : every (GhostNGram.checkLocal c2083M c2083S 1) c2083trr.values = true := by
  decide +kernel
theorem c2083tr_closed : every (GhostNGram.checkLocal c2083M c2083S 1) c2083tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 243) c2083trl c2083trr (by decide +kernel) c2083trl_closed c2083trr_closed
theorem c2083t_closed : every (GhostNGram.checkLocal c2083M c2083S 1) c2083t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 14) c2083tl c2083tr (by decide +kernel) c2083tl_closed c2083tr_closed
noncomputable def c2083 : VerifiedNonhalting4 := ⟨c2083M,
  GhostNGram.check_neverHalts c2083M c2083S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2083t_closed)⟩
noncomputable def c2084M : Machine 4 := unpackMachine4 5982667217
noncomputable def c2084tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xccc8f3230cb3fd3ff433233f40c1c304cf000c3c30f3c03fd
noncomputable def c2084tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x330f3c3cc0f003f00f0c3f03303cfccef038cce00cf0f3
noncomputable def c2084t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c2084tl c2084tr
noncomputable def c2084S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2084t⟩
theorem c2084tl_closed : every (GhostNGram.checkLocal c2084M c2084S 1) c2084tl.values = true := by
  decide +kernel
theorem c2084tr_closed : every (GhostNGram.checkLocal c2084M c2084S 1) c2084tr.values = true := by
  decide +kernel
theorem c2084t_closed : every (GhostNGram.checkLocal c2084M c2084S 1) c2084t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c2084tl c2084tr (by decide +kernel) c2084tl_closed c2084tr_closed
noncomputable def c2084 : VerifiedNonhalting4 := ⟨c2084M,
  GhostNGram.check_neverHalts c2084M c2084S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2084t_closed)⟩
noncomputable def c2085M : Machine 4 := unpackMachine4 11742667217
noncomputable def c2085t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30f000c00f3c383323038cce0ff40c103f4f3000c0c3033c0032
noncomputable def c2085S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c2085t⟩
theorem c2085t_closed : every (GhostNGram.checkLocal c2085M c2085S 1) c2085t.values = true := by
  decide +kernel
noncomputable def c2085 : VerifiedNonhalting4 := ⟨c2085M,
  GhostNGram.check_neverHalts c2085M c2085S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2085t_closed)⟩
noncomputable def c2086M : Machine 4 := unpackMachine4 12382667217
noncomputable def c2086tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30c8cfd0ff4ffd33c3cf000c3c30fcc00c1
noncomputable def c2086tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c3c00f303c30f333bcce3ccbc0efc38033
noncomputable def c2086t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c2086tl c2086tr
noncomputable def c2086S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2086t⟩
theorem c2086tl_closed : every (GhostNGram.checkLocal c2086M c2086S 1) c2086tl.values = true := by
  decide +kernel
theorem c2086tr_closed : every (GhostNGram.checkLocal c2086M c2086S 1) c2086tr.values = true := by
  decide +kernel
theorem c2086t_closed : every (GhostNGram.checkLocal c2086M c2086S 1) c2086t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c2086tl c2086tr (by decide +kernel) c2086tl_closed c2086tr_closed
noncomputable def c2086 : VerifiedNonhalting4 := ⟨c2086M,
  GhostNGram.check_neverHalts c2086M c2086S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2086t_closed)⟩
noncomputable def c2087M : Machine 4 := unpackMachine4 15582667217
noncomputable def c2087tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff40c133040fd33c0c0100c0c303cc0f01
noncomputable def c2087tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f333800300fc30e0cc800e3038f0e
noncomputable def c2087t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c2087tl c2087tr
noncomputable def c2087S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c2087t⟩
theorem c2087tl_closed : every (GhostNGram.checkLocal c2087M c2087S 1) c2087tl.values = true := by
  decide +kernel
theorem c2087tr_closed : every (GhostNGram.checkLocal c2087M c2087S 1) c2087tr.values = true := by
  decide +kernel
theorem c2087t_closed : every (GhostNGram.checkLocal c2087M c2087S 1) c2087t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c2087tl c2087tr (by decide +kernel) c2087tl_closed c2087tr_closed
noncomputable def c2087 : VerifiedNonhalting4 := ⟨c2087M,
  GhostNGram.check_neverHalts c2087M c2087S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2087t_closed)⟩
noncomputable def c2088M : Machine 4 := unpackMachine4 15646667217
noncomputable def c2088t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcfc0c300fc0030c38cce0c0c33233043fd3c0403033c0c01030400e
noncomputable def c2088S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c2088t⟩
theorem c2088t_closed : every (GhostNGram.checkLocal c2088M c2088S 1) c2088t.values = true := by
  decide +kernel
noncomputable def c2088 : VerifiedNonhalting4 := ⟨c2088M,
  GhostNGram.check_neverHalts c2088M c2088S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2088t_closed)⟩
noncomputable def c2089M : Machine 4 := unpackMachine4 16222667217
noncomputable def c2089tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xffd33f43fd3307f010307cc1f007cf03007f3000c3c3033c0f01
noncomputable def c2089tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf3f30fc33f00ccccef33803f3c3bc0e0c3800e0cc8f32303bf0e
noncomputable def c2089t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c2089tl c2089tr
noncomputable def c2089S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2089t⟩
theorem c2089tl_closed : every (GhostNGram.checkLocal c2089M c2089S 1) c2089tl.values = true := by
  decide +kernel
theorem c2089tr_closed : every (GhostNGram.checkLocal c2089M c2089S 1) c2089tr.values = true := by
  decide +kernel
theorem c2089t_closed : every (GhostNGram.checkLocal c2089M c2089S 1) c2089t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c2089tl c2089tr (by decide +kernel) c2089tl_closed c2089tr_closed
noncomputable def c2089 : VerifiedNonhalting4 := ⟨c2089M,
  GhostNGram.check_neverHalts c2089M c2089S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2089t_closed)⟩
noncomputable def c2090M : Machine 4 := unpackMachine4 16286667217
noncomputable def c2090tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x303bc0e0ccbcc10ff400e0304f01fc04c0100c0cf0f004cc1
noncomputable def c2090tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcfff3f30ffcf300ffc3f3cccc33f0cccce3c3bf0e00cff33
noncomputable def c2090t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 782) c2090tl c2090tr
noncomputable def c2090S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c2090t⟩
theorem c2090tl_closed : every (GhostNGram.checkLocal c2090M c2090S 1) c2090tl.values = true := by
  decide +kernel
theorem c2090tr_closed : every (GhostNGram.checkLocal c2090M c2090S 1) c2090tr.values = true := by
  decide +kernel
theorem c2090t_closed : every (GhostNGram.checkLocal c2090M c2090S 1) c2090t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 782) c2090tl c2090tr (by decide +kernel) c2090tl_closed c2090tr_closed
noncomputable def c2090 : VerifiedNonhalting4 := ⟨c2090M,
  GhostNGram.check_neverHalts c2090M c2090S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2090t_closed)⟩
noncomputable def c2091M : Machine 4 := unpackMachine4 16670667237
noncomputable def c2091tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x304f00cfc030f0f0000c3c0300c3c3f0f0
noncomputable def c2091tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3ccc803320ccc8f3fdfc30403fd0cff7f3fd
noncomputable def c2091tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61633) c2091tll c2091tlr
noncomputable def c2091trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c33bf30e0c338330e0c3c8f0f2fc3c8f30e
noncomputable def c2091trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfccfc333f3ccfffc3f030fc3c3f3f0fc033f
noncomputable def c2091tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258254) c2091trl c2091trr
noncomputable def c2091t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258866) c2091tl c2091tr
noncomputable def c2091S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xfcf0c0), c2091t⟩
theorem c2091tll_closed : every (GhostNGram.checkLocal c2091M c2091S 2) c2091tll.values = true := by
  decide +kernel
theorem c2091tlr_closed : every (GhostNGram.checkLocal c2091M c2091S 2) c2091tlr.values = true := by
  decide +kernel
theorem c2091tl_closed : every (GhostNGram.checkLocal c2091M c2091S 2) c2091tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61633) c2091tll c2091tlr (by decide +kernel) c2091tll_closed c2091tlr_closed
theorem c2091trl_closed : every (GhostNGram.checkLocal c2091M c2091S 2) c2091trl.values = true := by
  decide +kernel
theorem c2091trr_closed : every (GhostNGram.checkLocal c2091M c2091S 2) c2091trr.values = true := by
  decide +kernel
theorem c2091tr_closed : every (GhostNGram.checkLocal c2091M c2091S 2) c2091tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258254) c2091trl c2091trr (by decide +kernel) c2091trl_closed c2091trr_closed
theorem c2091t_closed : every (GhostNGram.checkLocal c2091M c2091S 2) c2091t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258866) c2091tl c2091tr (by decide +kernel) c2091tl_closed c2091tr_closed
noncomputable def c2091 : VerifiedNonhalting4 := ⟨c2091M,
  GhostNGram.check_neverHalts c2091M c2091S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2091t_closed)⟩
noncomputable def c2092M : Machine 4 := unpackMachine4 16670667277
noncomputable def c2092tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfdf0300c1c304cf000c0c30f0c3cf0
noncomputable def c2092tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30cbffdc0cb3fd33f7cfd0ff4ffd
noncomputable def c2092tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c2092tll c2092tlr
noncomputable def c2092trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccef3c8c0ef03bf320ccb3323cc8cf2
noncomputable def c2092trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcff33f3cffc3f00ff03f30fc33f
noncomputable def c2092tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15566) c2092trl c2092trr
noncomputable def c2092t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c2092tl c2092tr
noncomputable def c2092S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2092t⟩
theorem c2092tll_closed : every (GhostNGram.checkLocal c2092M c2092S 1) c2092tll.values = true := by
  decide +kernel
theorem c2092tlr_closed : every (GhostNGram.checkLocal c2092M c2092S 1) c2092tlr.values = true := by
  decide +kernel
theorem c2092tl_closed : every (GhostNGram.checkLocal c2092M c2092S 1) c2092tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c2092tll c2092tlr (by decide +kernel) c2092tll_closed c2092tlr_closed
theorem c2092trl_closed : every (GhostNGram.checkLocal c2092M c2092S 1) c2092trl.values = true := by
  decide +kernel
theorem c2092trr_closed : every (GhostNGram.checkLocal c2092M c2092S 1) c2092trr.values = true := by
  decide +kernel
theorem c2092tr_closed : every (GhostNGram.checkLocal c2092M c2092S 1) c2092tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15566) c2092trl c2092trr (by decide +kernel) c2092trl_closed c2092trr_closed
theorem c2092t_closed : every (GhostNGram.checkLocal c2092M c2092S 1) c2092t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c2092tl c2092tr (by decide +kernel) c2092tl_closed c2092tr_closed
noncomputable def c2092 : VerifiedNonhalting4 := ⟨c2092M,
  GhostNGram.check_neverHalts c2092M c2092S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2092t_closed)⟩
noncomputable def c2093M : Machine 4 := unpackMachine4 16670667337
noncomputable def c2093t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcce0cfc3fd0cc8cf23033c0c00c0cf000300c1
noncomputable def c2093S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2093t⟩
theorem c2093t_closed : every (GhostNGram.checkLocal c2093M c2093S 1) c2093t.values = true := by
  decide +kernel
noncomputable def c2093 : VerifiedNonhalting4 := ⟨c2093M,
  GhostNGram.check_neverHalts c2093M c2093S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2093t_closed)⟩
noncomputable def c2094M : Machine 4 := unpackMachine4 16670667377
noncomputable def c2094tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3233f7cfd0ff7c0c00c3c3033c00c1
noncomputable def c2094tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f00fcc3ff0ffc0e0cc8cf23038cce
noncomputable def c2094t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c2094tl c2094tr
noncomputable def c2094S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2094t⟩
theorem c2094tl_closed : every (GhostNGram.checkLocal c2094M c2094S 1) c2094tl.values = true := by
  decide +kernel
theorem c2094tr_closed : every (GhostNGram.checkLocal c2094M c2094S 1) c2094tr.values = true := by
  decide +kernel
theorem c2094t_closed : every (GhostNGram.checkLocal c2094M c2094S 1) c2094t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c2094tl c2094tr (by decide +kernel) c2094tl_closed c2094tr_closed
noncomputable def c2094 : VerifiedNonhalting4 := ⟨c2094M,
  GhostNGram.check_neverHalts c2094M c2094S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2094t_closed)⟩
noncomputable def c2095M : Machine 4 := unpackMachine4 16670667457
noncomputable def c2095tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30c8cfdf3f43fdf0f3c0100c3c3033c00c1
noncomputable def c2095tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f00fcc3ff0ffc0e0cc8cf23038cce
noncomputable def c2095t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c2095tl c2095tr
noncomputable def c2095S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2095t⟩
theorem c2095tl_closed : every (GhostNGram.checkLocal c2095M c2095S 1) c2095tl.values = true := by
  decide +kernel
theorem c2095tr_closed : every (GhostNGram.checkLocal c2095M c2095S 1) c2095tr.values = true := by
  decide +kernel
theorem c2095t_closed : every (GhostNGram.checkLocal c2095M c2095S 1) c2095t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c2095tl c2095tr (by decide +kernel) c2095tl_closed c2095tr_closed
noncomputable def c2095 : VerifiedNonhalting4 := ⟨c2095M,
  GhostNGram.check_neverHalts c2095M c2095S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2095t_closed)⟩
noncomputable def c2096M : Machine 4 := unpackMachine4 16670667537
noncomputable def c2096tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xffc33f3cfc0ff0ff000c0cf00fc3c3c
noncomputable def c2096tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f3fc8cce3f3833203043c10ff4cf2
noncomputable def c2096t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c2096tl c2096tr
noncomputable def c2096S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2096t⟩
theorem c2096tl_closed : every (GhostNGram.checkLocal c2096M c2096S 1) c2096tl.values = true := by
  decide +kernel
theorem c2096tr_closed : every (GhostNGram.checkLocal c2096M c2096S 1) c2096tr.values = true := by
  decide +kernel
theorem c2096t_closed : every (GhostNGram.checkLocal c2096M c2096S 1) c2096t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c2096tl c2096tr (by decide +kernel) c2096tl_closed c2096tr_closed
noncomputable def c2096 : VerifiedNonhalting4 := ⟨c2096M,
  GhostNGram.check_neverHalts c2096M c2096S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2096t_closed)⟩
noncomputable def c2097M : Machine 4 := unpackMachine4 16670667577
noncomputable def c2097t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f0cc8cf233380c100c0cf0f0f03fd
noncomputable def c2097S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2097t⟩
theorem c2097t_closed : every (GhostNGram.checkLocal c2097M c2097S 1) c2097t.values = true := by
  decide +kernel
noncomputable def c2097 : VerifiedNonhalting4 := ⟨c2097M,
  GhostNGram.check_neverHalts c2097M c2097S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2097t_closed)⟩
noncomputable def c2098M : Machine 4 := unpackMachine4 18078667217
noncomputable def c2098tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0cbffd30cb3fdf3f43fd3ff703d03070c1f3c0030f0c0cf0c004cfd
noncomputable def c2098tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f3fccfcf3ff0ffcc330fc33ff00cccef33bf32ccc8f32f038cc3
noncomputable def c2098t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c2098tl c2098tr
noncomputable def c2098S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2098t⟩
theorem c2098tl_closed : every (GhostNGram.checkLocal c2098M c2098S 1) c2098tl.values = true := by
  decide +kernel
theorem c2098tr_closed : every (GhostNGram.checkLocal c2098M c2098S 1) c2098tr.values = true := by
  decide +kernel
theorem c2098t_closed : every (GhostNGram.checkLocal c2098M c2098S 1) c2098t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c2098tl c2098tr (by decide +kernel) c2098tl_closed c2098tr_closed
noncomputable def c2098 : VerifiedNonhalting4 := ⟨c2098M,
  GhostNGram.check_neverHalts c2098M c2098S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2098t_closed)⟩
noncomputable def c2099M : Machine 4 := unpackMachine4 18142667217
noncomputable def c2099tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3332c0c83323ff43fdcff7ffd03f40c1c304cf000c0c30f3c30fd
noncomputable def c2099tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f3fccfcf3fc0ffcc300fc33ff00fcce300cc0efccb00e3338cc3
noncomputable def c2099t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c2099tl c2099tr
noncomputable def c2099S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2099t⟩
theorem c2099tl_closed : every (GhostNGram.checkLocal c2099M c2099S 1) c2099tl.values = true := by
  decide +kernel
theorem c2099tr_closed : every (GhostNGram.checkLocal c2099M c2099S 1) c2099tr.values = true := by
  decide +kernel
theorem c2099t_closed : every (GhostNGram.checkLocal c2099M c2099S 1) c2099t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c2099tl c2099tr (by decide +kernel) c2099tl_closed c2099tr_closed
noncomputable def c2099 : VerifiedNonhalting4 := ⟨c2099M,
  GhostNGram.check_neverHalts c2099M c2099S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2099t_closed)⟩
noncomputable def c2100M : Machine 4 := unpackMachine4 18718667217
noncomputable def c2100tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0c8cfdf3f43fdf0040c100c3c3033c3c3d
noncomputable def c2100tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfc03f30ffc3f30cfc33303bc0e3338cf3
noncomputable def c2100t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c2100tl c2100tr
noncomputable def c2100S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2100t⟩
theorem c2100tl_closed : every (GhostNGram.checkLocal c2100M c2100S 1) c2100tl.values = true := by
  decide +kernel
theorem c2100tr_closed : every (GhostNGram.checkLocal c2100M c2100S 1) c2100tr.values = true := by
  decide +kernel
theorem c2100t_closed : every (GhostNGram.checkLocal c2100M c2100S 1) c2100t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c2100tl c2100tr (by decide +kernel) c2100tl_closed c2100tr_closed
noncomputable def c2100 : VerifiedNonhalting4 := ⟨c2100M,
  GhostNGram.check_neverHalts c2100M c2100S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2100t_closed)⟩
noncomputable def c2101M : Machine 4 := unpackMachine4 18782667217
noncomputable def c2101t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcfcc3ff0ffc33f038cce33cfc32f3f43fd0304030f0c0cf033f4332
noncomputable def c2101S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2101t⟩
theorem c2101t_closed : every (GhostNGram.checkLocal c2101M c2101S 1) c2101t.values = true := by
  decide +kernel
noncomputable def c2101 : VerifiedNonhalting4 := ⟨c2101M,
  GhostNGram.check_neverHalts c2101M c2101S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2101t_closed)⟩
noncomputable def c2102M : Machine 4 := unpackMachine4 23070667277
noncomputable def c2102tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xff4c03200304c0fdf03f4f00cfc03030f0000c33030cc030330c
noncomputable def c2102tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf00fc033fcc03830ce300fcf0f2fc3c830f200cc8c0f2cc3c80cf2
noncomputable def c2102t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245810) c2102tl c2102tr
noncomputable def c2102S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 7 3 2 0x3f3f30fc300), c2102t⟩
theorem c2102tl_closed : every (GhostNGram.checkLocal c2102M c2102S 2) c2102tl.values = true := by
  decide +kernel
theorem c2102tr_closed : every (GhostNGram.checkLocal c2102M c2102S 2) c2102tr.values = true := by
  decide +kernel
theorem c2102t_closed : every (GhostNGram.checkLocal c2102M c2102S 2) c2102t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245810) c2102tl c2102tr (by decide +kernel) c2102tl_closed c2102tr_closed
noncomputable def c2102 : VerifiedNonhalting4 := ⟨c2102M,
  GhostNGram.check_neverHalts c2102M c2102S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2102t_closed)⟩
noncomputable def c2103M : Machine 4 := unpackMachine4 23070667457
noncomputable def c2103t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcfccce00fcc0e0cc80f23c3bcc1fc040c13cf003033c0c3cf0043fd
noncomputable def c2103S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2103t⟩
theorem c2103t_closed : every (GhostNGram.checkLocal c2103M c2103S 1) c2103t.values = true := by
  decide +kernel
noncomputable def c2103 : VerifiedNonhalting4 := ⟨c2103M,
  GhostNGram.check_neverHalts c2103M c2103S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2103t_closed)⟩
noncomputable def c2104M : Machine 4 := unpackMachine4 23070667477
noncomputable def c2104tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x3e6ecab3352f9bb2accd43e6ea8b3352f9baa2ccd4000ecab33500038003790be6e002b312f9b800018000000000602e9380001803e6e0001230003806acc4
noncomputable def c2104tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xf9b8151626be6e05458980005595382ba66000143af99800050ecdd20000e080000064382cdd2000e674000006f99dcdf2000e7740000d51382
noncomputable def c2104tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 12801) c2104tll c2104tlr
noncomputable def c2104trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x3c5956663e6f1655998009800353e3e6e054599af9b8151666cdf31656ec807cd595bb201f2000eeab37c8151bb201f31656ecb37cd595bb2
noncomputable def c2104trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x7cb2acadfcdf2cab2b7c000006a8cf01f2a8b2b7f37caa2cadf0000cab2a7f374800a8cf000f5655998f9bd595666be6f565599b37c800a8cf
noncomputable def c2104tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3271630083686) c2104trl c2104trr
noncomputable def c2104t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3538113530794) c2104tl c2104tr
noncomputable def c2104S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x55958b2a05459562a2c00d400280018000), (unpackWindows 7 3 5 0x19be407cdf373e6f9ba40038000), c2104t⟩
theorem c2104tll_closed : every (GhostNGram.checkLocal c2104M c2104S 2) c2104tll.values = true := by
  decide +kernel
theorem c2104tlr_closed : every (GhostNGram.checkLocal c2104M c2104S 2) c2104tlr.values = true := by
  decide +kernel
theorem c2104tl_closed : every (GhostNGram.checkLocal c2104M c2104S 2) c2104tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 12801) c2104tll c2104tlr (by decide +kernel) c2104tll_closed c2104tlr_closed
theorem c2104trl_closed : every (GhostNGram.checkLocal c2104M c2104S 2) c2104trl.values = true := by
  decide +kernel
theorem c2104trr_closed : every (GhostNGram.checkLocal c2104M c2104S 2) c2104trr.values = true := by
  decide +kernel
theorem c2104tr_closed : every (GhostNGram.checkLocal c2104M c2104S 2) c2104tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3271630083686) c2104trl c2104trr (by decide +kernel) c2104trl_closed c2104trr_closed
theorem c2104t_closed : every (GhostNGram.checkLocal c2104M c2104S 2) c2104t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3538113530794) c2104tl c2104tr (by decide +kernel) c2104tl_closed c2104tr_closed
noncomputable def c2104 : VerifiedNonhalting4 := ⟨c2104M,
  GhostNGram.check_neverHalts c2104M c2104S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2104t_closed)⟩
noncomputable def c2105M : Machine 4 := unpackMachine4 24542667217
noncomputable def c2105tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33203f43fd00c8cf000c0c303cc00c1
noncomputable def c2105tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfc0c300fccce303830e3c38003
noncomputable def c2105t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 14) c2105tl c2105tr
noncomputable def c2105S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c2105t⟩
theorem c2105tl_closed : every (GhostNGram.checkLocal c2105M c2105S 1) c2105tl.values = true := by
  decide +kernel
theorem c2105tr_closed : every (GhostNGram.checkLocal c2105M c2105S 1) c2105tr.values = true := by
  decide +kernel
theorem c2105t_closed : every (GhostNGram.checkLocal c2105M c2105S 1) c2105t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 14) c2105tl c2105tr (by decide +kernel) c2105tl_closed c2105tr_closed
noncomputable def c2105 : VerifiedNonhalting4 := ⟨c2105M,
  GhostNGram.check_neverHalts c2105M c2105S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2105t_closed)⟩
noncomputable def c2106M : Machine 4 := unpackMachine4 101067297
noncomputable def c2106tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcff70c10ff7c0c00c0cf0f3c00c1
noncomputable def c2106tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc00ccfef3f8f32fff4332cccbf32
noncomputable def c2106t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c2106tl c2106tr
noncomputable def c2106S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2106t⟩
theorem c2106tl_closed : every (GhostNGram.checkLocal c2106M c2106S 1) c2106tl.values = true := by
  decide +kernel
theorem c2106tr_closed : every (GhostNGram.checkLocal c2106M c2106S 1) c2106tr.values = true := by
  decide +kernel
theorem c2106t_closed : every (GhostNGram.checkLocal c2106M c2106S 1) c2106t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c2106tl c2106tr (by decide +kernel) c2106tl_closed c2106tr_closed
noncomputable def c2106 : VerifiedNonhalting4 := ⟨c2106M,
  GhostNGram.check_neverHalts c2106M c2106S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2106t_closed)⟩
noncomputable def c2107M : Machine 4 := unpackMachine4 165067297
noncomputable def c2107tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3f43fdc3f70c103f4cfd0007cf0f033c3000c0c3033c00c1
noncomputable def c2107tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cfec00fc3efcc8c3e33f8332ccc80323ff7ffdc0c8f32
noncomputable def c2107t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c2107tl c2107tr
noncomputable def c2107S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2107t⟩
theorem c2107tl_closed : every (GhostNGram.checkLocal c2107M c2107S 1) c2107tl.values = true := by
  decide +kernel
theorem c2107tr_closed : every (GhostNGram.checkLocal c2107M c2107S 1) c2107tr.values = true := by
  decide +kernel
theorem c2107t_closed : every (GhostNGram.checkLocal c2107M c2107S 1) c2107t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c2107tl c2107tr (by decide +kernel) c2107tl_closed c2107tr_closed
noncomputable def c2107 : VerifiedNonhalting4 := ⟨c2107M,
  GhostNGram.check_neverHalts c2107M c2107S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2107t_closed)⟩
noncomputable def c2108M : Machine 4 := unpackMachine4 229067297
noncomputable def c2108tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cfd0ff70fdc3040fd33f7cf0f033c3000c0c3033c00c1
noncomputable def c2108tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3fb00330fbc3e33fb3323cc80323ff7ffd0ccbf32
noncomputable def c2108t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c2108tl c2108tr
noncomputable def c2108S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2108t⟩
theorem c2108tl_closed : every (GhostNGram.checkLocal c2108M c2108S 1) c2108tl.values = true := by
  decide +kernel
theorem c2108tr_closed : every (GhostNGram.checkLocal c2108M c2108S 1) c2108tr.values = true := by
  decide +kernel
theorem c2108t_closed : every (GhostNGram.checkLocal c2108M c2108S 1) c2108t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c2108tl c2108tr (by decide +kernel) c2108tl_closed c2108tr_closed
noncomputable def c2108 : VerifiedNonhalting4 := ⟨c2108M,
  GhostNGram.check_neverHalts c2108M c2108S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2108t_closed)⟩
noncomputable def c2109M : Machine 4 := unpackMachine4 293067297
noncomputable def c2109tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xffdc3043fdcff7c0c00c0cf0f3c00c1
noncomputable def c2109tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc00fcfe000ff320ccb3323cc8cfe
noncomputable def c2109t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c2109tl c2109tr
noncomputable def c2109S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2109t⟩
theorem c2109tl_closed : every (GhostNGram.checkLocal c2109M c2109S 1) c2109tl.values = true := by
  decide +kernel
theorem c2109tr_closed : every (GhostNGram.checkLocal c2109M c2109S 1) c2109tr.values = true := by
  decide +kernel
theorem c2109t_closed : every (GhostNGram.checkLocal c2109M c2109S 1) c2109t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c2109tl c2109tr (by decide +kernel) c2109tl_closed c2109tr_closed
noncomputable def c2109 : VerifiedNonhalting4 := ⟨c2109M,
  GhostNGram.check_neverHalts c2109M c2109S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2109t_closed)⟩
noncomputable def c2110M : Machine 4 := unpackMachine4 421067297
noncomputable def c2110t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3003f0f8cfe0ccbcfd0ff4c3e03f7c0c0307c3000c0c3033c0cfd
noncomputable def c2110S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2110t⟩
theorem c2110t_closed : every (GhostNGram.checkLocal c2110M c2110S 1) c2110t.values = true := by
  decide +kernel
noncomputable def c2110 : VerifiedNonhalting4 := ⟨c2110M,
  GhostNGram.check_neverHalts c2110M c2110S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2110t_closed)⟩
noncomputable def c2111M : Machine 4 := unpackMachine4 485067297
noncomputable def c2111tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfd3007c010304cf000c0c30f0c3c0c
noncomputable def c2111tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc00fc3e33f803ef3f43fd0cc8c3e
noncomputable def c2111t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c2111tl c2111tr
noncomputable def c2111S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2111t⟩
theorem c2111tl_closed : every (GhostNGram.checkLocal c2111M c2111S 1) c2111tl.values = true := by
  decide +kernel
theorem c2111tr_closed : every (GhostNGram.checkLocal c2111M c2111S 1) c2111tr.values = true := by
  decide +kernel
theorem c2111t_closed : every (GhostNGram.checkLocal c2111M c2111S 1) c2111t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c2111tl c2111tr (by decide +kernel) c2111tl_closed c2111tr_closed
noncomputable def c2111 : VerifiedNonhalting4 := ⟨c2111M,
  GhostNGram.check_neverHalts c2111M c2111S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2111t_closed)⟩
noncomputable def c2112M : Machine 4 := unpackMachine4 549067297
noncomputable def c2112t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33fb0030cc8c32f0cbc3ef3f40c133f4cf000c3c30f0303fd
noncomputable def c2112S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2112t⟩
theorem c2112t_closed : every (GhostNGram.checkLocal c2112M c2112S 1) c2112t.values = true := by
  decide +kernel
noncomputable def c2112 : VerifiedNonhalting4 := ⟨c2112M,
  GhostNGram.check_neverHalts c2112M c2112S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2112t_closed)⟩
noncomputable def c2113M : Machine 4 := unpackMachine4 741067297
noncomputable def c2113tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33f7cfdc3040fdc3f7cf0f033c3000c0c3033c00c1
noncomputable def c2113tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3fb03330fbc3e33fb3323ccbffdcff4ffd0ccbf32
noncomputable def c2113t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c2113tl c2113tr
noncomputable def c2113S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2113t⟩
theorem c2113tl_closed : every (GhostNGram.checkLocal c2113M c2113S 1) c2113tl.values = true := by
  decide +kernel
theorem c2113tr_closed : every (GhostNGram.checkLocal c2113M c2113S 1) c2113tr.values = true := by
  decide +kernel
theorem c2113t_closed : every (GhostNGram.checkLocal c2113M c2113S 1) c2113t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c2113tl c2113tr (by decide +kernel) c2113tl_closed c2113tr_closed
noncomputable def c2113 : VerifiedNonhalting4 := ⟨c2113M,
  GhostNGram.check_neverHalts c2113M c2113S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2113t_closed)⟩
noncomputable def c2114M : Machine 4 := unpackMachine4 805067297
noncomputable def c2114tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3f43fdc3f70c103f4cfd3007cf0f033c3000c0c3033c00c1
noncomputable def c2114tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cfec0cfc3ec0f8c3e33f8f32fcc83323ff7ffdccc803e
noncomputable def c2114t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c2114tl c2114tr
noncomputable def c2114S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2114t⟩
theorem c2114tl_closed : every (GhostNGram.checkLocal c2114M c2114S 1) c2114tl.values = true := by
  decide +kernel
theorem c2114tr_closed : every (GhostNGram.checkLocal c2114M c2114S 1) c2114tr.values = true := by
  decide +kernel
theorem c2114t_closed : every (GhostNGram.checkLocal c2114M c2114S 1) c2114t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c2114tl c2114tr (by decide +kernel) c2114tl_closed c2114tr_closed
noncomputable def c2114 : VerifiedNonhalting4 := ⟨c2114M,
  GhostNGram.check_neverHalts c2114M c2114S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2114t_closed)⟩
noncomputable def c2115M : Machine 4 := unpackMachine4 869067297
noncomputable def c2115tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fdcff70c133f7cfdf3c3c0c00c3c3033c00c1
noncomputable def c2115tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0cfc3e33fbcfeccc8f32fff4c320ccbf32
noncomputable def c2115t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c2115tl c2115tr
noncomputable def c2115S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2115t⟩
theorem c2115tl_closed : every (GhostNGram.checkLocal c2115M c2115S 1) c2115tl.values = true := by
  decide +kernel
theorem c2115tr_closed : every (GhostNGram.checkLocal c2115M c2115S 1) c2115tr.values = true := by
  decide +kernel
theorem c2115t_closed : every (GhostNGram.checkLocal c2115M c2115S 1) c2115t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c2115tl c2115tr (by decide +kernel) c2115tl_closed c2115tr_closed
noncomputable def c2115 : VerifiedNonhalting4 := ⟨c2115M,
  GhostNGram.check_neverHalts c2115M c2115S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2115t_closed)⟩
noncomputable def c2116M : Machine 4 := unpackMachine4 933067297
noncomputable def c2116tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xffdc3043fdcff7c0c00c0cf0f3c00c1
noncomputable def c2116tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c33f3fb03330cff320ccb3323cc8cfe
noncomputable def c2116t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c2116tl c2116tr
noncomputable def c2116S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2116t⟩
theorem c2116tl_closed : every (GhostNGram.checkLocal c2116M c2116S 1) c2116tl.values = true := by
  decide +kernel
theorem c2116tr_closed : every (GhostNGram.checkLocal c2116M c2116S 1) c2116tr.values = true := by
  decide +kernel
theorem c2116t_closed : every (GhostNGram.checkLocal c2116M c2116S 1) c2116t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c2116tl c2116tr (by decide +kernel) c2116tl_closed c2116tr_closed
noncomputable def c2116 : VerifiedNonhalting4 := ⟨c2116M,
  GhostNGram.check_neverHalts c2116M c2116S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2116t_closed)⟩
noncomputable def c2117M : Machine 4 := unpackMachine4 1061067297
noncomputable def c2117t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3fb033fff433233f80c10ff7cf000c0cf0f030ffd
noncomputable def c2117S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2117t⟩
theorem c2117t_closed : every (GhostNGram.checkLocal c2117M c2117S 1) c2117t.values = true := by
  decide +kernel
noncomputable def c2117 : VerifiedNonhalting4 := ⟨c2117M,
  GhostNGram.check_neverHalts c2117M c2117S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2117t_closed)⟩
noncomputable def c2118M : Machine 4 := unpackMachine4 1125067297
noncomputable def c2118tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff4cc1f307c0c00c0cf0f3c00c1
noncomputable def c2118tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0cccfef3f8f3efff43320cfbf3e
noncomputable def c2118t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c2118tl c2118tr
noncomputable def c2118S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2118t⟩
theorem c2118tl_closed : every (GhostNGram.checkLocal c2118M c2118S 1) c2118tl.values = true := by
  decide +kernel
theorem c2118tr_closed : every (GhostNGram.checkLocal c2118M c2118S 1) c2118tr.values = true := by
  decide +kernel
theorem c2118t_closed : every (GhostNGram.checkLocal c2118M c2118S 1) c2118t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c2118tl c2118tr (by decide +kernel) c2118tl_closed c2118tr_closed
noncomputable def c2118 : VerifiedNonhalting4 := ⟨c2118M,
  GhostNGram.check_neverHalts c2118M c2118S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2118t_closed)⟩
noncomputable def c2119M : Machine 4 := unpackMachine4 1189067297
noncomputable def c2119t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0cccf2f3c8cfe03043fd00c0cf0f030332
noncomputable def c2119S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2119t⟩
theorem c2119t_closed : every (GhostNGram.checkLocal c2119M c2119S 1) c2119t.values = true := by
  decide +kernel
noncomputable def c2119 : VerifiedNonhalting4 := ⟨c2119M,
  GhostNGram.check_neverHalts c2119M c2119S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2119t_closed)⟩
noncomputable def c2120M : Machine 4 := unpackMachine4 101067497
noncomputable def c2120tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fd0304cc1f307cf000c303033c3c3c
noncomputable def c2120tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf00ccfef3f8f3efff43320cfbf3e
noncomputable def c2120t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c2120tl c2120tr
noncomputable def c2120S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2120t⟩
theorem c2120tl_closed : every (GhostNGram.checkLocal c2120M c2120S 1) c2120tl.values = true := by
  decide +kernel
theorem c2120tr_closed : every (GhostNGram.checkLocal c2120M c2120S 1) c2120tr.values = true := by
  decide +kernel
theorem c2120t_closed : every (GhostNGram.checkLocal c2120M c2120S 1) c2120t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c2120tl c2120tr (by decide +kernel) c2120tl_closed c2120tr_closed
noncomputable def c2120 : VerifiedNonhalting4 := ⟨c2120M,
  GhostNGram.check_neverHalts c2120M c2120S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2120t_closed)⟩
noncomputable def c2121M : Machine 4 := unpackMachine4 165067497
noncomputable def c2121t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c03f0f8cfef0c83fd30c833233f70010304cf000c3c30f0f3cfd
noncomputable def c2121S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2121t⟩
theorem c2121t_closed : every (GhostNGram.checkLocal c2121M c2121S 1) c2121t.values = true := by
  decide +kernel
noncomputable def c2121 : VerifiedNonhalting4 := ⟨c2121M,
  GhostNGram.check_neverHalts c2121M c2121S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2121t_closed)⟩
noncomputable def c2122M : Machine 4 := unpackMachine4 229067497
noncomputable def c2122tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cfd0ff70fdc3040fd33f7cf0f0f3c3000c0c3033c00c1
noncomputable def c2122tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3fbc0330fbc3e33fb3323ccb0323ff7ffd0ccbf32
noncomputable def c2122t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c2122tl c2122tr
noncomputable def c2122S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2122t⟩
theorem c2122tl_closed : every (GhostNGram.checkLocal c2122M c2122S 1) c2122tl.values = true := by
  decide +kernel
theorem c2122tr_closed : every (GhostNGram.checkLocal c2122M c2122S 1) c2122tr.values = true := by
  decide +kernel
theorem c2122t_closed : every (GhostNGram.checkLocal c2122M c2122S 1) c2122t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c2122tl c2122tr (by decide +kernel) c2122tl_closed c2122tr_closed
noncomputable def c2122 : VerifiedNonhalting4 := ⟨c2122M,
  GhostNGram.check_neverHalts c2122M c2122S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2122t_closed)⟩
noncomputable def c2123M : Machine 4 := unpackMachine4 293067497
noncomputable def c2123tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xffdc3043fdcff7c3c00c0cf0f3c00c1
noncomputable def c2123tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c03f3f8003c00ff320ccb3323cc8cfe
noncomputable def c2123t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c2123tl c2123tr
noncomputable def c2123S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2123t⟩
theorem c2123tl_closed : every (GhostNGram.checkLocal c2123M c2123S 1) c2123tl.values = true := by
  decide +kernel
theorem c2123tr_closed : every (GhostNGram.checkLocal c2123M c2123S 1) c2123tr.values = true := by
  decide +kernel
theorem c2123t_closed : every (GhostNGram.checkLocal c2123M c2123S 1) c2123t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c2123tl c2123tr (by decide +kernel) c2123tl_closed c2123tr_closed
noncomputable def c2123 : VerifiedNonhalting4 := ⟨c2123M,
  GhostNGram.check_neverHalts c2123M c2123S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2123t_closed)⟩
noncomputable def c2124M : Machine 4 := unpackMachine4 421067497
noncomputable def c2124t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c030ff433233fbc3c00c0cf030f00c1
noncomputable def c2124S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2124t⟩
theorem c2124t_closed : every (GhostNGram.checkLocal c2124M c2124S 1) c2124t.values = true := by
  decide +kernel
noncomputable def c2124 : VerifiedNonhalting4 := ⟨c2124M,
  GhostNGram.check_neverHalts c2124M c2124S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2124t_closed)⟩
noncomputable def c2125M : Machine 4 := unpackMachine4 485067497
noncomputable def c2125t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c03f0f8cfef0cbcfd0ff4332f0f40c130f4cf000c3c30f0f0cfd
noncomputable def c2125S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2125t⟩
theorem c2125t_closed : every (GhostNGram.checkLocal c2125M c2125S 1) c2125t.values = true := by
  decide +kernel
noncomputable def c2125 : VerifiedNonhalting4 := ⟨c2125M,
  GhostNGram.check_neverHalts c2125M c2125S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2125t_closed)⟩
noncomputable def c2126M : Machine 4 := unpackMachine4 549067497
noncomputable def c2126t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfef00cc3e0ff4332f0f80c133f4cf000c3c30f0f3cfd
noncomputable def c2126S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2126t⟩
theorem c2126t_closed : every (GhostNGram.checkLocal c2126M c2126S 1) c2126t.values = true := by
  decide +kernel
noncomputable def c2126 : VerifiedNonhalting4 := ⟨c2126M,
  GhostNGram.check_neverHalts c2126M c2126S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2126t_closed)⟩
noncomputable def c2127M : Machine 4 := unpackMachine4 741067497
noncomputable def c2127t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33fbc330ff4332f0f80c133f4cf000c3c30f0f3cfd
noncomputable def c2127S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2127t⟩
theorem c2127t_closed : every (GhostNGram.checkLocal c2127M c2127S 1) c2127t.values = true := by
  decide +kernel
noncomputable def c2127 : VerifiedNonhalting4 := ⟨c2127M,
  GhostNGram.check_neverHalts c2127M c2127S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2127t_closed)⟩
noncomputable def c2128M : Machine 4 := unpackMachine4 805067497
noncomputable def c2128t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33fbc3330f83fd0ccbc3e33f7c010304cf000c3c30f0f3cfd
noncomputable def c2128S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2128t⟩
theorem c2128t_closed : every (GhostNGram.checkLocal c2128M c2128S 1) c2128t.values = true := by
  decide +kernel
noncomputable def c2128 : VerifiedNonhalting4 := ⟨c2128M,
  GhostNGram.check_neverHalts c2128M c2128S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2128t_closed)⟩
noncomputable def c2129M : Machine 4 := unpackMachine4 869067497
noncomputable def c2129t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfef0cc3320ff7c32f0f80c133f4cf000c3c30f0f3cfd
noncomputable def c2129S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2129t⟩
theorem c2129t_closed : every (GhostNGram.checkLocal c2129M c2129S 1) c2129t.values = true := by
  decide +kernel
noncomputable def c2129 : VerifiedNonhalting4 := ⟨c2129M,
  GhostNGram.check_neverHalts c2129M c2129S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2129t_closed)⟩
noncomputable def c2130M : Machine 4 := unpackMachine4 933067497
noncomputable def c2130t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cc33233f80c100c0cf0f0f03fd
noncomputable def c2130S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2130t⟩
theorem c2130t_closed : every (GhostNGram.checkLocal c2130M c2130S 1) c2130t.values = true := by
  decide +kernel
noncomputable def c2130 : VerifiedNonhalting4 := ⟨c2130M,
  GhostNGram.check_neverHalts c2130M c2130S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2130t_closed)⟩
noncomputable def c2131M : Machine 4 := unpackMachine4 1125067497
noncomputable def c2131t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33fbc330ff4332f0f80c133f4cf000c3c30f0f3cfd
noncomputable def c2131S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2131t⟩
theorem c2131t_closed : every (GhostNGram.checkLocal c2131M c2131S 1) c2131t.values = true := by
  decide +kernel
noncomputable def c2131 : VerifiedNonhalting4 := ⟨c2131M,
  GhostNGram.check_neverHalts c2131M c2131S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2131t_closed)⟩
noncomputable def c2132M : Machine 4 := unpackMachine4 1189067497
noncomputable def c2132t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c330cc8cfef3f80c100c0cf0f0f03fd
noncomputable def c2132S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2132t⟩
theorem c2132t_closed : every (GhostNGram.checkLocal c2132M c2132S 1) c2132t.values = true := by
  decide +kernel
noncomputable def c2132 : VerifiedNonhalting4 := ⟨c2132M,
  GhostNGram.check_neverHalts c2132M c2132S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2132t_closed)⟩
noncomputable def c2133M : Machine 4 := unpackMachine4 40267217
noncomputable def c2133t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0f8cfe0cc83fdf0c8c3e33f40c1f0f4cf000c3c30f007cfd
noncomputable def c2133S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2133t⟩
theorem c2133t_closed : every (GhostNGram.checkLocal c2133M c2133S 1) c2133t.values = true := by
  decide +kernel
noncomputable def c2133 : VerifiedNonhalting4 := ⟨c2133M,
  GhostNGram.check_neverHalts c2133M c2133S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2133t_closed)⟩
noncomputable def c2134M : Machine 4 := unpackMachine4 43467217
noncomputable def c2134t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3e33f83fdf0c83320304cfd00c3c3033c3cfd
noncomputable def c2134S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2134t⟩
theorem c2134t_closed : every (GhostNGram.checkLocal c2134M c2134S 1) c2134t.values = true := by
  decide +kernel
noncomputable def c2134 : VerifiedNonhalting4 := ⟨c2134M,
  GhostNGram.check_neverHalts c2134M c2134S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2134t_closed)⟩
noncomputable def c2135M : Machine 4 := unpackMachine4 1454667217
noncomputable def c2135tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3070010304cf000c3030f0c3cf0
noncomputable def c2135tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfff73fd3ff7cfdf30703d33f43fd
noncomputable def c2135tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3265) c2135tll c2135tlr
noncomputable def c2135tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf03ccc3f30fcfefcf8cfef00f33ef0f833e3ccbc320ccb332fcc8f3e
noncomputable def c2135t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c2135tl c2135tr
noncomputable def c2135S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2135t⟩
theorem c2135tll_closed : every (GhostNGram.checkLocal c2135M c2135S 1) c2135tll.values = true := by
  decide +kernel
theorem c2135tlr_closed : every (GhostNGram.checkLocal c2135M c2135S 1) c2135tlr.values = true := by
  decide +kernel
theorem c2135tl_closed : every (GhostNGram.checkLocal c2135M c2135S 1) c2135tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3265) c2135tll c2135tlr (by decide +kernel) c2135tll_closed c2135tlr_closed
theorem c2135tr_closed : every (GhostNGram.checkLocal c2135M c2135S 1) c2135tr.values = true := by
  decide +kernel
theorem c2135t_closed : every (GhostNGram.checkLocal c2135M c2135S 1) c2135t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c2135tl c2135tr (by decide +kernel) c2135tl_closed c2135tr_closed
noncomputable def c2135 : VerifiedNonhalting4 := ⟨c2135M,
  GhostNGram.check_neverHalts c2135M c2135S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2135t_closed)⟩
noncomputable def c2136M : Machine 4 := unpackMachine4 1518667217
noncomputable def c2136tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0c8ffdfff43fd03f70fdcff4cc103070c133c0030c0c0c30f3c3cc1
noncomputable def c2136tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf03ccc3f30cc0333fbcfef00cf3e0cfb33ec0fb3323ccbf3230fbf3e
noncomputable def c2136t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c2136tl c2136tr
noncomputable def c2136S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2136t⟩
theorem c2136tl_closed : every (GhostNGram.checkLocal c2136M c2136S 1) c2136tl.values = true := by
  decide +kernel
theorem c2136tr_closed : every (GhostNGram.checkLocal c2136M c2136S 1) c2136tr.values = true := by
  decide +kernel
theorem c2136t_closed : every (GhostNGram.checkLocal c2136M c2136S 1) c2136t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c2136tl c2136tr (by decide +kernel) c2136tl_closed c2136tr_closed
noncomputable def c2136 : VerifiedNonhalting4 := ⟨c2136M,
  GhostNGram.check_neverHalts c2136M c2136S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2136t_closed)⟩
noncomputable def c2137M : Machine 4 := unpackMachine4 1582667217
noncomputable def c2137tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ffd0ccb3fdf3043fd3ff40c1c304cf000c3030f3c0cc1
noncomputable def c2137tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc03fc0ff3f8cc3f30cf3efcf833e3ccbf32ccf8cfe
noncomputable def c2137t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c2137tl c2137tr
noncomputable def c2137S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2137t⟩
theorem c2137tl_closed : every (GhostNGram.checkLocal c2137M c2137S 1) c2137tl.values = true := by
  decide +kernel
theorem c2137tr_closed : every (GhostNGram.checkLocal c2137M c2137S 1) c2137tr.values = true := by
  decide +kernel
theorem c2137t_closed : every (GhostNGram.checkLocal c2137M c2137S 1) c2137t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c2137tl c2137tr (by decide +kernel) c2137tl_closed c2137tr_closed
noncomputable def c2137 : VerifiedNonhalting4 := ⟨c2137M,
  GhostNGram.check_neverHalts c2137M c2137S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2137t_closed)⟩
noncomputable def c2138M : Machine 4 := unpackMachine4 1838667217
noncomputable def c2138t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c0f330fcc3fcf833e3cf8cfe0ff4cc1f304cf000c30300304332
noncomputable def c2138S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2138t⟩
theorem c2138t_closed : every (GhostNGram.checkLocal c2138M c2138S 1) c2138t.values = true := by
  decide +kernel
noncomputable def c2138 : VerifiedNonhalting4 := ⟨c2138M,
  GhostNGram.check_neverHalts c2138M c2138S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2138t_closed)⟩
noncomputable def c2139M : Machine 4 := unpackMachine4 2094667217
noncomputable def c2139tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3f43fdf307c3d33f7c010307c3000c303033c0cc1
noncomputable def c2139tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cf3f03ccfef0cccf30cf8f3e0cc8c3ef0fbf3e
noncomputable def c2139t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c2139tl c2139tr
noncomputable def c2139S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2139t⟩
theorem c2139tl_closed : every (GhostNGram.checkLocal c2139M c2139S 1) c2139tl.values = true := by
  decide +kernel
theorem c2139tr_closed : every (GhostNGram.checkLocal c2139M c2139S 1) c2139tr.values = true := by
  decide +kernel
theorem c2139t_closed : every (GhostNGram.checkLocal c2139M c2139S 1) c2139t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c2139tl c2139tr (by decide +kernel) c2139tl_closed c2139tr_closed
noncomputable def c2139 : VerifiedNonhalting4 := ⟨c2139M,
  GhostNGram.check_neverHalts c2139M c2139S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2139t_closed)⟩
noncomputable def c2140M : Machine 4 := unpackMachine4 2158667217
noncomputable def c2140tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff7cc133f7cfd33c00c100c3030f0c0cc1
noncomputable def c2140tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf03fc3333cfcf33cfbf3e0ccbc3e0cf8cfe
noncomputable def c2140t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c2140tl c2140tr
noncomputable def c2140S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2140t⟩
theorem c2140tl_closed : every (GhostNGram.checkLocal c2140M c2140S 1) c2140tl.values = true := by
  decide +kernel
theorem c2140tr_closed : every (GhostNGram.checkLocal c2140M c2140S 1) c2140tr.values = true := by
  decide +kernel
theorem c2140t_closed : every (GhostNGram.checkLocal c2140M c2140S 1) c2140t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c2140tl c2140tr (by decide +kernel) c2140tl_closed c2140tr_closed
noncomputable def c2140 : VerifiedNonhalting4 := ⟨c2140M,
  GhostNGram.check_neverHalts c2140M c2140S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2140t_closed)⟩
noncomputable def c2141M : Machine 4 := unpackMachine4 2222667217
noncomputable def c2141t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c0f33cfcf3fcf833e3cf8cfe0ff4cc1f304cf000c30300304332
noncomputable def c2141S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2141t⟩
theorem c2141t_closed : every (GhostNGram.checkLocal c2141M c2141S 1) c2141t.values = true := by
  decide +kernel
noncomputable def c2141 : VerifiedNonhalting4 := ⟨c2141M,
  GhostNGram.check_neverHalts c2141M c2141S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2141t_closed)⟩
noncomputable def c2142M : Machine 4 := unpackMachine4 2414667217
noncomputable def c2142tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffdf3043fd3ff40c100c303033c0cc1
noncomputable def c2142tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03ccf3f3cccfe0cf8f3efcfbcfe
noncomputable def c2142t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c2142tl c2142tr
noncomputable def c2142S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2142t⟩
theorem c2142tl_closed : every (GhostNGram.checkLocal c2142M c2142S 1) c2142tl.values = true := by
  decide +kernel
theorem c2142tr_closed : every (GhostNGram.checkLocal c2142M c2142S 1) c2142tr.values = true := by
  decide +kernel
theorem c2142t_closed : every (GhostNGram.checkLocal c2142M c2142S 1) c2142t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c2142tl c2142tr (by decide +kernel) c2142tl_closed c2142tr_closed
noncomputable def c2142 : VerifiedNonhalting4 := ⟨c2142M,
  GhostNGram.check_neverHalts c2142M c2142S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2142t_closed)⟩
noncomputable def c2143M : Machine 4 := unpackMachine4 2734667217
noncomputable def c2143t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c0f33fbc030cc8c32f0cbc3ef3f40c133f4cf000c3c30c0043fd
noncomputable def c2143S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2143t⟩
theorem c2143t_closed : every (GhostNGram.checkLocal c2143M c2143S 1) c2143t.values = true := by
  decide +kernel
noncomputable def c2143 : VerifiedNonhalting4 := ⟨c2143M,
  GhostNGram.check_neverHalts c2143M c2143S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2143t_closed)⟩
noncomputable def c2144M : Machine 4 := unpackMachine4 2798667217
noncomputable def c2144tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xff73fd33f40fdc3f7cfd0307cf0c007c3000c0c3033c30c1
noncomputable def c2144tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf00fc0f33f8c3ef0fbcfe3cc8332ccc8c32fff7032f0cbf32
noncomputable def c2144t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c2144tl c2144tr
noncomputable def c2144S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2144t⟩
theorem c2144tl_closed : every (GhostNGram.checkLocal c2144M c2144S 1) c2144tl.values = true := by
  decide +kernel
theorem c2144tr_closed : every (GhostNGram.checkLocal c2144M c2144S 1) c2144tr.values = true := by
  decide +kernel
theorem c2144t_closed : every (GhostNGram.checkLocal c2144M c2144S 1) c2144t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c2144tl c2144tr (by decide +kernel) c2144tl_closed c2144tr_closed
noncomputable def c2144 : VerifiedNonhalting4 := ⟨c2144M,
  GhostNGram.check_neverHalts c2144M c2144S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2144t_closed)⟩
noncomputable def c2145M : Machine 4 := unpackMachine4 2862667217
noncomputable def c2145tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffdfff43fd33f7cfdcff70010304cf000c3c30f3c30c1
noncomputable def c2145tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf00fc0ff3f8003c00ff32f0fb332f0c83323cc8cfe
noncomputable def c2145t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c2145tl c2145tr
noncomputable def c2145S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2145t⟩
theorem c2145tl_closed : every (GhostNGram.checkLocal c2145M c2145S 1) c2145tl.values = true := by
  decide +kernel
theorem c2145tr_closed : every (GhostNGram.checkLocal c2145M c2145S 1) c2145tr.values = true := by
  decide +kernel
theorem c2145t_closed : every (GhostNGram.checkLocal c2145M c2145S 1) c2145t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c2145tl c2145tr (by decide +kernel) c2145tl_closed c2145tr_closed
noncomputable def c2145 : VerifiedNonhalting4 := ⟨c2145M,
  GhostNGram.check_neverHalts c2145M c2145S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2145t_closed)⟩
noncomputable def c2146M : Machine 4 := unpackMachine4 3054667217
noncomputable def c2146tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33f4c3df0f700100c3c3033c00c1
noncomputable def c2146tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03ccfef00c3320ff4c32f0cbc3e
noncomputable def c2146t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c2146tl c2146tr
noncomputable def c2146S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2146t⟩
theorem c2146tl_closed : every (GhostNGram.checkLocal c2146M c2146S 1) c2146tl.values = true := by
  decide +kernel
theorem c2146tr_closed : every (GhostNGram.checkLocal c2146M c2146S 1) c2146tr.values = true := by
  decide +kernel
theorem c2146t_closed : every (GhostNGram.checkLocal c2146M c2146S 1) c2146t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c2146tl c2146tr (by decide +kernel) c2146tl_closed c2146tr_closed
noncomputable def c2146 : VerifiedNonhalting4 := ⟨c2146M,
  GhostNGram.check_neverHalts c2146M c2146S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2146t_closed)⟩
noncomputable def c2147M : Machine 4 := unpackMachine4 3118667217
noncomputable def c2147t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf03ccfef00cc3ef0c8332f0f83fd33f7cfdc004030f0c0cf00304c32
noncomputable def c2147S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2147t⟩
theorem c2147t_closed : every (GhostNGram.checkLocal c2147M c2147S 1) c2147t.values = true := by
  decide +kernel
noncomputable def c2147 : VerifiedNonhalting4 := ⟨c2147M,
  GhostNGram.check_neverHalts c2147M c2147S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2147t_closed)⟩
noncomputable def c2148M : Machine 4 := unpackMachine4 3182667217
noncomputable def c2148t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf03fc03303fc3ef0c833233f83fd33f7cfdc004030f0c0cf00304c32
noncomputable def c2148S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2148t⟩
theorem c2148t_closed : every (GhostNGram.checkLocal c2148M c2148S 1) c2148t.values = true := by
  decide +kernel
noncomputable def c2148 : VerifiedNonhalting4 := ⟨c2148M,
  GhostNGram.check_neverHalts c2148M c2148S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2148t_closed)⟩
noncomputable def c2149M : Machine 4 := unpackMachine4 3310667217
noncomputable def c2149t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c0f33fbc330cc8c32f0cbc3ef3f40c133f4cf000c3c30c0043fd
noncomputable def c2149S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2149t⟩
theorem c2149t_closed : every (GhostNGram.checkLocal c2149M c2149S 1) c2149t.values = true := by
  decide +kernel
noncomputable def c2149 : VerifiedNonhalting4 := ⟨c2149M,
  GhostNGram.check_neverHalts c2149M c2149S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2149t_closed)⟩
noncomputable def c2150M : Machine 4 := unpackMachine4 3374667217
noncomputable def c2150tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3f40c133f700100c3c3033c3c01
noncomputable def c2150tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03ccfef0ccc3e30cbc320ccbc3e
noncomputable def c2150t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c2150tl c2150tr
noncomputable def c2150S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2150t⟩
theorem c2150tl_closed : every (GhostNGram.checkLocal c2150M c2150S 1) c2150tl.values = true := by
  decide +kernel
theorem c2150tr_closed : every (GhostNGram.checkLocal c2150M c2150S 1) c2150tr.values = true := by
  decide +kernel
theorem c2150t_closed : every (GhostNGram.checkLocal c2150M c2150S 1) c2150t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c2150tl c2150tr (by decide +kernel) c2150tl_closed c2150tr_closed
noncomputable def c2150 : VerifiedNonhalting4 := ⟨c2150M,
  GhostNGram.check_neverHalts c2150M c2150S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2150t_closed)⟩
noncomputable def c2151M : Machine 4 := unpackMachine4 3438667217
noncomputable def c2151t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c0f33fbc330cc8c32f0cbc3ef3f40c133f4cf000c3c30c0043fd
noncomputable def c2151S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2151t⟩
theorem c2151t_closed : every (GhostNGram.checkLocal c2151M c2151S 1) c2151t.values = true := by
  decide +kernel
noncomputable def c2151 : VerifiedNonhalting4 := ⟨c2151M,
  GhostNGram.check_neverHalts c2151M c2151S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2151t_closed)⟩
noncomputable def c2152M : Machine 4 := unpackMachine4 3502667217
noncomputable def c2152t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c0f33fbc330cc8c32f0cbc3ef3f40c133f4cf000c3c30c0043fd
noncomputable def c2152S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2152t⟩
theorem c2152t_closed : every (GhostNGram.checkLocal c2152M c2152S 1) c2152t.values = true := by
  decide +kernel
noncomputable def c2152 : VerifiedNonhalting4 := ⟨c2152M,
  GhostNGram.check_neverHalts c2152M c2152S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2152t_closed)⟩
noncomputable def c2153M : Machine 4 := unpackMachine4 3694667217
noncomputable def c2153t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c0f33fbc330cc8c32f0cbc3ef3f40c133f4cf000c3c30c0043fd
noncomputable def c2153S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2153t⟩
theorem c2153t_closed : every (GhostNGram.checkLocal c2153M c2153S 1) c2153t.values = true := by
  decide +kernel
noncomputable def c2153 : VerifiedNonhalting4 := ⟨c2153M,
  GhostNGram.check_neverHalts c2153M c2153S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2153t_closed)⟩
noncomputable def c2154M : Machine 4 := unpackMachine4 3758667217
noncomputable def c2154t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf03fcfef0cfc3ef0c833233f83fd33f7cfdc004030f0c0cf00304c32
noncomputable def c2154S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2154t⟩
theorem c2154t_closed : every (GhostNGram.checkLocal c2154M c2154S 1) c2154t.values = true := by
  decide +kernel
noncomputable def c2154 : VerifiedNonhalting4 := ⟨c2154M,
  GhostNGram.check_neverHalts c2154M c2154S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2154t_closed)⟩
noncomputable def c2155M : Machine 4 := unpackMachine4 3822667217
noncomputable def c2155tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33fd3ff7cfdc0f4cfd0ff70010304cf000c3c30f3c30c1
noncomputable def c2155tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccff33fc3333fbcfef03cf32fcc833230cbc32cccbc3e
noncomputable def c2155t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c2155tl c2155tr
noncomputable def c2155S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2155t⟩
theorem c2155tl_closed : every (GhostNGram.checkLocal c2155M c2155S 1) c2155tl.values = true := by
  decide +kernel
theorem c2155tr_closed : every (GhostNGram.checkLocal c2155M c2155S 1) c2155tr.values = true := by
  decide +kernel
theorem c2155t_closed : every (GhostNGram.checkLocal c2155M c2155S 1) c2155t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c2155tl c2155tr (by decide +kernel) c2155tl_closed c2155tr_closed
noncomputable def c2155 : VerifiedNonhalting4 := ⟨c2155M,
  GhostNGram.check_neverHalts c2155M c2155S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2155t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part135
