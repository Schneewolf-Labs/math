import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part178
noncomputable def c1993M : Machine 4 := unpackMachine4 14828933577
noncomputable def c1993tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3c3fbf0fefc3f400f13c3f4303e3cff3f0fc0cff3f03c000c3f0303c3f3f3fc
noncomputable def c1993tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf3fffcffff0fffc0fcf0ff0cffcfffeffff80ffe3cffbf3fe0fff8f033
noncomputable def c1993t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13310) c1993tl c1993tr
noncomputable def c1993S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c1993t⟩
theorem c1993tl_closed : every (GhostNGram.checkLocal c1993M c1993S 2) c1993tl.values = true := by
  decide +kernel
theorem c1993tr_closed : every (GhostNGram.checkLocal c1993M c1993S 2) c1993tr.values = true := by
  decide +kernel
theorem c1993t_closed : every (GhostNGram.checkLocal c1993M c1993S 2) c1993t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13310) c1993tl c1993tr (by decide +kernel) c1993tl_closed c1993tr_closed
noncomputable def c1993 : VerifiedNonhalting4 := ⟨c1993M,
  GhostNGram.check_neverHalts c1993M c1993S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1993t_closed)⟩
noncomputable def c1994M : Machine 4 := unpackMachine4 16108933577
noncomputable def c1994t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33ff0c0f80ffe3c0cc00f1000c3f0300cff0f0fd
noncomputable def c1994S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0xf0c0), c1994t⟩
theorem c1994t_closed : every (GhostNGram.checkLocal c1994M c1994S 2) c1994t.values = true := by
  decide +kernel
noncomputable def c1994 : VerifiedNonhalting4 := ⟨c1994M,
  GhostNGram.check_neverHalts c1994M c1994S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1994t_closed)⟩
noncomputable def c1995M : Machine 4 := unpackMachine4 18668933577
noncomputable def c1995tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3ff8f0fdfc3f4303e3cff3f3fc000c3f0300cff000f1
noncomputable def c1995tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfcffff0ff0cffcf3fffc0cff03f3fffbfffe3c0ccf0ff
noncomputable def c1995t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16382) c1995tl c1995tr
noncomputable def c1995S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c1995t⟩
theorem c1995tl_closed : every (GhostNGram.checkLocal c1995M c1995S 2) c1995tl.values = true := by
  decide +kernel
theorem c1995tr_closed : every (GhostNGram.checkLocal c1995M c1995S 2) c1995tr.values = true := by
  decide +kernel
theorem c1995t_closed : every (GhostNGram.checkLocal c1995M c1995S 2) c1995t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16382) c1995tl c1995tr (by decide +kernel) c1995tl_closed c1995tr_closed
noncomputable def c1995 : VerifiedNonhalting4 := ⟨c1995M,
  GhostNGram.check_neverHalts c1995M c1995S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1995t_closed)⟩
noncomputable def c1996M : Machine 4 := unpackMachine4 23788933577
noncomputable def c1996t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33ff0c0f80ffe3c0cc00f1000c3f0300cff0f0fd
noncomputable def c1996S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0xf0c0), c1996t⟩
theorem c1996t_closed : every (GhostNGram.checkLocal c1996M c1996S 2) c1996t.values = true := by
  decide +kernel
noncomputable def c1996 : VerifiedNonhalting4 := ⟨c1996M,
  GhostNGram.check_neverHalts c1996M c1996S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1996t_closed)⟩
noncomputable def c1997M : Machine 4 := unpackMachine4 25068933577
noncomputable def c1997t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xfff0fffc0ff303ff8f0330cffc00f13c3f433fc000c3f0300fff0303e
noncomputable def c1997S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c1997t⟩
theorem c1997t_closed : every (GhostNGram.checkLocal c1997M c1997S 2) c1997t.values = true := by
  decide +kernel
noncomputable def c1997 : VerifiedNonhalting4 := ⟨c1997M,
  GhostNGram.check_neverHalts c1997M c1997S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1997t_closed)⟩
noncomputable def c1998M : Machine 4 := unpackMachine4 3308933597
noncomputable def c1998tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf03f4f0fd03fc43ffc003c7c03d0cff00ff03ffc0f0f0000c3f0303cfc00ffc
noncomputable def c1998tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3f3cffcf3c33cf03303fccf3cf0cff83ffd0c0f80ffdf0ff433fdf3ff43ffe
noncomputable def c1998t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1021) c1998tl c1998tr
noncomputable def c1998S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c1998t⟩
theorem c1998tl_closed : every (GhostNGram.checkLocal c1998M c1998S 2) c1998tl.values = true := by
  decide +kernel
theorem c1998tr_closed : every (GhostNGram.checkLocal c1998M c1998S 2) c1998tr.values = true := by
  decide +kernel
theorem c1998t_closed : every (GhostNGram.checkLocal c1998M c1998S 2) c1998t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1021) c1998tl c1998tr (by decide +kernel) c1998tl_closed c1998tr_closed
noncomputable def c1998 : VerifiedNonhalting4 := ⟨c1998M,
  GhostNGram.check_neverHalts c1998M c1998S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1998t_closed)⟩
noncomputable def c1999M : Machine 4 := unpackMachine4 4588933597
noncomputable def c1999tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xc0f8f0fd300f830fd003c700f1cc3f733fc30ff033fc00ff000303c0c3f030c0ff0f3fc
noncomputable def c1999tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xcff3ccfcf0ff3c0fcf0c33f30cfc3f3c3ff3c3fcccff33c0cf03fe30ffb303303fcf3ff3
noncomputable def c1999t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1022) c1999tl c1999tr
noncomputable def c1999S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0x3f30ccc00), c1999t⟩
theorem c1999tl_closed : every (GhostNGram.checkLocal c1999M c1999S 2) c1999tl.values = true := by
  decide +kernel
theorem c1999tr_closed : every (GhostNGram.checkLocal c1999M c1999S 2) c1999tr.values = true := by
  decide +kernel
theorem c1999t_closed : every (GhostNGram.checkLocal c1999M c1999S 2) c1999t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1022) c1999tl c1999tr (by decide +kernel) c1999tl_closed c1999tr_closed
noncomputable def c1999 : VerifiedNonhalting4 := ⟨c1999M,
  GhostNGram.check_neverHalts c1999M c1999S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1999t_closed)⟩
noncomputable def c2000M : Machine 4 := unpackMachine4 16108933597
noncomputable def c2000tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33f7ffc03c43fc00c3c3033f0ffc
noncomputable def c2000tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3fffc333ff7ffd30f83f3
noncomputable def c2000t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c2000tl c2000tr
noncomputable def c2000S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2000t⟩
theorem c2000tl_closed : every (GhostNGram.checkLocal c2000M c2000S 1) c2000tl.values = true := by
  decide +kernel
theorem c2000tr_closed : every (GhostNGram.checkLocal c2000M c2000S 1) c2000tr.values = true := by
  decide +kernel
theorem c2000t_closed : every (GhostNGram.checkLocal c2000M c2000S 1) c2000t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c2000tl c2000tr (by decide +kernel) c2000tl_closed c2000tr_closed
noncomputable def c2000 : VerifiedNonhalting4 := ⟨c2000M,
  GhostNGram.check_neverHalts c2000M c2000S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2000t_closed)⟩
noncomputable def c2001M : Machine 4 := unpackMachine4 17388933597
noncomputable def c2001tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc0f8f0fdfc3f4303e3cff3f3fc000c3f0300cff000f1
noncomputable def c2001tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xffffc0fff0fffcfffffc0ccf0ff3cffbf3fe3c0cff0ff
noncomputable def c2001t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13310) c2001tl c2001tr
noncomputable def c2001S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c2001t⟩
theorem c2001tl_closed : every (GhostNGram.checkLocal c2001M c2001S 2) c2001tl.values = true := by
  decide +kernel
theorem c2001tr_closed : every (GhostNGram.checkLocal c2001M c2001S 2) c2001tr.values = true := by
  decide +kernel
theorem c2001t_closed : every (GhostNGram.checkLocal c2001M c2001S 2) c2001t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13310) c2001tl c2001tr (by decide +kernel) c2001tl_closed c2001tr_closed
noncomputable def c2001 : VerifiedNonhalting4 := ⟨c2001M,
  GhostNGram.check_neverHalts c2001M c2001S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2001t_closed)⟩
noncomputable def c2002M : Machine 4 := unpackMachine4 2028941257
noncomputable def c2002tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x2ce83cdded773a0f377b5a366000f2740000f377950156000f2740028079bad00019bbca0773a00038640000000ca05b33800018000000000600ab380001802ce8000e192748000048d
noncomputable def c2002tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x598079a5f9ee601e697c05580003832cf63cde6fb73d8f379bea3660000e0c002800058e9d1a0002698059e6efdd1dce80025b067468079bcd9ee79bbf7440028f379be
noncomputable def c2002t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 771483539137) c2002tl c2002tr
noncomputable def c2002S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0xf23cdc0018000), (unpackWindows 11 3 5 0x1b9ecb3dee742ce93dce8d980b39d1a02ac0028000), c2002t⟩
theorem c2002tl_closed : every (GhostNGram.checkLocal c2002M c2002S 2) c2002tl.values = true := by
  decide +kernel
theorem c2002tr_closed : every (GhostNGram.checkLocal c2002M c2002S 2) c2002tr.values = true := by
  decide +kernel
theorem c2002t_closed : every (GhostNGram.checkLocal c2002M c2002S 2) c2002t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 771483539137) c2002tl c2002tr (by decide +kernel) c2002tl_closed c2002tr_closed
noncomputable def c2002 : VerifiedNonhalting4 := ⟨c2002M,
  GhostNGram.check_neverHalts c2002M c2002S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2002t_closed)⟩
noncomputable def c2003M : Machine 4 := unpackMachine4 2028941457
noncomputable def c2003tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x3de5e56b68800048d000197e5e540003f2f281ed6c000e3b000000032810001bcbca07b5b0f798bced6d97e62f0b5b0f798bced6c000060000000001802ace0000603ab380001802d6d97e62f0b5b00038ec
noncomputable def c2003tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0xed7bbcbf354002ef2fcd52d7bbcbf354b5ebf2fcd5ed6c3dcdb14002bf2fcd5ed7afcbf357b5b65f36c5ed6c0025b14b5b65f36c5ed7a01ef2b6bd58003d9d000a01ef2b4b5e807bcad2d6c0025b14b5b0f736c5
noncomputable def c2003tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22951247261) c2003tll c2003tlr
noncomputable def c2003trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x2d7a0026ad8002800058eed7a000163805a8f797f5016b97e5fd6bdae5f97f5af6a3de5fd6b68ef2f9e5af6bb9b7b66b68bf2f9e5af6af9b7b6405a812ded9af6a04b7b6405abe6ded9016bb9b7b66b68807b9e5
noncomputable def c2003trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x5a807bb67016afcbed9c05aef2fb67af6bbcbed3ebda8000b27af6afcbed3ebda807bb4f01560000e0c002e5f9abe000a3de6af8b5e8f73ab62d7b97ceadbb5ee5f3ab6ed7a3dceadabd58000383
noncomputable def c2003tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 4079816317622) c2003trl c2003trr
noncomputable def c2003t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3013590662873) c2003tl c2003tr
noncomputable def c2003S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x3d8f79cbf23dcf2f9ef2f7e5e00240018000), (unpackWindows 10 3 5 0x3b5e96bded6c5adabda80b5af5602ac0028000), c2003t⟩
theorem c2003tll_closed : every (GhostNGram.checkLocal c2003M c2003S 2) c2003tll.values = true := by
  decide +kernel
theorem c2003tlr_closed : every (GhostNGram.checkLocal c2003M c2003S 2) c2003tlr.values = true := by
  decide +kernel
theorem c2003tl_closed : every (GhostNGram.checkLocal c2003M c2003S 2) c2003tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22951247261) c2003tll c2003tlr (by decide +kernel) c2003tll_closed c2003tlr_closed
theorem c2003trl_closed : every (GhostNGram.checkLocal c2003M c2003S 2) c2003trl.values = true := by
  decide +kernel
theorem c2003trr_closed : every (GhostNGram.checkLocal c2003M c2003S 2) c2003trr.values = true := by
  decide +kernel
theorem c2003tr_closed : every (GhostNGram.checkLocal c2003M c2003S 2) c2003tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 4079816317622) c2003trl c2003trr (by decide +kernel) c2003trl_closed c2003trr_closed
theorem c2003t_closed : every (GhostNGram.checkLocal c2003M c2003S 2) c2003t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3013590662873) c2003tl c2003tr (by decide +kernel) c2003tl_closed c2003tr_closed
noncomputable def c2003 : VerifiedNonhalting4 := ⟨c2003M,
  GhostNGram.check_neverHalts c2003M c2003S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2003t_closed)⟩
noncomputable def c2004M : Machine 4 := unpackMachine4 2028941477
noncomputable def c2004tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xa01dea963278077aa500003bd5a540548003b9d93d2000ee7731900037dc0000000ca05e93800018000000000600a9380001802c64000df700005ead281
noncomputable def c2004tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x16201de55e3988077957000a3bd62d8054800038393d20000e0e327800048e2c723bd62ba398deabcc9cc643bd56f4058deabcc9000a000123b31c8ef58ae
noncomputable def c2004t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 762640815549) c2004tl c2004tr
noncomputable def c2004S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0xee3bd40018000), (unpackWindows 11 3 5 0x198e4b1ce6322c651cc4058c64f93d202a40028000), c2004t⟩
theorem c2004tl_closed : every (GhostNGram.checkLocal c2004M c2004S 2) c2004tl.values = true := by
  decide +kernel
theorem c2004tr_closed : every (GhostNGram.checkLocal c2004M c2004S 2) c2004tr.values = true := by
  decide +kernel
theorem c2004t_closed : every (GhostNGram.checkLocal c2004M c2004S 2) c2004t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 762640815549) c2004tl c2004tr (by decide +kernel) c2004tl_closed c2004tr_closed
noncomputable def c2004 : VerifiedNonhalting4 := ⟨c2004M,
  GhostNGram.check_neverHalts c2004M c2004S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2004t_closed)⟩
noncomputable def c2005M : Machine 4 := unpackMachine4 3309101217
noncomputable def c2005tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcfdc0f70fd3fc43f1cfc7ff133c40f1c3c7c3000c3030c0c7cf1
noncomputable def c2005tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fcff03fccffffbcfe3ffbc33f0f8c0230f8ffd0ff73fdfff4cfe
noncomputable def c2005t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c2005tl c2005tr
noncomputable def c2005S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2005t⟩
theorem c2005tl_closed : every (GhostNGram.checkLocal c2005M c2005S 1) c2005tl.values = true := by
  decide +kernel
theorem c2005tr_closed : every (GhostNGram.checkLocal c2005M c2005S 1) c2005tr.values = true := by
  decide +kernel
theorem c2005t_closed : every (GhostNGram.checkLocal c2005M c2005S 1) c2005t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c2005tl c2005tr (by decide +kernel) c2005tl_closed c2005tr_closed
noncomputable def c2005 : VerifiedNonhalting4 := ⟨c2005M,
  GhostNGram.check_neverHalts c2005M c2005S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2005t_closed)⟩
noncomputable def c2006M : Machine 4 := unpackMachine4 3309261217
noncomputable def c2006tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cfdc3f4cfdffc73f13fc703df3c70f133c703100c3c3003c43f1
noncomputable def c2006tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf33ffcff0ccffefffbc0f33f8c3ef0fbffdcff4ffd300bcfe
noncomputable def c2006t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c2006tl c2006tr
noncomputable def c2006S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2006t⟩
theorem c2006tl_closed : every (GhostNGram.checkLocal c2006M c2006S 1) c2006tl.values = true := by
  decide +kernel
theorem c2006tr_closed : every (GhostNGram.checkLocal c2006M c2006S 1) c2006tr.values = true := by
  decide +kernel
theorem c2006t_closed : every (GhostNGram.checkLocal c2006M c2006S 1) c2006t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c2006tl c2006tr (by decide +kernel) c2006tl_closed c2006tr_closed
noncomputable def c2006 : VerifiedNonhalting4 := ⟨c2006M,
  GhostNGram.check_neverHalts c2006M c2006S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2006t_closed)⟩
noncomputable def c2007M : Machine 4 := unpackMachine4 3309421217
noncomputable def c2007tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff4cfdf3f703d3fc7ff1c3f43f133c7cf103c4030f0c3031c3c73f1
noncomputable def c2007tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fcff03fccffffbcfe3ffbc33f0f8c0230f80023ff7ffdc008cfe
noncomputable def c2007t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c2007tl c2007tr
noncomputable def c2007S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2007t⟩
theorem c2007tl_closed : every (GhostNGram.checkLocal c2007M c2007S 1) c2007tl.values = true := by
  decide +kernel
theorem c2007tr_closed : every (GhostNGram.checkLocal c2007M c2007S 1) c2007tr.values = true := by
  decide +kernel
theorem c2007t_closed : every (GhostNGram.checkLocal c2007M c2007S 1) c2007t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c2007tl c2007tr (by decide +kernel) c2007tl_closed c2007tr_closed
noncomputable def c2007 : VerifiedNonhalting4 := ⟨c2007M,
  GhostNGram.check_neverHalts c2007M c2007S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2007t_closed)⟩
noncomputable def c2008M : Machine 4 := unpackMachine4 3309581217
noncomputable def c2008tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x33f40fdc3f7ff1cfc4ff1c0f7cf1c3c4cf1c0c403030c3c3003c43f1
noncomputable def c2008tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff3fc0ff33f0333ffbffef0cccfe30fbc3efff43fdcff4ffd300bcfe
noncomputable def c2008t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c2008tl c2008tr
noncomputable def c2008S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2008t⟩
theorem c2008tl_closed : every (GhostNGram.checkLocal c2008M c2008S 1) c2008tl.values = true := by
  decide +kernel
theorem c2008tr_closed : every (GhostNGram.checkLocal c2008M c2008S 1) c2008tr.values = true := by
  decide +kernel
theorem c2008t_closed : every (GhostNGram.checkLocal c2008M c2008S 1) c2008t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c2008tl c2008tr (by decide +kernel) c2008tl_closed c2008tr_closed
noncomputable def c2008 : VerifiedNonhalting4 := ⟨c2008M,
  GhostNGram.check_neverHalts c2008M c2008S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2008t_closed)⟩
noncomputable def c2009M : Machine 4 := unpackMachine4 3310061217
noncomputable def c2009tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcfdc0f70fdffc73f13fc403df3c70f133c703100c3c3003c43f1
noncomputable def c2009tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fcff03fccffffbcfe3ffbc33f0f8c0230f8ffd0ff73fdfff4cfe
noncomputable def c2009t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c2009tl c2009tr
noncomputable def c2009S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2009t⟩
theorem c2009tl_closed : every (GhostNGram.checkLocal c2009M c2009S 1) c2009tl.values = true := by
  decide +kernel
theorem c2009tr_closed : every (GhostNGram.checkLocal c2009M c2009S 1) c2009tr.values = true := by
  decide +kernel
theorem c2009t_closed : every (GhostNGram.checkLocal c2009M c2009S 1) c2009t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c2009tl c2009tr (by decide +kernel) c2009tl_closed c2009tr_closed
noncomputable def c2009 : VerifiedNonhalting4 := ⟨c2009M,
  GhostNGram.check_neverHalts c2009M c2009S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2009t_closed)⟩
noncomputable def c2010M : Machine 4 := unpackMachine4 3310221217
noncomputable def c2010tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff4cfdf3f703d3fc7ff1c3f43f133c7cf103c4030f0c3031c3c73f1
noncomputable def c2010tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff3fc0ff33cc333ffbffef0cccfe30fbc3e00f8ffdfff4c02c0fbcfe
noncomputable def c2010t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c2010tl c2010tr
noncomputable def c2010S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2010t⟩
theorem c2010tl_closed : every (GhostNGram.checkLocal c2010M c2010S 1) c2010tl.values = true := by
  decide +kernel
theorem c2010tr_closed : every (GhostNGram.checkLocal c2010M c2010S 1) c2010tr.values = true := by
  decide +kernel
theorem c2010t_closed : every (GhostNGram.checkLocal c2010M c2010S 1) c2010t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c2010tl c2010tr (by decide +kernel) c2010tl_closed c2010tr_closed
noncomputable def c2010 : VerifiedNonhalting4 := ⟨c2010M,
  GhostNGram.check_neverHalts c2010M c2010S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2010t_closed)⟩
noncomputable def c2011M : Machine 4 := unpackMachine4 3310381217
noncomputable def c2011tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3f70fd33f7ff1cfc4ff1c0f7cf1c3c4cf1c0c4030f0c003103c43f1
noncomputable def c2011tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff3fc0ff33c00ffffbc33c03fcfef0f8cfe300b3fd3ff7ffd30f8ffe
noncomputable def c2011t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c2011tl c2011tr
noncomputable def c2011S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2011t⟩
theorem c2011tl_closed : every (GhostNGram.checkLocal c2011M c2011S 1) c2011tl.values = true := by
  decide +kernel
theorem c2011tr_closed : every (GhostNGram.checkLocal c2011M c2011S 1) c2011tr.values = true := by
  decide +kernel
theorem c2011t_closed : every (GhostNGram.checkLocal c2011M c2011S 1) c2011t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c2011tl c2011tr (by decide +kernel) c2011tl_closed c2011tr_closed
noncomputable def c2011 : VerifiedNonhalting4 := ⟨c2011M,
  GhostNGram.check_neverHalts c2011M c2011S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2011t_closed)⟩
noncomputable def c2012M : Machine 4 := unpackMachine4 3310701217
noncomputable def c2012tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cfdc3f4cfdffc73f13fc703df3c70f133c703100c3c3003c43f1
noncomputable def c2012tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf33ffcff0ccffefffbc0f33f8c3ef0fbffdcff4ffd30cbcfe
noncomputable def c2012t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c2012tl c2012tr
noncomputable def c2012S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2012t⟩
theorem c2012tl_closed : every (GhostNGram.checkLocal c2012M c2012S 1) c2012tl.values = true := by
  decide +kernel
theorem c2012tr_closed : every (GhostNGram.checkLocal c2012M c2012S 1) c2012tr.values = true := by
  decide +kernel
theorem c2012t_closed : every (GhostNGram.checkLocal c2012M c2012S 1) c2012t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c2012tl c2012tr (by decide +kernel) c2012tl_closed c2012tr_closed
noncomputable def c2012 : VerifiedNonhalting4 := ⟨c2012M,
  GhostNGram.check_neverHalts c2012M c2012S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2012t_closed)⟩
noncomputable def c2013M : Machine 4 := unpackMachine4 3310861217
noncomputable def c2013tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3f70fd33f7ff1cfc4ff1c0f7cf1c3c4cf1f0c4030f0c303103c43f1
noncomputable def c2013tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fcff03fccffffbcfe3ffbc33f0fbc3230fbffdcff4ffd30c8cfe
noncomputable def c2013t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c2013tl c2013tr
noncomputable def c2013S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2013t⟩
theorem c2013tl_closed : every (GhostNGram.checkLocal c2013M c2013S 1) c2013tl.values = true := by
  decide +kernel
theorem c2013tr_closed : every (GhostNGram.checkLocal c2013M c2013S 1) c2013tr.values = true := by
  decide +kernel
theorem c2013t_closed : every (GhostNGram.checkLocal c2013M c2013S 1) c2013t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c2013tl c2013tr (by decide +kernel) c2013tl_closed c2013tr_closed
noncomputable def c2013 : VerifiedNonhalting4 := ⟨c2013M,
  GhostNGram.check_neverHalts c2013M c2013S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2013t_closed)⟩
noncomputable def c2014M : Machine 4 := unpackMachine4 3311021217
noncomputable def c2014tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cfdc3f4cfdffc73f13fc703df3c70f133c703100c3c3003c43f1
noncomputable def c2014tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fcff03fccffffbcfe3ffbc33f0fbc3230fbffdcff4ffd30c8cfe
noncomputable def c2014t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c2014tl c2014tr
noncomputable def c2014S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2014t⟩
theorem c2014tl_closed : every (GhostNGram.checkLocal c2014M c2014S 1) c2014tl.values = true := by
  decide +kernel
theorem c2014tr_closed : every (GhostNGram.checkLocal c2014M c2014S 1) c2014tr.values = true := by
  decide +kernel
theorem c2014t_closed : every (GhostNGram.checkLocal c2014M c2014S 1) c2014t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c2014tl c2014tr (by decide +kernel) c2014tl_closed c2014tr_closed
noncomputable def c2014 : VerifiedNonhalting4 := ⟨c2014M,
  GhostNGram.check_neverHalts c2014M c2014S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2014t_closed)⟩
noncomputable def c2015M : Machine 4 := unpackMachine4 3311181217
noncomputable def c2015tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cfdc3f4cfdffc73f13fc703df3c70f133c703100c3c3003c43f1
noncomputable def c2015tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf33ffcff0ccffefffbc0f33f8c3ef0fbffdcff4ffd30cbcfe
noncomputable def c2015t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c2015tl c2015tr
noncomputable def c2015S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2015t⟩
theorem c2015tl_closed : every (GhostNGram.checkLocal c2015M c2015S 1) c2015tl.values = true := by
  decide +kernel
theorem c2015tr_closed : every (GhostNGram.checkLocal c2015M c2015S 1) c2015tr.values = true := by
  decide +kernel
theorem c2015t_closed : every (GhostNGram.checkLocal c2015M c2015S 1) c2015t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c2015tl c2015tr (by decide +kernel) c2015tl_closed c2015tr_closed
noncomputable def c2015 : VerifiedNonhalting4 := ⟨c2015M,
  GhostNGram.check_neverHalts c2015M c2015S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2015t_closed)⟩
noncomputable def c2016M : Machine 4 := unpackMachine4 3311661217
noncomputable def c2016tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcfd03f70fdffc73f13fc703df3c70f133c703100c3c3003c43f1
noncomputable def c2016tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fcff03fccffffbcfe3ffbc33f0f8c3230f8ffd0ff73fdfff4cfe
noncomputable def c2016t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c2016tl c2016tr
noncomputable def c2016S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2016t⟩
theorem c2016tl_closed : every (GhostNGram.checkLocal c2016M c2016S 1) c2016tl.values = true := by
  decide +kernel
theorem c2016tr_closed : every (GhostNGram.checkLocal c2016M c2016S 1) c2016tr.values = true := by
  decide +kernel
theorem c2016t_closed : every (GhostNGram.checkLocal c2016M c2016S 1) c2016t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c2016tl c2016tr (by decide +kernel) c2016tl_closed c2016tr_closed
noncomputable def c2016 : VerifiedNonhalting4 := ⟨c2016M,
  GhostNGram.check_neverHalts c2016M c2016S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2016t_closed)⟩
noncomputable def c2017M : Machine 4 := unpackMachine4 3311821217
noncomputable def c2017tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff4cfdf3f703d3fc7ff1c3f43f133c7cf103c4030f0c3031c3c73f1
noncomputable def c2017tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff3fc0ff33fc333ffbffe303ccfe03fb0fe30f8ffdfff4c32f0fbcfe
noncomputable def c2017t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c2017tl c2017tr
noncomputable def c2017S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2017t⟩
theorem c2017tl_closed : every (GhostNGram.checkLocal c2017M c2017S 1) c2017tl.values = true := by
  decide +kernel
theorem c2017tr_closed : every (GhostNGram.checkLocal c2017M c2017S 1) c2017tr.values = true := by
  decide +kernel
theorem c2017t_closed : every (GhostNGram.checkLocal c2017M c2017S 1) c2017t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c2017tl c2017tr (by decide +kernel) c2017tl_closed c2017tr_closed
noncomputable def c2017 : VerifiedNonhalting4 := ⟨c2017M,
  GhostNGram.check_neverHalts c2017M c2017S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2017t_closed)⟩
noncomputable def c2018M : Machine 4 := unpackMachine4 3311981217
noncomputable def c2018tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3f70fd33f403d3fc7ff1c0f43f133c7cf103c4030f0c3031c3c73f1
noncomputable def c2018tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff3f0cff33fc0ffffbc33033fcfef0f8cfe30cb3fd3ff7ffd30f8ffe
noncomputable def c2018t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c2018tl c2018tr
noncomputable def c2018S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2018t⟩
theorem c2018tl_closed : every (GhostNGram.checkLocal c2018M c2018S 1) c2018tl.values = true := by
  decide +kernel
theorem c2018tr_closed : every (GhostNGram.checkLocal c2018M c2018S 1) c2018tr.values = true := by
  decide +kernel
theorem c2018t_closed : every (GhostNGram.checkLocal c2018M c2018S 1) c2018t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c2018tl c2018tr (by decide +kernel) c2018tl_closed c2018tr_closed
noncomputable def c2018 : VerifiedNonhalting4 := ⟨c2018M,
  GhostNGram.check_neverHalts c2018M c2018S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2018t_closed)⟩
noncomputable def c2019M : Machine 4 := unpackMachine4 4589101217
noncomputable def c2019tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30023ff7ffd0ff4cfdf3f73fd3fc43f1cfc40f100c3c30c3c7ff1
noncomputable def c2019tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fcff33cfcff03fc33303cccffffb3fe3ff8cfe30fb0fef3f8c33
noncomputable def c2019t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12350) c2019tl c2019tr
noncomputable def c2019S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2019t⟩
theorem c2019tl_closed : every (GhostNGram.checkLocal c2019M c2019S 1) c2019tl.values = true := by
  decide +kernel
theorem c2019tr_closed : every (GhostNGram.checkLocal c2019M c2019S 1) c2019tr.values = true := by
  decide +kernel
theorem c2019t_closed : every (GhostNGram.checkLocal c2019M c2019S 1) c2019t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12350) c2019tl c2019tr (by decide +kernel) c2019tl_closed c2019tr_closed
noncomputable def c2019 : VerifiedNonhalting4 := ⟨c2019M,
  GhostNGram.check_neverHalts c2019M c2019S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2019t_closed)⟩
noncomputable def c2020M : Machine 4 := unpackMachine4 4589261217
noncomputable def c2020tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfc70f10fc703100c3c3000c40f1
noncomputable def c2020tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc008ffdfff43fdffc4cfdf3f73fd
noncomputable def c2020tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c2020tll c2020tlr
noncomputable def c2020tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff3fccf3f3fc0ff0ccc0f333fffecff8ffe33fb03e30fb0fef3f8c33
noncomputable def c2020t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c2020tl c2020tr
noncomputable def c2020S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2020t⟩
theorem c2020tll_closed : every (GhostNGram.checkLocal c2020M c2020S 1) c2020tll.values = true := by
  decide +kernel
theorem c2020tlr_closed : every (GhostNGram.checkLocal c2020M c2020S 1) c2020tlr.values = true := by
  decide +kernel
theorem c2020tl_closed : every (GhostNGram.checkLocal c2020M c2020S 1) c2020tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c2020tll c2020tlr (by decide +kernel) c2020tll_closed c2020tlr_closed
theorem c2020tr_closed : every (GhostNGram.checkLocal c2020M c2020S 1) c2020tr.values = true := by
  decide +kernel
theorem c2020t_closed : every (GhostNGram.checkLocal c2020M c2020S 1) c2020t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c2020tl c2020tr (by decide +kernel) c2020tl_closed c2020tr_closed
noncomputable def c2020 : VerifiedNonhalting4 := ⟨c2020M,
  GhostNGram.check_neverHalts c2020M c2020S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2020t_closed)⟩
noncomputable def c2021M : Machine 4 := unpackMachine4 4589421217
noncomputable def c2021tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc00bffd000b3fdf3f43fd3ff7ff1cfc4ff1c3c4030f0c00f10fc4cfd
noncomputable def c2021tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fcff33cfcff03fc33303cccffffb3fe3ff8cfe30fb0fef3f8c33
noncomputable def c2021t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12350) c2021tl c2021tr
noncomputable def c2021S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2021t⟩
theorem c2021tl_closed : every (GhostNGram.checkLocal c2021M c2021S 1) c2021tl.values = true := by
  decide +kernel
theorem c2021tr_closed : every (GhostNGram.checkLocal c2021M c2021S 1) c2021tr.values = true := by
  decide +kernel
theorem c2021t_closed : every (GhostNGram.checkLocal c2021M c2021S 1) c2021t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12350) c2021tl c2021tr (by decide +kernel) c2021tl_closed c2021tr_closed
noncomputable def c2021 : VerifiedNonhalting4 := ⟨c2021M,
  GhostNGram.check_neverHalts c2021M c2021S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2021t_closed)⟩
noncomputable def c2022M : Machine 4 := unpackMachine4 4589581217
noncomputable def c2022tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc43f1cfc40f100c0c30f0c30f1
noncomputable def c2022tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfff73fd3ff7cfd03f70fd33f43fd
noncomputable def c2022tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c2022tll c2022tlr
noncomputable def c2022trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffb3fe3ff8cfec0f8c3ec3fbcfe
noncomputable def c2022trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3fccf3f3fc0f30cfc33303cccf
noncomputable def c2022tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 51) c2022trl c2022trr
noncomputable def c2022t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12290) c2022tl c2022tr
noncomputable def c2022S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2022t⟩
theorem c2022tll_closed : every (GhostNGram.checkLocal c2022M c2022S 1) c2022tll.values = true := by
  decide +kernel
theorem c2022tlr_closed : every (GhostNGram.checkLocal c2022M c2022S 1) c2022tlr.values = true := by
  decide +kernel
theorem c2022tl_closed : every (GhostNGram.checkLocal c2022M c2022S 1) c2022tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c2022tll c2022tlr (by decide +kernel) c2022tll_closed c2022tlr_closed
theorem c2022trl_closed : every (GhostNGram.checkLocal c2022M c2022S 1) c2022trl.values = true := by
  decide +kernel
theorem c2022trr_closed : every (GhostNGram.checkLocal c2022M c2022S 1) c2022trr.values = true := by
  decide +kernel
theorem c2022tr_closed : every (GhostNGram.checkLocal c2022M c2022S 1) c2022tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 51) c2022trl c2022trr (by decide +kernel) c2022trl_closed c2022trr_closed
theorem c2022t_closed : every (GhostNGram.checkLocal c2022M c2022S 1) c2022t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12290) c2022tl c2022tr (by decide +kernel) c2022tl_closed c2022tr_closed
noncomputable def c2022 : VerifiedNonhalting4 := ⟨c2022M,
  GhostNGram.check_neverHalts c2022M c2022S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2022t_closed)⟩
noncomputable def c2023M : Machine 4 := unpackMachine4 4589901217
noncomputable def c2023tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc43f1cfc40f100c0c30f0c30f1
noncomputable def c2023tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfff73fd3ff7cfd03f70fd33f43fd
noncomputable def c2023tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c2023tll c2023tlr
noncomputable def c2023tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff3fccf3f3fc0ff0ccc0f333fffecff8ffe33fb03e30fb0fef3f8c33
noncomputable def c2023t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12290) c2023tl c2023tr
noncomputable def c2023S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2023t⟩
theorem c2023tll_closed : every (GhostNGram.checkLocal c2023M c2023S 1) c2023tll.values = true := by
  decide +kernel
theorem c2023tlr_closed : every (GhostNGram.checkLocal c2023M c2023S 1) c2023tlr.values = true := by
  decide +kernel
theorem c2023tl_closed : every (GhostNGram.checkLocal c2023M c2023S 1) c2023tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c2023tll c2023tlr (by decide +kernel) c2023tll_closed c2023tlr_closed
theorem c2023tr_closed : every (GhostNGram.checkLocal c2023M c2023S 1) c2023tr.values = true := by
  decide +kernel
theorem c2023t_closed : every (GhostNGram.checkLocal c2023M c2023S 1) c2023t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12290) c2023tl c2023tr (by decide +kernel) c2023tl_closed c2023tr_closed
noncomputable def c2023 : VerifiedNonhalting4 := ⟨c2023M,
  GhostNGram.check_neverHalts c2023M c2023S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2023t_closed)⟩
noncomputable def c2024M : Machine 4 := unpackMachine4 4590061217
noncomputable def c2024tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff1c3c43f1cfc7c3100c3c3030c40f1
noncomputable def c2024tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xffdf3f43fdcff70fd30f7c3d03f4cfd
noncomputable def c2024tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c2024tll c2024tlr
noncomputable def c2024trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xffe33fbcfecff8c3ec00bc02c0fb0fe
noncomputable def c2024trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3fccf3f3fc0f30cfc33303cccf
noncomputable def c2024tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16382) c2024trl c2024trr
noncomputable def c2024t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c2024tl c2024tr
noncomputable def c2024S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2024t⟩
theorem c2024tll_closed : every (GhostNGram.checkLocal c2024M c2024S 1) c2024tll.values = true := by
  decide +kernel
theorem c2024tlr_closed : every (GhostNGram.checkLocal c2024M c2024S 1) c2024tlr.values = true := by
  decide +kernel
theorem c2024tl_closed : every (GhostNGram.checkLocal c2024M c2024S 1) c2024tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c2024tll c2024tlr (by decide +kernel) c2024tll_closed c2024tlr_closed
theorem c2024trl_closed : every (GhostNGram.checkLocal c2024M c2024S 1) c2024trl.values = true := by
  decide +kernel
theorem c2024trr_closed : every (GhostNGram.checkLocal c2024M c2024S 1) c2024trr.values = true := by
  decide +kernel
theorem c2024tr_closed : every (GhostNGram.checkLocal c2024M c2024S 1) c2024tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16382) c2024trl c2024trr (by decide +kernel) c2024trl_closed c2024trr_closed
theorem c2024t_closed : every (GhostNGram.checkLocal c2024M c2024S 1) c2024t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c2024tl c2024tr (by decide +kernel) c2024tl_closed c2024tr_closed
noncomputable def c2024 : VerifiedNonhalting4 := ⟨c2024M,
  GhostNGram.check_neverHalts c2024M c2024S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2024t_closed)⟩
noncomputable def c2025M : Machine 4 := unpackMachine4 4590221217
noncomputable def c2025tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffc73f13fc70f100c3c3003c43f1
noncomputable def c2025tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf00b0023008ffdf3f43fdcff7ffd
noncomputable def c2025tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c2025tll c2025tlr
noncomputable def c2025trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffbcfecffb0fec0f8c3ef0f8cfe
noncomputable def c2025trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3fccf3f3fc0f30cfc33303cccf
noncomputable def c2025tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16382) c2025trl c2025trr
noncomputable def c2025t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c2025tl c2025tr
noncomputable def c2025S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2025t⟩
theorem c2025tll_closed : every (GhostNGram.checkLocal c2025M c2025S 1) c2025tll.values = true := by
  decide +kernel
theorem c2025tlr_closed : every (GhostNGram.checkLocal c2025M c2025S 1) c2025tlr.values = true := by
  decide +kernel
theorem c2025tl_closed : every (GhostNGram.checkLocal c2025M c2025S 1) c2025tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c2025tll c2025tlr (by decide +kernel) c2025tll_closed c2025tlr_closed
theorem c2025trl_closed : every (GhostNGram.checkLocal c2025M c2025S 1) c2025trl.values = true := by
  decide +kernel
theorem c2025trr_closed : every (GhostNGram.checkLocal c2025M c2025S 1) c2025trr.values = true := by
  decide +kernel
theorem c2025tr_closed : every (GhostNGram.checkLocal c2025M c2025S 1) c2025tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16382) c2025trl c2025trr (by decide +kernel) c2025trl_closed c2025trr_closed
theorem c2025t_closed : every (GhostNGram.checkLocal c2025M c2025S 1) c2025t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c2025tl c2025tr (by decide +kernel) c2025tl_closed c2025tr_closed
noncomputable def c2025 : VerifiedNonhalting4 := ⟨c2025M,
  GhostNGram.check_neverHalts c2025M c2025S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2025t_closed)⟩
noncomputable def c2026M : Machine 4 := unpackMachine4 4590381217
noncomputable def c2026tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30023ff7ffd0ff4cfdf3f73fd3fc43f1cfc40f100c3c30c3c7ff1
noncomputable def c2026tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fcff33cfcff03fc33303cccffffb3fe3ff8cfe30fb0fef3f8c33
noncomputable def c2026t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12350) c2026tl c2026tr
noncomputable def c2026S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2026t⟩
theorem c2026tl_closed : every (GhostNGram.checkLocal c2026M c2026S 1) c2026tl.values = true := by
  decide +kernel
theorem c2026tr_closed : every (GhostNGram.checkLocal c2026M c2026S 1) c2026tr.values = true := by
  decide +kernel
theorem c2026t_closed : every (GhostNGram.checkLocal c2026M c2026S 1) c2026t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12350) c2026tl c2026tr (by decide +kernel) c2026tl_closed c2026tr_closed
noncomputable def c2026 : VerifiedNonhalting4 := ⟨c2026M,
  GhostNGram.check_neverHalts c2026M c2026S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2026t_closed)⟩
noncomputable def c2027M : Machine 4 := unpackMachine4 4590701217
noncomputable def c2027tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc43f1cfc40f100c0c30f0c30f1
noncomputable def c2027tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfff73fd3ff7cfd03f70fd33f43fd
noncomputable def c2027tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c2027tll c2027tlr
noncomputable def c2027tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff3fccf3f3fc0ff0ccc0f333fffecff8ffe33fb03e30fb0fef3f8c33
noncomputable def c2027t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c2027tl c2027tr
noncomputable def c2027S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2027t⟩
theorem c2027tll_closed : every (GhostNGram.checkLocal c2027M c2027S 1) c2027tll.values = true := by
  decide +kernel
theorem c2027tlr_closed : every (GhostNGram.checkLocal c2027M c2027S 1) c2027tlr.values = true := by
  decide +kernel
theorem c2027tl_closed : every (GhostNGram.checkLocal c2027M c2027S 1) c2027tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c2027tll c2027tlr (by decide +kernel) c2027tll_closed c2027tlr_closed
theorem c2027tr_closed : every (GhostNGram.checkLocal c2027M c2027S 1) c2027tr.values = true := by
  decide +kernel
theorem c2027t_closed : every (GhostNGram.checkLocal c2027M c2027S 1) c2027t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c2027tl c2027tr (by decide +kernel) c2027tl_closed c2027tr_closed
noncomputable def c2027 : VerifiedNonhalting4 := ⟨c2027M,
  GhostNGram.check_neverHalts c2027M c2027S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2027t_closed)⟩
noncomputable def c2028M : Machine 4 := unpackMachine4 4590861217
noncomputable def c2028tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfc70f10fc7c3100c3c3030c40f1
noncomputable def c2028tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0c8ffdfff43fdffc4cfdf3f73fd
noncomputable def c2028tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c2028tll c2028tlr
noncomputable def c2028tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff3fccf3f3fc0ff0ccc0f333fffecff8ffe33fb03e30fb0fef3f8c33
noncomputable def c2028t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c2028tl c2028tr
noncomputable def c2028S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2028t⟩
theorem c2028tll_closed : every (GhostNGram.checkLocal c2028M c2028S 1) c2028tll.values = true := by
  decide +kernel
theorem c2028tlr_closed : every (GhostNGram.checkLocal c2028M c2028S 1) c2028tlr.values = true := by
  decide +kernel
theorem c2028tl_closed : every (GhostNGram.checkLocal c2028M c2028S 1) c2028tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c2028tll c2028tlr (by decide +kernel) c2028tll_closed c2028tlr_closed
theorem c2028tr_closed : every (GhostNGram.checkLocal c2028M c2028S 1) c2028tr.values = true := by
  decide +kernel
theorem c2028t_closed : every (GhostNGram.checkLocal c2028M c2028S 1) c2028t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c2028tl c2028tr (by decide +kernel) c2028tl_closed c2028tr_closed
noncomputable def c2028 : VerifiedNonhalting4 := ⟨c2028M,
  GhostNGram.check_neverHalts c2028M c2028S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2028t_closed)⟩
noncomputable def c2029M : Machine 4 := unpackMachine4 4591021217
noncomputable def c2029tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x30cbffdc0cb3fdf3f43fd3ff7ff1cfc4ff1c3c4030f0c00f10fc4cfd
noncomputable def c2029tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff3fccf3f3fc0ff0ccc0f333fffecff8ffe33fb03e30fb0fef3f8c33
noncomputable def c2029t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c2029tl c2029tr
noncomputable def c2029S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2029t⟩
theorem c2029tl_closed : every (GhostNGram.checkLocal c2029M c2029S 1) c2029tl.values = true := by
  decide +kernel
theorem c2029tr_closed : every (GhostNGram.checkLocal c2029M c2029S 1) c2029tr.values = true := by
  decide +kernel
theorem c2029t_closed : every (GhostNGram.checkLocal c2029M c2029S 1) c2029t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c2029tl c2029tr (by decide +kernel) c2029tl_closed c2029tr_closed
noncomputable def c2029 : VerifiedNonhalting4 := ⟨c2029M,
  GhostNGram.check_neverHalts c2029M c2029S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2029t_closed)⟩
noncomputable def c2030M : Machine 4 := unpackMachine4 4591181217
noncomputable def c2030tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30323ff7ffd0ff4cfdf3f73fd3fc43f1cfc40f100c3c30c3c7ff1
noncomputable def c2030tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fcff33cfcff03fc33303cccffffb3fe3ff8cfe30fb0fef3f8c33
noncomputable def c2030t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12350) c2030tl c2030tr
noncomputable def c2030S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2030t⟩
theorem c2030tl_closed : every (GhostNGram.checkLocal c2030M c2030S 1) c2030tl.values = true := by
  decide +kernel
theorem c2030tr_closed : every (GhostNGram.checkLocal c2030M c2030S 1) c2030tr.values = true := by
  decide +kernel
theorem c2030t_closed : every (GhostNGram.checkLocal c2030M c2030S 1) c2030t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12350) c2030tl c2030tr (by decide +kernel) c2030tl_closed c2030tr_closed
noncomputable def c2030 : VerifiedNonhalting4 := ⟨c2030M,
  GhostNGram.check_neverHalts c2030M c2030S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2030t_closed)⟩
noncomputable def c2031M : Machine 4 := unpackMachine4 4591501217
noncomputable def c2031tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfff73fd3ff7cfdffc4cfd0ff73f1c3c43f1f3c0030f0c0cf003c4ff1
noncomputable def c2031tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff3fccf3f3fc0ff0ccc0f333fffecff8ffe33fb03e30fb0fef3f8c33
noncomputable def c2031t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c2031tl c2031tr
noncomputable def c2031S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2031t⟩
theorem c2031tl_closed : every (GhostNGram.checkLocal c2031M c2031S 1) c2031tl.values = true := by
  decide +kernel
theorem c2031tr_closed : every (GhostNGram.checkLocal c2031M c2031S 1) c2031tr.values = true := by
  decide +kernel
theorem c2031t_closed : every (GhostNGram.checkLocal c2031M c2031S 1) c2031t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c2031tl c2031tr (by decide +kernel) c2031tl_closed c2031tr_closed
noncomputable def c2031 : VerifiedNonhalting4 := ⟨c2031M,
  GhostNGram.check_neverHalts c2031M c2031S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2031t_closed)⟩
noncomputable def c2032M : Machine 4 := unpackMachine4 4591661217
noncomputable def c2032tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfc7cf10fc70f100c3c3003c4cf1
noncomputable def c2032tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0c8ffdfff43fdffc4cfdf3f73fd
noncomputable def c2032tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c2032tll c2032tlr
noncomputable def c2032tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff3fccf3f3fc0ff0ccc0f333fffecff8ffe33f8c3ef0fb0fef3f8c33
noncomputable def c2032t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12350) c2032tl c2032tr
noncomputable def c2032S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2032t⟩
theorem c2032tll_closed : every (GhostNGram.checkLocal c2032M c2032S 1) c2032tll.values = true := by
  decide +kernel
theorem c2032tlr_closed : every (GhostNGram.checkLocal c2032M c2032S 1) c2032tlr.values = true := by
  decide +kernel
theorem c2032tl_closed : every (GhostNGram.checkLocal c2032M c2032S 1) c2032tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c2032tll c2032tlr (by decide +kernel) c2032tll_closed c2032tlr_closed
theorem c2032tr_closed : every (GhostNGram.checkLocal c2032M c2032S 1) c2032tr.values = true := by
  decide +kernel
theorem c2032t_closed : every (GhostNGram.checkLocal c2032M c2032S 1) c2032t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12350) c2032tl c2032tr (by decide +kernel) c2032tl_closed c2032tr_closed
noncomputable def c2032 : VerifiedNonhalting4 := ⟨c2032M,
  GhostNGram.check_neverHalts c2032M c2032S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2032t_closed)⟩
noncomputable def c2033M : Machine 4 := unpackMachine4 4591821217
noncomputable def c2033tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffc73f13fc70f100c3c3003c43f1
noncomputable def c2033tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3cb03233c8ffdf3f43fdcff7ffd
noncomputable def c2033tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c2033tll c2033tlr
noncomputable def c2033tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff3fccf3f3fc0ff0ccc0f333fffecff8ffef3f8c3ec3f8cfe0ff8c33
noncomputable def c2033t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12350) c2033tl c2033tr
noncomputable def c2033S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2033t⟩
theorem c2033tll_closed : every (GhostNGram.checkLocal c2033M c2033S 1) c2033tll.values = true := by
  decide +kernel
theorem c2033tlr_closed : every (GhostNGram.checkLocal c2033M c2033S 1) c2033tlr.values = true := by
  decide +kernel
theorem c2033tl_closed : every (GhostNGram.checkLocal c2033M c2033S 1) c2033tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c2033tll c2033tlr (by decide +kernel) c2033tll_closed c2033tlr_closed
theorem c2033tr_closed : every (GhostNGram.checkLocal c2033M c2033S 1) c2033tr.values = true := by
  decide +kernel
theorem c2033t_closed : every (GhostNGram.checkLocal c2033M c2033S 1) c2033t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12350) c2033tl c2033tr (by decide +kernel) c2033tl_closed c2033tr_closed
noncomputable def c2033 : VerifiedNonhalting4 := ⟨c2033M,
  GhostNGram.check_neverHalts c2033M c2033S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2033t_closed)⟩
noncomputable def c2034M : Machine 4 := unpackMachine4 5868941217
noncomputable def c2034tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc43f1cfc40f100c0c30f0c30f1
noncomputable def c2034tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfff73fd3ff7cfd03f70fd33f43fd
noncomputable def c2034tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c2034tll c2034tlr
noncomputable def c2034tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff3c3cfcf3f0cff03c0cff33c00fc0cfc33fff8cfef3f8ffe00cf00f
noncomputable def c2034t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c2034tl c2034tr
noncomputable def c2034S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2034t⟩
theorem c2034tll_closed : every (GhostNGram.checkLocal c2034M c2034S 1) c2034tll.values = true := by
  decide +kernel
theorem c2034tlr_closed : every (GhostNGram.checkLocal c2034M c2034S 1) c2034tlr.values = true := by
  decide +kernel
theorem c2034tl_closed : every (GhostNGram.checkLocal c2034M c2034S 1) c2034tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c2034tll c2034tlr (by decide +kernel) c2034tll_closed c2034tlr_closed
theorem c2034tr_closed : every (GhostNGram.checkLocal c2034M c2034S 1) c2034tr.values = true := by
  decide +kernel
theorem c2034t_closed : every (GhostNGram.checkLocal c2034M c2034S 1) c2034t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c2034tl c2034tr (by decide +kernel) c2034tl_closed c2034tr_closed
noncomputable def c2034 : VerifiedNonhalting4 := ⟨c2034M,
  GhostNGram.check_neverHalts c2034M c2034S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2034t_closed)⟩
noncomputable def c2035M : Machine 4 := unpackMachine4 8428941357
noncomputable def c2035tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f0c3033c0c3c33cf000c3c30fcc3ff0
noncomputable def c2035tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcf7c3d3cf403dff300f10fc4c3d
noncomputable def c2035tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15564) c2035tll c2035tlr
noncomputable def c2035trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33f8c3e3cf8ffd33f7cfd0ff7ffd
noncomputable def c2035trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3ff0ff33fff3f0cff33f3cfc0f
noncomputable def c2035tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4094) c2035trl c2035trr
noncomputable def c2035t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c2035tl c2035tr
noncomputable def c2035S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2035t⟩
theorem c2035tll_closed : every (GhostNGram.checkLocal c2035M c2035S 1) c2035tll.values = true := by
  decide +kernel
theorem c2035tlr_closed : every (GhostNGram.checkLocal c2035M c2035S 1) c2035tlr.values = true := by
  decide +kernel
theorem c2035tl_closed : every (GhostNGram.checkLocal c2035M c2035S 1) c2035tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15564) c2035tll c2035tlr (by decide +kernel) c2035tll_closed c2035tlr_closed
theorem c2035trl_closed : every (GhostNGram.checkLocal c2035M c2035S 1) c2035trl.values = true := by
  decide +kernel
theorem c2035trr_closed : every (GhostNGram.checkLocal c2035M c2035S 1) c2035trr.values = true := by
  decide +kernel
theorem c2035tr_closed : every (GhostNGram.checkLocal c2035M c2035S 1) c2035tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4094) c2035trl c2035trr (by decide +kernel) c2035trl_closed c2035trr_closed
theorem c2035t_closed : every (GhostNGram.checkLocal c2035M c2035S 1) c2035t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c2035tl c2035tr (by decide +kernel) c2035tl_closed c2035tr_closed
noncomputable def c2035 : VerifiedNonhalting4 := ⟨c2035M,
  GhostNGram.check_neverHalts c2035M c2035S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2035t_closed)⟩
noncomputable def c2036M : Machine 4 := unpackMachine4 8428941377
noncomputable def c2036tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c30c0cf033cf000c3c30fcc3ff0
noncomputable def c2036tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ff7cfd0ff43f1f333fcc03c4cfd
noncomputable def c2036tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16140) c2036tll c2036tlr
noncomputable def c2036trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30cccfe3ff8f3e00f8c3ef0fbf3e
noncomputable def c2036trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3ff0ff33fff33ccff33f3cfc0f
noncomputable def c2036tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15411) c2036trl c2036trr
noncomputable def c2036t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c2036tl c2036tr
noncomputable def c2036S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2036t⟩
theorem c2036tll_closed : every (GhostNGram.checkLocal c2036M c2036S 1) c2036tll.values = true := by
  decide +kernel
theorem c2036tlr_closed : every (GhostNGram.checkLocal c2036M c2036S 1) c2036tlr.values = true := by
  decide +kernel
theorem c2036tl_closed : every (GhostNGram.checkLocal c2036M c2036S 1) c2036tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16140) c2036tll c2036tlr (by decide +kernel) c2036tll_closed c2036tlr_closed
theorem c2036trl_closed : every (GhostNGram.checkLocal c2036M c2036S 1) c2036trl.values = true := by
  decide +kernel
theorem c2036trr_closed : every (GhostNGram.checkLocal c2036M c2036S 1) c2036trr.values = true := by
  decide +kernel
theorem c2036tr_closed : every (GhostNGram.checkLocal c2036M c2036S 1) c2036tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15411) c2036trl c2036trr (by decide +kernel) c2036trl_closed c2036trr_closed
theorem c2036t_closed : every (GhostNGram.checkLocal c2036M c2036S 1) c2036t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c2036tl c2036tr (by decide +kernel) c2036tl_closed c2036tr_closed
noncomputable def c2036 : VerifiedNonhalting4 := ⟨c2036M,
  GhostNGram.check_neverHalts c2036M c2036S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2036t_closed)⟩
noncomputable def c2037M : Machine 4 := unpackMachine4 9708941217
noncomputable def c2037tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c7fcf0fcfc3fff0fccc3ff30000c3f030ff0c3f0f0
noncomputable def c2037tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcff4f0fd033f4fcfd0ccf43f3d03fc4303d0f0f400fd
noncomputable def c2037tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1009) c2037tll c2037tlr
noncomputable def c2037trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c0cc3cfe0cff83ffe0c0f83c3e03ff43ffd3fff430fe
noncomputable def c2037trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3ff3cf0cf3f33cf3cf3f03cf30f3ccccff333c03cff0f
noncomputable def c2037tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64563) c2037trl c2037trr
noncomputable def c2037t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62461) c2037tl c2037tr
noncomputable def c2037S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c2037t⟩
theorem c2037tll_closed : every (GhostNGram.checkLocal c2037M c2037S 2) c2037tll.values = true := by
  decide +kernel
theorem c2037tlr_closed : every (GhostNGram.checkLocal c2037M c2037S 2) c2037tlr.values = true := by
  decide +kernel
theorem c2037tl_closed : every (GhostNGram.checkLocal c2037M c2037S 2) c2037tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1009) c2037tll c2037tlr (by decide +kernel) c2037tll_closed c2037tlr_closed
theorem c2037trl_closed : every (GhostNGram.checkLocal c2037M c2037S 2) c2037trl.values = true := by
  decide +kernel
theorem c2037trr_closed : every (GhostNGram.checkLocal c2037M c2037S 2) c2037trr.values = true := by
  decide +kernel
theorem c2037tr_closed : every (GhostNGram.checkLocal c2037M c2037S 2) c2037tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64563) c2037trl c2037trr (by decide +kernel) c2037trl_closed c2037trr_closed
theorem c2037t_closed : every (GhostNGram.checkLocal c2037M c2037S 2) c2037t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62461) c2037tl c2037tr (by decide +kernel) c2037tl_closed c2037tr_closed
noncomputable def c2037 : VerifiedNonhalting4 := ⟨c2037M,
  GhostNGram.check_neverHalts c2037M c2037S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2037t_closed)⟩
noncomputable def c2038M : Machine 4 := unpackMachine4 10988941257
noncomputable def c2038tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x3ee5e540003fb97950000000ca04000772f281dfe00001235bbf80038742effdcbe1d1b53800018000000000600ab380001802efe000e1d1bbff72f874
noncomputable def c2038tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x2effdccdb05bbff7336c1dfe0fee66f4bbf80096c16efe0025b04bbfbfb97b56efefee5ed4bbf8fb97b5fb6a000fa74002807dcad6efe3ee5ed77f80fb99bd
noncomputable def c2038tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22951247517) c2038tll c2038tlr
noncomputable def c2038trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xa3edb75b7f68fb6dd6000afee6afb7f68fb9acedfdafee6b38002800058edfda0002a9805df72fefd000b97f73b77f6e5fdcedfb77dcbfbf40028fb9abe
noncomputable def c2038trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x5ae5fdb67fb6b97f6d9fedde5fdfdb016a01f6d9feda807db67017601f7f6fedd807dfdbdfdafedb7580558000383fb6a0000e0c05de5fdfdb
noncomputable def c2038tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 737897942) c2038trl c2038trr
noncomputable def c2038t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3845741075669) c2038tl c2038tr
noncomputable def c2038S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x197f403ebfb91f73dcbc0018000), (unpackWindows 9 3 5 0x377f2efff6ec05dfdb5dfda02ac0028000), c2038t⟩
theorem c2038tll_closed : every (GhostNGram.checkLocal c2038M c2038S 2) c2038tll.values = true := by
  decide +kernel
theorem c2038tlr_closed : every (GhostNGram.checkLocal c2038M c2038S 2) c2038tlr.values = true := by
  decide +kernel
theorem c2038tl_closed : every (GhostNGram.checkLocal c2038M c2038S 2) c2038tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22951247517) c2038tll c2038tlr (by decide +kernel) c2038tll_closed c2038tlr_closed
theorem c2038trl_closed : every (GhostNGram.checkLocal c2038M c2038S 2) c2038trl.values = true := by
  decide +kernel
theorem c2038trr_closed : every (GhostNGram.checkLocal c2038M c2038S 2) c2038trr.values = true := by
  decide +kernel
theorem c2038tr_closed : every (GhostNGram.checkLocal c2038M c2038S 2) c2038tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 737897942) c2038trl c2038trr (by decide +kernel) c2038trl_closed c2038trr_closed
theorem c2038t_closed : every (GhostNGram.checkLocal c2038M c2038S 2) c2038t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3845741075669) c2038tl c2038tr (by decide +kernel) c2038tl_closed c2038tr_closed
noncomputable def c2038 : VerifiedNonhalting4 := ⟨c2038M,
  GhostNGram.check_neverHalts c2038M c2038S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2038t_closed)⟩
noncomputable def c2039M : Machine 4 := unpackMachine4 10988941397
noncomputable def c2039tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf333c0cfc33cf000c3c30fcc3ff0
noncomputable def c2039tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf8ffdfff7cfd03c43f133f43fd
noncomputable def c2039tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16332) c2039tll c2039tlr
noncomputable def c2039trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cccc33f0cccfef0f8f3efcf8ffe
noncomputable def c2039trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3ff0ff33fc0ff3cfff3303cf0f
noncomputable def c2039tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16179) c2039trl c2039trr
noncomputable def c2039t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c2039tl c2039tr
noncomputable def c2039S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2039t⟩
theorem c2039tll_closed : every (GhostNGram.checkLocal c2039M c2039S 1) c2039tll.values = true := by
  decide +kernel
theorem c2039tlr_closed : every (GhostNGram.checkLocal c2039M c2039S 1) c2039tlr.values = true := by
  decide +kernel
theorem c2039tl_closed : every (GhostNGram.checkLocal c2039M c2039S 1) c2039tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16332) c2039tll c2039tlr (by decide +kernel) c2039tll_closed c2039tlr_closed
theorem c2039trl_closed : every (GhostNGram.checkLocal c2039M c2039S 1) c2039trl.values = true := by
  decide +kernel
theorem c2039trr_closed : every (GhostNGram.checkLocal c2039M c2039S 1) c2039trr.values = true := by
  decide +kernel
theorem c2039tr_closed : every (GhostNGram.checkLocal c2039M c2039S 1) c2039tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16179) c2039trl c2039trr (by decide +kernel) c2039trl_closed c2039trr_closed
theorem c2039t_closed : every (GhostNGram.checkLocal c2039M c2039S 1) c2039t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c2039tl c2039tr (by decide +kernel) c2039tl_closed c2039tr_closed
noncomputable def c2039 : VerifiedNonhalting4 := ⟨c2039M,
  GhostNGram.check_neverHalts c2039M c2039S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2039t_closed)⟩
noncomputable def c2040M : Machine 4 := unpackMachine4 10988941457
noncomputable def c2040tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x37f8800048d2eff39b63d000000032810001dcbca04bbf812d8f400000000600ab380001802efe000e3d0bbfa66d8f4
noncomputable def c2040tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xbbf81336c5dfe299ce6d77f8ce739b52efe0025b177f880099b50000dee5e540558003e9d000a01f72b77f881339b5
noncomputable def c2040tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 16488341) c2040tll c2040tlr
noncomputable def c2040trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2b7b9abe017739b7bf4002800058e000a3ee6af805d812defd2eff39cdb14002a5bdced000b36f73b405da66defd
noncomputable def c2040trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x16b36f6d9c05a807db67016a96f6d9c05da5bdfdb000adedb7580558000383017601f7f6c05dcdbdfdb
noncomputable def c2040tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 687566294) c2040trl c2040trr
noncomputable def c2040t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 807359952581) c2040tl c2040tr
noncomputable def c2040S : GhostNGram.Certificate 4 := ⟨(unpackWindows 14 3 5 0x26dea5bd00fadee47dcce734ce604ce736a66d025a00240018000), (unpackWindows 5 3 5 0x177f017602ac0028000), c2040t⟩
theorem c2040tll_closed : every (GhostNGram.checkLocal c2040M c2040S 2) c2040tll.values = true := by
  decide +kernel
theorem c2040tlr_closed : every (GhostNGram.checkLocal c2040M c2040S 2) c2040tlr.values = true := by
  decide +kernel
theorem c2040tl_closed : every (GhostNGram.checkLocal c2040M c2040S 2) c2040tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 16488341) c2040tll c2040tlr (by decide +kernel) c2040tll_closed c2040tlr_closed
theorem c2040trl_closed : every (GhostNGram.checkLocal c2040M c2040S 2) c2040trl.values = true := by
  decide +kernel
theorem c2040trr_closed : every (GhostNGram.checkLocal c2040M c2040S 2) c2040trr.values = true := by
  decide +kernel
theorem c2040tr_closed : every (GhostNGram.checkLocal c2040M c2040S 2) c2040tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 687566294) c2040trl c2040trr (by decide +kernel) c2040trl_closed c2040trr_closed
theorem c2040t_closed : every (GhostNGram.checkLocal c2040M c2040S 2) c2040t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 807359952581) c2040tl c2040tr (by decide +kernel) c2040tl_closed c2040tr_closed
noncomputable def c2040 : VerifiedNonhalting4 := ⟨c2040M,
  GhostNGram.check_neverHalts c2040M c2040S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2040t_closed)⟩
noncomputable def c2041M : Machine 4 := unpackMachine4 10988941477
noncomputable def c2041tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x3cd5a55f7de6ab7e40000000ca0400066ad2812df6000df91f7d80037e400000000600a9380001807a4e0000600b7de6ab7e4
noncomputable def c2041tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xbedf55e6b74b7daf355bd7df6bcd56f4002d579addbede01e6a94b7d8f355bd0152000f2776f48003c9d000a01e6a95f7d8f355bd
noncomputable def c2041tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 49501845) c2041tll c2041tlr
noncomputable def c2041trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xabccaf18002af358b6000a3ccaf1afb78f32bc6bede3cd62bafb7af358aedbef9aaf3b4002800048ebede00012380028f358b6
noncomputable def c2041trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xdbe355e655c0588079957dbe201e655c058d579957dbee01e772c05bd579dcb01520000e0f6f48000383016e01e772f6fbd579dcb
noncomputable def c2041tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3279122803654) c2041trl c2041trr
noncomputable def c2041t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 24669502701) c2041tl c2041tr
noncomputable def c2041S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x155e403caf351e6b9aac0018000), (unpackWindows 9 3 5 0x3efb2df7b7dc05bdf6fdbd202a40028000), c2041t⟩
theorem c2041tll_closed : every (GhostNGram.checkLocal c2041M c2041S 2) c2041tll.values = true := by
  decide +kernel
theorem c2041tlr_closed : every (GhostNGram.checkLocal c2041M c2041S 2) c2041tlr.values = true := by
  decide +kernel
theorem c2041tl_closed : every (GhostNGram.checkLocal c2041M c2041S 2) c2041tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 49501845) c2041tll c2041tlr (by decide +kernel) c2041tll_closed c2041tlr_closed
theorem c2041trl_closed : every (GhostNGram.checkLocal c2041M c2041S 2) c2041trl.values = true := by
  decide +kernel
theorem c2041trr_closed : every (GhostNGram.checkLocal c2041M c2041S 2) c2041trr.values = true := by
  decide +kernel
theorem c2041tr_closed : every (GhostNGram.checkLocal c2041M c2041S 2) c2041tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3279122803654) c2041trl c2041trr (by decide +kernel) c2041trl_closed c2041trr_closed
theorem c2041t_closed : every (GhostNGram.checkLocal c2041M c2041S 2) c2041t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 24669502701) c2041tl c2041tr (by decide +kernel) c2041tl_closed c2041tr_closed
noncomputable def c2041 : VerifiedNonhalting4 := ⟨c2041M,
  GhostNGram.check_neverHalts c2041M c2041S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2041t_closed)⟩
noncomputable def c2042M : Machine 4 := unpackMachine4 10988941597
noncomputable def c2042tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30fbc3e3ff7cfd0ff7ffd0fc7ffc03c7c3c00c3c30f3f0cfd
noncomputable def c2042tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f3ffcf333fff3f03fccff3cfc3333cccfe3cfbf3e3ff8ff3
noncomputable def c2042t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 830) c2042tl c2042tr
noncomputable def c2042S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2042t⟩
theorem c2042tl_closed : every (GhostNGram.checkLocal c2042M c2042S 1) c2042tl.values = true := by
  decide +kernel
theorem c2042tr_closed : every (GhostNGram.checkLocal c2042M c2042S 1) c2042tr.values = true := by
  decide +kernel
theorem c2042t_closed : every (GhostNGram.checkLocal c2042M c2042S 1) c2042t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 830) c2042tl c2042tr (by decide +kernel) c2042tl_closed c2042tr_closed
noncomputable def c2042 : VerifiedNonhalting4 := ⟨c2042M,
  GhostNGram.check_neverHalts c2042M c2042S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2042t_closed)⟩
noncomputable def c2043M : Machine 4 := unpackMachine4 12268941217
noncomputable def c2043tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f3f0fffc3ff30fc3c3fcf00f0c3fc30000c03030fc0c3f330
noncomputable def c2043tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xfffd0c0f8f3fd03ff43ffd3c3f4fcfd00fc40ff1003f433fd
noncomputable def c2043tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c2043tll c2043tlr
noncomputable def c2043trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf0c03cfc333ccccff330fff800330c3f83cfe0cff8f033
noncomputable def c2043trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf3cf3ff3cff0f3c33cfccf0cc3cf30f0303c3c0f3f03c3f0f
noncomputable def c2043tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61455) c2043trl c2043trr
noncomputable def c2043t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15422) c2043tl c2043tr
noncomputable def c2043S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c2043t⟩
theorem c2043tll_closed : every (GhostNGram.checkLocal c2043M c2043S 2) c2043tll.values = true := by
  decide +kernel
theorem c2043tlr_closed : every (GhostNGram.checkLocal c2043M c2043S 2) c2043tlr.values = true := by
  decide +kernel
theorem c2043tl_closed : every (GhostNGram.checkLocal c2043M c2043S 2) c2043tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c2043tll c2043tlr (by decide +kernel) c2043tll_closed c2043tlr_closed
theorem c2043trl_closed : every (GhostNGram.checkLocal c2043M c2043S 2) c2043trl.values = true := by
  decide +kernel
theorem c2043trr_closed : every (GhostNGram.checkLocal c2043M c2043S 2) c2043trr.values = true := by
  decide +kernel
theorem c2043tr_closed : every (GhostNGram.checkLocal c2043M c2043S 2) c2043tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61455) c2043trl c2043trr (by decide +kernel) c2043trl_closed c2043trr_closed
theorem c2043t_closed : every (GhostNGram.checkLocal c2043M c2043S 2) c2043t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15422) c2043tl c2043tr (by decide +kernel) c2043tl_closed c2043tr_closed
noncomputable def c2043 : VerifiedNonhalting4 := ⟨c2043M,
  GhostNGram.check_neverHalts c2043M c2043S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2043t_closed)⟩
noncomputable def c2044M : Machine 4 := unpackMachine4 14828941257
noncomputable def c2044tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x1bcbca04000772f2812d6fdcbe1d1b5bf72f8740000000ca05b5b800386c2d6fbcbe1d1b53800018000000000600ab380001802d6e000e1b1b5bef2f874
noncomputable def c2044tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2b780f799bdade0fee66f5b5b8f797b52d6efee5ed5b5bbfb97b5bb6a000f674002807bcad00003de5e540003fb97950156000f674b5b8f797b5
noncomputable def c2044tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2987149755533) c2044tll c2044tlr
noncomputable def c2044trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x16bdcbfb76edaf72feddaddb97f735405aef2feddbb6bbcbfb75b5bf7336c1adda01ef355b5bef336c16d6e0025b04b5bef336c12d6fdccdb04002e5fdcd5
noncomputable def c2044trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x5ae5fdbe7bb6b97f6f9eeda8000383016a01eef9eeda807bbe7adda3de6b3ab76bfb9aceadda0002a980028f79abe000afee6af80558000383
noncomputable def c2044tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 671090062) c2044trl c2044trr
noncomputable def c2044t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 780476126913) c2044tl c2044tr
noncomputable def c2044S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0xcbfa01edfdc8f79ee5fbcbc0018000), (unpackWindows 8 3 5 0x6d6e5adeeda80b5adda02ac0028000), c2044t⟩
theorem c2044tll_closed : every (GhostNGram.checkLocal c2044M c2044S 2) c2044tll.values = true := by
  decide +kernel
theorem c2044tlr_closed : every (GhostNGram.checkLocal c2044M c2044S 2) c2044tlr.values = true := by
  decide +kernel
theorem c2044tl_closed : every (GhostNGram.checkLocal c2044M c2044S 2) c2044tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2987149755533) c2044tll c2044tlr (by decide +kernel) c2044tll_closed c2044tlr_closed
theorem c2044trl_closed : every (GhostNGram.checkLocal c2044M c2044S 2) c2044trl.values = true := by
  decide +kernel
theorem c2044trr_closed : every (GhostNGram.checkLocal c2044M c2044S 2) c2044trr.values = true := by
  decide +kernel
theorem c2044tr_closed : every (GhostNGram.checkLocal c2044M c2044S 2) c2044tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 671090062) c2044trl c2044trr (by decide +kernel) c2044trl_closed c2044trr_closed
theorem c2044t_closed : every (GhostNGram.checkLocal c2044M c2044S 2) c2044t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 780476126913) c2044tl c2044tr (by decide +kernel) c2044tl_closed c2044tr_closed
noncomputable def c2044 : VerifiedNonhalting4 := ⟨c2044M,
  GhostNGram.check_neverHalts c2044M c2044S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2044t_closed)⟩
noncomputable def c2045M : Machine 4 := unpackMachine4 14828941457
noncomputable def c2045tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x1bcbca04b5bce6d8f40000000ca04b5b812d8f400000000600ab380001802d6e000e3b0b5ba66d8f4
noncomputable def c2045tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xade299ce6d6b7880099b5ade204ce6d40558003d9dade200012340000f797950000dee5e54002807bcad
noncomputable def c2045tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 124973697) c2045tll c2045tlr
noncomputable def c2045tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x16b36f6f9c05a807bbe7016a96f6f9c002b7b9abe000a00016380028f79abe01560000e0c05aa66dedd000b36f735405a812dedd2d6f39cdb14b5b80096c52d6e04cdb14b5ba6736c5000a96f735405ace6dedd
noncomputable def c2045t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2987366234549) c2045tl c2045tr
noncomputable def c2045S : GhostNGram.Certificate 4 := ⟨(unpackWindows 14 3 5 0x26dea5bd00f6dee47bcce734ce604ce736a66d025a00240018000), (unpackWindows 5 3 5 0x16b7016a02ac0028000), c2045t⟩
theorem c2045tll_closed : every (GhostNGram.checkLocal c2045M c2045S 2) c2045tll.values = true := by
  decide +kernel
theorem c2045tlr_closed : every (GhostNGram.checkLocal c2045M c2045S 2) c2045tlr.values = true := by
  decide +kernel
theorem c2045tl_closed : every (GhostNGram.checkLocal c2045M c2045S 2) c2045tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 124973697) c2045tll c2045tlr (by decide +kernel) c2045tll_closed c2045tlr_closed
theorem c2045tr_closed : every (GhostNGram.checkLocal c2045M c2045S 2) c2045tr.values = true := by
  decide +kernel
theorem c2045t_closed : every (GhostNGram.checkLocal c2045M c2045S 2) c2045t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2987366234549) c2045tl c2045tr (by decide +kernel) c2045tl_closed c2045tr_closed
noncomputable def c2045 : VerifiedNonhalting4 := ⟨c2045M,
  GhostNGram.check_neverHalts c2045M c2045S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2045t_closed)⟩
noncomputable def c2046M : Machine 4 := unpackMachine4 14828941477
noncomputable def c2046tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xca05f19deab7e42c679aadf91f19e6ab7e42c66000df71f1980037dc00000000600a9380001807a4e0000600b19deab7e4
noncomputable def c2046tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x1f198ef55bd000a01dea963378077aa52c663bd56f40548003b9d00019ab4a040000ef56950000bcd5a566f48003b9d
noncomputable def c2046tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 99275393) c2046tll c2046tlr
noncomputable def c2046trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2337800048e01639aaf3366f8e6abccd000a0001238058deabccd7c66bcd56f4002d579ac58cdf55e6b166f8deabccd
noncomputable def c2046trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x26f8d5799d7016201de75e6f880779d7016355e675c05480003838cdebcd62b80028ef58b6000abcd62da6f48000383
noncomputable def c2046tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2420095539374) c2046trl c2046trr
noncomputable def c2046t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 762808849853) c2046tl c2046tr
noncomputable def c2046S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0xaaf201dd79a8ef5cd577aac0018000), (unpackWindows 9 3 5 0x3e332c6737c4058c66f9bd202a40028000), c2046t⟩
theorem c2046tll_closed : every (GhostNGram.checkLocal c2046M c2046S 2) c2046tll.values = true := by
  decide +kernel
theorem c2046tlr_closed : every (GhostNGram.checkLocal c2046M c2046S 2) c2046tlr.values = true := by
  decide +kernel
theorem c2046tl_closed : every (GhostNGram.checkLocal c2046M c2046S 2) c2046tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 99275393) c2046tll c2046tlr (by decide +kernel) c2046tll_closed c2046tlr_closed
theorem c2046trl_closed : every (GhostNGram.checkLocal c2046M c2046S 2) c2046trl.values = true := by
  decide +kernel
theorem c2046trr_closed : every (GhostNGram.checkLocal c2046M c2046S 2) c2046trr.values = true := by
  decide +kernel
theorem c2046tr_closed : every (GhostNGram.checkLocal c2046M c2046S 2) c2046tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2420095539374) c2046trl c2046trr (by decide +kernel) c2046trl_closed c2046trr_closed
theorem c2046t_closed : every (GhostNGram.checkLocal c2046M c2046S 2) c2046t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 762808849853) c2046tl c2046tr (by decide +kernel) c2046tl_closed c2046tr_closed
noncomputable def c2046 : VerifiedNonhalting4 := ⟨c2046M,
  GhostNGram.check_neverHalts c2046M c2046S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2046t_closed)⟩
noncomputable def c2047M : Machine 4 := unpackMachine4 16108941217
noncomputable def c2047tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfcff7f0fd0cff4f3fd03fc7f03d000c3f030003c4f0fd
noncomputable def c2047tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3fffcf0333c3fcf3ff0c0f833fe0fff4fffdffff43ffe
noncomputable def c2047t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4093) c2047tl c2047tr
noncomputable def c2047S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c2047t⟩
theorem c2047tl_closed : every (GhostNGram.checkLocal c2047M c2047S 2) c2047tl.values = true := by
  decide +kernel
theorem c2047tr_closed : every (GhostNGram.checkLocal c2047M c2047S 2) c2047tr.values = true := by
  decide +kernel
theorem c2047t_closed : every (GhostNGram.checkLocal c2047M c2047S 2) c2047t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4093) c2047tl c2047tr (by decide +kernel) c2047tl_closed c2047tr_closed
noncomputable def c2047 : VerifiedNonhalting4 := ⟨c2047M,
  GhostNGram.check_neverHalts c2047M c2047S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2047t_closed)⟩
noncomputable def c2048M : Machine 4 := unpackMachine4 17389101217
noncomputable def c2048tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fd3ff43f133f7cfd03c4cf100c3030f0c3cf1
noncomputable def c2048tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cffffffffef0cfc3f33fbcfef008c3ef0f8ffe
noncomputable def c2048t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c2048tl c2048tr
noncomputable def c2048S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2048t⟩
theorem c2048tl_closed : every (GhostNGram.checkLocal c2048M c2048S 1) c2048tl.values = true := by
  decide +kernel
theorem c2048tr_closed : every (GhostNGram.checkLocal c2048M c2048S 1) c2048tr.values = true := by
  decide +kernel
theorem c2048t_closed : every (GhostNGram.checkLocal c2048M c2048S 1) c2048t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c2048tl c2048tr (by decide +kernel) c2048tl_closed c2048tr_closed
noncomputable def c2048 : VerifiedNonhalting4 := ⟨c2048M,
  GhostNGram.check_neverHalts c2048M c2048S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2048t_closed)⟩
noncomputable def c2049M : Machine 4 := unpackMachine4 17389261217
noncomputable def c2049tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3fdcff4cfd3fc7ff1f3f70f10fc703100c3c3003c73f1
noncomputable def c2049tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cffffffc333ffbffef0ffc3e33fbc02fff4c0230fbcfe
noncomputable def c2049t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c2049tl c2049tr
noncomputable def c2049S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2049t⟩
theorem c2049tl_closed : every (GhostNGram.checkLocal c2049M c2049S 1) c2049tl.values = true := by
  decide +kernel
theorem c2049tr_closed : every (GhostNGram.checkLocal c2049M c2049S 1) c2049tr.values = true := by
  decide +kernel
theorem c2049t_closed : every (GhostNGram.checkLocal c2049M c2049S 1) c2049t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c2049tl c2049tr (by decide +kernel) c2049tl_closed c2049tr_closed
noncomputable def c2049 : VerifiedNonhalting4 := ⟨c2049M,
  GhostNGram.check_neverHalts c2049M c2049S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2049t_closed)⟩
noncomputable def c2050M : Machine 4 := unpackMachine4 17389421217
noncomputable def c2050tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33fd3ff7cfdffc4cfd0ff43f1cfc40f100c3c30c3c4ff1
noncomputable def c2050tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cffffffc333ffbffef0ffc3e33fbc02000b00230fbcfe
noncomputable def c2050t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c2050tl c2050tr
noncomputable def c2050S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2050t⟩
theorem c2050tl_closed : every (GhostNGram.checkLocal c2050M c2050S 1) c2050tl.values = true := by
  decide +kernel
theorem c2050tr_closed : every (GhostNGram.checkLocal c2050M c2050S 1) c2050tr.values = true := by
  decide +kernel
theorem c2050t_closed : every (GhostNGram.checkLocal c2050M c2050S 1) c2050t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c2050tl c2050tr (by decide +kernel) c2050tl_closed c2050tr_closed
noncomputable def c2050 : VerifiedNonhalting4 := ⟨c2050M,
  GhostNGram.check_neverHalts c2050M c2050S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2050t_closed)⟩
noncomputable def c2051M : Machine 4 := unpackMachine4 17389581217
noncomputable def c2051tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3f43fdc3f7ff103f4cfdcfc70f10fc7c3000c0c3003c4ff1
noncomputable def c2051tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3ffffff0cfffec0cfc3ff3fbc3e33fbc023ff7ffd30f8ffe
noncomputable def c2051t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c2051tl c2051tr
noncomputable def c2051S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2051t⟩
theorem c2051tl_closed : every (GhostNGram.checkLocal c2051M c2051S 1) c2051tl.values = true := by
  decide +kernel
theorem c2051tr_closed : every (GhostNGram.checkLocal c2051M c2051S 1) c2051tr.values = true := by
  decide +kernel
theorem c2051t_closed : every (GhostNGram.checkLocal c2051M c2051S 1) c2051t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c2051tl c2051tr (by decide +kernel) c2051tl_closed c2051tr_closed
noncomputable def c2051 : VerifiedNonhalting4 := ⟨c2051M,
  GhostNGram.check_neverHalts c2051M c2051S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2051t_closed)⟩
noncomputable def c2052M : Machine 4 := unpackMachine4 17390061217
noncomputable def c2052tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fd3ff40fd33f7cfd0fc4c3d00c3c3003c7c3d
noncomputable def c2052tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cffffffffef0cfc3f33fbcfef008c3ef0f8ffe
noncomputable def c2052t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c2052tl c2052tr
noncomputable def c2052S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2052t⟩
theorem c2052tl_closed : every (GhostNGram.checkLocal c2052M c2052S 1) c2052tl.values = true := by
  decide +kernel
theorem c2052tr_closed : every (GhostNGram.checkLocal c2052M c2052S 1) c2052tr.values = true := by
  decide +kernel
theorem c2052t_closed : every (GhostNGram.checkLocal c2052M c2052S 1) c2052t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c2052tl c2052tr (by decide +kernel) c2052tl_closed c2052tr_closed
noncomputable def c2052 : VerifiedNonhalting4 := ⟨c2052M,
  GhostNGram.check_neverHalts c2052M c2052S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2052t_closed)⟩
noncomputable def c2053M : Machine 4 := unpackMachine4 17390221217
noncomputable def c2053tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0083fd3ff7ffd0fc4cfd00c3c3003c7cfd
noncomputable def c2053tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff0cfc3ff3fcffef0f8cfef3fbffe
noncomputable def c2053t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c2053tl c2053tr
noncomputable def c2053S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2053t⟩
theorem c2053tl_closed : every (GhostNGram.checkLocal c2053M c2053S 1) c2053tl.values = true := by
  decide +kernel
theorem c2053tr_closed : every (GhostNGram.checkLocal c2053M c2053S 1) c2053tr.values = true := by
  decide +kernel
theorem c2053t_closed : every (GhostNGram.checkLocal c2053M c2053S 1) c2053t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c2053tl c2053tr (by decide +kernel) c2053tl_closed c2053tr_closed
noncomputable def c2053 : VerifiedNonhalting4 := ⟨c2053M,
  GhostNGram.check_neverHalts c2053M c2053S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2053t_closed)⟩
noncomputable def c2054M : Machine 4 := unpackMachine4 17390381217
noncomputable def c2054tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0083fd3ff7ffd0fc4cfd00c3c3003c7cfd
noncomputable def c2054tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffcc3ff0ffcff3ffbffef0f8cfef3fbc33
noncomputable def c2054t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c2054tl c2054tr
noncomputable def c2054S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2054t⟩
theorem c2054tl_closed : every (GhostNGram.checkLocal c2054M c2054S 1) c2054tl.values = true := by
  decide +kernel
theorem c2054tr_closed : every (GhostNGram.checkLocal c2054M c2054S 1) c2054tr.values = true := by
  decide +kernel
theorem c2054t_closed : every (GhostNGram.checkLocal c2054M c2054S 1) c2054t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c2054tl c2054tr (by decide +kernel) c2054tl_closed c2054tr_closed
noncomputable def c2054 : VerifiedNonhalting4 := ⟨c2054M,
  GhostNGram.check_neverHalts c2054M c2054S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2054t_closed)⟩
noncomputable def c2055M : Machine 4 := unpackMachine4 17390701217
noncomputable def c2055tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0c83fd3ff7ffd0fc4cfd00c3c3003c7cfd
noncomputable def c2055tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff0cfc3ff3fcffef0f8cfef3fbffe
noncomputable def c2055t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c2055tl c2055tr
noncomputable def c2055S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2055t⟩
theorem c2055tl_closed : every (GhostNGram.checkLocal c2055M c2055S 1) c2055tl.values = true := by
  decide +kernel
theorem c2055tr_closed : every (GhostNGram.checkLocal c2055M c2055S 1) c2055tr.values = true := by
  decide +kernel
theorem c2055t_closed : every (GhostNGram.checkLocal c2055M c2055S 1) c2055t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c2055tl c2055tr (by decide +kernel) c2055tl_closed c2055tr_closed
noncomputable def c2055 : VerifiedNonhalting4 := ⟨c2055M,
  GhostNGram.check_neverHalts c2055M c2055S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2055t_closed)⟩
noncomputable def c2056M : Machine 4 := unpackMachine4 17390861217
noncomputable def c2056tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfff7cfd0ff4ffd03c43f100c3c30f0c4cfd
noncomputable def c2056tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffc33f0ffcfff3f8ffe30fbc3e33fbffe
noncomputable def c2056t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c2056tl c2056tr
noncomputable def c2056S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2056t⟩
theorem c2056tl_closed : every (GhostNGram.checkLocal c2056M c2056S 1) c2056tl.values = true := by
  decide +kernel
theorem c2056tr_closed : every (GhostNGram.checkLocal c2056M c2056S 1) c2056tr.values = true := by
  decide +kernel
theorem c2056t_closed : every (GhostNGram.checkLocal c2056M c2056S 1) c2056t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c2056tl c2056tr (by decide +kernel) c2056tl_closed c2056tr_closed
noncomputable def c2056 : VerifiedNonhalting4 := ⟨c2056M,
  GhostNGram.check_neverHalts c2056M c2056S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2056t_closed)⟩
noncomputable def c2057M : Machine 4 := unpackMachine4 17391021217
noncomputable def c2057tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0c83fd3ff7ffd0fc4cfd00c3c3003c7cfd
noncomputable def c2057tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff0cfc3ff3fcffef0f8cfef3fbffe
noncomputable def c2057t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c2057tl c2057tr
noncomputable def c2057S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2057t⟩
theorem c2057tl_closed : every (GhostNGram.checkLocal c2057M c2057S 1) c2057tl.values = true := by
  decide +kernel
theorem c2057tr_closed : every (GhostNGram.checkLocal c2057M c2057S 1) c2057tr.values = true := by
  decide +kernel
theorem c2057t_closed : every (GhostNGram.checkLocal c2057M c2057S 1) c2057t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c2057tl c2057tr (by decide +kernel) c2057tl_closed c2057tr_closed
noncomputable def c2057 : VerifiedNonhalting4 := ⟨c2057M,
  GhostNGram.check_neverHalts c2057M c2057S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2057t_closed)⟩
noncomputable def c2058M : Machine 4 := unpackMachine4 17391181217
noncomputable def c2058tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0c83fd3ff7ffd0fc4cfd00c3c3003c7cfd
noncomputable def c2058tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff0cfc3ff3fcffef0f8cfef3fbffe
noncomputable def c2058t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c2058tl c2058tr
noncomputable def c2058S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2058t⟩
theorem c2058tl_closed : every (GhostNGram.checkLocal c2058M c2058S 1) c2058tl.values = true := by
  decide +kernel
theorem c2058tr_closed : every (GhostNGram.checkLocal c2058M c2058S 1) c2058tr.values = true := by
  decide +kernel
theorem c2058t_closed : every (GhostNGram.checkLocal c2058M c2058S 1) c2058t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c2058tl c2058tr (by decide +kernel) c2058tl_closed c2058tr_closed
noncomputable def c2058 : VerifiedNonhalting4 := ⟨c2058M,
  GhostNGram.check_neverHalts c2058M c2058S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2058t_closed)⟩
noncomputable def c2059M : Machine 4 := unpackMachine4 17391661217
noncomputable def c2059tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0c83fd3ff7ffd0fc4cfd00c3c3003c7cfd
noncomputable def c2059tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff0cfc3ff3fcffef0f8cfef3fbffe
noncomputable def c2059t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c2059tl c2059tr
noncomputable def c2059S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2059t⟩
theorem c2059tl_closed : every (GhostNGram.checkLocal c2059M c2059S 1) c2059tl.values = true := by
  decide +kernel
theorem c2059tr_closed : every (GhostNGram.checkLocal c2059M c2059S 1) c2059tr.values = true := by
  decide +kernel
theorem c2059t_closed : every (GhostNGram.checkLocal c2059M c2059S 1) c2059t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c2059tl c2059tr (by decide +kernel) c2059tl_closed c2059tr_closed
noncomputable def c2059 : VerifiedNonhalting4 := ⟨c2059M,
  GhostNGram.check_neverHalts c2059M c2059S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2059t_closed)⟩
noncomputable def c2060M : Machine 4 := unpackMachine4 17391821217
noncomputable def c2060tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0c83fd3ff7ffd0fc4cfd00c3c3003c7cfd
noncomputable def c2060tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff0cfc3ff3fcffef0f8cfef3fbffe
noncomputable def c2060t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c2060tl c2060tr
noncomputable def c2060S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2060t⟩
theorem c2060tl_closed : every (GhostNGram.checkLocal c2060M c2060S 1) c2060tl.values = true := by
  decide +kernel
theorem c2060tr_closed : every (GhostNGram.checkLocal c2060M c2060S 1) c2060tr.values = true := by
  decide +kernel
theorem c2060t_closed : every (GhostNGram.checkLocal c2060M c2060S 1) c2060t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c2060tl c2060tr (by decide +kernel) c2060tl_closed c2060tr_closed
noncomputable def c2060 : VerifiedNonhalting4 := ⟨c2060M,
  GhostNGram.check_neverHalts c2060M c2060S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2060t_closed)⟩
noncomputable def c2061M : Machine 4 := unpackMachine4 17391981217
noncomputable def c2061tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0c83fd3ff7ffd0fc4cfd00c3c3003c7cfd
noncomputable def c2061tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffc3f33ffcff3ffbffef0f8cfef3fbc33
noncomputable def c2061t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c2061tl c2061tr
noncomputable def c2061S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2061t⟩
theorem c2061tl_closed : every (GhostNGram.checkLocal c2061M c2061S 1) c2061tl.values = true := by
  decide +kernel
theorem c2061tr_closed : every (GhostNGram.checkLocal c2061M c2061S 1) c2061tr.values = true := by
  decide +kernel
theorem c2061t_closed : every (GhostNGram.checkLocal c2061M c2061S 1) c2061t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c2061tl c2061tr (by decide +kernel) c2061tl_closed c2061tr_closed
noncomputable def c2061 : VerifiedNonhalting4 := ⟨c2061M,
  GhostNGram.check_neverHalts c2061M c2061S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2061t_closed)⟩
noncomputable def c2062M : Machine 4 := unpackMachine4 18668941217
noncomputable def c2062t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffffc3ff3fcffe30f8cfef0ccffdf3f43fd0fc4030f0c00f133f7ffd
noncomputable def c2062S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2062t⟩
theorem c2062t_closed : every (GhostNGram.checkLocal c2062M c2062S 1) c2062t.values = true := by
  decide +kernel
noncomputable def c2062 : VerifiedNonhalting4 := ⟨c2062M,
  GhostNGram.check_neverHalts c2062M c2062S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2062t_closed)⟩
noncomputable def c2063M : Machine 4 := unpackMachine4 21228941257
noncomputable def c2063tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcfdc0f70fd3fc7cf10fc7ff103c4fccff30ccc00c3c30f330cf1
noncomputable def c2063tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3ffffff0ccffefffbc3f33f8c3ef0f8ffd0ff73fdfff7cfe
noncomputable def c2063t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c2063tl c2063tr
noncomputable def c2063S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2063t⟩
theorem c2063tl_closed : every (GhostNGram.checkLocal c2063M c2063S 1) c2063tl.values = true := by
  decide +kernel
theorem c2063tr_closed : every (GhostNGram.checkLocal c2063M c2063S 1) c2063tr.values = true := by
  decide +kernel
theorem c2063t_closed : every (GhostNGram.checkLocal c2063M c2063S 1) c2063t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c2063tl c2063tr (by decide +kernel) c2063tl_closed c2063tr_closed
noncomputable def c2063 : VerifiedNonhalting4 := ⟨c2063M,
  GhostNGram.check_neverHalts c2063M c2063S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2063t_closed)⟩
noncomputable def c2064M : Machine 4 := unpackMachine4 21228941277
noncomputable def c2064tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff303cccf30fccc330ccc00c3c300333ccc
noncomputable def c2064tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33fd33f7cfd0ff4ff1c3c43f1cfc7ff1
noncomputable def c2064tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c2064tll c2064tlr
noncomputable def c2064trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcff8cfef3f83fe30f80fefff403ec0fb0fe
noncomputable def c2064trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff33ffcff3ffcc3ffff8c33f0cfc3f
noncomputable def c2064tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4094) c2064trl c2064trr
noncomputable def c2064t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c2064tl c2064tr
noncomputable def c2064S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2064t⟩
theorem c2064tll_closed : every (GhostNGram.checkLocal c2064M c2064S 1) c2064tll.values = true := by
  decide +kernel
theorem c2064tlr_closed : every (GhostNGram.checkLocal c2064M c2064S 1) c2064tlr.values = true := by
  decide +kernel
theorem c2064tl_closed : every (GhostNGram.checkLocal c2064M c2064S 1) c2064tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c2064tll c2064tlr (by decide +kernel) c2064tll_closed c2064tlr_closed
theorem c2064trl_closed : every (GhostNGram.checkLocal c2064M c2064S 1) c2064trl.values = true := by
  decide +kernel
theorem c2064trr_closed : every (GhostNGram.checkLocal c2064M c2064S 1) c2064trr.values = true := by
  decide +kernel
theorem c2064tr_closed : every (GhostNGram.checkLocal c2064M c2064S 1) c2064tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4094) c2064trl c2064trr (by decide +kernel) c2064trl_closed c2064trr_closed
theorem c2064t_closed : every (GhostNGram.checkLocal c2064M c2064S 1) c2064t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c2064tl c2064tr (by decide +kernel) c2064tl_closed c2064tr_closed
noncomputable def c2064 : VerifiedNonhalting4 := ⟨c2064M,
  GhostNGram.check_neverHalts c2064M c2064S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2064t_closed)⟩
noncomputable def c2065M : Machine 4 := unpackMachine4 21228941357
noncomputable def c2065tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cccf033f0c3333cf000c3c30fcc3ff0
noncomputable def c2065tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcf433d3cf4c3dff300f10fc7c3d
noncomputable def c2065tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4044) c2065tll c2065tlr
noncomputable def c2065trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33f8c3e3cf8ffd33f7cfd0ff7ffd
noncomputable def c2065trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffff3ff3ffff3f0cff33f3cfc3f
noncomputable def c2065tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4094) c2065trl c2065trr
noncomputable def c2065t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c2065tl c2065tr
noncomputable def c2065S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2065t⟩
theorem c2065tll_closed : every (GhostNGram.checkLocal c2065M c2065S 1) c2065tll.values = true := by
  decide +kernel
theorem c2065tlr_closed : every (GhostNGram.checkLocal c2065M c2065S 1) c2065tlr.values = true := by
  decide +kernel
theorem c2065tl_closed : every (GhostNGram.checkLocal c2065M c2065S 1) c2065tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4044) c2065tll c2065tlr (by decide +kernel) c2065tll_closed c2065tlr_closed
theorem c2065trl_closed : every (GhostNGram.checkLocal c2065M c2065S 1) c2065trl.values = true := by
  decide +kernel
theorem c2065trr_closed : every (GhostNGram.checkLocal c2065M c2065S 1) c2065trr.values = true := by
  decide +kernel
theorem c2065tr_closed : every (GhostNGram.checkLocal c2065M c2065S 1) c2065tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4094) c2065trl c2065trr (by decide +kernel) c2065trl_closed c2065trr_closed
theorem c2065t_closed : every (GhostNGram.checkLocal c2065M c2065S 1) c2065t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c2065tl c2065tr (by decide +kernel) c2065tl_closed c2065tr_closed
noncomputable def c2065 : VerifiedNonhalting4 := ⟨c2065M,
  GhostNGram.check_neverHalts c2065M c2065S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2065t_closed)⟩
noncomputable def c2066M : Machine 4 := unpackMachine4 21228941377
noncomputable def c2066tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ff7ffdf3f43f133f43fdff33ccc3f33c0c00c3c3033300f1
noncomputable def c2066tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3fffffffcfcf33fcfc3ff0cccfe3ff8f3ef0f833efcf8cf3
noncomputable def c2066t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c2066tl c2066tr
noncomputable def c2066S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2066t⟩
theorem c2066tl_closed : every (GhostNGram.checkLocal c2066M c2066S 1) c2066tl.values = true := by
  decide +kernel
theorem c2066tr_closed : every (GhostNGram.checkLocal c2066M c2066S 1) c2066tr.values = true := by
  decide +kernel
theorem c2066t_closed : every (GhostNGram.checkLocal c2066M c2066S 1) c2066t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c2066tl c2066tr (by decide +kernel) c2066tl_closed c2066tr_closed
noncomputable def c2066 : VerifiedNonhalting4 := ⟨c2066M,
  GhostNGram.check_neverHalts c2066M c2066S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2066t_closed)⟩
noncomputable def c2067M : Machine 4 := unpackMachine4 21228941457
noncomputable def c2067tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f40f10fc7c3df3f0ffc00c3c3033f3ffc
noncomputable def c2067tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffc33f0ffcff30f8cfe0ff4ffdfff4ffe
noncomputable def c2067t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c2067tl c2067tr
noncomputable def c2067S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2067t⟩
theorem c2067tl_closed : every (GhostNGram.checkLocal c2067M c2067S 1) c2067tl.values = true := by
  decide +kernel
theorem c2067tr_closed : every (GhostNGram.checkLocal c2067M c2067S 1) c2067tr.values = true := by
  decide +kernel
theorem c2067t_closed : every (GhostNGram.checkLocal c2067M c2067S 1) c2067t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c2067tl c2067tr (by decide +kernel) c2067tl_closed c2067tr_closed
noncomputable def c2067 : VerifiedNonhalting4 := ⟨c2067M,
  GhostNGram.check_neverHalts c2067M c2067S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2067t_closed)⟩
noncomputable def c2068M : Machine 4 := unpackMachine4 21228941477
noncomputable def c2068tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfd0ff40f10fc4cfdf3f0ffc00c3c3033f3ffc
noncomputable def c2068tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cffffffffef0cfc3f33fbcfefff4c3ef0f8ffe
noncomputable def c2068t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c2068tl c2068tr
noncomputable def c2068S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2068t⟩
theorem c2068tl_closed : every (GhostNGram.checkLocal c2068M c2068S 1) c2068tl.values = true := by
  decide +kernel
theorem c2068tr_closed : every (GhostNGram.checkLocal c2068M c2068S 1) c2068tr.values = true := by
  decide +kernel
theorem c2068t_closed : every (GhostNGram.checkLocal c2068M c2068S 1) c2068t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c2068tl c2068tr (by decide +kernel) c2068tl_closed c2068tr_closed
noncomputable def c2068 : VerifiedNonhalting4 := ⟨c2068M,
  GhostNGram.check_neverHalts c2068M c2068S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2068t_closed)⟩
noncomputable def c2069M : Machine 4 := unpackMachine4 22508941217
noncomputable def c2069t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffffc3ff3fcffe30f8cfef0ccffdf3f43fd0fc4030f0c00f133f7ffd
noncomputable def c2069S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2069t⟩
theorem c2069t_closed : every (GhostNGram.checkLocal c2069M c2069S 1) c2069t.values = true := by
  decide +kernel
noncomputable def c2069 : VerifiedNonhalting4 := ⟨c2069M,
  GhostNGram.check_neverHalts c2069M c2069S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2069t_closed)⟩
noncomputable def c2070M : Machine 4 := unpackMachine4 23788941217
noncomputable def c2070tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffdf3f43fd3ff43f100c3c3003c4cfd
noncomputable def c2070tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffffc3ff3ffffe33fbcfe3ffbc33
noncomputable def c2070t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c2070tl c2070tr
noncomputable def c2070S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2070t⟩
theorem c2070tl_closed : every (GhostNGram.checkLocal c2070M c2070S 1) c2070tl.values = true := by
  decide +kernel
theorem c2070tr_closed : every (GhostNGram.checkLocal c2070M c2070S 1) c2070tr.values = true := by
  decide +kernel
theorem c2070t_closed : every (GhostNGram.checkLocal c2070M c2070S 1) c2070t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c2070tl c2070tr (by decide +kernel) c2070tl_closed c2070tr_closed
noncomputable def c2070 : VerifiedNonhalting4 := ⟨c2070M,
  GhostNGram.check_neverHalts c2070M c2070S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2070t_closed)⟩
noncomputable def c2071M : Machine 4 := unpackMachine4 25068941257
noncomputable def c2071tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcff7cfd0ff70fdffc703d33f43f133c7cf13f30030f0c0ccc03c4ff1
noncomputable def c2071tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fff0ffcfff33fc3f3f0ffcfffffbcfe3ffbc3efff4c3e33fbc33
noncomputable def c2071t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c2071tl c2071tr
noncomputable def c2071S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2071t⟩
theorem c2071tl_closed : every (GhostNGram.checkLocal c2071M c2071S 1) c2071tl.values = true := by
  decide +kernel
theorem c2071tr_closed : every (GhostNGram.checkLocal c2071M c2071S 1) c2071tr.values = true := by
  decide +kernel
theorem c2071t_closed : every (GhostNGram.checkLocal c2071M c2071S 1) c2071t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c2071tl c2071tr (by decide +kernel) c2071tl_closed c2071tr_closed
noncomputable def c2071 : VerifiedNonhalting4 := ⟨c2071M,
  GhostNGram.check_neverHalts c2071M c2071S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2071t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part178
