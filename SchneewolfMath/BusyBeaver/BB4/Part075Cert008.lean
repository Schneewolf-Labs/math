import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part075
noncomputable def c900M : Machine 4 := unpackMachine4 14977463527
noncomputable def c900tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcf0fc0ff03c3c3303cc00003c00fc003c0
noncomputable def c900tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3c4331ccc40f1fff0031f3f03fc3ff3031
noncomputable def c900tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3324) c900tll c900tlr
noncomputable def c900trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf080c2330bcc20c34f0dcfc4c0df037f0d
noncomputable def c900trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffcf3ffcffcff3fcfc3fff0833333cc33f
noncomputable def c900tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4034) c900trl c900trr
noncomputable def c900t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c900tl c900tr
noncomputable def c900S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c900t⟩
theorem c900tll_closed : every (GhostNGram.checkLocal c900M c900S 1) c900tll.values = true := by
  decide +kernel
theorem c900tlr_closed : every (GhostNGram.checkLocal c900M c900S 1) c900tlr.values = true := by
  decide +kernel
theorem c900tl_closed : every (GhostNGram.checkLocal c900M c900S 1) c900tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3324) c900tll c900tlr (by decide +kernel) c900tll_closed c900tlr_closed
theorem c900trl_closed : every (GhostNGram.checkLocal c900M c900S 1) c900trl.values = true := by
  decide +kernel
theorem c900trr_closed : every (GhostNGram.checkLocal c900M c900S 1) c900trr.values = true := by
  decide +kernel
theorem c900tr_closed : every (GhostNGram.checkLocal c900M c900S 1) c900tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4034) c900trl c900trr (by decide +kernel) c900trl_closed c900trr_closed
theorem c900t_closed : every (GhostNGram.checkLocal c900M c900S 1) c900t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c900tl c900tr (by decide +kernel) c900tl_closed c900tr_closed
noncomputable def c900 : VerifiedNonhalting4 := ⟨c900M,
  GhostNGram.check_neverHalts c900M c900S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c900t_closed)⟩
noncomputable def c901M : Machine 4 := unpackMachine4 14977471207
noncomputable def c901t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33cfc3f30cfc330ccfc0dc0080310003c0030340c2
noncomputable def c901S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c901t⟩
theorem c901t_closed : every (GhostNGram.checkLocal c901M c901S 1) c901t.values = true := by
  decide +kernel
noncomputable def c901 : VerifiedNonhalting4 := ⟨c901M,
  GhostNGram.check_neverHalts c901M c901S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c901t_closed)⟩
noncomputable def c902M : Machine 4 := unpackMachine4 14977479207
noncomputable def c902tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf30b0c2330bf0dcc34f0d030bc0dc0c4c0df300000f000cc000c430d
noncomputable def c902tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcff33f3cffc3ff3ccc3f0cff0f3fccc0f3ccccc33f0cc3333ccccf3
noncomputable def c902t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12339) c902tl c902tr
noncomputable def c902S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c902t⟩
theorem c902tl_closed : every (GhostNGram.checkLocal c902M c902S 1) c902tl.values = true := by
  decide +kernel
theorem c902tr_closed : every (GhostNGram.checkLocal c902M c902S 1) c902tr.values = true := by
  decide +kernel
theorem c902t_closed : every (GhostNGram.checkLocal c902M c902S 1) c902t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12339) c902tl c902tr (by decide +kernel) c902tl_closed c902tr_closed
noncomputable def c902 : VerifiedNonhalting4 := ⟨c902M,
  GhostNGram.check_neverHalts c902M c902S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c902t_closed)⟩
noncomputable def c903M : Machine 4 := unpackMachine4 14977495247
noncomputable def c903tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33313037031f0300310cc7cc00033f000003c003300c0c
noncomputable def c903tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cfff3f33cfc3f0cfccc2f30bf0d0c34f0d0308333
noncomputable def c903t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15373) c903tl c903tr
noncomputable def c903S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c903t⟩
theorem c903tl_closed : every (GhostNGram.checkLocal c903M c903S 1) c903tl.values = true := by
  decide +kernel
theorem c903tr_closed : every (GhostNGram.checkLocal c903M c903S 1) c903tr.values = true := by
  decide +kernel
theorem c903t_closed : every (GhostNGram.checkLocal c903M c903S 1) c903t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15373) c903tl c903tr (by decide +kernel) c903tl_closed c903tr_closed
noncomputable def c903 : VerifiedNonhalting4 := ⟨c903M,
  GhostNGram.check_neverHalts c903M c903S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c903t_closed)⟩
noncomputable def c904M : Machine 4 := unpackMachine4 14977495267
noncomputable def c904tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0340313034c0c0003c000033c0c
noncomputable def c904tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0fc33333ccc33c0080c200cfc33
noncomputable def c904t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 2) c904tl c904tr
noncomputable def c904S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c904t⟩
theorem c904tl_closed : every (GhostNGram.checkLocal c904M c904S 1) c904tl.values = true := by
  decide +kernel
theorem c904tr_closed : every (GhostNGram.checkLocal c904M c904S 1) c904tr.values = true := by
  decide +kernel
theorem c904t_closed : every (GhostNGram.checkLocal c904M c904S 1) c904t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 2) c904tl c904tr (by decide +kernel) c904tl_closed c904tr_closed
noncomputable def c904 : VerifiedNonhalting4 := ⟨c904M,
  GhostNGram.check_neverHalts c904M c904S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c904t_closed)⟩
noncomputable def c905M : Machine 4 := unpackMachine4 14977495287
noncomputable def c905tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f00dfc03000313c037300c00003f0000c030f00c
noncomputable def c905tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c0fc03330c3ccf033300cfc033cc0cff033
noncomputable def c905t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 194) c905tl c905tr
noncomputable def c905S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 7 3 2 0x3f3f30fc300), c905t⟩
theorem c905tl_closed : every (GhostNGram.checkLocal c905M c905S 2) c905tl.values = true := by
  decide +kernel
theorem c905tr_closed : every (GhostNGram.checkLocal c905M c905S 2) c905tr.values = true := by
  decide +kernel
theorem c905t_closed : every (GhostNGram.checkLocal c905M c905S 2) c905t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 194) c905tl c905tr (by decide +kernel) c905tl_closed c905tr_closed
noncomputable def c905 : VerifiedNonhalting4 := ⟨c905M,
  GhostNGram.check_neverHalts c905M c905S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c905t_closed)⟩
noncomputable def c906M : Machine 4 := unpackMachine4 14977495327
noncomputable def c906t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33cfc3ff0340c20ccfc0c00c400c0003c003030c0d
noncomputable def c906S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c906t⟩
theorem c906t_closed : every (GhostNGram.checkLocal c906M c906S 1) c906t.values = true := by
  decide +kernel
noncomputable def c906 : VerifiedNonhalting4 := ⟨c906M,
  GhostNGram.check_neverHalts c906M c906S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c906t_closed)⟩
noncomputable def c907M : Machine 4 := unpackMachine4 14977495347
noncomputable def c907t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcf3f0fc0c23037c0d0ccfc0c00c400c0003c00303000d
noncomputable def c907S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c907t⟩
theorem c907t_closed : every (GhostNGram.checkLocal c907M c907S 1) c907t.values = true := by
  decide +kernel
noncomputable def c907 : VerifiedNonhalting4 := ⟨c907M,
  GhostNGram.check_neverHalts c907M c907S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c907t_closed)⟩
noncomputable def c908M : Machine 4 := unpackMachine4 14977495387
noncomputable def c908tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0df030031003400c0000c00f000c0c
noncomputable def c908tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3f33cc03f30ffc33030803330cc333
noncomputable def c908t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15373) c908tl c908tr
noncomputable def c908S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c908t⟩
theorem c908tl_closed : every (GhostNGram.checkLocal c908M c908S 1) c908tl.values = true := by
  decide +kernel
theorem c908tr_closed : every (GhostNGram.checkLocal c908M c908S 1) c908tr.values = true := by
  decide +kernel
theorem c908t_closed : every (GhostNGram.checkLocal c908M c908S 1) c908t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15373) c908tl c908tr (by decide +kernel) c908tl_closed c908tr_closed
noncomputable def c908 : VerifiedNonhalting4 := ⟨c908M,
  GhostNGram.check_neverHalts c908M c908S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c908t_closed)⟩
noncomputable def c909M : Machine 4 := unpackMachine4 14977495427
noncomputable def c909t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33cfc3f0308c0df03433300c4c3cf0f3c000000c0000f000d
noncomputable def c909S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c909t⟩
theorem c909t_closed : every (GhostNGram.checkLocal c909M c909S 1) c909t.values = true := by
  decide +kernel
noncomputable def c909 : VerifiedNonhalting4 := ⟨c909M,
  GhostNGram.check_neverHalts c909M c909S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c909t_closed)⟩
noncomputable def c910M : Machine 4 := unpackMachine4 14977495467
noncomputable def c910tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0df0f0031003403c0000c00f000c3c
noncomputable def c910tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0fc03f30fc333300bc020308cf3
noncomputable def c910t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15373) c910tl c910tr
noncomputable def c910S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c910t⟩
theorem c910tl_closed : every (GhostNGram.checkLocal c910M c910S 1) c910tl.values = true := by
  decide +kernel
theorem c910tr_closed : every (GhostNGram.checkLocal c910M c910S 1) c910tr.values = true := by
  decide +kernel
theorem c910t_closed : every (GhostNGram.checkLocal c910M c910S 1) c910t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15373) c910tl c910tr (by decide +kernel) c910tl_closed c910tr_closed
noncomputable def c910 : VerifiedNonhalting4 := ⟨c910M,
  GhostNGram.check_neverHalts c910M c910S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c910t_closed)⟩
noncomputable def c911M : Machine 4 := unpackMachine4 14977495487
noncomputable def c911t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33cfc3ff0cc0c230cc3333037c3c00c403c0003c0030f3c0d
noncomputable def c911S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c911t⟩
theorem c911t_closed : every (GhostNGram.checkLocal c911M c911S 1) c911t.values = true := by
  decide +kernel
noncomputable def c911 : VerifiedNonhalting4 := ⟨c911M,
  GhostNGram.check_neverHalts c911M c911S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c911t_closed)⟩
noncomputable def c912M : Machine 4 := unpackMachine4 14977495527
noncomputable def c912tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fc33f3cfcfcf0c3cf0f00fcff03cc00f03f000003c00030003c
noncomputable def c912tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ffffcffcff3fcc33333cfc3ffc37c0d3c34331fff003130340c2
noncomputable def c912t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4092) c912tl c912tr
noncomputable def c912S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c912t⟩
theorem c912tl_closed : every (GhostNGram.checkLocal c912M c912S 1) c912tl.values = true := by
  decide +kernel
theorem c912tr_closed : every (GhostNGram.checkLocal c912M c912S 1) c912tr.values = true := by
  decide +kernel
theorem c912t_closed : every (GhostNGram.checkLocal c912M c912S 1) c912t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4092) c912tl c912tr (by decide +kernel) c912tl_closed c912tr_closed
noncomputable def c912 : VerifiedNonhalting4 := ⟨c912M,
  GhostNGram.check_neverHalts c912M c912S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c912t_closed)⟩
noncomputable def c913M : Machine 4 := unpackMachine4 14977495547
noncomputable def c913tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30f3fc000f3f000003c000c03cc0
noncomputable def c913tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303403103c7cfc0cf0f3cfcf3ffc
noncomputable def c913tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15420) c913tll c913tlr
noncomputable def c913tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfffff3ff3fcff30ccccf3f0fc0c23f37fcd3334f0dfc340cdf3343c2
noncomputable def c913t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15373) c913tl c913tr
noncomputable def c913S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c913t⟩
theorem c913tll_closed : every (GhostNGram.checkLocal c913M c913S 1) c913tll.values = true := by
  decide +kernel
theorem c913tlr_closed : every (GhostNGram.checkLocal c913M c913S 1) c913tlr.values = true := by
  decide +kernel
theorem c913tl_closed : every (GhostNGram.checkLocal c913M c913S 1) c913tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15420) c913tll c913tlr (by decide +kernel) c913tll_closed c913tlr_closed
theorem c913tr_closed : every (GhostNGram.checkLocal c913M c913S 1) c913tr.values = true := by
  decide +kernel
theorem c913t_closed : every (GhostNGram.checkLocal c913M c913S 1) c913t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15373) c913tl c913tr (by decide +kernel) c913tl_closed c913tr_closed
noncomputable def c913 : VerifiedNonhalting4 := ⟨c913M,
  GhostNGram.check_neverHalts c913M c913S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c913t_closed)⟩
noncomputable def c914M : Machine 4 := unpackMachine4 14977495587
noncomputable def c914tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0340313034c3c0003c0000f3c3c
noncomputable def c914tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3fc0ff33fcc3f0ccc0f333cfc3f
noncomputable def c914t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c914tl c914tr
noncomputable def c914S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c914t⟩
theorem c914tl_closed : every (GhostNGram.checkLocal c914M c914S 1) c914tl.values = true := by
  decide +kernel
theorem c914tr_closed : every (GhostNGram.checkLocal c914M c914S 1) c914tr.values = true := by
  decide +kernel
theorem c914t_closed : every (GhostNGram.checkLocal c914M c914S 1) c914t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c914tl c914tr (by decide +kernel) c914tl_closed c914tr_closed
noncomputable def c914 : VerifiedNonhalting4 := ⟨c914M,
  GhostNGram.check_neverHalts c914M c914S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c914t_closed)⟩
noncomputable def c915M : Machine 4 := unpackMachine4 14977503207
noncomputable def c915t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0fc0c20ccccf30034c0d0003c0000c7c0d
noncomputable def c915S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c915t⟩
theorem c915t_closed : every (GhostNGram.checkLocal c915M c915S 1) c915t.values = true := by
  decide +kernel
noncomputable def c915 : VerifiedNonhalting4 := ⟨c915M,
  GhostNGram.check_neverHalts c915M c915S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c915t_closed)⟩
noncomputable def c916M : Machine 4 := unpackMachine4 14983911207
noncomputable def c916tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x30bf0d000830d3037c0d3c3433100c70313300000f003f00f303331
noncomputable def c916tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcfc33f3cffcf3fccccf3f0fc33330cfc33f03bcc20038c0e00ccf33
noncomputable def c916t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3266) c916tl c916tr
noncomputable def c916S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c916t⟩
theorem c916tl_closed : every (GhostNGram.checkLocal c916M c916S 1) c916tl.values = true := by
  decide +kernel
theorem c916tr_closed : every (GhostNGram.checkLocal c916M c916S 1) c916tr.values = true := by
  decide +kernel
theorem c916t_closed : every (GhostNGram.checkLocal c916M c916S 1) c916t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3266) c916tl c916tr (by decide +kernel) c916tl_closed c916tr_closed
noncomputable def c916 : VerifiedNonhalting4 := ⟨c916M,
  GhostNGram.check_neverHalts c916M c916S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c916t_closed)⟩
noncomputable def c917M : Machine 4 := unpackMachine4 14987111207
noncomputable def c917tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x308002c008c0d0003c0000c7c0d
noncomputable def c917tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0fc33333ccc33303bc0e00cfc33
noncomputable def c917t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 14) c917tl c917tr
noncomputable def c917S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c917t⟩
theorem c917tl_closed : every (GhostNGram.checkLocal c917M c917S 1) c917tl.values = true := by
  decide +kernel
theorem c917tr_closed : every (GhostNGram.checkLocal c917M c917S 1) c917tr.values = true := by
  decide +kernel
theorem c917t_closed : every (GhostNGram.checkLocal c917M c917S 1) c917t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 14) c917tl c917tr (by decide +kernel) c917tl_closed c917tr_closed
noncomputable def c917 : VerifiedNonhalting4 := ⟨c917M,
  GhostNGram.check_neverHalts c917M c917S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c917t_closed)⟩
noncomputable def c918M : Machine 4 := unpackMachine4 14990311207
noncomputable def c918tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xdc037cc000c70313c03f000000c00f000cc0
noncomputable def c918tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc2c30b002300bc023c37f0df03430dcc34002
noncomputable def c918tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c918tll c918tlr
noncomputable def c918trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x333cccf03330cfc33303bc0ef30800ec038033
noncomputable def c918trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3ffcffc3f0cff33f00ff03ffccccf3f3ccc3f
noncomputable def c918tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3891) c918trl c918trr
noncomputable def c918t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3266) c918tl c918tr
noncomputable def c918S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c918t⟩
theorem c918tll_closed : every (GhostNGram.checkLocal c918M c918S 1) c918tll.values = true := by
  decide +kernel
theorem c918tlr_closed : every (GhostNGram.checkLocal c918M c918S 1) c918tlr.values = true := by
  decide +kernel
theorem c918tl_closed : every (GhostNGram.checkLocal c918M c918S 1) c918tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c918tll c918tlr (by decide +kernel) c918tll_closed c918tlr_closed
theorem c918trl_closed : every (GhostNGram.checkLocal c918M c918S 1) c918trl.values = true := by
  decide +kernel
theorem c918trr_closed : every (GhostNGram.checkLocal c918M c918S 1) c918trr.values = true := by
  decide +kernel
theorem c918tr_closed : every (GhostNGram.checkLocal c918M c918S 1) c918tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3891) c918trl c918trr (by decide +kernel) c918trl_closed c918trr_closed
theorem c918t_closed : every (GhostNGram.checkLocal c918M c918S 1) c918t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3266) c918tl c918tr (by decide +kernel) c918tl_closed c918tr_closed
noncomputable def c918 : VerifiedNonhalting4 := ⟨c918M,
  GhostNGram.check_neverHalts c918M c918S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c918t_closed)⟩
noncomputable def c919M : Machine 4 := unpackMachine4 14999911207
noncomputable def c919tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30bc0d000800d0003c0000c4c0d
noncomputable def c919tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0fc33333ccc33303bc0e00cfc33
noncomputable def c919t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 14) c919tl c919tr
noncomputable def c919S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c919t⟩
theorem c919tl_closed : every (GhostNGram.checkLocal c919M c919S 1) c919tl.values = true := by
  decide +kernel
theorem c919tr_closed : every (GhostNGram.checkLocal c919M c919S 1) c919tr.values = true := by
  decide +kernel
theorem c919t_closed : every (GhostNGram.checkLocal c919M c919S 1) c919t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 14) c919tl c919tr (by decide +kernel) c919tl_closed c919tr_closed
noncomputable def c919 : VerifiedNonhalting4 := ⟨c919M,
  GhostNGram.check_neverHalts c919M c919S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c919t_closed)⟩
noncomputable def c920M : Machine 4 := unpackMachine4 15003111207
noncomputable def c920t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0fc33333ccc33f038033f0cc00e00080c23034000f000031f034c0e
noncomputable def c920S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c920t⟩
theorem c920t_closed : every (GhostNGram.checkLocal c920M c920S 1) c920t.values = true := by
  decide +kernel
noncomputable def c920 : VerifiedNonhalting4 := ⟨c920M,
  GhostNGram.check_neverHalts c920M c920S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c920t_closed)⟩
noncomputable def c921M : Machine 4 := unpackMachine4 15006311207
noncomputable def c921tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3bc0d00080c200c400d0000c00f000c0d
noncomputable def c921tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3f33cc03f30ffc33f03803330cc333
noncomputable def c921t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c921tl c921tr
noncomputable def c921S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c921t⟩
theorem c921tl_closed : every (GhostNGram.checkLocal c921M c921S 1) c921tl.values = true := by
  decide +kernel
theorem c921tr_closed : every (GhostNGram.checkLocal c921M c921S 1) c921tr.values = true := by
  decide +kernel
theorem c921t_closed : every (GhostNGram.checkLocal c921M c921S 1) c921t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c921tl c921tr (by decide +kernel) c921tl_closed c921tr_closed
noncomputable def c921 : VerifiedNonhalting4 := ⟨c921M,
  GhostNGram.check_neverHalts c921M c921S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c921t_closed)⟩
noncomputable def c922M : Machine 4 := unpackMachine4 15012711207
noncomputable def c922tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc23037c0d00080310000c00f00000d
noncomputable def c922tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0fc33333ccc3330fbc3e00cfc33
noncomputable def c922t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c922tl c922tr
noncomputable def c922S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c922t⟩
theorem c922tl_closed : every (GhostNGram.checkLocal c922M c922S 1) c922tl.values = true := by
  decide +kernel
theorem c922tr_closed : every (GhostNGram.checkLocal c922M c922S 1) c922tr.values = true := by
  decide +kernel
theorem c922t_closed : every (GhostNGram.checkLocal c922M c922S 1) c922t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c922tl c922tr (by decide +kernel) c922tl_closed c922tr_closed
noncomputable def c922 : VerifiedNonhalting4 := ⟨c922M,
  GhostNGram.check_neverHalts c922M c922S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c922t_closed)⟩
noncomputable def c923M : Machine 4 := unpackMachine4 15015911207
noncomputable def c923tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x308c0df034c310003c0000c7c31
noncomputable def c923tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0fc33333cccfe30fbc3e03fbcfe
noncomputable def c923t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c923tl c923tr
noncomputable def c923S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c923t⟩
theorem c923tl_closed : every (GhostNGram.checkLocal c923M c923S 1) c923tl.values = true := by
  decide +kernel
theorem c923tr_closed : every (GhostNGram.checkLocal c923M c923S 1) c923tr.values = true := by
  decide +kernel
theorem c923t_closed : every (GhostNGram.checkLocal c923M c923S 1) c923t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c923tl c923tr (by decide +kernel) c923tl_closed c923tr_closed
noncomputable def c923 : VerifiedNonhalting4 := ⟨c923M,
  GhostNGram.check_neverHalts c923M c923S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c923t_closed)⟩
noncomputable def c924M : Machine 4 := unpackMachine4 15019111207
noncomputable def c924tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c02030bc0d0008c0200c400d0000c00f000c0d
noncomputable def c924tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0fccf300fcc3f30cfc3330fbc3e00cc333
noncomputable def c924t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c924tl c924tr
noncomputable def c924S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c924t⟩
theorem c924tl_closed : every (GhostNGram.checkLocal c924M c924S 1) c924tl.values = true := by
  decide +kernel
theorem c924tr_closed : every (GhostNGram.checkLocal c924M c924S 1) c924tr.values = true := by
  decide +kernel
theorem c924t_closed : every (GhostNGram.checkLocal c924M c924S 1) c924t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c924tl c924tr (by decide +kernel) c924tl_closed c924tr_closed
noncomputable def c924 : VerifiedNonhalting4 := ⟨c924M,
  GhostNGram.check_neverHalts c924M c924S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c924t_closed)⟩
noncomputable def c925M : Machine 4 := unpackMachine4 15022311207
noncomputable def c925t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33cfc3ff0cfc3e30cc33300fbc0d03080310003c003034c3e
noncomputable def c925S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c925t⟩
theorem c925t_closed : every (GhostNGram.checkLocal c925M c925S 1) c925t.values = true := by
  decide +kernel
noncomputable def c925 : VerifiedNonhalting4 := ⟨c925M,
  GhostNGram.check_neverHalts c925M c925S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c925t_closed)⟩
noncomputable def c926M : Machine 4 := unpackMachine4 14977519207
noncomputable def c926t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0fc03f30fc33330cfc3333cc0c23037c0d00c40003003c000034033
noncomputable def c926S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c926t⟩
theorem c926t_closed : every (GhostNGram.checkLocal c926M c926S 1) c926t.values = true := by
  decide +kernel
noncomputable def c926 : VerifiedNonhalting4 := ⟨c926M,
  GhostNGram.check_neverHalts c926M c926S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c926t_closed)⟩
noncomputable def c927M : Machine 4 := unpackMachine4 14977535207
noncomputable def c927t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3f030833333ccc3d0003c0000c7c3d
noncomputable def c927S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c927t⟩
theorem c927t_closed : every (GhostNGram.checkLocal c927M c927S 1) c927t.values = true := by
  decide +kernel
noncomputable def c927 : VerifiedNonhalting4 := ⟨c927M,
  GhostNGram.check_neverHalts c927M c927S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c927t_closed)⟩
noncomputable def c928M : Machine 4 := unpackMachine4 14983943207
noncomputable def c928tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3c4c31f0c4cf1f3000310003c003303031
noncomputable def c928tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30bf3d03f70fd0cf733dc0f4c3df0f4f3d
noncomputable def c928tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c928tll c928tlr
noncomputable def c928trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff383cecf38fcec338cce330bcc2033bcce
noncomputable def c928trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcfc33fccfcf3f33cfcf3ccccf33fccfc3f
noncomputable def c928tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 819) c928trl c928trr
noncomputable def c928t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12482) c928tl c928tr
noncomputable def c928S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c928t⟩
theorem c928tll_closed : every (GhostNGram.checkLocal c928M c928S 1) c928tll.values = true := by
  decide +kernel
theorem c928tlr_closed : every (GhostNGram.checkLocal c928M c928S 1) c928tlr.values = true := by
  decide +kernel
theorem c928tl_closed : every (GhostNGram.checkLocal c928M c928S 1) c928tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c928tll c928tlr (by decide +kernel) c928tll_closed c928tlr_closed
theorem c928trl_closed : every (GhostNGram.checkLocal c928M c928S 1) c928trl.values = true := by
  decide +kernel
theorem c928trr_closed : every (GhostNGram.checkLocal c928M c928S 1) c928trr.values = true := by
  decide +kernel
theorem c928tr_closed : every (GhostNGram.checkLocal c928M c928S 1) c928tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 819) c928trl c928trr (by decide +kernel) c928trl_closed c928trr_closed
theorem c928t_closed : every (GhostNGram.checkLocal c928M c928S 1) c928t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12482) c928tl c928tr (by decide +kernel) c928tl_closed c928tr_closed
noncomputable def c928 : VerifiedNonhalting4 := ⟨c928M,
  GhostNGram.check_neverHalts c928M c928S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c928t_closed)⟩
noncomputable def c929M : Machine 4 := unpackMachine4 14987143207
noncomputable def c929tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3df0f7c3133c7cf1f3000310003c003303031
noncomputable def c929tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc038cc2f30800e00080c2ccf4f3dfcf70c2
noncomputable def c929tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c929tll c929tlr
noncomputable def c929trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc33f0cffce00cf0330f3b3cec338ccef338fce
noncomputable def c929trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcfc33fccfcf3f33cfcf3ccccf33fccfc3f
noncomputable def c929tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 819) c929trl c929trr
noncomputable def c929t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 206) c929tl c929tr
noncomputable def c929S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c929t⟩
theorem c929tll_closed : every (GhostNGram.checkLocal c929M c929S 1) c929tll.values = true := by
  decide +kernel
theorem c929tlr_closed : every (GhostNGram.checkLocal c929M c929S 1) c929tlr.values = true := by
  decide +kernel
theorem c929tl_closed : every (GhostNGram.checkLocal c929M c929S 1) c929tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c929tll c929tlr (by decide +kernel) c929tll_closed c929tlr_closed
theorem c929trl_closed : every (GhostNGram.checkLocal c929M c929S 1) c929trl.values = true := by
  decide +kernel
theorem c929trr_closed : every (GhostNGram.checkLocal c929M c929S 1) c929trr.values = true := by
  decide +kernel
theorem c929tr_closed : every (GhostNGram.checkLocal c929M c929S 1) c929tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 819) c929trl c929trr (by decide +kernel) c929trl_closed c929trr_closed
theorem c929t_closed : every (GhostNGram.checkLocal c929M c929S 1) c929t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 206) c929tl c929tr (by decide +kernel) c929tl_closed c929tr_closed
noncomputable def c929 : VerifiedNonhalting4 := ⟨c929M,
  GhostNGram.check_neverHalts c929M c929S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c929t_closed)⟩
noncomputable def c930M : Machine 4 := unpackMachine4 14990343207
noncomputable def c930tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcc0c700310c0c7f000000003000cc0000031
noncomputable def c930tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf030800c2c0308f03d000f7003df00f7f03d
noncomputable def c930tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258097) c930tll c930tlr
noncomputable def c930trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3cccf0333f0ccff0cec033bc0ce3c3380333
noncomputable def c930trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc0ffc03f3c0fc003f0c3cf30f3fc3cf003f
noncomputable def c930tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258867) c930trl c930trr
noncomputable def c930t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 206) c930tl c930tr
noncomputable def c930S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 7 3 2 0x3f3f30fcc00), c930t⟩
theorem c930tll_closed : every (GhostNGram.checkLocal c930M c930S 2) c930tll.values = true := by
  decide +kernel
theorem c930tlr_closed : every (GhostNGram.checkLocal c930M c930S 2) c930tlr.values = true := by
  decide +kernel
theorem c930tl_closed : every (GhostNGram.checkLocal c930M c930S 2) c930tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258097) c930tll c930tlr (by decide +kernel) c930tll_closed c930tlr_closed
theorem c930trl_closed : every (GhostNGram.checkLocal c930M c930S 2) c930trl.values = true := by
  decide +kernel
theorem c930trr_closed : every (GhostNGram.checkLocal c930M c930S 2) c930trr.values = true := by
  decide +kernel
theorem c930tr_closed : every (GhostNGram.checkLocal c930M c930S 2) c930tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258867) c930trl c930trr (by decide +kernel) c930trl_closed c930trr_closed
theorem c930t_closed : every (GhostNGram.checkLocal c930M c930S 2) c930t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 206) c930tl c930tr (by decide +kernel) c930tl_closed c930tr_closed
noncomputable def c930 : VerifiedNonhalting4 := ⟨c930M,
  GhostNGram.check_neverHalts c930M c930S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c930t_closed)⟩
noncomputable def c931M : Machine 4 := unpackMachine4 14999943207
noncomputable def c931tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3c0f4fff1fffc7f3f10cfc4f3f10ffc4f0f1fc0c40f31fff000000fc003f3c0000c4fcf1
noncomputable def c931tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xff3f0f3ccf03f00ccc3fce3ff3830f30cf380cc23c338ff3d03cf43f3d003080fce
noncomputable def c931t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13117) c931tl c931tr
noncomputable def c931S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0xf0c0), c931t⟩
theorem c931tl_closed : every (GhostNGram.checkLocal c931M c931S 2) c931tl.values = true := by
  decide +kernel
theorem c931tr_closed : every (GhostNGram.checkLocal c931M c931S 2) c931tr.values = true := by
  decide +kernel
theorem c931t_closed : every (GhostNGram.checkLocal c931M c931S 2) c931t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13117) c931tl c931tr (by decide +kernel) c931tl_closed c931tr_closed
noncomputable def c931 : VerifiedNonhalting4 := ⟨c931M,
  GhostNGram.check_neverHalts c931M c931S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c931t_closed)⟩
noncomputable def c932M : Machine 4 := unpackMachine4 15003143207
noncomputable def c932tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xd85ac980005ad6b2600010b58c08099800acbd00000114c080005ad63029d6a000b2f6b5c80006894cf20001aa5337800050800000000402b57800010000000008a06b5a8002cbd
noncomputable def c932tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xad6b0b5ad58099dad6b564ceb0b5ad5ab5ab616b5602670b5ad5a75ac2d6b564cead85ad5ab5a81b0b560266d85ad5933a81b0b5600130b5ad38004dad6b4e9d6a06c2d5a75ab616b56
noncomputable def c932tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1209731918) c932tll c932tlr
noncomputable def c932trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x9d6a0036b0eb5a800dac300136b5a66c004804599b00130b5a66eb5a80007b700016b1920eb5a800d8660000229920c099800d8669d6b6b5ad5ab5adad6b569d6a00361980998002797
noncomputable def c932trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x9d6b6b5ab6eb5adad6adb02676b5ab6e75ac2d6adbad6b0b5ab6d33adad6adb02670b5ab6e75ab616adbad6ad85ab6c099b616adb9d6a06c2b6eb5a81b0adb4cead85ab6d33ac2d6adb
noncomputable def c932tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1321375304411) c932trl c932trr
noncomputable def c932t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1321468783446) c932tl c932tr
noncomputable def c932S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0xb5ad0b59b0b01b0001a01140010000), (unpackWindows 6 3 5 0x2b5aceb54cea04cc0048000), c932t⟩
theorem c932tll_closed : every (GhostNGram.checkLocal c932M c932S 2) c932tll.values = true := by
  decide +kernel
theorem c932tlr_closed : every (GhostNGram.checkLocal c932M c932S 2) c932tlr.values = true := by
  decide +kernel
theorem c932tl_closed : every (GhostNGram.checkLocal c932M c932S 2) c932tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1209731918) c932tll c932tlr (by decide +kernel) c932tll_closed c932tlr_closed
theorem c932trl_closed : every (GhostNGram.checkLocal c932M c932S 2) c932trl.values = true := by
  decide +kernel
theorem c932trr_closed : every (GhostNGram.checkLocal c932M c932S 2) c932trr.values = true := by
  decide +kernel
theorem c932tr_closed : every (GhostNGram.checkLocal c932M c932S 2) c932tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1321375304411) c932trl c932trr (by decide +kernel) c932trl_closed c932trr_closed
theorem c932t_closed : every (GhostNGram.checkLocal c932M c932S 2) c932t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1321468783446) c932tl c932tr (by decide +kernel) c932tl_closed c932tr_closed
noncomputable def c932 : VerifiedNonhalting4 := ⟨c932M,
  GhostNGram.check_neverHalts c932M c932S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c932t_closed)⟩
noncomputable def c933M : Machine 4 := unpackMachine4 15015943207
noncomputable def c933t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33cfc3f33fbcfe0cccc3df0f40310003c00f0c40c2
noncomputable def c933S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c933t⟩
theorem c933t_closed : every (GhostNGram.checkLocal c933M c933S 1) c933t.values = true := by
  decide +kernel
noncomputable def c933 : VerifiedNonhalting4 := ⟨c933M,
  GhostNGram.check_neverHalts c933M c933S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c933t_closed)⟩
noncomputable def c934M : Machine 4 := unpackMachine4 15019143207
noncomputable def c934t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c3f33ccc3ff3fbc3e33f8333f008c3df0f40310003c00f0c40c2
noncomputable def c934S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c934t⟩
theorem c934t_closed : every (GhostNGram.checkLocal c934M c934S 1) c934t.values = true := by
  decide +kernel
noncomputable def c934 : VerifiedNonhalting4 := ⟨c934M,
  GhostNGram.check_neverHalts c934M c934S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c934t_closed)⟩
noncomputable def c935M : Machine 4 := unpackMachine4 15022343207
noncomputable def c935t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33cfc3f33fbcfe0cccc3df0f40310003c00f0c40c2
noncomputable def c935S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c935t⟩
theorem c935t_closed : every (GhostNGram.checkLocal c935M c935S 1) c935t.values = true := by
  decide +kernel
noncomputable def c935 : VerifiedNonhalting4 := ⟨c935M,
  GhostNGram.check_neverHalts c935M c935S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c935t_closed)⟩
noncomputable def c936M : Machine 4 := unpackMachine4 15031943207
noncomputable def c936tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3f7c3d33f7c310003c0000c4c3d
noncomputable def c936tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0fc33333cccfe3ff7ffd030bcfe
noncomputable def c936t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c936tl c936tr
noncomputable def c936S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c936t⟩
theorem c936tl_closed : every (GhostNGram.checkLocal c936M c936S 1) c936tl.values = true := by
  decide +kernel
theorem c936tr_closed : every (GhostNGram.checkLocal c936M c936S 1) c936tr.values = true := by
  decide +kernel
theorem c936t_closed : every (GhostNGram.checkLocal c936M c936S 1) c936t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c936tl c936tr (by decide +kernel) c936tl_closed c936tr_closed
noncomputable def c936 : VerifiedNonhalting4 := ⟨c936M,
  GhostNGram.check_neverHalts c936M c936S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c936t_closed)⟩
noncomputable def c937M : Machine 4 := unpackMachine4 14977551207
noncomputable def c937t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3ff0fc0c20ccccf330f7c3d0003c0000c7c02
noncomputable def c937S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c937t⟩
theorem c937t_closed : every (GhostNGram.checkLocal c937M c937S 1) c937t.values = true := by
  decide +kernel
noncomputable def c937 : VerifiedNonhalting4 := ⟨c937M,
  GhostNGram.check_neverHalts c937M c937S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c937t_closed)⟩
noncomputable def c938M : Machine 4 := unpackMachine4 14977559207
noncomputable def c938t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0ffc330ccccf330f7c3d0003c0000c40c2
noncomputable def c938S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c938t⟩
theorem c938t_closed : every (GhostNGram.checkLocal c938M c938S 1) c938t.values = true := by
  decide +kernel
noncomputable def c938 : VerifiedNonhalting4 := ⟨c938M,
  GhostNGram.check_neverHalts c938M c938S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c938t_closed)⟩
noncomputable def c939M : Machine 4 := unpackMachine4 14977575227
noncomputable def c939tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x310c3303ccc300303cc0ff300c30c0330030c0fc303f000000030000c03030cc0
noncomputable def c939tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xf33f3c0fc033f0c3cc3cc200ccc3cf30c308f33d00308f03d00cc4c33100cf40cc2
noncomputable def c939t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49201) c939tl c939tr
noncomputable def c939S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0x3c3300), c939t⟩
theorem c939tl_closed : every (GhostNGram.checkLocal c939M c939S 2) c939tl.values = true := by
  decide +kernel
theorem c939tr_closed : every (GhostNGram.checkLocal c939M c939S 2) c939tr.values = true := by
  decide +kernel
theorem c939t_closed : every (GhostNGram.checkLocal c939M c939S 2) c939t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49201) c939tl c939tr (by decide +kernel) c939tl_closed c939tr_closed
noncomputable def c939 : VerifiedNonhalting4 := ⟨c939M,
  GhostNGram.check_neverHalts c939M c939S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c939t_closed)⟩
noncomputable def c940M : Machine 4 := unpackMachine4 14977575247
noncomputable def c940tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc403d3333ccc00c4cc0f303f000003c0003000cc
noncomputable def c940tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3ffcfc0c20ccccf3ccf4f3d30f7c3d0cf7f3d
noncomputable def c940t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12349) c940tl c940tr
noncomputable def c940S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c940t⟩
theorem c940tl_closed : every (GhostNGram.checkLocal c940M c940S 1) c940tl.values = true := by
  decide +kernel
theorem c940tr_closed : every (GhostNGram.checkLocal c940M c940S 1) c940tr.values = true := by
  decide +kernel
theorem c940t_closed : every (GhostNGram.checkLocal c940M c940S 1) c940t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12349) c940tl c940tr (by decide +kernel) c940tl_closed c940tr_closed
noncomputable def c940 : VerifiedNonhalting4 := ⟨c940M,
  GhostNGram.check_neverHalts c940M c940S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c940t_closed)⟩
noncomputable def c941M : Machine 4 := unpackMachine4 14977575287
noncomputable def c941tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc403310c3333cc0ff3003ccc0330330c0fc303f0000000330000c3003cc0
noncomputable def c941tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc33f3ccfcc03f0c3cc3cf33c0fc00c203308c33d3c0f4033d3ccf40333
noncomputable def c941t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49213) c941tl c941tr
noncomputable def c941S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0x3c3300), c941t⟩
theorem c941tl_closed : every (GhostNGram.checkLocal c941M c941S 2) c941tl.values = true := by
  decide +kernel
theorem c941tr_closed : every (GhostNGram.checkLocal c941M c941S 2) c941tr.values = true := by
  decide +kernel
theorem c941t_closed : every (GhostNGram.checkLocal c941M c941S 2) c941t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49213) c941tl c941tr (by decide +kernel) c941tl_closed c941tr_closed
noncomputable def c941 : VerifiedNonhalting4 := ⟨c941M,
  GhostNGram.check_neverHalts c941M c941S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c941t_closed)⟩
noncomputable def c942M : Machine 4 := unpackMachine4 14977575327
noncomputable def c942tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfc300ccf03030c3c33cc000303000003c00fc00c0c
noncomputable def c942tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3ffcfc0c20ccccf3f0f4f3df33003130f7f3d
noncomputable def c942t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3276) c942tl c942tr
noncomputable def c942S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c942t⟩
theorem c942tl_closed : every (GhostNGram.checkLocal c942M c942S 1) c942tl.values = true := by
  decide +kernel
theorem c942tr_closed : every (GhostNGram.checkLocal c942M c942S 1) c942tr.values = true := by
  decide +kernel
theorem c942t_closed : every (GhostNGram.checkLocal c942M c942S 1) c942t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3276) c942tl c942tr (by decide +kernel) c942tl_closed c942tr_closed
noncomputable def c942 : VerifiedNonhalting4 := ⟨c942M,
  GhostNGram.check_neverHalts c942M c942S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c942t_closed)⟩
noncomputable def c943M : Machine 4 := unpackMachine4 14977575347
noncomputable def c943tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc4cccf3300310303cc00003c00fc000cc
noncomputable def c943tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3f0ccccf3f0fff3df0f433d3cf40c2
noncomputable def c943t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c943tl c943tr
noncomputable def c943S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c943t⟩
theorem c943tl_closed : every (GhostNGram.checkLocal c943M c943S 1) c943tl.values = true := by
  decide +kernel
theorem c943tr_closed : every (GhostNGram.checkLocal c943M c943S 1) c943tr.values = true := by
  decide +kernel
theorem c943t_closed : every (GhostNGram.checkLocal c943M c943S 1) c943t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c943tl c943tr (by decide +kernel) c943tl_closed c943tr_closed
noncomputable def c943 : VerifiedNonhalting4 := ⟨c943M,
  GhostNGram.check_neverHalts c943M c943S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c943t_closed)⟩
noncomputable def c944M : Machine 4 := unpackMachine4 14977575387
noncomputable def c944tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x310cc40cc3333ccc0300cc00003c00fc03cc0
noncomputable def c944tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3ffcfccf3f0fc33ffcf40c2f0f433d3cf4333
noncomputable def c944t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c944tl c944tr
noncomputable def c944S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c944t⟩
theorem c944tl_closed : every (GhostNGram.checkLocal c944M c944S 1) c944tl.values = true := by
  decide +kernel
theorem c944tr_closed : every (GhostNGram.checkLocal c944M c944S 1) c944tr.values = true := by
  decide +kernel
theorem c944t_closed : every (GhostNGram.checkLocal c944M c944S 1) c944t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c944tl c944tr (by decide +kernel) c944tl_closed c944tr_closed
noncomputable def c944 : VerifiedNonhalting4 := ⟨c944M,
  GhostNGram.check_neverHalts c944M c944S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c944t_closed)⟩
noncomputable def c945M : Machine 4 := unpackMachine4 14977575427
noncomputable def c945t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33cfc3f0308c3df0f4333f3f00fc33f0c3c0003c00f0f0031
noncomputable def c945S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c945t⟩
theorem c945t_closed : every (GhostNGram.checkLocal c945M c945S 1) c945t.values = true := by
  decide +kernel
noncomputable def c945 : VerifiedNonhalting4 := ⟨c945M,
  GhostNGram.check_neverHalts c945M c945S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c945t_closed)⟩
noncomputable def c946M : Machine 4 := unpackMachine4 14977575447
noncomputable def c946t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33cfc3ff0f40c20ccfcfc00c40fc0003c0033f0c3d
noncomputable def c946S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c946t⟩
theorem c946t_closed : every (GhostNGram.checkLocal c946M c946S 1) c946t.values = true := by
  decide +kernel
noncomputable def c946 : VerifiedNonhalting4 := ⟨c946M,
  GhostNGram.check_neverHalts c946M c946S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c946t_closed)⟩
noncomputable def c947M : Machine 4 := unpackMachine4 14977575487
noncomputable def c947t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3ff0fc333f0f40c233cfcfc00c40fc0003c0033f0c3d
noncomputable def c947S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c947t⟩
theorem c947t_closed : every (GhostNGram.checkLocal c947M c947S 1) c947t.values = true := by
  decide +kernel
noncomputable def c947 : VerifiedNonhalting4 := ⟨c947M,
  GhostNGram.check_neverHalts c947M c947S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c947t_closed)⟩
noncomputable def c948M : Machine 4 := unpackMachine4 14977575527
noncomputable def c948tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ff3ffcf3f00fc33f03fcf0f03c0ff03f000003c00f303f3c
noncomputable def c948tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cffffffc3f33ccff3fcfff3d030bc3d0cc4c3d3cf4333
noncomputable def c948t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 49) c948tl c948tr
noncomputable def c948S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c948t⟩
theorem c948tl_closed : every (GhostNGram.checkLocal c948M c948S 1) c948tl.values = true := by
  decide +kernel
theorem c948tr_closed : every (GhostNGram.checkLocal c948M c948S 1) c948tr.values = true := by
  decide +kernel
theorem c948t_closed : every (GhostNGram.checkLocal c948M c948S 1) c948t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 49) c948tl c948tr (by decide +kernel) c948tl_closed c948tr_closed
noncomputable def c948 : VerifiedNonhalting4 := ⟨c948M,
  GhostNGram.check_neverHalts c948M c948S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c948t_closed)⟩
noncomputable def c949M : Machine 4 := unpackMachine4 14977575547
noncomputable def c949tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcf3fc0f0f3cc00003c00fc003c0
noncomputable def c949tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc40310cc4ffc33f3cfc0ff3ffc
noncomputable def c949tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 252) c949tll c949tlr
noncomputable def c949trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfff43fd3ff4cfdf0f4f3dfcf7cfd
noncomputable def c949trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffff3ff3fcff30f0833333cfc3f
noncomputable def c949tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c949trl c949trr
noncomputable def c949t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c949tl c949tr
noncomputable def c949S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c949t⟩
theorem c949tll_closed : every (GhostNGram.checkLocal c949M c949S 1) c949tll.values = true := by
  decide +kernel
theorem c949tlr_closed : every (GhostNGram.checkLocal c949M c949S 1) c949tlr.values = true := by
  decide +kernel
theorem c949tl_closed : every (GhostNGram.checkLocal c949M c949S 1) c949tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 252) c949tll c949tlr (by decide +kernel) c949tll_closed c949tlr_closed
theorem c949trl_closed : every (GhostNGram.checkLocal c949M c949S 1) c949trl.values = true := by
  decide +kernel
theorem c949trr_closed : every (GhostNGram.checkLocal c949M c949S 1) c949trr.values = true := by
  decide +kernel
theorem c949tr_closed : every (GhostNGram.checkLocal c949M c949S 1) c949tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c949trl c949trr (by decide +kernel) c949trl_closed c949trr_closed
theorem c949t_closed : every (GhostNGram.checkLocal c949M c949S 1) c949t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c949tl c949tr (by decide +kernel) c949tl_closed c949tr_closed
noncomputable def c949 : VerifiedNonhalting4 := ⟨c949M,
  GhostNGram.check_neverHalts c949M c949S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c949t_closed)⟩
noncomputable def c950M : Machine 4 := unpackMachine4 14977575587
noncomputable def c950tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3df3f003130f40fc0003c00f0f0cfc
noncomputable def c950tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3fc3ff3fffc3f0ccccf30fcccff
noncomputable def c950t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c950tl c950tr
noncomputable def c950S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c950t⟩
theorem c950tl_closed : every (GhostNGram.checkLocal c950M c950S 1) c950tl.values = true := by
  decide +kernel
theorem c950tr_closed : every (GhostNGram.checkLocal c950M c950S 1) c950tr.values = true := by
  decide +kernel
theorem c950t_closed : every (GhostNGram.checkLocal c950M c950S 1) c950t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c950tl c950tr (by decide +kernel) c950tl_closed c950tr_closed
noncomputable def c950 : VerifiedNonhalting4 := ⟨c950M,
  GhostNGram.check_neverHalts c950M c950S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c950t_closed)⟩
noncomputable def c951M : Machine 4 := unpackMachine4 14977583227
noncomputable def c951tlll : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 9 0xd62956a5c62a00a89518a9fa6254358295a970f3555d8440000000800f34000a08aa200048a2794001a48
noncomputable def c951tllr : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 8 0xaa275f8292282976a7c960a5da9f2281a76a7c9e500069a20a806a27482a7e989d2581a76a7c
noncomputable def c951tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 182670334568) c951tlll c951tllr
noncomputable def c951tlrl : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 9 0x20a804b1890092955cf402695573d62a012c62493c0295350000021404001744501000557449493dfa5535
noncomputable def c951tlrr : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 8 0x96f69d7e74dbda75f9d8af69d7e76f9c069d9582a01ac6258a9fa718982a7e9c626f9dfa5d95
noncomputable def c951tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 105898226057) c951tlrl c951tlrr
noncomputable def c951tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 170017677476) c951tll c951tlr
noncomputable def c951trll : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 9 0x22812c6caa00008518080011146023584b1b2aaa89d7e9bd8afa5d7e765be975f9d3cd75fa6f6795d7e9bd
noncomputable def c951trlr : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 8 0x24f002345e5829c6caa000146240cd629c6caa3586b1b2aa281ac6caa9606b1b2aa2829c6caa
noncomputable def c951trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 161080962218) c951trll c951trlr
noncomputable def c951trrl : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 8 0x96f4b19eccdbd2c67b38af4b19ecea8b1b2f830090853c6c025114f1b3cdc6cbd8e7971b2f83
noncomputable def c951trrr : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 8 0xbe77e9971ef9c04a5c7be701a971e2be9c67b38af6b19ece5bdac67b336fa719ece5be9c67b3
noncomputable def c951trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 59016767411) c951trrl c951trrr
noncomputable def c951tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 39685737751) c951trl c951trr
noncomputable def c951t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 59032166301) c951tl c951tr
noncomputable def c951S : GhostNGram.Certificate 4 := ⟨(unpackWindows 18 2 6 0xa716b14b17e975fa5d69d01a557a552950125d100a445085002000), (unpackWindows 15 2 6 0x96f8af36f82a62abe79e5aa29608a035824f3cd009000), c951t⟩
theorem c951tlll_closed : every (GhostNGram.checkLocal c951M c951S 1) c951tlll.values = true := by
  decide +kernel
theorem c951tllr_closed : every (GhostNGram.checkLocal c951M c951S 1) c951tllr.values = true := by
  decide +kernel
theorem c951tll_closed : every (GhostNGram.checkLocal c951M c951S 1) c951tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 182670334568) c951tlll c951tllr (by decide +kernel) c951tlll_closed c951tllr_closed
theorem c951tlrl_closed : every (GhostNGram.checkLocal c951M c951S 1) c951tlrl.values = true := by
  decide +kernel
theorem c951tlrr_closed : every (GhostNGram.checkLocal c951M c951S 1) c951tlrr.values = true := by
  decide +kernel
theorem c951tlr_closed : every (GhostNGram.checkLocal c951M c951S 1) c951tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 105898226057) c951tlrl c951tlrr (by decide +kernel) c951tlrl_closed c951tlrr_closed
theorem c951tl_closed : every (GhostNGram.checkLocal c951M c951S 1) c951tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 170017677476) c951tll c951tlr (by decide +kernel) c951tll_closed c951tlr_closed
theorem c951trll_closed : every (GhostNGram.checkLocal c951M c951S 1) c951trll.values = true := by
  decide +kernel
theorem c951trlr_closed : every (GhostNGram.checkLocal c951M c951S 1) c951trlr.values = true := by
  decide +kernel
theorem c951trl_closed : every (GhostNGram.checkLocal c951M c951S 1) c951trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 161080962218) c951trll c951trlr (by decide +kernel) c951trll_closed c951trlr_closed
theorem c951trrl_closed : every (GhostNGram.checkLocal c951M c951S 1) c951trrl.values = true := by
  decide +kernel
theorem c951trrr_closed : every (GhostNGram.checkLocal c951M c951S 1) c951trrr.values = true := by
  decide +kernel
theorem c951trr_closed : every (GhostNGram.checkLocal c951M c951S 1) c951trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 59016767411) c951trrl c951trrr (by decide +kernel) c951trrl_closed c951trrr_closed
theorem c951tr_closed : every (GhostNGram.checkLocal c951M c951S 1) c951tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 39685737751) c951trl c951trr (by decide +kernel) c951trl_closed c951trr_closed
theorem c951t_closed : every (GhostNGram.checkLocal c951M c951S 1) c951t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 59032166301) c951tl c951tr (by decide +kernel) c951tl_closed c951tr_closed
noncomputable def c951 : VerifiedNonhalting4 := ⟨c951M,
  GhostNGram.check_neverHalts c951M c951S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c951t_closed)⟩
noncomputable def c952M : Machine 4 := unpackMachine4 14977583287
noncomputable def c952tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x4530200017b94c080002b37ba5026a002b2f40048159bd57c26002a19000000022810000000040135780005084d5eacde17000066f7281
noncomputable def c952tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x213800006ababe0056677c09ae6f779700120116a6c004dee5a9b0000229920c0005ca64836a52000120e0d480004839c1a000120c09a8002797
noncomputable def c952t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1276813247619) c952tl c952tr
noncomputable def c952S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0x2b2acdf37b800abdca01140010000), (unpackWindows 11 3 5 0x4d5f09c270abe09abe706c1a96a5294a40048000), c952t⟩
theorem c952tl_closed : every (GhostNGram.checkLocal c952M c952S 2) c952tl.values = true := by
  decide +kernel
theorem c952tr_closed : every (GhostNGram.checkLocal c952M c952S 2) c952tr.values = true := by
  decide +kernel
theorem c952t_closed : every (GhostNGram.checkLocal c952M c952S 2) c952t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1276813247619) c952tl c952tr (by decide +kernel) c952tl_closed c952tr_closed
noncomputable def c952 : VerifiedNonhalting4 := ⟨c952M,
  GhostNGram.check_neverHalts c952M c952S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c952t_closed)⟩
noncomputable def c953M : Machine 4 := unpackMachine4 14977583327
noncomputable def c953tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0f43f130f7fccfc33ccc00c7c0c0030c0cf300000f003f00ff00f0c
noncomputable def c953tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfffff3ff3fcff30ccccf3f0fc0c23ff7ffdf3f7f3d03f4cfd0ff43c2
noncomputable def c953t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3901) c953tl c953tr
noncomputable def c953S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c953t⟩
theorem c953tl_closed : every (GhostNGram.checkLocal c953M c953S 1) c953tl.values = true := by
  decide +kernel
theorem c953tr_closed : every (GhostNGram.checkLocal c953M c953S 1) c953tr.values = true := by
  decide +kernel
theorem c953t_closed : every (GhostNGram.checkLocal c953M c953S 1) c953t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3901) c953tl c953tr (by decide +kernel) c953tl_closed c953tr_closed
noncomputable def c953 : VerifiedNonhalting4 := ⟨c953M,
  GhostNGram.check_neverHalts c953M c953S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c953t_closed)⟩
noncomputable def c954M : Machine 4 := unpackMachine4 14977583347
noncomputable def c954tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f3df0f4f3d0fc7fcc00c4c3dfc33fc0f033f000003c00f303ccc
noncomputable def c954tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3ffffff0fccf33fcff3f0f0bffd03083fd33f7cfd3ff4333
noncomputable def c954t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c954tl c954tr
noncomputable def c954S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c954t⟩
theorem c954tl_closed : every (GhostNGram.checkLocal c954M c954S 1) c954tl.values = true := by
  decide +kernel
theorem c954tr_closed : every (GhostNGram.checkLocal c954M c954S 1) c954tr.values = true := by
  decide +kernel
theorem c954t_closed : every (GhostNGram.checkLocal c954M c954S 1) c954t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c954tl c954tr (by decide +kernel) c954tl_closed c954tr_closed
noncomputable def c954 : VerifiedNonhalting4 := ⟨c954M,
  GhostNGram.check_neverHalts c954M c954S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c954t_closed)⟩
noncomputable def c955M : Machine 4 := unpackMachine4 14977583387
noncomputable def c955tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3f4f3dfcf4c3d00c43f1f0f7cccf033f0cf300000f003f00ff03fcc
noncomputable def c955tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ffffcffcfff0fcff330fcf3f0ccc0c20f08ffdf3f43fdfff4cf3
noncomputable def c955t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c955tl c955tr
noncomputable def c955S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c955t⟩
theorem c955tl_closed : every (GhostNGram.checkLocal c955M c955S 1) c955tl.values = true := by
  decide +kernel
theorem c955tr_closed : every (GhostNGram.checkLocal c955M c955S 1) c955tr.values = true := by
  decide +kernel
theorem c955t_closed : every (GhostNGram.checkLocal c955M c955S 1) c955t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c955tl c955tr (by decide +kernel) c955tl_closed c955tr_closed
noncomputable def c955 : VerifiedNonhalting4 := ⟨c955M,
  GhostNGram.check_neverHalts c955M c955S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c955t_closed)⟩
noncomputable def c956M : Machine 4 := unpackMachine4 14977583427
noncomputable def c956tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfd33f43f130f7c3df3f3ffc0003c00f0f0031
noncomputable def c956tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfffffccf33fcfc3f03083c20ff4ffdfff4333
noncomputable def c956t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c956tl c956tr
noncomputable def c956S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c956t⟩
theorem c956tl_closed : every (GhostNGram.checkLocal c956M c956S 1) c956tl.values = true := by
  decide +kernel
theorem c956tr_closed : every (GhostNGram.checkLocal c956M c956S 1) c956tr.values = true := by
  decide +kernel
theorem c956t_closed : every (GhostNGram.checkLocal c956M c956S 1) c956t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c956tl c956tr (by decide +kernel) c956tl_closed c956tr_closed
noncomputable def c956 : VerifiedNonhalting4 := ⟨c956M,
  GhostNGram.check_neverHalts c956M c956S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c956t_closed)⟩
noncomputable def c957M : Machine 4 := unpackMachine4 14977583447
noncomputable def c957tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x4d5eaccdb15357b7336c50000dcdee9409a800acbd026b99b72f4000000228100019bdca05357ab378dc0000000040135780005084d5edcde3700002b37ba5
noncomputable def c957tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x48045a9b00137b96a6c0005ca6483026a0009e5c09ae6f779700000114c080005ee5302001336e6f56af881599ddabe336e677400008a6483
noncomputable def c957t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1209375701) c957tl c957tr
noncomputable def c957S : GhostNGram.Certificate 4 := ⟨(unpackWindows 13 3 5 0x4db902b2dcdd59be6f76e66accf336800abdca01140010000), (unpackWindows 4 3 5 0x26a9abc0048000), c957t⟩
theorem c957tl_closed : every (GhostNGram.checkLocal c957M c957S 2) c957tl.values = true := by
  decide +kernel
theorem c957tr_closed : every (GhostNGram.checkLocal c957M c957S 2) c957tr.values = true := by
  decide +kernel
theorem c957t_closed : every (GhostNGram.checkLocal c957M c957S 2) c957t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1209375701) c957tl c957tr (by decide +kernel) c957tl_closed c957tr_closed
noncomputable def c957 : VerifiedNonhalting4 := ⟨c957M,
  GhostNGram.check_neverHalts c957M c957S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c957t_closed)⟩
noncomputable def c958M : Machine 4 := unpackMachine4 14977583487
noncomputable def c958tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33f7cfd30f7c3d03f7ffc00c7c3c0003c00f3f03f1
noncomputable def c958tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfffffccf33fcfc3f0f0bc333ff7ffd0308333
noncomputable def c958t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c958tl c958tr
noncomputable def c958S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c958t⟩
theorem c958tl_closed : every (GhostNGram.checkLocal c958M c958S 1) c958tl.values = true := by
  decide +kernel
theorem c958tr_closed : every (GhostNGram.checkLocal c958M c958S 1) c958tr.values = true := by
  decide +kernel
theorem c958t_closed : every (GhostNGram.checkLocal c958M c958S 1) c958t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c958tl c958tr (by decide +kernel) c958tl_closed c958tr_closed
noncomputable def c958 : VerifiedNonhalting4 := ⟨c958M,
  GhostNGram.check_neverHalts c958M c958S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c958t_closed)⟩
noncomputable def c959M : Machine 4 := unpackMachine4 14977583527
noncomputable def c959tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcf3fc0f0f3cc00003c00fc003c0
noncomputable def c959tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30f43310fc7ffcf3f03fc3ff0031
noncomputable def c959tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3324) c959tll c959tlr
noncomputable def c959trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfff43fd3ff4cfd3cf7f3d03f7cfd
noncomputable def c959trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffff3ff3fcff30f0833333cfc3f
noncomputable def c959tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c959trl c959trr
noncomputable def c959t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c959tl c959tr
noncomputable def c959S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c959t⟩
theorem c959tll_closed : every (GhostNGram.checkLocal c959M c959S 1) c959tll.values = true := by
  decide +kernel
theorem c959tlr_closed : every (GhostNGram.checkLocal c959M c959S 1) c959tlr.values = true := by
  decide +kernel
theorem c959tl_closed : every (GhostNGram.checkLocal c959M c959S 1) c959tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3324) c959tll c959tlr (by decide +kernel) c959tll_closed c959tlr_closed
theorem c959trl_closed : every (GhostNGram.checkLocal c959M c959S 1) c959trl.values = true := by
  decide +kernel
theorem c959trr_closed : every (GhostNGram.checkLocal c959M c959S 1) c959trr.values = true := by
  decide +kernel
theorem c959tr_closed : every (GhostNGram.checkLocal c959M c959S 1) c959tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c959trl c959trr (by decide +kernel) c959trl_closed c959trr_closed
theorem c959t_closed : every (GhostNGram.checkLocal c959M c959S 1) c959t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c959tl c959tr (by decide +kernel) c959tl_closed c959tr_closed
noncomputable def c959 : VerifiedNonhalting4 := ⟨c959M,
  GhostNGram.check_neverHalts c959M c959S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c959t_closed)⟩
noncomputable def c960M : Machine 4 := unpackMachine4 14977583547
noncomputable def c960tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfd33f43f130f7c3df3f3ffc0003c00f0f0031
noncomputable def c960tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfffffccf33fcfc3f03083c20ff4ffdfff4333
noncomputable def c960t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c960tl c960tr
noncomputable def c960S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c960t⟩
theorem c960tl_closed : every (GhostNGram.checkLocal c960M c960S 1) c960tl.values = true := by
  decide +kernel
theorem c960tr_closed : every (GhostNGram.checkLocal c960M c960S 1) c960tr.values = true := by
  decide +kernel
theorem c960t_closed : every (GhostNGram.checkLocal c960M c960S 1) c960t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c960tl c960tr (by decide +kernel) c960tl_closed c960tr_closed
noncomputable def c960 : VerifiedNonhalting4 := ⟨c960M,
  GhostNGram.check_neverHalts c960M c960S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c960t_closed)⟩
noncomputable def c961M : Machine 4 := unpackMachine4 14977583587
noncomputable def c961tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33f7cfd30f7c3d03f7ffc00c7c3c0003c00f3f03f1
noncomputable def c961tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fffffff0fccfff3fc33333cc0c23ff7ffd0f08ff3
noncomputable def c961t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c961tl c961tr
noncomputable def c961S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c961t⟩
theorem c961tl_closed : every (GhostNGram.checkLocal c961M c961S 1) c961tl.values = true := by
  decide +kernel
theorem c961tr_closed : every (GhostNGram.checkLocal c961M c961S 1) c961tr.values = true := by
  decide +kernel
theorem c961t_closed : every (GhostNGram.checkLocal c961M c961S 1) c961t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c961tl c961tr (by decide +kernel) c961tl_closed c961tr_closed
noncomputable def c961 : VerifiedNonhalting4 := ⟨c961M,
  GhostNGram.check_neverHalts c961M c961S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c961t_closed)⟩
noncomputable def c962M : Machine 4 := unpackMachine4 14983991207
noncomputable def c962tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x333d3cf7c3dc0f4c3d0cf7cc000c7f000003c00330003d
noncomputable def c962tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cfff3f33cfc3f0cfcccef33bcc20308cc20338333
noncomputable def c962t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16189) c962tl c962tr
noncomputable def c962S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c962t⟩
theorem c962tl_closed : every (GhostNGram.checkLocal c962M c962S 1) c962tl.values = true := by
  decide +kernel
theorem c962tr_closed : every (GhostNGram.checkLocal c962M c962S 1) c962tr.values = true := by
  decide +kernel
theorem c962t_closed : every (GhostNGram.checkLocal c962M c962S 1) c962t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16189) c962tl c962tr (by decide +kernel) c962tl_closed c962tr_closed
noncomputable def c962 : VerifiedNonhalting4 := ⟨c962M,
  GhostNGram.check_neverHalts c962M c962S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c962t_closed)⟩
noncomputable def c963M : Machine 4 := unpackMachine4 14987191207
noncomputable def c963tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf703130f7c3d3303cc00003c00fc00031
noncomputable def c963tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc038cc2f30800e0c080c23cf7f3d000b0c2
noncomputable def c963tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13117) c963tll c963tlr
noncomputable def c963trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xccf03330cfc33333bccecc380cec338033
noncomputable def c963trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3f0cff33f3cffcf33ccff3333cfc3f
noncomputable def c963tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13107) c963trl c963trr
noncomputable def c963t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 782) c963tl c963tr
noncomputable def c963S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c963t⟩
theorem c963tll_closed : every (GhostNGram.checkLocal c963M c963S 1) c963tll.values = true := by
  decide +kernel
theorem c963tlr_closed : every (GhostNGram.checkLocal c963M c963S 1) c963tlr.values = true := by
  decide +kernel
theorem c963tl_closed : every (GhostNGram.checkLocal c963M c963S 1) c963tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13117) c963tll c963tlr (by decide +kernel) c963tll_closed c963tlr_closed
theorem c963trl_closed : every (GhostNGram.checkLocal c963M c963S 1) c963trl.values = true := by
  decide +kernel
theorem c963trr_closed : every (GhostNGram.checkLocal c963M c963S 1) c963trr.values = true := by
  decide +kernel
theorem c963tr_closed : every (GhostNGram.checkLocal c963M c963S 1) c963tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13107) c963trl c963trr (by decide +kernel) c963trl_closed c963trr_closed
theorem c963t_closed : every (GhostNGram.checkLocal c963M c963S 1) c963t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 782) c963tl c963tr (by decide +kernel) c963tl_closed c963tr_closed
noncomputable def c963 : VerifiedNonhalting4 := ⟨c963M,
  GhostNGram.check_neverHalts c963M c963S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c963t_closed)⟩
noncomputable def c964M : Machine 4 := unpackMachine4 14990391207
noncomputable def c964tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30313303cc000c4f000000c00f003f00
noncomputable def c964tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30c23cf7f3d030833dc0f4c3df0f733d
noncomputable def c964tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c964tll c964tlr
noncomputable def c964trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f330ccf3333cccccef3080cec33bcce
noncomputable def c964trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcff33f3cffc3ff3cc03fc0fc33f
noncomputable def c964tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3315) c964trl c964trr
noncomputable def c964t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3266) c964tl c964tr
noncomputable def c964S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c964t⟩
theorem c964tll_closed : every (GhostNGram.checkLocal c964M c964S 1) c964tll.values = true := by
  decide +kernel
theorem c964tlr_closed : every (GhostNGram.checkLocal c964M c964S 1) c964tlr.values = true := by
  decide +kernel
theorem c964tl_closed : every (GhostNGram.checkLocal c964M c964S 1) c964tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c964tll c964tlr (by decide +kernel) c964tll_closed c964tlr_closed
theorem c964trl_closed : every (GhostNGram.checkLocal c964M c964S 1) c964trl.values = true := by
  decide +kernel
theorem c964trr_closed : every (GhostNGram.checkLocal c964M c964S 1) c964trr.values = true := by
  decide +kernel
theorem c964tr_closed : every (GhostNGram.checkLocal c964M c964S 1) c964tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3315) c964trl c964trr (by decide +kernel) c964trl_closed c964trr_closed
theorem c964t_closed : every (GhostNGram.checkLocal c964M c964S 1) c964t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3266) c964tl c964tr (by decide +kernel) c964tl_closed c964tr_closed
noncomputable def c964 : VerifiedNonhalting4 := ⟨c964M,
  GhostNGram.check_neverHalts c964M c964S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c964t_closed)⟩
noncomputable def c965M : Machine 4 := unpackMachine4 14999991207
noncomputable def c965tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33d0cc4c3df0f7cc00003c00fc00031
noncomputable def c965tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3f0ccccf3f0fcccefcf40c2033bcce
noncomputable def c965t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3901) c965tl c965tr
noncomputable def c965S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c965t⟩
theorem c965tl_closed : every (GhostNGram.checkLocal c965M c965S 1) c965tl.values = true := by
  decide +kernel
theorem c965tr_closed : every (GhostNGram.checkLocal c965M c965S 1) c965tr.values = true := by
  decide +kernel
theorem c965t_closed : every (GhostNGram.checkLocal c965M c965S 1) c965t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3901) c965tl c965tr (by decide +kernel) c965tl_closed c965tr_closed
noncomputable def c965 : VerifiedNonhalting4 := ⟨c965M,
  GhostNGram.check_neverHalts c965M c965S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c965t_closed)⟩
noncomputable def c966M : Machine 4 := unpackMachine4 15003191207
noncomputable def c966tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c0e0038c0e0c0bf3d00080c2f0f403130f7f000003c00f300f3d
noncomputable def c966tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f3ff3cfc3ffccc3333ccccf330cfcce00cc0ce3c3bf0e333bc33
noncomputable def c966t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 782) c966tl c966tr
noncomputable def c966S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c966t⟩
theorem c966tl_closed : every (GhostNGram.checkLocal c966M c966S 1) c966tl.values = true := by
  decide +kernel
theorem c966tr_closed : every (GhostNGram.checkLocal c966M c966S 1) c966tr.values = true := by
  decide +kernel
theorem c966t_closed : every (GhostNGram.checkLocal c966M c966S 1) c966t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 782) c966tl c966tr (by decide +kernel) c966tl_closed c966tr_closed
noncomputable def c966 : VerifiedNonhalting4 := ⟨c966M,
  GhostNGram.check_neverHalts c966M c966S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c966t_closed)⟩
noncomputable def c967M : Machine 4 := unpackMachine4 15006391207
noncomputable def c967tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cf4c3df0f433d3303cc00003c00fc00031
noncomputable def c967tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcffc3f0cfcf3ff33833303080ce3338cf3
noncomputable def c967t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16189) c967tl c967tr
noncomputable def c967S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c967t⟩
theorem c967tl_closed : every (GhostNGram.checkLocal c967M c967S 1) c967tl.values = true := by
  decide +kernel
theorem c967tr_closed : every (GhostNGram.checkLocal c967M c967S 1) c967tr.values = true := by
  decide +kernel
theorem c967t_closed : every (GhostNGram.checkLocal c967M c967S 1) c967t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16189) c967tl c967tr (by decide +kernel) c967tl_closed c967tr_closed
noncomputable def c967 : VerifiedNonhalting4 := ⟨c967M,
  GhostNGram.check_neverHalts c967M c967S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c967t_closed)⟩
noncomputable def c968M : Machine 4 := unpackMachine4 15015991207
noncomputable def c968t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33cfc3f33fbcfe0ccfc3d03080310003c0030f40fe
noncomputable def c968S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c968t⟩
theorem c968t_closed : every (GhostNGram.checkLocal c968M c968S 1) c968t.values = true := by
  decide +kernel
noncomputable def c968 : VerifiedNonhalting4 := ⟨c968M,
  GhostNGram.check_neverHalts c968M c968S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c968t_closed)⟩
noncomputable def c969M : Machine 4 := unpackMachine4 15019191207
noncomputable def c969t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0fccf330ffcfe03f8cfe0cccc3ef0080c230f4000f000031f0f7c3e
noncomputable def c969S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c969t⟩
theorem c969t_closed : every (GhostNGram.checkLocal c969M c969S 1) c969t.values = true := by
  decide +kernel
noncomputable def c969 : VerifiedNonhalting4 := ⟨c969M,
  GhostNGram.check_neverHalts c969M c969S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c969t_closed)⟩
noncomputable def c970M : Machine 4 := unpackMachine4 15022391207
noncomputable def c970t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3ff0fc33333fbcfe33cfc3d03080310003c0030f40fe
noncomputable def c970S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c970t⟩
theorem c970t_closed : every (GhostNGram.checkLocal c970M c970S 1) c970t.values = true := by
  decide +kernel
noncomputable def c970 : VerifiedNonhalting4 := ⟨c970M,
  GhostNGram.check_neverHalts c970M c970S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c970t_closed)⟩
noncomputable def c971M : Machine 4 := unpackMachine4 14977599267
noncomputable def c971tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc008c3df0f7c0c0003c003030031
noncomputable def c971tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3fc0ff33fccf330cfc330ccfc3f
noncomputable def c971t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c971tl c971tr
noncomputable def c971S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c971t⟩
theorem c971tl_closed : every (GhostNGram.checkLocal c971M c971S 1) c971tl.values = true := by
  decide +kernel
theorem c971tr_closed : every (GhostNGram.checkLocal c971M c971S 1) c971tr.values = true := by
  decide +kernel
theorem c971t_closed : every (GhostNGram.checkLocal c971M c971S 1) c971t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c971tl c971tr (by decide +kernel) c971tl_closed c971tr_closed
noncomputable def c971 : VerifiedNonhalting4 := ⟨c971M,
  GhostNGram.check_neverHalts c971M c971S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c971t_closed)⟩
noncomputable def c972M : Machine 4 := unpackMachine4 14977599327
noncomputable def c972t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cff03fccff33cc0c20ccfc3f30f7c0c00c400c0003c003033c3d
noncomputable def c972S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c972t⟩
theorem c972t_closed : every (GhostNGram.checkLocal c972M c972S 1) c972t.values = true := by
  decide +kernel
noncomputable def c972 : VerifiedNonhalting4 := ⟨c972M,
  GhostNGram.check_neverHalts c972M c972S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c972t_closed)⟩
noncomputable def c973M : Machine 4 := unpackMachine4 14977599467
noncomputable def c973t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3fc0ff33fcc3f0ccccf3f0ffc0230f7c3df0f0000f000c3c00c40c2
noncomputable def c973S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c973t⟩
theorem c973t_closed : every (GhostNGram.checkLocal c973M c973S 1) c973t.values = true := by
  decide +kernel
noncomputable def c973 : VerifiedNonhalting4 := ⟨c973M,
  GhostNGram.check_neverHalts c973M c973S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c973t_closed)⟩
noncomputable def c974M : Machine 4 := unpackMachine4 14977599527
noncomputable def c974tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfff03fc3ff0cfcfcf00fcf3f3c3cff00c3cf300000f003f000f00f3c
noncomputable def c974tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fff33ffcfffcfcff3f0fc0ff0ccff3d030bc3d0cc4c3d3cf4cf3
noncomputable def c974t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 49) c974tl c974tr
noncomputable def c974S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c974t⟩
theorem c974tl_closed : every (GhostNGram.checkLocal c974M c974S 1) c974tl.values = true := by
  decide +kernel
theorem c974tr_closed : every (GhostNGram.checkLocal c974M c974S 1) c974tr.values = true := by
  decide +kernel
theorem c974t_closed : every (GhostNGram.checkLocal c974M c974S 1) c974t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 49) c974tl c974tr (by decide +kernel) c974tl_closed c974tr_closed
noncomputable def c974 : VerifiedNonhalting4 := ⟨c974M,
  GhostNGram.check_neverHalts c974M c974S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c974t_closed)⟩
noncomputable def c975M : Machine 4 := unpackMachine4 16260647227
noncomputable def c975tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcce330bcc20308cf1f3c70c2c0c70cc00c700c000000c0333c31
noncomputable def c975tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f3fccfcf3ff0fccf3f3cc33f3ccc333ccccfce0f3b3ceff3bf33
noncomputable def c975t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15566) c975tl c975tr
noncomputable def c975S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c975t⟩
theorem c975tl_closed : every (GhostNGram.checkLocal c975M c975S 1) c975tl.values = true := by
  decide +kernel
theorem c975tr_closed : every (GhostNGram.checkLocal c975M c975S 1) c975tr.values = true := by
  decide +kernel
theorem c975t_closed : every (GhostNGram.checkLocal c975M c975S 1) c975t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15566) c975tl c975tr (by decide +kernel) c975tl_closed c975tr_closed
noncomputable def c975 : VerifiedNonhalting4 := ⟨c975M,
  GhostNGram.check_neverHalts c975M c975S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c975t_closed)⟩
noncomputable def c976M : Machine 4 := unpackMachine4 16260647247
noncomputable def c976t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfc0fff0f33c0fff33300cccf3330c3ccf0ce0030bc0c2c00c40000f00300031fc0c7f0ce
noncomputable def c976S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 5 3 2 0x3f3c3f00), c976t⟩
theorem c976t_closed : every (GhostNGram.checkLocal c976M c976S 2) c976t.values = true := by
  decide +kernel
noncomputable def c976 : VerifiedNonhalting4 := ⟨c976M,
  GhostNGram.check_neverHalts c976M c976S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c976t_closed)⟩
noncomputable def c977M : Machine 4 := unpackMachine4 16260647267
noncomputable def c977tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf1c0c7c3133c70cc000300c0330031
noncomputable def c977tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf38ccef33bcc2030b0c2330800e
noncomputable def c977tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 2) c977tll c977tlr
noncomputable def c977trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcccfc330ccf0333f3bfce00ccc33
noncomputable def c977trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcff33f3cffc3ffccccf3f3cc33f
noncomputable def c977tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3891) c977trl c977trr
noncomputable def c977t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13262) c977tl c977tr
noncomputable def c977S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c977t⟩
theorem c977tll_closed : every (GhostNGram.checkLocal c977M c977S 1) c977tll.values = true := by
  decide +kernel
theorem c977tlr_closed : every (GhostNGram.checkLocal c977M c977S 1) c977tlr.values = true := by
  decide +kernel
theorem c977tl_closed : every (GhostNGram.checkLocal c977M c977S 1) c977tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 2) c977tll c977tlr (by decide +kernel) c977tll_closed c977tlr_closed
theorem c977trl_closed : every (GhostNGram.checkLocal c977M c977S 1) c977trl.values = true := by
  decide +kernel
theorem c977trr_closed : every (GhostNGram.checkLocal c977M c977S 1) c977trr.values = true := by
  decide +kernel
theorem c977tr_closed : every (GhostNGram.checkLocal c977M c977S 1) c977tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3891) c977trl c977trr (by decide +kernel) c977trl_closed c977trr_closed
theorem c977t_closed : every (GhostNGram.checkLocal c977M c977S 1) c977t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13262) c977tl c977tr (by decide +kernel) c977tl_closed c977tr_closed
noncomputable def c977 : VerifiedNonhalting4 := ⟨c977M,
  GhostNGram.check_neverHalts c977M c977S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c977t_closed)⟩
noncomputable def c978M : Machine 4 := unpackMachine4 16260647287
noncomputable def c978tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3100c703130c40cc000000cc0330cc
noncomputable def c978tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cce033b0ce3338cc2f3c40c2c30bcc2
noncomputable def c978tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3313) c978tll c978tlr
noncomputable def c978trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf33f0cc333cccc033cf38fceff38c33
noncomputable def c978trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcff33f3cffc3f33cfcf300fc33f
noncomputable def c978tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16179) c978trl c978trr
noncomputable def c978t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 974) c978tl c978tr
noncomputable def c978S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c978t⟩
theorem c978tll_closed : every (GhostNGram.checkLocal c978M c978S 1) c978tll.values = true := by
  decide +kernel
theorem c978tlr_closed : every (GhostNGram.checkLocal c978M c978S 1) c978tlr.values = true := by
  decide +kernel
theorem c978tl_closed : every (GhostNGram.checkLocal c978M c978S 1) c978tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3313) c978tll c978tlr (by decide +kernel) c978tll_closed c978tlr_closed
theorem c978trl_closed : every (GhostNGram.checkLocal c978M c978S 1) c978trl.values = true := by
  decide +kernel
theorem c978trr_closed : every (GhostNGram.checkLocal c978M c978S 1) c978trr.values = true := by
  decide +kernel
theorem c978tr_closed : every (GhostNGram.checkLocal c978M c978S 1) c978tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16179) c978trl c978trr (by decide +kernel) c978trl_closed c978trr_closed
theorem c978t_closed : every (GhostNGram.checkLocal c978M c978S 1) c978t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 974) c978tl c978tr (by decide +kernel) c978tl_closed c978tr_closed
noncomputable def c978 : VerifiedNonhalting4 := ⟨c978M,
  GhostNGram.check_neverHalts c978M c978S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c978t_closed)⟩
noncomputable def c979M : Machine 4 := unpackMachine4 16260647347
noncomputable def c979t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcf3f0ffcce0338cce0cccc31f0c700c000000c00c40c2
noncomputable def c979S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c979t⟩
theorem c979t_closed : every (GhostNGram.checkLocal c979M c979S 1) c979t.values = true := by
  decide +kernel
noncomputable def c979 : VerifiedNonhalting4 := ⟨c979M,
  GhostNGram.check_neverHalts c979M c979S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c979t_closed)⟩
noncomputable def c980M : Machine 4 := unpackMachine4 16260647367
noncomputable def c980tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x308002300bc0200c4c31000000cc033c31
noncomputable def c980tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0fccf300fcc3f30cfc33333bcce00cc333
noncomputable def c980t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 206) c980tl c980tr
noncomputable def c980S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c980t⟩
theorem c980tl_closed : every (GhostNGram.checkLocal c980M c980S 1) c980tl.values = true := by
  decide +kernel
theorem c980tr_closed : every (GhostNGram.checkLocal c980M c980S 1) c980tr.values = true := by
  decide +kernel
theorem c980t_closed : every (GhostNGram.checkLocal c980M c980S 1) c980t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 206) c980tl c980tr (by decide +kernel) c980tl_closed c980tr_closed
noncomputable def c980 : VerifiedNonhalting4 := ⟨c980M,
  GhostNGram.check_neverHalts c980M c980S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c980t_closed)⟩
noncomputable def c981M : Machine 4 := unpackMachine4 16260647387
noncomputable def c981t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33cfc3f30cfc330ccc0c23338031000300cf0c7cce
noncomputable def c981S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c981t⟩
theorem c981t_closed : every (GhostNGram.checkLocal c981M c981S 1) c981t.values = true := by
  decide +kernel
noncomputable def c981 : VerifiedNonhalting4 := ⟨c981M,
  GhostNGram.check_neverHalts c981M c981S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c981t_closed)⟩
noncomputable def c982M : Machine 4 := unpackMachine4 16260647447
noncomputable def c982tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3c0c20033800c2cc0c7f031c03080031c00c7003c00000003cf00f03031
noncomputable def c982tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf03ffc0ff30f3fcccc30f3fc3cf0333f0ccff0cef0338f0ce00cccf333
noncomputable def c982t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196814) c982tl c982tr
noncomputable def c982S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 7 3 2 0x3f3f30fcc00), c982t⟩
theorem c982tl_closed : every (GhostNGram.checkLocal c982M c982S 2) c982tl.values = true := by
  decide +kernel
theorem c982tr_closed : every (GhostNGram.checkLocal c982M c982S 2) c982tr.values = true := by
  decide +kernel
theorem c982t_closed : every (GhostNGram.checkLocal c982M c982S 2) c982t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196814) c982tl c982tr (by decide +kernel) c982tl_closed c982tr_closed
noncomputable def c982 : VerifiedNonhalting4 := ⟨c982M,
  GhostNGram.check_neverHalts c982M c982S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c982t_closed)⟩
noncomputable def c983M : Machine 4 := unpackMachine4 16260647467
noncomputable def c983tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc31c3f0031c0c703c000300000f00fc
noncomputable def c983tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xce330bcc230380c233c7cf1300b0c2
noncomputable def c983tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15409) c983tll c983tlr
noncomputable def c983trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf33ff38333cccf3ce333bcce0f38fce
noncomputable def c983trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3f0cff33f3cff03f33cfcf300ffc3f
noncomputable def c983tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16179) c983trl c983trr
noncomputable def c983t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12494) c983tl c983tr
noncomputable def c983S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c983t⟩
theorem c983tll_closed : every (GhostNGram.checkLocal c983M c983S 1) c983tll.values = true := by
  decide +kernel
theorem c983tlr_closed : every (GhostNGram.checkLocal c983M c983S 1) c983tlr.values = true := by
  decide +kernel
theorem c983tl_closed : every (GhostNGram.checkLocal c983M c983S 1) c983tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15409) c983tll c983tlr (by decide +kernel) c983tll_closed c983tlr_closed
theorem c983trl_closed : every (GhostNGram.checkLocal c983M c983S 1) c983trl.values = true := by
  decide +kernel
theorem c983trr_closed : every (GhostNGram.checkLocal c983M c983S 1) c983trr.values = true := by
  decide +kernel
theorem c983tr_closed : every (GhostNGram.checkLocal c983M c983S 1) c983tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16179) c983trl c983trr (by decide +kernel) c983trl_closed c983trr_closed
theorem c983t_closed : every (GhostNGram.checkLocal c983M c983S 1) c983t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12494) c983tl c983tr (by decide +kernel) c983tl_closed c983tr_closed
noncomputable def c983 : VerifiedNonhalting4 := ⟨c983M,
  GhostNGram.check_neverHalts c983M c983S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c983t_closed)⟩
noncomputable def c984M : Machine 4 := unpackMachine4 16260647487
noncomputable def c984tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf38ccef338cc2030b0c2f308cf1c0c7c31c3f0000c0f00fc00c7cf1
noncomputable def c984tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcff33f3cffc3ff3ccc3f0cfff33ccccf33f0ccfceff38c330ccccf3
noncomputable def c984t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13262) c984tl c984tr
noncomputable def c984S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c984t⟩
theorem c984tl_closed : every (GhostNGram.checkLocal c984M c984S 1) c984tl.values = true := by
  decide +kernel
theorem c984tr_closed : every (GhostNGram.checkLocal c984M c984S 1) c984tr.values = true := by
  decide +kernel
theorem c984t_closed : every (GhostNGram.checkLocal c984M c984S 1) c984t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13262) c984tl c984tr (by decide +kernel) c984tl_closed c984tr_closed
noncomputable def c984 : VerifiedNonhalting4 := ⟨c984M,
  GhostNGram.check_neverHalts c984M c984S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c984t_closed)⟩
noncomputable def c985M : Machine 4 := unpackMachine4 16260647587
noncomputable def c985t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cf3f0ffcce0ccccf3f0c40c2000303c00c4cce
noncomputable def c985S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c985t⟩
theorem c985t_closed : every (GhostNGram.checkLocal c985M c985S 1) c985t.values = true := by
  decide +kernel
noncomputable def c985 : VerifiedNonhalting4 := ⟨c985M,
  GhostNGram.check_neverHalts c985M c985S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c985t_closed)⟩
noncomputable def c986M : Machine 4 := unpackMachine4 16263935207
noncomputable def c986t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c0fcf0ce00ccc30f3fc0c7c03d000033000000c400c2
noncomputable def c986S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0x3c3f00), c986t⟩
theorem c986t_closed : every (GhostNGram.checkLocal c986M c986S 2) c986t.values = true := by
  decide +kernel
noncomputable def c986 : VerifiedNonhalting4 := ⟨c986M,
  GhostNGram.check_neverHalts c986M c986S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c986t_closed)⟩
noncomputable def c987M : Machine 4 := unpackMachine4 16267047207
noncomputable def c987tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30c2f3c4002030bc310000031c0c4cf1
noncomputable def c987tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf38ccef3380cef30800ec03b0ce
noncomputable def c987tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3266) c987tll c987tlr
noncomputable def c987trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcccfc330ccf0333f3bfce00ccc33
noncomputable def c987trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcff33f3cffc3ffccccf3f3cc33f
noncomputable def c987tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3891) c987trl c987trr
noncomputable def c987t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13262) c987tl c987tr
noncomputable def c987S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c987t⟩
theorem c987tll_closed : every (GhostNGram.checkLocal c987M c987S 1) c987tll.values = true := by
  decide +kernel
theorem c987tlr_closed : every (GhostNGram.checkLocal c987M c987S 1) c987tlr.values = true := by
  decide +kernel
theorem c987tl_closed : every (GhostNGram.checkLocal c987M c987S 1) c987tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3266) c987tll c987tlr (by decide +kernel) c987tll_closed c987tlr_closed
theorem c987trl_closed : every (GhostNGram.checkLocal c987M c987S 1) c987trl.values = true := by
  decide +kernel
theorem c987trr_closed : every (GhostNGram.checkLocal c987M c987S 1) c987trr.values = true := by
  decide +kernel
theorem c987tr_closed : every (GhostNGram.checkLocal c987M c987S 1) c987tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3891) c987trl c987trr (by decide +kernel) c987trl_closed c987trr_closed
theorem c987t_closed : every (GhostNGram.checkLocal c987M c987S 1) c987t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13262) c987tl c987tr (by decide +kernel) c987tl_closed c987tr_closed
noncomputable def c987 : VerifiedNonhalting4 := ⟨c987M,
  GhostNGram.check_neverHalts c987M c987S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c987t_closed)⟩
noncomputable def c988M : Machine 4 := unpackMachine4 16270247207
noncomputable def c988tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3c0ce3c33800cec030bc0c2c033b3031fc0c700310000000310c0c400c2
noncomputable def c988tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf03ffc0ff003ffc3cc003ff00fff3330c3cfc33300ccf03333cccf30f3
noncomputable def c988t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258254) c988tl c988tr
noncomputable def c988S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 7 3 2 0x3f3f30fcc00), c988t⟩
theorem c988tl_closed : every (GhostNGram.checkLocal c988M c988S 2) c988tl.values = true := by
  decide +kernel
theorem c988tr_closed : every (GhostNGram.checkLocal c988M c988S 2) c988tr.values = true := by
  decide +kernel
theorem c988t_closed : every (GhostNGram.checkLocal c988M c988S 2) c988t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258254) c988tl c988tr (by decide +kernel) c988tl_closed c988tr_closed
noncomputable def c988 : VerifiedNonhalting4 := ⟨c988M,
  GhostNGram.check_neverHalts c988M c988S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c988t_closed)⟩
noncomputable def c989M : Machine 4 := unpackMachine4 16276647227
noncomputable def c989tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xffcc7f3310fcc7fc31fc0c40c310ccc43f0c33f00330c33300000000c00c0c030f000031
noncomputable def c989tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3fcfcfc3f3ccfc3cf300ccc30f33c0fcf3ce03338fcce0030bfcf1fcfc7fff13c338ffce
noncomputable def c989t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258289) c989tl c989tr
noncomputable def c989S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c989t⟩
theorem c989tl_closed : every (GhostNGram.checkLocal c989M c989S 2) c989tl.values = true := by
  decide +kernel
theorem c989tr_closed : every (GhostNGram.checkLocal c989M c989S 2) c989tr.values = true := by
  decide +kernel
theorem c989t_closed : every (GhostNGram.checkLocal c989M c989S 2) c989t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258289) c989tl c989tr (by decide +kernel) c989tl_closed c989tr_closed
noncomputable def c989 : VerifiedNonhalting4 := ⟨c989M,
  GhostNGram.check_neverHalts c989M c989S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c989t_closed)⟩
noncomputable def c990M : Machine 4 := unpackMachine4 16276647247
noncomputable def c990tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xcff10cfc7f3f1333c7ff31303c4c3f1030c40031fc0c4330c000000f000fc33fc31
noncomputable def c990tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xff3f3f0fc0f3f0f3cc03330c3ccf03f03f38f0ce3f33833c2fffc400c20ff08ffce
noncomputable def c990t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16369) c990tl c990tr
noncomputable def c990S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 3 3 2 0xf0c0), c990t⟩
theorem c990tl_closed : every (GhostNGram.checkLocal c990M c990S 2) c990tl.values = true := by
  decide +kernel
theorem c990tr_closed : every (GhostNGram.checkLocal c990M c990S 2) c990tr.values = true := by
  decide +kernel
theorem c990t_closed : every (GhostNGram.checkLocal c990M c990S 2) c990t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16369) c990tl c990tr (by decide +kernel) c990tl_closed c990tr_closed
noncomputable def c990 : VerifiedNonhalting4 := ⟨c990M,
  GhostNGram.check_neverHalts c990M c990S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c990t_closed)⟩
noncomputable def c991M : Machine 4 := unpackMachine4 16276647267
noncomputable def c991t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0fccf3f3ccf33f338333fccf0c2f0c40c2fc300000c30f0c00c4cce
noncomputable def c991S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c991t⟩
theorem c991t_closed : every (GhostNGram.checkLocal c991M c991S 1) c991t.values = true := by
  decide +kernel
noncomputable def c991 : VerifiedNonhalting4 := ⟨c991M,
  GhostNGram.check_neverHalts c991M c991S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c991t_closed)⟩
noncomputable def c992M : Machine 4 := unpackMachine4 16276647287
noncomputable def c992tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc7330c3cc33f30c30c33c30c00000030cc0c30330c
noncomputable def c992tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf0cef030830cecc33b00c23c0c7f03100308c0c2
noncomputable def c992tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196657) c992tll c992tlr
noncomputable def c992trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc03ccf333fcccc00f3f0ccc333300ccf033330ccf3333
noncomputable def c992trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f03f0c0ff303f3c0fcf0f3f03cc30f3cc3cff0f3
noncomputable def c992tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49395) c992trl c992trr
noncomputable def c992t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258254) c992tl c992tr
noncomputable def c992S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c992t⟩
theorem c992tll_closed : every (GhostNGram.checkLocal c992M c992S 2) c992tll.values = true := by
  decide +kernel
theorem c992tlr_closed : every (GhostNGram.checkLocal c992M c992S 2) c992tlr.values = true := by
  decide +kernel
theorem c992tl_closed : every (GhostNGram.checkLocal c992M c992S 2) c992tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196657) c992tll c992tlr (by decide +kernel) c992tll_closed c992tlr_closed
theorem c992trl_closed : every (GhostNGram.checkLocal c992M c992S 2) c992trl.values = true := by
  decide +kernel
theorem c992trr_closed : every (GhostNGram.checkLocal c992M c992S 2) c992trr.values = true := by
  decide +kernel
theorem c992tr_closed : every (GhostNGram.checkLocal c992M c992S 2) c992tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49395) c992trl c992trr (by decide +kernel) c992trl_closed c992trr_closed
theorem c992t_closed : every (GhostNGram.checkLocal c992M c992S 2) c992t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258254) c992tl c992tr (by decide +kernel) c992tl_closed c992tr_closed
noncomputable def c992 : VerifiedNonhalting4 := ⟨c992M,
  GhostNGram.check_neverHalts c992M c992S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c992t_closed)⟩
noncomputable def c993M : Machine 4 := unpackMachine4 16276647327
noncomputable def c993tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xff3c7f3f1fccc7ff31fc3c40031fc0c4330c000000c0c0fc33fc31
noncomputable def c993tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3ccfcff3f0f3ccf03f3f0fcffce00cccfcce00308f0ce3cf3830f3
noncomputable def c993t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 262129) c993tl c993tr
noncomputable def c993S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c993t⟩
theorem c993tl_closed : every (GhostNGram.checkLocal c993M c993S 2) c993tl.values = true := by
  decide +kernel
theorem c993tr_closed : every (GhostNGram.checkLocal c993M c993S 2) c993tr.values = true := by
  decide +kernel
theorem c993t_closed : every (GhostNGram.checkLocal c993M c993S 2) c993t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 262129) c993tl c993tr (by decide +kernel) c993tl_closed c993tr_closed
noncomputable def c993 : VerifiedNonhalting4 := ⟨c993M,
  GhostNGram.check_neverHalts c993M c993S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c993t_closed)⟩
noncomputable def c994M : Machine 4 := unpackMachine4 16276647367
noncomputable def c994tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfcfc7fff1ffcc7f0f1ff3c7f031ff0c43f0c00000330c000c7f331
noncomputable def c994tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3ccfcff3f0f3ccf03f3f0fcffce00cccfcce03038f0ce3cf3830f3
noncomputable def c994t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 194) c994tl c994tr
noncomputable def c994S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c994t⟩
theorem c994tl_closed : every (GhostNGram.checkLocal c994M c994S 2) c994tl.values = true := by
  decide +kernel
theorem c994tr_closed : every (GhostNGram.checkLocal c994M c994S 2) c994tr.values = true := by
  decide +kernel
theorem c994t_closed : every (GhostNGram.checkLocal c994M c994S 2) c994t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 194) c994tl c994tr (by decide +kernel) c994tl_closed c994tr_closed
noncomputable def c994 : VerifiedNonhalting4 := ⟨c994M,
  GhostNGram.check_neverHalts c994M c994S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c994t_closed)⟩
noncomputable def c995M : Machine 4 := unpackMachine4 16276647387
noncomputable def c995tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3f3f1fc3c7fcf10fcc43331fccc7ff31030c40031fc0c4330c0000003000fc33fc31
noncomputable def c995tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3ccfcff3f030fc3cf33c0fcfc3f00cccf3ce3ff380cce00308f0ce3f33830f3
noncomputable def c995t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 262129) c995tl c995tr
noncomputable def c995S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c995t⟩
theorem c995tl_closed : every (GhostNGram.checkLocal c995M c995S 2) c995tl.values = true := by
  decide +kernel
theorem c995tr_closed : every (GhostNGram.checkLocal c995M c995S 2) c995tr.values = true := by
  decide +kernel
theorem c995t_closed : every (GhostNGram.checkLocal c995M c995S 2) c995t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 262129) c995tl c995tr (by decide +kernel) c995tl_closed c995tr_closed
noncomputable def c995 : VerifiedNonhalting4 := ⟨c995M,
  GhostNGram.check_neverHalts c995M c995S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c995t_closed)⟩
noncomputable def c996M : Machine 4 := unpackMachine4 16276647447
noncomputable def c996tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3f3f10cfc4f3f13c3c7fc31ffcc4fcf1fc0c43f3c000c4333c000000f0003cf00c31
noncomputable def c996tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xff3f3c0fcfc3f0c3ccffce00ccc3cf303f38fcce0cf3800c23ffc7fff13c3383fce
noncomputable def c996t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16369) c996tl c996tr
noncomputable def c996S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 3 3 2 0xf0c0), c996t⟩
theorem c996tl_closed : every (GhostNGram.checkLocal c996M c996S 2) c996tl.values = true := by
  decide +kernel
theorem c996tr_closed : every (GhostNGram.checkLocal c996M c996S 2) c996tr.values = true := by
  decide +kernel
theorem c996t_closed : every (GhostNGram.checkLocal c996M c996S 2) c996t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16369) c996tl c996tr (by decide +kernel) c996tl_closed c996tr_closed
noncomputable def c996 : VerifiedNonhalting4 := ⟨c996M,
  GhostNGram.check_neverHalts c996M c996S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c996t_closed)⟩
noncomputable def c997M : Machine 4 := unpackMachine4 16276647467
noncomputable def c997tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xffcc7f031030c7fc3103cf03f3c000000f000ccf00031
noncomputable def c997tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf0c23ffc7fff10030bf3f13f3c433f13cfc43ff1
noncomputable def c997tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61681) c997tll c997tlr
noncomputable def c997trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3fce3f33833ce03f38ffc20cf08f3c20ff08f0ce
noncomputable def c997trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xff3f0ccfc0f3f0fcfcf03f00ccc30f30f3ccfc3f
noncomputable def c997tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65486) c997trl c997trr
noncomputable def c997t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64706) c997tl c997tr
noncomputable def c997S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 3 3 2 0xf0c0), c997t⟩
theorem c997tll_closed : every (GhostNGram.checkLocal c997M c997S 2) c997tll.values = true := by
  decide +kernel
theorem c997tlr_closed : every (GhostNGram.checkLocal c997M c997S 2) c997tlr.values = true := by
  decide +kernel
theorem c997tl_closed : every (GhostNGram.checkLocal c997M c997S 2) c997tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61681) c997tll c997tlr (by decide +kernel) c997tll_closed c997tlr_closed
theorem c997trl_closed : every (GhostNGram.checkLocal c997M c997S 2) c997trl.values = true := by
  decide +kernel
theorem c997trr_closed : every (GhostNGram.checkLocal c997M c997S 2) c997trr.values = true := by
  decide +kernel
theorem c997tr_closed : every (GhostNGram.checkLocal c997M c997S 2) c997tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65486) c997trl c997trr (by decide +kernel) c997trl_closed c997trr_closed
theorem c997t_closed : every (GhostNGram.checkLocal c997M c997S 2) c997t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64706) c997tl c997tr (by decide +kernel) c997tl_closed c997tr_closed
noncomputable def c997 : VerifiedNonhalting4 := ⟨c997M,
  GhostNGram.check_neverHalts c997M c997S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c997t_closed)⟩
noncomputable def c998M : Machine 4 := unpackMachine4 16276647487
noncomputable def c998t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cf3f0fc333333bcce33cc031f0c4f3c000033cfcf00c2
noncomputable def c998S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c998t⟩
theorem c998t_closed : every (GhostNGram.checkLocal c998M c998S 1) c998t.values = true := by
  decide +kernel
noncomputable def c998 : VerifiedNonhalting4 := ⟨c998M,
  GhostNGram.check_neverHalts c998M c998S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c998t_closed)⟩
noncomputable def c999M : Machine 4 := unpackMachine4 16276647527
noncomputable def c999tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3fcf1fcfc7f03103cc7f0f10fcf00cfc0000003c00ccf00031
noncomputable def c999tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf33f3fcfc30f30f3ccf03f3cf38ffce003080cc23c3380333
noncomputable def c999t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 262129) c999tl c999tr
noncomputable def c999S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0xf0c0), c999t⟩
theorem c999tl_closed : every (GhostNGram.checkLocal c999M c999S 2) c999tl.values = true := by
  decide +kernel
theorem c999tr_closed : every (GhostNGram.checkLocal c999M c999S 2) c999tr.values = true := by
  decide +kernel
theorem c999t_closed : every (GhostNGram.checkLocal c999M c999S 2) c999t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 262129) c999tl c999tr (by decide +kernel) c999tl_closed c999tr_closed
noncomputable def c999 : VerifiedNonhalting4 := ⟨c999M,
  GhostNGram.check_neverHalts c999M c999S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c999t_closed)⟩
noncomputable def c1000M : Machine 4 := unpackMachine4 16276647567
noncomputable def c1000tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3fcf1fcfc7ff31ff0c7f331fc3c40031fc0c4333c0000003000fcf00c31
noncomputable def c1000tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf33f3fcfcf03f0c3cc3cf33f0fcf3ce3ff380cce00308f0ce3f3380333
noncomputable def c1000t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 262129) c1000tl c1000tr
noncomputable def c1000S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c1000t⟩
theorem c1000tl_closed : every (GhostNGram.checkLocal c1000M c1000S 2) c1000tl.values = true := by
  decide +kernel
theorem c1000tr_closed : every (GhostNGram.checkLocal c1000M c1000S 2) c1000tr.values = true := by
  decide +kernel
theorem c1000t_closed : every (GhostNGram.checkLocal c1000M c1000S 2) c1000t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 262129) c1000tl c1000tr (by decide +kernel) c1000tl_closed c1000tr_closed
noncomputable def c1000 : VerifiedNonhalting4 := ⟨c1000M,
  GhostNGram.check_neverHalts c1000M c1000S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1000t_closed)⟩
noncomputable def c1001M : Machine 4 := unpackMachine4 16279855207
noncomputable def c1001tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xfcfc7fff1fc3c433310fcc7fcf1fc0c4cfc0000c4ccc000000c0c030f000331
noncomputable def c1001tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf33f3fcfc3cf300ccc30f33c0fc0cce3cf380cc20fc3400c23c338ffce
noncomputable def c1001t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13069) c1001tl c1001tr
noncomputable def c1001S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0xf0c0), c1001t⟩
theorem c1001tl_closed : every (GhostNGram.checkLocal c1001M c1001S 2) c1001tl.values = true := by
  decide +kernel
theorem c1001tr_closed : every (GhostNGram.checkLocal c1001M c1001S 2) c1001tr.values = true := by
  decide +kernel
theorem c1001t_closed : every (GhostNGram.checkLocal c1001M c1001S 2) c1001t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13069) c1001tl c1001tr (by decide +kernel) c1001tl_closed c1001tr_closed
noncomputable def c1001 : VerifiedNonhalting4 := ⟨c1001M,
  GhostNGram.check_neverHalts c1001M c1001S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1001t_closed)⟩
noncomputable def c1002M : Machine 4 := unpackMachine4 16279935207
noncomputable def c1002t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33cfc3ff3380c233383333cf7c310cf7cc00000cc000c7f3d
noncomputable def c1002S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1002t⟩
theorem c1002t_closed : every (GhostNGram.checkLocal c1002M c1002S 1) c1002t.values = true := by
  decide +kernel
noncomputable def c1002 : VerifiedNonhalting4 := ⟨c1002M,
  GhostNGram.check_neverHalts c1002M c1002S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1002t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part075
