import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part130
noncomputable def c740M : Machine 4 := unpackMachine4 9664715297
noncomputable def c740tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0xcf50003b25000118c6c940000003201002b1b6e3600678e36de000011b62464004c6318d80013b8c6360067800050c00000000601ea4800018033da000e360004db718d8
noncomputable def c740tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x30e36c3f000d1b61f2c0005b76a9b0001b8d920c0030003793019e01d9aac0005b1230233d4000120c0005b71b55019e01c6cd400346dbb3d00000190c080004636483
noncomputable def c740t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 115546917) c740tl c740tr
noncomputable def c740S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x46db8db038dadb8ee318c6201c40018000), (unpackWindows 4 3 5 0x19e67a80030000), c740t⟩
theorem c740tl_closed : every (GhostNGram.checkLocal c740M c740S 2) c740tl.values = true := by
  decide +kernel
theorem c740tr_closed : every (GhostNGram.checkLocal c740M c740S 2) c740tr.values = true := by
  decide +kernel
theorem c740t_closed : every (GhostNGram.checkLocal c740M c740S 2) c740t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 115546917) c740tl c740tr (by decide +kernel) c740tl_closed c740tr_closed
noncomputable def c740 : VerifiedNonhalting4 := ⟨c740M,
  GhostNGram.check_neverHalts c740M c740S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c740t_closed)⟩
noncomputable def c741M : Machine 4 := unpackMachine4 10944715297
noncomputable def c741tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf0c3fc3ff03030cf000c0c303cc3cf0
noncomputable def c741tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x20f373cd3f340cd3f300c1c3070cd
noncomputable def c741tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3276) c741tll c741tlr
noncomputable def c741trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf33c0cc333ccccf023008302cc08033
noncomputable def c741trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf3f30fc33f00fc3cc3f3cfcc30f
noncomputable def c741tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 243) c741trl c741trr
noncomputable def c741t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12290) c741tl c741tr
noncomputable def c741S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c741t⟩
theorem c741tll_closed : every (GhostNGram.checkLocal c741M c741S 1) c741tll.values = true := by
  decide +kernel
theorem c741tlr_closed : every (GhostNGram.checkLocal c741M c741S 1) c741tlr.values = true := by
  decide +kernel
theorem c741tl_closed : every (GhostNGram.checkLocal c741M c741S 1) c741tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3276) c741tll c741tlr (by decide +kernel) c741tll_closed c741tlr_closed
theorem c741trl_closed : every (GhostNGram.checkLocal c741M c741S 1) c741trl.values = true := by
  decide +kernel
theorem c741trr_closed : every (GhostNGram.checkLocal c741M c741S 1) c741trr.values = true := by
  decide +kernel
theorem c741tr_closed : every (GhostNGram.checkLocal c741M c741S 1) c741tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 243) c741trl c741trr (by decide +kernel) c741trl_closed c741trr_closed
theorem c741t_closed : every (GhostNGram.checkLocal c741M c741S 1) c741t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12290) c741tl c741tr (by decide +kernel) c741tl_closed c741tr_closed
noncomputable def c741 : VerifiedNonhalting4 := ⟨c741M,
  GhostNGram.check_neverHalts c741M c741S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c741t_closed)⟩
noncomputable def c742M : Machine 4 := unpackMachine4 21184715297
noncomputable def c742tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xffc33ff0ccfc0fcf00cfc0f3f00f3c0f0f0033c030f0000c33030cc3c33cf0
noncomputable def c742tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3c1303373fccccf303fcc003043ccccf33030cc0c0303f0ccc33033cc
noncomputable def c742tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65520) c742tll c742tlr
noncomputable def c742trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3ccc3f330cccc0f02300cf3333cff34cfcd0ff3733cd30f3433cd03f340302
noncomputable def c742trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc3ff33ffcc0ff03cfccf3f333fc0ff333fcc03f3003cc0cf330fccc03f
noncomputable def c742tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212787) c742trl c742trr
noncomputable def c742t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 973) c742tl c742tr
noncomputable def c742S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 4 3 2 0xcc3300), c742t⟩
theorem c742tll_closed : every (GhostNGram.checkLocal c742M c742S 2) c742tll.values = true := by
  decide +kernel
theorem c742tlr_closed : every (GhostNGram.checkLocal c742M c742S 2) c742tlr.values = true := by
  decide +kernel
theorem c742tl_closed : every (GhostNGram.checkLocal c742M c742S 2) c742tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65520) c742tll c742tlr (by decide +kernel) c742tll_closed c742tlr_closed
theorem c742trl_closed : every (GhostNGram.checkLocal c742M c742S 2) c742trl.values = true := by
  decide +kernel
theorem c742trr_closed : every (GhostNGram.checkLocal c742M c742S 2) c742trr.values = true := by
  decide +kernel
theorem c742tr_closed : every (GhostNGram.checkLocal c742M c742S 2) c742tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212787) c742trl c742trr (by decide +kernel) c742trl_closed c742trr_closed
theorem c742t_closed : every (GhostNGram.checkLocal c742M c742S 2) c742t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 973) c742tl c742tr (by decide +kernel) c742tl_closed c742tr_closed
noncomputable def c742 : VerifiedNonhalting4 := ⟨c742M,
  GhostNGram.check_neverHalts c742M c742S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c742t_closed)⟩
noncomputable def c743M : Machine 4 := unpackMachine4 23744715297
noncomputable def c743tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf0c3fc3ff03030cf000c0c303cc3cf0
noncomputable def c743tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3020f373cd3f340cd3f300c1c3070cd
noncomputable def c743tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3276) c743tll c743tlr
noncomputable def c743trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf33c0cc333cccccc23c080c2c308fc2
noncomputable def c743trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33ff0cff33fc3fc03fc3cc3f3cfcf03f
noncomputable def c743tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 243) c743trl c743trr
noncomputable def c743t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13058) c743tl c743tr
noncomputable def c743S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c743t⟩
theorem c743tll_closed : every (GhostNGram.checkLocal c743M c743S 1) c743tll.values = true := by
  decide +kernel
theorem c743tlr_closed : every (GhostNGram.checkLocal c743M c743S 1) c743tlr.values = true := by
  decide +kernel
theorem c743tl_closed : every (GhostNGram.checkLocal c743M c743S 1) c743tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3276) c743tll c743tlr (by decide +kernel) c743tll_closed c743tlr_closed
theorem c743trl_closed : every (GhostNGram.checkLocal c743M c743S 1) c743trl.values = true := by
  decide +kernel
theorem c743trr_closed : every (GhostNGram.checkLocal c743M c743S 1) c743trr.values = true := by
  decide +kernel
theorem c743tr_closed : every (GhostNGram.checkLocal c743M c743S 1) c743tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 243) c743trl c743trr (by decide +kernel) c743trl_closed c743trr_closed
theorem c743t_closed : every (GhostNGram.checkLocal c743M c743S 1) c743t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13058) c743tl c743tr (by decide +kernel) c743tl_closed c743tr_closed
noncomputable def c743 : VerifiedNonhalting4 := ⟨c743M,
  GhostNGram.check_neverHalts c743M c743S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c743t_closed)⟩
noncomputable def c744M : Machine 4 := unpackMachine4 704731297
noncomputable def c744t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf3c3ccf020c0b302c0cf0c103f4c0c00c0c3003070fd
noncomputable def c744S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c744t⟩
theorem c744t_closed : every (GhostNGram.checkLocal c744M c744S 1) c744t.values = true := by
  decide +kernel
noncomputable def c744 : VerifiedNonhalting4 := ⟨c744M,
  GhostNGram.check_neverHalts c744M c744S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c744t_closed)⟩
noncomputable def c745M : Machine 4 := unpackMachine4 711139297
noncomputable def c745tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfd03070c130f700100c0c303033c01
noncomputable def c745tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3cf03303ccf023008302cc08c0e
noncomputable def c745t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c745tl c745tr
noncomputable def c745S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c745t⟩
theorem c745tl_closed : every (GhostNGram.checkLocal c745M c745S 1) c745tl.values = true := by
  decide +kernel
theorem c745tr_closed : every (GhostNGram.checkLocal c745M c745S 1) c745tr.values = true := by
  decide +kernel
theorem c745t_closed : every (GhostNGram.checkLocal c745M c745S 1) c745t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c745tl c745tr (by decide +kernel) c745tl_closed c745tr_closed
noncomputable def c745 : VerifiedNonhalting4 := ⟨c745M,
  GhostNGram.check_neverHalts c745M c745S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c745t_closed)⟩
noncomputable def c746M : Machine 4 := unpackMachine4 714339297
noncomputable def c746tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30fdc304c3d03f7c0100c0c3030300c1
noncomputable def c746tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3cf03303ccc0e0c0b3023c08033
noncomputable def c746t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12290) c746tl c746tr
noncomputable def c746S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c746t⟩
theorem c746tl_closed : every (GhostNGram.checkLocal c746M c746S 1) c746tl.values = true := by
  decide +kernel
theorem c746tr_closed : every (GhostNGram.checkLocal c746M c746S 1) c746tr.values = true := by
  decide +kernel
theorem c746t_closed : every (GhostNGram.checkLocal c746M c746S 1) c746t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12290) c746tl c746tr (by decide +kernel) c746tl_closed c746tr_closed
noncomputable def c746 : VerifiedNonhalting4 := ⟨c746M,
  GhostNGram.check_neverHalts c746M c746S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c746t_closed)⟩
noncomputable def c747M : Machine 4 := unpackMachine4 717539297
noncomputable def c747t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3cf03303ccf020c0b30230380fdc304c3df00403030c0c0c03070fd
noncomputable def c747S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c747t⟩
theorem c747t_closed : every (GhostNGram.checkLocal c747M c747S 1) c747t.values = true := by
  decide +kernel
noncomputable def c747 : VerifiedNonhalting4 := ⟨c747M,
  GhostNGram.check_neverHalts c747M c747S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c747t_closed)⟩
noncomputable def c748M : Machine 4 := unpackMachine4 723939297
noncomputable def c748tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3df0040c1c30700c00c0c300030c0c
noncomputable def c748tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f300cf03303ccf02c3f4302cc08c0e
noncomputable def c748t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c748tl c748tr
noncomputable def c748S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c748t⟩
theorem c748tl_closed : every (GhostNGram.checkLocal c748M c748S 1) c748tl.values = true := by
  decide +kernel
theorem c748tr_closed : every (GhostNGram.checkLocal c748M c748S 1) c748tr.values = true := by
  decide +kernel
theorem c748t_closed : every (GhostNGram.checkLocal c748M c748S 1) c748t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c748tl c748tr (by decide +kernel) c748tl_closed c748tr_closed
noncomputable def c748 : VerifiedNonhalting4 := ⟨c748M,
  GhostNGram.check_neverHalts c748M c748S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c748t_closed)⟩
noncomputable def c749M : Machine 4 := unpackMachine4 727139297
noncomputable def c749tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3d03f403d03070c1c0f70013004c0c00c0c300007c01
noncomputable def c749tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf3c3cc033c038c0ec0cf3023c08c02000b0020c0800e
noncomputable def c749t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c749tl c749tr
noncomputable def c749S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c749t⟩
theorem c749tl_closed : every (GhostNGram.checkLocal c749M c749S 1) c749tl.values = true := by
  decide +kernel
theorem c749tr_closed : every (GhostNGram.checkLocal c749M c749S 1) c749tr.values = true := by
  decide +kernel
theorem c749t_closed : every (GhostNGram.checkLocal c749M c749S 1) c749t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c749tl c749tr (by decide +kernel) c749tl_closed c749tr_closed
noncomputable def c749 : VerifiedNonhalting4 := ⟨c749M,
  GhostNGram.check_neverHalts c749M c749S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c749t_closed)⟩
noncomputable def c750M : Machine 4 := unpackMachine4 730339297
noncomputable def c750tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x2c008c3d03f70fdf0040c100c0c3030330c1
noncomputable def c750tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3cc033c0cc0f3003b00e0c0b3023c08c0e
noncomputable def c750t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c750tl c750tr
noncomputable def c750S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c750t⟩
theorem c750tl_closed : every (GhostNGram.checkLocal c750M c750S 1) c750tl.values = true := by
  decide +kernel
theorem c750tr_closed : every (GhostNGram.checkLocal c750M c750S 1) c750tr.values = true := by
  decide +kernel
theorem c750t_closed : every (GhostNGram.checkLocal c750M c750S 1) c750t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c750tl c750tr (by decide +kernel) c750tl_closed c750tr_closed
noncomputable def c750 : VerifiedNonhalting4 := ⟨c750M,
  GhostNGram.check_neverHalts c750M c750S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c750t_closed)⟩
noncomputable def c751M : Machine 4 := unpackMachine4 739939297
noncomputable def c751tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfdc3f70c130f7c3d3033c0100c0c30f0c00c1
noncomputable def c751tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3cfc3ec0cc0f33c0bf02f3f4302cc08c3e
noncomputable def c751t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c751tl c751tr
noncomputable def c751S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c751t⟩
theorem c751tl_closed : every (GhostNGram.checkLocal c751M c751S 1) c751tl.values = true := by
  decide +kernel
theorem c751tr_closed : every (GhostNGram.checkLocal c751M c751S 1) c751tr.values = true := by
  decide +kernel
theorem c751t_closed : every (GhostNGram.checkLocal c751M c751S 1) c751t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c751tl c751tr (by decide +kernel) c751tl_closed c751tr_closed
noncomputable def c751 : VerifiedNonhalting4 := ⟨c751M,
  GhostNGram.check_neverHalts c751M c751S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c751t_closed)⟩
noncomputable def c752M : Machine 4 := unpackMachine4 743139297
noncomputable def c752t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3cf03303ccf020c0b30230f80fdc304c3df00403030c0c0c03070fd
noncomputable def c752S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c752t⟩
theorem c752t_closed : every (GhostNGram.checkLocal c752M c752S 1) c752t.values = true := by
  decide +kernel
noncomputable def c752 : VerifiedNonhalting4 := ⟨c752M,
  GhostNGram.check_neverHalts c752M c752S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c752t_closed)⟩
noncomputable def c753M : Machine 4 := unpackMachine4 746339297
noncomputable def c753tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30fdc304c3d03f7c0100c0c3030300c1
noncomputable def c753tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f3f0fb03303cff020c0b3023c08c3e
noncomputable def c753t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c753tl c753tr
noncomputable def c753S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c753t⟩
theorem c753tl_closed : every (GhostNGram.checkLocal c753M c753S 1) c753tl.values = true := by
  decide +kernel
theorem c753tr_closed : every (GhostNGram.checkLocal c753M c753S 1) c753tr.values = true := by
  decide +kernel
theorem c753t_closed : every (GhostNGram.checkLocal c753M c753S 1) c753t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c753tl c753tr (by decide +kernel) c753tl_closed c753tr_closed
noncomputable def c753 : VerifiedNonhalting4 := ⟨c753M,
  GhostNGram.check_neverHalts c753M c753S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c753t_closed)⟩
noncomputable def c754M : Machine 4 := unpackMachine4 749539297
noncomputable def c754tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfdc3f70c130f7c3d3033c0100c0c30f0c00c1
noncomputable def c754tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3c3cfc3ec0cfc333c0bf02f3f4302cc08c3e
noncomputable def c754t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c754tl c754tr
noncomputable def c754S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c754t⟩
theorem c754tl_closed : every (GhostNGram.checkLocal c754M c754S 1) c754tl.values = true := by
  decide +kernel
theorem c754tr_closed : every (GhostNGram.checkLocal c754M c754S 1) c754tr.values = true := by
  decide +kernel
theorem c754t_closed : every (GhostNGram.checkLocal c754M c754S 1) c754t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c754tl c754tr (by decide +kernel) c754tl_closed c754tr_closed
noncomputable def c754 : VerifiedNonhalting4 := ⟨c754M,
  GhostNGram.check_neverHalts c754M c754S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c754t_closed)⟩
noncomputable def c755M : Machine 4 := unpackMachine4 759139297
noncomputable def c755t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3cf03303ccf020c0b30230f80fdc304c3df00403030c0c0c03070fd
noncomputable def c755S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c755t⟩
theorem c755t_closed : every (GhostNGram.checkLocal c755M c755S 1) c755t.values = true := by
  decide +kernel
noncomputable def c755 : VerifiedNonhalting4 := ⟨c755M,
  GhostNGram.check_neverHalts c755M c755S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c755t_closed)⟩
noncomputable def c756M : Machine 4 := unpackMachine4 711147297
noncomputable def c756t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3cf03303ccf020c0b302303b0fdc3040fdc00403030c0c0c0304c02
noncomputable def c756S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c756t⟩
theorem c756t_closed : every (GhostNGram.checkLocal c756M c756S 1) c756t.values = true := by
  decide +kernel
noncomputable def c756 : VerifiedNonhalting4 := ⟨c756M,
  GhostNGram.check_neverHalts c756M c756S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c756t_closed)⟩
noncomputable def c757M : Machine 4 := unpackMachine4 714347297
noncomputable def c757t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3cf03303ccc0ecc08f0200cf00203f70fd030403030c0c0cc304302
noncomputable def c757S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c757t⟩
theorem c757t_closed : every (GhostNGram.checkLocal c757M c757S 1) c757t.values = true := by
  decide +kernel
noncomputable def c757 : VerifiedNonhalting4 := ⟨c757M,
  GhostNGram.check_neverHalts c757M c757S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c757t_closed)⟩
noncomputable def c758M : Machine 4 := unpackMachine4 717547297
noncomputable def c758t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cf0f3303b3023c0b033c3f70c103f4c0c00c0c300304302
noncomputable def c758S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c758t⟩
theorem c758t_closed : every (GhostNGram.checkLocal c758M c758S 1) c758t.values = true := by
  decide +kernel
noncomputable def c758 : VerifiedNonhalting4 := ⟨c758M,
  GhostNGram.check_neverHalts c758M c758S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c758t_closed)⟩
noncomputable def c759M : Machine 4 := unpackMachine4 723947297
noncomputable def c759tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f40c1c30700c00c0c300030c0c
noncomputable def c759tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3cf03303ccc0e0c0b3023c08033
noncomputable def c759t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c759tl c759tr
noncomputable def c759S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c759t⟩
theorem c759tl_closed : every (GhostNGram.checkLocal c759M c759S 1) c759tl.values = true := by
  decide +kernel
theorem c759tr_closed : every (GhostNGram.checkLocal c759M c759S 1) c759tr.values = true := by
  decide +kernel
theorem c759t_closed : every (GhostNGram.checkLocal c759M c759S 1) c759t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c759tl c759tr (by decide +kernel) c759tl_closed c759tr_closed
noncomputable def c759 : VerifiedNonhalting4 := ⟨c759M,
  GhostNGram.check_neverHalts c759M c759S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c759t_closed)⟩
noncomputable def c760M : Machine 4 := unpackMachine4 727147297
noncomputable def c760tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f403dc0f40c100c0c3030330c1
noncomputable def c760tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3cf03303ccf023008302cc08c0e
noncomputable def c760t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c760tl c760tr
noncomputable def c760S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c760t⟩
theorem c760tl_closed : every (GhostNGram.checkLocal c760M c760S 1) c760tl.values = true := by
  decide +kernel
theorem c760tr_closed : every (GhostNGram.checkLocal c760M c760S 1) c760tr.values = true := by
  decide +kernel
theorem c760t_closed : every (GhostNGram.checkLocal c760M c760S 1) c760t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c760tl c760tr (by decide +kernel) c760tl_closed c760tr_closed
noncomputable def c760 : VerifiedNonhalting4 := ⟨c760M,
  GhostNGram.check_neverHalts c760M c760S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c760t_closed)⟩
noncomputable def c761M : Machine 4 := unpackMachine4 730347297
noncomputable def c761tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x300b0fd000b00203070c100c0c3030300fd
noncomputable def c761tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f300cf03303cf00ecc08f020038c0e
noncomputable def c761t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 770) c761tl c761tr
noncomputable def c761S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c761t⟩
theorem c761tl_closed : every (GhostNGram.checkLocal c761M c761S 1) c761tl.values = true := by
  decide +kernel
theorem c761tr_closed : every (GhostNGram.checkLocal c761M c761S 1) c761tr.values = true := by
  decide +kernel
theorem c761t_closed : every (GhostNGram.checkLocal c761M c761S 1) c761t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 770) c761tl c761tr (by decide +kernel) c761tl_closed c761tr_closed
noncomputable def c761 : VerifiedNonhalting4 := ⟨c761M,
  GhostNGram.check_neverHalts c761M c761S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c761t_closed)⟩
noncomputable def c762M : Machine 4 := unpackMachine4 739947297
noncomputable def c762tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfdc3040fdc3f4c0c00c0c30f0c00c1
noncomputable def c762tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f3f0fb03303cff020c0b3023c08c3e
noncomputable def c762t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c762tl c762tr
noncomputable def c762S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c762t⟩
theorem c762tl_closed : every (GhostNGram.checkLocal c762M c762S 1) c762tl.values = true := by
  decide +kernel
theorem c762tr_closed : every (GhostNGram.checkLocal c762M c762S 1) c762tr.values = true := by
  decide +kernel
theorem c762t_closed : every (GhostNGram.checkLocal c762M c762S 1) c762t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c762tl c762tr (by decide +kernel) c762tl_closed c762tr_closed
noncomputable def c762 : VerifiedNonhalting4 := ⟨c762M,
  GhostNGram.check_neverHalts c762M c762S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c762t_closed)⟩
noncomputable def c763M : Machine 4 := unpackMachine4 743147297
noncomputable def c763t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30f3c0cc0f33c08302cc08c3e03f40c1c304c0c00c0c30f0070fd
noncomputable def c763S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c763t⟩
theorem c763t_closed : every (GhostNGram.checkLocal c763M c763S 1) c763t.values = true := by
  decide +kernel
noncomputable def c763 : VerifiedNonhalting4 := ⟨c763M,
  GhostNGram.check_neverHalts c763M c763S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c763t_closed)⟩
noncomputable def c764M : Machine 4 := unpackMachine4 746347297
noncomputable def c764t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3cf03303cff02cc08f0230fbc0203f70fd030403030c0c0cc304302
noncomputable def c764S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c764t⟩
theorem c764t_closed : every (GhostNGram.checkLocal c764M c764S 1) c764t.values = true := by
  decide +kernel
noncomputable def c764 : VerifiedNonhalting4 := ⟨c764M,
  GhostNGram.check_neverHalts c764M c764S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c764t_closed)⟩
noncomputable def c765M : Machine 4 := unpackMachine4 749547297
noncomputable def c765tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3f40fdc3f4cfd30300c100c0c30f0c30c1
noncomputable def c765tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f3c0cfc3303ccc3ecc08f02fc0bc3e
noncomputable def c765t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 770) c765tl c765tr
noncomputable def c765S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c765t⟩
theorem c765tl_closed : every (GhostNGram.checkLocal c765M c765S 1) c765tl.values = true := by
  decide +kernel
theorem c765tr_closed : every (GhostNGram.checkLocal c765M c765S 1) c765tr.values = true := by
  decide +kernel
theorem c765t_closed : every (GhostNGram.checkLocal c765M c765S 1) c765t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 770) c765tl c765tr (by decide +kernel) c765tl_closed c765tr_closed
noncomputable def c765 : VerifiedNonhalting4 := ⟨c765M,
  GhostNGram.check_neverHalts c765M c765S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c765t_closed)⟩
noncomputable def c766M : Machine 4 := unpackMachine4 759147297
noncomputable def c766t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cf0f330fb3023c0b033c3f70c103f4c0c00c0c300304302
noncomputable def c766S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c766t⟩
theorem c766t_closed : every (GhostNGram.checkLocal c766M c766S 1) c766t.values = true := by
  decide +kernel
noncomputable def c766 : VerifiedNonhalting4 := ⟨c766M,
  GhostNGram.check_neverHalts c766M c766S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c766t_closed)⟩
noncomputable def c767M : Machine 4 := unpackMachine4 4544755297
noncomputable def c767t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x303c0f3c3cc033cc08f02c0cf00203f70fd030403030c0c0cc304302
noncomputable def c767S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c767t⟩
theorem c767t_closed : every (GhostNGram.checkLocal c767M c767S 1) c767t.values = true := by
  decide +kernel
noncomputable def c767 : VerifiedNonhalting4 := ⟨c767M,
  GhostNGram.check_neverHalts c767M c767S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c767t_closed)⟩
noncomputable def c768M : Machine 4 := unpackMachine4 8384755297
noncomputable def c768tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f40c1c30700c00c0c300030c0c
noncomputable def c768tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303c0f3c3cc0330c0b3023c0b033
noncomputable def c768t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c768tl c768tr
noncomputable def c768S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c768t⟩
theorem c768tl_closed : every (GhostNGram.checkLocal c768M c768S 1) c768tl.values = true := by
  decide +kernel
theorem c768tr_closed : every (GhostNGram.checkLocal c768M c768S 1) c768tr.values = true := by
  decide +kernel
theorem c768t_closed : every (GhostNGram.checkLocal c768M c768S 1) c768t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c768tl c768tr (by decide +kernel) c768tl_closed c768tr_closed
noncomputable def c768 : VerifiedNonhalting4 := ⟨c768M,
  GhostNGram.check_neverHalts c768M c768S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c768t_closed)⟩
noncomputable def c769M : Machine 4 := unpackMachine4 9664755297
noncomputable def c769tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f70fdc0f4c3df0f40c1c307c3000c0c30303003d
noncomputable def c769tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x303fc0ff0cc0f3c3cff02c0cf302f3f43023c08c33
noncomputable def c769t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c769tl c769tr
noncomputable def c769S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c769t⟩
theorem c769tl_closed : every (GhostNGram.checkLocal c769M c769S 1) c769tl.values = true := by
  decide +kernel
theorem c769tr_closed : every (GhostNGram.checkLocal c769M c769S 1) c769tr.values = true := by
  decide +kernel
theorem c769t_closed : every (GhostNGram.checkLocal c769M c769S 1) c769t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c769tl c769tr (by decide +kernel) c769tl_closed c769tr_closed
noncomputable def c769 : VerifiedNonhalting4 := ⟨c769M,
  GhostNGram.check_neverHalts c769M c769S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c769t_closed)⟩
noncomputable def c770M : Machine 4 := unpackMachine4 17344755297
noncomputable def c770t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x30fc0f3c3cff02cc08f02c0cfc0203f70fd030403030c0c0cc304302
noncomputable def c770S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c770t⟩
theorem c770t_closed : every (GhostNGram.checkLocal c770M c770S 1) c770t.values = true := by
  decide +kernel
noncomputable def c770 : VerifiedNonhalting4 := ⟨c770M,
  GhostNGram.check_neverHalts c770M c770S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c770t_closed)⟩
noncomputable def c771M : Machine 4 := unpackMachine4 22464755297
noncomputable def c771t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc3ccc3fc0cf3023c080f3c3f70c103f4c0c00c0c300304302
noncomputable def c771S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c771t⟩
theorem c771t_closed : every (GhostNGram.checkLocal c771M c771S 1) c771t.values = true := by
  decide +kernel
noncomputable def c771 : VerifiedNonhalting4 := ⟨c771M,
  GhostNGram.check_neverHalts c771M c771S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c771t_closed)⟩
noncomputable def c772M : Machine 4 := unpackMachine4 1984771297
noncomputable def c772tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x93a201ddaa22a900776a800017adea6006880776a88ba201ddaa22a9000050c92a400014324a48000180000000006022a4800018001a200014300005db7a98
noncomputable def c772tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x8ba37adeae24e8deb7ab88aa576deae24a95db7ab801a37adeae0068ddb7ab88ba376deae22a900775348ba201dd4d24e8807753492a401dd4d24e8ddb7ab8
noncomputable def c772tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2519267243688) c772tlll c772tllr
noncomputable def c772tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x92a57add55000000032018ba37add5524e8deb75548aa57add5522a95db755492a576dd5522e8ddb755492a57adeae0068ddb755493a376dd550068deb7554
noncomputable def c772tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xd1736f5bc5745cdbd6f15d170eedbc5549c3bb6f1400336f5bc55494000ee940030eedbc500015bd4804d150003ba57454000ee94d170eedbc5
noncomputable def c772tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 57627137) c772tlrl c772tlrr
noncomputable def c772tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2381927119544) c772tll c772tlr
noncomputable def c772trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x34555bd7125d1556f5c493454dbd7125d1536f5c495494dbd7124d150eedc4974543bb7125d1756f5bc5000d5bd6f14d1756f5bc5549d5bd6f155250eedc49
noncomputable def c772trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x8aa57ae1caa4a95eb872a01a37ae1caa2e8deb872a93a37ae1caa4e8ddb872a8aa576e1ca8068ddb872a00000190c080005ea43028ba376e1caa4a95db872a
noncomputable def c772trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1453132307529) c772trll c772trlr
noncomputable def c772trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x7454dbd657d52536f595f74543bb657d5250eed95f3454dbd657dd15000395f5494000e57c00336f58935494000120c0030003893000d5bd624cd150eed95f
noncomputable def c772trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x1d1756f58e3549d5bd638dd1736f58e3549cdbd638cd1756f58e3745c3bb638d5270eed8e374555bd657d52556f595f345c3bb638cd1736f58e3
noncomputable def c772trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 899081525599) c772trrl c772trrr
noncomputable def c772tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 898990343299) c772trl c772trr
noncomputable def c772t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1453635623877) c772tl c772tr
noncomputable def c772S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0xbd6f76dc03bd6f56dea3bb40018000), (unpackWindows 13 3 5 0x49528aa527462e880d1549ce8b8d172a4a745468a80030000), c772t⟩
theorem c772tlll_closed : every (GhostNGram.checkLocal c772M c772S 2) c772tlll.values = true := by
  decide +kernel
theorem c772tllr_closed : every (GhostNGram.checkLocal c772M c772S 2) c772tllr.values = true := by
  decide +kernel
theorem c772tll_closed : every (GhostNGram.checkLocal c772M c772S 2) c772tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2519267243688) c772tlll c772tllr (by decide +kernel) c772tlll_closed c772tllr_closed
theorem c772tlrl_closed : every (GhostNGram.checkLocal c772M c772S 2) c772tlrl.values = true := by
  decide +kernel
theorem c772tlrr_closed : every (GhostNGram.checkLocal c772M c772S 2) c772tlrr.values = true := by
  decide +kernel
theorem c772tlr_closed : every (GhostNGram.checkLocal c772M c772S 2) c772tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 57627137) c772tlrl c772tlrr (by decide +kernel) c772tlrl_closed c772tlrr_closed
theorem c772tl_closed : every (GhostNGram.checkLocal c772M c772S 2) c772tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2381927119544) c772tll c772tlr (by decide +kernel) c772tll_closed c772tlr_closed
theorem c772trll_closed : every (GhostNGram.checkLocal c772M c772S 2) c772trll.values = true := by
  decide +kernel
theorem c772trlr_closed : every (GhostNGram.checkLocal c772M c772S 2) c772trlr.values = true := by
  decide +kernel
theorem c772trl_closed : every (GhostNGram.checkLocal c772M c772S 2) c772trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1453132307529) c772trll c772trlr (by decide +kernel) c772trll_closed c772trlr_closed
theorem c772trrl_closed : every (GhostNGram.checkLocal c772M c772S 2) c772trrl.values = true := by
  decide +kernel
theorem c772trrr_closed : every (GhostNGram.checkLocal c772M c772S 2) c772trrr.values = true := by
  decide +kernel
theorem c772trr_closed : every (GhostNGram.checkLocal c772M c772S 2) c772trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 899081525599) c772trrl c772trrr (by decide +kernel) c772trrl_closed c772trrr_closed
theorem c772tr_closed : every (GhostNGram.checkLocal c772M c772S 2) c772tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 898990343299) c772trl c772trr (by decide +kernel) c772trl_closed c772trr_closed
theorem c772t_closed : every (GhostNGram.checkLocal c772M c772S 2) c772t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1453635623877) c772tl c772tr (by decide +kernel) c772tl_closed c772tr_closed
noncomputable def c772 : VerifiedNonhalting4 := ⟨c772M,
  GhostNGram.check_neverHalts c772M c772S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c772t_closed)⟩
noncomputable def c773M : Machine 4 := unpackMachine4 5824771297
noncomputable def c773tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x9c279be6f029e9e5f9bc001a79be6f00069e5f9bc09aa801e76c28ca0079db09c2797e6f0270980797a800019be6e6006980797a801a6000143000000001809a9200006028c48000180000197e6e629e980797a8
noncomputable def c773tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x5f372010000000c8040003f372019aa99be6fe26aa65f9bf8a32997e6fe28ca66f9bf89c2601e55b2709e6f955ca7a79be55729e9e5f955c01a797e5572709e5f955c01a79be55729e9807956c
noncomputable def c773tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2880286202816) c773tlll c773tllr
noncomputable def c773tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x653cfcdf337d383f37ccd553cfcdf334d383f37ccd653c3cbf3340033f37ccd84e0fcdf337d380f2fccd34e03cbf3361380f2fccd6518000f2961350003ca5f4d4000f2955460003ca5000c3cbf33554f0f2fccd
noncomputable def c773tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x19465f37e51f4d57cdf9455465f37e5134d57cdf9455463f37e516518fcdf9461355f37e5184d4fcdf94594f5f37ccd34d4fcdf947d385f37ccd34e17cdf3361385f37ccd553d7cdf337d353f37e51
noncomputable def c773tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 905149645) c773tlrl c773tlrr
noncomputable def c773tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 907580292261) c773tll c773tlr
noncomputable def c773trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0xa3299df3cca8ca66fcf329aa99df3cca9e9e77c82a01a79df20aa709e77c82a9aa99bf3cca709e6fc82a00019b90c08069e6fc82a65183cef9461350f3be51f4d43cef9455460f3be5100000190c0a9e9e6fc82a
noncomputable def c773trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x3d350003a67a3299be597e1350003a67a32997e597e8ca007963f9aa997e597e6aa66f965f000d7cde64c0030003993000cfcde64e6aa000060f5518000120d9460000483a328000183e6aa007963f
noncomputable def c773trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 907580277891) c773trll c773trlr
noncomputable def c773trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x15465f37a6784d57cde99fd355f37a676518fcde99fd353f37a675518fcde99cd355f37a6734d4fcde99d5460f2fa6765183cbe99e1350f2fa676518000e99cd350f2fa67f4d43cbe99e1353f37a67
noncomputable def c773trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x194f0f3b9f3f4e03cee7cd54f0f3b9f334e03cee7cd54f5f379f3653d7cde7ce1380f3b9f384e17cde7cd94f3f379f334e17cde7cfd383f379f334e0fcde7ce1383f379f3553cfcde7cfd385f379f3
noncomputable def c773trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1736877242983) c773trrl c773trrr
noncomputable def c773tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1461899508327) c773trl c773trr
noncomputable def c773t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 907596250705) c773tl c773tr
noncomputable def c773S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0xf3bcdf397e403cdf377e6e3cbc0018000), (unpackWindows 17 3 5 0x329e553d46526aa53d39c26034fd38427034e0ca315467a6a84d469a80030000), c773t⟩
theorem c773tlll_closed : every (GhostNGram.checkLocal c773M c773S 2) c773tlll.values = true := by
  decide +kernel
theorem c773tllr_closed : every (GhostNGram.checkLocal c773M c773S 2) c773tllr.values = true := by
  decide +kernel
theorem c773tll_closed : every (GhostNGram.checkLocal c773M c773S 2) c773tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2880286202816) c773tlll c773tllr (by decide +kernel) c773tlll_closed c773tllr_closed
theorem c773tlrl_closed : every (GhostNGram.checkLocal c773M c773S 2) c773tlrl.values = true := by
  decide +kernel
theorem c773tlrr_closed : every (GhostNGram.checkLocal c773M c773S 2) c773tlrr.values = true := by
  decide +kernel
theorem c773tlr_closed : every (GhostNGram.checkLocal c773M c773S 2) c773tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 905149645) c773tlrl c773tlrr (by decide +kernel) c773tlrl_closed c773tlrr_closed
theorem c773tl_closed : every (GhostNGram.checkLocal c773M c773S 2) c773tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 907580292261) c773tll c773tlr (by decide +kernel) c773tll_closed c773tlr_closed
theorem c773trll_closed : every (GhostNGram.checkLocal c773M c773S 2) c773trll.values = true := by
  decide +kernel
theorem c773trlr_closed : every (GhostNGram.checkLocal c773M c773S 2) c773trlr.values = true := by
  decide +kernel
theorem c773trl_closed : every (GhostNGram.checkLocal c773M c773S 2) c773trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 907580277891) c773trll c773trlr (by decide +kernel) c773trll_closed c773trlr_closed
theorem c773trrl_closed : every (GhostNGram.checkLocal c773M c773S 2) c773trrl.values = true := by
  decide +kernel
theorem c773trrr_closed : every (GhostNGram.checkLocal c773M c773S 2) c773trrr.values = true := by
  decide +kernel
theorem c773trr_closed : every (GhostNGram.checkLocal c773M c773S 2) c773trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1736877242983) c773trrl c773trrr (by decide +kernel) c773trrl_closed c773trrr_closed
theorem c773tr_closed : every (GhostNGram.checkLocal c773M c773S 2) c773tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1461899508327) c773trl c773trr (by decide +kernel) c773trl_closed c773trr_closed
theorem c773t_closed : every (GhostNGram.checkLocal c773M c773S 2) c773t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 907596250705) c773tl c773tr (by decide +kernel) c773tl_closed c773tr_closed
noncomputable def c773 : VerifiedNonhalting4 := ⟨c773M,
  GhostNGram.check_neverHalts c773M c773S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c773t_closed)⟩
noncomputable def c774M : Machine 4 := unpackMachine4 8384771297
noncomputable def c774tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xffc333f003fc003f0cc3c33cf00cfc03f300ccc333300f0c000300c0c33030cf0c33f30
noncomputable def c774tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3fcc0cf3333cc0f33030cccc3333ccc0fc30330cccc303c0c0c033300ccf0333f0c
noncomputable def c774tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212976) c774tll c774tlr
noncomputable def c774trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xcf33330ccc33303c08cffd00c08c03330ff40cfd333f400fd003040fc1303f40ffd
noncomputable def c774trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xcfcf3333cc3cf33c3ccc0f30c3cc0cf33fccc3f303fccccf3303cc0cf300fccc00f
noncomputable def c774tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 243) c774trl c774trr
noncomputable def c774t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212940) c774tl c774tr
noncomputable def c774S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 4 3 2 0xcc3300), c774t⟩
theorem c774tll_closed : every (GhostNGram.checkLocal c774M c774S 2) c774tll.values = true := by
  decide +kernel
theorem c774tlr_closed : every (GhostNGram.checkLocal c774M c774S 2) c774tlr.values = true := by
  decide +kernel
theorem c774tl_closed : every (GhostNGram.checkLocal c774M c774S 2) c774tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212976) c774tll c774tlr (by decide +kernel) c774tll_closed c774tlr_closed
theorem c774trl_closed : every (GhostNGram.checkLocal c774M c774S 2) c774trl.values = true := by
  decide +kernel
theorem c774trr_closed : every (GhostNGram.checkLocal c774M c774S 2) c774trr.values = true := by
  decide +kernel
theorem c774tr_closed : every (GhostNGram.checkLocal c774M c774S 2) c774tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 243) c774trl c774trr (by decide +kernel) c774trl_closed c774trr_closed
theorem c774t_closed : every (GhostNGram.checkLocal c774M c774S 2) c774t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212940) c774tl c774tr (by decide +kernel) c774tl_closed c774tr_closed
noncomputable def c774 : VerifiedNonhalting4 := ⟨c774M,
  GhostNGram.check_neverHalts c774M c774S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c774t_closed)⟩
noncomputable def c775M : Machine 4 := unpackMachine4 10944771297
noncomputable def c775tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3300c0ffc33ff00c03333f0000c330300cfc00ff0
noncomputable def c775tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xffd003040fc1303f43fcccc33033ccccf333fcc
noncomputable def c775tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12492) c775tll c775tlr
noncomputable def c775trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc03303c083f02cfc0833020c00b300200c0b3302
noncomputable def c775trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcfcf3003cc0cf30f3c0ff3303cc03f330fcccff3
noncomputable def c775tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 243) c775trl c775trr
noncomputable def c775t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53245) c775tl c775tr
noncomputable def c775S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0xcc3300), c775t⟩
theorem c775tll_closed : every (GhostNGram.checkLocal c775M c775S 2) c775tll.values = true := by
  decide +kernel
theorem c775tlr_closed : every (GhostNGram.checkLocal c775M c775S 2) c775tlr.values = true := by
  decide +kernel
theorem c775tl_closed : every (GhostNGram.checkLocal c775M c775S 2) c775tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12492) c775tll c775tlr (by decide +kernel) c775tll_closed c775tlr_closed
theorem c775trl_closed : every (GhostNGram.checkLocal c775M c775S 2) c775trl.values = true := by
  decide +kernel
theorem c775trr_closed : every (GhostNGram.checkLocal c775M c775S 2) c775trr.values = true := by
  decide +kernel
theorem c775tr_closed : every (GhostNGram.checkLocal c775M c775S 2) c775tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 243) c775trl c775trr (by decide +kernel) c775trl_closed c775trr_closed
theorem c775t_closed : every (GhostNGram.checkLocal c775M c775S 2) c775t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53245) c775tl c775tr (by decide +kernel) c775tl_closed c775tr_closed
noncomputable def c775 : VerifiedNonhalting4 := ⟨c775M,
  GhostNGram.check_neverHalts c775M c775S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c775t_closed)⟩
noncomputable def c776M : Machine 4 := unpackMachine4 12224771297
noncomputable def c776tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3ffc0f3f003fc03ff00c3c0f0f0000c330303c0c033f0
noncomputable def c776tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xff40fc1303f430fd03f303fcc0c33003cc0cf3000c1
noncomputable def c776tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12300) c776tll c776tlr
noncomputable def c776trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfccc03330cccc0f3303c08c03303ff43ffd00c083033
noncomputable def c776trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcfcf00f3cc3cf03f3c00cf00fcc0ff33003cc0cf
noncomputable def c776tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 243) c776trl c776trr
noncomputable def c776t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13309) c776tl c776tr
noncomputable def c776S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c776t⟩
theorem c776tll_closed : every (GhostNGram.checkLocal c776M c776S 2) c776tll.values = true := by
  decide +kernel
theorem c776tlr_closed : every (GhostNGram.checkLocal c776M c776S 2) c776tlr.values = true := by
  decide +kernel
theorem c776tl_closed : every (GhostNGram.checkLocal c776M c776S 2) c776tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12300) c776tll c776tlr (by decide +kernel) c776tll_closed c776tlr_closed
theorem c776trl_closed : every (GhostNGram.checkLocal c776M c776S 2) c776trl.values = true := by
  decide +kernel
theorem c776trr_closed : every (GhostNGram.checkLocal c776M c776S 2) c776trr.values = true := by
  decide +kernel
theorem c776tr_closed : every (GhostNGram.checkLocal c776M c776S 2) c776tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 243) c776trl c776trr (by decide +kernel) c776trl_closed c776trr_closed
theorem c776t_closed : every (GhostNGram.checkLocal c776M c776S 2) c776t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13309) c776tl c776tr (by decide +kernel) c776tl_closed c776tr_closed
noncomputable def c776 : VerifiedNonhalting4 := ⟨c776M,
  GhostNGram.check_neverHalts c776M c776S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c776t_closed)⟩
noncomputable def c777M : Machine 4 := unpackMachine4 14784771297
noncomputable def c777tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x33fccccf303fcccc333300c0c33033cccffc00ff00ffc033f0000c33030ccfc0300c
noncomputable def c777tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x30ffccfff300fc03f303fccc0ff300cc030203c080ffd03f04c0fd33ff400f3
noncomputable def c777t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 193) c777tl c777tr
noncomputable def c777S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0xcc3300), c777t⟩
theorem c777tl_closed : every (GhostNGram.checkLocal c777M c777S 2) c777tl.values = true := by
  decide +kernel
theorem c777tr_closed : every (GhostNGram.checkLocal c777M c777S 2) c777tr.values = true := by
  decide +kernel
theorem c777t_closed : every (GhostNGram.checkLocal c777M c777S 2) c777t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 193) c777tl c777tr (by decide +kernel) c777tl_closed c777tr_closed
noncomputable def c777 : VerifiedNonhalting4 := ⟨c777M,
  GhostNGram.check_neverHalts c777M c777S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c777t_closed)⟩
noncomputable def c778M : Machine 4 := unpackMachine4 18624771297
noncomputable def c778tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0xc4da000ee955368003ba56cda000ee940003ef520101a377dd55000000032013454000ee966d98077c3401a201ddea22a98077c3401a2000143000000001808a9200006026d48000180000177dea627898077c34
noncomputable def c778tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0xd150eef9df6cf0000e77f13c00039df54da000e77c0033ef58938aa601ddafd53c00039df9e260001a3f13680004839b660001a3cd15000048300000190c080005ea43026cda000120c0030003893
noncomputable def c778t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 820968389) c778tl c778tr
noncomputable def c778S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x2efb80777dea3bbc0018000), (unpackWindows 13 3 5 0x62786cf0a9e2789cdb38aa60347136b66d54da68a80030000), c778t⟩
theorem c778tl_closed : every (GhostNGram.checkLocal c778M c778S 2) c778tl.values = true := by
  decide +kernel
theorem c778tr_closed : every (GhostNGram.checkLocal c778M c778S 2) c778tr.values = true := by
  decide +kernel
theorem c778t_closed : every (GhostNGram.checkLocal c778M c778S 2) c778t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 820968389) c778tl c778tr (by decide +kernel) c778tl_closed c778tr_closed
noncomputable def c778 : VerifiedNonhalting4 := ⟨c778M,
  GhostNGram.check_neverHalts c778M c778S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c778t_closed)⟩
noncomputable def c779M : Machine 4 := unpackMachine4 21184771297
noncomputable def c779tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3040fc10c33033cc0ff300ff00ffc030f0000c330300cfc0300c
noncomputable def c779tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x30ffccfff03fccc03f303fcc033003cc030200ff40ffd03c0803f3
noncomputable def c779t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49405) c779tl c779tr
noncomputable def c779S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c779t⟩
theorem c779tl_closed : every (GhostNGram.checkLocal c779M c779S 2) c779tl.values = true := by
  decide +kernel
theorem c779tr_closed : every (GhostNGram.checkLocal c779M c779S 2) c779tr.values = true := by
  decide +kernel
theorem c779t_closed : every (GhostNGram.checkLocal c779M c779S 2) c779t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49405) c779tl c779tr (by decide +kernel) c779tl_closed c779tr_closed
noncomputable def c779 : VerifiedNonhalting4 := ⟨c779M,
  GhostNGram.check_neverHalts c779M c779S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c779t_closed)⟩
noncomputable def c780M : Machine 4 := unpackMachine4 23744771297
noncomputable def c780tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x303f40ffd0ff3000c103f04300c0c33033f0000c3303003fc033cc
noncomputable def c780tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x30ffccfff03fccc03f303fcc033003cc33c203c0830c20ff0803f3
noncomputable def c780t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 770) c780tl c780tr
noncomputable def c780S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c780t⟩
theorem c780tl_closed : every (GhostNGram.checkLocal c780M c780S 2) c780tl.values = true := by
  decide +kernel
theorem c780tr_closed : every (GhostNGram.checkLocal c780M c780S 2) c780tr.values = true := by
  decide +kernel
theorem c780t_closed : every (GhostNGram.checkLocal c780M c780S 2) c780t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 770) c780tl c780tr (by decide +kernel) c780tl_closed c780tr_closed
noncomputable def c780 : VerifiedNonhalting4 := ⟨c780M,
  GhostNGram.check_neverHalts c780M c780S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c780t_closed)⟩
noncomputable def c781M : Machine 4 := unpackMachine4 25024771297
noncomputable def c781tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f0cc0cf3030cc3c033f00c3c333f3f003fc033f0000c330303cfc0300c
noncomputable def c781tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfff4fffd303f7c0fd03ff7ffcc003043fccfcf300fcc3ff300fc1
noncomputable def c781tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62412) c781tll c781tlr
noncomputable def c781trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f3f303fcc33f3fc3cc03f33cfcc00f30c3ccc03300c080f02f00ccf0f3
noncomputable def c781trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x33fffcfff30fffc3ff03ffcc0fff03fcc03f3ffcffff3f00fc03ff
noncomputable def c781tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16371) c781trl c781trr
noncomputable def c781t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 262141) c781tl c781tr
noncomputable def c781S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 6 3 2 0xfcf0fc300), c781t⟩
theorem c781tll_closed : every (GhostNGram.checkLocal c781M c781S 2) c781tll.values = true := by
  decide +kernel
theorem c781tlr_closed : every (GhostNGram.checkLocal c781M c781S 2) c781tlr.values = true := by
  decide +kernel
theorem c781tl_closed : every (GhostNGram.checkLocal c781M c781S 2) c781tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62412) c781tll c781tlr (by decide +kernel) c781tll_closed c781tlr_closed
theorem c781trl_closed : every (GhostNGram.checkLocal c781M c781S 2) c781trl.values = true := by
  decide +kernel
theorem c781trr_closed : every (GhostNGram.checkLocal c781M c781S 2) c781trr.values = true := by
  decide +kernel
theorem c781tr_closed : every (GhostNGram.checkLocal c781M c781S 2) c781tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16371) c781trl c781trr (by decide +kernel) c781trl_closed c781trr_closed
theorem c781t_closed : every (GhostNGram.checkLocal c781M c781S 2) c781t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 262141) c781tl c781tr (by decide +kernel) c781tl_closed c781tr_closed
noncomputable def c781 : VerifiedNonhalting4 := ⟨c781M,
  GhostNGram.check_neverHalts c781M c781S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c781t_closed)⟩
noncomputable def c782M : Machine 4 := unpackMachine4 723979297
noncomputable def c782tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xd150003ba501a201dd8a4068dd9854c0000000c8040003313201000176626622aa80777b0000000006022a4800018001a200014322aaddf77b0
noncomputable def c782tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xd150eecae33454fbb2b8cd150000483000c000e24c003331389300018990c080030eecc4634543bbef54d153eefbd500000190c080033eecc46
noncomputable def c782t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 28150036009) c782tl c782tr
noncomputable def c782S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x2ecc5df700eecc4df778eef7dd83bb00018000), (unpackWindows 4 3 5 0x1a268a80030000), c782t⟩
theorem c782tl_closed : every (GhostNGram.checkLocal c782M c782S 2) c782tl.values = true := by
  decide +kernel
theorem c782tr_closed : every (GhostNGram.checkLocal c782M c782S 2) c782tr.values = true := by
  decide +kernel
theorem c782t_closed : every (GhostNGram.checkLocal c782M c782S 2) c782t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 28150036009) c782tl c782tr (by decide +kernel) c782tl_closed c782tr_closed
noncomputable def c782 : VerifiedNonhalting4 := ⟨c782M,
  GhostNGram.check_neverHalts c782M c782S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c782t_closed)⟩
noncomputable def c783M : Machine 4 := unpackMachine4 743179297
noncomputable def c783t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3cc030203cf8c0330030433c1000c330300c030c0fd
noncomputable def c783S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0x3300), c783t⟩
theorem c783t_closed : every (GhostNGram.checkLocal c783M c783S 2) c783t.values = true := by
  decide +kernel
noncomputable def c783 : VerifiedNonhalting4 := ⟨c783M,
  GhostNGram.check_neverHalts c783M c783S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c783t_closed)⟩
noncomputable def c784M : Machine 4 := unpackMachine4 1984787297
noncomputable def c784tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc080fdc3f430230300c100c0c3000330c1
noncomputable def c784tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30cf03cf0f3033c0330f0b3c23f0b033
noncomputable def c784t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3842) c784tl c784tr
noncomputable def c784S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c784t⟩
theorem c784tl_closed : every (GhostNGram.checkLocal c784M c784S 1) c784tl.values = true := by
  decide +kernel
theorem c784tr_closed : every (GhostNGram.checkLocal c784M c784S 1) c784tr.values = true := by
  decide +kernel
theorem c784t_closed : every (GhostNGram.checkLocal c784M c784S 1) c784t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3842) c784tl c784tr (by decide +kernel) c784tl_closed c784tr_closed
noncomputable def c784 : VerifiedNonhalting4 := ⟨c784M,
  GhostNGram.check_neverHalts c784M c784S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c784t_closed)⟩
noncomputable def c785M : Machine 4 := unpackMachine4 3264787297
noncomputable def c785tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x302cc0800203f70fdc0080c1c304c0c00c0c30000403d
noncomputable def c785tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33f0cf03cf0f3003cfc200cc3c2030b0c2cf0b033
noncomputable def c785t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3842) c785tl c785tr
noncomputable def c785S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c785t⟩
theorem c785tl_closed : every (GhostNGram.checkLocal c785M c785S 1) c785tl.values = true := by
  decide +kernel
theorem c785tr_closed : every (GhostNGram.checkLocal c785M c785S 1) c785tr.values = true := by
  decide +kernel
theorem c785t_closed : every (GhostNGram.checkLocal c785M c785S 1) c785t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3842) c785tl c785tr (by decide +kernel) c785tl_closed c785tr_closed
noncomputable def c785 : VerifiedNonhalting4 := ⟨c785M,
  GhostNGram.check_neverHalts c785M c785S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c785t_closed)⟩
noncomputable def c786M : Machine 4 := unpackMachine4 5824787297
noncomputable def c786tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c0b0fd0c0b30203070c100c0c3030300fd
noncomputable def c786tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30cfc3cc00f033f033cf08fc200cc0f3
noncomputable def c786t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c786tl c786tr
noncomputable def c786S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c786t⟩
theorem c786tl_closed : every (GhostNGram.checkLocal c786M c786S 1) c786tl.values = true := by
  decide +kernel
theorem c786tr_closed : every (GhostNGram.checkLocal c786M c786S 1) c786tr.values = true := by
  decide +kernel
theorem c786t_closed : every (GhostNGram.checkLocal c786M c786S 1) c786t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c786tl c786tr (by decide +kernel) c786tl_closed c786tr_closed
noncomputable def c786 : VerifiedNonhalting4 := ⟨c786M,
  GhostNGram.check_neverHalts c786M c786S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c786t_closed)⟩
noncomputable def c787M : Machine 4 := unpackMachine4 8384787297
noncomputable def c787tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc0fd033f400c10cc33330c0330733300c0300330000c330300ccc3300c
noncomputable def c787tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xccf3333c00cf033ccccf33033cc033003cc33c200c0803c2ccf08c0f3
noncomputable def c787t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52477) c787tl c787tr
noncomputable def c787S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c787t⟩
theorem c787tl_closed : every (GhostNGram.checkLocal c787M c787S 2) c787tl.values = true := by
  decide +kernel
theorem c787tr_closed : every (GhostNGram.checkLocal c787M c787S 2) c787tr.values = true := by
  decide +kernel
theorem c787t_closed : every (GhostNGram.checkLocal c787M c787S 2) c787t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52477) c787tl c787tr (by decide +kernel) c787tl_closed c787tr_closed
noncomputable def c787 : VerifiedNonhalting4 := ⟨c787M,
  GhostNGram.check_neverHalts c787M c787S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c787t_closed)⟩
noncomputable def c788M : Machine 4 := unpackMachine4 10944787297
noncomputable def c788tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x330203f70fd0c080c100c0c3030330c1
noncomputable def c788tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc33f0f3033f0330f0b3c23f080f3
noncomputable def c788t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3842) c788tl c788tr
noncomputable def c788S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c788t⟩
theorem c788tl_closed : every (GhostNGram.checkLocal c788M c788S 1) c788tl.values = true := by
  decide +kernel
theorem c788tr_closed : every (GhostNGram.checkLocal c788M c788S 1) c788tr.values = true := by
  decide +kernel
theorem c788t_closed : every (GhostNGram.checkLocal c788M c788S 1) c788t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3842) c788tl c788tr (by decide +kernel) c788tl_closed c788tr_closed
noncomputable def c788 : VerifiedNonhalting4 := ⟨c788M,
  GhostNGram.check_neverHalts c788M c788S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c788t_closed)⟩
noncomputable def c789M : Machine 4 := unpackMachine4 14784787297
noncomputable def c789tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x330203f70fd0c080c100c0c3030330c1
noncomputable def c789tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3ff0f303ff0330f0b3c23f080f3
noncomputable def c789t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3842) c789tl c789tr
noncomputable def c789S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c789t⟩
theorem c789tl_closed : every (GhostNGram.checkLocal c789M c789S 1) c789tl.values = true := by
  decide +kernel
theorem c789tr_closed : every (GhostNGram.checkLocal c789M c789S 1) c789tr.values = true := by
  decide +kernel
theorem c789t_closed : every (GhostNGram.checkLocal c789M c789S 1) c789t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3842) c789tl c789tr (by decide +kernel) c789tl_closed c789tr_closed
noncomputable def c789 : VerifiedNonhalting4 := ⟨c789M,
  GhostNGram.check_neverHalts c789M c789S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c789t_closed)⟩
noncomputable def c790M : Machine 4 := unpackMachine4 21184787297
noncomputable def c790tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x303f403fd0030433cc0ff300fc10c0300ff00ffc030f0000c330300cfc030cc
noncomputable def c790tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3ffccfff00ffcc03f303fcc3ff00fccc033003cc33c200c080f0203f080ff3
noncomputable def c790t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4093) c790tl c790tr
noncomputable def c790S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c790t⟩
theorem c790tl_closed : every (GhostNGram.checkLocal c790M c790S 2) c790tl.values = true := by
  decide +kernel
theorem c790tr_closed : every (GhostNGram.checkLocal c790M c790S 2) c790tr.values = true := by
  decide +kernel
theorem c790t_closed : every (GhostNGram.checkLocal c790M c790S 2) c790t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4093) c790tl c790tr (by decide +kernel) c790tl_closed c790tr_closed
noncomputable def c790 : VerifiedNonhalting4 := ⟨c790M,
  GhostNGram.check_neverHalts c790M c790S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c790t_closed)⟩
noncomputable def c791M : Machine 4 := unpackMachine4 23744787297
noncomputable def c791tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x330203f70fd0c080c100c0c3030330c1
noncomputable def c791tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3ff0f303ff0330f0b3c23f080f3
noncomputable def c791t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3842) c791tl c791tr
noncomputable def c791S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c791t⟩
theorem c791tl_closed : every (GhostNGram.checkLocal c791M c791S 1) c791tl.values = true := by
  decide +kernel
theorem c791tr_closed : every (GhostNGram.checkLocal c791M c791S 1) c791tr.values = true := by
  decide +kernel
theorem c791t_closed : every (GhostNGram.checkLocal c791M c791S 1) c791t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3842) c791tl c791tr (by decide +kernel) c791tl_closed c791tr_closed
noncomputable def c791 : VerifiedNonhalting4 := ⟨c791M,
  GhostNGram.check_neverHalts c791M c791S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c791t_closed)⟩
noncomputable def c792M : Machine 4 := unpackMachine4 25024787297
noncomputable def c792tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c23c0bf020c080fdc3f73020304cccf330c0c00c0c30f0330c1
noncomputable def c792tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ff0ffffcf3f33fcf03ff3cf0f333cf0333f0bfc203cc3f3
noncomputable def c792t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13250) c792tl c792tr
noncomputable def c792S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c792t⟩
theorem c792tl_closed : every (GhostNGram.checkLocal c792M c792S 1) c792tl.values = true := by
  decide +kernel
theorem c792tr_closed : every (GhostNGram.checkLocal c792M c792S 1) c792tr.values = true := by
  decide +kernel
theorem c792t_closed : every (GhostNGram.checkLocal c792M c792S 1) c792t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13250) c792tl c792tr (by decide +kernel) c792tl_closed c792tr_closed
noncomputable def c792 : VerifiedNonhalting4 := ⟨c792M,
  GhostNGram.check_neverHalts c792M c792S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c792t_closed)⟩
noncomputable def c793M : Machine 4 := unpackMachine4 1984795297
noncomputable def c793tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0b0c103f70fd3333ccc00c0c3030300c1
noncomputable def c793tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc03f3f33fcfff303cf0f33c0bf02c0cc3f3
noncomputable def c793t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13058) c793tl c793tr
noncomputable def c793S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c793t⟩
theorem c793tl_closed : every (GhostNGram.checkLocal c793M c793S 1) c793tl.values = true := by
  decide +kernel
theorem c793tr_closed : every (GhostNGram.checkLocal c793M c793S 1) c793tr.values = true := by
  decide +kernel
theorem c793t_closed : every (GhostNGram.checkLocal c793M c793S 1) c793t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13058) c793tl c793tr (by decide +kernel) c793tl_closed c793tr_closed
noncomputable def c793 : VerifiedNonhalting4 := ⟨c793M,
  GhostNGram.check_neverHalts c793M c793S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c793t_closed)⟩
noncomputable def c794M : Machine 4 := unpackMachine4 4544795297
noncomputable def c794tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x20c0b0c103f70fd3333ccc00c0c3030300c1
noncomputable def c794tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ff3c03c3f3cfccff3c0cc0f33c0bf0200cf0f3
noncomputable def c794t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13058) c794tl c794tr
noncomputable def c794S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c794t⟩
theorem c794tl_closed : every (GhostNGram.checkLocal c794M c794S 1) c794tl.values = true := by
  decide +kernel
theorem c794tr_closed : every (GhostNGram.checkLocal c794M c794S 1) c794tr.values = true := by
  decide +kernel
theorem c794t_closed : every (GhostNGram.checkLocal c794M c794S 1) c794t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13058) c794tl c794tr (by decide +kernel) c794tl_closed c794tr_closed
noncomputable def c794 : VerifiedNonhalting4 := ⟨c794M,
  GhostNGram.check_neverHalts c794M c794S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c794t_closed)⟩
noncomputable def c795M : Machine 4 := unpackMachine4 8384795297
noncomputable def c795tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3ccc0fc300ccc333303c0c03c30000c03030cc0c33c30
noncomputable def c795tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3300cccfc33ff00c03330f00fcc33f303fcc33cf0
noncomputable def c795tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3888) c795tlll c795tllr
noncomputable def c795tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3ccc0c33330cc3c3303f0ccf030330cccc333f0c
noncomputable def c795tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc0fd003040cc1003f73fcc3f33333cc3cf30ffcc
noncomputable def c795tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212172) c795tlrl c795tlrr
noncomputable def c795tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15372) c795tll c795tlr
noncomputable def c795trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x330cccffd00c08c0330f3f73cfdcc3f40cfd333f4c3fd
noncomputable def c795trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x333f300fccc3f30cfcc0cf333ccc00f3303ccccf3
noncomputable def c795trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49971) c795trll c795trlr
noncomputable def c795trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcf0ff303cc30ff0c3fc00f0ffcf3ff33003ccc0f
noncomputable def c795trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3cfcf30f3fc3cf33f3fcccf3033fc0cf3333c03cf
noncomputable def c795trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 249615) c795trrl c795trrr
noncomputable def c795tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53235) c795trl c795trr
noncomputable def c795t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12541) c795tl c795tr
noncomputable def c795S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 5 3 2 0xfcc3300), c795t⟩
theorem c795tlll_closed : every (GhostNGram.checkLocal c795M c795S 2) c795tlll.values = true := by
  decide +kernel
theorem c795tllr_closed : every (GhostNGram.checkLocal c795M c795S 2) c795tllr.values = true := by
  decide +kernel
theorem c795tll_closed : every (GhostNGram.checkLocal c795M c795S 2) c795tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3888) c795tlll c795tllr (by decide +kernel) c795tlll_closed c795tllr_closed
theorem c795tlrl_closed : every (GhostNGram.checkLocal c795M c795S 2) c795tlrl.values = true := by
  decide +kernel
theorem c795tlrr_closed : every (GhostNGram.checkLocal c795M c795S 2) c795tlrr.values = true := by
  decide +kernel
theorem c795tlr_closed : every (GhostNGram.checkLocal c795M c795S 2) c795tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212172) c795tlrl c795tlrr (by decide +kernel) c795tlrl_closed c795tlrr_closed
theorem c795tl_closed : every (GhostNGram.checkLocal c795M c795S 2) c795tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15372) c795tll c795tlr (by decide +kernel) c795tll_closed c795tlr_closed
theorem c795trll_closed : every (GhostNGram.checkLocal c795M c795S 2) c795trll.values = true := by
  decide +kernel
theorem c795trlr_closed : every (GhostNGram.checkLocal c795M c795S 2) c795trlr.values = true := by
  decide +kernel
theorem c795trl_closed : every (GhostNGram.checkLocal c795M c795S 2) c795trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49971) c795trll c795trlr (by decide +kernel) c795trll_closed c795trlr_closed
theorem c795trrl_closed : every (GhostNGram.checkLocal c795M c795S 2) c795trrl.values = true := by
  decide +kernel
theorem c795trrr_closed : every (GhostNGram.checkLocal c795M c795S 2) c795trrr.values = true := by
  decide +kernel
theorem c795trr_closed : every (GhostNGram.checkLocal c795M c795S 2) c795trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 249615) c795trrl c795trrr (by decide +kernel) c795trrl_closed c795trrr_closed
theorem c795tr_closed : every (GhostNGram.checkLocal c795M c795S 2) c795tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53235) c795trl c795trr (by decide +kernel) c795trl_closed c795trr_closed
theorem c795t_closed : every (GhostNGram.checkLocal c795M c795S 2) c795t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12541) c795tl c795tr (by decide +kernel) c795tl_closed c795tr_closed
noncomputable def c795 : VerifiedNonhalting4 := ⟨c795M,
  GhostNGram.check_neverHalts c795M c795S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c795t_closed)⟩
noncomputable def c796M : Machine 4 := unpackMachine4 10944795297
noncomputable def c796tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc02f00b0c103f70fd3333ccc00c0c3030300c1
noncomputable def c796tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ff3c03c3f3cfccff3c0cc0f3cc08f02fc0b0f3
noncomputable def c796t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 770) c796tl c796tr
noncomputable def c796S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c796t⟩
theorem c796tl_closed : every (GhostNGram.checkLocal c796M c796S 1) c796tl.values = true := by
  decide +kernel
theorem c796tr_closed : every (GhostNGram.checkLocal c796M c796S 1) c796tr.values = true := by
  decide +kernel
theorem c796t_closed : every (GhostNGram.checkLocal c796M c796S 1) c796t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 770) c796tl c796tr (by decide +kernel) c796tl_closed c796tr_closed
noncomputable def c796 : VerifiedNonhalting4 := ⟨c796M,
  GhostNGram.check_neverHalts c796M c796S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c796t_closed)⟩
noncomputable def c797M : Machine 4 := unpackMachine4 17344795297
noncomputable def c797tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc020c0b0c103f70fd3333ccc00c0c3030300c1
noncomputable def c797tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0ff3f33fcfff303cf0f33c0bf02c0cc3f3
noncomputable def c797t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13058) c797tl c797tr
noncomputable def c797S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c797t⟩
theorem c797tl_closed : every (GhostNGram.checkLocal c797M c797S 1) c797tl.values = true := by
  decide +kernel
theorem c797tr_closed : every (GhostNGram.checkLocal c797M c797S 1) c797tr.values = true := by
  decide +kernel
theorem c797t_closed : every (GhostNGram.checkLocal c797M c797S 1) c797t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13058) c797tl c797tr (by decide +kernel) c797tl_closed c797tr_closed
noncomputable def c797 : VerifiedNonhalting4 := ⟨c797M,
  GhostNGram.check_neverHalts c797M c797S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c797t_closed)⟩
noncomputable def c798M : Machine 4 := unpackMachine4 21184795297
noncomputable def c798tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xc0fd003040fc10cf3030cc3c3303fcc0ffc033f003fc030f0000c330303c3c0300c
noncomputable def c798tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xcfff30ffc0ffff00fc0ff3300fcc0ff00fccc033003cc03020cff40ffd03c0833f3
noncomputable def c798t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1021) c798tl c798tr
noncomputable def c798S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0x3c3300), c798t⟩
theorem c798tl_closed : every (GhostNGram.checkLocal c798M c798S 2) c798tl.values = true := by
  decide +kernel
theorem c798tr_closed : every (GhostNGram.checkLocal c798M c798S 2) c798tr.values = true := by
  decide +kernel
theorem c798t_closed : every (GhostNGram.checkLocal c798M c798S 2) c798t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1021) c798tl c798tr (by decide +kernel) c798tl_closed c798tr_closed
noncomputable def c798 : VerifiedNonhalting4 := ⟨c798M,
  GhostNGram.check_neverHalts c798M c798S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c798t_closed)⟩
noncomputable def c799M : Machine 4 := unpackMachine4 23744795297
noncomputable def c799tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x302cc0b0c103f70fd3333ccc00c0c3030300c1
noncomputable def c799tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ff3c0fc3f3cfccff3c0cc0f3fc08cc2f30b0f3
noncomputable def c799t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3842) c799tl c799tr
noncomputable def c799S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c799t⟩
theorem c799tl_closed : every (GhostNGram.checkLocal c799M c799S 1) c799tl.values = true := by
  decide +kernel
theorem c799tr_closed : every (GhostNGram.checkLocal c799M c799S 1) c799tr.values = true := by
  decide +kernel
theorem c799t_closed : every (GhostNGram.checkLocal c799M c799S 1) c799t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3842) c799tl c799tr (by decide +kernel) c799tl_closed c799tr_closed
noncomputable def c799 : VerifiedNonhalting4 := ⟨c799M,
  GhostNGram.check_neverHalts c799M c799S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c799t_closed)⟩
noncomputable def c800M : Machine 4 := unpackMachine4 704643337
noncomputable def c800t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 6 0xc080f3303003000300c1
noncomputable def c800S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c800t⟩
theorem c800t_closed : every (GhostNGram.checkLocal c800M c800S 1) c800t.values = true := by
  decide +kernel
noncomputable def c800 : VerifiedNonhalting4 := ⟨c800M,
  GhostNGram.check_neverHalts c800M c800S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c800t_closed)⟩
noncomputable def c801M : Machine 4 := unpackMachine4 707867357
noncomputable def c801t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3303cc0020c0800e030400d00c0c3030300cd
noncomputable def c801S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c801t⟩
theorem c801t_closed : every (GhostNGram.checkLocal c801M c801S 1) c801t.values = true := by
  decide +kernel
noncomputable def c801 : VerifiedNonhalting4 := ⟨c801M,
  GhostNGram.check_neverHalts c801M c801S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c801t_closed)⟩
noncomputable def c802M : Machine 4 := unpackMachine4 711067357
noncomputable def c802t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc0f3000830200380c10034c0c00c0c3000040cd
noncomputable def c802S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c802t⟩
theorem c802t_closed : every (GhostNGram.checkLocal c802M c802S 1) c802t.values = true := by
  decide +kernel
noncomputable def c802 : VerifiedNonhalting4 := ⟨c802M,
  GhostNGram.check_neverHalts c802M c802S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c802t_closed)⟩
noncomputable def c803M : Machine 4 := unpackMachine4 714267357
noncomputable def c803t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3303cc0020c0800e030400d00c0c3030300cd
noncomputable def c803S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c803t⟩
theorem c803t_closed : every (GhostNGram.checkLocal c803M c803S 1) c803t.values = true := by
  decide +kernel
noncomputable def c803 : VerifiedNonhalting4 := ⟨c803M,
  GhostNGram.check_neverHalts c803M c803S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c803t_closed)⟩
noncomputable def c804M : Machine 4 := unpackMachine4 717467357
noncomputable def c804t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3303cc0020c0800e030400d00c0c3030300cd
noncomputable def c804S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c804t⟩
theorem c804t_closed : every (GhostNGram.checkLocal c804M c804S 1) c804t.values = true := by
  decide +kernel
noncomputable def c804 : VerifiedNonhalting4 := ⟨c804M,
  GhostNGram.check_neverHalts c804M c804S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c804t_closed)⟩
noncomputable def c805M : Machine 4 := unpackMachine4 723867357
noncomputable def c805t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3303cc0020c0800e030400d00c0c3030300cd
noncomputable def c805S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c805t⟩
theorem c805t_closed : every (GhostNGram.checkLocal c805M c805S 1) c805t.values = true := by
  decide +kernel
noncomputable def c805 : VerifiedNonhalting4 := ⟨c805M,
  GhostNGram.check_neverHalts c805M c805S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c805t_closed)⟩
noncomputable def c806M : Machine 4 := unpackMachine4 727067357
noncomputable def c806t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc0f3000830200380c10034c0c00c0c3000040cd
noncomputable def c806S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c806t⟩
theorem c806t_closed : every (GhostNGram.checkLocal c806M c806S 1) c806t.values = true := by
  decide +kernel
noncomputable def c806 : VerifiedNonhalting4 := ⟨c806M,
  GhostNGram.check_neverHalts c806M c806S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c806t_closed)⟩
noncomputable def c807M : Machine 4 := unpackMachine4 730267357
noncomputable def c807t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3303cc0020c0800e030400d00c0c3030300cd
noncomputable def c807S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c807t⟩
theorem c807t_closed : every (GhostNGram.checkLocal c807M c807S 1) c807t.values = true := by
  decide +kernel
noncomputable def c807 : VerifiedNonhalting4 := ⟨c807M,
  GhostNGram.check_neverHalts c807M c807S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c807t_closed)⟩
noncomputable def c808M : Machine 4 := unpackMachine4 733467357
noncomputable def c808t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3303cc0020c0800e030400d00c0c3030300cd
noncomputable def c808S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c808t⟩
theorem c808t_closed : every (GhostNGram.checkLocal c808M c808S 1) c808t.values = true := by
  decide +kernel
noncomputable def c808 : VerifiedNonhalting4 := ⟨c808M,
  GhostNGram.check_neverHalts c808M c808S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c808t_closed)⟩
noncomputable def c809M : Machine 4 := unpackMachine4 739867357
noncomputable def c809t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3303cc0020c0803e030400d00c0c3030300cd
noncomputable def c809S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c809t⟩
theorem c809t_closed : every (GhostNGram.checkLocal c809M c809S 1) c809t.values = true := by
  decide +kernel
noncomputable def c809 : VerifiedNonhalting4 := ⟨c809M,
  GhostNGram.check_neverHalts c809M c809S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c809t_closed)⟩
noncomputable def c810M : Machine 4 := unpackMachine4 743067357
noncomputable def c810t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc0f3000830200f80c10034c0c00c0c3030040cd
noncomputable def c810S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c810t⟩
theorem c810t_closed : every (GhostNGram.checkLocal c810M c810S 1) c810t.values = true := by
  decide +kernel
noncomputable def c810 : VerifiedNonhalting4 := ⟨c810M,
  GhostNGram.check_neverHalts c810M c810S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c810t_closed)⟩
noncomputable def c811M : Machine 4 := unpackMachine4 746267357
noncomputable def c811tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30cd003700d03340c100c0c3030330c1
noncomputable def c811tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f300cf03303ccf023008302cc0803e
noncomputable def c811t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 2) c811tl c811tr
noncomputable def c811S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c811t⟩
theorem c811tl_closed : every (GhostNGram.checkLocal c811M c811S 1) c811tl.values = true := by
  decide +kernel
theorem c811tr_closed : every (GhostNGram.checkLocal c811M c811S 1) c811tr.values = true := by
  decide +kernel
theorem c811t_closed : every (GhostNGram.checkLocal c811M c811S 1) c811t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 2) c811tl c811tr (by decide +kernel) c811tl_closed c811tr_closed
noncomputable def c811 : VerifiedNonhalting4 := ⟨c811M,
  GhostNGram.check_neverHalts c811M c811S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c811t_closed)⟩
noncomputable def c812M : Machine 4 := unpackMachine4 749467357
noncomputable def c812tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc33400dc0340cd30300c100c0c30f0c30c1
noncomputable def c812tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3cc03330cc0f33c0803e0008302cc0b03e
noncomputable def c812t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c812tl c812tr
noncomputable def c812S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c812t⟩
theorem c812tl_closed : every (GhostNGram.checkLocal c812M c812S 1) c812tl.values = true := by
  decide +kernel
theorem c812tr_closed : every (GhostNGram.checkLocal c812M c812S 1) c812tr.values = true := by
  decide +kernel
theorem c812t_closed : every (GhostNGram.checkLocal c812M c812S 1) c812t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c812tl c812tr (by decide +kernel) c812tl_closed c812tr_closed
noncomputable def c812 : VerifiedNonhalting4 := ⟨c812M,
  GhostNGram.check_neverHalts c812M c812S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c812t_closed)⟩
noncomputable def c813M : Machine 4 := unpackMachine4 759067357
noncomputable def c813t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3303cc0020c0803e030400d00c0c3030300cd
noncomputable def c813S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c813t⟩
theorem c813t_closed : every (GhostNGram.checkLocal c813M c813S 1) c813t.values = true := by
  decide +kernel
noncomputable def c813 : VerifiedNonhalting4 := ⟨c813M,
  GhostNGram.check_neverHalts c813M c813S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c813t_closed)⟩
noncomputable def c814M : Machine 4 := unpackMachine4 765467357
noncomputable def c814t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3303cc0020c0803e030400d00c0c3030300cd
noncomputable def c814S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c814t⟩
theorem c814t_closed : every (GhostNGram.checkLocal c814M c814S 1) c814t.values = true := by
  decide +kernel
noncomputable def c814 : VerifiedNonhalting4 := ⟨c814M,
  GhostNGram.check_neverHalts c814M c814S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c814t_closed)⟩
noncomputable def c815M : Machine 4 := unpackMachine4 4544675357
noncomputable def c815t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3003c0020c08033030400d00c0c3030300cd
noncomputable def c815S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c815t⟩
theorem c815t_closed : every (GhostNGram.checkLocal c815M c815S 1) c815t.values = true := by
  decide +kernel
noncomputable def c815 : VerifiedNonhalting4 := ⟨c815M,
  GhostNGram.check_neverHalts c815M c815S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c815t_closed)⟩
noncomputable def c816M : Machine 4 := unpackMachine4 17344675357
noncomputable def c816tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30cd003700d03340c100c0c3030330c1
noncomputable def c816tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc0f3c3cc0330c0b3023c0b033
noncomputable def c816t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c816tl c816tr
noncomputable def c816S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c816t⟩
theorem c816tl_closed : every (GhostNGram.checkLocal c816M c816S 1) c816tl.values = true := by
  decide +kernel
theorem c816tr_closed : every (GhostNGram.checkLocal c816M c816S 1) c816tr.values = true := by
  decide +kernel
theorem c816t_closed : every (GhostNGram.checkLocal c816M c816S 1) c816t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c816tl c816tr (by decide +kernel) c816tl_closed c816tr_closed
noncomputable def c816 : VerifiedNonhalting4 := ⟨c816M,
  GhostNGram.check_neverHalts c816M c816S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c816t_closed)⟩
noncomputable def c817M : Machine 4 := unpackMachine4 714339357
noncomputable def c817tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3d03f70c100f703d3007c0100c0c3030300c1
noncomputable def c817tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3c3cf00e3038033cc08f02000b0020c0800e
noncomputable def c817t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c817tl c817tr
noncomputable def c817S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c817t⟩
theorem c817tl_closed : every (GhostNGram.checkLocal c817M c817S 1) c817tl.values = true := by
  decide +kernel
theorem c817tr_closed : every (GhostNGram.checkLocal c817M c817S 1) c817tr.values = true := by
  decide +kernel
theorem c817t_closed : every (GhostNGram.checkLocal c817M c817S 1) c817t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c817tl c817tr (by decide +kernel) c817tl_closed c817tr_closed
noncomputable def c817 : VerifiedNonhalting4 := ⟨c817M,
  GhostNGram.check_neverHalts c817M c817S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c817t_closed)⟩
noncomputable def c818M : Machine 4 := unpackMachine4 746339357
noncomputable def c818tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f70fd00f703d30f7c010304c0c00c0c3030070c1
noncomputable def c818tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cf0f330fbc3ec0cff0200fb302f0083023c0b03e
noncomputable def c818t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c818tl c818tr
noncomputable def c818S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c818t⟩
theorem c818tl_closed : every (GhostNGram.checkLocal c818M c818S 1) c818tl.values = true := by
  decide +kernel
theorem c818tr_closed : every (GhostNGram.checkLocal c818M c818S 1) c818tr.values = true := by
  decide +kernel
theorem c818t_closed : every (GhostNGram.checkLocal c818M c818S 1) c818t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c818tl c818tr (by decide +kernel) c818tl_closed c818tr_closed
noncomputable def c818 : VerifiedNonhalting4 := ⟨c818M,
  GhostNGram.check_neverHalts c818M c818S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c818t_closed)⟩
noncomputable def c819M : Machine 4 := unpackMachine4 765539357
noncomputable def c819t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cc30200f80c100c0c0c300403d
noncomputable def c819S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c819t⟩
theorem c819t_closed : every (GhostNGram.checkLocal c819M c819S 1) c819t.values = true := by
  decide +kernel
noncomputable def c819 : VerifiedNonhalting4 := ⟨c819M,
  GhostNGram.check_neverHalts c819M c819S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c819t_closed)⟩
noncomputable def c820M : Machine 4 := unpackMachine4 711147357
noncomputable def c820tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfdc30403dc0f700100c0c3030300c1
noncomputable def c820tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3cf03303ccf023008302cc08c0e
noncomputable def c820t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c820tl c820tr
noncomputable def c820S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c820t⟩
theorem c820tl_closed : every (GhostNGram.checkLocal c820M c820S 1) c820tl.values = true := by
  decide +kernel
theorem c820tr_closed : every (GhostNGram.checkLocal c820M c820S 1) c820tr.values = true := by
  decide +kernel
theorem c820t_closed : every (GhostNGram.checkLocal c820M c820S 1) c820t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c820tl c820tr (by decide +kernel) c820tl_closed c820tr_closed
noncomputable def c820 : VerifiedNonhalting4 := ⟨c820M,
  GhostNGram.check_neverHalts c820M c820S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c820t_closed)⟩
noncomputable def c821M : Machine 4 := unpackMachine4 714347357
noncomputable def c821tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30fd00f703d03f40c100c0c3030330c1
noncomputable def c821tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f300cf03303ccf023008302cc08c0e
noncomputable def c821t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12290) c821tl c821tr
noncomputable def c821S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c821t⟩
theorem c821tl_closed : every (GhostNGram.checkLocal c821M c821S 1) c821tl.values = true := by
  decide +kernel
theorem c821tr_closed : every (GhostNGram.checkLocal c821M c821S 1) c821tr.values = true := by
  decide +kernel
theorem c821t_closed : every (GhostNGram.checkLocal c821M c821S 1) c821t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12290) c821tl c821tr (by decide +kernel) c821tl_closed c821tr_closed
noncomputable def c821 : VerifiedNonhalting4 := ⟨c821M,
  GhostNGram.check_neverHalts c821M c821S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c821t_closed)⟩
noncomputable def c822M : Machine 4 := unpackMachine4 717547357
noncomputable def c822tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f403dc0f40c100c0c3030330c1
noncomputable def c822tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3cf03303ccf023008302cc08c0e
noncomputable def c822t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c822tl c822tr
noncomputable def c822S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c822t⟩
theorem c822tl_closed : every (GhostNGram.checkLocal c822M c822S 1) c822tl.values = true := by
  decide +kernel
theorem c822tr_closed : every (GhostNGram.checkLocal c822M c822S 1) c822tr.values = true := by
  decide +kernel
theorem c822t_closed : every (GhostNGram.checkLocal c822M c822S 1) c822t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c822tl c822tr (by decide +kernel) c822tl_closed c822tr_closed
noncomputable def c822 : VerifiedNonhalting4 := ⟨c822M,
  GhostNGram.check_neverHalts c822M c822S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c822t_closed)⟩
noncomputable def c823M : Machine 4 := unpackMachine4 723947357
noncomputable def c823tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc3300c303030c3cc0cf000c303030c000c
noncomputable def c823tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3f403dc0f40fd03070c100070013004cc1
noncomputable def c823tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3852) c823tll c823tlr
noncomputable def c823trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3038f02003b00e3008302cff4002c00b302
noncomputable def c823trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f30ccf33303cc033cc38f0e333b033
noncomputable def c823tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 782) c823trl c823trr
noncomputable def c823t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c823tl c823tr
noncomputable def c823S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c823t⟩
theorem c823tll_closed : every (GhostNGram.checkLocal c823M c823S 1) c823tll.values = true := by
  decide +kernel
theorem c823tlr_closed : every (GhostNGram.checkLocal c823M c823S 1) c823tlr.values = true := by
  decide +kernel
theorem c823tl_closed : every (GhostNGram.checkLocal c823M c823S 1) c823tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3852) c823tll c823tlr (by decide +kernel) c823tll_closed c823tlr_closed
theorem c823trl_closed : every (GhostNGram.checkLocal c823M c823S 1) c823trl.values = true := by
  decide +kernel
theorem c823trr_closed : every (GhostNGram.checkLocal c823M c823S 1) c823trr.values = true := by
  decide +kernel
theorem c823tr_closed : every (GhostNGram.checkLocal c823M c823S 1) c823tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 782) c823trl c823trr (by decide +kernel) c823trl_closed c823trr_closed
theorem c823t_closed : every (GhostNGram.checkLocal c823M c823S 1) c823t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c823tl c823tr (by decide +kernel) c823tl_closed c823tr_closed
noncomputable def c823 : VerifiedNonhalting4 := ⟨c823M,
  GhostNGram.check_neverHalts c823M c823S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c823t_closed)⟩
noncomputable def c824M : Machine 4 := unpackMachine4 727147357
noncomputable def c824tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f403dc0f40c100c0c3030330c1
noncomputable def c824tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3cf03303ccf023008302cc08c0e
noncomputable def c824t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c824tl c824tr
noncomputable def c824S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c824t⟩
theorem c824tl_closed : every (GhostNGram.checkLocal c824M c824S 1) c824tl.values = true := by
  decide +kernel
theorem c824tr_closed : every (GhostNGram.checkLocal c824M c824S 1) c824tr.values = true := by
  decide +kernel
theorem c824t_closed : every (GhostNGram.checkLocal c824M c824S 1) c824t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c824tl c824tr (by decide +kernel) c824tl_closed c824tr_closed
noncomputable def c824 : VerifiedNonhalting4 := ⟨c824M,
  GhostNGram.check_neverHalts c824M c824S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c824t_closed)⟩
noncomputable def c825M : Machine 4 := unpackMachine4 730347357
noncomputable def c825tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x2c00b03d03f70fd03070c100c0c30303003d
noncomputable def c825tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3cc033c0cc0f3003b00e0c0b3023c08c0e
noncomputable def c825t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c825tl c825tr
noncomputable def c825S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c825t⟩
theorem c825tl_closed : every (GhostNGram.checkLocal c825M c825S 1) c825tl.values = true := by
  decide +kernel
theorem c825tr_closed : every (GhostNGram.checkLocal c825M c825S 1) c825tr.values = true := by
  decide +kernel
theorem c825t_closed : every (GhostNGram.checkLocal c825M c825S 1) c825t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c825tl c825tr (by decide +kernel) c825tl_closed c825tr_closed
noncomputable def c825 : VerifiedNonhalting4 := ⟨c825M,
  GhostNGram.check_neverHalts c825M c825S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c825t_closed)⟩
noncomputable def c826M : Machine 4 := unpackMachine4 739947357
noncomputable def c826tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30fd33f403dc0f40fd30300c100c0c30f0c30c1
noncomputable def c826tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3cfc3ec0cc0f33c0bf023008302cc08c3e
noncomputable def c826t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c826tl c826tr
noncomputable def c826S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c826t⟩
theorem c826tl_closed : every (GhostNGram.checkLocal c826M c826S 1) c826tl.values = true := by
  decide +kernel
theorem c826tr_closed : every (GhostNGram.checkLocal c826M c826S 1) c826tr.values = true := by
  decide +kernel
theorem c826t_closed : every (GhostNGram.checkLocal c826M c826S 1) c826t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c826tl c826tr (by decide +kernel) c826tl_closed c826tr_closed
noncomputable def c826 : VerifiedNonhalting4 := ⟨c826M,
  GhostNGram.check_neverHalts c826M c826S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c826t_closed)⟩
noncomputable def c827M : Machine 4 := unpackMachine4 743147357
noncomputable def c827tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfdc30403dc0f7c0100c0c3030300c1
noncomputable def c827tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3cf03303ccf023008302cc08c3e
noncomputable def c827t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c827tl c827tr
noncomputable def c827S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c827t⟩
theorem c827tl_closed : every (GhostNGram.checkLocal c827M c827S 1) c827tl.values = true := by
  decide +kernel
theorem c827tr_closed : every (GhostNGram.checkLocal c827M c827S 1) c827tr.values = true := by
  decide +kernel
theorem c827t_closed : every (GhostNGram.checkLocal c827M c827S 1) c827t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c827tl c827tr (by decide +kernel) c827tl_closed c827tr_closed
noncomputable def c827 : VerifiedNonhalting4 := ⟨c827M,
  GhostNGram.check_neverHalts c827M c827S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c827t_closed)⟩
noncomputable def c828M : Machine 4 := unpackMachine4 746347357
noncomputable def c828tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30fd00f703d03f40c100c0c3030330c1
noncomputable def c828tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f330fb03303ccf02f008302cc0bf02
noncomputable def c828t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c828tl c828tr
noncomputable def c828S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c828t⟩
theorem c828tl_closed : every (GhostNGram.checkLocal c828M c828S 1) c828tl.values = true := by
  decide +kernel
theorem c828tr_closed : every (GhostNGram.checkLocal c828M c828S 1) c828tr.values = true := by
  decide +kernel
theorem c828t_closed : every (GhostNGram.checkLocal c828M c828S 1) c828t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c828tl c828tr (by decide +kernel) c828tl_closed c828tr_closed
noncomputable def c828 : VerifiedNonhalting4 := ⟨c828M,
  GhostNGram.check_neverHalts c828M c828S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c828t_closed)⟩
noncomputable def c829M : Machine 4 := unpackMachine4 749547357
noncomputable def c829tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30fd33f403dc0f40fd30300c100c0c30f0c30c1
noncomputable def c829tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3c3cfc3ec0cfc333c0bf023008302cc08c3e
noncomputable def c829t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c829tl c829tr
noncomputable def c829S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c829t⟩
theorem c829tl_closed : every (GhostNGram.checkLocal c829M c829S 1) c829tl.values = true := by
  decide +kernel
theorem c829tr_closed : every (GhostNGram.checkLocal c829M c829S 1) c829tr.values = true := by
  decide +kernel
theorem c829t_closed : every (GhostNGram.checkLocal c829M c829S 1) c829t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c829tl c829tr (by decide +kernel) c829tl_closed c829tr_closed
noncomputable def c829 : VerifiedNonhalting4 := ⟨c829M,
  GhostNGram.check_neverHalts c829M c829S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c829t_closed)⟩
noncomputable def c830M : Machine 4 := unpackMachine4 759147357
noncomputable def c830tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f403dc0f40c100c0c3030330c1
noncomputable def c830tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3cf03303ccf023008302cc08c3e
noncomputable def c830t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c830tl c830tr
noncomputable def c830S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c830t⟩
theorem c830tl_closed : every (GhostNGram.checkLocal c830M c830S 1) c830tl.values = true := by
  decide +kernel
theorem c830tr_closed : every (GhostNGram.checkLocal c830M c830S 1) c830tr.values = true := by
  decide +kernel
theorem c830t_closed : every (GhostNGram.checkLocal c830M c830S 1) c830t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c830tl c830tr (by decide +kernel) c830tl_closed c830tr_closed
noncomputable def c830 : VerifiedNonhalting4 := ⟨c830M,
  GhostNGram.check_neverHalts c830M c830S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c830t_closed)⟩
noncomputable def c831M : Machine 4 := unpackMachine4 4544755357
noncomputable def c831tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30fd33f403dc0f40fd30300c100c0c30f0c30c1
noncomputable def c831tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0ff03cc3303cf0f33c0bf02c008302cc08033
noncomputable def c831t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c831tl c831tr
noncomputable def c831S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c831t⟩
theorem c831tl_closed : every (GhostNGram.checkLocal c831M c831S 1) c831tl.values = true := by
  decide +kernel
theorem c831tr_closed : every (GhostNGram.checkLocal c831M c831S 1) c831tr.values = true := by
  decide +kernel
theorem c831t_closed : every (GhostNGram.checkLocal c831M c831S 1) c831t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c831tl c831tr (by decide +kernel) c831tl_closed c831tr_closed
noncomputable def c831 : VerifiedNonhalting4 := ⟨c831M,
  GhostNGram.check_neverHalts c831M c831S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c831t_closed)⟩
noncomputable def c832M : Machine 4 := unpackMachine4 8384755357
noncomputable def c832t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf03c30230cc0f3030403d00c3c303030cfd
noncomputable def c832S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c832t⟩
theorem c832t_closed : every (GhostNGram.checkLocal c832M c832S 1) c832t.values = true := by
  decide +kernel
noncomputable def c832 : VerifiedNonhalting4 := ⟨c832M,
  GhostNGram.check_neverHalts c832M c832S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c832t_closed)⟩
noncomputable def c833M : Machine 4 := unpackMachine4 17344755357
noncomputable def c833tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30fd33f403dc0f40fd30300c100c0c30f0c30c1
noncomputable def c833tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3ff0fcc3303cf0f33c0bf02f008302cc0b033
noncomputable def c833t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c833tl c833tr
noncomputable def c833S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c833t⟩
theorem c833tl_closed : every (GhostNGram.checkLocal c833M c833S 1) c833tl.values = true := by
  decide +kernel
theorem c833tr_closed : every (GhostNGram.checkLocal c833M c833S 1) c833tr.values = true := by
  decide +kernel
theorem c833t_closed : every (GhostNGram.checkLocal c833M c833S 1) c833t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c833tl c833tr (by decide +kernel) c833tl_closed c833tr_closed
noncomputable def c833 : VerifiedNonhalting4 := ⟨c833M,
  GhostNGram.check_neverHalts c833M c833S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c833t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part130
