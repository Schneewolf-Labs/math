import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part120
noncomputable def c1784M : Machine 4 := unpackMachine4 17519361537
noncomputable def c1784tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfbc3e03043c1f0c83fc3ff0cfc00c03f0f3f3ffc
noncomputable def c1784tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfffffffc3f33ffcff30cfc33f3f83fefff8c3f
noncomputable def c1784t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c1784tl c1784tr
noncomputable def c1784S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1784t⟩
theorem c1784tl_closed : every (GhostNGram.checkLocal c1784M c1784S 1) c1784tl.values = true := by
  decide +kernel
theorem c1784tr_closed : every (GhostNGram.checkLocal c1784M c1784S 1) c1784tr.values = true := by
  decide +kernel
theorem c1784t_closed : every (GhostNGram.checkLocal c1784M c1784S 1) c1784t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c1784tl c1784tr (by decide +kernel) c1784tl_closed c1784tr_closed
noncomputable def c1784 : VerifiedNonhalting4 := ⟨c1784M,
  GhostNGram.check_neverHalts c1784M c1784S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1784t_closed)⟩
noncomputable def c1785M : Machine 4 := unpackMachine4 18799361537
noncomputable def c1785tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0cbffc03043c1f3f03fc00c03f033f0ffc
noncomputable def c1785tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffccfff3fcffff0ccc3f03f83fe30cfc3f
noncomputable def c1785t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c1785tl c1785tr
noncomputable def c1785S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1785t⟩
theorem c1785tl_closed : every (GhostNGram.checkLocal c1785M c1785S 1) c1785tl.values = true := by
  decide +kernel
theorem c1785tr_closed : every (GhostNGram.checkLocal c1785M c1785S 1) c1785tr.values = true := by
  decide +kernel
theorem c1785t_closed : every (GhostNGram.checkLocal c1785M c1785S 1) c1785t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c1785tl c1785tr (by decide +kernel) c1785tl_closed c1785tr_closed
noncomputable def c1785 : VerifiedNonhalting4 := ⟨c1785M,
  GhostNGram.check_neverHalts c1785M c1785S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1785t_closed)⟩
noncomputable def c1786M : Machine 4 := unpackMachine4 21359361537
noncomputable def c1786t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfff30fccff0ff803e03f8c330f043fc03040fc00c03f033f3c32
noncomputable def c1786S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1786t⟩
theorem c1786t_closed : every (GhostNGram.checkLocal c1786M c1786S 1) c1786t.values = true := by
  decide +kernel
noncomputable def c1786 : VerifiedNonhalting4 := ⟨c1786M,
  GhostNGram.check_neverHalts c1786M c1786S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1786t_closed)⟩
noncomputable def c1787M : Machine 4 := unpackMachine4 23919361537
noncomputable def c1787t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33fcfff30cc0fe0ff8c3ff0c80c10f04cfc00c03f00ff003e
noncomputable def c1787S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1787t⟩
theorem c1787t_closed : every (GhostNGram.checkLocal c1787M c1787S 1) c1787t.values = true := by
  decide +kernel
noncomputable def c1787 : VerifiedNonhalting4 := ⟨c1787M,
  GhostNGram.check_neverHalts c1787M c1787S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1787t_closed)⟩
noncomputable def c1788M : Machine 4 := unpackMachine4 25199361537
noncomputable def c1788tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfe0ffbc3200f80fe0ff00c100c03f033f03c1
noncomputable def c1788tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffcff0ffcffff0fc0ff30cc3f330fccff
noncomputable def c1788t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4094) c1788tl c1788tr
noncomputable def c1788S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1788t⟩
theorem c1788tl_closed : every (GhostNGram.checkLocal c1788M c1788S 1) c1788tl.values = true := by
  decide +kernel
theorem c1788tr_closed : every (GhostNGram.checkLocal c1788M c1788S 1) c1788tr.values = true := by
  decide +kernel
theorem c1788t_closed : every (GhostNGram.checkLocal c1788M c1788S 1) c1788t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4094) c1788tl c1788tr (by decide +kernel) c1788tl_closed c1788tr_closed
noncomputable def c1788 : VerifiedNonhalting4 := ⟨c1788M,
  GhostNGram.check_neverHalts c1788M c1788S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1788t_closed)⟩
noncomputable def c1789M : Machine 4 := unpackMachine4 879449557
noncomputable def c1789t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc33f0c803e030403033f03fd
noncomputable def c1789S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1789t⟩
theorem c1789t_closed : every (GhostNGram.checkLocal c1789M c1789S 1) c1789t.values = true := by
  decide +kernel
noncomputable def c1789 : VerifiedNonhalting4 := ⟨c1789M,
  GhostNGram.check_neverHalts c1789M c1789S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1789t_closed)⟩
noncomputable def c1790M : Machine 4 := unpackMachine4 879457557
noncomputable def c1790tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0f7c010304cfc00c0cf0f3c3cfc
noncomputable def c1790tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30cfc3200fbffdf3f43fd3ff7032
noncomputable def c1790t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1790tl c1790tr
noncomputable def c1790S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1790t⟩
theorem c1790tl_closed : every (GhostNGram.checkLocal c1790M c1790S 1) c1790tl.values = true := by
  decide +kernel
theorem c1790tr_closed : every (GhostNGram.checkLocal c1790M c1790S 1) c1790tr.values = true := by
  decide +kernel
theorem c1790t_closed : every (GhostNGram.checkLocal c1790M c1790S 1) c1790t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1790tl c1790tr (by decide +kernel) c1790tl_closed c1790tr_closed
noncomputable def c1790 : VerifiedNonhalting4 := ⟨c1790M,
  GhostNGram.check_neverHalts c1790M c1790S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1790t_closed)⟩
noncomputable def c1791M : Machine 4 := unpackMachine4 2159361577
noncomputable def c1791tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc103f04c3fc03ff0cffc303f030fc000c00ff0300f003fc
noncomputable def c1791tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33cf0ff3c0ffe0c0cc30cf0ffc8003e0c3c833f203fc803fe
noncomputable def c1791t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61490) c1791tl c1791tr
noncomputable def c1791S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 2 3 2 0xc0), c1791t⟩
theorem c1791tl_closed : every (GhostNGram.checkLocal c1791M c1791S 2) c1791tl.values = true := by
  decide +kernel
theorem c1791tr_closed : every (GhostNGram.checkLocal c1791M c1791S 2) c1791tr.values = true := by
  decide +kernel
theorem c1791t_closed : every (GhostNGram.checkLocal c1791M c1791S 2) c1791t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61490) c1791tl c1791tr (by decide +kernel) c1791tl_closed c1791tr_closed
noncomputable def c1791 : VerifiedNonhalting4 := ⟨c1791M,
  GhostNGram.check_neverHalts c1791M c1791S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1791t_closed)⟩
noncomputable def c1792M : Machine 4 := unpackMachine4 4719361577
noncomputable def c1792t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc33333f03e0ffb3fec307c3200c0cfc030403e
noncomputable def c1792S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1792t⟩
theorem c1792t_closed : every (GhostNGram.checkLocal c1792M c1792S 1) c1792t.values = true := by
  decide +kernel
noncomputable def c1792 : VerifiedNonhalting4 := ⟨c1792M,
  GhostNGram.check_neverHalts c1792M c1792S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1792t_closed)⟩
noncomputable def c1793M : Machine 4 := unpackMachine4 8559361577
noncomputable def c1793tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfc3ff0f3cfcf0cfc30f3c3c00c03f000f033c
noncomputable def c1793tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfbff200fbc3efcc80f203043c1f0cbcf2
noncomputable def c1793tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c1793tll c1793tlr
noncomputable def c1793trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f3333ccc33f0ccf330ff8ffe03f8cfef3fbffe
noncomputable def c1793trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3cccff33cfcff03cf0f3fcfff3303ff0f
noncomputable def c1793tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15603) c1793trl c1793trr
noncomputable def c1793t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16190) c1793tl c1793tr
noncomputable def c1793S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1793t⟩
theorem c1793tll_closed : every (GhostNGram.checkLocal c1793M c1793S 1) c1793tll.values = true := by
  decide +kernel
theorem c1793tlr_closed : every (GhostNGram.checkLocal c1793M c1793S 1) c1793tlr.values = true := by
  decide +kernel
theorem c1793tl_closed : every (GhostNGram.checkLocal c1793M c1793S 1) c1793tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c1793tll c1793tlr (by decide +kernel) c1793tll_closed c1793tlr_closed
theorem c1793trl_closed : every (GhostNGram.checkLocal c1793M c1793S 1) c1793trl.values = true := by
  decide +kernel
theorem c1793trr_closed : every (GhostNGram.checkLocal c1793M c1793S 1) c1793trr.values = true := by
  decide +kernel
theorem c1793tr_closed : every (GhostNGram.checkLocal c1793M c1793S 1) c1793tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15603) c1793trl c1793trr (by decide +kernel) c1793trl_closed c1793trr_closed
theorem c1793t_closed : every (GhostNGram.checkLocal c1793M c1793S 1) c1793t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16190) c1793tl c1793tr (by decide +kernel) c1793tl_closed c1793tr_closed
noncomputable def c1793 : VerifiedNonhalting4 := ⟨c1793M,
  GhostNGram.check_neverHalts c1793M c1793S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1793t_closed)⟩
noncomputable def c1794M : Machine 4 := unpackMachine4 11119361577
noncomputable def c1794tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3e00fbc3e0cf80c100c0cfcf3f3c32
noncomputable def c1794tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccf33cfcf3333cc330ff8ffefffbc33
noncomputable def c1794t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16190) c1794tl c1794tr
noncomputable def c1794S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1794t⟩
theorem c1794tl_closed : every (GhostNGram.checkLocal c1794M c1794S 1) c1794tl.values = true := by
  decide +kernel
theorem c1794tr_closed : every (GhostNGram.checkLocal c1794M c1794S 1) c1794tr.values = true := by
  decide +kernel
theorem c1794t_closed : every (GhostNGram.checkLocal c1794M c1794S 1) c1794t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16190) c1794tl c1794tr (by decide +kernel) c1794tl_closed c1794tr_closed
noncomputable def c1794 : VerifiedNonhalting4 := ⟨c1794M,
  GhostNGram.check_neverHalts c1794M c1794S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1794t_closed)⟩
noncomputable def c1795M : Machine 4 := unpackMachine4 12399361577
noncomputable def c1795tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc32f0cbffc03043c133f3cfc00c03f003f0ffc
noncomputable def c1795tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3f833efcf80feffc803efccbcf20fcbc3e
noncomputable def c1795tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c1795tll c1795tlr
noncomputable def c1795trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fcff3333cfcf330cfc333ffbffe00ccf33
noncomputable def c1795trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3cccff33cfcf0c3cf0f003cc0ff03ff0f
noncomputable def c1795tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16371) c1795trl c1795trr
noncomputable def c1795t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1022) c1795tl c1795tr
noncomputable def c1795S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1795t⟩
theorem c1795tll_closed : every (GhostNGram.checkLocal c1795M c1795S 1) c1795tll.values = true := by
  decide +kernel
theorem c1795tlr_closed : every (GhostNGram.checkLocal c1795M c1795S 1) c1795tlr.values = true := by
  decide +kernel
theorem c1795tl_closed : every (GhostNGram.checkLocal c1795M c1795S 1) c1795tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c1795tll c1795tlr (by decide +kernel) c1795tll_closed c1795tlr_closed
theorem c1795trl_closed : every (GhostNGram.checkLocal c1795M c1795S 1) c1795trl.values = true := by
  decide +kernel
theorem c1795trr_closed : every (GhostNGram.checkLocal c1795M c1795S 1) c1795trr.values = true := by
  decide +kernel
theorem c1795tr_closed : every (GhostNGram.checkLocal c1795M c1795S 1) c1795tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16371) c1795trl c1795trr (by decide +kernel) c1795trl_closed c1795trr_closed
theorem c1795t_closed : every (GhostNGram.checkLocal c1795M c1795S 1) c1795t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1022) c1795tl c1795tr (by decide +kernel) c1795tl_closed c1795tr_closed
noncomputable def c1795 : VerifiedNonhalting4 := ⟨c1795M,
  GhostNGram.check_neverHalts c1795M c1795S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1795t_closed)⟩
noncomputable def c1796M : Machine 4 := unpackMachine4 17519361577
noncomputable def c1796t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33ffcff30ccffefffbc33f0fbc3200fbcfc00c0cfc03043fe
noncomputable def c1796S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1796t⟩
theorem c1796t_closed : every (GhostNGram.checkLocal c1796M c1796S 1) c1796t.values = true := by
  decide +kernel
noncomputable def c1796 : VerifiedNonhalting4 := ⟨c1796M,
  GhostNGram.check_neverHalts c1796M c1796S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1796t_closed)⟩
noncomputable def c1797M : Machine 4 := unpackMachine4 18799361577
noncomputable def c1797t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33ffcfff0cfffe30cfc3f0ffbc3200fbcfc00c0cfc0304ffe
noncomputable def c1797S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1797t⟩
theorem c1797t_closed : every (GhostNGram.checkLocal c1797M c1797S 1) c1797t.values = true := by
  decide +kernel
noncomputable def c1797 : VerifiedNonhalting4 := ⟨c1797M,
  GhostNGram.check_neverHalts c1797M c1797S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1797t_closed)⟩
noncomputable def c1798M : Machine 4 := unpackMachine4 21359361577
noncomputable def c1798t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ffcc3f33fc3fe00f80fe30cfc3203043c133f00300fc00fc0ff03f2
noncomputable def c1798S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1798t⟩
theorem c1798t_closed : every (GhostNGram.checkLocal c1798M c1798S 1) c1798t.values = true := by
  decide +kernel
noncomputable def c1798 : VerifiedNonhalting4 := ⟨c1798M,
  GhostNGram.check_neverHalts c1798M c1798S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1798t_closed)⟩
noncomputable def c1799M : Machine 4 := unpackMachine4 23919361577
noncomputable def c1799t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33fc3fe30cfc3200c0cfc030403e
noncomputable def c1799S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1799t⟩
theorem c1799t_closed : every (GhostNGram.checkLocal c1799M c1799S 1) c1799t.values = true := by
  decide +kernel
noncomputable def c1799 : VerifiedNonhalting4 := ⟨c1799M,
  GhostNGram.check_neverHalts c1799M c1799S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1799t_closed)⟩
noncomputable def c1800M : Machine 4 := unpackMachine4 25199361577
noncomputable def c1800t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfffc3ff3ffccff0fcfc3ff3fcffe33f83fef0c803033f00c100f8c33
noncomputable def c1800S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1800t⟩
theorem c1800t_closed : every (GhostNGram.checkLocal c1800M c1800S 1) c1800t.values = true := by
  decide +kernel
noncomputable def c1800 : VerifiedNonhalting4 := ⟨c1800M,
  GhostNGram.check_neverHalts c1800M c1800S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1800t_closed)⟩
noncomputable def c1801M : Machine 4 := unpackMachine4 8559361597
noncomputable def c1801tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ff3f3c33f3cfcf0f033c00c033030f0f3c
noncomputable def c1801tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33e00f8c3ef0fbcf20307c32fccbff2
noncomputable def c1801tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c1801tll c1801tlr
noncomputable def c1801trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3cff3303cccf330cfc33fcfbcfefff8f33
noncomputable def c1801trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcff33c3cf3f3c0cfffcfc0ffc3cccf
noncomputable def c1801tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4083) c1801trl c1801trr
noncomputable def c1801t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3902) c1801tl c1801tr
noncomputable def c1801S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1801t⟩
theorem c1801tll_closed : every (GhostNGram.checkLocal c1801M c1801S 1) c1801tll.values = true := by
  decide +kernel
theorem c1801tlr_closed : every (GhostNGram.checkLocal c1801M c1801S 1) c1801tlr.values = true := by
  decide +kernel
theorem c1801tl_closed : every (GhostNGram.checkLocal c1801M c1801S 1) c1801tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c1801tll c1801tlr (by decide +kernel) c1801tll_closed c1801tlr_closed
theorem c1801trl_closed : every (GhostNGram.checkLocal c1801M c1801S 1) c1801trl.values = true := by
  decide +kernel
theorem c1801trr_closed : every (GhostNGram.checkLocal c1801M c1801S 1) c1801trr.values = true := by
  decide +kernel
theorem c1801tr_closed : every (GhostNGram.checkLocal c1801M c1801S 1) c1801tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4083) c1801trl c1801trr (by decide +kernel) c1801trl_closed c1801trr_closed
theorem c1801t_closed : every (GhostNGram.checkLocal c1801M c1801S 1) c1801t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3902) c1801tl c1801tr (by decide +kernel) c1801tl_closed c1801tr_closed
noncomputable def c1801 : VerifiedNonhalting4 := ⟨c1801M,
  GhostNGram.check_neverHalts c1801M c1801S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1801t_closed)⟩
noncomputable def c1802M : Machine 4 := unpackMachine4 11119361597
noncomputable def c1802tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc80c10f07c32f3f0ffc00c00f033f3ffc
noncomputable def c1802tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfe0cf8f3efcf8c3ef3cbff200fbc3e
noncomputable def c1802tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c1802tll c1802tlr
noncomputable def c1802trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff3fccccf3f3cfc330ffbffe30ccf33
noncomputable def c1802trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcff33c3cf3f3ff0f303fc0f3c3cccf
noncomputable def c1802tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16371) c1802trl c1802trr
noncomputable def c1802t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15614) c1802tl c1802tr
noncomputable def c1802S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1802t⟩
theorem c1802tll_closed : every (GhostNGram.checkLocal c1802M c1802S 1) c1802tll.values = true := by
  decide +kernel
theorem c1802tlr_closed : every (GhostNGram.checkLocal c1802M c1802S 1) c1802tlr.values = true := by
  decide +kernel
theorem c1802tl_closed : every (GhostNGram.checkLocal c1802M c1802S 1) c1802tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c1802tll c1802tlr (by decide +kernel) c1802tll_closed c1802tlr_closed
theorem c1802trl_closed : every (GhostNGram.checkLocal c1802M c1802S 1) c1802trl.values = true := by
  decide +kernel
theorem c1802trr_closed : every (GhostNGram.checkLocal c1802M c1802S 1) c1802trr.values = true := by
  decide +kernel
theorem c1802tr_closed : every (GhostNGram.checkLocal c1802M c1802S 1) c1802tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16371) c1802trl c1802trr (by decide +kernel) c1802trl_closed c1802trr_closed
theorem c1802t_closed : every (GhostNGram.checkLocal c1802M c1802S 1) c1802t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15614) c1802tl c1802tr (by decide +kernel) c1802tl_closed c1802tr_closed
noncomputable def c1802 : VerifiedNonhalting4 := ⟨c1802M,
  GhostNGram.check_neverHalts c1802M c1802S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1802t_closed)⟩
noncomputable def c1803M : Machine 4 := unpackMachine4 14959361597
noncomputable def c1803t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3ff00f8c33030403033f3c32
noncomputable def c1803S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1803t⟩
theorem c1803t_closed : every (GhostNGram.checkLocal c1803M c1803S 1) c1803t.values = true := by
  decide +kernel
noncomputable def c1803 : VerifiedNonhalting4 := ⟨c1803M,
  GhostNGram.check_neverHalts c1803M c1803S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1803t_closed)⟩
noncomputable def c1804M : Machine 4 := unpackMachine4 21359361597
noncomputable def c1804tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3e03f80c10f07c3233f03fc00c03f003f0ffc
noncomputable def c1804tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffccfff3fc3ff0fccc3f0ff8ffe30cfc3f
noncomputable def c1804t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c1804tl c1804tr
noncomputable def c1804S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1804t⟩
theorem c1804tl_closed : every (GhostNGram.checkLocal c1804M c1804S 1) c1804tl.values = true := by
  decide +kernel
theorem c1804tr_closed : every (GhostNGram.checkLocal c1804M c1804S 1) c1804tr.values = true := by
  decide +kernel
theorem c1804t_closed : every (GhostNGram.checkLocal c1804M c1804S 1) c1804t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c1804tl c1804tr (by decide +kernel) c1804tl_closed c1804tr_closed
noncomputable def c1804 : VerifiedNonhalting4 := ⟨c1804M,
  GhostNGram.check_neverHalts c1804M c1804S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1804t_closed)⟩
noncomputable def c1805M : Machine 4 := unpackMachine4 23919361597
noncomputable def c1805t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfff33fc3ff30cc0fe0ff8c3f0fc83c1f0c8cfc00c03f0030403e
noncomputable def c1805S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1805t⟩
theorem c1805t_closed : every (GhostNGram.checkLocal c1805M c1805S 1) c1805t.values = true := by
  decide +kernel
noncomputable def c1805 : VerifiedNonhalting4 := ⟨c1805M,
  GhostNGram.check_neverHalts c1805M c1805S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1805t_closed)⟩
noncomputable def c1806M : Machine 4 := unpackMachine4 879569257
noncomputable def c1806t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc33f0c803e03040300c30ccd
noncomputable def c1806S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1806t⟩
theorem c1806t_closed : every (GhostNGram.checkLocal c1806M c1806S 1) c1806t.values = true := by
  decide +kernel
noncomputable def c1806 : VerifiedNonhalting4 := ⟨c1806M,
  GhostNGram.check_neverHalts c1806M c1806S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1806t_closed)⟩
noncomputable def c1807M : Machine 4 := unpackMachine4 879569297
noncomputable def c1807t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3cfc3303ccc3ef0c803e30ccccd03070c13c300300c3330cfc33ccd
noncomputable def c1807S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1807t⟩
theorem c1807t_closed : every (GhostNGram.checkLocal c1807M c1807S 1) c1807t.values = true := by
  decide +kernel
noncomputable def c1807 : VerifiedNonhalting4 := ⟨c1807M,
  GhostNGram.check_neverHalts c1807M c1807S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1807t_closed)⟩
noncomputable def c1808M : Machine 4 := unpackMachine4 879569337
noncomputable def c1808tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf0323f0c83ccd0cf343fcd03c3000c1000c00c3000c3030cd
noncomputable def c1808tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33330fccc0c3e0c0cc3c333cfc8fff23fcc8f0f23f3c8003e
noncomputable def c1808t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62258) c1808tl c1808tr
noncomputable def c1808S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c1808t⟩
theorem c1808tl_closed : every (GhostNGram.checkLocal c1808M c1808S 2) c1808tl.values = true := by
  decide +kernel
theorem c1808tr_closed : every (GhostNGram.checkLocal c1808M c1808S 2) c1808tr.values = true := by
  decide +kernel
theorem c1808t_closed : every (GhostNGram.checkLocal c1808M c1808S 2) c1808t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62258) c1808tl c1808tr (by decide +kernel) c1808tl_closed c1808tr_closed
noncomputable def c1808 : VerifiedNonhalting4 := ⟨c1808M,
  GhostNGram.check_neverHalts c1808M c1808S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1808t_closed)⟩
noncomputable def c1809M : Machine 4 := unpackMachine4 879569357
noncomputable def c1809tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x1d6a5a931d38d9b6a4c8ce366da93233880f6a4c0000000060000200f6a2c74e203da93000759b6a4c
noncomputable def c1809tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x14b35ce40001ecd7390000db35ce40458007b258ce36a5a930000000320100007b51c467198007b25
noncomputable def c1809tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2008126417484) c1809tlll c1809tllr
noncomputable def c1809tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x3a67b52d140e9d2cdb459c674b36d140e9b6cdb4500014b51ce40e99ecdb459c667b36d16719b6cdb45
noncomputable def c1809tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x74e2000267a33480003820008000163a719d2d4b4503a6db52d16719b6d4b4503a74b52d148b48000382
noncomputable def c1809tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2686937025349) c1809tlrl c1809tlrr
noncomputable def c1809tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 57493305) c1809tll c1809tlr
noncomputable def c1809trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x74e36a5a6da338d9b69b6001d6a5a6d800759b69b6001c03da6d9d3880f69b68ce203da6d9d38d9b69b6
noncomputable def c1809trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x74e36a59b4a338d9b66d2001d6a59b4800759b66d2001c03d9b49d3880f66d28ce203d9b49d38d9b66d2
noncomputable def c1809trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2420443277750) c1809trll c1809trlr
noncomputable def c1809trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x9c674b5236e719b6d48db03a74b5236e7199ed48db9c674b3636c0e99ed48db03a6db5236e719b6cd8db9c667b3636c0e9b6cd8db9c66001e36c04580004839c66000120c0e980078db03a67b3636c0e9d2cd8db
noncomputable def c1809tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2420443277010) c1809trl c1809trr
noncomputable def c1809t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2420348291486) c1809tl c1809tr
noncomputable def c1809S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x16a5acdb00f6a5a8db50f6a52cd6d9a7b340038000), (unpackWindows 8 3 5 0x9c66074e338ba71001c022c0020000), c1809t⟩
theorem c1809tlll_closed : every (GhostNGram.checkLocal c1809M c1809S 2) c1809tlll.values = true := by
  decide +kernel
theorem c1809tllr_closed : every (GhostNGram.checkLocal c1809M c1809S 2) c1809tllr.values = true := by
  decide +kernel
theorem c1809tll_closed : every (GhostNGram.checkLocal c1809M c1809S 2) c1809tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2008126417484) c1809tlll c1809tllr (by decide +kernel) c1809tlll_closed c1809tllr_closed
theorem c1809tlrl_closed : every (GhostNGram.checkLocal c1809M c1809S 2) c1809tlrl.values = true := by
  decide +kernel
theorem c1809tlrr_closed : every (GhostNGram.checkLocal c1809M c1809S 2) c1809tlrr.values = true := by
  decide +kernel
theorem c1809tlr_closed : every (GhostNGram.checkLocal c1809M c1809S 2) c1809tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2686937025349) c1809tlrl c1809tlrr (by decide +kernel) c1809tlrl_closed c1809tlrr_closed
theorem c1809tl_closed : every (GhostNGram.checkLocal c1809M c1809S 2) c1809tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 57493305) c1809tll c1809tlr (by decide +kernel) c1809tll_closed c1809tlr_closed
theorem c1809trll_closed : every (GhostNGram.checkLocal c1809M c1809S 2) c1809trll.values = true := by
  decide +kernel
theorem c1809trlr_closed : every (GhostNGram.checkLocal c1809M c1809S 2) c1809trlr.values = true := by
  decide +kernel
theorem c1809trl_closed : every (GhostNGram.checkLocal c1809M c1809S 2) c1809trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2420443277750) c1809trll c1809trlr (by decide +kernel) c1809trll_closed c1809trlr_closed
theorem c1809trr_closed : every (GhostNGram.checkLocal c1809M c1809S 2) c1809trr.values = true := by
  decide +kernel
theorem c1809tr_closed : every (GhostNGram.checkLocal c1809M c1809S 2) c1809tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2420443277010) c1809trl c1809trr (by decide +kernel) c1809trl_closed c1809trr_closed
theorem c1809t_closed : every (GhostNGram.checkLocal c1809M c1809S 2) c1809t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2420348291486) c1809tl c1809tr (by decide +kernel) c1809tl_closed c1809tr_closed
noncomputable def c1809 : VerifiedNonhalting4 := ⟨c1809M,
  GhostNGram.check_neverHalts c1809M c1809S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1809t_closed)⟩
noncomputable def c1810M : Machine 4 := unpackMachine4 879569377
noncomputable def c1810tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc323f0c833cd0ff34f0320030430cd000c0030c03c303ccd
noncomputable def c1810tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33330fccc0c3e0c0cc3c333cfc8fff23fcc8f0f23f3c8003e
noncomputable def c1810t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62258) c1810tl c1810tr
noncomputable def c1810S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c1810t⟩
theorem c1810tl_closed : every (GhostNGram.checkLocal c1810M c1810S 2) c1810tl.values = true := by
  decide +kernel
theorem c1810tr_closed : every (GhostNGram.checkLocal c1810M c1810S 2) c1810tr.values = true := by
  decide +kernel
theorem c1810t_closed : every (GhostNGram.checkLocal c1810M c1810S 2) c1810t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62258) c1810tl c1810tr (by decide +kernel) c1810tl_closed c1810tr_closed
noncomputable def c1810 : VerifiedNonhalting4 := ⟨c1810M,
  GhostNGram.check_neverHalts c1810M c1810S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1810t_closed)⟩
noncomputable def c1811M : Machine 4 := unpackMachine4 879569457
noncomputable def c1811t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x303e30ccccdf0c803e03070c100c033cccf0cc1
noncomputable def c1811S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1811t⟩
theorem c1811t_closed : every (GhostNGram.checkLocal c1811M c1811S 1) c1811t.values = true := by
  decide +kernel
noncomputable def c1811 : VerifiedNonhalting4 := ⟨c1811M,
  GhostNGram.check_neverHalts c1811M c1811S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1811t_closed)⟩
noncomputable def c1812M : Machine 4 := unpackMachine4 879569497
noncomputable def c1812t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33cfcf330cc03ef0fbc33f3340c13334f3c00c033cfcf3c32
noncomputable def c1812S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1812t⟩
theorem c1812t_closed : every (GhostNGram.checkLocal c1812M c1812S 1) c1812t.values = true := by
  decide +kernel
noncomputable def c1812 : VerifiedNonhalting4 := ⟨c1812M,
  GhostNGram.check_neverHalts c1812M c1812S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1812t_closed)⟩
noncomputable def c1813M : Machine 4 := unpackMachine4 879569557
noncomputable def c1813tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf334fccdfc33430cd3c3340ccd00304f33cfccf0033c000c003300ccf00cc1
noncomputable def c1813tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf3cffcf30c3cc3033fc0cff0f33ccfbf03e00cf8003e3c0cbf0323c0fbf33e
noncomputable def c1813t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261325) c1813tl c1813tr
noncomputable def c1813S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xfcf0c0), c1813t⟩
theorem c1813tl_closed : every (GhostNGram.checkLocal c1813M c1813S 2) c1813tl.values = true := by
  decide +kernel
theorem c1813tr_closed : every (GhostNGram.checkLocal c1813M c1813S 2) c1813tr.values = true := by
  decide +kernel
theorem c1813t_closed : every (GhostNGram.checkLocal c1813M c1813S 2) c1813t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261325) c1813tl c1813tr (by decide +kernel) c1813tl_closed c1813tr_closed
noncomputable def c1813 : VerifiedNonhalting4 := ⟨c1813M,
  GhostNGram.check_neverHalts c1813M c1813S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1813t_closed)⟩
noncomputable def c1814M : Machine 4 := unpackMachine4 879577217
noncomputable def c1814tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xfb3d8c400200f6a2d00007b3d8c40458007b2500000000600000000320100007b518467198007b25
noncomputable def c1814tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x9c674b3ed16719becfb4503274b3ed167199ecfb450000fb518c400052d463103267b3ed140c9becfb45
noncomputable def c1814tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 86832689) c1814tlll c1814tllr
noncomputable def c1814tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x1967da93593880f6a4d8ce203da9340c9d2d4b459c667b52d140c9bed4b459c66fb52d16719d2d4b45
noncomputable def c1814tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x64e2000267a33480003820008000163a338da96a4d8ce367da9340065a96a4d64e36a5a9348b48000382
noncomputable def c1814tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1733247855181) c1814tlrl c1814tlrr
noncomputable def c1814tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 54122072901) c1814tll c1814tlr
noncomputable def c1814trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x64e36a5a6fa338d9f69be00196a5a6f800659f69be001803da6f993880f69be8ce203da6f9938d9f69be
noncomputable def c1814trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x64e36a59f4a338d9f67d200196a59f4800659f67d2001803d9f4993880f67d28ce203d9f49938d9f67d2
noncomputable def c1814trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2420443277758) c1814trll c1814trlr
noncomputable def c1814trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x9c674b5236e719bed48db03274b5236e7199ed48db9c674b3e36c0c99ed48db0326fb5236e719becf8db9c667b3e36c0c9becf8db9c66001e36c04580004839c66000120c0c980078db03267b3e36c0c9d2cf8db
noncomputable def c1814tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2420443277266) c1814trl c1814trr
noncomputable def c1814t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2420348291486) c1814tl c1814tr
noncomputable def c1814S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x16a5acfb00f6a5a8fb50f6a52cf7d9e7b3c0038000), (unpackWindows 8 3 5 0x9c66064e338b2710018022c0020000), c1814t⟩
theorem c1814tlll_closed : every (GhostNGram.checkLocal c1814M c1814S 2) c1814tlll.values = true := by
  decide +kernel
theorem c1814tllr_closed : every (GhostNGram.checkLocal c1814M c1814S 2) c1814tllr.values = true := by
  decide +kernel
theorem c1814tll_closed : every (GhostNGram.checkLocal c1814M c1814S 2) c1814tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 86832689) c1814tlll c1814tllr (by decide +kernel) c1814tlll_closed c1814tllr_closed
theorem c1814tlrl_closed : every (GhostNGram.checkLocal c1814M c1814S 2) c1814tlrl.values = true := by
  decide +kernel
theorem c1814tlrr_closed : every (GhostNGram.checkLocal c1814M c1814S 2) c1814tlrr.values = true := by
  decide +kernel
theorem c1814tlr_closed : every (GhostNGram.checkLocal c1814M c1814S 2) c1814tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1733247855181) c1814tlrl c1814tlrr (by decide +kernel) c1814tlrl_closed c1814tlrr_closed
theorem c1814tl_closed : every (GhostNGram.checkLocal c1814M c1814S 2) c1814tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 54122072901) c1814tll c1814tlr (by decide +kernel) c1814tll_closed c1814tlr_closed
theorem c1814trll_closed : every (GhostNGram.checkLocal c1814M c1814S 2) c1814trll.values = true := by
  decide +kernel
theorem c1814trlr_closed : every (GhostNGram.checkLocal c1814M c1814S 2) c1814trlr.values = true := by
  decide +kernel
theorem c1814trl_closed : every (GhostNGram.checkLocal c1814M c1814S 2) c1814trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2420443277758) c1814trll c1814trlr (by decide +kernel) c1814trll_closed c1814trlr_closed
theorem c1814trr_closed : every (GhostNGram.checkLocal c1814M c1814S 2) c1814trr.values = true := by
  decide +kernel
theorem c1814tr_closed : every (GhostNGram.checkLocal c1814M c1814S 2) c1814tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2420443277266) c1814trl c1814trr (by decide +kernel) c1814trl_closed c1814trr_closed
theorem c1814t_closed : every (GhostNGram.checkLocal c1814M c1814S 2) c1814t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2420348291486) c1814tl c1814tr (by decide +kernel) c1814tl_closed c1814tr_closed
noncomputable def c1814 : VerifiedNonhalting4 := ⟨c1814M,
  GhostNGram.check_neverHalts c1814M c1814S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1814t_closed)⟩
noncomputable def c1815M : Machine 4 := unpackMachine4 879585217
noncomputable def c1815t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33cfcf330ccf3efcfbc33f0fbc3200f8ccd00c00c1f33433e
noncomputable def c1815S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1815t⟩
theorem c1815t_closed : every (GhostNGram.checkLocal c1815M c1815S 1) c1815t.values = true := by
  decide +kernel
noncomputable def c1815 : VerifiedNonhalting4 := ⟨c1815M,
  GhostNGram.check_neverHalts c1815M c1815S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1815t_closed)⟩
noncomputable def c1816M : Machine 4 := unpackMachine4 2159593217
noncomputable def c1816tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf04cc10f040c100c303003c30c1
noncomputable def c1816tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc3cc0f0c3c0fef0c803ec0f8c33
noncomputable def c1816t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c1816tl c1816tr
noncomputable def c1816S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1816t⟩
theorem c1816tl_closed : every (GhostNGram.checkLocal c1816M c1816S 1) c1816tl.values = true := by
  decide +kernel
theorem c1816tr_closed : every (GhostNGram.checkLocal c1816M c1816S 1) c1816tr.values = true := by
  decide +kernel
theorem c1816t_closed : every (GhostNGram.checkLocal c1816M c1816S 1) c1816t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c1816tl c1816tr (by decide +kernel) c1816tl_closed c1816tr_closed
noncomputable def c1816 : VerifiedNonhalting4 := ⟨c1816M,
  GhostNGram.check_neverHalts c1816M c1816S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1816t_closed)⟩
noncomputable def c1817M : Machine 4 := unpackMachine4 8559593217
noncomputable def c1817tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf3323fcc83fcd3c0c8fc320c3343ccd000c00c300030433cd
noncomputable def c1817tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30f03c3c3c330cccc3f33000f80c3e3f3c8f3f23ffc83033
noncomputable def c1817t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61682) c1817tl c1817tr
noncomputable def c1817S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c1817t⟩
theorem c1817tl_closed : every (GhostNGram.checkLocal c1817M c1817S 2) c1817tl.values = true := by
  decide +kernel
theorem c1817tr_closed : every (GhostNGram.checkLocal c1817M c1817S 2) c1817tr.values = true := by
  decide +kernel
theorem c1817t_closed : every (GhostNGram.checkLocal c1817M c1817S 2) c1817t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61682) c1817tl c1817tr (by decide +kernel) c1817tl_closed c1817tr_closed
noncomputable def c1817 : VerifiedNonhalting4 := ⟨c1817M,
  GhostNGram.check_neverHalts c1817M c1817S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1817t_closed)⟩
noncomputable def c1818M : Machine 4 := unpackMachine4 879649237
noncomputable def c1818t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3333f7c3200f83cc00c000c03300c1
noncomputable def c1818S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1818t⟩
theorem c1818t_closed : every (GhostNGram.checkLocal c1818M c1818S 1) c1818t.values = true := by
  decide +kernel
noncomputable def c1818 : VerifiedNonhalting4 := ⟨c1818M,
  GhostNGram.check_neverHalts c1818M c1818S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1818t_closed)⟩
noncomputable def c1819M : Machine 4 := unpackMachine4 879649437
noncomputable def c1819t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf8c33f3f40c133f7c323ff3cfc0ff3c3c00c3c3033f3ffc
noncomputable def c1819S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1819t⟩
theorem c1819t_closed : every (GhostNGram.checkLocal c1819M c1819S 1) c1819t.values = true := by
  decide +kernel
noncomputable def c1819 : VerifiedNonhalting4 := ⟨c1819M,
  GhostNGram.check_neverHalts c1819M c1819S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1819t_closed)⟩
noncomputable def c1820M : Machine 4 := unpackMachine4 879649457
noncomputable def c1820t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc33f0c803e03040300ff0cfd
noncomputable def c1820S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1820t⟩
theorem c1820t_closed : every (GhostNGram.checkLocal c1820M c1820S 1) c1820t.values = true := by
  decide +kernel
noncomputable def c1820 : VerifiedNonhalting4 := ⟨c1820M,
  GhostNGram.check_neverHalts c1820M c1820S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1820t_closed)⟩
noncomputable def c1821M : Machine 4 := unpackMachine4 8559681337
noncomputable def c1821t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0f00f8cfe30cc0c100c000c3033c32
noncomputable def c1821S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1821t⟩
theorem c1821t_closed : every (GhostNGram.checkLocal c1821M c1821S 1) c1821t.values = true := by
  decide +kernel
noncomputable def c1821 : VerifiedNonhalting4 := ⟨c1821M,
  GhostNGram.check_neverHalts c1821M c1821S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1821t_closed)⟩
noncomputable def c1822M : Machine 4 := unpackMachine4 8559681397
noncomputable def c1822t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0f33f8c33003fc3200c0c0c030403e
noncomputable def c1822S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1822t⟩
theorem c1822t_closed : every (GhostNGram.checkLocal c1822M c1822S 1) c1822t.values = true := by
  decide +kernel
noncomputable def c1822 : VerifiedNonhalting4 := ⟨c1822M,
  GhostNGram.check_neverHalts c1822M c1822S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1822t_closed)⟩
noncomputable def c1823M : Machine 4 := unpackMachine4 8559681537
noncomputable def c1823tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfc33f033c3cf3f3c00f0c3c00c00f00fc3c3c
noncomputable def c1823tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ef0fbf32f3cbff203043c10ff0ffcfff3c32
noncomputable def c1823tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15612) c1823tll c1823tlr
noncomputable def c1823trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf33fccfffe30cfc33f3f83fefcf80fe33f8ffe
noncomputable def c1823trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfcfff3ff0f333fccf303fc0ff3ccff3ffccf0f
noncomputable def c1823tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3315) c1823trl c1823trr
noncomputable def c1823t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 830) c1823tl c1823tr
noncomputable def c1823S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1823t⟩
theorem c1823tll_closed : every (GhostNGram.checkLocal c1823M c1823S 1) c1823tll.values = true := by
  decide +kernel
theorem c1823tlr_closed : every (GhostNGram.checkLocal c1823M c1823S 1) c1823tlr.values = true := by
  decide +kernel
theorem c1823tl_closed : every (GhostNGram.checkLocal c1823M c1823S 1) c1823tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15612) c1823tll c1823tlr (by decide +kernel) c1823tll_closed c1823tlr_closed
theorem c1823trl_closed : every (GhostNGram.checkLocal c1823M c1823S 1) c1823trl.values = true := by
  decide +kernel
theorem c1823trr_closed : every (GhostNGram.checkLocal c1823M c1823S 1) c1823trr.values = true := by
  decide +kernel
theorem c1823tr_closed : every (GhostNGram.checkLocal c1823M c1823S 1) c1823tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3315) c1823trl c1823trr (by decide +kernel) c1823trl_closed c1823trr_closed
theorem c1823t_closed : every (GhostNGram.checkLocal c1823M c1823S 1) c1823t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 830) c1823tl c1823tr (by decide +kernel) c1823tl_closed c1823tr_closed
noncomputable def c1823 : VerifiedNonhalting4 := ⟨c1823M,
  GhostNGram.check_neverHalts c1823M c1823S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1823t_closed)⟩
noncomputable def c1824M : Machine 4 := unpackMachine4 8559681597
noncomputable def c1824tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3cfbc3e0cf803efccbcf230f80c13cf3f3cf0f00300cc0c3c0cf3c32
noncomputable def c1824tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf33c0cf333fc0f33cfcf3fc3ff33f0ccf33fff8cfef3f8ffe30cc0f3
noncomputable def c1824t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16190) c1824tl c1824tr
noncomputable def c1824S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c1824t⟩
theorem c1824tl_closed : every (GhostNGram.checkLocal c1824M c1824S 1) c1824tl.values = true := by
  decide +kernel
theorem c1824tr_closed : every (GhostNGram.checkLocal c1824M c1824S 1) c1824tr.values = true := by
  decide +kernel
theorem c1824t_closed : every (GhostNGram.checkLocal c1824M c1824S 1) c1824t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16190) c1824tl c1824tr (by decide +kernel) c1824tl_closed c1824tr_closed
noncomputable def c1824 : VerifiedNonhalting4 := ⟨c1824M,
  GhostNGram.check_neverHalts c1824M c1824S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1824t_closed)⟩
noncomputable def c1825M : Machine 4 := unpackMachine4 14959737217
noncomputable def c1825tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x1ce738222ee000f1340458078a5d22d20000e0800062946110000000060177980001800000000c8040020f14a2d
noncomputable def c1825tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x22ee000267c0060f148d20116000120c0458007ba60001179ce08000522f3820008000163800062917b2
noncomputable def c1825t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 63861634) c1825tl c1825tr
noncomputable def c1825S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x781e298a46917c5e779ce739c0018000), (unpackWindows 4 3 5 0x22ee022c0020000), c1825t⟩
theorem c1825tl_closed : every (GhostNGram.checkLocal c1825M c1825S 2) c1825tl.values = true := by
  decide +kernel
theorem c1825tr_closed : every (GhostNGram.checkLocal c1825M c1825S 2) c1825tr.values = true := by
  decide +kernel
theorem c1825t_closed : every (GhostNGram.checkLocal c1825M c1825S 2) c1825t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 63861634) c1825tl c1825tr (by decide +kernel) c1825tl_closed c1825tr_closed
noncomputable def c1825 : VerifiedNonhalting4 := ⟨c1825M,
  GhostNGram.check_neverHalts c1825M c1825S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1825t_closed)⟩
noncomputable def c1826M : Machine 4 := unpackMachine4 14959745217
noncomputable def c1826tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33ef0c803ef0f8ccd00c3c300307ccd
noncomputable def c1826tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0fccf3f3ccc33fcf8cfef3fbc33
noncomputable def c1826t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3902) c1826tl c1826tr
noncomputable def c1826S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1826t⟩
theorem c1826tl_closed : every (GhostNGram.checkLocal c1826M c1826S 1) c1826tl.values = true := by
  decide +kernel
theorem c1826tr_closed : every (GhostNGram.checkLocal c1826M c1826S 1) c1826tr.values = true := by
  decide +kernel
theorem c1826t_closed : every (GhostNGram.checkLocal c1826M c1826S 1) c1826t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3902) c1826tl c1826tr (by decide +kernel) c1826tl_closed c1826tr_closed
noncomputable def c1826 : VerifiedNonhalting4 := ⟨c1826M,
  GhostNGram.check_neverHalts c1826M c1826S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1826t_closed)⟩
noncomputable def c1827M : Machine 4 := unpackMachine4 16239689217
noncomputable def c1827tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33cbcf2f037032f0cb0c13307c0100c30300307cc1
noncomputable def c1827tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfff3ffffe30cfc3f0ffb3fec0f8cfef3f8ffe
noncomputable def c1827t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c1827tl c1827tr
noncomputable def c1827S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1827t⟩
theorem c1827tl_closed : every (GhostNGram.checkLocal c1827M c1827S 1) c1827tl.values = true := by
  decide +kernel
theorem c1827tr_closed : every (GhostNGram.checkLocal c1827M c1827S 1) c1827tr.values = true := by
  decide +kernel
theorem c1827t_closed : every (GhostNGram.checkLocal c1827M c1827S 1) c1827t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c1827tl c1827tr (by decide +kernel) c1827tl_closed c1827tr_closed
noncomputable def c1827 : VerifiedNonhalting4 := ⟨c1827M,
  GhostNGram.check_neverHalts c1827M c1827S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1827t_closed)⟩
noncomputable def c1828M : Machine 4 := unpackMachine4 21359681337
noncomputable def c1828tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccc3c33f0c3333c0c00c000c303030c
noncomputable def c1828tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0fbff200fbf32ff300c1f0cbcf2
noncomputable def c1828tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4044) c1828tll c1828tlr
noncomputable def c1828trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cccc33f0ccffefcf8cfef3fbffe
noncomputable def c1828trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffff3ff3ffff333cfcf33fcfc3f
noncomputable def c1828tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16179) c1828trl c1828trr
noncomputable def c1828t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 830) c1828tl c1828tr
noncomputable def c1828S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1828t⟩
theorem c1828tll_closed : every (GhostNGram.checkLocal c1828M c1828S 1) c1828tll.values = true := by
  decide +kernel
theorem c1828tlr_closed : every (GhostNGram.checkLocal c1828M c1828S 1) c1828tlr.values = true := by
  decide +kernel
theorem c1828tl_closed : every (GhostNGram.checkLocal c1828M c1828S 1) c1828tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4044) c1828tll c1828tlr (by decide +kernel) c1828tll_closed c1828tlr_closed
theorem c1828trl_closed : every (GhostNGram.checkLocal c1828M c1828S 1) c1828trl.values = true := by
  decide +kernel
theorem c1828trr_closed : every (GhostNGram.checkLocal c1828M c1828S 1) c1828trr.values = true := by
  decide +kernel
theorem c1828tr_closed : every (GhostNGram.checkLocal c1828M c1828S 1) c1828tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16179) c1828trl c1828trr (by decide +kernel) c1828trl_closed c1828trr_closed
theorem c1828t_closed : every (GhostNGram.checkLocal c1828M c1828S 1) c1828t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 830) c1828tl c1828tr (by decide +kernel) c1828tl_closed c1828tr_closed
noncomputable def c1828 : VerifiedNonhalting4 := ⟨c1828M,
  GhostNGram.check_neverHalts c1828M c1828S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1828t_closed)⟩
noncomputable def c1829M : Machine 4 := unpackMachine4 21359681397
noncomputable def c1829tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c1f0c8fccff300c13333ccc00c00f003303cc
noncomputable def c1829tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f833efcf80feffc803e33cbcf23fcbc3e
noncomputable def c1829tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c1829tll c1829tlr
noncomputable def c1829trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3ccf33fccccf330cfc330ff8ffefff8333
noncomputable def c1829trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffccfff3fcfff0cfcf3fffccc3ff0fff3f
noncomputable def c1829tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4083) c1829trl c1829trr
noncomputable def c1829t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15614) c1829tl c1829tr
noncomputable def c1829S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1829t⟩
theorem c1829tll_closed : every (GhostNGram.checkLocal c1829M c1829S 1) c1829tll.values = true := by
  decide +kernel
theorem c1829tlr_closed : every (GhostNGram.checkLocal c1829M c1829S 1) c1829tlr.values = true := by
  decide +kernel
theorem c1829tl_closed : every (GhostNGram.checkLocal c1829M c1829S 1) c1829tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c1829tll c1829tlr (by decide +kernel) c1829tll_closed c1829tlr_closed
theorem c1829trl_closed : every (GhostNGram.checkLocal c1829M c1829S 1) c1829trl.values = true := by
  decide +kernel
theorem c1829trr_closed : every (GhostNGram.checkLocal c1829M c1829S 1) c1829trr.values = true := by
  decide +kernel
theorem c1829tr_closed : every (GhostNGram.checkLocal c1829M c1829S 1) c1829tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4083) c1829trl c1829trr (by decide +kernel) c1829trl_closed c1829trr_closed
theorem c1829t_closed : every (GhostNGram.checkLocal c1829M c1829S 1) c1829t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15614) c1829tl c1829tr (by decide +kernel) c1829tl_closed c1829tr_closed
noncomputable def c1829 : VerifiedNonhalting4 := ⟨c1829M,
  GhostNGram.check_neverHalts c1829M c1829S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1829t_closed)⟩
noncomputable def c1830M : Machine 4 := unpackMachine4 21359681537
noncomputable def c1830tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0c80c10f04cfc00c03f003f03fc
noncomputable def c1830tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fffc3f33fcc3303f8cfe0ff8c3f
noncomputable def c1830t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c1830tl c1830tr
noncomputable def c1830S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1830t⟩
theorem c1830tl_closed : every (GhostNGram.checkLocal c1830M c1830S 1) c1830tl.values = true := by
  decide +kernel
theorem c1830tr_closed : every (GhostNGram.checkLocal c1830M c1830S 1) c1830tr.values = true := by
  decide +kernel
theorem c1830t_closed : every (GhostNGram.checkLocal c1830M c1830S 1) c1830t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c1830tl c1830tr (by decide +kernel) c1830tl_closed c1830tr_closed
noncomputable def c1830 : VerifiedNonhalting4 := ⟨c1830M,
  GhostNGram.check_neverHalts c1830M c1830S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1830t_closed)⟩
noncomputable def c1831M : Machine 4 := unpackMachine4 21359681597
noncomputable def c1831tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3e03f80c10f07c3233f03fc00c03f003f0ffc
noncomputable def c1831tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffccfff3fc3ff0fccc3f0ff8ffe30cfc3f
noncomputable def c1831t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c1831tl c1831tr
noncomputable def c1831S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1831t⟩
theorem c1831tl_closed : every (GhostNGram.checkLocal c1831M c1831S 1) c1831tl.values = true := by
  decide +kernel
theorem c1831tr_closed : every (GhostNGram.checkLocal c1831M c1831S 1) c1831tr.values = true := by
  decide +kernel
theorem c1831t_closed : every (GhostNGram.checkLocal c1831M c1831S 1) c1831t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c1831tl c1831tr (by decide +kernel) c1831tl_closed c1831tr_closed
noncomputable def c1831 : VerifiedNonhalting4 := ⟨c1831M,
  GhostNGram.check_neverHalts c1831M c1831S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1831t_closed)⟩
noncomputable def c1832M : Machine 4 := unpackMachine4 3439969217
noncomputable def c1832tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xff40fc1300f4c0fd03fc03ff0000c030f00cfc000c1
noncomputable def c1832tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xff3c30330c33c33cf000f803fe03ff4cffd3c0c80ffe
noncomputable def c1832t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50173) c1832tl c1832tr
noncomputable def c1832S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 2 3 2 0xc0), c1832t⟩
theorem c1832tl_closed : every (GhostNGram.checkLocal c1832M c1832S 2) c1832tl.values = true := by
  decide +kernel
theorem c1832tr_closed : every (GhostNGram.checkLocal c1832M c1832S 2) c1832tr.values = true := by
  decide +kernel
theorem c1832t_closed : every (GhostNGram.checkLocal c1832M c1832S 2) c1832t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50173) c1832tl c1832tr (by decide +kernel) c1832tl_closed c1832tr_closed
noncomputable def c1832 : VerifiedNonhalting4 := ⟨c1832M,
  GhostNGram.check_neverHalts c1832M c1832S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1832t_closed)⟩
noncomputable def c1833M : Machine 4 := unpackMachine4 8559841237
noncomputable def c1833t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x303cccf00f80fe30cc0c10f0400c00c00f00c33c32
noncomputable def c1833S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1833t⟩
theorem c1833t_closed : every (GhostNGram.checkLocal c1833M c1833S 1) c1833t.values = true := by
  decide +kernel
noncomputable def c1833 : VerifiedNonhalting4 := ⟨c1833M,
  GhostNGram.check_neverHalts c1833M c1833S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1833t_closed)⟩
noncomputable def c1834M : Machine 4 := unpackMachine4 8559841257
noncomputable def c1834t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xccf00f8c3303040300c33c32
noncomputable def c1834S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1834t⟩
theorem c1834t_closed : every (GhostNGram.checkLocal c1834M c1834S 1) c1834t.values = true := by
  decide +kernel
noncomputable def c1834 : VerifiedNonhalting4 := ⟨c1834M,
  GhostNGram.check_neverHalts c1834M c1834S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1834t_closed)⟩
noncomputable def c1835M : Machine 4 := unpackMachine4 8559841277
noncomputable def c1835tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3c803ec0cbc3203c8f0cfc33c0c00c0c0c0c300c1
noncomputable def c1835tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333fccf3fcfff3f03ccf3f3ccc3333fbcfef0cc3f3
noncomputable def c1835t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c1835tl c1835tr
noncomputable def c1835S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1835t⟩
theorem c1835tl_closed : every (GhostNGram.checkLocal c1835M c1835S 1) c1835tl.values = true := by
  decide +kernel
theorem c1835tr_closed : every (GhostNGram.checkLocal c1835M c1835S 1) c1835tr.values = true := by
  decide +kernel
theorem c1835t_closed : every (GhostNGram.checkLocal c1835M c1835S 1) c1835t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c1835tl c1835tr (by decide +kernel) c1835tl_closed c1835tr_closed
noncomputable def c1835 : VerifiedNonhalting4 := ⟨c1835M,
  GhostNGram.check_neverHalts c1835M c1835S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1835t_closed)⟩
noncomputable def c1836M : Machine 4 := unpackMachine4 8559841297
noncomputable def c1836t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf33f0f3333fc3330f8c3303cfc3203070c13c300300c3330cfc3003e
noncomputable def c1836S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1836t⟩
theorem c1836t_closed : every (GhostNGram.checkLocal c1836M c1836S 1) c1836t.values = true := by
  decide +kernel
noncomputable def c1836 : VerifiedNonhalting4 := ⟨c1836M,
  GhostNGram.check_neverHalts c1836M c1836S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1836t_closed)⟩
noncomputable def c1837M : Machine 4 := unpackMachine4 8559841337
noncomputable def c1837tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcfbc3e0cfbff2fccbcf200f80c13c33f0cf0300300030c0c0c33c32
noncomputable def c1837tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fcff33cfcffc3fff3f03cccff3cff3333cfc33fff8c333cccff3
noncomputable def c1837t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15614) c1837tl c1837tr
noncomputable def c1837S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1837t⟩
theorem c1837tl_closed : every (GhostNGram.checkLocal c1837M c1837S 1) c1837tl.values = true := by
  decide +kernel
theorem c1837tr_closed : every (GhostNGram.checkLocal c1837M c1837S 1) c1837tr.values = true := by
  decide +kernel
theorem c1837t_closed : every (GhostNGram.checkLocal c1837M c1837S 1) c1837t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15614) c1837tl c1837tr (by decide +kernel) c1837tl_closed c1837tr_closed
noncomputable def c1837 : VerifiedNonhalting4 := ⟨c1837M,
  GhostNGram.check_neverHalts c1837M c1837S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1837t_closed)⟩
noncomputable def c1838M : Machine 4 := unpackMachine4 8559841377
noncomputable def c1838tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcbf0c030430c00c0c0cf030f0c
noncomputable def c1838tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cfbc3e0cf803efccbcf2ffc8c3e
noncomputable def c1838tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c1838tll c1838tlr
noncomputable def c1838trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33cff3303cfc33f3fbffe30ccf33
noncomputable def c1838trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3fccf3f3ff0f3fcfff3f03cccf
noncomputable def c1838tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15603) c1838trl c1838trr
noncomputable def c1838t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16190) c1838tl c1838tr
noncomputable def c1838S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1838t⟩
theorem c1838tll_closed : every (GhostNGram.checkLocal c1838M c1838S 1) c1838tll.values = true := by
  decide +kernel
theorem c1838tlr_closed : every (GhostNGram.checkLocal c1838M c1838S 1) c1838tlr.values = true := by
  decide +kernel
theorem c1838tl_closed : every (GhostNGram.checkLocal c1838M c1838S 1) c1838tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c1838tll c1838tlr (by decide +kernel) c1838tll_closed c1838tlr_closed
theorem c1838trl_closed : every (GhostNGram.checkLocal c1838M c1838S 1) c1838trl.values = true := by
  decide +kernel
theorem c1838trr_closed : every (GhostNGram.checkLocal c1838M c1838S 1) c1838trr.values = true := by
  decide +kernel
theorem c1838tr_closed : every (GhostNGram.checkLocal c1838M c1838S 1) c1838tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15603) c1838trl c1838trr (by decide +kernel) c1838trl_closed c1838trr_closed
theorem c1838t_closed : every (GhostNGram.checkLocal c1838M c1838S 1) c1838t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16190) c1838tl c1838tr (by decide +kernel) c1838tl_closed c1838tr_closed
noncomputable def c1838 : VerifiedNonhalting4 := ⟨c1838M,
  GhostNGram.check_neverHalts c1838M c1838S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1838t_closed)⟩
noncomputable def c1839M : Machine 4 := unpackMachine4 8559841397
noncomputable def c1839tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc10c30f0cfc30c0c00c03300033c0c
noncomputable def c1839tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3e00fbc3e0cfbcf2f0c8f32fccbff2
noncomputable def c1839tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c1839tll c1839tlr
noncomputable def c1839trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff3fccccf3f3cfc33fff803330ccf33
noncomputable def c1839trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcf333fccf3f3ff0f003cc0ff03c0cf
noncomputable def c1839tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16371) c1839trl c1839trr
noncomputable def c1839t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15614) c1839tl c1839tr
noncomputable def c1839S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1839t⟩
theorem c1839tll_closed : every (GhostNGram.checkLocal c1839M c1839S 1) c1839tll.values = true := by
  decide +kernel
theorem c1839tlr_closed : every (GhostNGram.checkLocal c1839M c1839S 1) c1839tlr.values = true := by
  decide +kernel
theorem c1839tl_closed : every (GhostNGram.checkLocal c1839M c1839S 1) c1839tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c1839tll c1839tlr (by decide +kernel) c1839tll_closed c1839tlr_closed
theorem c1839trl_closed : every (GhostNGram.checkLocal c1839M c1839S 1) c1839trl.values = true := by
  decide +kernel
theorem c1839trr_closed : every (GhostNGram.checkLocal c1839M c1839S 1) c1839trr.values = true := by
  decide +kernel
theorem c1839tr_closed : every (GhostNGram.checkLocal c1839M c1839S 1) c1839tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16371) c1839trl c1839trr (by decide +kernel) c1839trl_closed c1839trr_closed
theorem c1839t_closed : every (GhostNGram.checkLocal c1839M c1839S 1) c1839t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15614) c1839tl c1839tr (by decide +kernel) c1839tl_closed c1839tr_closed
noncomputable def c1839 : VerifiedNonhalting4 := ⟨c1839M,
  GhostNGram.check_neverHalts c1839M c1839S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1839t_closed)⟩
noncomputable def c1840M : Machine 4 := unpackMachine4 8559841457
noncomputable def c1840t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc33333fc3200fb03e03070c100c033cccf0cc1
noncomputable def c1840S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1840t⟩
theorem c1840t_closed : every (GhostNGram.checkLocal c1840M c1840S 1) c1840t.values = true := by
  decide +kernel
noncomputable def c1840 : VerifiedNonhalting4 := ⟨c1840M,
  GhostNGram.check_neverHalts c1840M c1840S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1840t_closed)⟩
noncomputable def c1841M : Machine 4 := unpackMachine4 8559841477
noncomputable def c1841tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x304f3cfcf3c3c00c033030f033c
noncomputable def c1841tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf803ef0f8ff2fcc8cf2f3cbff2
noncomputable def c1841tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c1841tll c1841tlr
noncomputable def c1841trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3cff3333cfc33f3fbffe30ccf33
noncomputable def c1841trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3c3cf3f3cccfffcfc0ffc3fccf
noncomputable def c1841tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4083) c1841trl c1841trr
noncomputable def c1841t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16190) c1841tl c1841tr
noncomputable def c1841S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1841t⟩
theorem c1841tll_closed : every (GhostNGram.checkLocal c1841M c1841S 1) c1841tll.values = true := by
  decide +kernel
theorem c1841tlr_closed : every (GhostNGram.checkLocal c1841M c1841S 1) c1841tlr.values = true := by
  decide +kernel
theorem c1841tl_closed : every (GhostNGram.checkLocal c1841M c1841S 1) c1841tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c1841tll c1841tlr (by decide +kernel) c1841tll_closed c1841tlr_closed
theorem c1841trl_closed : every (GhostNGram.checkLocal c1841M c1841S 1) c1841trl.values = true := by
  decide +kernel
theorem c1841trr_closed : every (GhostNGram.checkLocal c1841M c1841S 1) c1841trr.values = true := by
  decide +kernel
theorem c1841tr_closed : every (GhostNGram.checkLocal c1841M c1841S 1) c1841tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4083) c1841trl c1841trr (by decide +kernel) c1841trl_closed c1841trr_closed
theorem c1841t_closed : every (GhostNGram.checkLocal c1841M c1841S 1) c1841t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16190) c1841tl c1841tr (by decide +kernel) c1841tl_closed c1841tr_closed
noncomputable def c1841 : VerifiedNonhalting4 := ⟨c1841M,
  GhostNGram.check_neverHalts c1841M c1841S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1841t_closed)⟩
noncomputable def c1842M : Machine 4 := unpackMachine4 8559841497
noncomputable def c1842t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333fccf33ccc33f0cfcf300f80c1f0c8f3c00c033cfcf3c3e
noncomputable def c1842S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1842t⟩
theorem c1842t_closed : every (GhostNGram.checkLocal c1842M c1842S 1) c1842t.values = true := by
  decide +kernel
noncomputable def c1842 : VerifiedNonhalting4 := ⟨c1842M,
  GhostNGram.check_neverHalts c1842M c1842S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1842t_closed)⟩
noncomputable def c1843M : Machine 4 := unpackMachine4 8559841537
noncomputable def c1843tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfc33f033c3cf3f3c00f0c3c00c00f00fc3c3c
noncomputable def c1843tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfbf32f3cbff203043c10ff0ffcfff3c32
noncomputable def c1843tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15612) c1843tll c1843tlr
noncomputable def c1843trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f3333ccc33f0ccf33f3f83fe0cfbf3e03fbffe
noncomputable def c1843trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3cccff33cfcff03cf0f3fcfff3303ff0f
noncomputable def c1843tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15603) c1843trl c1843trr
noncomputable def c1843t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c1843tl c1843tr
noncomputable def c1843S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1843t⟩
theorem c1843tll_closed : every (GhostNGram.checkLocal c1843M c1843S 1) c1843tll.values = true := by
  decide +kernel
theorem c1843tlr_closed : every (GhostNGram.checkLocal c1843M c1843S 1) c1843tlr.values = true := by
  decide +kernel
theorem c1843tl_closed : every (GhostNGram.checkLocal c1843M c1843S 1) c1843tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15612) c1843tll c1843tlr (by decide +kernel) c1843tll_closed c1843tlr_closed
theorem c1843trl_closed : every (GhostNGram.checkLocal c1843M c1843S 1) c1843trl.values = true := by
  decide +kernel
theorem c1843trr_closed : every (GhostNGram.checkLocal c1843M c1843S 1) c1843trr.values = true := by
  decide +kernel
theorem c1843tr_closed : every (GhostNGram.checkLocal c1843M c1843S 1) c1843tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15603) c1843trl c1843trr (by decide +kernel) c1843trl_closed c1843trr_closed
theorem c1843t_closed : every (GhostNGram.checkLocal c1843M c1843S 1) c1843t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c1843tl c1843tr (by decide +kernel) c1843tl_closed c1843tr_closed
noncomputable def c1843 : VerifiedNonhalting4 := ⟨c1843M,
  GhostNGram.check_neverHalts c1843M c1843S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1843t_closed)⟩
noncomputable def c1844M : Machine 4 := unpackMachine4 8559841577
noncomputable def c1844tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c323cf3f3c0307c3c00c003c30f033c
noncomputable def c1844tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfe0cfbf3e03f803e03cbcf2ffcbc3e
noncomputable def c1844tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c1844tll c1844tlr
noncomputable def c1844trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3fccccf3f3cfc333ffbffe30ccf33
noncomputable def c1844trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcf333fccf3f3cf0fffccc0ff03ff0f
noncomputable def c1844tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4083) c1844trl c1844trr
noncomputable def c1844t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15614) c1844tl c1844tr
noncomputable def c1844S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1844t⟩
theorem c1844tll_closed : every (GhostNGram.checkLocal c1844M c1844S 1) c1844tll.values = true := by
  decide +kernel
theorem c1844tlr_closed : every (GhostNGram.checkLocal c1844M c1844S 1) c1844tlr.values = true := by
  decide +kernel
theorem c1844tl_closed : every (GhostNGram.checkLocal c1844M c1844S 1) c1844tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c1844tll c1844tlr (by decide +kernel) c1844tll_closed c1844tlr_closed
theorem c1844trl_closed : every (GhostNGram.checkLocal c1844M c1844S 1) c1844trl.values = true := by
  decide +kernel
theorem c1844trr_closed : every (GhostNGram.checkLocal c1844M c1844S 1) c1844trr.values = true := by
  decide +kernel
theorem c1844tr_closed : every (GhostNGram.checkLocal c1844M c1844S 1) c1844tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4083) c1844trl c1844trr (by decide +kernel) c1844trl_closed c1844trr_closed
theorem c1844t_closed : every (GhostNGram.checkLocal c1844M c1844S 1) c1844t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15614) c1844tl c1844tr (by decide +kernel) c1844tl_closed c1844tr_closed
noncomputable def c1844 : VerifiedNonhalting4 := ⟨c1844M,
  GhostNGram.check_neverHalts c1844M c1844S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1844t_closed)⟩
noncomputable def c1845M : Machine 4 := unpackMachine4 8559841597
noncomputable def c1845tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c323cf3f3c0307c3c00c033030f033c
noncomputable def c1845tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcf833e3cf8c3ef3cbff200fbc3e
noncomputable def c1845tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c1845tll c1845tlr
noncomputable def c1845trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3cc0f333ccf33fff8c33f0cff33
noncomputable def c1845trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3fccf3f3c0cfffcfc0ffc3cccf
noncomputable def c1845tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4083) c1845trl c1845trr
noncomputable def c1845t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15614) c1845tl c1845tr
noncomputable def c1845S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1845t⟩
theorem c1845tll_closed : every (GhostNGram.checkLocal c1845M c1845S 1) c1845tll.values = true := by
  decide +kernel
theorem c1845tlr_closed : every (GhostNGram.checkLocal c1845M c1845S 1) c1845tlr.values = true := by
  decide +kernel
theorem c1845tl_closed : every (GhostNGram.checkLocal c1845M c1845S 1) c1845tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c1845tll c1845tlr (by decide +kernel) c1845tll_closed c1845tlr_closed
theorem c1845trl_closed : every (GhostNGram.checkLocal c1845M c1845S 1) c1845trl.values = true := by
  decide +kernel
theorem c1845trr_closed : every (GhostNGram.checkLocal c1845M c1845S 1) c1845trr.values = true := by
  decide +kernel
theorem c1845tr_closed : every (GhostNGram.checkLocal c1845M c1845S 1) c1845tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4083) c1845trl c1845trr (by decide +kernel) c1845trl_closed c1845trr_closed
theorem c1845t_closed : every (GhostNGram.checkLocal c1845M c1845S 1) c1845t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15614) c1845tl c1845tr (by decide +kernel) c1845tl_closed c1845tr_closed
noncomputable def c1845 : VerifiedNonhalting4 := ⟨c1845M,
  GhostNGram.check_neverHalts c1845M c1845S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1845t_closed)⟩
noncomputable def c1846M : Machine 4 := unpackMachine4 9839889217
noncomputable def c1846tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf0f23f3c8fc323ccc8ff3200c340f0d000c00c3000304f032
noncomputable def c1846tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33cf0ff3c3f330c33c3ccf0c0cc3c333ffc8003e030f83333
noncomputable def c1846t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62450) c1846tl c1846tr
noncomputable def c1846S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c1846t⟩
theorem c1846tl_closed : every (GhostNGram.checkLocal c1846M c1846S 2) c1846tl.values = true := by
  decide +kernel
theorem c1846tr_closed : every (GhostNGram.checkLocal c1846M c1846S 2) c1846tr.values = true := by
  decide +kernel
theorem c1846t_closed : every (GhostNGram.checkLocal c1846M c1846S 2) c1846t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62450) c1846tl c1846tr (by decide +kernel) c1846tl_closed c1846tr_closed
noncomputable def c1846 : VerifiedNonhalting4 := ⟨c1846M,
  GhostNGram.check_neverHalts c1846M c1846S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1846t_closed)⟩
noncomputable def c1847M : Machine 4 := unpackMachine4 9839969217
noncomputable def c1847tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3cfc8f0f23f3c8f3323c0c8fc323fcc8033d000f40c3d003040030003c00cf000f040f3d
noncomputable def c1847tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xff3c3ccf0cf3c3f0f0f03c330f0c33c3f330f0cc3333033f8003e030f800fe0c0cc300f
noncomputable def c1847t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65522) c1847tl c1847tr
noncomputable def c1847S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c1847t⟩
theorem c1847tl_closed : every (GhostNGram.checkLocal c1847M c1847S 2) c1847tl.values = true := by
  decide +kernel
theorem c1847tr_closed : every (GhostNGram.checkLocal c1847M c1847S 2) c1847tr.values = true := by
  decide +kernel
theorem c1847t_closed : every (GhostNGram.checkLocal c1847M c1847S 2) c1847t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65522) c1847tl c1847tr (by decide +kernel) c1847tl_closed c1847tr_closed
noncomputable def c1847 : VerifiedNonhalting4 := ⟨c1847M,
  GhostNGram.check_neverHalts c1847M c1847S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1847t_closed)⟩
noncomputable def c1848M : Machine 4 := unpackMachine4 14959841337
noncomputable def c1848t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfff0c803e30cfc0c00c000c30300c1
noncomputable def c1848S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1848t⟩
theorem c1848t_closed : every (GhostNGram.checkLocal c1848M c1848S 1) c1848t.values = true := by
  decide +kernel
noncomputable def c1848 : VerifiedNonhalting4 := ⟨c1848M,
  GhostNGram.check_neverHalts c1848M c1848S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1848t_closed)⟩
noncomputable def c1849M : Machine 4 := unpackMachine4 14959841537
noncomputable def c1849tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfff033fc3cff00ffc0c3f0f0fc000c00ff03c0f003fc
noncomputable def c1849tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfffc30330c3fc33ff000f803fe003040fc13c0c80ffe
noncomputable def c1849t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65532) c1849tl c1849tr
noncomputable def c1849S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 2 3 2 0xc0), c1849t⟩
theorem c1849tl_closed : every (GhostNGram.checkLocal c1849M c1849S 2) c1849tl.values = true := by
  decide +kernel
theorem c1849tr_closed : every (GhostNGram.checkLocal c1849M c1849S 2) c1849tr.values = true := by
  decide +kernel
theorem c1849t_closed : every (GhostNGram.checkLocal c1849M c1849S 2) c1849t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65532) c1849tl c1849tr (by decide +kernel) c1849tl_closed c1849tr_closed
noncomputable def c1849 : VerifiedNonhalting4 := ⟨c1849M,
  GhostNGram.check_neverHalts c1849M c1849S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1849t_closed)⟩
noncomputable def c1850M : Machine 4 := unpackMachine4 21359841237
noncomputable def c1850t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfff0c803e30cc3cc00c000c03300c1
noncomputable def c1850S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1850t⟩
theorem c1850t_closed : every (GhostNGram.checkLocal c1850M c1850S 1) c1850t.values = true := by
  decide +kernel
noncomputable def c1850 : VerifiedNonhalting4 := ⟨c1850M,
  GhostNGram.check_neverHalts c1850M c1850S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1850t_closed)⟩
noncomputable def c1851M : Machine 4 := unpackMachine4 21359841277
noncomputable def c1851t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33fc0fe30ccc3f0307c3200c00cc0f3003e
noncomputable def c1851S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1851t⟩
theorem c1851t_closed : every (GhostNGram.checkLocal c1851M c1851S 1) c1851t.values = true := by
  decide +kernel
noncomputable def c1851 : VerifiedNonhalting4 := ⟨c1851M,
  GhostNGram.check_neverHalts c1851M c1851S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1851t_closed)⟩
noncomputable def c1852M : Machine 4 := unpackMachine4 21359841297
noncomputable def c1852tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3e03043c1f0c80cc00c00f00fc03cc
noncomputable def c1852tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffccff0ffcc3f0ff8c3300fc0ff
noncomputable def c1852t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c1852tl c1852tr
noncomputable def c1852S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1852t⟩
theorem c1852tl_closed : every (GhostNGram.checkLocal c1852M c1852S 1) c1852tl.values = true := by
  decide +kernel
theorem c1852tr_closed : every (GhostNGram.checkLocal c1852M c1852S 1) c1852tr.values = true := by
  decide +kernel
theorem c1852t_closed : every (GhostNGram.checkLocal c1852M c1852S 1) c1852t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c1852tl c1852tr (by decide +kernel) c1852tl_closed c1852tr_closed
noncomputable def c1852 : VerifiedNonhalting4 := ⟨c1852M,
  GhostNGram.check_neverHalts c1852M c1852S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1852t_closed)⟩
noncomputable def c1853M : Machine 4 := unpackMachine4 21359841337
noncomputable def c1853tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccc0c30f0cfc30c0c00c03300033c0c
noncomputable def c1853tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3efccbcf2ffc80c10f30fccff33c32
noncomputable def c1853tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15564) c1853tll c1853tlr
noncomputable def c1853trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf3f0ccf33fccfffe0cfbf3ef3f8c33
noncomputable def c1853trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffffcff3ffff3f3fcfff3f0fccff
noncomputable def c1853tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15603) c1853trl c1853trr
noncomputable def c1853t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c1853tl c1853tr
noncomputable def c1853S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1853t⟩
theorem c1853tll_closed : every (GhostNGram.checkLocal c1853M c1853S 1) c1853tll.values = true := by
  decide +kernel
theorem c1853tlr_closed : every (GhostNGram.checkLocal c1853M c1853S 1) c1853tlr.values = true := by
  decide +kernel
theorem c1853tl_closed : every (GhostNGram.checkLocal c1853M c1853S 1) c1853tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15564) c1853tll c1853tlr (by decide +kernel) c1853tll_closed c1853tlr_closed
theorem c1853trl_closed : every (GhostNGram.checkLocal c1853M c1853S 1) c1853trl.values = true := by
  decide +kernel
theorem c1853trr_closed : every (GhostNGram.checkLocal c1853M c1853S 1) c1853trr.values = true := by
  decide +kernel
theorem c1853tr_closed : every (GhostNGram.checkLocal c1853M c1853S 1) c1853tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15603) c1853trl c1853trr (by decide +kernel) c1853trl_closed c1853trr_closed
theorem c1853t_closed : every (GhostNGram.checkLocal c1853M c1853S 1) c1853t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c1853tl c1853tr (by decide +kernel) c1853tl_closed c1853tr_closed
noncomputable def c1853 : VerifiedNonhalting4 := ⟨c1853M,
  GhostNGram.check_neverHalts c1853M c1853S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1853t_closed)⟩
noncomputable def c1854M : Machine 4 := unpackMachine4 21359841377
noncomputable def c1854tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cbfcc03043cc00c0cccf330fcc
noncomputable def c1854tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cfbc3e0cf803efccbcf2ffc8c3e
noncomputable def c1854tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c1854tll c1854tlr
noncomputable def c1854trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33cff3303cfc33f3fbffe30ccf33
noncomputable def c1854trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffffcff3ffff3f3fcfff3f0fccff
noncomputable def c1854tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15603) c1854trl c1854trr
noncomputable def c1854t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16190) c1854tl c1854tr
noncomputable def c1854S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1854t⟩
theorem c1854tll_closed : every (GhostNGram.checkLocal c1854M c1854S 1) c1854tll.values = true := by
  decide +kernel
theorem c1854tlr_closed : every (GhostNGram.checkLocal c1854M c1854S 1) c1854tlr.values = true := by
  decide +kernel
theorem c1854tl_closed : every (GhostNGram.checkLocal c1854M c1854S 1) c1854tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c1854tll c1854tlr (by decide +kernel) c1854tll_closed c1854tlr_closed
theorem c1854trl_closed : every (GhostNGram.checkLocal c1854M c1854S 1) c1854trl.values = true := by
  decide +kernel
theorem c1854trr_closed : every (GhostNGram.checkLocal c1854M c1854S 1) c1854trr.values = true := by
  decide +kernel
theorem c1854tr_closed : every (GhostNGram.checkLocal c1854M c1854S 1) c1854tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15603) c1854trl c1854trr (by decide +kernel) c1854trl_closed c1854trr_closed
theorem c1854t_closed : every (GhostNGram.checkLocal c1854M c1854S 1) c1854t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16190) c1854tl c1854tr (by decide +kernel) c1854tl_closed c1854tr_closed
noncomputable def c1854 : VerifiedNonhalting4 := ⟨c1854M,
  GhostNGram.check_neverHalts c1854M c1854S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1854t_closed)⟩
noncomputable def c1855M : Machine 4 := unpackMachine4 21359841397
noncomputable def c1855tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff20f07c3233c83cc00c03f003300c1
noncomputable def c1855tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffccff0ffc33303f83fe30ccc3f
noncomputable def c1855t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c1855tl c1855tr
noncomputable def c1855S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1855t⟩
theorem c1855tl_closed : every (GhostNGram.checkLocal c1855M c1855S 1) c1855tl.values = true := by
  decide +kernel
theorem c1855tr_closed : every (GhostNGram.checkLocal c1855M c1855S 1) c1855tr.values = true := by
  decide +kernel
theorem c1855t_closed : every (GhostNGram.checkLocal c1855M c1855S 1) c1855t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c1855tl c1855tr (by decide +kernel) c1855tl_closed c1855tr_closed
noncomputable def c1855 : VerifiedNonhalting4 := ⟨c1855M,
  GhostNGram.check_neverHalts c1855M c1855S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1855t_closed)⟩
noncomputable def c1856M : Machine 4 := unpackMachine4 21359841477
noncomputable def c1856tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cbffc03043fc00c0cfcf3f0ffc
noncomputable def c1856tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ffc3f33fcc33f0f8cfef3fbc33
noncomputable def c1856t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c1856tl c1856tr
noncomputable def c1856S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1856t⟩
theorem c1856tl_closed : every (GhostNGram.checkLocal c1856M c1856S 1) c1856tl.values = true := by
  decide +kernel
theorem c1856tr_closed : every (GhostNGram.checkLocal c1856M c1856S 1) c1856tr.values = true := by
  decide +kernel
theorem c1856t_closed : every (GhostNGram.checkLocal c1856M c1856S 1) c1856t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c1856tl c1856tr (by decide +kernel) c1856tl_closed c1856tr_closed
noncomputable def c1856 : VerifiedNonhalting4 := ⟨c1856M,
  GhostNGram.check_neverHalts c1856M c1856S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1856t_closed)⟩
noncomputable def c1857M : Machine 4 := unpackMachine4 21359841497
noncomputable def c1857t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xcff00f8c3303040300ff3c32
noncomputable def c1857S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1857t⟩
theorem c1857t_closed : every (GhostNGram.checkLocal c1857M c1857S 1) c1857t.values = true := by
  decide +kernel
noncomputable def c1857 : VerifiedNonhalting4 := ⟨c1857M,
  GhostNGram.check_neverHalts c1857M c1857S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1857t_closed)⟩
noncomputable def c1858M : Machine 4 := unpackMachine4 21359841537
noncomputable def c1858t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33fcfff30cc0fe0ff8c3ff0c80c10f040fc00c03f00ff003e
noncomputable def c1858S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1858t⟩
theorem c1858t_closed : every (GhostNGram.checkLocal c1858M c1858S 1) c1858t.values = true := by
  decide +kernel
noncomputable def c1858 : VerifiedNonhalting4 := ⟨c1858M,
  GhostNGram.check_neverHalts c1858M c1858S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1858t_closed)⟩
noncomputable def c1859M : Machine 4 := unpackMachine4 21359841557
noncomputable def c1859t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcff3ffcc3303f83fe30fc3c1f0c83fc00c00fc030403e
noncomputable def c1859S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1859t⟩
theorem c1859t_closed : every (GhostNGram.checkLocal c1859M c1859S 1) c1859t.values = true := by
  decide +kernel
noncomputable def c1859 : VerifiedNonhalting4 := ⟨c1859M,
  GhostNGram.check_neverHalts c1859M c1859S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1859t_closed)⟩
noncomputable def c1860M : Machine 4 := unpackMachine4 21359841577
noncomputable def c1860tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfef0c83f200f8ffc00c0cfc0ff00c1
noncomputable def c1860tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffffcff3fffc3f3ff8c330fcccff
noncomputable def c1860t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1022) c1860tl c1860tr
noncomputable def c1860S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1860t⟩
theorem c1860tl_closed : every (GhostNGram.checkLocal c1860M c1860S 1) c1860tl.values = true := by
  decide +kernel
theorem c1860tr_closed : every (GhostNGram.checkLocal c1860M c1860S 1) c1860tr.values = true := by
  decide +kernel
theorem c1860t_closed : every (GhostNGram.checkLocal c1860M c1860S 1) c1860t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1022) c1860tl c1860tr (by decide +kernel) c1860tl_closed c1860tr_closed
noncomputable def c1860 : VerifiedNonhalting4 := ⟨c1860M,
  GhostNGram.check_neverHalts c1860M c1860S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1860t_closed)⟩
noncomputable def c1861M : Machine 4 := unpackMachine4 21359841597
noncomputable def c1861tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3e03f80c10f07c3233f03fc00c03f003f0ffc
noncomputable def c1861tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffccfff3fc3ff0fccc3f0ff8ffe30cfc3f
noncomputable def c1861t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c1861tl c1861tr
noncomputable def c1861S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1861t⟩
theorem c1861tl_closed : every (GhostNGram.checkLocal c1861M c1861S 1) c1861tl.values = true := by
  decide +kernel
theorem c1861tr_closed : every (GhostNGram.checkLocal c1861M c1861S 1) c1861tr.values = true := by
  decide +kernel
theorem c1861t_closed : every (GhostNGram.checkLocal c1861M c1861S 1) c1861t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c1861tl c1861tr (by decide +kernel) c1861tl_closed c1861tr_closed
noncomputable def c1861 : VerifiedNonhalting4 := ⟨c1861M,
  GhostNGram.check_neverHalts c1861M c1861S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1861t_closed)⟩
noncomputable def c1862M : Machine 4 := unpackMachine4 22639969217
noncomputable def c1862t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33fcfff30cc0fe0ff8c3ff0c80fd0ff40c100c03f00f0403e
noncomputable def c1862S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1862t⟩
theorem c1862t_closed : every (GhostNGram.checkLocal c1862M c1862S 1) c1862t.values = true := by
  decide +kernel
noncomputable def c1862 : VerifiedNonhalting4 := ⟨c1862M,
  GhostNGram.check_neverHalts c1862M c1862S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1862t_closed)⟩
noncomputable def c1863M : Machine 4 := unpackMachine4 2348833257
noncomputable def c1863tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf040c1c304cc1c3c00cc00c303003c30cc
noncomputable def c1863tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0fc3f803330cf03e3f0400d00f80fe
noncomputable def c1863t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13249) c1863tl c1863tr
noncomputable def c1863S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1863t⟩
theorem c1863tl_closed : every (GhostNGram.checkLocal c1863M c1863S 1) c1863tl.values = true := by
  decide +kernel
theorem c1863tr_closed : every (GhostNGram.checkLocal c1863M c1863S 1) c1863tr.values = true := by
  decide +kernel
theorem c1863t_closed : every (GhostNGram.checkLocal c1863M c1863S 1) c1863t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13249) c1863tl c1863tr (by decide +kernel) c1863tl_closed c1863tr_closed
noncomputable def c1863 : VerifiedNonhalting4 := ⟨c1863M,
  GhostNGram.check_neverHalts c1863M c1863S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1863t_closed)⟩
noncomputable def c1864M : Machine 4 := unpackMachine4 10028833257
noncomputable def c1864t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc33303c03e03f803303043c100c00f0033000d
noncomputable def c1864S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1864t⟩
theorem c1864t_closed : every (GhostNGram.checkLocal c1864M c1864S 1) c1864t.values = true := by
  decide +kernel
noncomputable def c1864 : VerifiedNonhalting4 := ⟨c1864M,
  GhostNGram.check_neverHalts c1864M c1864S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1864t_closed)⟩
noncomputable def c1865M : Machine 4 := unpackMachine4 11308833257
noncomputable def c1865t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc33303c03e03f803303043c100c00f0033000d
noncomputable def c1865S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1865t⟩
theorem c1865t_closed : every (GhostNGram.checkLocal c1865M c1865S 1) c1865t.values = true := by
  decide +kernel
noncomputable def c1865 : VerifiedNonhalting4 := ⟨c1865M,
  GhostNGram.check_neverHalts c1865M c1865S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1865t_closed)⟩
noncomputable def c1866M : Machine 4 := unpackMachine4 15148833257
noncomputable def c1866tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcf04fc103070c10f070f00333c3000c0c3003c30cc
noncomputable def c1866tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x303f30fc03330cc03f00f80fe03370cd33370fe
noncomputable def c1866t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13) c1866tl c1866tr
noncomputable def c1866S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1866t⟩
theorem c1866tl_closed : every (GhostNGram.checkLocal c1866M c1866S 1) c1866tl.values = true := by
  decide +kernel
theorem c1866tr_closed : every (GhostNGram.checkLocal c1866M c1866S 1) c1866tr.values = true := by
  decide +kernel
theorem c1866t_closed : every (GhostNGram.checkLocal c1866M c1866S 1) c1866t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13) c1866tl c1866tr (by decide +kernel) c1866tl_closed c1866tr_closed
noncomputable def c1866 : VerifiedNonhalting4 := ⟨c1866M,
  GhostNGram.check_neverHalts c1866M c1866S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1866t_closed)⟩
noncomputable def c1867M : Machine 4 := unpackMachine4 24108833257
noncomputable def c1867t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3330fc03e03f803303043c100c00f0033000d
noncomputable def c1867S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1867t⟩
theorem c1867t_closed : every (GhostNGram.checkLocal c1867M c1867S 1) c1867t.values = true := by
  decide +kernel
noncomputable def c1867 : VerifiedNonhalting4 := ⟨c1867M,
  GhostNGram.check_neverHalts c1867M c1867S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1867t_closed)⟩
noncomputable def c1868M : Machine 4 := unpackMachine4 1070617257
noncomputable def c1868tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c070010c0730103330cc00c0c303030001
noncomputable def c1868tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3303cb0f200fb0cdc30400d0334032
noncomputable def c1868t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c1868tl c1868tr
noncomputable def c1868S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1868t⟩
theorem c1868tl_closed : every (GhostNGram.checkLocal c1868M c1868S 1) c1868tl.values = true := by
  decide +kernel
theorem c1868tr_closed : every (GhostNGram.checkLocal c1868M c1868S 1) c1868tr.values = true := by
  decide +kernel
theorem c1868t_closed : every (GhostNGram.checkLocal c1868M c1868S 1) c1868t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c1868tl c1868tr (by decide +kernel) c1868tl_closed c1868tr_closed
noncomputable def c1868 : VerifiedNonhalting4 := ⟨c1868M,
  GhostNGram.check_neverHalts c1868M c1868S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1868t_closed)⟩
noncomputable def c1869M : Machine 4 := unpackMachine4 15148873257
noncomputable def c1869tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf04000d003303ff03ffc000c10cfc00cf00f3c000f0000c0f0300c3c0f3f0
noncomputable def c1869tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf3f0fcfc303f0c0cc0f3300cfc00fe033f83fcd00f340fcd000f80033
noncomputable def c1869t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12493) c1869tl c1869tr
noncomputable def c1869S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 2 3 2 0xc0), c1869t⟩
theorem c1869tl_closed : every (GhostNGram.checkLocal c1869M c1869S 2) c1869tl.values = true := by
  decide +kernel
theorem c1869tr_closed : every (GhostNGram.checkLocal c1869M c1869S 2) c1869tr.values = true := by
  decide +kernel
theorem c1869t_closed : every (GhostNGram.checkLocal c1869M c1869S 2) c1869t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12493) c1869tl c1869tr (by decide +kernel) c1869tl_closed c1869tr_closed
noncomputable def c1869 : VerifiedNonhalting4 := ⟨c1869M,
  GhostNGram.check_neverHalts c1869M c1869S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1869t_closed)⟩
noncomputable def c1870M : Machine 4 := unpackMachine4 1070329257
noncomputable def c1870tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x330cc30007300c0033030cc0c3c330f0000c03030cc0c0300c
noncomputable def c1870tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc0cf0002000f8c033303f403fd000f4c03d003f4c3fd
noncomputable def c1870t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 193) c1870tl c1870tr
noncomputable def c1870S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0xcc3300), c1870t⟩
theorem c1870tl_closed : every (GhostNGram.checkLocal c1870M c1870S 2) c1870tl.values = true := by
  decide +kernel
theorem c1870tr_closed : every (GhostNGram.checkLocal c1870M c1870S 2) c1870tr.values = true := by
  decide +kernel
theorem c1870t_closed : every (GhostNGram.checkLocal c1870M c1870S 2) c1870t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 193) c1870tl c1870tr (by decide +kernel) c1870tl_closed c1870tr_closed
noncomputable def c1870 : VerifiedNonhalting4 := ⟨c1870M,
  GhostNGram.check_neverHalts c1870M c1870S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1870t_closed)⟩
noncomputable def c1871M : Machine 4 := unpackMachine4 1071929257
noncomputable def c1871tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3000400cc0cf3333ccccfc0300c000c030300cfc3300c
noncomputable def c1871tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc0f3c00c8003e0c0cc0ffd000f400fd303f4cffd
noncomputable def c1871t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 193) c1871tl c1871tr
noncomputable def c1871S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xcc3300), c1871t⟩
theorem c1871tl_closed : every (GhostNGram.checkLocal c1871M c1871S 2) c1871tl.values = true := by
  decide +kernel
theorem c1871tr_closed : every (GhostNGram.checkLocal c1871M c1871S 2) c1871tr.values = true := by
  decide +kernel
theorem c1871t_closed : every (GhostNGram.checkLocal c1871M c1871S 2) c1871t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 193) c1871tl c1871tr (by decide +kernel) c1871tl_closed c1871tr_closed
noncomputable def c1871 : VerifiedNonhalting4 := ⟨c1871M,
  GhostNGram.check_neverHalts c1871M c1871S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1871t_closed)⟩
noncomputable def c1872M : Machine 4 := unpackMachine4 1070337257
noncomputable def c1872t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30cf00200f80c100c00cc300403d
noncomputable def c1872S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1872t⟩
theorem c1872t_closed : every (GhostNGram.checkLocal c1872M c1872S 1) c1872t.values = true := by
  decide +kernel
noncomputable def c1872 : VerifiedNonhalting4 := ⟨c1872M,
  GhostNGram.check_neverHalts c1872M c1872S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1872t_closed)⟩
noncomputable def c1873M : Machine 4 := unpackMachine4 1071457257
noncomputable def c1873tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf7c0103040cc00c0cf0f3c0c01
noncomputable def c1873tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30cf03200f8ffd33f7cfd0ff7ffd
noncomputable def c1873t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c1873tl c1873tr
noncomputable def c1873S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1873t⟩
theorem c1873tl_closed : every (GhostNGram.checkLocal c1873M c1873S 1) c1873tl.values = true := by
  decide +kernel
theorem c1873tr_closed : every (GhostNGram.checkLocal c1873M c1873S 1) c1873tr.values = true := by
  decide +kernel
theorem c1873t_closed : every (GhostNGram.checkLocal c1873M c1873S 1) c1873t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c1873tl c1873tr (by decide +kernel) c1873tl_closed c1873tr_closed
noncomputable def c1873 : VerifiedNonhalting4 := ⟨c1873M,
  GhostNGram.check_neverHalts c1873M c1873S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1873t_closed)⟩
noncomputable def c1874M : Machine 4 := unpackMachine4 1071937257
noncomputable def c1874tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x307fcc3007c010f333cc00c00ccc330fcc
noncomputable def c1874tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf300f8c3333cf0fd00f4c3d03f7032
noncomputable def c1874t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12481) c1874tl c1874tr
noncomputable def c1874S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1874t⟩
theorem c1874tl_closed : every (GhostNGram.checkLocal c1874M c1874S 1) c1874tl.values = true := by
  decide +kernel
theorem c1874tr_closed : every (GhostNGram.checkLocal c1874M c1874S 1) c1874tr.values = true := by
  decide +kernel
theorem c1874t_closed : every (GhostNGram.checkLocal c1874M c1874S 1) c1874t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12481) c1874tl c1874tr (by decide +kernel) c1874tl_closed c1874tr_closed
noncomputable def c1874 : VerifiedNonhalting4 := ⟨c1874M,
  GhostNGram.check_neverHalts c1874M c1874S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1874t_closed)⟩
noncomputable def c1875M : Machine 4 := unpackMachine4 2348929257
noncomputable def c1875tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcc1c3300c1c3070f000c303003c00cc
noncomputable def c1875tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0f03fb0fe30cc03ecf04fc100f703e
noncomputable def c1875t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c1875tl c1875tr
noncomputable def c1875S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1875t⟩
theorem c1875tl_closed : every (GhostNGram.checkLocal c1875M c1875S 1) c1875tl.values = true := by
  decide +kernel
theorem c1875tr_closed : every (GhostNGram.checkLocal c1875M c1875S 1) c1875tr.values = true := by
  decide +kernel
theorem c1875t_closed : every (GhostNGram.checkLocal c1875M c1875S 1) c1875t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c1875tl c1875tr (by decide +kernel) c1875tl_closed c1875tr_closed
noncomputable def c1875 : VerifiedNonhalting4 := ⟨c1875M,
  GhostNGram.check_neverHalts c1875M c1875S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1875t_closed)⟩
noncomputable def c1876M : Machine 4 := unpackMachine4 1069905257
noncomputable def c1876tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f403d0cf43cc00c033003300c1
noncomputable def c1876tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fccf3333cc33e03083c200f8c33
noncomputable def c1876t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c1876tl c1876tr
noncomputable def c1876S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c1876t⟩
theorem c1876tl_closed : every (GhostNGram.checkLocal c1876M c1876S 1) c1876tl.values = true := by
  decide +kernel
theorem c1876tr_closed : every (GhostNGram.checkLocal c1876M c1876S 1) c1876tr.values = true := by
  decide +kernel
theorem c1876t_closed : every (GhostNGram.checkLocal c1876M c1876S 1) c1876t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c1876tl c1876tr (by decide +kernel) c1876tl_closed c1876tr_closed
noncomputable def c1876 : VerifiedNonhalting4 := ⟨c1876M,
  GhostNGram.check_neverHalts c1876M c1876S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1876t_closed)⟩
noncomputable def c1877M : Machine 4 := unpackMachine4 1070705257
noncomputable def c1877tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3dc0f40c1f333001c3040ccc330c0c00c0c30f030ccc
noncomputable def c1877tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf8c33cfc8ff2ffc8cf2f3c80f2c3f4032c3c83f2
noncomputable def c1877t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c1877tl c1877tr
noncomputable def c1877S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1877t⟩
theorem c1877tl_closed : every (GhostNGram.checkLocal c1877M c1877S 1) c1877tl.values = true := by
  decide +kernel
theorem c1877tr_closed : every (GhostNGram.checkLocal c1877M c1877S 1) c1877tr.values = true := by
  decide +kernel
theorem c1877t_closed : every (GhostNGram.checkLocal c1877M c1877S 1) c1877t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c1877tl c1877tr (by decide +kernel) c1877tl_closed c1877tr_closed
noncomputable def c1877 : VerifiedNonhalting4 := ⟨c1877M,
  GhostNGram.check_neverHalts c1877M c1877S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1877t_closed)⟩
noncomputable def c1878M : Machine 4 := unpackMachine4 3628953257
noncomputable def c1878tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xff4c3fd003f4003d300f4c0fd0030403cc03f300ff0000c003f0003300fc1
noncomputable def c1878tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcf3c3fcf0ffcc33f303fcc30cf0c3cc3033003cc03fe33ff4003e03ff803f3
noncomputable def c1878t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4093) c1878tl c1878tr
noncomputable def c1878S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 2 3 2 0xc0), c1878t⟩
theorem c1878tl_closed : every (GhostNGram.checkLocal c1878M c1878S 2) c1878tl.values = true := by
  decide +kernel
theorem c1878tr_closed : every (GhostNGram.checkLocal c1878M c1878S 2) c1878tr.values = true := by
  decide +kernel
theorem c1878t_closed : every (GhostNGram.checkLocal c1878M c1878S 2) c1878t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4093) c1878tl c1878tr (by decide +kernel) c1878tl_closed c1878tr_closed
noncomputable def c1878 : VerifiedNonhalting4 := ⟨c1878M,
  GhostNGram.check_neverHalts c1878M c1878S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1878t_closed)⟩
noncomputable def c1879M : Machine 4 := unpackMachine4 8748953257
noncomputable def c1879t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3cc30cf000f803fe0c0cc00c103f04030c000c003f000330003d
noncomputable def c1879S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 1 3 2 0x0), c1879t⟩
theorem c1879t_closed : every (GhostNGram.checkLocal c1879M c1879S 2) c1879t.values = true := by
  decide +kernel
noncomputable def c1879 : VerifiedNonhalting4 := ⟨c1879M,
  GhostNGram.check_neverHalts c1879M c1879S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1879t_closed)⟩
noncomputable def c1880M : Machine 4 := unpackMachine4 16428953257
noncomputable def c1880t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3cc30ff000f803fe0c0cc0fc1000f400cc000c003f000304f03d
noncomputable def c1880S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 2 3 2 0xc0), c1880t⟩
theorem c1880t_closed : every (GhostNGram.checkLocal c1880M c1880S 2) c1880t.values = true := by
  decide +kernel
noncomputable def c1880 : VerifiedNonhalting4 := ⟨c1880M,
  GhostNGram.check_neverHalts c1880M c1880S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1880t_closed)⟩
noncomputable def c1881M : Machine 4 := unpackMachine4 17708953257
noncomputable def c1881tll : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 15 0x446d7da94957b5fa190444d7da9495735fa19119638665c65735fa19195ed7e86446500799300123adc445d90079930002d54b100000000c00000d54b10004007389176638665c
noncomputable def c1881tlr : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 14 0x11c363b6b4472d8edad666b63b615998d8ed85966363b61659ad8ed8545a8ed8df516803637d5e800d8df5998000d1d00054b1004438000d1d96600034757a23b637d
noncomputable def c1881tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 50177) c1881tll c1881tlr
noncomputable def c1881trl : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 14 0x11100d955c4463b65579530001c0c4240007036530001c0c01003553b5d9b635ed9764d8d7b64653635ed976400133600435544b8012d5512e4650004cd9196d8d7b6
noncomputable def c1881trr : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 14 0x657b63868e55ed8e1a3657363868d7663b5f9b4658ed7e6e55cd8e1a35d900d7e6d95e3b598f9578ed663d95c03598f111b63adac0123b557395700d663d194035f9b
noncomputable def c1881tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 18334935915) c1881trl c1881trr
noncomputable def c1881t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 268437774) c1881tl c1881tr
noncomputable def c1881S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 2 6 0x8edb63363b5535500d000), (unpackWindows 7 2 6 0x4655d9957657111004000), c1881t⟩
theorem c1881tll_closed : every (GhostNGram.checkLocal c1881M c1881S 1) c1881tll.values = true := by
  decide +kernel
theorem c1881tlr_closed : every (GhostNGram.checkLocal c1881M c1881S 1) c1881tlr.values = true := by
  decide +kernel
theorem c1881tl_closed : every (GhostNGram.checkLocal c1881M c1881S 1) c1881tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 50177) c1881tll c1881tlr (by decide +kernel) c1881tll_closed c1881tlr_closed
theorem c1881trl_closed : every (GhostNGram.checkLocal c1881M c1881S 1) c1881trl.values = true := by
  decide +kernel
theorem c1881trr_closed : every (GhostNGram.checkLocal c1881M c1881S 1) c1881trr.values = true := by
  decide +kernel
theorem c1881tr_closed : every (GhostNGram.checkLocal c1881M c1881S 1) c1881tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 18334935915) c1881trl c1881trr (by decide +kernel) c1881trl_closed c1881trr_closed
theorem c1881t_closed : every (GhostNGram.checkLocal c1881M c1881S 1) c1881t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 268437774) c1881tl c1881tr (by decide +kernel) c1881tl_closed c1881tr_closed
noncomputable def c1881 : VerifiedNonhalting4 := ⟨c1881M,
  GhostNGram.check_neverHalts c1881M c1881S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1881t_closed)⟩
noncomputable def c1882M : Machine 4 := unpackMachine4 3629441297
noncomputable def c1882tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0700103070c103330cc00c00f0c3c0001
noncomputable def c1882tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0f00ccc33003c0fe3f0400200fb0fe
noncomputable def c1882t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13249) c1882tl c1882tr
noncomputable def c1882S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1882t⟩
theorem c1882tl_closed : every (GhostNGram.checkLocal c1882M c1882S 1) c1882tl.values = true := by
  decide +kernel
theorem c1882tr_closed : every (GhostNGram.checkLocal c1882M c1882S 1) c1882tr.values = true := by
  decide +kernel
theorem c1882t_closed : every (GhostNGram.checkLocal c1882M c1882S 1) c1882t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13249) c1882tl c1882tr (by decide +kernel) c1882tl_closed c1882tr_closed
noncomputable def c1882 : VerifiedNonhalting4 := ⟨c1882M,
  GhostNGram.check_neverHalts c1882M c1882S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1882t_closed)⟩
noncomputable def c1883M : Machine 4 := unpackMachine4 3631361297
noncomputable def c1883tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30c1000700103040cc00c00f0c3c30cc
noncomputable def c1883tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0fc3f8c33003c03ecf04fc100c80fe
noncomputable def c1883t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c1883tl c1883tr
noncomputable def c1883S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1883t⟩
theorem c1883tl_closed : every (GhostNGram.checkLocal c1883M c1883S 1) c1883tl.values = true := by
  decide +kernel
theorem c1883tr_closed : every (GhostNGram.checkLocal c1883M c1883S 1) c1883tr.values = true := by
  decide +kernel
theorem c1883t_closed : every (GhostNGram.checkLocal c1883M c1883S 1) c1883t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c1883tl c1883tr (by decide +kernel) c1883tl_closed c1883tr_closed
noncomputable def c1883 : VerifiedNonhalting4 := ⟨c1883M,
  GhostNGram.check_neverHalts c1883M c1883S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1883t_closed)⟩
noncomputable def c1884M : Machine 4 := unpackMachine4 4909441297
noncomputable def c1884tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33c103070c10f040cc00c00f0c3c30cc
noncomputable def c1884tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0f00ccc33003c0fe000b00200fb0fe
noncomputable def c1884t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c1884tl c1884tr
noncomputable def c1884S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1884t⟩
theorem c1884tl_closed : every (GhostNGram.checkLocal c1884M c1884S 1) c1884tl.values = true := by
  decide +kernel
theorem c1884tr_closed : every (GhostNGram.checkLocal c1884M c1884S 1) c1884tr.values = true := by
  decide +kernel
theorem c1884t_closed : every (GhostNGram.checkLocal c1884M c1884S 1) c1884t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c1884tl c1884tr (by decide +kernel) c1884tl_closed c1884tr_closed
noncomputable def c1884 : VerifiedNonhalting4 := ⟨c1884M,
  GhostNGram.check_neverHalts c1884M c1884S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1884t_closed)⟩
noncomputable def c1885M : Machine 4 := unpackMachine4 4910241297
noncomputable def c1885t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf303c03300f80fe30cc3c100080cc00c00f00307002
noncomputable def c1885S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1885t⟩
theorem c1885t_closed : every (GhostNGram.checkLocal c1885M c1885S 1) c1885t.values = true := by
  decide +kernel
noncomputable def c1885 : VerifiedNonhalting4 := ⟨c1885M,
  GhostNGram.check_neverHalts c1885M c1885S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1885t_closed)⟩
noncomputable def c1886M : Machine 4 := unpackMachine4 4911841297
noncomputable def c1886tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xff073fc1c3f0700c103f04cfc13033000ccc033303f0000c003f030fc000c1
noncomputable def c1886tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x30cfcc33c000f003cf00f3c003cc3fe0c0cc03fe000f8c03ec0ffb3033
noncomputable def c1886t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50) c1886tl c1886tr
noncomputable def c1886S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 5 3 2 0x330ccc00), c1886t⟩
theorem c1886tl_closed : every (GhostNGram.checkLocal c1886M c1886S 2) c1886tl.values = true := by
  decide +kernel
theorem c1886tr_closed : every (GhostNGram.checkLocal c1886M c1886S 2) c1886tr.values = true := by
  decide +kernel
theorem c1886t_closed : every (GhostNGram.checkLocal c1886M c1886S 2) c1886t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50) c1886tl c1886tr (by decide +kernel) c1886tl_closed c1886tr_closed
noncomputable def c1886 : VerifiedNonhalting4 := ⟨c1886M,
  GhostNGram.check_neverHalts c1886M c1886S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1886t_closed)⟩
noncomputable def c1887M : Machine 4 := unpackMachine4 16429441297
noncomputable def c1887tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf07c0103070c103330cc00c00f0c3c0c01
noncomputable def c1887tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30fc03330cc03f00f80fe3f07fc1c00b0fe
noncomputable def c1887t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13249) c1887tl c1887tr
noncomputable def c1887S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1887t⟩
theorem c1887tl_closed : every (GhostNGram.checkLocal c1887M c1887S 1) c1887tl.values = true := by
  decide +kernel
theorem c1887tr_closed : every (GhostNGram.checkLocal c1887M c1887S 1) c1887tr.values = true := by
  decide +kernel
theorem c1887t_closed : every (GhostNGram.checkLocal c1887M c1887S 1) c1887t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13249) c1887tl c1887tr (by decide +kernel) c1887tl_closed c1887tr_closed
noncomputable def c1887 : VerifiedNonhalting4 := ⟨c1887M,
  GhostNGram.check_neverHalts c1887M c1887S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1887t_closed)⟩
noncomputable def c1888M : Machine 4 := unpackMachine4 16430241297
noncomputable def c1888t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc03e30cc0c100c00cc3007002
noncomputable def c1888S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1888t⟩
theorem c1888t_closed : every (GhostNGram.checkLocal c1888M c1888S 1) c1888t.values = true := by
  decide +kernel
noncomputable def c1888 : VerifiedNonhalting4 := ⟨c1888M,
  GhostNGram.check_neverHalts c1888M c1888S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1888t_closed)⟩
noncomputable def c1889M : Machine 4 := unpackMachine4 1068801337
noncomputable def c1889t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf33fcc33e30ccf330f300c100c0330033003e
noncomputable def c1889S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c1889t⟩
theorem c1889t_closed : every (GhostNGram.checkLocal c1889M c1889S 1) c1889t.values = true := by
  decide +kernel
noncomputable def c1889 : VerifiedNonhalting4 := ⟨c1889M,
  GhostNGram.check_neverHalts c1889M c1889S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1889t_closed)⟩
noncomputable def c1890M : Machine 4 := unpackMachine4 1068961357
noncomputable def c1890t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30cc002030803e000430100c000c03300c1
noncomputable def c1890S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1890t⟩
theorem c1890t_closed : every (GhostNGram.checkLocal c1890M c1890S 1) c1890t.values = true := by
  decide +kernel
noncomputable def c1890 : VerifiedNonhalting4 := ⟨c1890M,
  GhostNGram.check_neverHalts c1890M c1890S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1890t_closed)⟩
noncomputable def c1891M : Machine 4 := unpackMachine4 1069129357
noncomputable def c1891t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30cc0c200f80c100c00cc0c0400d
noncomputable def c1891S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1891t⟩
theorem c1891t_closed : every (GhostNGram.checkLocal c1891M c1891S 1) c1891t.values = true := by
  decide +kernel
noncomputable def c1891 : VerifiedNonhalting4 := ⟨c1891M,
  GhostNGram.check_neverHalts c1891M c1891S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1891t_closed)⟩
noncomputable def c1892M : Machine 4 := unpackMachine4 1069137357
noncomputable def c1892t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30cc002030803e0c040c100c00cc000400d
noncomputable def c1892S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1892t⟩
theorem c1892t_closed : every (GhostNGram.checkLocal c1892M c1892S 1) c1892t.values = true := by
  decide +kernel
noncomputable def c1892 : VerifiedNonhalting4 := ⟨c1892M,
  GhostNGram.check_neverHalts c1892M c1892S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1892t_closed)⟩
noncomputable def c1893M : Machine 4 := unpackMachine4 1069145357
noncomputable def c1893t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30cc002030803e0c040c100c00cc000400d
noncomputable def c1893S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1893t⟩
theorem c1893t_closed : every (GhostNGram.checkLocal c1893M c1893S 1) c1893t.values = true := by
  decide +kernel
noncomputable def c1893 : VerifiedNonhalting4 := ⟨c1893M,
  GhostNGram.check_neverHalts c1893M c1893S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1893t_closed)⟩
noncomputable def c1894M : Machine 4 := unpackMachine4 1069169357
noncomputable def c1894t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30cc0c200f80c100c00cc0c0400d
noncomputable def c1894S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1894t⟩
theorem c1894t_closed : every (GhostNGram.checkLocal c1894M c1894S 1) c1894t.values = true := by
  decide +kernel
noncomputable def c1894 : VerifiedNonhalting4 := ⟨c1894M,
  GhostNGram.check_neverHalts c1894M c1894S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1894t_closed)⟩
noncomputable def c1895M : Machine 4 := unpackMachine4 1069177357
noncomputable def c1895t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30cc002030803e0c040c100c00cc000400d
noncomputable def c1895S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1895t⟩
theorem c1895t_closed : every (GhostNGram.checkLocal c1895M c1895S 1) c1895t.values = true := by
  decide +kernel
noncomputable def c1895 : VerifiedNonhalting4 := ⟨c1895M,
  GhostNGram.check_neverHalts c1895M c1895S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1895t_closed)⟩
noncomputable def c1896M : Machine 4 := unpackMachine4 1069185357
noncomputable def c1896t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30cc002030803e0c040c100c00cc000400d
noncomputable def c1896S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1896t⟩
theorem c1896t_closed : every (GhostNGram.checkLocal c1896M c1896S 1) c1896t.values = true := by
  decide +kernel
noncomputable def c1896 : VerifiedNonhalting4 := ⟨c1896M,
  GhostNGram.check_neverHalts c1896M c1896S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1896t_closed)⟩
noncomputable def c1897M : Machine 4 := unpackMachine4 1069209357
noncomputable def c1897t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3e30cc03d03f40c2033030100c0c3030300c1
noncomputable def c1897S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1897t⟩
theorem c1897t_closed : every (GhostNGram.checkLocal c1897M c1897S 1) c1897t.values = true := by
  decide +kernel
noncomputable def c1897 : VerifiedNonhalting4 := ⟨c1897M,
  GhostNGram.check_neverHalts c1897M c1897S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1897t_closed)⟩
noncomputable def c1898M : Machine 4 := unpackMachine4 1069217357
noncomputable def c1898tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c04301cc0400100c00ccc330c01
noncomputable def c1898tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30cf0c200fb002c30403d00080c2
noncomputable def c1898t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c1898tl c1898tr
noncomputable def c1898S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1898t⟩
theorem c1898tl_closed : every (GhostNGram.checkLocal c1898M c1898S 1) c1898tl.values = true := by
  decide +kernel
theorem c1898tr_closed : every (GhostNGram.checkLocal c1898M c1898S 1) c1898tr.values = true := by
  decide +kernel
theorem c1898t_closed : every (GhostNGram.checkLocal c1898M c1898S 1) c1898t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c1898tl c1898tr (by decide +kernel) c1898tl_closed c1898tr_closed
noncomputable def c1898 : VerifiedNonhalting4 := ⟨c1898M,
  GhostNGram.check_neverHalts c1898M c1898S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1898t_closed)⟩
noncomputable def c1899M : Machine 4 := unpackMachine4 1069225357
noncomputable def c1899tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c04301cc0400100c00ccc333001
noncomputable def c1899tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30cf0c200f8c02c30403d00080c2
noncomputable def c1899t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c1899tl c1899tr
noncomputable def c1899S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1899t⟩
theorem c1899tl_closed : every (GhostNGram.checkLocal c1899M c1899S 1) c1899tl.values = true := by
  decide +kernel
theorem c1899tr_closed : every (GhostNGram.checkLocal c1899M c1899S 1) c1899tr.values = true := by
  decide +kernel
theorem c1899t_closed : every (GhostNGram.checkLocal c1899M c1899S 1) c1899t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c1899tl c1899tr (by decide +kernel) c1899tl_closed c1899tr_closed
noncomputable def c1899 : VerifiedNonhalting4 := ⟨c1899M,
  GhostNGram.check_neverHalts c1899M c1899S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1899t_closed)⟩
noncomputable def c1900M : Machine 4 := unpackMachine4 1069233357
noncomputable def c1900t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30cc0c200f80c100c00cc0c0403d
noncomputable def c1900S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1900t⟩
theorem c1900t_closed : every (GhostNGram.checkLocal c1900M c1900S 1) c1900t.values = true := by
  decide +kernel
noncomputable def c1900 : VerifiedNonhalting4 := ⟨c1900M,
  GhostNGram.check_neverHalts c1900M c1900S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1900t_closed)⟩
noncomputable def c1901M : Machine 4 := unpackMachine4 1069257357
noncomputable def c1901t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30cc0c200f80c100c00cc0c0403d
noncomputable def c1901S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1901t⟩
theorem c1901t_closed : every (GhostNGram.checkLocal c1901M c1901S 1) c1901t.values = true := by
  decide +kernel
noncomputable def c1901 : VerifiedNonhalting4 := ⟨c1901M,
  GhostNGram.check_neverHalts c1901M c1901S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1901t_closed)⟩
noncomputable def c1902M : Machine 4 := unpackMachine4 1069265357
noncomputable def c1902t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30cc0c200f80c100c00cc0c0403d
noncomputable def c1902S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1902t⟩
theorem c1902t_closed : every (GhostNGram.checkLocal c1902M c1902S 1) c1902t.values = true := by
  decide +kernel
noncomputable def c1902 : VerifiedNonhalting4 := ⟨c1902M,
  GhostNGram.check_neverHalts c1902M c1902S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1902t_closed)⟩
noncomputable def c1903M : Machine 4 := unpackMachine4 1069281357
noncomputable def c1903t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc33030803e0c0403003300c1
noncomputable def c1903S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1903t⟩
theorem c1903t_closed : every (GhostNGram.checkLocal c1903M c1903S 1) c1903t.values = true := by
  decide +kernel
noncomputable def c1903 : VerifiedNonhalting4 := ⟨c1903M,
  GhostNGram.check_neverHalts c1903M c1903S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1903t_closed)⟩
noncomputable def c1904M : Machine 4 := unpackMachine4 2349441357
noncomputable def c1904t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c03e30cc0c100c00cc0c040c2
noncomputable def c1904S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1904t⟩
theorem c1904t_closed : every (GhostNGram.checkLocal c1904M c1904S 1) c1904t.values = true := by
  decide +kernel
noncomputable def c1904 : VerifiedNonhalting4 := ⟨c1904M,
  GhostNGram.check_neverHalts c1904M c1904S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1904t_closed)⟩
noncomputable def c1905M : Machine 4 := unpackMachine4 3629441357
noncomputable def c1905tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3070c10c073013c070cc00070f000c00f00333001
noncomputable def c1905tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cc0fc3f803330cf0c200f8002cf04fc103080fe
noncomputable def c1905t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c1905tl c1905tr
noncomputable def c1905S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1905t⟩
theorem c1905tl_closed : every (GhostNGram.checkLocal c1905M c1905S 1) c1905tl.values = true := by
  decide +kernel
theorem c1905tr_closed : every (GhostNGram.checkLocal c1905M c1905S 1) c1905tr.values = true := by
  decide +kernel
theorem c1905t_closed : every (GhostNGram.checkLocal c1905M c1905S 1) c1905t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c1905tl c1905tr (by decide +kernel) c1905tl_closed c1905tr_closed
noncomputable def c1905 : VerifiedNonhalting4 := ⟨c1905M,
  GhostNGram.check_neverHalts c1905M c1905S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1905t_closed)⟩
noncomputable def c1906M : Machine 4 := unpackMachine4 4909441357
noncomputable def c1906tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf073c13c040c1c3070cc0c070f000c00f00333301
noncomputable def c1906tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf303f0fe00ccc33c30803e000b00203080fe
noncomputable def c1906t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c1906tl c1906tr
noncomputable def c1906S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1906t⟩
theorem c1906tl_closed : every (GhostNGram.checkLocal c1906M c1906S 1) c1906tl.values = true := by
  decide +kernel
theorem c1906tr_closed : every (GhostNGram.checkLocal c1906M c1906S 1) c1906tr.values = true := by
  decide +kernel
theorem c1906t_closed : every (GhostNGram.checkLocal c1906M c1906S 1) c1906t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c1906tl c1906tr (by decide +kernel) c1906tl_closed c1906tr_closed
noncomputable def c1906 : VerifiedNonhalting4 := ⟨c1906M,
  GhostNGram.check_neverHalts c1906M c1906S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1906t_closed)⟩
noncomputable def c1907M : Machine 4 := unpackMachine4 16429441357
noncomputable def c1907tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc1c304f010c07301fc070cc30070f000c00f00333c01
noncomputable def c1907tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f30fc03303fb0fe30cc0c2c30bfc1cf04fc1c00803e
noncomputable def c1907t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c1907tl c1907tr
noncomputable def c1907S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1907t⟩
theorem c1907tl_closed : every (GhostNGram.checkLocal c1907M c1907S 1) c1907tl.values = true := by
  decide +kernel
theorem c1907tr_closed : every (GhostNGram.checkLocal c1907M c1907S 1) c1907tr.values = true := by
  decide +kernel
theorem c1907t_closed : every (GhostNGram.checkLocal c1907M c1907S 1) c1907t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c1907tl c1907tr (by decide +kernel) c1907tl_closed c1907tr_closed
noncomputable def c1907 : VerifiedNonhalting4 := ⟨c1907M,
  GhostNGram.check_neverHalts c1907M c1907S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1907t_closed)⟩
noncomputable def c1908M : Machine 4 := unpackMachine4 18989441357
noncomputable def c1908t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc03e30cc0c100c00cc0c040c2
noncomputable def c1908S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1908t⟩
theorem c1908t_closed : every (GhostNGram.checkLocal c1908M c1908S 1) c1908t.values = true := by
  decide +kernel
noncomputable def c1908 : VerifiedNonhalting4 := ⟨c1908M,
  GhostNGram.check_neverHalts c1908M c1908S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1908t_closed)⟩
noncomputable def c1909M : Machine 4 := unpackMachine4 22829441357
noncomputable def c1909t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc03e30cc0c100c00cc0c040c2
noncomputable def c1909S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1909t⟩
theorem c1909t_closed : every (GhostNGram.checkLocal c1909M c1909S 1) c1909t.values = true := by
  decide +kernel
noncomputable def c1909 : VerifiedNonhalting4 := ⟨c1909M,
  GhostNGram.check_neverHalts c1909M c1909S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1909t_closed)⟩
noncomputable def c1910M : Machine 4 := unpackMachine4 1069761357
noncomputable def c1910t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33ccff330cc03e0cf8f33030830103040cc00c03300f303c2
noncomputable def c1910S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c1910t⟩
theorem c1910t_closed : every (GhostNGram.checkLocal c1910M c1910S 1) c1910t.values = true := by
  decide +kernel
noncomputable def c1910 : VerifiedNonhalting4 := ⟨c1910M,
  GhostNGram.check_neverHalts c1910M c1910S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1910t_closed)⟩
noncomputable def c1911M : Machine 4 := unpackMachine4 2350241357
noncomputable def c1911tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcccc00330c0cc033300cf0000c0c030303c0ccf0
noncomputable def c1911tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xccf0403c10cf0430c10cc0733010030730c1
noncomputable def c1911tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 769) c1911tll c1911tlr
noncomputable def c1911trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xccfe003f8c0fe033f8003e303080cc233308c03e
noncomputable def c1911trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xccc3f300f0cc3f3333cc0cc03330cccc300f
noncomputable def c1911tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12339) c1911trl c1911trr
noncomputable def c1911t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 194) c1911tl c1911tr
noncomputable def c1911S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c1911t⟩
theorem c1911tll_closed : every (GhostNGram.checkLocal c1911M c1911S 2) c1911tll.values = true := by
  decide +kernel
theorem c1911tlr_closed : every (GhostNGram.checkLocal c1911M c1911S 2) c1911tlr.values = true := by
  decide +kernel
theorem c1911tl_closed : every (GhostNGram.checkLocal c1911M c1911S 2) c1911tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 769) c1911tll c1911tlr (by decide +kernel) c1911tll_closed c1911tlr_closed
theorem c1911trl_closed : every (GhostNGram.checkLocal c1911M c1911S 2) c1911trl.values = true := by
  decide +kernel
theorem c1911trr_closed : every (GhostNGram.checkLocal c1911M c1911S 2) c1911trr.values = true := by
  decide +kernel
theorem c1911tr_closed : every (GhostNGram.checkLocal c1911M c1911S 2) c1911tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12339) c1911trl c1911trr (by decide +kernel) c1911trl_closed c1911trr_closed
theorem c1911t_closed : every (GhostNGram.checkLocal c1911M c1911S 2) c1911t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 194) c1911tl c1911tr (by decide +kernel) c1911tl_closed c1911tr_closed
noncomputable def c1911 : VerifiedNonhalting4 := ⟨c1911M,
  GhostNGram.check_neverHalts c1911M c1911S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1911t_closed)⟩
noncomputable def c1912M : Machine 4 := unpackMachine4 4910241357
noncomputable def c1912tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3030803c13000800c2033300301000c00cf00033000c1
noncomputable def c1912tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x330f00ccc33330c03c0cfe33308003e003f83033
noncomputable def c1912t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3266) c1912tl c1912tr
noncomputable def c1912S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 2 3 2 0xc0), c1912t⟩
theorem c1912tl_closed : every (GhostNGram.checkLocal c1912M c1912S 2) c1912tl.values = true := by
  decide +kernel
theorem c1912tr_closed : every (GhostNGram.checkLocal c1912M c1912S 2) c1912tr.values = true := by
  decide +kernel
theorem c1912t_closed : every (GhostNGram.checkLocal c1912M c1912S 2) c1912t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3266) c1912tl c1912tr (by decide +kernel) c1912tl_closed c1912tr_closed
noncomputable def c1912 : VerifiedNonhalting4 := ⟨c1912M,
  GhostNGram.check_neverHalts c1912M c1912S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1912t_closed)⟩
noncomputable def c1913M : Machine 4 := unpackMachine4 17710241357
noncomputable def c1913tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf0c200f04f002003080301000c00cf00033000c1
noncomputable def c1913tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xccfc03330c0fc0cfe3f308003e003f83033
noncomputable def c1913t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3266) c1913tl c1913tr
noncomputable def c1913S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 2 3 2 0xc0), c1913t⟩
theorem c1913tl_closed : every (GhostNGram.checkLocal c1913M c1913S 2) c1913tl.values = true := by
  decide +kernel
theorem c1913tr_closed : every (GhostNGram.checkLocal c1913M c1913S 2) c1913tr.values = true := by
  decide +kernel
theorem c1913t_closed : every (GhostNGram.checkLocal c1913M c1913S 2) c1913t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3266) c1913tl c1913tr (by decide +kernel) c1913tl_closed c1913tr_closed
noncomputable def c1913 : VerifiedNonhalting4 := ⟨c1913M,
  GhostNGram.check_neverHalts c1913M c1913S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1913t_closed)⟩
noncomputable def c1914M : Machine 4 := unpackMachine4 1070569357
noncomputable def c1914t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3300340f200f830100c0c0c03300c1
noncomputable def c1914S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1914t⟩
theorem c1914t_closed : every (GhostNGram.checkLocal c1914M c1914S 1) c1914t.values = true := by
  decide +kernel
noncomputable def c1914 : VerifiedNonhalting4 := ⟨c1914M,
  GhostNGram.check_neverHalts c1914M c1914S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1914t_closed)⟩
noncomputable def c1915M : Machine 4 := unpackMachine4 1070577357
noncomputable def c1915t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3e30cc03200340cd03c80010c04c0c00c0c3003300c1
noncomputable def c1915S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1915t⟩
theorem c1915t_closed : every (GhostNGram.checkLocal c1915M c1915S 1) c1915t.values = true := by
  decide +kernel
noncomputable def c1915 : VerifiedNonhalting4 := ⟨c1915M,
  GhostNGram.check_neverHalts c1915M c1915S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1915t_closed)⟩
noncomputable def c1916M : Machine 4 := unpackMachine4 1070585357
noncomputable def c1916t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf8c33033403203c83010304c0c00c0c30033000d
noncomputable def c1916S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1916t⟩
theorem c1916t_closed : every (GhostNGram.checkLocal c1916M c1916S 1) c1916t.values = true := by
  decide +kernel
noncomputable def c1916 : VerifiedNonhalting4 := ⟨c1916M,
  GhostNGram.check_neverHalts c1916M c1916S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1916t_closed)⟩
noncomputable def c1917M : Machine 4 := unpackMachine4 1070609357
noncomputable def c1917t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3300340f200f830100c0c0c03300c1
noncomputable def c1917S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1917t⟩
theorem c1917t_closed : every (GhostNGram.checkLocal c1917M c1917S 1) c1917t.values = true := by
  decide +kernel
noncomputable def c1917 : VerifiedNonhalting4 := ⟨c1917M,
  GhostNGram.check_neverHalts c1917M c1917S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1917t_closed)⟩
noncomputable def c1918M : Machine 4 := unpackMachine4 1070657357
noncomputable def c1918tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf01fc07c010c0730103330cc00c0c303030c01
noncomputable def c1918tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3e30cf03203cb0f230f40fdc30403dc0f70fd
noncomputable def c1918t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c1918tl c1918tr
noncomputable def c1918S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1918t⟩
theorem c1918tl_closed : every (GhostNGram.checkLocal c1918M c1918S 1) c1918tl.values = true := by
  decide +kernel
theorem c1918tr_closed : every (GhostNGram.checkLocal c1918M c1918S 1) c1918tr.values = true := by
  decide +kernel
theorem c1918t_closed : every (GhostNGram.checkLocal c1918M c1918S 1) c1918t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c1918tl c1918tr (by decide +kernel) c1918tl_closed c1918tr_closed
noncomputable def c1918 : VerifiedNonhalting4 := ⟨c1918M,
  GhostNGram.check_neverHalts c1918M c1918S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1918t_closed)⟩
noncomputable def c1919M : Machine 4 := unpackMachine4 1070665357
noncomputable def c1919tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c3d0cf403d0c040c130f40cc3330c0c00c3c30f033ccc
noncomputable def c1919tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30cfc33f3c803ef0fbc3203cbcfdfcf4cfd30c8cf2
noncomputable def c1919t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3901) c1919tl c1919tr
noncomputable def c1919S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1919t⟩
theorem c1919tl_closed : every (GhostNGram.checkLocal c1919M c1919S 1) c1919tl.values = true := by
  decide +kernel
theorem c1919tr_closed : every (GhostNGram.checkLocal c1919M c1919S 1) c1919tr.values = true := by
  decide +kernel
theorem c1919t_closed : every (GhostNGram.checkLocal c1919M c1919S 1) c1919t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3901) c1919tl c1919tr (by decide +kernel) c1919tl_closed c1919tr_closed
noncomputable def c1919 : VerifiedNonhalting4 := ⟨c1919M,
  GhostNGram.check_neverHalts c1919M c1919S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1919t_closed)⟩
noncomputable def c1920M : Machine 4 := unpackMachine4 1070673357
noncomputable def c1920t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3300f40f200f830100c0c0c03300c1
noncomputable def c1920S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1920t⟩
theorem c1920t_closed : every (GhostNGram.checkLocal c1920M c1920S 1) c1920t.values = true := by
  decide +kernel
noncomputable def c1920 : VerifiedNonhalting4 := ⟨c1920M,
  GhostNGram.check_neverHalts c1920M c1920S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1920t_closed)⟩
noncomputable def c1921M : Machine 4 := unpackMachine4 1070697357
noncomputable def c1921t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3300f40f200f830100c0c0c03300c1
noncomputable def c1921S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1921t⟩
theorem c1921t_closed : every (GhostNGram.checkLocal c1921M c1921S 1) c1921t.values = true := by
  decide +kernel
noncomputable def c1921 : VerifiedNonhalting4 := ⟨c1921M,
  GhostNGram.check_neverHalts c1921M c1921S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1921t_closed)⟩
noncomputable def c1922M : Machine 4 := unpackMachine4 1070729357
noncomputable def c1922t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x30cc03ec0f80f23304c0dc3c80c1cc04f01c330030c0c00cc0c070c1
noncomputable def c1922S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1922t⟩
theorem c1922t_closed : every (GhostNGram.checkLocal c1922M c1922S 1) c1922t.values = true := by
  decide +kernel
noncomputable def c1922 : VerifiedNonhalting4 := ⟨c1922M,
  GhostNGram.check_neverHalts c1922M c1922S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1922t_closed)⟩
noncomputable def c1923M : Machine 4 := unpackMachine4 1070737357
noncomputable def c1923tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c04301cc0700100c00ccc330c01
noncomputable def c1923tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30cf0f200fb032c304c0d00c80f2
noncomputable def c1923t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c1923tl c1923tr
noncomputable def c1923S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1923t⟩
theorem c1923tl_closed : every (GhostNGram.checkLocal c1923M c1923S 1) c1923tl.values = true := by
  decide +kernel
theorem c1923tr_closed : every (GhostNGram.checkLocal c1923M c1923S 1) c1923tr.values = true := by
  decide +kernel
theorem c1923t_closed : every (GhostNGram.checkLocal c1923M c1923S 1) c1923t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c1923tl c1923tr (by decide +kernel) c1923tl_closed c1923tr_closed
noncomputable def c1923 : VerifiedNonhalting4 := ⟨c1923M,
  GhostNGram.check_neverHalts c1923M c1923S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1923t_closed)⟩
noncomputable def c1924M : Machine 4 := unpackMachine4 1070745357
noncomputable def c1924t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc33c3c803ec0cb0c130340f23c04301cc070cc00c00cc30040c1
noncomputable def c1924S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1924t⟩
theorem c1924t_closed : every (GhostNGram.checkLocal c1924M c1924S 1) c1924t.values = true := by
  decide +kernel
noncomputable def c1924 : VerifiedNonhalting4 := ⟨c1924M,
  GhostNGram.check_neverHalts c1924M c1924S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1924t_closed)⟩
noncomputable def c1925M : Machine 4 := unpackMachine4 1070769357
noncomputable def c1925tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc07001300430103330cc00c000cc030001
noncomputable def c1925tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3303cb0f200f803203070c13037032
noncomputable def c1925t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3841) c1925tl c1925tr
noncomputable def c1925S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1925t⟩
theorem c1925tl_closed : every (GhostNGram.checkLocal c1925M c1925S 1) c1925tl.values = true := by
  decide +kernel
theorem c1925tr_closed : every (GhostNGram.checkLocal c1925M c1925S 1) c1925tr.values = true := by
  decide +kernel
theorem c1925t_closed : every (GhostNGram.checkLocal c1925M c1925S 1) c1925t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3841) c1925tl c1925tr (by decide +kernel) c1925tl_closed c1925tr_closed
noncomputable def c1925 : VerifiedNonhalting4 := ⟨c1925M,
  GhostNGram.check_neverHalts c1925M c1925S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1925t_closed)⟩
noncomputable def c1926M : Machine 4 := unpackMachine4 1070777357
noncomputable def c1926tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x304301cc04f01000700100c00ccc330c01
noncomputable def c1926tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3303cb0f200f8032003700d3037032
noncomputable def c1926t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12481) c1926tl c1926tr
noncomputable def c1926S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1926t⟩
theorem c1926tl_closed : every (GhostNGram.checkLocal c1926M c1926S 1) c1926tl.values = true := by
  decide +kernel
theorem c1926tr_closed : every (GhostNGram.checkLocal c1926M c1926S 1) c1926tr.values = true := by
  decide +kernel
theorem c1926t_closed : every (GhostNGram.checkLocal c1926M c1926S 1) c1926t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12481) c1926tl c1926tr (by decide +kernel) c1926tl_closed c1926tr_closed
noncomputable def c1926 : VerifiedNonhalting4 := ⟨c1926M,
  GhostNGram.check_neverHalts c1926M c1926S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1926t_closed)⟩
noncomputable def c1927M : Machine 4 := unpackMachine4 1070785357
noncomputable def c1927t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30cc0f200f80c100c00cc0c04c0d
noncomputable def c1927S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1927t⟩
theorem c1927t_closed : every (GhostNGram.checkLocal c1927M c1927S 1) c1927t.values = true := by
  decide +kernel
noncomputable def c1927 : VerifiedNonhalting4 := ⟨c1927M,
  GhostNGram.check_neverHalts c1927M c1927S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1927t_closed)⟩
noncomputable def c1928M : Machine 4 := unpackMachine4 1070809357
noncomputable def c1928t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3e30ccc3d33f40f2033030100c3c30f0300c1
noncomputable def c1928S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1928t⟩
theorem c1928t_closed : every (GhostNGram.checkLocal c1928M c1928S 1) c1928t.values = true := by
  decide +kernel
noncomputable def c1928 : VerifiedNonhalting4 := ⟨c1928M,
  GhostNGram.check_neverHalts c1928M c1928S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1928t_closed)⟩
noncomputable def c1929M : Machine 4 := unpackMachine4 1070817357
noncomputable def c1929tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c04301cc04c0100c00ccc333c01
noncomputable def c1929tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30cf0f200fb03203070c130f40f2
noncomputable def c1929t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16129) c1929tl c1929tr
noncomputable def c1929S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1929t⟩
theorem c1929tl_closed : every (GhostNGram.checkLocal c1929M c1929S 1) c1929tl.values = true := by
  decide +kernel
theorem c1929tr_closed : every (GhostNGram.checkLocal c1929M c1929S 1) c1929tr.values = true := by
  decide +kernel
theorem c1929t_closed : every (GhostNGram.checkLocal c1929M c1929S 1) c1929t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16129) c1929tl c1929tr (by decide +kernel) c1929tl_closed c1929tr_closed
noncomputable def c1929 : VerifiedNonhalting4 := ⟨c1929M,
  GhostNGram.check_neverHalts c1929M c1929S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1929t_closed)⟩
noncomputable def c1930M : Machine 4 := unpackMachine4 1070825357
noncomputable def c1930tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f010c073013c04c0100c00ccc333c01
noncomputable def c1930tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30cf0f200fbc32c304c3dc0c80f2
noncomputable def c1930t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c1930tl c1930tr
noncomputable def c1930S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1930t⟩
theorem c1930tl_closed : every (GhostNGram.checkLocal c1930M c1930S 1) c1930tl.values = true := by
  decide +kernel
theorem c1930tr_closed : every (GhostNGram.checkLocal c1930M c1930S 1) c1930tr.values = true := by
  decide +kernel
theorem c1930t_closed : every (GhostNGram.checkLocal c1930M c1930S 1) c1930t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c1930tl c1930tr (by decide +kernel) c1930tl_closed c1930tr_closed
noncomputable def c1930 : VerifiedNonhalting4 := ⟨c1930M,
  GhostNGram.check_neverHalts c1930M c1930S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1930t_closed)⟩
noncomputable def c1931M : Machine 4 := unpackMachine4 1070849357
noncomputable def c1931t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30cc0f200f80c100c00cc0c04c3d
noncomputable def c1931S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1931t⟩
theorem c1931t_closed : every (GhostNGram.checkLocal c1931M c1931S 1) c1931t.values = true := by
  decide +kernel
noncomputable def c1931 : VerifiedNonhalting4 := ⟨c1931M,
  GhostNGram.check_neverHalts c1931M c1931S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1931t_closed)⟩
noncomputable def c1932M : Machine 4 := unpackMachine4 1070897357
noncomputable def c1932t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc33f0cc0f200f8c3e0c040c100c00cc333030d
noncomputable def c1932S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1932t⟩
theorem c1932t_closed : every (GhostNGram.checkLocal c1932M c1932S 1) c1932t.values = true := by
  decide +kernel
noncomputable def c1932 : VerifiedNonhalting4 := ⟨c1932M,
  GhostNGram.check_neverHalts c1932M c1932S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1932t_closed)⟩
noncomputable def c1933M : Machine 4 := unpackMachine4 1070905357
noncomputable def c1933t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc33f0cc0f200f8c3e0c040c100c00cc333030d
noncomputable def c1933S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1933t⟩
theorem c1933t_closed : every (GhostNGram.checkLocal c1933M c1933S 1) c1933t.values = true := by
  decide +kernel
noncomputable def c1933 : VerifiedNonhalting4 := ⟨c1933M,
  GhostNGram.check_neverHalts c1933M c1933S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1933t_closed)⟩
noncomputable def c1934M : Machine 4 := unpackMachine4 1070929357
noncomputable def c1934tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xc0f80cf2000f80f0d00304030d003c83fcc0f33033cc0c3300030030c000cc033300301
noncomputable def c1934tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xfff33f3ccf3f33fcccf3330fcccf0f33f0ccf0330f0cc3f3e0f0f8333e0c0cc3333
noncomputable def c1934t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3134) c1934tl c1934tr
noncomputable def c1934S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c1934t⟩
theorem c1934tl_closed : every (GhostNGram.checkLocal c1934M c1934S 2) c1934tl.values = true := by
  decide +kernel
theorem c1934tr_closed : every (GhostNGram.checkLocal c1934M c1934S 2) c1934tr.values = true := by
  decide +kernel
theorem c1934t_closed : every (GhostNGram.checkLocal c1934M c1934S 2) c1934t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3134) c1934tl c1934tr (by decide +kernel) c1934tl_closed c1934tr_closed
noncomputable def c1934 : VerifiedNonhalting4 := ⟨c1934M,
  GhostNGram.check_neverHalts c1934M c1934S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1934t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part120
