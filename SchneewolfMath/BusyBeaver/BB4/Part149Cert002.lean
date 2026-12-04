import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part149
noncomputable def c363M : Machine 4 := unpackMachine4 21404868637
noncomputable def c363tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3cffc0c3cf0f00f000c3c30fcc3cf0
noncomputable def c363tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33340f10fc4ffc03f0cfcf3f3ffc
noncomputable def c363tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16188) c363tll c363tlr
noncomputable def c363trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3300ccc33f0ccf0e3f37fcd0c3bf0e
noncomputable def c363trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffff3ff3fcc3ff3cfff300ffc3f
noncomputable def c363tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16179) c363trl c363trr
noncomputable def c363t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c363tl c363tr
noncomputable def c363S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c363t⟩
theorem c363tll_closed : every (GhostNGram.checkLocal c363M c363S 1) c363tll.values = true := by
  decide +kernel
theorem c363tlr_closed : every (GhostNGram.checkLocal c363M c363S 1) c363tlr.values = true := by
  decide +kernel
theorem c363tl_closed : every (GhostNGram.checkLocal c363M c363S 1) c363tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16188) c363tll c363tlr (by decide +kernel) c363tll_closed c363tlr_closed
theorem c363trl_closed : every (GhostNGram.checkLocal c363M c363S 1) c363trl.values = true := by
  decide +kernel
theorem c363trr_closed : every (GhostNGram.checkLocal c363M c363S 1) c363trr.values = true := by
  decide +kernel
theorem c363tr_closed : every (GhostNGram.checkLocal c363M c363S 1) c363tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16179) c363trl c363trr (by decide +kernel) c363trl_closed c363trr_closed
theorem c363t_closed : every (GhostNGram.checkLocal c363M c363S 1) c363t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c363tl c363tr (by decide +kernel) c363tl_closed c363tr_closed
noncomputable def c363 : VerifiedNonhalting4 := ⟨c363M,
  GhostNGram.check_neverHalts c363M c363S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c363t_closed)⟩
noncomputable def c364M : Machine 4 := unpackMachine4 22684868637
noncomputable def c364tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf33400f10c334f0cd3ccc0303c000c0f0303f0c03c3c
noncomputable def c364tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfccfff03f030fffc3f0ccccf0f300c38330e030ccfcf3
noncomputable def c364t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64717) c364tl c364tr
noncomputable def c364S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 3 3 2 0xf0c0), c364t⟩
theorem c364tl_closed : every (GhostNGram.checkLocal c364M c364S 2) c364tl.values = true := by
  decide +kernel
theorem c364tr_closed : every (GhostNGram.checkLocal c364M c364S 2) c364tr.values = true := by
  decide +kernel
theorem c364t_closed : every (GhostNGram.checkLocal c364M c364S 2) c364t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64717) c364tl c364tr (by decide +kernel) c364tl_closed c364tr_closed
noncomputable def c364 : VerifiedNonhalting4 := ⟨c364M,
  GhostNGram.check_neverHalts c364M c364S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c364t_closed)⟩
noncomputable def c365M : Machine 4 := unpackMachine4 25244868637
noncomputable def c365tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c4c3c3cf3cf000c3c30fcc3ff0
noncomputable def c365tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30cff0e00cc30ef334fcdff34f0e
noncomputable def c365tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c365tll c365tlr
noncomputable def c365trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30ffff300ffcf33ccff3303cc3f3
noncomputable def c365trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccff3cfff3f03ffcff
noncomputable def c365tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15423) c365trl c365trr
noncomputable def c365t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15411) c365tl c365tr
noncomputable def c365S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c365t⟩
theorem c365tll_closed : every (GhostNGram.checkLocal c365M c365S 1) c365tll.values = true := by
  decide +kernel
theorem c365tlr_closed : every (GhostNGram.checkLocal c365M c365S 1) c365tlr.values = true := by
  decide +kernel
theorem c365tl_closed : every (GhostNGram.checkLocal c365M c365S 1) c365tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c365tll c365tlr (by decide +kernel) c365tll_closed c365tlr_closed
theorem c365trl_closed : every (GhostNGram.checkLocal c365M c365S 1) c365trl.values = true := by
  decide +kernel
theorem c365trr_closed : every (GhostNGram.checkLocal c365M c365S 1) c365trr.values = true := by
  decide +kernel
theorem c365tr_closed : every (GhostNGram.checkLocal c365M c365S 1) c365tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15423) c365trl c365trr (by decide +kernel) c365trl_closed c365trr_closed
theorem c365t_closed : every (GhostNGram.checkLocal c365M c365S 1) c365t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15411) c365tl c365tr (by decide +kernel) c365tl_closed c365tr_closed
noncomputable def c365 : VerifiedNonhalting4 := ⟨c365M,
  GhostNGram.check_neverHalts c365M c365S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c365t_closed)⟩
noncomputable def c366M : Machine 4 := unpackMachine4 2332868637
noncomputable def c366tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ff0cfcf3f0f3c30f3c3cfcf3cf0fcc00f00cc0030c0c3c30ccc3ff0
noncomputable def c366tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c0f003cc0ffc3830e3c380333f34ccdf337cf103c4cf10fc7fcd
noncomputable def c366t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c366tl c366tr
noncomputable def c366S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c366t⟩
theorem c366tl_closed : every (GhostNGram.checkLocal c366M c366S 1) c366tl.values = true := by
  decide +kernel
theorem c366tr_closed : every (GhostNGram.checkLocal c366M c366S 1) c366tr.values = true := by
  decide +kernel
theorem c366t_closed : every (GhostNGram.checkLocal c366M c366S 1) c366t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c366tl c366tr (by decide +kernel) c366tl_closed c366tr_closed
noncomputable def c366 : VerifiedNonhalting4 := ⟨c366M,
  GhostNGram.check_neverHalts c366M c366S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c366t_closed)⟩
noncomputable def c367M : Machine 4 := unpackMachine4 6172868637
noncomputable def c367tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3ff303ccc3f3303fcc0fc30000c0f030fc0c3fc30
noncomputable def c367tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfc3c0c0f0f03c0f0f3f3f0fc3c00cf0ff3c3fff0
noncomputable def c367tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 240) c367tll c367tlr
noncomputable def c367trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfccd0c334f0cd0f33400f13fcf030fc0f3f003f1
noncomputable def c367trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x303c033303ccc3f0e3ff34030e0cc380c33
noncomputable def c367tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62413) c367trl c367trr
noncomputable def c367t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62268) c367tl c367tr
noncomputable def c367S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c367t⟩
theorem c367tll_closed : every (GhostNGram.checkLocal c367M c367S 2) c367tll.values = true := by
  decide +kernel
theorem c367tlr_closed : every (GhostNGram.checkLocal c367M c367S 2) c367tlr.values = true := by
  decide +kernel
theorem c367tl_closed : every (GhostNGram.checkLocal c367M c367S 2) c367tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 240) c367tll c367tlr (by decide +kernel) c367tll_closed c367tlr_closed
theorem c367trl_closed : every (GhostNGram.checkLocal c367M c367S 2) c367trl.values = true := by
  decide +kernel
theorem c367trr_closed : every (GhostNGram.checkLocal c367M c367S 2) c367trr.values = true := by
  decide +kernel
theorem c367tr_closed : every (GhostNGram.checkLocal c367M c367S 2) c367tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62413) c367trl c367trr (by decide +kernel) c367trl_closed c367trr_closed
theorem c367t_closed : every (GhostNGram.checkLocal c367M c367S 2) c367t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62268) c367tl c367tr (by decide +kernel) c367tl_closed c367tr_closed
noncomputable def c367 : VerifiedNonhalting4 := ⟨c367M,
  GhostNGram.check_neverHalts c367M c367S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c367t_closed)⟩
noncomputable def c368M : Machine 4 := unpackMachine4 8732868637
noncomputable def c368tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3fcc0f330fccc0fc30000c0f030fc0c3fc30
noncomputable def c368tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf0f0303c3c0f3f3f0003c3f0f0ff3c3fff0
noncomputable def c368tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261936) c368tll c368tlr
noncomputable def c368trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c33403f10c3343cfc3ccf0ff3c0c3f000f1
noncomputable def c368trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x303c3f0e030cc030e3f334f3cd3ff34330e
noncomputable def c368tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15565) c368trl c368trr
noncomputable def c368t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64572) c368tl c368tr
noncomputable def c368S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c368t⟩
theorem c368tll_closed : every (GhostNGram.checkLocal c368M c368S 2) c368tll.values = true := by
  decide +kernel
theorem c368tlr_closed : every (GhostNGram.checkLocal c368M c368S 2) c368tlr.values = true := by
  decide +kernel
theorem c368tl_closed : every (GhostNGram.checkLocal c368M c368S 2) c368tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261936) c368tll c368tlr (by decide +kernel) c368tll_closed c368tlr_closed
theorem c368trl_closed : every (GhostNGram.checkLocal c368M c368S 2) c368trl.values = true := by
  decide +kernel
theorem c368trr_closed : every (GhostNGram.checkLocal c368M c368S 2) c368trr.values = true := by
  decide +kernel
theorem c368tr_closed : every (GhostNGram.checkLocal c368M c368S 2) c368tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15565) c368trl c368trr (by decide +kernel) c368trl_closed c368trr_closed
theorem c368t_closed : every (GhostNGram.checkLocal c368M c368S 2) c368t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64572) c368tl c368tr (by decide +kernel) c368tl_closed c368tr_closed
noncomputable def c368 : VerifiedNonhalting4 := ⟨c368M,
  GhostNGram.check_neverHalts c368M c368S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c368t_closed)⟩
noncomputable def c369M : Machine 4 := unpackMachine4 12572868637
noncomputable def c369tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cfc3ff3f3cf0f0f3c33f3cf0ffc3f3000c3c3003c0c3c
noncomputable def c369tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc0ff03c0333c3bf0e003cfcdff34ccd03c43f1f33430e
noncomputable def c369t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c369tl c369tr
noncomputable def c369S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c369t⟩
theorem c369tl_closed : every (GhostNGram.checkLocal c369M c369S 1) c369tl.values = true := by
  decide +kernel
theorem c369tr_closed : every (GhostNGram.checkLocal c369M c369S 1) c369tr.values = true := by
  decide +kernel
theorem c369t_closed : every (GhostNGram.checkLocal c369M c369S 1) c369t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c369tl c369tr (by decide +kernel) c369tl_closed c369tr_closed
noncomputable def c369 : VerifiedNonhalting4 := ⟨c369M,
  GhostNGram.check_neverHalts c369M c369S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c369t_closed)⟩
noncomputable def c370M : Machine 4 := unpackMachine4 16412868637
noncomputable def c370tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc313ff3ffc33f0f3cfcf3cfc30f3cf0ffc3f3000c3c3003c3c3c
noncomputable def c370tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c3f00fcc3ffc3830e3c380333f34ccdf3340f13cc7f310fc7fcd
noncomputable def c370t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15409) c370tl c370tr
noncomputable def c370S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c370t⟩
theorem c370tl_closed : every (GhostNGram.checkLocal c370M c370S 1) c370tl.values = true := by
  decide +kernel
theorem c370tr_closed : every (GhostNGram.checkLocal c370M c370S 1) c370tr.values = true := by
  decide +kernel
theorem c370t_closed : every (GhostNGram.checkLocal c370M c370S 1) c370t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15409) c370tl c370tr (by decide +kernel) c370tl_closed c370tr_closed
noncomputable def c370 : VerifiedNonhalting4 := ⟨c370M,
  GhostNGram.check_neverHalts c370M c370S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c370t_closed)⟩
noncomputable def c371M : Machine 4 := unpackMachine4 18972868637
noncomputable def c371tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3c4ffcfff0cfcfcf00fcf3f3c3cffc0c3c03c0030f0c3f30f3c0f3c
noncomputable def c371tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c3f00fcc3f3cccc33f0cff33fc3830e3c38fcd3337ccdff34033
noncomputable def c371t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c371tl c371tr
noncomputable def c371S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c371t⟩
theorem c371tl_closed : every (GhostNGram.checkLocal c371M c371S 1) c371tl.values = true := by
  decide +kernel
theorem c371tr_closed : every (GhostNGram.checkLocal c371M c371S 1) c371tr.values = true := by
  decide +kernel
theorem c371t_closed : every (GhostNGram.checkLocal c371M c371S 1) c371t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c371tl c371tr (by decide +kernel) c371tl_closed c371tr_closed
noncomputable def c371 : VerifiedNonhalting4 := ⟨c371M,
  GhostNGram.check_neverHalts c371M c371S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c371t_closed)⟩
noncomputable def c372M : Machine 4 := unpackMachine4 21532868637
noncomputable def c372tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3f0ffc03f0f3cfcf0cfc30f3cf0ffc3f3000c3c3003c3c3c
noncomputable def c372tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3ff0fc0333c3bf0e00fcfcdff34ccd03c43f1f33430e
noncomputable def c372t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c372tl c372tr
noncomputable def c372S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c372t⟩
theorem c372tl_closed : every (GhostNGram.checkLocal c372M c372S 1) c372tl.values = true := by
  decide +kernel
theorem c372tr_closed : every (GhostNGram.checkLocal c372M c372S 1) c372tr.values = true := by
  decide +kernel
theorem c372t_closed : every (GhostNGram.checkLocal c372M c372S 1) c372t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c372tl c372tr (by decide +kernel) c372tl_closed c372tr_closed
noncomputable def c372 : VerifiedNonhalting4 := ⟨c372M,
  GhostNGram.check_neverHalts c372M c372S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c372t_closed)⟩
noncomputable def c373M : Machine 4 := unpackMachine4 22812868637
noncomputable def c373tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3fcc0f330fccc0fc30000c0f030fc0c3fc30
noncomputable def c373tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf0f0303c3c0f3f3f0003c3f0f0ff3c3fff0
noncomputable def c373tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261936) c373tll c373tlr
noncomputable def c373trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c33403f10c3343cfc3ccf0ff3c0c3f000f1
noncomputable def c373trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30fc3f0e030cc030e3f334f3cd3ff34330e
noncomputable def c373tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15565) c373trl c373trr
noncomputable def c373t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64572) c373tl c373tr
noncomputable def c373S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c373t⟩
theorem c373tll_closed : every (GhostNGram.checkLocal c373M c373S 2) c373tll.values = true := by
  decide +kernel
theorem c373tlr_closed : every (GhostNGram.checkLocal c373M c373S 2) c373tlr.values = true := by
  decide +kernel
theorem c373tl_closed : every (GhostNGram.checkLocal c373M c373S 2) c373tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261936) c373tll c373tlr (by decide +kernel) c373tll_closed c373tlr_closed
theorem c373trl_closed : every (GhostNGram.checkLocal c373M c373S 2) c373trl.values = true := by
  decide +kernel
theorem c373trr_closed : every (GhostNGram.checkLocal c373M c373S 2) c373trr.values = true := by
  decide +kernel
theorem c373tr_closed : every (GhostNGram.checkLocal c373M c373S 2) c373tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15565) c373trl c373trr (by decide +kernel) c373trl_closed c373trr_closed
theorem c373t_closed : every (GhostNGram.checkLocal c373M c373S 2) c373t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64572) c373tl c373tr (by decide +kernel) c373tl_closed c373tr_closed
noncomputable def c373 : VerifiedNonhalting4 := ⟨c373M,
  GhostNGram.check_neverHalts c373M c373S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c373t_closed)⟩
noncomputable def c374M : Machine 4 := unpackMachine4 25372868637
noncomputable def c374tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3c0fc3ff030f00f000c3c30fcc3cf0
noncomputable def c374tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33340f10fc4ffcfcf0cfcf3f3ffc
noncomputable def c374tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3900) c374tll c374tlr
noncomputable def c374trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcc03303ccf0e3f37fcd0c3bf0e
noncomputable def c374trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccff30ffc3f03ffcff
noncomputable def c374tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 63) c374trl c374trr
noncomputable def c374t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c374tl c374tr
noncomputable def c374S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c374t⟩
theorem c374tll_closed : every (GhostNGram.checkLocal c374M c374S 1) c374tll.values = true := by
  decide +kernel
theorem c374tlr_closed : every (GhostNGram.checkLocal c374M c374S 1) c374tlr.values = true := by
  decide +kernel
theorem c374tl_closed : every (GhostNGram.checkLocal c374M c374S 1) c374tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3900) c374tll c374tlr (by decide +kernel) c374tll_closed c374tlr_closed
theorem c374trl_closed : every (GhostNGram.checkLocal c374M c374S 1) c374trl.values = true := by
  decide +kernel
theorem c374trr_closed : every (GhostNGram.checkLocal c374M c374S 1) c374trr.values = true := by
  decide +kernel
theorem c374tr_closed : every (GhostNGram.checkLocal c374M c374S 1) c374tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 63) c374trl c374trr (by decide +kernel) c374trl_closed c374trr_closed
theorem c374t_closed : every (GhostNGram.checkLocal c374M c374S 1) c374t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c374tl c374tr (by decide +kernel) c374tl_closed c374tr_closed
noncomputable def c374 : VerifiedNonhalting4 := ⟨c374M,
  GhostNGram.check_neverHalts c374M c374S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c374t_closed)⟩
noncomputable def c375M : Machine 4 := unpackMachine4 1116868637
noncomputable def c375t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3803303c4ccd3f37ff030f3f3000c3c30f3c0f3c
noncomputable def c375S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c375t⟩
theorem c375t_closed : every (GhostNGram.checkLocal c375M c375S 1) c375t.values = true := by
  decide +kernel
noncomputable def c375 : VerifiedNonhalting4 := ⟨c375M,
  GhostNGram.check_neverHalts c375M c375S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c375t_closed)⟩
noncomputable def c376M : Machine 4 := unpackMachine4 1181188637
noncomputable def c376tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfcc033303ccc03c30000c030303c0c0fc30
noncomputable def c376tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfcf03c3c0ccf0fff03c3c0fcf03cfc0303c
noncomputable def c376tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65328) c376tll c376tlr
noncomputable def c376trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x333400cd0c334000d030c400f1033c40c0d
noncomputable def c376trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30cc030e03c3803020cf343fcd0000800c2
noncomputable def c376tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15565) c376trl c376trr
noncomputable def c376t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49) c376tl c376tr
noncomputable def c376S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c376t⟩
theorem c376tll_closed : every (GhostNGram.checkLocal c376M c376S 2) c376tll.values = true := by
  decide +kernel
theorem c376tlr_closed : every (GhostNGram.checkLocal c376M c376S 2) c376tlr.values = true := by
  decide +kernel
theorem c376tl_closed : every (GhostNGram.checkLocal c376M c376S 2) c376tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65328) c376tll c376tlr (by decide +kernel) c376tll_closed c376tlr_closed
theorem c376trl_closed : every (GhostNGram.checkLocal c376M c376S 2) c376trl.values = true := by
  decide +kernel
theorem c376trr_closed : every (GhostNGram.checkLocal c376M c376S 2) c376trr.values = true := by
  decide +kernel
theorem c376tr_closed : every (GhostNGram.checkLocal c376M c376S 2) c376tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15565) c376trl c376trr (by decide +kernel) c376trl_closed c376trr_closed
theorem c376t_closed : every (GhostNGram.checkLocal c376M c376S 2) c376t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49) c376tl c376tr (by decide +kernel) c376tl_closed c376tr_closed
noncomputable def c376 : VerifiedNonhalting4 := ⟨c376M,
  GhostNGram.check_neverHalts c376M c376S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c376t_closed)⟩
noncomputable def c377M : Machine 4 := unpackMachine4 1181348637
noncomputable def c377t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc380330308ccd3f3400e3cf3ff030f3f3000c3c30f3c00f1
noncomputable def c377S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c377t⟩
theorem c377t_closed : every (GhostNGram.checkLocal c377M c377S 1) c377t.values = true := by
  decide +kernel
noncomputable def c377 : VerifiedNonhalting4 := ⟨c377M,
  GhostNGram.check_neverHalts c377M c377S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c377t_closed)⟩
noncomputable def c378M : Machine 4 := unpackMachine4 1181828637
noncomputable def c378t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc380333f340f133340c230f3cf0ffc033000c3c30fcc0f3c
noncomputable def c378S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c378t⟩
theorem c378t_closed : every (GhostNGram.checkLocal c378M c378S 1) c378t.values = true := by
  decide +kernel
noncomputable def c378 : VerifiedNonhalting4 := ⟨c378M,
  GhostNGram.check_neverHalts c378M c378S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c378t_closed)⟩
noncomputable def c379M : Machine 4 := unpackMachine4 1181988637
noncomputable def c379tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3c3cf3cf03fc3ff03cc3f3000c0c30f0c0cf0
noncomputable def c379tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc302030830e33343cd0cc40f10334fcd
noncomputable def c379t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 49) c379tl c379tr
noncomputable def c379S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c379t⟩
theorem c379tl_closed : every (GhostNGram.checkLocal c379M c379S 1) c379tl.values = true := by
  decide +kernel
theorem c379tr_closed : every (GhostNGram.checkLocal c379M c379S 1) c379tr.values = true := by
  decide +kernel
theorem c379t_closed : every (GhostNGram.checkLocal c379M c379S 1) c379t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 49) c379tl c379tr (by decide +kernel) c379tl_closed c379tr_closed
noncomputable def c379 : VerifiedNonhalting4 := ⟨c379M,
  GhostNGram.check_neverHalts c379M c379S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c379t_closed)⟩
noncomputable def c380M : Machine 4 := unpackMachine4 1182148637
noncomputable def c380t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33030830e0008ccd3f343023cf3ff030f3f3000c3c30f3c00f1
noncomputable def c380S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c380t⟩
theorem c380t_closed : every (GhostNGram.checkLocal c380M c380S 1) c380t.values = true := by
  decide +kernel
noncomputable def c380 : VerifiedNonhalting4 := ⟨c380M,
  GhostNGram.check_neverHalts c380M c380S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c380t_closed)⟩
noncomputable def c381M : Machine 4 := unpackMachine4 1182308637
noncomputable def c381t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcc3330308ccd3f3430e3cf3ff030f3f3000c3c30f3c00f1
noncomputable def c381S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c381t⟩
theorem c381t_closed : every (GhostNGram.checkLocal c381M c381S 1) c381t.values = true := by
  decide +kernel
noncomputable def c381 : VerifiedNonhalting4 := ⟨c381M,
  GhostNGram.check_neverHalts c381M c381S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c381t_closed)⟩
noncomputable def c382M : Machine 4 := unpackMachine4 1182628637
noncomputable def c382t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30e00ccfcd03c4ccd03cbff030f3f3000c3c30f3c0f3c
noncomputable def c382S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c382t⟩
theorem c382t_closed : every (GhostNGram.checkLocal c382M c382S 1) c382t.values = true := by
  decide +kernel
noncomputable def c382 : VerifiedNonhalting4 := ⟨c382M,
  GhostNGram.check_neverHalts c382M c382S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c382t_closed)⟩
noncomputable def c383M : Machine 4 := unpackMachine4 1182788637
noncomputable def c383t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcc00e0c38fcd3c34ccd03c80f130f0f3cf3c0030f0c3f30ffc0c0d
noncomputable def c383S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c383t⟩
theorem c383t_closed : every (GhostNGram.checkLocal c383M c383S 1) c383t.values = true := by
  decide +kernel
noncomputable def c383 : VerifiedNonhalting4 := ⟨c383M,
  GhostNGram.check_neverHalts c383M c383S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c383t_closed)⟩
noncomputable def c384M : Machine 4 := unpackMachine4 1183748637
noncomputable def c384t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc3803303c8ccd3f343f23cf3ff030f3f3000c3c30f3c00f1
noncomputable def c384S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c384t⟩
theorem c384t_closed : every (GhostNGram.checkLocal c384M c384S 1) c384t.values = true := by
  decide +kernel
noncomputable def c384 : VerifiedNonhalting4 := ⟨c384M,
  GhostNGram.check_neverHalts c384M c384S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c384t_closed)⟩
noncomputable def c385M : Machine 4 := unpackMachine4 1183908637
noncomputable def c385t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f30c3803303c8ccd3f343f23cf3ff030f3f3000c3c30f3c00f1
noncomputable def c385S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c385t⟩
theorem c385t_closed : every (GhostNGram.checkLocal c385M c385S 1) c385t.values = true := by
  decide +kernel
noncomputable def c385 : VerifiedNonhalting4 := ⟨c385M,
  GhostNGram.check_neverHalts c385M c385S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c385t_closed)⟩
noncomputable def c386M : Machine 4 := unpackMachine4 1244868637
noncomputable def c386t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cc3f30c38ccd3f340333cf3ff030f3f3000c3c30f3c00f1
noncomputable def c386S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c386t⟩
theorem c386t_closed : every (GhostNGram.checkLocal c386M c386S 1) c386t.values = true := by
  decide +kernel
noncomputable def c386 : VerifiedNonhalting4 := ⟨c386M,
  GhostNGram.check_neverHalts c386M c386S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c386t_closed)⟩
noncomputable def c387M : Machine 4 := unpackMachine4 227908637
noncomputable def c387tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfff00f1f3f3c3c33f0ffcffc3cf03fc3c3000c0c3033c0c3c
noncomputable def c387tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30c3c303f8f3efcf83fe00fbfcd0c083cd3337ccd3f3433e
noncomputable def c387t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c387tl c387tr
noncomputable def c387S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c387t⟩
theorem c387tl_closed : every (GhostNGram.checkLocal c387M c387S 1) c387tl.values = true := by
  decide +kernel
theorem c387tr_closed : every (GhostNGram.checkLocal c387M c387S 1) c387tr.values = true := by
  decide +kernel
theorem c387t_closed : every (GhostNGram.checkLocal c387M c387S 1) c387t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c387tl c387tr (by decide +kernel) c387tl_closed c387tr_closed
noncomputable def c387 : VerifiedNonhalting4 := ⟨c387M,
  GhostNGram.check_neverHalts c387M c387S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c387t_closed)⟩
noncomputable def c388M : Machine 4 := unpackMachine4 611908637
noncomputable def c388tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3c3fc3ff030f0cf000c3c30fcc3cf0
noncomputable def c388tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3000c303030c30233343cd3f3433e
noncomputable def c388t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c388tl c388tr
noncomputable def c388S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c388t⟩
theorem c388tl_closed : every (GhostNGram.checkLocal c388M c388S 1) c388tl.values = true := by
  decide +kernel
theorem c388tr_closed : every (GhostNGram.checkLocal c388M c388S 1) c388tr.values = true := by
  decide +kernel
theorem c388t_closed : every (GhostNGram.checkLocal c388M c388S 1) c388t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c388tl c388tr (by decide +kernel) c388tl_closed c388tr_closed
noncomputable def c388 : VerifiedNonhalting4 := ⟨c388M,
  GhostNGram.check_neverHalts c388M c388S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c388t_closed)⟩
noncomputable def c389M : Machine 4 := unpackMachine4 867908637
noncomputable def c389tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c4ccdf0f3cfcfff0ff0ffc0cf000c3c30f3c0c3c
noncomputable def c389tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cc3f3fcf8cfe3ff8c3e0cfbfcd0f34fcd0c08f3e
noncomputable def c389t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c389tl c389tr
noncomputable def c389S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c389t⟩
theorem c389tl_closed : every (GhostNGram.checkLocal c389M c389S 1) c389tl.values = true := by
  decide +kernel
theorem c389tr_closed : every (GhostNGram.checkLocal c389M c389S 1) c389tr.values = true := by
  decide +kernel
theorem c389t_closed : every (GhostNGram.checkLocal c389M c389S 1) c389t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c389tl c389tr (by decide +kernel) c389tl_closed c389tr_closed
noncomputable def c389 : VerifiedNonhalting4 := ⟨c389M,
  GhostNGram.check_neverHalts c389M c389S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c389t_closed)⟩
noncomputable def c390M : Machine 4 := unpackMachine4 1251908637
noncomputable def c390t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cc3f30f343020cf8c3c03c4cf000c3c303fc0ccd
noncomputable def c390S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c390t⟩
theorem c390t_closed : every (GhostNGram.checkLocal c390M c390S 1) c390t.values = true := by
  decide +kernel
noncomputable def c390 : VerifiedNonhalting4 := ⟨c390M,
  GhostNGram.check_neverHalts c390M c390S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c390t_closed)⟩
noncomputable def c391M : Machine 4 := unpackMachine4 100708637
noncomputable def c391tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffc3cf03fc3f3000c3c300cc0cf0
noncomputable def c391tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3020cf83cd3cf00f13334fcd
noncomputable def c391t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3132) c391tl c391tr
noncomputable def c391S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c391t⟩
theorem c391tl_closed : every (GhostNGram.checkLocal c391M c391S 1) c391tl.values = true := by
  decide +kernel
theorem c391tr_closed : every (GhostNGram.checkLocal c391M c391S 1) c391tr.values = true := by
  decide +kernel
theorem c391t_closed : every (GhostNGram.checkLocal c391M c391S 1) c391t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3132) c391tl c391tr (by decide +kernel) c391tl_closed c391tr_closed
noncomputable def c391 : VerifiedNonhalting4 := ⟨c391M,
  GhostNGram.check_neverHalts c391M c391S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c391t_closed)⟩
noncomputable def c392M : Machine 4 := unpackMachine4 164708637
noncomputable def c392tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30f3cf03fc3ff03cc3f3000c0c30f0c0cf0
noncomputable def c392tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfcd0c0833e0334ccd00c433103c43cd
noncomputable def c392t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3900) c392tl c392tr
noncomputable def c392S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c392t⟩
theorem c392tl_closed : every (GhostNGram.checkLocal c392M c392S 1) c392tl.values = true := by
  decide +kernel
theorem c392tr_closed : every (GhostNGram.checkLocal c392M c392S 1) c392tr.values = true := by
  decide +kernel
theorem c392t_closed : every (GhostNGram.checkLocal c392M c392S 1) c392t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3900) c392tl c392tr (by decide +kernel) c392tl_closed c392tr_closed
noncomputable def c392 : VerifiedNonhalting4 := ⟨c392M,
  GhostNGram.check_neverHalts c392M c392S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c392t_closed)⟩
noncomputable def c393M : Machine 4 := unpackMachine4 228708637
noncomputable def c393tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30f0ff0ffc0cf000c3c30fcc3cf0
noncomputable def c393tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3020cf8fcd03c4ccd0f34002
noncomputable def c393t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3900) c393tl c393tr
noncomputable def c393S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c393t⟩
theorem c393tl_closed : every (GhostNGram.checkLocal c393M c393S 1) c393tl.values = true := by
  decide +kernel
theorem c393tr_closed : every (GhostNGram.checkLocal c393M c393S 1) c393tr.values = true := by
  decide +kernel
theorem c393t_closed : every (GhostNGram.checkLocal c393M c393S 1) c393t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3900) c393tl c393tr (by decide +kernel) c393tl_closed c393tr_closed
noncomputable def c393 : VerifiedNonhalting4 := ⟨c393M,
  GhostNGram.check_neverHalts c393M c393S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c393t_closed)⟩
noncomputable def c394M : Machine 4 := unpackMachine4 420708637
noncomputable def c394t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3020cf83cd03c4ccd3f34c3c3fc3ff033c0030f0c3f30f3c0f3c
noncomputable def c394S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c394t⟩
theorem c394t_closed : every (GhostNGram.checkLocal c394M c394S 1) c394t.values = true := by
  decide +kernel
noncomputable def c394 : VerifiedNonhalting4 := ⟨c394M,
  GhostNGram.check_neverHalts c394M c394S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c394t_closed)⟩
noncomputable def c395M : Machine 4 := unpackMachine4 484708637
noncomputable def c395tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30f3cf03fc3ff03cc3f3000c0c30f0c0cf0
noncomputable def c395tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f343020cf8ccd00c40f103343cd
noncomputable def c395t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3900) c395tl c395tr
noncomputable def c395S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c395t⟩
theorem c395tl_closed : every (GhostNGram.checkLocal c395M c395S 1) c395tl.values = true := by
  decide +kernel
theorem c395tr_closed : every (GhostNGram.checkLocal c395M c395S 1) c395tr.values = true := by
  decide +kernel
theorem c395t_closed : every (GhostNGram.checkLocal c395M c395S 1) c395t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3900) c395tl c395tr (by decide +kernel) c395tl_closed c395tr_closed
noncomputable def c395 : VerifiedNonhalting4 := ⟨c395M,
  GhostNGram.check_neverHalts c395M c395S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c395t_closed)⟩
noncomputable def c396M : Machine 4 := unpackMachine4 548708637
noncomputable def c396tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30f0ff0ffc0cf000c3c30fcc3cf0
noncomputable def c396tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3020cf8fcd03c4ccd0f34002
noncomputable def c396t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3900) c396tl c396tr
noncomputable def c396S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c396t⟩
theorem c396tl_closed : every (GhostNGram.checkLocal c396M c396S 1) c396tl.values = true := by
  decide +kernel
theorem c396tr_closed : every (GhostNGram.checkLocal c396M c396S 1) c396tr.values = true := by
  decide +kernel
theorem c396t_closed : every (GhostNGram.checkLocal c396M c396S 1) c396t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3900) c396tl c396tr (by decide +kernel) c396tl_closed c396tr_closed
noncomputable def c396 : VerifiedNonhalting4 := ⟨c396M,
  GhostNGram.check_neverHalts c396M c396S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c396t_closed)⟩
noncomputable def c397M : Machine 4 := unpackMachine4 612708637
noncomputable def c397t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3020cf83cd03c4ccd3f34c3c3fc3ff033c0030f0c3f30f3c0f3c
noncomputable def c397S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c397t⟩
theorem c397t_closed : every (GhostNGram.checkLocal c397M c397S 1) c397t.values = true := by
  decide +kernel
noncomputable def c397 : VerifiedNonhalting4 := ⟨c397M,
  GhostNGram.check_neverHalts c397M c397S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c397t_closed)⟩
noncomputable def c398M : Machine 4 := unpackMachine4 740708637
noncomputable def c398tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff033c3cf03fc0f3000c0c30f0c3f30
noncomputable def c398tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x333f343020cf8ccd3cf00f103343cd
noncomputable def c398t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3132) c398tl c398tr
noncomputable def c398S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c398t⟩
theorem c398tl_closed : every (GhostNGram.checkLocal c398M c398S 1) c398tl.values = true := by
  decide +kernel
theorem c398tr_closed : every (GhostNGram.checkLocal c398M c398S 1) c398tr.values = true := by
  decide +kernel
theorem c398t_closed : every (GhostNGram.checkLocal c398M c398S 1) c398t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3132) c398tl c398tr (by decide +kernel) c398tl_closed c398tr_closed
noncomputable def c398 : VerifiedNonhalting4 := ⟨c398M,
  GhostNGram.check_neverHalts c398M c398S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c398t_closed)⟩
noncomputable def c399M : Machine 4 := unpackMachine4 804708637
noncomputable def c399tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3c3fc3ff030f0cf000c3c30fcc3cf0
noncomputable def c399tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc3020cf83cd3cc40f13334fcd
noncomputable def c399t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3121) c399tl c399tr
noncomputable def c399S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c399t⟩
theorem c399tl_closed : every (GhostNGram.checkLocal c399M c399S 1) c399tl.values = true := by
  decide +kernel
theorem c399tr_closed : every (GhostNGram.checkLocal c399M c399S 1) c399tr.values = true := by
  decide +kernel
theorem c399t_closed : every (GhostNGram.checkLocal c399M c399S 1) c399t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3121) c399tl c399tr (by decide +kernel) c399tl_closed c399tr_closed
noncomputable def c399 : VerifiedNonhalting4 := ⟨c399M,
  GhostNGram.check_neverHalts c399M c399S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c399t_closed)⟩
noncomputable def c400M : Machine 4 := unpackMachine4 1060708637
noncomputable def c400tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33f3cfc3cf0c3cf0f3f3c3fc0cf0f3c3f3000c3c3003c3ff0
noncomputable def c400tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f3e00cc33eff343023cfbccd0f343f1fff00f13334fcd
noncomputable def c400t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4092) c400tl c400tr
noncomputable def c400S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c400t⟩
theorem c400tl_closed : every (GhostNGram.checkLocal c400M c400S 1) c400tl.values = true := by
  decide +kernel
theorem c400tr_closed : every (GhostNGram.checkLocal c400M c400S 1) c400tr.values = true := by
  decide +kernel
theorem c400t_closed : every (GhostNGram.checkLocal c400M c400S 1) c400t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4092) c400tl c400tr (by decide +kernel) c400tl_closed c400tr_closed
noncomputable def c400 : VerifiedNonhalting4 := ⟨c400M,
  GhostNGram.check_neverHalts c400M c400S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c400t_closed)⟩
noncomputable def c401M : Machine 4 := unpackMachine4 1124708637
noncomputable def c401t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcc3020cf83cd03c4ccd3f34c3c3fc3ff033c0030f0c3f30f3c0f3c
noncomputable def c401S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c401t⟩
theorem c401t_closed : every (GhostNGram.checkLocal c401M c401S 1) c401t.values = true := by
  decide +kernel
noncomputable def c401 : VerifiedNonhalting4 := ⟨c401M,
  GhostNGram.check_neverHalts c401M c401S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c401t_closed)⟩
noncomputable def c402M : Machine 4 := unpackMachine4 1188708637
noncomputable def c402tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3c3fc3ff030f0cf000c3c30fcc3cf0
noncomputable def c402tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xccc33e00cc30233343cd3f340c2
noncomputable def c402t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c402tl c402tr
noncomputable def c402S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c402t⟩
theorem c402tl_closed : every (GhostNGram.checkLocal c402M c402S 1) c402tl.values = true := by
  decide +kernel
theorem c402tr_closed : every (GhostNGram.checkLocal c402M c402S 1) c402tr.values = true := by
  decide +kernel
theorem c402t_closed : every (GhostNGram.checkLocal c402M c402S 1) c402t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c402tl c402tr (by decide +kernel) c402tl_closed c402tr_closed
noncomputable def c402 : VerifiedNonhalting4 := ⟨c402M,
  GhostNGram.check_neverHalts c402M c402S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c402t_closed)⟩
noncomputable def c403M : Machine 4 := unpackMachine4 1252708637
noncomputable def c403tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3c3fc3ff030f0cf000c3c30fcc3cf0
noncomputable def c403tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcc03303cc30233343cd3f3433e
noncomputable def c403t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c403tl c403tr
noncomputable def c403S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c403t⟩
theorem c403tl_closed : every (GhostNGram.checkLocal c403M c403S 1) c403tl.values = true := by
  decide +kernel
theorem c403tr_closed : every (GhostNGram.checkLocal c403M c403S 1) c403tr.values = true := by
  decide +kernel
theorem c403t_closed : every (GhostNGram.checkLocal c403M c403S 1) c403t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c403tl c403tr (by decide +kernel) c403tl_closed c403tr_closed
noncomputable def c403 : VerifiedNonhalting4 := ⟨c403M,
  GhostNGram.check_neverHalts c403M c403S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c403t_closed)⟩
noncomputable def c404M : Machine 4 := unpackMachine4 229508637
noncomputable def c404tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3c3fc3ff030f0cf000c0c30f0c3cf0
noncomputable def c404tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccd03370cd33340f1f3f0ffcfff30f1
noncomputable def c404tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3324) c404tll c404tlr
noncomputable def c404trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33e3ccbf32c0f8332cf34fcdff37332
noncomputable def c404trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff0fcc33f0f3fe3cfbf3ec3f8cc3
noncomputable def c404tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13118) c404trl c404trr
noncomputable def c404t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c404tl c404tr
noncomputable def c404S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c404t⟩
theorem c404tll_closed : every (GhostNGram.checkLocal c404M c404S 1) c404tll.values = true := by
  decide +kernel
theorem c404tlr_closed : every (GhostNGram.checkLocal c404M c404S 1) c404tlr.values = true := by
  decide +kernel
theorem c404tl_closed : every (GhostNGram.checkLocal c404M c404S 1) c404tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3324) c404tll c404tlr (by decide +kernel) c404tll_closed c404tlr_closed
theorem c404trl_closed : every (GhostNGram.checkLocal c404M c404S 1) c404trl.values = true := by
  decide +kernel
theorem c404trr_closed : every (GhostNGram.checkLocal c404M c404S 1) c404trr.values = true := by
  decide +kernel
theorem c404tr_closed : every (GhostNGram.checkLocal c404M c404S 1) c404tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13118) c404trl c404trr (by decide +kernel) c404trl_closed c404trr_closed
theorem c404t_closed : every (GhostNGram.checkLocal c404M c404S 1) c404t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c404tl c404tr (by decide +kernel) c404tl_closed c404tr_closed
noncomputable def c404 : VerifiedNonhalting4 := ⟨c404M,
  GhostNGram.check_neverHalts c404M c404S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c404t_closed)⟩
noncomputable def c405M : Machine 4 := unpackMachine4 869508637
noncomputable def c405tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c4ccdf0f3cfcfff0ff0ffc0cf000c3c30f3c0c3c
noncomputable def c405tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ccff3fcfbcfefffbc3e0cfbfcd0f34fcd0cc8f3e
noncomputable def c405t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c405tl c405tr
noncomputable def c405S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c405t⟩
theorem c405tl_closed : every (GhostNGram.checkLocal c405M c405S 1) c405tl.values = true := by
  decide +kernel
theorem c405tr_closed : every (GhostNGram.checkLocal c405M c405S 1) c405tr.values = true := by
  decide +kernel
theorem c405t_closed : every (GhostNGram.checkLocal c405M c405S 1) c405t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c405tl c405tr (by decide +kernel) c405tl_closed c405tr_closed
noncomputable def c405 : VerifiedNonhalting4 := ⟨c405M,
  GhostNGram.check_neverHalts c405M c405S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c405t_closed)⟩
noncomputable def c406M : Machine 4 := unpackMachine4 102308637
noncomputable def c406tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3cf03fc3ff03cc3f3000c0c30f0c0cf0
noncomputable def c406tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30cfcd0cc833e0334ccd0cf0f3c03c43cd
noncomputable def c406t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3132) c406tl c406tr
noncomputable def c406S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c406t⟩
theorem c406tl_closed : every (GhostNGram.checkLocal c406M c406S 1) c406tl.values = true := by
  decide +kernel
theorem c406tr_closed : every (GhostNGram.checkLocal c406M c406S 1) c406tr.values = true := by
  decide +kernel
theorem c406t_closed : every (GhostNGram.checkLocal c406M c406S 1) c406t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3132) c406tl c406tr (by decide +kernel) c406tl_closed c406tr_closed
noncomputable def c406 : VerifiedNonhalting4 := ⟨c406M,
  GhostNGram.check_neverHalts c406M c406S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c406t_closed)⟩
noncomputable def c407M : Machine 4 := unpackMachine4 166308637
noncomputable def c407tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3c3fc3ff030f0cf000c3c30fcc3cf0
noncomputable def c407tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc300c83320cf83cd003430d3334fcd
noncomputable def c407t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c407tl c407tr
noncomputable def c407S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c407t⟩
theorem c407tl_closed : every (GhostNGram.checkLocal c407M c407S 1) c407tl.values = true := by
  decide +kernel
theorem c407tr_closed : every (GhostNGram.checkLocal c407M c407S 1) c407tr.values = true := by
  decide +kernel
theorem c407t_closed : every (GhostNGram.checkLocal c407M c407S 1) c407t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c407tl c407tr (by decide +kernel) c407tl_closed c407tr_closed
noncomputable def c407 : VerifiedNonhalting4 := ⟨c407M,
  GhostNGram.check_neverHalts c407M c407S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c407t_closed)⟩
noncomputable def c408M : Machine 4 := unpackMachine4 230308637
noncomputable def c408tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30f3cf03fc3ff03cc3f3000c0c30f0c0cf0
noncomputable def c408tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc30cc803e0cf83cd03c40cd3334fcd
noncomputable def c408t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3900) c408tl c408tr
noncomputable def c408S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c408t⟩
theorem c408tl_closed : every (GhostNGram.checkLocal c408M c408S 1) c408tl.values = true := by
  decide +kernel
theorem c408tr_closed : every (GhostNGram.checkLocal c408M c408S 1) c408tr.values = true := by
  decide +kernel
theorem c408t_closed : every (GhostNGram.checkLocal c408M c408S 1) c408t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3900) c408tl c408tr (by decide +kernel) c408tl_closed c408tr_closed
noncomputable def c408 : VerifiedNonhalting4 := ⟨c408M,
  GhostNGram.check_neverHalts c408M c408S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c408t_closed)⟩
noncomputable def c409M : Machine 4 := unpackMachine4 422308637
noncomputable def c409tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffc3cf03fc3f3000c3c300cc0cf0
noncomputable def c409tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30c3320cf83cd3cf00f13334fcd
noncomputable def c409t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3132) c409tl c409tr
noncomputable def c409S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c409t⟩
theorem c409tl_closed : every (GhostNGram.checkLocal c409M c409S 1) c409tl.values = true := by
  decide +kernel
theorem c409tr_closed : every (GhostNGram.checkLocal c409M c409S 1) c409tr.values = true := by
  decide +kernel
theorem c409t_closed : every (GhostNGram.checkLocal c409M c409S 1) c409t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3132) c409tl c409tr (by decide +kernel) c409tl_closed c409tr_closed
noncomputable def c409 : VerifiedNonhalting4 := ⟨c409M,
  GhostNGram.check_neverHalts c409M c409S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c409t_closed)⟩
noncomputable def c410M : Machine 4 := unpackMachine4 486308637
noncomputable def c410tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30f0ff0ffc0cf000c3c30fcc3cf0
noncomputable def c410tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30c3320cf83cd0cc40f13334fcd
noncomputable def c410t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3900) c410tl c410tr
noncomputable def c410S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c410t⟩
theorem c410tl_closed : every (GhostNGram.checkLocal c410M c410S 1) c410tl.values = true := by
  decide +kernel
theorem c410tr_closed : every (GhostNGram.checkLocal c410M c410S 1) c410tr.values = true := by
  decide +kernel
theorem c410t_closed : every (GhostNGram.checkLocal c410M c410S 1) c410t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3900) c410tl c410tr (by decide +kernel) c410tl_closed c410tr_closed
noncomputable def c410 : VerifiedNonhalting4 := ⟨c410M,
  GhostNGram.check_neverHalts c410M c410S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c410t_closed)⟩
noncomputable def c411M : Machine 4 := unpackMachine4 550308637
noncomputable def c411t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x30c3320cf83cd03c4ccd3f34c3c3fc3ff033c0030f0c3f30f3c0f3c
noncomputable def c411S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c411t⟩
theorem c411t_closed : every (GhostNGram.checkLocal c411M c411S 1) c411t.values = true := by
  decide +kernel
noncomputable def c411 : VerifiedNonhalting4 := ⟨c411M,
  GhostNGram.check_neverHalts c411M c411S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c411t_closed)⟩
noncomputable def c412M : Machine 4 := unpackMachine4 614308637
noncomputable def c412tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3c3fc3ff030f0cf000c3c30fcc3cf0
noncomputable def c412tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30c0030c0c33233343cd3f3433e
noncomputable def c412t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c412tl c412tr
noncomputable def c412S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c412t⟩
theorem c412tl_closed : every (GhostNGram.checkLocal c412M c412S 1) c412tl.values = true := by
  decide +kernel
theorem c412tr_closed : every (GhostNGram.checkLocal c412M c412S 1) c412tr.values = true := by
  decide +kernel
theorem c412t_closed : every (GhostNGram.checkLocal c412M c412S 1) c412t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c412tl c412tr (by decide +kernel) c412tl_closed c412tr_closed
noncomputable def c412 : VerifiedNonhalting4 := ⟨c412M,
  GhostNGram.check_neverHalts c412M c412S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c412t_closed)⟩
noncomputable def c413M : Machine 4 := unpackMachine4 742308637
noncomputable def c413t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3cc3320cf83cd03c4ccd3f34c3c3fc3ff033c0030f0c3f30f3c0f3c
noncomputable def c413S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c413t⟩
theorem c413t_closed : every (GhostNGram.checkLocal c413M c413S 1) c413t.values = true := by
  decide +kernel
noncomputable def c413 : VerifiedNonhalting4 := ⟨c413M,
  GhostNGram.check_neverHalts c413M c413S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c413t_closed)⟩
noncomputable def c414M : Machine 4 := unpackMachine4 806308637
noncomputable def c414tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3c3cf3cf03fc3ff03cc3f3000c0c30f0c0cf0
noncomputable def c414tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cc33200f833e33343cd3034f0d0334fcd
noncomputable def c414t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c414tl c414tr
noncomputable def c414S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c414t⟩
theorem c414tl_closed : every (GhostNGram.checkLocal c414M c414S 1) c414tl.values = true := by
  decide +kernel
theorem c414tr_closed : every (GhostNGram.checkLocal c414M c414S 1) c414tr.values = true := by
  decide +kernel
theorem c414t_closed : every (GhostNGram.checkLocal c414M c414S 1) c414t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c414tl c414tr (by decide +kernel) c414tl_closed c414tr_closed
noncomputable def c414 : VerifiedNonhalting4 := ⟨c414M,
  GhostNGram.check_neverHalts c414M c414S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c414t_closed)⟩
noncomputable def c415M : Machine 4 := unpackMachine4 870308637
noncomputable def c415tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3c3fc3ff030f0cf000c3c30fcc3cf0
noncomputable def c415tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cc33e3cf833233343cd3f34c3e
noncomputable def c415t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c415tl c415tr
noncomputable def c415S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c415t⟩
theorem c415tl_closed : every (GhostNGram.checkLocal c415M c415S 1) c415tl.values = true := by
  decide +kernel
theorem c415tr_closed : every (GhostNGram.checkLocal c415M c415S 1) c415tr.values = true := by
  decide +kernel
theorem c415t_closed : every (GhostNGram.checkLocal c415M c415S 1) c415t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c415tl c415tr (by decide +kernel) c415tl_closed c415tr_closed
noncomputable def c415 : VerifiedNonhalting4 := ⟨c415M,
  GhostNGram.check_neverHalts c415M c415S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c415t_closed)⟩
noncomputable def c416M : Machine 4 := unpackMachine4 1062308637
noncomputable def c416tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33f3cfc3cf0c3cf0f3f3c3fc3cf00fc3f3000c3c3033c3ff0
noncomputable def c416tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f3e03cc33eff343323cfbccd0f343f1fff00f13334fcd
noncomputable def c416t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4092) c416tl c416tr
noncomputable def c416S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c416t⟩
theorem c416tl_closed : every (GhostNGram.checkLocal c416M c416S 1) c416tl.values = true := by
  decide +kernel
theorem c416tr_closed : every (GhostNGram.checkLocal c416M c416S 1) c416tr.values = true := by
  decide +kernel
theorem c416t_closed : every (GhostNGram.checkLocal c416M c416S 1) c416t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4092) c416tl c416tr (by decide +kernel) c416tl_closed c416tr_closed
noncomputable def c416 : VerifiedNonhalting4 := ⟨c416M,
  GhostNGram.check_neverHalts c416M c416S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c416t_closed)⟩
noncomputable def c417M : Machine 4 := unpackMachine4 1126308637
noncomputable def c417tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfcf3f0f3c30f3c3cfcf3cf03fc3f3000c3c3033c3ff0
noncomputable def c417tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f3e03cc33eff343323cfbccd0f343f1fff00f13334fcd
noncomputable def c417t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4092) c417tl c417tr
noncomputable def c417S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c417t⟩
theorem c417tl_closed : every (GhostNGram.checkLocal c417M c417S 1) c417tl.values = true := by
  decide +kernel
theorem c417tr_closed : every (GhostNGram.checkLocal c417M c417S 1) c417tr.values = true := by
  decide +kernel
theorem c417t_closed : every (GhostNGram.checkLocal c417M c417S 1) c417t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4092) c417tl c417tr (by decide +kernel) c417tl_closed c417tr_closed
noncomputable def c417 : VerifiedNonhalting4 := ⟨c417M,
  GhostNGram.check_neverHalts c417M c417S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c417t_closed)⟩
noncomputable def c418M : Machine 4 := unpackMachine4 1190308637
noncomputable def c418tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3c3fc3ff030f0cf000c3c30fcc3cf0
noncomputable def c418tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcc33e03cc33233343cd3f343f2
noncomputable def c418t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c418tl c418tr
noncomputable def c418S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c418t⟩
theorem c418tl_closed : every (GhostNGram.checkLocal c418M c418S 1) c418tl.values = true := by
  decide +kernel
theorem c418tr_closed : every (GhostNGram.checkLocal c418M c418S 1) c418tr.values = true := by
  decide +kernel
theorem c418t_closed : every (GhostNGram.checkLocal c418M c418S 1) c418t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c418tl c418tr (by decide +kernel) c418tl_closed c418tr_closed
noncomputable def c418 : VerifiedNonhalting4 := ⟨c418M,
  GhostNGram.check_neverHalts c418M c418S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c418t_closed)⟩
noncomputable def c419M : Machine 4 := unpackMachine4 1254308637
noncomputable def c419tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30f0ff0ffc0cf000c3c30fcc3cf0
noncomputable def c419tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcc33e03ccfcd03c4ccd0f34332
noncomputable def c419t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3900) c419tl c419tr
noncomputable def c419S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c419t⟩
theorem c419tl_closed : every (GhostNGram.checkLocal c419M c419S 1) c419tl.values = true := by
  decide +kernel
theorem c419tr_closed : every (GhostNGram.checkLocal c419M c419S 1) c419tr.values = true := by
  decide +kernel
theorem c419t_closed : every (GhostNGram.checkLocal c419M c419S 1) c419t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3900) c419tl c419tr (by decide +kernel) c419tl_closed c419tr_closed
noncomputable def c419 : VerifiedNonhalting4 := ⟨c419M,
  GhostNGram.check_neverHalts c419M c419S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c419t_closed)⟩
noncomputable def c420M : Machine 4 := unpackMachine4 38468637
noncomputable def c420t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cfbf3e3337ccd0cf80f133c4c3c00c3c30f0f3cf1
noncomputable def c420S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c420t⟩
theorem c420t_closed : every (GhostNGram.checkLocal c420M c420S 1) c420t.values = true := by
  decide +kernel
noncomputable def c420 : VerifiedNonhalting4 := ⟨c420M,
  GhostNGram.check_neverHalts c420M c420S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c420t_closed)⟩
noncomputable def c421M : Machine 4 := unpackMachine4 1322308637
noncomputable def c421t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc03ccc20cfb33e03c70f100c3c3030f0ccd
noncomputable def c421S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c421t⟩
theorem c421t_closed : every (GhostNGram.checkLocal c421M c421S 1) c421t.values = true := by
  decide +kernel
noncomputable def c421 : VerifiedNonhalting4 := ⟨c421M,
  GhostNGram.check_neverHalts c421M c421S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c421t_closed)⟩
noncomputable def c422M : Machine 4 := unpackMachine4 9002308637
noncomputable def c422t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300f3334cc20cf8c3100c3c3030f00f1
noncomputable def c422S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c422t⟩
theorem c422t_closed : every (GhostNGram.checkLocal c422M c422S 1) c422t.values = true := by
  decide +kernel
noncomputable def c422 : VerifiedNonhalting4 := ⟨c422M,
  GhostNGram.check_neverHalts c422M c422S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c422t_closed)⟩
noncomputable def c423M : Machine 4 := unpackMachine4 15402308637
noncomputable def c423t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x333ec0fcccd330833e30c40f100c3c3030f30f1
noncomputable def c423S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c423t⟩
theorem c423t_closed : every (GhostNGram.checkLocal c423M c423S 1) c423t.values = true := by
  decide +kernel
noncomputable def c423 : VerifiedNonhalting4 := ⟨c423M,
  GhostNGram.check_neverHalts c423M c423S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c423t_closed)⟩
noncomputable def c424M : Machine 4 := unpackMachine4 21802308637
noncomputable def c424t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x303f3cfbf3ef30bccd330833ef3c40f133c4c3c00c3c30f0f0ccd
noncomputable def c424S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c424t⟩
theorem c424t_closed : every (GhostNGram.checkLocal c424M c424S 1) c424t.values = true := by
  decide +kernel
noncomputable def c424 : VerifiedNonhalting4 := ⟨c424M,
  GhostNGram.check_neverHalts c424M c424S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c424t_closed)⟩
noncomputable def c425M : Machine 4 := unpackMachine4 23082308637
noncomputable def c425t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0fccc20cf80f100c3c3030f0ccd
noncomputable def c425S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c425t⟩
theorem c425t_closed : every (GhostNGram.checkLocal c425M c425S 1) c425t.values = true := by
  decide +kernel
noncomputable def c425 : VerifiedNonhalting4 := ⟨c425M,
  GhostNGram.check_neverHalts c425M c425S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c425t_closed)⟩
noncomputable def c426M : Machine 4 := unpackMachine4 1323108637
noncomputable def c426tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f13fc4cfcf3f00f1c3c0c3c00c3c3003c3c3c
noncomputable def c426tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc3ff3e0c3cf0ff30833e3337ccd3308f3e
noncomputable def c426t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c426tl c426tr
noncomputable def c426S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c426t⟩
theorem c426tl_closed : every (GhostNGram.checkLocal c426M c426S 1) c426tl.values = true := by
  decide +kernel
theorem c426tr_closed : every (GhostNGram.checkLocal c426M c426S 1) c426tr.values = true := by
  decide +kernel
theorem c426t_closed : every (GhostNGram.checkLocal c426M c426S 1) c426t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c426tl c426tr (by decide +kernel) c426tl_closed c426tr_closed
noncomputable def c426 : VerifiedNonhalting4 := ⟨c426M,
  GhostNGram.check_neverHalts c426M c426S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c426t_closed)⟩
noncomputable def c427M : Machine 4 := unpackMachine4 2603108637
noncomputable def c427t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3ccc20cf80f100c3c3030f0ccd
noncomputable def c427S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c427t⟩
theorem c427t_closed : every (GhostNGram.checkLocal c427M c427S 1) c427t.values = true := by
  decide +kernel
noncomputable def c427 : VerifiedNonhalting4 := ⟨c427M,
  GhostNGram.check_neverHalts c427M c427S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c427t_closed)⟩
noncomputable def c428M : Machine 4 := unpackMachine4 7723108637
noncomputable def c428t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcf830f3308ccd3f34fc23cf3ff030f3f3000c3c30f3c00f1
noncomputable def c428S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c428t⟩
theorem c428t_closed : every (GhostNGram.checkLocal c428M c428S 1) c428t.values = true := by
  decide +kernel
noncomputable def c428 : VerifiedNonhalting4 := ⟨c428M,
  GhostNGram.check_neverHalts c428M c428S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c428t_closed)⟩
noncomputable def c429M : Machine 4 := unpackMachine4 15403108637
noncomputable def c429tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3334cf1f3c7c3c00c3c3030f00f1
noncomputable def c429tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcfc33f3cfcf3e330bcc20cfbf3e
noncomputable def c429t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c429tl c429tr
noncomputable def c429S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c429t⟩
theorem c429tl_closed : every (GhostNGram.checkLocal c429M c429S 1) c429tl.values = true := by
  decide +kernel
theorem c429tr_closed : every (GhostNGram.checkLocal c429M c429S 1) c429tr.values = true := by
  decide +kernel
theorem c429t_closed : every (GhostNGram.checkLocal c429M c429S 1) c429t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c429tl c429tr (by decide +kernel) c429tl_closed c429tr_closed
noncomputable def c429 : VerifiedNonhalting4 := ⟨c429M,
  GhostNGram.check_neverHalts c429M c429S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c429t_closed)⟩
noncomputable def c430M : Machine 4 := unpackMachine4 16683108637
noncomputable def c430t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfccc20cf80f100c3c3030f0ccd
noncomputable def c430S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c430t⟩
theorem c430t_closed : every (GhostNGram.checkLocal c430M c430S 1) c430t.values = true := by
  decide +kernel
noncomputable def c430 : VerifiedNonhalting4 := ⟨c430M,
  GhostNGram.check_neverHalts c430M c430S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c430t_closed)⟩
noncomputable def c431M : Machine 4 := unpackMachine4 20523108637
noncomputable def c431tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ffcf3f0ffc03f0f3cfcf0cfc30f3cf0ffc3f3000c3c3003c3c3c
noncomputable def c431tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f3f0cfcf3f3cfbfc20cfbf3ef30bfcd330bccd0fc4ccd3f34fc2
noncomputable def c431t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c431tl c431tr
noncomputable def c431S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c431t⟩
theorem c431tl_closed : every (GhostNGram.checkLocal c431M c431S 1) c431tl.values = true := by
  decide +kernel
theorem c431tr_closed : every (GhostNGram.checkLocal c431M c431S 1) c431tr.values = true := by
  decide +kernel
theorem c431t_closed : every (GhostNGram.checkLocal c431M c431S 1) c431t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c431tl c431tr (by decide +kernel) c431tl_closed c431tr_closed
noncomputable def c431 : VerifiedNonhalting4 := ⟨c431M,
  GhostNGram.check_neverHalts c431M c431S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c431t_closed)⟩
noncomputable def c432M : Machine 4 := unpackMachine4 21803108637
noncomputable def c432t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcf833f3308ccd3f34fc23cf3ff030f3f3000c3c30f3c00f1
noncomputable def c432S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c432t⟩
theorem c432t_closed : every (GhostNGram.checkLocal c432M c432S 1) c432t.values = true := by
  decide +kernel
noncomputable def c432 : VerifiedNonhalting4 := ⟨c432M,
  GhostNGram.check_neverHalts c432M c432S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c432t_closed)⟩
noncomputable def c433M : Machine 4 := unpackMachine4 1323908637
noncomputable def c433t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf03cf3efcfbcf2f334cf20cfbcf103c4cf130f0030c0c3c30f0f0ccd
noncomputable def c433S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c433t⟩
theorem c433t_closed : every (GhostNGram.checkLocal c433M c433S 1) c433t.values = true := by
  decide +kernel
noncomputable def c433 : VerifiedNonhalting4 := ⟨c433M,
  GhostNGram.check_neverHalts c433M c433S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c433t_closed)⟩
noncomputable def c434M : Machine 4 := unpackMachine4 7723908637
noncomputable def c434t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03ccf20cf80f100c3c3030f0ccd
noncomputable def c434S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c434t⟩
theorem c434t_closed : every (GhostNGram.checkLocal c434M c434S 1) c434t.values = true := by
  decide +kernel
noncomputable def c434 : VerifiedNonhalting4 := ⟨c434M,
  GhostNGram.check_neverHalts c434M c434S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c434t_closed)⟩
noncomputable def c435M : Machine 4 := unpackMachine4 14123908637
noncomputable def c435t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfcfbc3ff3c833e3cf8ccdf334c3c00c3c3003c4cf2
noncomputable def c435S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c435t⟩
theorem c435t_closed : every (GhostNGram.checkLocal c435M c435S 1) c435t.values = true := by
  decide +kernel
noncomputable def c435 : VerifiedNonhalting4 := ⟨c435M,
  GhostNGram.check_neverHalts c435M c435S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c435t_closed)⟩
noncomputable def c436M : Machine 4 := unpackMachine4 15403908637
noncomputable def c436t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f3ef0fc33e33cbcf23cf80f13334c3c00c3c30f0c7ccd
noncomputable def c436S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c436t⟩
theorem c436t_closed : every (GhostNGram.checkLocal c436M c436S 1) c436t.values = true := by
  decide +kernel
noncomputable def c436 : VerifiedNonhalting4 := ⟨c436M,
  GhostNGram.check_neverHalts c436M c436S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c436t_closed)⟩
noncomputable def c437M : Machine 4 := unpackMachine4 20523908637
noncomputable def c437t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c3f3cfbf3ef3cbccd33c833e03c4cfcf3f0c3c00c3c30f0f0ccd
noncomputable def c437S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c437t⟩
theorem c437t_closed : every (GhostNGram.checkLocal c437M c437S 1) c437t.values = true := by
  decide +kernel
noncomputable def c437 : VerifiedNonhalting4 := ⟨c437M,
  GhostNGram.check_neverHalts c437M c437S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c437t_closed)⟩
noncomputable def c438M : Machine 4 := unpackMachine4 21803908637
noncomputable def c438t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0fccf20cf80f100c3c3030f0ccd
noncomputable def c438S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c438t⟩
theorem c438t_closed : every (GhostNGram.checkLocal c438M c438S 1) c438t.values = true := by
  decide +kernel
noncomputable def c438 : VerifiedNonhalting4 := ⟨c438M,
  GhostNGram.check_neverHalts c438M c438S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c438t_closed)⟩
noncomputable def c439M : Machine 4 := unpackMachine4 1324708637
noncomputable def c439t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf3334cf20cf80fc00c3c3030f00f1
noncomputable def c439S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c439t⟩
theorem c439t_closed : every (GhostNGram.checkLocal c439M c439S 1) c439t.values = true := by
  decide +kernel
noncomputable def c439 : VerifiedNonhalting4 := ⟨c439M,
  GhostNGram.check_neverHalts c439M c439S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c439t_closed)⟩
noncomputable def c440M : Machine 4 := unpackMachine4 3884708637
noncomputable def c440tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf8c32f0c8cf203c70f100c3c3030f0ccd
noncomputable def c440tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33cfc33cccf0f3c0fe30f833eccf80cf
noncomputable def c440t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12350) c440tl c440tr
noncomputable def c440S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c440t⟩
theorem c440tl_closed : every (GhostNGram.checkLocal c440M c440S 1) c440tl.values = true := by
  decide +kernel
theorem c440tr_closed : every (GhostNGram.checkLocal c440M c440S 1) c440tr.values = true := by
  decide +kernel
theorem c440t_closed : every (GhostNGram.checkLocal c440M c440S 1) c440t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12350) c440tl c440tr (by decide +kernel) c440tl_closed c440tr_closed
noncomputable def c440 : VerifiedNonhalting4 := ⟨c440M,
  GhostNGram.check_neverHalts c440M c440S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c440t_closed)⟩
noncomputable def c441M : Machine 4 := unpackMachine4 7724708637
noncomputable def c441t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cf3fc833e3f340f13334cf230f3cf0ffc033000c3c30fcc0f3c
noncomputable def c441S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c441t⟩
theorem c441t_closed : every (GhostNGram.checkLocal c441M c441S 1) c441t.values = true := by
  decide +kernel
noncomputable def c441 : VerifiedNonhalting4 := ⟨c441M,
  GhostNGram.check_neverHalts c441M c441S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c441t_closed)⟩
noncomputable def c442M : Machine 4 := unpackMachine4 14124708637
noncomputable def c442tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3337cfc03c7c3c00c3c3030f0cfc
noncomputable def c442tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffcf3e33cbcf20cfbf3e
noncomputable def c442t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c442tl c442tr
noncomputable def c442S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c442t⟩
theorem c442tl_closed : every (GhostNGram.checkLocal c442M c442S 1) c442tl.values = true := by
  decide +kernel
theorem c442tr_closed : every (GhostNGram.checkLocal c442M c442S 1) c442tr.values = true := by
  decide +kernel
theorem c442t_closed : every (GhostNGram.checkLocal c442M c442S 1) c442t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c442tl c442tr (by decide +kernel) c442tl_closed c442tr_closed
noncomputable def c442 : VerifiedNonhalting4 := ⟨c442M,
  GhostNGram.check_neverHalts c442M c442S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c442t_closed)⟩
noncomputable def c443M : Machine 4 := unpackMachine4 15404708637
noncomputable def c443t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffccf20cf80f100c3c3030f0ccd
noncomputable def c443S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c443t⟩
theorem c443t_closed : every (GhostNGram.checkLocal c443M c443S 1) c443t.values = true := by
  decide +kernel
noncomputable def c443 : VerifiedNonhalting4 := ⟨c443M,
  GhostNGram.check_neverHalts c443M c443S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c443t_closed)⟩
noncomputable def c444M : Machine 4 := unpackMachine4 16684708637
noncomputable def c444tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0fbc3233cbcf203c4ccd00c3c3030f3ccd
noncomputable def c444tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3fc3ff3fffcfe3cfbf3e33f8cff
noncomputable def c444t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 830) c444tl c444tr
noncomputable def c444S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c444t⟩
theorem c444tl_closed : every (GhostNGram.checkLocal c444M c444S 1) c444tl.values = true := by
  decide +kernel
theorem c444tr_closed : every (GhostNGram.checkLocal c444M c444S 1) c444tr.values = true := by
  decide +kernel
theorem c444t_closed : every (GhostNGram.checkLocal c444M c444S 1) c444t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 830) c444tl c444tr (by decide +kernel) c444tl_closed c444tr_closed
noncomputable def c444 : VerifiedNonhalting4 := ⟨c444M,
  GhostNGram.check_neverHalts c444M c444S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c444t_closed)⟩
noncomputable def c445M : Machine 4 := unpackMachine4 20524708637
noncomputable def c445tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c43f10ff0ffcfff3c3c33f03f000c3c3030f3cfc
noncomputable def c445tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffcf3efcf83ff3fcbff2f334cf2f3c833e
noncomputable def c445t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c445tl c445tr
noncomputable def c445S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c445t⟩
theorem c445tl_closed : every (GhostNGram.checkLocal c445M c445S 1) c445tl.values = true := by
  decide +kernel
theorem c445tr_closed : every (GhostNGram.checkLocal c445M c445S 1) c445tr.values = true := by
  decide +kernel
theorem c445t_closed : every (GhostNGram.checkLocal c445M c445S 1) c445t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c445tl c445tr (by decide +kernel) c445tl_closed c445tr_closed
noncomputable def c445 : VerifiedNonhalting4 := ⟨c445M,
  GhostNGram.check_neverHalts c445M c445S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c445t_closed)⟩
noncomputable def c446M : Machine 4 := unpackMachine4 21804708637
noncomputable def c446tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x16b37ce2f2b1acdf38bcac6a000e2f005a8df38bcac6a37ce2f0b58800038c8d620000e32b138000180000000006000538000180000a0000e3005a80038bc
noncomputable def c446tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x8d62000d0740028df3455000137cca04002800341d2d62000d076358be6facc0000000ca04002be6facc2d6201beb32358806facc2d62f9beb300000df3281
noncomputable def c446tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 671546060) c446tll c446tlr
noncomputable def c446trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x8d5637cde880068df37a28d56000de8800680037a22d5637cde8800000686960000f9a1a58b58cdf34558d6237cd154002cdf34558d6337cd154b5580037a2
noncomputable def c446trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x1be6dc0003e6f9b7ac6a01be6bc05abe6f9afac6af9be6bc05abe685c6ac6af9a171805a80685c68d5737cde88006cdf37a2ac6a01a171805a806f9af
noncomputable def c446tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 778947213218) c446trl c446trr
noncomputable def c446t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 779685409877) c446tl c446tr
noncomputable def c446S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x26f98df37cde01bc0018000), (unpackWindows 6 3 5 0x2b1a80b58d625ac40028000), c446t⟩
theorem c446tll_closed : every (GhostNGram.checkLocal c446M c446S 2) c446tll.values = true := by
  decide +kernel
theorem c446tlr_closed : every (GhostNGram.checkLocal c446M c446S 2) c446tlr.values = true := by
  decide +kernel
theorem c446tl_closed : every (GhostNGram.checkLocal c446M c446S 2) c446tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 671546060) c446tll c446tlr (by decide +kernel) c446tll_closed c446tlr_closed
theorem c446trl_closed : every (GhostNGram.checkLocal c446M c446S 2) c446trl.values = true := by
  decide +kernel
theorem c446trr_closed : every (GhostNGram.checkLocal c446M c446S 2) c446trr.values = true := by
  decide +kernel
theorem c446tr_closed : every (GhostNGram.checkLocal c446M c446S 2) c446tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 778947213218) c446trl c446trr (by decide +kernel) c446trl_closed c446trr_closed
theorem c446t_closed : every (GhostNGram.checkLocal c446M c446S 2) c446t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 779685409877) c446tl c446tr (by decide +kernel) c446tl_closed c446tr_closed
noncomputable def c446 : VerifiedNonhalting4 := ⟨c446M,
  GhostNGram.check_neverHalts c446M c446S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c446t_closed)⟩
noncomputable def c447M : Machine 4 := unpackMachine4 109348637
noncomputable def c447tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc334ccdf3c70f133c40cdf0f303c30f0c3000c3030f0c00f1
noncomputable def c447tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x330fcc3fcfb33e3cf8c0300f80c2c308f020c0b302fc0833e
noncomputable def c447t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c447tl c447tr
noncomputable def c447S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c447t⟩
theorem c447tl_closed : every (GhostNGram.checkLocal c447M c447S 1) c447tl.values = true := by
  decide +kernel
theorem c447tr_closed : every (GhostNGram.checkLocal c447M c447S 1) c447tr.values = true := by
  decide +kernel
theorem c447t_closed : every (GhostNGram.checkLocal c447M c447S 1) c447t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c447tl c447tr (by decide +kernel) c447tl_closed c447tr_closed
noncomputable def c447 : VerifiedNonhalting4 := ⟨c447M,
  GhostNGram.check_neverHalts c447M c447S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c447t_closed)⟩
noncomputable def c448M : Machine 4 := unpackMachine4 110948637
noncomputable def c448tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc334ccdf3c70f133c40cdf0f303c30f0c3000c3030f0c00f1
noncomputable def c448tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x330fcc3fcfb33e3cfbc03f0f8cf2f3c8f320ccb332fcc833e
noncomputable def c448t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c448tl c448tr
noncomputable def c448S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c448t⟩
theorem c448tl_closed : every (GhostNGram.checkLocal c448M c448S 1) c448tl.values = true := by
  decide +kernel
theorem c448tr_closed : every (GhostNGram.checkLocal c448M c448S 1) c448tr.values = true := by
  decide +kernel
theorem c448t_closed : every (GhostNGram.checkLocal c448M c448S 1) c448t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c448tl c448tr (by decide +kernel) c448tl_closed c448tr_closed
noncomputable def c448 : VerifiedNonhalting4 := ⟨c448M,
  GhostNGram.check_neverHalts c448M c448S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c448t_closed)⟩
noncomputable def c449M : Machine 4 := unpackMachine4 173348637
noncomputable def c449t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x333e330cc02000b0020cfb0f1c034c3c00c3c3003c4ccd
noncomputable def c449S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c449t⟩
theorem c449t_closed : every (GhostNGram.checkLocal c449M c449S 1) c449t.values = true := by
  decide +kernel
noncomputable def c449 : VerifiedNonhalting4 := ⟨c449M,
  GhostNGram.check_neverHalts c449M c449S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c449t_closed)⟩
noncomputable def c450M : Machine 4 := unpackMachine4 174948637
noncomputable def c450t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x330fcc33cfbc320cfbf3ef33700d3334c3c00c3c3003c4c32
noncomputable def c450S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c450t⟩
theorem c450t_closed : every (GhostNGram.checkLocal c450M c450S 1) c450t.values = true := by
  decide +kernel
noncomputable def c450 : VerifiedNonhalting4 := ⟨c450M,
  GhostNGram.check_neverHalts c450M c450S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c450t_closed)⟩
noncomputable def c451M : Machine 4 := unpackMachine4 237028637
noncomputable def c451t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x300ccc3c0f833eccfb0f13334c3c00c3c3003c7002
noncomputable def c451S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c451t⟩
theorem c451t_closed : every (GhostNGram.checkLocal c451M c451S 1) c451t.values = true := by
  decide +kernel
noncomputable def c451 : VerifiedNonhalting4 := ⟨c451M,
  GhostNGram.check_neverHalts c451M c451S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c451t_closed)⟩
noncomputable def c452M : Machine 4 := unpackMachine4 237188637
noncomputable def c452tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30cd03c70f10334c3c00c0c30f0c0031
noncomputable def c452tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcc30cfb33e300cf02c008302cc0b03e
noncomputable def c452t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c452tl c452tr
noncomputable def c452S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c452t⟩
theorem c452tl_closed : every (GhostNGram.checkLocal c452M c452S 1) c452tl.values = true := by
  decide +kernel
theorem c452tr_closed : every (GhostNGram.checkLocal c452M c452S 1) c452tr.values = true := by
  decide +kernel
theorem c452t_closed : every (GhostNGram.checkLocal c452M c452S 1) c452t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c452tl c452tr (by decide +kernel) c452tl_closed c452tr_closed
noncomputable def c452 : VerifiedNonhalting4 := ⟨c452M,
  GhostNGram.check_neverHalts c452M c452S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c452t_closed)⟩
noncomputable def c453M : Machine 4 := unpackMachine4 237348637
noncomputable def c453t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc03330c33ec00b03eccfb0f13334c3c00c3c3003c4002
noncomputable def c453S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c453t⟩
theorem c453t_closed : every (GhostNGram.checkLocal c453M c453S 1) c453t.values = true := by
  decide +kernel
noncomputable def c453 : VerifiedNonhalting4 := ⟨c453M,
  GhostNGram.check_neverHalts c453M c453S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c453t_closed)⟩
noncomputable def c454M : Machine 4 := unpackMachine4 237508637
noncomputable def c454t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x300ccc3ccfb03e0cf8003000b0f13334c3c00c3c3003c7002
noncomputable def c454S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c454t⟩
theorem c454t_closed : every (GhostNGram.checkLocal c454M c454S 1) c454t.values = true := by
  decide +kernel
noncomputable def c454 : VerifiedNonhalting4 := ⟨c454M,
  GhostNGram.check_neverHalts c454M c454S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c454t_closed)⟩
noncomputable def c455M : Machine 4 := unpackMachine4 237828637
noncomputable def c455tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcccc33c303f0c033303c0c00c30000c03030cc0c03c30
noncomputable def c455tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3334c0cd0c33730cd0f0f000f10c0f00c3c330f000cd
noncomputable def c455tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62256) c455tll c455tlr
noncomputable def c455trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x333083302ccc08c0c23300803020f3373ccd30008c302
noncomputable def c455trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcf30c30c3cc30c3cc3cc00f3c03330f8033e30cfb3303
noncomputable def c455tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49214) c455trl c455trr
noncomputable def c455t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52429) c455tl c455tr
noncomputable def c455S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 4 3 2 0xcc3300), c455t⟩
theorem c455tll_closed : every (GhostNGram.checkLocal c455M c455S 2) c455tll.values = true := by
  decide +kernel
theorem c455tlr_closed : every (GhostNGram.checkLocal c455M c455S 2) c455tlr.values = true := by
  decide +kernel
theorem c455tl_closed : every (GhostNGram.checkLocal c455M c455S 2) c455tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62256) c455tll c455tlr (by decide +kernel) c455tll_closed c455tlr_closed
theorem c455trl_closed : every (GhostNGram.checkLocal c455M c455S 2) c455trl.values = true := by
  decide +kernel
theorem c455trr_closed : every (GhostNGram.checkLocal c455M c455S 2) c455trr.values = true := by
  decide +kernel
theorem c455tr_closed : every (GhostNGram.checkLocal c455M c455S 2) c455tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49214) c455trl c455trr (by decide +kernel) c455trl_closed c455trr_closed
theorem c455t_closed : every (GhostNGram.checkLocal c455M c455S 2) c455t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52429) c455tl c455tr (by decide +kernel) c455tl_closed c455tr_closed
noncomputable def c455 : VerifiedNonhalting4 := ⟨c455M,
  GhostNGram.check_neverHalts c455M c455S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c455t_closed)⟩
noncomputable def c456M : Machine 4 := unpackMachine4 237988637
noncomputable def c456t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc03330c33ec00b03eccf80f1c3c4c3c00c3c3030c4ccd
noncomputable def c456S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c456t⟩
theorem c456t_closed : every (GhostNGram.checkLocal c456M c456S 1) c456t.values = true := by
  decide +kernel
noncomputable def c456 : VerifiedNonhalting4 := ⟨c456M,
  GhostNGram.check_neverHalts c456M c456S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c456t_closed)⟩
noncomputable def c457M : Machine 4 := unpackMachine4 238148637
noncomputable def c457t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x300ccc30cf803ec0fb33ec00b0f13334c3c00c3c3003c4c02
noncomputable def c457S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c457t⟩
theorem c457t_closed : every (GhostNGram.checkLocal c457M c457S 1) c457t.values = true := by
  decide +kernel
noncomputable def c457 : VerifiedNonhalting4 := ⟨c457M,
  GhostNGram.check_neverHalts c457M c457S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c457t_closed)⟩
noncomputable def c458M : Machine 4 := unpackMachine4 238308637
noncomputable def c458t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x300ccc3c0f833eccfb0f13334c3c00c3c3003c7002
noncomputable def c458S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c458t⟩
theorem c458t_closed : every (GhostNGram.checkLocal c458M c458S 1) c458t.values = true := by
  decide +kernel
noncomputable def c458 : VerifiedNonhalting4 := ⟨c458M,
  GhostNGram.check_neverHalts c458M c458S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c458t_closed)⟩
noncomputable def c459M : Machine 4 := unpackMachine4 238788637
noncomputable def c459t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc03330c33ec0cb03eccf80f1c3c4c3c00c3c3030c4ccd
noncomputable def c459S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c459t⟩
theorem c459t_closed : every (GhostNGram.checkLocal c459M c459S 1) c459t.values = true := by
  decide +kernel
noncomputable def c459 : VerifiedNonhalting4 := ⟨c459M,
  GhostNGram.check_neverHalts c459M c459S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c459t_closed)⟩
noncomputable def c460M : Machine 4 := unpackMachine4 238948637
noncomputable def c460tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc323337ccdc0c80f100c3c3030f30f1
noncomputable def c460tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf30cc03330cf3ec0f833eccfbf3e
noncomputable def c460t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c460tl c460tr
noncomputable def c460S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c460t⟩
theorem c460tl_closed : every (GhostNGram.checkLocal c460M c460S 1) c460tl.values = true := by
  decide +kernel
theorem c460tr_closed : every (GhostNGram.checkLocal c460M c460S 1) c460tr.values = true := by
  decide +kernel
theorem c460t_closed : every (GhostNGram.checkLocal c460M c460S 1) c460t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c460tl c460tr (by decide +kernel) c460tl_closed c460tr_closed
noncomputable def c460 : VerifiedNonhalting4 := ⟨c460M,
  GhostNGram.check_neverHalts c460M c460S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c460t_closed)⟩
noncomputable def c461M : Machine 4 := unpackMachine4 239108637
noncomputable def c461t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x300ccc3c0f833eccfb0f13334c3c00c3c3003c7032
noncomputable def c461S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c461t⟩
theorem c461t_closed : every (GhostNGram.checkLocal c461M c461S 1) c461t.values = true := by
  decide +kernel
noncomputable def c461 : VerifiedNonhalting4 := ⟨c461M,
  GhostNGram.check_neverHalts c461M c461S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c461t_closed)⟩
noncomputable def c462M : Machine 4 := unpackMachine4 239588637
noncomputable def c462tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccdc3c4cf1f3c7c3c00c3c3030f00f1
noncomputable def c462tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cc3fcf8c03330f33ec0cb03e0cf8f3e
noncomputable def c462t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c462tl c462tr
noncomputable def c462S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c462t⟩
theorem c462tl_closed : every (GhostNGram.checkLocal c462M c462S 1) c462tl.values = true := by
  decide +kernel
theorem c462tr_closed : every (GhostNGram.checkLocal c462M c462S 1) c462tr.values = true := by
  decide +kernel
theorem c462t_closed : every (GhostNGram.checkLocal c462M c462S 1) c462t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c462tl c462tr (by decide +kernel) c462tl_closed c462tr_closed
noncomputable def c462 : VerifiedNonhalting4 := ⟨c462M,
  GhostNGram.check_neverHalts c462M c462S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c462t_closed)⟩
noncomputable def c463M : Machine 4 := unpackMachine4 239908637
noncomputable def c463t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x300ccc3c0f833eccfb0f13334c3c00c3c3003c7032
noncomputable def c463S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c463t⟩
theorem c463t_closed : every (GhostNGram.checkLocal c463M c463S 1) c463t.values = true := by
  decide +kernel
noncomputable def c463 : VerifiedNonhalting4 := ⟨c463M,
  GhostNGram.check_neverHalts c463M c463S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c463t_closed)⟩
noncomputable def c464M : Machine 4 := unpackMachine4 1580868637
noncomputable def c464t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc03c33eccf8cc303c70f100c3c3030f0ccd
noncomputable def c464S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c464t⟩
theorem c464t_closed : every (GhostNGram.checkLocal c464M c464S 1) c464t.values = true := by
  decide +kernel
noncomputable def c464 : VerifiedNonhalting4 := ⟨c464M,
  GhostNGram.check_neverHalts c464M c464S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c464t_closed)⟩
noncomputable def c465M : Machine 4 := unpackMachine4 5420868637
noncomputable def c465t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcc3c03c33eccf800303c70f100c3c3030f0ccd
noncomputable def c465S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c465t⟩
theorem c465t_closed : every (GhostNGram.checkLocal c465M c465S 1) c465t.values = true := by
  decide +kernel
noncomputable def c465 : VerifiedNonhalting4 := ⟨c465M,
  GhostNGram.check_neverHalts c465M c465S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c465t_closed)⟩
noncomputable def c466M : Machine 4 := unpackMachine4 9260868637
noncomputable def c466t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300f333433e330cc3100c3c3030f00f1
noncomputable def c466S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c466t⟩
theorem c466t_closed : every (GhostNGram.checkLocal c466M c466S 1) c466t.values = true := by
  decide +kernel
noncomputable def c466 : VerifiedNonhalting4 := ⟨c466M,
  GhostNGram.check_neverHalts c466M c466S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c466t_closed)⟩
noncomputable def c467M : Machine 4 := unpackMachine4 11820868637
noncomputable def c467t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcc3c03f003ccf8003300f0f13334c3c00c3c3003c433e
noncomputable def c467S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c467t⟩
theorem c467t_closed : every (GhostNGram.checkLocal c467M c467S 1) c467t.values = true := by
  decide +kernel
noncomputable def c467 : VerifiedNonhalting4 := ⟨c467M,
  GhostNGram.check_neverHalts c467M c467S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c467t_closed)⟩
noncomputable def c468M : Machine 4 := unpackMachine4 15660868637
noncomputable def c468t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcc3c0fcccd0cfb33e30c40f100c3c3030f30f1
noncomputable def c468S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c468t⟩
theorem c468t_closed : every (GhostNGram.checkLocal c468M c468S 1) c468t.values = true := by
  decide +kernel
noncomputable def c468 : VerifiedNonhalting4 := ⟨c468M,
  GhostNGram.check_neverHalts c468M c468S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c468t_closed)⟩
noncomputable def c469M : Machine 4 := unpackMachine4 18220868637
noncomputable def c469t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcc3c0ff003ccf8003300f0f13334c3c00c3c3003c433e
noncomputable def c469S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c469t⟩
theorem c469t_closed : every (GhostNGram.checkLocal c469M c469S 1) c469t.values = true := by
  decide +kernel
noncomputable def c469 : VerifiedNonhalting4 := ⟨c469M,
  GhostNGram.check_neverHalts c469M c469S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c469t_closed)⟩
noncomputable def c470M : Machine 4 := unpackMachine4 22060868637
noncomputable def c470t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x303f330fcc33cfbccd0cfbf3ef3c40f133c4c3c00c3c30f0f0ccd
noncomputable def c470S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c470t⟩
theorem c470t_closed : every (GhostNGram.checkLocal c470M c470S 1) c470t.values = true := by
  decide +kernel
noncomputable def c470 : VerifiedNonhalting4 := ⟨c470M,
  GhostNGram.check_neverHalts c470M c470S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c470t_closed)⟩
noncomputable def c471M : Machine 4 := unpackMachine4 24620868637
noncomputable def c471t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0fc33e330c0f100c3c3030f0ccd
noncomputable def c471S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c471t⟩
theorem c471t_closed : every (GhostNGram.checkLocal c471M c471S 1) c471t.values = true := by
  decide +kernel
noncomputable def c471 : VerifiedNonhalting4 := ⟨c471M,
  GhostNGram.check_neverHalts c471M c471S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c471t_closed)⟩
noncomputable def c472M : Machine 4 := unpackMachine4 430308637
noncomputable def c472tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33c3fc3ff030f0cf000c3c30fcc3cf0
noncomputable def c472tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfc30cf8003330cfcd03c4ccd0f34302
noncomputable def c472t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3900) c472tl c472tr
noncomputable def c472S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c472t⟩
theorem c472tl_closed : every (GhostNGram.checkLocal c472M c472S 1) c472tl.values = true := by
  decide +kernel
theorem c472tr_closed : every (GhostNGram.checkLocal c472M c472S 1) c472tr.values = true := by
  decide +kernel
theorem c472t_closed : every (GhostNGram.checkLocal c472M c472S 1) c472t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3900) c472tl c472tr (by decide +kernel) c472tl_closed c472tr_closed
noncomputable def c472 : VerifiedNonhalting4 := ⟨c472M,
  GhostNGram.check_neverHalts c472M c472S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c472t_closed)⟩
noncomputable def c473M : Machine 4 := unpackMachine4 431748637
noncomputable def c473tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cf3ff030f033c33c3cf000c3c30fcc0ff0
noncomputable def c473tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfc30fc833e330c33233343cd3f340f2
noncomputable def c473t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c473tl c473tr
noncomputable def c473S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c473t⟩
theorem c473tl_closed : every (GhostNGram.checkLocal c473M c473S 1) c473tl.values = true := by
  decide +kernel
theorem c473tr_closed : every (GhostNGram.checkLocal c473M c473S 1) c473tr.values = true := by
  decide +kernel
theorem c473t_closed : every (GhostNGram.checkLocal c473M c473S 1) c473t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c473tl c473tr (by decide +kernel) c473tl_closed c473tr_closed
noncomputable def c473 : VerifiedNonhalting4 := ⟨c473M,
  GhostNGram.check_neverHalts c473M c473S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c473t_closed)⟩
noncomputable def c474M : Machine 4 := unpackMachine4 431908637
noncomputable def c474tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf0ff0ffc0c3cfcc0cf000c3c300cc3cf0
noncomputable def c474tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfc30cf80c3330cfcd03c4ccd0f34332
noncomputable def c474t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3900) c474tl c474tr
noncomputable def c474S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c474t⟩
theorem c474tl_closed : every (GhostNGram.checkLocal c474M c474S 1) c474tl.values = true := by
  decide +kernel
theorem c474tr_closed : every (GhostNGram.checkLocal c474M c474S 1) c474tr.values = true := by
  decide +kernel
theorem c474t_closed : every (GhostNGram.checkLocal c474M c474S 1) c474t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3900) c474tl c474tr (by decide +kernel) c474tl_closed c474tr_closed
noncomputable def c474 : VerifiedNonhalting4 := ⟨c474M,
  GhostNGram.check_neverHalts c474M c474S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c474t_closed)⟩
noncomputable def c475M : Machine 4 := unpackMachine4 493348637
noncomputable def c475t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x30c300cf83003003080c0200c08003e0c334000d00c34303c000c0f030003c40002
noncomputable def c475S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 2 3 2 0xc0), c475t⟩
theorem c475t_closed : every (GhostNGram.checkLocal c475M c475S 2) c475t.values = true := by
  decide +kernel
noncomputable def c475 : VerifiedNonhalting4 := ⟨c475M,
  GhostNGram.check_neverHalts c475M c475S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c475t_closed)⟩
noncomputable def c476M : Machine 4 := unpackMachine4 494308637
noncomputable def c476tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc7ff030f0f3c3cc3f3000c0c30f0c3cf0
noncomputable def c476tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f0c33e000ccc33f340020c340cd3334302
noncomputable def c476t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c476tl c476tr
noncomputable def c476S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c476t⟩
theorem c476tl_closed : every (GhostNGram.checkLocal c476M c476S 1) c476tl.values = true := by
  decide +kernel
theorem c476tr_closed : every (GhostNGram.checkLocal c476M c476S 1) c476tr.values = true := by
  decide +kernel
theorem c476t_closed : every (GhostNGram.checkLocal c476M c476S 1) c476t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c476tl c476tr (by decide +kernel) c476tl_closed c476tr_closed
noncomputable def c476 : VerifiedNonhalting4 := ⟨c476M,
  GhostNGram.check_neverHalts c476M c476S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c476t_closed)⟩
noncomputable def c477M : Machine 4 := unpackMachine4 494948637
noncomputable def c477tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x30323c0c830cdfc034030d000c8000d0c034303c000c0f030003c4f00d
noncomputable def c477tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfc00c30c300cf830033c00c303e3c0f8f0f2030c83332000fbf03e
noncomputable def c477t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258098) c477tl c477tr
noncomputable def c477S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xfcf0c0), c477t⟩
theorem c477tl_closed : every (GhostNGram.checkLocal c477M c477S 2) c477tl.values = true := by
  decide +kernel
theorem c477tr_closed : every (GhostNGram.checkLocal c477M c477S 2) c477tr.values = true := by
  decide +kernel
theorem c477t_closed : every (GhostNGram.checkLocal c477M c477S 2) c477t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258098) c477tl c477tr (by decide +kernel) c477tl_closed c477tr_closed
noncomputable def c477 : VerifiedNonhalting4 := ⟨c477M,
  GhostNGram.check_neverHalts c477M c477S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c477t_closed)⟩
noncomputable def c478M : Machine 4 := unpackMachine4 495748637
noncomputable def c478tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c4c3c3cf3cf000c3c30fcc3ff0
noncomputable def c478tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f0c33e330c0f23334fcd00c83f2
noncomputable def c478t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 781) c478tl c478tr
noncomputable def c478S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c478t⟩
theorem c478tl_closed : every (GhostNGram.checkLocal c478M c478S 1) c478tl.values = true := by
  decide +kernel
theorem c478tr_closed : every (GhostNGram.checkLocal c478M c478S 1) c478tr.values = true := by
  decide +kernel
theorem c478t_closed : every (GhostNGram.checkLocal c478M c478S 1) c478t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 781) c478tl c478tr (by decide +kernel) c478tl_closed c478tr_closed
noncomputable def c478 : VerifiedNonhalting4 := ⟨c478M,
  GhostNGram.check_neverHalts c478M c478S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c478t_closed)⟩
noncomputable def c479M : Machine 4 := unpackMachine4 495908637
noncomputable def c479tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc7ff030f0f3c33c3cf000c3c30fcc0ff0
noncomputable def c479tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f0c33e030ccc33f340320c34ccd0f34332
noncomputable def c479t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c479tl c479tr
noncomputable def c479S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c479t⟩
theorem c479tl_closed : every (GhostNGram.checkLocal c479M c479S 1) c479tl.values = true := by
  decide +kernel
theorem c479tr_closed : every (GhostNGram.checkLocal c479M c479S 1) c479tr.values = true := by
  decide +kernel
theorem c479t_closed : every (GhostNGram.checkLocal c479M c479S 1) c479t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c479tl c479tr (by decide +kernel) c479tl_closed c479tr_closed
noncomputable def c479 : VerifiedNonhalting4 := ⟨c479M,
  GhostNGram.check_neverHalts c479M c479S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c479t_closed)⟩
noncomputable def c480M : Machine 4 := unpackMachine4 556868637
noncomputable def c480t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xcc3333433e30f0030f0c00f1
noncomputable def c480S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c480t⟩
theorem c480t_closed : every (GhostNGram.checkLocal c480M c480S 1) c480t.values = true := by
  decide +kernel
noncomputable def c480 : VerifiedNonhalting4 := ⟨c480M,
  GhostNGram.check_neverHalts c480M c480S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c480t_closed)⟩
noncomputable def c481M : Machine 4 := unpackMachine4 1900868637
noncomputable def c481tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f13fc4cfcf3f00f1c3c0c3c00c3c3003c3c3c
noncomputable def c481tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc3fcc30c3cf0f3cfbf3e3337ccd0cf8cc3
noncomputable def c481t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c481tl c481tr
noncomputable def c481S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c481t⟩
theorem c481tl_closed : every (GhostNGram.checkLocal c481M c481S 1) c481tl.values = true := by
  decide +kernel
theorem c481tr_closed : every (GhostNGram.checkLocal c481M c481S 1) c481tr.values = true := by
  decide +kernel
theorem c481t_closed : every (GhostNGram.checkLocal c481M c481S 1) c481t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c481tl c481tr (by decide +kernel) c481tl_closed c481tr_closed
noncomputable def c481 : VerifiedNonhalting4 := ⟨c481M,
  GhostNGram.check_neverHalts c481M c481S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c481t_closed)⟩
noncomputable def c482M : Machine 4 := unpackMachine4 3180868637
noncomputable def c482t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3c33e330c0f100c3c3030f0ccd
noncomputable def c482S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c482t⟩
theorem c482t_closed : every (GhostNGram.checkLocal c482M c482S 1) c482t.values = true := by
  decide +kernel
noncomputable def c482 : VerifiedNonhalting4 := ⟨c482M,
  GhostNGram.check_neverHalts c482M c482S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c482t_closed)⟩
noncomputable def c483M : Machine 4 := unpackMachine4 5740868637
noncomputable def c483tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccd30f0f3c03c7cf000c3c30fcc3ff0
noncomputable def c483tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3c3c33f0c0c30cf80030c0ccc3
noncomputable def c483t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c483tl c483tr
noncomputable def c483S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c483t⟩
theorem c483tl_closed : every (GhostNGram.checkLocal c483M c483S 1) c483tl.values = true := by
  decide +kernel
theorem c483tr_closed : every (GhostNGram.checkLocal c483M c483S 1) c483tr.values = true := by
  decide +kernel
theorem c483t_closed : every (GhostNGram.checkLocal c483M c483S 1) c483t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c483tl c483tr (by decide +kernel) c483tl_closed c483tr_closed
noncomputable def c483 : VerifiedNonhalting4 := ⟨c483M,
  GhostNGram.check_neverHalts c483M c483S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c483t_closed)⟩
noncomputable def c484M : Machine 4 := unpackMachine4 8300868637
noncomputable def c484t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f0c30f0cf8ccd3f34cc33cf3ff030f3f3000c3c30f3c00f1
noncomputable def c484S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c484t⟩
theorem c484t_closed : every (GhostNGram.checkLocal c484M c484S 1) c484t.values = true := by
  decide +kernel
noncomputable def c484 : VerifiedNonhalting4 := ⟨c484M,
  GhostNGram.check_neverHalts c484M c484S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c484t_closed)⟩
noncomputable def c485M : Machine 4 := unpackMachine4 12140868637
noncomputable def c485t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30f330cfc30cf8ccd3f340033cf3ff030f3f3000c3c30f3c00f1
noncomputable def c485S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c485t⟩
theorem c485t_closed : every (GhostNGram.checkLocal c485M c485S 1) c485t.values = true := by
  decide +kernel
noncomputable def c485 : VerifiedNonhalting4 := ⟨c485M,
  GhostNGram.check_neverHalts c485M c485S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c485t_closed)⟩
noncomputable def c486M : Machine 4 := unpackMachine4 15980868637
noncomputable def c486tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3334cf1f3c7c3c00c3c3030f00f1
noncomputable def c486tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcfc33f3cfccc30cf8f3efcfbcc3
noncomputable def c486t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c486tl c486tr
noncomputable def c486S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c486t⟩
theorem c486tl_closed : every (GhostNGram.checkLocal c486M c486S 1) c486tl.values = true := by
  decide +kernel
theorem c486tr_closed : every (GhostNGram.checkLocal c486M c486S 1) c486tr.values = true := by
  decide +kernel
theorem c486t_closed : every (GhostNGram.checkLocal c486M c486S 1) c486t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c486tl c486tr (by decide +kernel) c486tl_closed c486tr_closed
noncomputable def c486 : VerifiedNonhalting4 := ⟨c486M,
  GhostNGram.check_neverHalts c486M c486S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c486t_closed)⟩
noncomputable def c487M : Machine 4 := unpackMachine4 18540868637
noncomputable def c487t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfc33e330c0f100c3c3030f0ccd
noncomputable def c487S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c487t⟩
theorem c487t_closed : every (GhostNGram.checkLocal c487M c487S 1) c487t.values = true := by
  decide +kernel
noncomputable def c487 : VerifiedNonhalting4 := ⟨c487M,
  GhostNGram.check_neverHalts c487M c487S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c487t_closed)⟩
noncomputable def c488M : Machine 4 := unpackMachine4 21100868637
noncomputable def c488tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ffcf3f0ffc03f0f3cfcf0cfc30f3cf0ffc3f3000c3c3003c3c3c
noncomputable def c488tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f3f0cfcf3f3f0ccc3f30ffc33cfbfcd0cfbccd0fc4ccd3f37f3e
noncomputable def c488t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c488tl c488tr
noncomputable def c488S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c488t⟩
theorem c488tl_closed : every (GhostNGram.checkLocal c488M c488S 1) c488tl.values = true := by
  decide +kernel
theorem c488tr_closed : every (GhostNGram.checkLocal c488M c488S 1) c488tr.values = true := by
  decide +kernel
theorem c488t_closed : every (GhostNGram.checkLocal c488M c488S 1) c488t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c488tl c488tr (by decide +kernel) c488tl_closed c488tr_closed
noncomputable def c488 : VerifiedNonhalting4 := ⟨c488M,
  GhostNGram.check_neverHalts c488M c488S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c488t_closed)⟩
noncomputable def c489M : Machine 4 := unpackMachine4 22380868637
noncomputable def c489t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f0c33f0cf8ccd3f34cc33cf3ff030f3f3000c3c30f3c00f1
noncomputable def c489S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c489t⟩
theorem c489t_closed : every (GhostNGram.checkLocal c489M c489S 1) c489t.values = true := by
  decide +kernel
noncomputable def c489 : VerifiedNonhalting4 := ⟨c489M,
  GhostNGram.check_neverHalts c489M c489S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c489t_closed)⟩
noncomputable def c490M : Machine 4 := unpackMachine4 24940868637
noncomputable def c490tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c4c3c3cf3cf000c3c30fcc3ff0
noncomputable def c490tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfccc33f0c3033f3433e000c0c3
noncomputable def c490t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c490tl c490tr
noncomputable def c490S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c490t⟩
theorem c490tl_closed : every (GhostNGram.checkLocal c490M c490S 1) c490tl.values = true := by
  decide +kernel
theorem c490tr_closed : every (GhostNGram.checkLocal c490M c490S 1) c490tr.values = true := by
  decide +kernel
theorem c490t_closed : every (GhostNGram.checkLocal c490M c490S 1) c490t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c490tl c490tr (by decide +kernel) c490tl_closed c490tr_closed
noncomputable def c490 : VerifiedNonhalting4 := ⟨c490M,
  GhostNGram.check_neverHalts c490M c490S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c490t_closed)⟩
noncomputable def c491M : Machine 4 := unpackMachine4 748868637
noncomputable def c491t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33cfcf30cf8f3efcf80f13334c3c00c3c30f0f3ccd
noncomputable def c491S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c491t⟩
theorem c491t_closed : every (GhostNGram.checkLocal c491M c491S 1) c491t.values = true := by
  decide +kernel
noncomputable def c491 : VerifiedNonhalting4 := ⟨c491M,
  GhostNGram.check_neverHalts c491M c491S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c491t_closed)⟩
noncomputable def c492M : Machine 4 := unpackMachine4 812868637
noncomputable def c492t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3cfc3333ccf3ef0f833efcfbccdf034ccdf0c4030f0c0c3c03c4c3e
noncomputable def c492S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c492t⟩
theorem c492t_closed : every (GhostNGram.checkLocal c492M c492S 1) c492t.values = true := by
  decide +kernel
noncomputable def c492 : VerifiedNonhalting4 := ⟨c492M,
  GhostNGram.check_neverHalts c492M c492S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c492t_closed)⟩
noncomputable def c493M : Machine 4 := unpackMachine4 877028637
noncomputable def c493tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccd03c4cf1f3c4c3c00c3030f0c3c3c
noncomputable def c493tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3cfc3333ccf3ef00bc3e0cfbf3e
noncomputable def c493t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c493tl c493tr
noncomputable def c493S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c493t⟩
theorem c493tl_closed : every (GhostNGram.checkLocal c493M c493S 1) c493tl.values = true := by
  decide +kernel
theorem c493tr_closed : every (GhostNGram.checkLocal c493M c493S 1) c493tr.values = true := by
  decide +kernel
theorem c493t_closed : every (GhostNGram.checkLocal c493M c493S 1) c493t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c493tl c493tr (by decide +kernel) c493tl_closed c493tr_closed
noncomputable def c493 : VerifiedNonhalting4 := ⟨c493M,
  GhostNGram.check_neverHalts c493M c493S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c493t_closed)⟩
noncomputable def c494M : Machine 4 := unpackMachine4 877188637
noncomputable def c494tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf337c0203370cd333703103c7c3000c0c3030f30f1
noncomputable def c494tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf3f3ccf3efcfbc33f0f833ecc08f02fc0b33e
noncomputable def c494t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 770) c494tl c494tr
noncomputable def c494S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c494t⟩
theorem c494tl_closed : every (GhostNGram.checkLocal c494M c494S 1) c494tl.values = true := by
  decide +kernel
theorem c494tr_closed : every (GhostNGram.checkLocal c494M c494S 1) c494tr.values = true := by
  decide +kernel
theorem c494t_closed : every (GhostNGram.checkLocal c494M c494S 1) c494t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 770) c494tl c494tr (by decide +kernel) c494tl_closed c494tr_closed
noncomputable def c494 : VerifiedNonhalting4 := ⟨c494M,
  GhostNGram.check_neverHalts c494M c494S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c494t_closed)⟩
noncomputable def c495M : Machine 4 := unpackMachine4 877348637
noncomputable def c495tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30023337ccd00080f100c3c3030f30f1
noncomputable def c495tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3cfc3333ccf3ef0f833eccfbf3e
noncomputable def c495t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c495tl c495tr
noncomputable def c495S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c495t⟩
theorem c495tl_closed : every (GhostNGram.checkLocal c495M c495S 1) c495tl.values = true := by
  decide +kernel
theorem c495tr_closed : every (GhostNGram.checkLocal c495M c495S 1) c495tr.values = true := by
  decide +kernel
theorem c495t_closed : every (GhostNGram.checkLocal c495M c495S 1) c495t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c495tl c495tr (by decide +kernel) c495tl_closed c495tr_closed
noncomputable def c495 : VerifiedNonhalting4 := ⟨c495M,
  GhostNGram.check_neverHalts c495M c495S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c495t_closed)⟩
noncomputable def c496M : Machine 4 := unpackMachine4 877508637
noncomputable def c496tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c023337ccd30080f100c3c3030f30f1
noncomputable def c496tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3cfc3333cff3e0cfb33e3cfb033
noncomputable def c496t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c496tl c496tr
noncomputable def c496S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c496t⟩
theorem c496tl_closed : every (GhostNGram.checkLocal c496M c496S 1) c496tl.values = true := by
  decide +kernel
theorem c496tr_closed : every (GhostNGram.checkLocal c496M c496S 1) c496tr.values = true := by
  decide +kernel
theorem c496t_closed : every (GhostNGram.checkLocal c496M c496S 1) c496t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c496tl c496tr (by decide +kernel) c496tl_closed c496tr_closed
noncomputable def c496 : VerifiedNonhalting4 := ⟨c496M,
  GhostNGram.check_neverHalts c496M c496S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c496t_closed)⟩
noncomputable def c497M : Machine 4 := unpackMachine4 877828637
noncomputable def c497t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cf3f0cccf33cfbc3e0cfbf3ef3340f13334c3c00c3c30f0f3c02
noncomputable def c497S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c497t⟩
theorem c497t_closed : every (GhostNGram.checkLocal c497M c497S 1) c497t.values = true := by
  decide +kernel
noncomputable def c497 : VerifiedNonhalting4 := ⟨c497M,
  GhostNGram.check_neverHalts c497M c497S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c497t_closed)⟩
noncomputable def c498M : Machine 4 := unpackMachine4 877988637
noncomputable def c498tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c02f034ccdf3340f100c3c3030f0c0d
noncomputable def c498tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf330cfc3333ccf3e30fbc3e0cfbf3e
noncomputable def c498t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c498tl c498tr
noncomputable def c498S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c498t⟩
theorem c498tl_closed : every (GhostNGram.checkLocal c498M c498S 1) c498tl.values = true := by
  decide +kernel
theorem c498tr_closed : every (GhostNGram.checkLocal c498M c498S 1) c498tr.values = true := by
  decide +kernel
theorem c498t_closed : every (GhostNGram.checkLocal c498M c498S 1) c498t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c498tl c498tr (by decide +kernel) c498tl_closed c498tr_closed
noncomputable def c498 : VerifiedNonhalting4 := ⟨c498M,
  GhostNGram.check_neverHalts c498M c498S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c498t_closed)⟩
noncomputable def c499M : Machine 4 := unpackMachine4 878148637
noncomputable def c499t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cf3f0cccf33cfbc3e0cfbf3ef008ccdf334c3c00c3c3003c4c3e
noncomputable def c499S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c499t⟩
theorem c499t_closed : every (GhostNGram.checkLocal c499M c499S 1) c499t.values = true := by
  decide +kernel
noncomputable def c499 : VerifiedNonhalting4 := ⟨c499M,
  GhostNGram.check_neverHalts c499M c499S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c499t_closed)⟩
noncomputable def c500M : Machine 4 := unpackMachine4 878628637
noncomputable def c500t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33cfcf3fcf833e3cfbc33f0c8ccdf334c3c00c3c3003c7c3e
noncomputable def c500S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c500t⟩
theorem c500t_closed : every (GhostNGram.checkLocal c500M c500S 1) c500t.values = true := by
  decide +kernel
noncomputable def c500 : VerifiedNonhalting4 := ⟨c500M,
  GhostNGram.check_neverHalts c500M c500S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c500t_closed)⟩
noncomputable def c501M : Machine 4 := unpackMachine4 878788637
noncomputable def c501t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cf3f0cccf33cfbc3e0cfbf3ef3340f13334c3c00c3c30f0c7c32
noncomputable def c501S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c501t⟩
theorem c501t_closed : every (GhostNGram.checkLocal c501M c501S 1) c501t.values = true := by
  decide +kernel
noncomputable def c501 : VerifiedNonhalting4 := ⟨c501M,
  GhostNGram.check_neverHalts c501M c501S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c501t_closed)⟩
noncomputable def c502M : Machine 4 := unpackMachine4 878948637
noncomputable def c502t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33cfcf3fcf833e3cfbc33f0c8ccdf334c3c00c3c3003c7c3e
noncomputable def c502S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c502t⟩
theorem c502t_closed : every (GhostNGram.checkLocal c502M c502S 1) c502t.values = true := by
  decide +kernel
noncomputable def c502 : VerifiedNonhalting4 := ⟨c502M,
  GhostNGram.check_neverHalts c502M c502S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c502t_closed)⟩
noncomputable def c503M : Machine 4 := unpackMachine4 879108637
noncomputable def c503t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33cfcf3fcf833e3cfbc33f0c8ccdf334c3c00c3c3003c7c3e
noncomputable def c503S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c503t⟩
theorem c503t_closed : every (GhostNGram.checkLocal c503M c503S 1) c503t.values = true := by
  decide +kernel
noncomputable def c503 : VerifiedNonhalting4 := ⟨c503M,
  GhostNGram.check_neverHalts c503M c503S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c503t_closed)⟩
noncomputable def c504M : Machine 4 := unpackMachine4 879428637
noncomputable def c504tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3337cfc03c7c3c00c3c3030f0cfc
noncomputable def c504tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3cfc3333ccf3ef0cbc3e0cfbf3e
noncomputable def c504t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c504tl c504tr
noncomputable def c504S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c504t⟩
theorem c504tl_closed : every (GhostNGram.checkLocal c504M c504S 1) c504tl.values = true := by
  decide +kernel
theorem c504tr_closed : every (GhostNGram.checkLocal c504M c504S 1) c504tr.values = true := by
  decide +kernel
theorem c504t_closed : every (GhostNGram.checkLocal c504M c504S 1) c504t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c504tl c504tr (by decide +kernel) c504tl_closed c504tr_closed
noncomputable def c504 : VerifiedNonhalting4 := ⟨c504M,
  GhostNGram.check_neverHalts c504M c504S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c504t_closed)⟩
noncomputable def c505M : Machine 4 := unpackMachine4 879588637
noncomputable def c505t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33cfcf3fcf833e3cfbc33f0c8ccdf334c3c00c3c3003c7c3e
noncomputable def c505S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c505t⟩
theorem c505t_closed : every (GhostNGram.checkLocal c505M c505S 1) c505t.values = true := by
  decide +kernel
noncomputable def c505 : VerifiedNonhalting4 := ⟨c505M,
  GhostNGram.check_neverHalts c505M c505S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c505t_closed)⟩
noncomputable def c506M : Machine 4 := unpackMachine4 2220868637
noncomputable def c506t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf03ccf3f3ccf3ef33433efcfbcf103c4cf130f0030c0c3c30f0f0ccd
noncomputable def c506S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c506t⟩
theorem c506t_closed : every (GhostNGram.checkLocal c506M c506S 1) c506t.values = true := by
  decide +kernel
noncomputable def c506 : VerifiedNonhalting4 := ⟨c506M,
  GhostNGram.check_neverHalts c506M c506S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c506t_closed)⟩
noncomputable def c507M : Machine 4 := unpackMachine4 6060868637
noncomputable def c507tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf8ccdf3340f100c3c3030f30f1
noncomputable def c507tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03ccf3f3ccc333cfbf3ec0cfc33
noncomputable def c507t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13118) c507tl c507tr
noncomputable def c507S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c507t⟩
theorem c507tl_closed : every (GhostNGram.checkLocal c507M c507S 1) c507tl.values = true := by
  decide +kernel
theorem c507tr_closed : every (GhostNGram.checkLocal c507M c507S 1) c507tr.values = true := by
  decide +kernel
theorem c507t_closed : every (GhostNGram.checkLocal c507M c507S 1) c507t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13118) c507tl c507tr (by decide +kernel) c507tl_closed c507tr_closed
noncomputable def c507 : VerifiedNonhalting4 := ⟨c507M,
  GhostNGram.check_neverHalts c507M c507S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c507t_closed)⟩
noncomputable def c508M : Machine 4 := unpackMachine4 8620868637
noncomputable def c508t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03c33e33cc0f100c3c3030f0ccd
noncomputable def c508S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c508t⟩
theorem c508t_closed : every (GhostNGram.checkLocal c508M c508S 1) c508t.values = true := by
  decide +kernel
noncomputable def c508 : VerifiedNonhalting4 := ⟨c508M,
  GhostNGram.check_neverHalts c508M c508S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c508t_closed)⟩
noncomputable def c509M : Machine 4 := unpackMachine4 9900868637
noncomputable def c509tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ef034ccdf3340f100c3c3030f0c0d
noncomputable def c509tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0ff0cccf3f3cff3ef0f833e3cf8c33
noncomputable def c509t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c509tl c509tr
noncomputable def c509S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c509t⟩
theorem c509tl_closed : every (GhostNGram.checkLocal c509M c509S 1) c509tl.values = true := by
  decide +kernel
theorem c509tr_closed : every (GhostNGram.checkLocal c509M c509S 1) c509tr.values = true := by
  decide +kernel
theorem c509t_closed : every (GhostNGram.checkLocal c509M c509S 1) c509t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c509tl c509tr (by decide +kernel) c509tl_closed c509tr_closed
noncomputable def c509 : VerifiedNonhalting4 := ⟨c509M,
  GhostNGram.check_neverHalts c509M c509S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c509t_closed)⟩
noncomputable def c510M : Machine 4 := unpackMachine4 11180868637
noncomputable def c510t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c0f33cfcf3fcf833e3cfbc3330f8ccdf334c3c00c3c3003c7c3e
noncomputable def c510S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c510t⟩
theorem c510t_closed : every (GhostNGram.checkLocal c510M c510S 1) c510t.values = true := by
  decide +kernel
noncomputable def c510 : VerifiedNonhalting4 := ⟨c510M,
  GhostNGram.check_neverHalts c510M c510S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c510t_closed)⟩
noncomputable def c511M : Machine 4 := unpackMachine4 12460868637
noncomputable def c511tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cfbccd0cf80f100c3c3030f0ccd
noncomputable def c511tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03c00f303ccf300ccc33f0cfcf3
noncomputable def c511t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16190) c511tl c511tr
noncomputable def c511S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c511t⟩
theorem c511tl_closed : every (GhostNGram.checkLocal c511M c511S 1) c511tl.values = true := by
  decide +kernel
theorem c511tr_closed : every (GhostNGram.checkLocal c511M c511S 1) c511tr.values = true := by
  decide +kernel
theorem c511t_closed : every (GhostNGram.checkLocal c511M c511S 1) c511t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16190) c511tl c511tr (by decide +kernel) c511tl_closed c511tr_closed
noncomputable def c511 : VerifiedNonhalting4 := ⟨c511M,
  GhostNGram.check_neverHalts c511M c511S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c511t_closed)⟩
noncomputable def c512M : Machine 4 := unpackMachine4 15020868637
noncomputable def c512t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3cfc3f3cfbf3e33ccccdf334c3c00c3c3003c433e
noncomputable def c512S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c512t⟩
theorem c512t_closed : every (GhostNGram.checkLocal c512M c512S 1) c512t.values = true := by
  decide +kernel
noncomputable def c512 : VerifiedNonhalting4 := ⟨c512M,
  GhostNGram.check_neverHalts c512M c512S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c512t_closed)⟩
noncomputable def c513M : Machine 4 := unpackMachine4 16300868637
noncomputable def c513t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cf3f0fff3e0cf8f3e33cc0f13334c3c00c3c30f0c7ccd
noncomputable def c513S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c513t⟩
theorem c513t_closed : every (GhostNGram.checkLocal c513M c513S 1) c513t.values = true := by
  decide +kernel
noncomputable def c513 : VerifiedNonhalting4 := ⟨c513M,
  GhostNGram.check_neverHalts c513M c513S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c513t_closed)⟩
noncomputable def c514M : Machine 4 := unpackMachine4 18860868637
noncomputable def c514t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cf3f0ffc333cfbf3e33ccccdf334c3c00c3c3003c433e
noncomputable def c514S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c514t⟩
theorem c514t_closed : every (GhostNGram.checkLocal c514M c514S 1) c514t.values = true := by
  decide +kernel
noncomputable def c514 : VerifiedNonhalting4 := ⟨c514M,
  GhostNGram.check_neverHalts c514M c514S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c514t_closed)⟩
noncomputable def c515M : Machine 4 := unpackMachine4 21420868637
noncomputable def c515t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c3f33cfcf33cfbccd0cfbf3e03c4cfcf3f0c3c00c3c30f0f0ccd
noncomputable def c515S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c515t⟩
theorem c515t_closed : every (GhostNGram.checkLocal c515M c515S 1) c515t.values = true := by
  decide +kernel
noncomputable def c515 : VerifiedNonhalting4 := ⟨c515M,
  GhostNGram.check_neverHalts c515M c515S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c515t_closed)⟩
noncomputable def c516M : Machine 4 := unpackMachine4 22700868637
noncomputable def c516t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0fc33e33cc0f100c3c3030f0ccd
noncomputable def c516S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c516t⟩
theorem c516t_closed : every (GhostNGram.checkLocal c516M c516S 1) c516t.values = true := by
  decide +kernel
noncomputable def c516 : VerifiedNonhalting4 := ⟨c516M,
  GhostNGram.check_neverHalts c516M c516S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c516t_closed)⟩
noncomputable def c517M : Machine 4 := unpackMachine4 23980868637
noncomputable def c517t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3f0cf8cfe33cc0f100c3c3030f0ccd
noncomputable def c517S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c517t⟩
theorem c517t_closed : every (GhostNGram.checkLocal c517M c517S 1) c517t.values = true := by
  decide +kernel
noncomputable def c517 : VerifiedNonhalting4 := ⟨c517M,
  GhostNGram.check_neverHalts c517M c517S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c517t_closed)⟩
noncomputable def c518M : Machine 4 := unpackMachine4 25260868637
noncomputable def c518t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fff0ffcfff33fcff3f0ffcff33ccccd0cf8c3c00c3c3003c43f3
noncomputable def c518S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c518t⟩
theorem c518t_closed : every (GhostNGram.checkLocal c518M c518S 1) c518t.values = true := by
  decide +kernel
noncomputable def c518 : VerifiedNonhalting4 := ⟨c518M,
  GhostNGram.check_neverHalts c518M c518S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c518t_closed)⟩
noncomputable def c519M : Machine 4 := unpackMachine4 1068868637
noncomputable def c519tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ff3cfc0ff3c3c00c3c3030f0cfc
noncomputable def c519tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3cff3e33cc33e03c4ccdf334f3e
noncomputable def c519t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c519tl c519tr
noncomputable def c519S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c519t⟩
theorem c519tl_closed : every (GhostNGram.checkLocal c519M c519S 1) c519tl.values = true := by
  decide +kernel
theorem c519tr_closed : every (GhostNGram.checkLocal c519M c519S 1) c519tr.values = true := by
  decide +kernel
theorem c519t_closed : every (GhostNGram.checkLocal c519M c519S 1) c519t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c519tl c519tr (by decide +kernel) c519tl_closed c519tr_closed
noncomputable def c519 : VerifiedNonhalting4 := ⟨c519M,
  GhostNGram.check_neverHalts c519M c519S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c519t_closed)⟩
noncomputable def c520M : Machine 4 := unpackMachine4 1134308637
noncomputable def c520t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3fcc03333cc3020f34fcd0cf80f130f0f3cf3c0030f0c3f30ffc0ccd
noncomputable def c520S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c520t⟩
theorem c520t_closed : every (GhostNGram.checkLocal c520M c520S 1) c520t.values = true := by
  decide +kernel
noncomputable def c520 : VerifiedNonhalting4 := ⟨c520M,
  GhostNGram.check_neverHalts c520M c520S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c520t_closed)⟩
noncomputable def c521M : Machine 4 := unpackMachine4 1135748637
noncomputable def c521tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c4c3c3cf3cf000c3c30fcc3ff0
noncomputable def c521tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcc33e33cc0f20f34fcd0cc83f2
noncomputable def c521t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c521tl c521tr
noncomputable def c521S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c521t⟩
theorem c521tl_closed : every (GhostNGram.checkLocal c521M c521S 1) c521tl.values = true := by
  decide +kernel
theorem c521tr_closed : every (GhostNGram.checkLocal c521M c521S 1) c521tr.values = true := by
  decide +kernel
theorem c521t_closed : every (GhostNGram.checkLocal c521M c521S 1) c521t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c521tl c521tr (by decide +kernel) c521tl_closed c521tr_closed
noncomputable def c521 : VerifiedNonhalting4 := ⟨c521M,
  GhostNGram.check_neverHalts c521M c521S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c521t_closed)⟩
noncomputable def c522M : Machine 4 := unpackMachine4 1135908637
noncomputable def c522tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfff00f1f3f3f3c33f0ffcf0f3ff030f3f3000c3c30f3c0f3c
noncomputable def c522tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fcfff333cff3e03cfcf30cfbfcd0cc83cd3337ccd3f34f3e
noncomputable def c522t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c522tl c522tr
noncomputable def c522S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c522t⟩
theorem c522tl_closed : every (GhostNGram.checkLocal c522M c522S 1) c522tl.values = true := by
  decide +kernel
theorem c522tr_closed : every (GhostNGram.checkLocal c522M c522S 1) c522tr.values = true := by
  decide +kernel
theorem c522t_closed : every (GhostNGram.checkLocal c522M c522S 1) c522t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c522tl c522tr (by decide +kernel) c522tl_closed c522tr_closed
noncomputable def c522 : VerifiedNonhalting4 := ⟨c522M,
  GhostNGram.check_neverHalts c522M c522S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c522t_closed)⟩
noncomputable def c523M : Machine 4 := unpackMachine4 11436868637
noncomputable def c523t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccf0cf83fe33cc0f100c3c3030f0ccd
noncomputable def c523S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c523t⟩
theorem c523t_closed : every (GhostNGram.checkLocal c523M c523S 1) c523t.values = true := by
  decide +kernel
noncomputable def c523 : VerifiedNonhalting4 := ⟨c523M,
  GhostNGram.check_neverHalts c523M c523S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c523t_closed)⟩
noncomputable def c524M : Machine 4 := unpackMachine4 15276868637
noncomputable def c524tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf8ccdf337c3c00c3c3030f00f1
noncomputable def c524tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ffcf333ffffefcf83fe3ff8cf3
noncomputable def c524t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3902) c524tl c524tr
noncomputable def c524S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c524t⟩
theorem c524tl_closed : every (GhostNGram.checkLocal c524M c524S 1) c524tl.values = true := by
  decide +kernel
theorem c524tr_closed : every (GhostNGram.checkLocal c524M c524S 1) c524tr.values = true := by
  decide +kernel
theorem c524t_closed : every (GhostNGram.checkLocal c524M c524S 1) c524t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3902) c524tl c524tr (by decide +kernel) c524tl_closed c524tr_closed
noncomputable def c524 : VerifiedNonhalting4 := ⟨c524M,
  GhostNGram.check_neverHalts c524M c524S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c524t_closed)⟩
noncomputable def c525M : Machine 4 := unpackMachine4 16556868637
noncomputable def c525tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcf8f3ef334c3ef0f80f1f034c3c00c3c30f0c4ccd
noncomputable def c525tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfff3fccf3f3cfc3f3ffbffe33fbcfe0ffbc33
noncomputable def c525t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16190) c525tl c525tr
noncomputable def c525S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c525t⟩
theorem c525tl_closed : every (GhostNGram.checkLocal c525M c525S 1) c525tl.values = true := by
  decide +kernel
theorem c525tr_closed : every (GhostNGram.checkLocal c525M c525S 1) c525tr.values = true := by
  decide +kernel
theorem c525t_closed : every (GhostNGram.checkLocal c525M c525S 1) c525t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16190) c525tl c525tr (by decide +kernel) c525tl_closed c525tr_closed
noncomputable def c525 : VerifiedNonhalting4 := ⟨c525M,
  GhostNGram.check_neverHalts c525M c525S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c525t_closed)⟩
noncomputable def c526M : Machine 4 := unpackMachine4 19116868637
noncomputable def c526tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f833e3cfbf3e03c4ccd00c3c3030f3ccd
noncomputable def c526tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfff3cfc3f33ffc330ff8ffefff8cf3
noncomputable def c526t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15614) c526tl c526tr
noncomputable def c526S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c526t⟩
theorem c526tl_closed : every (GhostNGram.checkLocal c526M c526S 1) c526tl.values = true := by
  decide +kernel
theorem c526tr_closed : every (GhostNGram.checkLocal c526M c526S 1) c526tr.values = true := by
  decide +kernel
theorem c526t_closed : every (GhostNGram.checkLocal c526M c526S 1) c526t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15614) c526tl c526tr (by decide +kernel) c526tl_closed c526tr_closed
noncomputable def c526 : VerifiedNonhalting4 := ⟨c526M,
  GhostNGram.check_neverHalts c526M c526S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c526t_closed)⟩
noncomputable def c527M : Machine 4 := unpackMachine4 21676868637
noncomputable def c527tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf133343fc3ff3ffcf0f0cfc00c3c3030f3cfc
noncomputable def c527tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3fccf3f3cccff0ff8ffe0cf8f3efcfbffe
noncomputable def c527t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c527tl c527tr
noncomputable def c527S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c527t⟩
theorem c527tl_closed : every (GhostNGram.checkLocal c527M c527S 1) c527tl.values = true := by
  decide +kernel
theorem c527tr_closed : every (GhostNGram.checkLocal c527M c527S 1) c527tr.values = true := by
  decide +kernel
theorem c527t_closed : every (GhostNGram.checkLocal c527M c527S 1) c527t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c527tl c527tr (by decide +kernel) c527tl_closed c527tr_closed
noncomputable def c527 : VerifiedNonhalting4 := ⟨c527M,
  GhostNGram.check_neverHalts c527M c527S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c527t_closed)⟩
noncomputable def c528M : Machine 4 := unpackMachine4 24236868637
noncomputable def c528t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcff0cf83fe33cc0f100c3c3030f0ccd
noncomputable def c528S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c528t⟩
theorem c528t_closed : every (GhostNGram.checkLocal c528M c528S 1) c528t.values = true := by
  decide +kernel
noncomputable def c528 : VerifiedNonhalting4 := ⟨c528M,
  GhostNGram.check_neverHalts c528M c528S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c528t_closed)⟩
noncomputable def c529M : Machine 4 := unpackMachine4 2540868637
noncomputable def c529t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf333433e33cc0fc00c3c3030f00f1
noncomputable def c529S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c529t⟩
theorem c529t_closed : every (GhostNGram.checkLocal c529M c529S 1) c529t.values = true := by
  decide +kernel
noncomputable def c529 : VerifiedNonhalting4 := ⟨c529M,
  GhostNGram.check_neverHalts c529M c529S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c529t_closed)⟩
noncomputable def c530M : Machine 4 := unpackMachine4 6380868637
noncomputable def c530t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33c3cf3fcccf30fcc00f00ccccd0cf8c3c00c3c3003c40f3
noncomputable def c530S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c530t⟩
theorem c530t_closed : every (GhostNGram.checkLocal c530M c530S 1) c530t.values = true := by
  decide +kernel
noncomputable def c530 : VerifiedNonhalting4 := ⟨c530M,
  GhostNGram.check_neverHalts c530M c530S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c530t_closed)⟩
noncomputable def c531M : Machine 4 := unpackMachine4 8940868637
noncomputable def c531t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cf33ccff33f340f1333433e30f3cf0ffc033000c3c30fcc0f3c
noncomputable def c531S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c531t⟩
theorem c531t_closed : every (GhostNGram.checkLocal c531M c531S 1) c531t.values = true := by
  decide +kernel
noncomputable def c531 : VerifiedNonhalting4 := ⟨c531M,
  GhostNGram.check_neverHalts c531M c531S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c531t_closed)⟩
noncomputable def c532M : Machine 4 := unpackMachine4 12780868637
noncomputable def c532tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c4c3c3cf3cf000c3c30fcc3ff0
noncomputable def c532tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c3f33fcc0f33f3433e0ccccf3
noncomputable def c532t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c532tl c532tr
noncomputable def c532S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c532t⟩
theorem c532tl_closed : every (GhostNGram.checkLocal c532M c532S 1) c532tl.values = true := by
  decide +kernel
theorem c532tr_closed : every (GhostNGram.checkLocal c532M c532S 1) c532tr.values = true := by
  decide +kernel
theorem c532t_closed : every (GhostNGram.checkLocal c532M c532S 1) c532t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c532tl c532tr (by decide +kernel) c532tl_closed c532tr_closed
noncomputable def c532 : VerifiedNonhalting4 := ⟨c532M,
  GhostNGram.check_neverHalts c532M c532S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c532t_closed)⟩
noncomputable def c533M : Machine 4 := unpackMachine4 15340868637
noncomputable def c533tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3337cfc03c7c3c00c3c3030f0cfc
noncomputable def c533tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccf30cf8f3efcfbcf3
noncomputable def c533t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c533tl c533tr
noncomputable def c533S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c533t⟩
theorem c533tl_closed : every (GhostNGram.checkLocal c533M c533S 1) c533tl.values = true := by
  decide +kernel
theorem c533tr_closed : every (GhostNGram.checkLocal c533M c533S 1) c533tr.values = true := by
  decide +kernel
theorem c533t_closed : every (GhostNGram.checkLocal c533M c533S 1) c533t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c533tl c533tr (by decide +kernel) c533tl_closed c533tr_closed
noncomputable def c533 : VerifiedNonhalting4 := ⟨c533M,
  GhostNGram.check_neverHalts c533M c533S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c533t_closed)⟩
noncomputable def c534M : Machine 4 := unpackMachine4 16620868637
noncomputable def c534t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffc33e33cc0f100c3c3030f0ccd
noncomputable def c534S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c534t⟩
theorem c534t_closed : every (GhostNGram.checkLocal c534M c534S 1) c534t.values = true := by
  decide +kernel
noncomputable def c534 : VerifiedNonhalting4 := ⟨c534M,
  GhostNGram.check_neverHalts c534M c534S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c534t_closed)⟩
noncomputable def c535M : Machine 4 := unpackMachine4 19180868637
noncomputable def c535tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3ef33433e3cf80f100c3c3030f0ccd
noncomputable def c535tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccff33cfcf3f0ffcff
noncomputable def c535t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15411) c535tl c535tr
noncomputable def c535S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c535t⟩
theorem c535tl_closed : every (GhostNGram.checkLocal c535M c535S 1) c535tl.values = true := by
  decide +kernel
theorem c535tr_closed : every (GhostNGram.checkLocal c535M c535S 1) c535tr.values = true := by
  decide +kernel
theorem c535t_closed : every (GhostNGram.checkLocal c535M c535S 1) c535t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15411) c535tl c535tr (by decide +kernel) c535tl_closed c535tr_closed
noncomputable def c535 : VerifiedNonhalting4 := ⟨c535M,
  GhostNGram.check_neverHalts c535M c535S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c535t_closed)⟩
noncomputable def c536M : Machine 4 := unpackMachine4 21740868637
noncomputable def c536tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c43f10ff0ffcfff3c3c33f03f000c3c3030f3cfc
noncomputable def c536tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffcff3ffcc3fffcf8cf3f33433e3cfbcf3
noncomputable def c536t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c536tl c536tr
noncomputable def c536S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c536t⟩
theorem c536tl_closed : every (GhostNGram.checkLocal c536M c536S 1) c536tl.values = true := by
  decide +kernel
theorem c536tr_closed : every (GhostNGram.checkLocal c536M c536S 1) c536tr.values = true := by
  decide +kernel
theorem c536t_closed : every (GhostNGram.checkLocal c536M c536S 1) c536t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c536tl c536tr (by decide +kernel) c536tl_closed c536tr_closed
noncomputable def c536 : VerifiedNonhalting4 := ⟨c536M,
  GhostNGram.check_neverHalts c536M c536S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c536t_closed)⟩
noncomputable def c537M : Machine 4 := unpackMachine4 23020868637
noncomputable def c537tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x16b17c66f2b3ac5f19bcacea000e6f005a8df19bcacea37c66f0b59800038c9d660000e32b338000180000000006000538000180000a0000e3005a80039bc
noncomputable def c537tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x9d66000d0740028df1455000117c4a04002800341d2d66000d076759be2fac40000000ca04002be2fac42d6601beb12759806fac42d66f8beb100000df1281
noncomputable def c537tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 671546052) c537tll c537tlr
noncomputable def c537trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x2d56000de8e75580037a3acea01a173805abe285ceaceaf8a173800000686960000f8a1a58b59c5f14559d6637c5154002c5f14559d6717c515405a80685ce
noncomputable def c537trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x1be2dc0003e2f8b7acea01be2bc05abe2f8afaceaf8be2be755c5f17a3001b17c5e8c0068df17a32d5637c5e8e7558df17a32d5717c5e8c05a806f8af
noncomputable def c537tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1744844707) c537trl c537trr
noncomputable def c537t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 779953837141) c537tl c537tr
noncomputable def c537S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x22f88df17c5e01bc0018000), (unpackWindows 6 3 5 0x2b3a80b59d665acc0028000), c537t⟩
theorem c537tll_closed : every (GhostNGram.checkLocal c537M c537S 2) c537tll.values = true := by
  decide +kernel
theorem c537tlr_closed : every (GhostNGram.checkLocal c537M c537S 2) c537tlr.values = true := by
  decide +kernel
theorem c537tl_closed : every (GhostNGram.checkLocal c537M c537S 2) c537tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 671546052) c537tll c537tlr (by decide +kernel) c537tll_closed c537tlr_closed
theorem c537trl_closed : every (GhostNGram.checkLocal c537M c537S 2) c537trl.values = true := by
  decide +kernel
theorem c537trr_closed : every (GhostNGram.checkLocal c537M c537S 2) c537trr.values = true := by
  decide +kernel
theorem c537tr_closed : every (GhostNGram.checkLocal c537M c537S 2) c537tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1744844707) c537trl c537trr (by decide +kernel) c537trl_closed c537trr_closed
theorem c537t_closed : every (GhostNGram.checkLocal c537M c537S 2) c537t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 779953837141) c537tl c537tr (by decide +kernel) c537tl_closed c537tr_closed
noncomputable def c537 : VerifiedNonhalting4 := ⟨c537M,
  GhostNGram.check_neverHalts c537M c537S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c537t_closed)⟩
noncomputable def c538M : Machine 4 := unpackMachine4 25580868637
noncomputable def c538t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffccf30fccff303c4ccd00c3c3030f033e
noncomputable def c538S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c538t⟩
theorem c538t_closed : every (GhostNGram.checkLocal c538M c538S 1) c538t.values = true := by
  decide +kernel
noncomputable def c538 : VerifiedNonhalting4 := ⟨c538M,
  GhostNGram.check_neverHalts c538M c538S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c538t_closed)⟩
noncomputable def c539M : Machine 4 := unpackMachine4 51268637
noncomputable def c539tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f0cfcf0f0f3cfcf3cf0ffc3f3000c3c3003c0c3c
noncomputable def c539tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3efcf8fcdff3433e0fc4ccd3ff3ffc03c7ccd
noncomputable def c539t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15612) c539tl c539tr
noncomputable def c539S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c539t⟩
theorem c539tl_closed : every (GhostNGram.checkLocal c539M c539S 1) c539tl.values = true := by
  decide +kernel
theorem c539tr_closed : every (GhostNGram.checkLocal c539M c539S 1) c539tr.values = true := by
  decide +kernel
theorem c539t_closed : every (GhostNGram.checkLocal c539M c539S 1) c539t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15612) c539tl c539tr (by decide +kernel) c539tl_closed c539tr_closed
noncomputable def c539 : VerifiedNonhalting4 := ⟨c539M,
  GhostNGram.check_neverHalts c539M c539S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c539t_closed)⟩
noncomputable def c540M : Machine 4 := unpackMachine4 54468637
noncomputable def c540t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfcd0cf8f3c03c4ccdf3c3ff000c3c30fcc0c3c
noncomputable def c540S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c540t⟩
theorem c540t_closed : every (GhostNGram.checkLocal c540M c540S 1) c540t.values = true := by
  decide +kernel
noncomputable def c540 : VerifiedNonhalting4 := ⟨c540M,
  GhostNGram.check_neverHalts c540M c540S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c540t_closed)⟩
noncomputable def c541M : Machine 4 := unpackMachine4 2618308637
noncomputable def c541t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc3c0cc200cf800f1000c0f0300c0f030cd
noncomputable def c541S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 2 3 2 0xc0), c541t⟩
theorem c541t_closed : every (GhostNGram.checkLocal c541M c541S 2) c541t.values = true := by
  decide +kernel
noncomputable def c541 : VerifiedNonhalting4 := ⟨c541M,
  GhostNGram.check_neverHalts c541M c541S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c541t_closed)⟩
noncomputable def c542M : Machine 4 := unpackMachine4 7738308637
noncomputable def c542t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3c30f0308ccd3f3433e3cf3ff030f3f3000c3c30f3c00f1
noncomputable def c542S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c542t⟩
theorem c542t_closed : every (GhostNGram.checkLocal c542M c542S 1) c542t.values = true := by
  decide +kernel
noncomputable def c542 : VerifiedNonhalting4 := ⟨c542M,
  GhostNGram.check_neverHalts c542M c542S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c542t_closed)⟩
noncomputable def c543M : Machine 4 := unpackMachine4 15418308637
noncomputable def c543tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3c30f3c3c3cf3cf000c3c30fcc3ff0
noncomputable def c543tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccd3fc4c0d3c340f1fff0c313cc4cf1
noncomputable def c543tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15612) c543tll c543tlr
noncomputable def c543trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfe0cf8f3efcf83c23f37fcd030803e
noncomputable def c543trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffc33f03ffffef3f83fe3ff803f
noncomputable def c543tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c543trl c543trr
noncomputable def c543t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c543tl c543tr
noncomputable def c543S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c543t⟩
theorem c543tll_closed : every (GhostNGram.checkLocal c543M c543S 1) c543tll.values = true := by
  decide +kernel
theorem c543tlr_closed : every (GhostNGram.checkLocal c543M c543S 1) c543tlr.values = true := by
  decide +kernel
theorem c543tl_closed : every (GhostNGram.checkLocal c543M c543S 1) c543tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15612) c543tll c543tlr (by decide +kernel) c543tll_closed c543tlr_closed
theorem c543trl_closed : every (GhostNGram.checkLocal c543M c543S 1) c543trl.values = true := by
  decide +kernel
theorem c543trr_closed : every (GhostNGram.checkLocal c543M c543S 1) c543trr.values = true := by
  decide +kernel
theorem c543tr_closed : every (GhostNGram.checkLocal c543M c543S 1) c543tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c543trl c543trr (by decide +kernel) c543trl_closed c543trr_closed
theorem c543t_closed : every (GhostNGram.checkLocal c543M c543S 1) c543t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c543tl c543tr (by decide +kernel) c543tl_closed c543tr_closed
noncomputable def c543 : VerifiedNonhalting4 := ⟨c543M,
  GhostNGram.check_neverHalts c543M c543S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c543t_closed)⟩
noncomputable def c544M : Machine 4 := unpackMachine4 20538308637
noncomputable def c544tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3c0fc3ff030f00f000c3c30fcc3cf0
noncomputable def c544tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33340f10fc4ffcfcf0cfcf3f3ffc
noncomputable def c544tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3900) c544tll c544tlr
noncomputable def c544trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f8f3efcf83c23f37fcd030833e
noncomputable def c544trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffc33f03ffffef3f83fe3ff803f
noncomputable def c544tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c544trl c544trr
noncomputable def c544t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c544tl c544tr
noncomputable def c544S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c544t⟩
theorem c544tll_closed : every (GhostNGram.checkLocal c544M c544S 1) c544tll.values = true := by
  decide +kernel
theorem c544tlr_closed : every (GhostNGram.checkLocal c544M c544S 1) c544tlr.values = true := by
  decide +kernel
theorem c544tl_closed : every (GhostNGram.checkLocal c544M c544S 1) c544tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3900) c544tll c544tlr (by decide +kernel) c544tll_closed c544tlr_closed
theorem c544trl_closed : every (GhostNGram.checkLocal c544M c544S 1) c544trl.values = true := by
  decide +kernel
theorem c544trr_closed : every (GhostNGram.checkLocal c544M c544S 1) c544trr.values = true := by
  decide +kernel
theorem c544tr_closed : every (GhostNGram.checkLocal c544M c544S 1) c544tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c544trl c544trr (by decide +kernel) c544trl_closed c544trr_closed
theorem c544t_closed : every (GhostNGram.checkLocal c544M c544S 1) c544t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c544tl c544tr (by decide +kernel) c544tl_closed c544tr_closed
noncomputable def c544 : VerifiedNonhalting4 := ⟨c544M,
  GhostNGram.check_neverHalts c544M c544S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c544t_closed)⟩
noncomputable def c545M : Machine 4 := unpackMachine4 21818308637
noncomputable def c545t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfc33f0308ccd3f3433e3cf3ff030f3f3000c3c30f3c00f1
noncomputable def c545S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c545t⟩
theorem c545t_closed : every (GhostNGram.checkLocal c545M c545S 1) c545t.values = true := by
  decide +kernel
noncomputable def c545 : VerifiedNonhalting4 := ⟨c545M,
  GhostNGram.check_neverHalts c545M c545S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c545t_closed)⟩
noncomputable def c546M : Machine 4 := unpackMachine4 23098308637
noncomputable def c546t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfc33f0308ccd3f3433e3cf3ff030f3f3000c3c30f3c00f1
noncomputable def c546S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c546t⟩
theorem c546t_closed : every (GhostNGram.checkLocal c546M c546S 1) c546t.values = true := by
  decide +kernel
noncomputable def c546 : VerifiedNonhalting4 := ⟨c546M,
  GhostNGram.check_neverHalts c546M c546S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c546t_closed)⟩
noncomputable def c547M : Machine 4 := unpackMachine4 123108637
noncomputable def c547tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3c4ffcfff0cfc3cf3f3cf3f0c3c0fc3ff003c0030f0c3f30f3c3c3c
noncomputable def c547tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0cffefffbcfe03f8cfe0ff8f3e0f0833eff34ccdf334fcd030bf3e
noncomputable def c547t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c547tl c547tr
noncomputable def c547S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c547t⟩
theorem c547tl_closed : every (GhostNGram.checkLocal c547M c547S 1) c547tl.values = true := by
  decide +kernel
theorem c547tr_closed : every (GhostNGram.checkLocal c547M c547S 1) c547tr.values = true := by
  decide +kernel
theorem c547t_closed : every (GhostNGram.checkLocal c547M c547S 1) c547t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c547tl c547tr (by decide +kernel) c547tl_closed c547tr_closed
noncomputable def c547 : VerifiedNonhalting4 := ⟨c547M,
  GhostNGram.check_neverHalts c547M c547S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c547t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part149
