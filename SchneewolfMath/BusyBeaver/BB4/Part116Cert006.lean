import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part116
noncomputable def c414M : Machine 4 := unpackMachine4 15263137217
noncomputable def c414tll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 15 0x786150f5e14d0001d43d7853401e150f5e14d8612c02546cf400000000c4011e12c02546cf6184b00071b3d8614c070f5d0218532543d7401e14c070f5d0001d32543d7400000000000c0001df000017301e14c950f5d00784b00000401
noncomputable def c414tlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 14 0x84b1000001c08b6d80000070284b6c000061c4786101c3cb5d86184070f2d7400070005e17d1e184950f2d7401e100000b5d00784950f2d76186170f5e14d00785c3d78534786170f5e14d84b6c0009614618612543cb5d
noncomputable def c414tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 589756202606925) c414tll c414tlr
noncomputable def c414trl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 14 0x6d81c0000240c000000030f138612c070f41ba184b2543d06e1e12c070f41b8b1070000090386184950f40b801e12543d02e1e184950f40b8b6d80002541e000100000303a12c40002541e2db6000007098784b2543d06e
noncomputable def c414trr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 14 0x1e18543d04e1e186150f413870001d43d04e1e12db00950f6384b6c001c3d8c01e150f4138786185c3d04cbc01e170f4132f1e185c3d04cbc786150f4132f8612c02543c4c01e150f4132f8618543d04cbc000700031f3f
noncomputable def c414tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 132263527649043) c414trl c414trr
noncomputable def c414t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 12830466) c414tl c414tr
noncomputable def c414S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 6 0x1c00950070f2543c000c000240000), (unpackWindows 10 3 6 0x8618478610078612db2db62184b1e12c000784b100000), c414t⟩
theorem c414tll_closed : every (GhostNGram.checkLocal c414M c414S 2) c414tll.values = true := by
  decide +kernel
theorem c414tlr_closed : every (GhostNGram.checkLocal c414M c414S 2) c414tlr.values = true := by
  decide +kernel
theorem c414tl_closed : every (GhostNGram.checkLocal c414M c414S 2) c414tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 589756202606925) c414tll c414tlr (by decide +kernel) c414tll_closed c414tlr_closed
theorem c414trl_closed : every (GhostNGram.checkLocal c414M c414S 2) c414trl.values = true := by
  decide +kernel
theorem c414trr_closed : every (GhostNGram.checkLocal c414M c414S 2) c414trr.values = true := by
  decide +kernel
theorem c414tr_closed : every (GhostNGram.checkLocal c414M c414S 2) c414tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 132263527649043) c414trl c414trr (by decide +kernel) c414trl_closed c414trr_closed
theorem c414t_closed : every (GhostNGram.checkLocal c414M c414S 2) c414t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 12830466) c414tl c414tr (by decide +kernel) c414tl_closed c414tr_closed
noncomputable def c414 : VerifiedNonhalting4 := ⟨c414M,
  GhostNGram.check_neverHalts c414M c414S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c414t_closed)⟩
noncomputable def c415M : Machine 4 := unpackMachine4 15263177217
noncomputable def c415tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fd03043c133f7cf000c3c30fcc3ff0
noncomputable def c415tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3f00cc33330fc0ce03c800e0c383ce
noncomputable def c415t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c415tl c415tr
noncomputable def c415S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c415t⟩
theorem c415tl_closed : every (GhostNGram.checkLocal c415M c415S 1) c415tl.values = true := by
  decide +kernel
theorem c415tr_closed : every (GhostNGram.checkLocal c415M c415S 1) c415tr.values = true := by
  decide +kernel
theorem c415t_closed : every (GhostNGram.checkLocal c415M c415S 1) c415t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c415tl c415tr (by decide +kernel) c415tl_closed c415tr_closed
noncomputable def c415 : VerifiedNonhalting4 := ⟨c415M,
  GhostNGram.check_neverHalts c415M c415S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c415t_closed)⟩
noncomputable def c416M : Machine 4 := unpackMachine4 15263185217
noncomputable def c416t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3cfc33330fc3ce003830e00ccffd0304cfdf3c0030f0c3f30ffc00f2
noncomputable def c416S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c416t⟩
theorem c416t_closed : every (GhostNGram.checkLocal c416M c416S 1) c416t.values = true := by
  decide +kernel
noncomputable def c416 : VerifiedNonhalting4 := ⟨c416M,
  GhostNGram.check_neverHalts c416M c416S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c416t_closed)⟩
noncomputable def c417M : Machine 4 := unpackMachine4 16543041217
noncomputable def c417tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xf79000038201eeea36584008d28d96101ef4a36584008a5cd96100000000600000000320101ee00024a4008ba8d961
noncomputable def c417tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x3de4ea528d8f7925d4a360464ea528d8119012ea3600000534e08002000050e3de40025c7811925d4a36
noncomputable def c417tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 57709442) c417tll c417tlr
noncomputable def c417trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x39b889fbc8e000120c00051b848300000029a4c003a5cdc5e3de54a528d80003a8dc4600014a37118003d28dc5e
noncomputable def c417trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x1ef4a51b2c07bba946cb00234a51b2c008a5d46cb000f46e2e9c003800abb701ee04b9b2c008ba946cb
noncomputable def c417tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 85690527) c417trl c417trr
noncomputable def c417t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 75516955190) c417tl c417tr
noncomputable def c417S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x146e294a3a944ba804ba946ba8d4b9a00280048000), (unpackWindows 5 3 5 0xf73de400440038000), c417t⟩
theorem c417tll_closed : every (GhostNGram.checkLocal c417M c417S 2) c417tll.values = true := by
  decide +kernel
theorem c417tlr_closed : every (GhostNGram.checkLocal c417M c417S 2) c417tlr.values = true := by
  decide +kernel
theorem c417tl_closed : every (GhostNGram.checkLocal c417M c417S 2) c417tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 57709442) c417tll c417tlr (by decide +kernel) c417tll_closed c417tlr_closed
theorem c417trl_closed : every (GhostNGram.checkLocal c417M c417S 2) c417trl.values = true := by
  decide +kernel
theorem c417trr_closed : every (GhostNGram.checkLocal c417M c417S 2) c417trr.values = true := by
  decide +kernel
theorem c417tr_closed : every (GhostNGram.checkLocal c417M c417S 2) c417tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 85690527) c417trl c417trr (by decide +kernel) c417trl_closed c417trr_closed
theorem c417t_closed : every (GhostNGram.checkLocal c417M c417S 2) c417t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 75516955190) c417tl c417tr (by decide +kernel) c417tl_closed c417tr_closed
noncomputable def c417 : VerifiedNonhalting4 := ⟨c417M,
  GhostNGram.check_neverHalts c417M c417S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c417t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part116
