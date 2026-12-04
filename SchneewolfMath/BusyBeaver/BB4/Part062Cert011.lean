import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part062
noncomputable def c956M : Machine 4 := unpackMachine4 3887389487
noncomputable def c956tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3ff3c3c0003f003c00000030c0cc300c3c0
noncomputable def c956tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3fcc43f31cfcc40031cfff0fffcffff00f31
noncomputable def c956tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16380) c956tll c956tlr
noncomputable def c956trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcfc800f2c03c8c03200c34c30df0c343032
noncomputable def c956trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfcf3c33cf3cf3c300ffcfc8c0fef03fb300f
noncomputable def c956tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62450) c956trl c956trr
noncomputable def c956t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261937) c956tl c956tr
noncomputable def c956S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0x3f3f30fc300), c956t⟩
theorem c956tll_closed : every (GhostNGram.checkLocal c956M c956S 2) c956tll.values = true := by
  decide +kernel
theorem c956tlr_closed : every (GhostNGram.checkLocal c956M c956S 2) c956tlr.values = true := by
  decide +kernel
theorem c956tl_closed : every (GhostNGram.checkLocal c956M c956S 2) c956tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16380) c956tll c956tlr (by decide +kernel) c956tll_closed c956tlr_closed
theorem c956trl_closed : every (GhostNGram.checkLocal c956M c956S 2) c956trl.values = true := by
  decide +kernel
theorem c956trr_closed : every (GhostNGram.checkLocal c956M c956S 2) c956trr.values = true := by
  decide +kernel
theorem c956tr_closed : every (GhostNGram.checkLocal c956M c956S 2) c956tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62450) c956trl c956trr (by decide +kernel) c956trl_closed c956trr_closed
theorem c956t_closed : every (GhostNGram.checkLocal c956M c956S 2) c956t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261937) c956tl c956tr (by decide +kernel) c956tl_closed c956tr_closed
noncomputable def c956 : VerifiedNonhalting4 := ⟨c956M,
  GhostNGram.check_neverHalts c956M c956S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c956t_closed)⟩
noncomputable def c957M : Machine 4 := unpackMachine4 3906597487
noncomputable def c957tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0c4c3133f3cfc00c403c03f0cc00003000f3030fc
noncomputable def c957tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x303fc0f300c0c3c30f03230c8f0d0c3730dfc37c32
noncomputable def c957t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15409) c957tl c957tr
noncomputable def c957S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c957t⟩
theorem c957tl_closed : every (GhostNGram.checkLocal c957M c957S 1) c957tl.values = true := by
  decide +kernel
theorem c957tr_closed : every (GhostNGram.checkLocal c957M c957S 1) c957tr.values = true := by
  decide +kernel
theorem c957t_closed : every (GhostNGram.checkLocal c957M c957S 1) c957t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15409) c957tl c957tr (by decide +kernel) c957tl_closed c957tr_closed
noncomputable def c957 : VerifiedNonhalting4 := ⟨c957M,
  GhostNGram.check_neverHalts c957M c957S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c957t_closed)⟩
noncomputable def c958M : Machine 4 := unpackMachine4 3970597487
noncomputable def c958t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3303f03230c800300c400d0000cc003f030d
noncomputable def c958S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c958t⟩
theorem c958t_closed : every (GhostNGram.checkLocal c958M c958S 1) c958t.values = true := by
  decide +kernel
noncomputable def c958 : VerifiedNonhalting4 := ⟨c958M,
  GhostNGram.check_neverHalts c958M c958S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c958t_closed)⟩
noncomputable def c959M : Machine 4 := unpackMachine4 4226597487
noncomputable def c959tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0c80310c34fc0000030033000fc
noncomputable def c959tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c3c3c3303f3f2ccc8f32c3c80c3
noncomputable def c959t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c959tl c959tr
noncomputable def c959S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c959t⟩
theorem c959tl_closed : every (GhostNGram.checkLocal c959M c959S 1) c959tl.values = true := by
  decide +kernel
theorem c959tr_closed : every (GhostNGram.checkLocal c959M c959S 1) c959tr.values = true := by
  decide +kernel
theorem c959t_closed : every (GhostNGram.checkLocal c959M c959S 1) c959t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c959tl c959tr (by decide +kernel) c959tl_closed c959tr_closed
noncomputable def c959 : VerifiedNonhalting4 := ⟨c959M,
  GhostNGram.check_neverHalts c959M c959S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c959t_closed)⟩
noncomputable def c960M : Machine 4 := unpackMachine4 4418597487
noncomputable def c960tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33320c3703230c80fc0000cc03f00031
noncomputable def c960tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c3c3c3303c303c3cb3f2000c0c3
noncomputable def c960t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c960tl c960tr
noncomputable def c960S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c960t⟩
theorem c960tl_closed : every (GhostNGram.checkLocal c960M c960S 1) c960tl.values = true := by
  decide +kernel
theorem c960tr_closed : every (GhostNGram.checkLocal c960M c960S 1) c960tr.values = true := by
  decide +kernel
theorem c960t_closed : every (GhostNGram.checkLocal c960M c960S 1) c960t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c960tl c960tr (by decide +kernel) c960tl_closed c960tr_closed
noncomputable def c960 : VerifiedNonhalting4 := ⟨c960M,
  GhostNGram.check_neverHalts c960M c960S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c960t_closed)⟩
noncomputable def c961M : Machine 4 := unpackMachine4 4546597487
noncomputable def c961tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x300d3037031c3f00310037cc030f3c000000c0033000fc
noncomputable def c961tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3ccc0fc0cfc3303cf03230c8f0d0c3730dfc34033
noncomputable def c961t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15373) c961tl c961tr
noncomputable def c961S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c961t⟩
theorem c961tl_closed : every (GhostNGram.checkLocal c961M c961S 1) c961tl.values = true := by
  decide +kernel
theorem c961tr_closed : every (GhostNGram.checkLocal c961M c961S 1) c961tr.values = true := by
  decide +kernel
theorem c961t_closed : every (GhostNGram.checkLocal c961M c961S 1) c961t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15373) c961tl c961tr (by decide +kernel) c961tl_closed c961tr_closed
noncomputable def c961 : VerifiedNonhalting4 := ⟨c961M,
  GhostNGram.check_neverHalts c961M c961S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c961t_closed)⟩
noncomputable def c962M : Machine 4 := unpackMachine4 4610597487
noncomputable def c962tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc313037cfc00c703103f30fc0000cc0f300cfc
noncomputable def c962tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0ff03f03303cf0f3c0c8c32cc34f0dfc37c32
noncomputable def c962t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 781) c962tl c962tr
noncomputable def c962S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c962t⟩
theorem c962tl_closed : every (GhostNGram.checkLocal c962M c962S 1) c962tl.values = true := by
  decide +kernel
theorem c962tr_closed : every (GhostNGram.checkLocal c962M c962S 1) c962tr.values = true := by
  decide +kernel
theorem c962t_closed : every (GhostNGram.checkLocal c962M c962S 1) c962t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 781) c962tl c962tr (by decide +kernel) c962tl_closed c962tr_closed
noncomputable def c962 : VerifiedNonhalting4 := ⟨c962M,
  GhostNGram.check_neverHalts c962M c962S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c962t_closed)⟩
noncomputable def c963M : Machine 4 := unpackMachine4 4738597487
noncomputable def c963t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0fc0c8c3203cc0310000cc003f030d
noncomputable def c963S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c963t⟩
theorem c963t_closed : every (GhostNGram.checkLocal c963M c963S 1) c963t.values = true := by
  decide +kernel
noncomputable def c963 : VerifiedNonhalting4 := ⟨c963M,
  GhostNGram.check_neverHalts c963M c963S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c963t_closed)⟩
noncomputable def c964M : Machine 4 := unpackMachine4 5058597487
noncomputable def c964t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303cc3203cc3f300c430d0000cc003f3032
noncomputable def c964S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c964t⟩
theorem c964t_closed : every (GhostNGram.checkLocal c964M c964S 1) c964t.values = true := by
  decide +kernel
noncomputable def c964 : VerifiedNonhalting4 := ⟨c964M,
  GhostNGram.check_neverHalts c964M c964S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c964t_closed)⟩
noncomputable def c965M : Machine 4 := unpackMachine4 3842613487
noncomputable def c965t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x303cf0fc3cb3323ccb3f2c0c80310c34fc00000cc003f0c32
noncomputable def c965S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c965t⟩
theorem c965t_closed : every (GhostNGram.checkLocal c965M c965S 1) c965t.values = true := by
  decide +kernel
noncomputable def c965 : VerifiedNonhalting4 := ⟨c965M,
  GhostNGram.check_neverHalts c965M c965S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c965t_closed)⟩
noncomputable def c966M : Machine 4 := unpackMachine4 3842621487
noncomputable def c966t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x303cf0fc3cb3323ccb3f2c0c80310c34fc00000cc003f0c32
noncomputable def c966S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c966t⟩
theorem c966t_closed : every (GhostNGram.checkLocal c966M c966S 1) c966t.values = true := by
  decide +kernel
noncomputable def c966 : VerifiedNonhalting4 := ⟨c966M,
  GhostNGram.check_neverHalts c966M c966S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c966t_closed)⟩
noncomputable def c967M : Machine 4 := unpackMachine4 3845829487
noncomputable def c967tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x7da934ea0c1f6a1d3a8307da894ea0c000030e979400000000400000698710000000025e51f6a00fa830
noncomputable def c967tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x167d4f561f67cd29d587d9fa9a7561f679d29d580001a6756f00078007d587d9e03a7561f67a529d58
noncomputable def c967tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2158869588016) c967tlll c967tllr
noncomputable def c967tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x3e98f400030e22810001a9e98b40fb4f497e400173d4f5600fb1f497e403ec9d25f900000002281
noncomputable def c967tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x13d30e080fb000038200007d30e080fb2750cd103ec94e98f40fb4d3a63d03ec7d433440fb4f50cd1
noncomputable def c967tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 67407947325) c967tlrl c967tlrr
noncomputable def c967tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1517632856) c967tll c967tlr
noncomputable def c967trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x2ed34ea6c80bb1d3a9b202ec94ea6c80fb4f4ca1e000ba61d2280fb1f4ca1e03ec9d328780bb00fa9b2
noncomputable def c967trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xb3ec03a53a8007a74cedab3ec001d3a9f6ccd3a4c27db203e9309f6c9d3a4c27db294e9309f6cea7a4c2
noncomputable def c967trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 50309081522) c967trll c967trlr
noncomputable def c967trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x173d32ddc0059f4cb7700169d32dddf67cd3ab277d9e74eac9df67a53ab277d9fa9eac9c007e987b27b3ed3d4d3a80078000b27b3ec7d4d3aacfb25294eab3ed34a53aacfb6a694eab3ec9d4d3a9f6780fab27
noncomputable def c967tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3091064853738) c967trl c967trr
noncomputable def c967t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 671089802) c967tl c967tr
noncomputable def c967S : GhostNGram.Certificate 4 := ⟨(unpackWindows 19 3 5 0x1a9ea69d253a3a7403ea7a9a7533ea73d313a61f4cd4d334a52949d2901d3a61c0038000), (unpackWindows 5 3 5 0x1f67d9e003c0058000), c967t⟩
theorem c967tlll_closed : every (GhostNGram.checkLocal c967M c967S 2) c967tlll.values = true := by
  decide +kernel
theorem c967tllr_closed : every (GhostNGram.checkLocal c967M c967S 2) c967tllr.values = true := by
  decide +kernel
theorem c967tll_closed : every (GhostNGram.checkLocal c967M c967S 2) c967tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2158869588016) c967tlll c967tllr (by decide +kernel) c967tlll_closed c967tllr_closed
theorem c967tlrl_closed : every (GhostNGram.checkLocal c967M c967S 2) c967tlrl.values = true := by
  decide +kernel
theorem c967tlrr_closed : every (GhostNGram.checkLocal c967M c967S 2) c967tlrr.values = true := by
  decide +kernel
theorem c967tlr_closed : every (GhostNGram.checkLocal c967M c967S 2) c967tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 67407947325) c967tlrl c967tlrr (by decide +kernel) c967tlrl_closed c967tlrr_closed
theorem c967tl_closed : every (GhostNGram.checkLocal c967M c967S 2) c967tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1517632856) c967tll c967tlr (by decide +kernel) c967tll_closed c967tlr_closed
theorem c967trll_closed : every (GhostNGram.checkLocal c967M c967S 2) c967trll.values = true := by
  decide +kernel
theorem c967trlr_closed : every (GhostNGram.checkLocal c967M c967S 2) c967trlr.values = true := by
  decide +kernel
theorem c967trl_closed : every (GhostNGram.checkLocal c967M c967S 2) c967trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 50309081522) c967trll c967trlr (by decide +kernel) c967trll_closed c967trlr_closed
theorem c967trr_closed : every (GhostNGram.checkLocal c967M c967S 2) c967trr.values = true := by
  decide +kernel
theorem c967tr_closed : every (GhostNGram.checkLocal c967M c967S 2) c967tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3091064853738) c967trl c967trr (by decide +kernel) c967trl_closed c967trr_closed
theorem c967t_closed : every (GhostNGram.checkLocal c967M c967S 2) c967t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 671089802) c967tl c967tr (by decide +kernel) c967tl_closed c967tr_closed
noncomputable def c967 : VerifiedNonhalting4 := ⟨c967M,
  GhostNGram.check_neverHalts c967M c967S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c967t_closed)⟩
noncomputable def c968M : Machine 4 := unpackMachine4 3861829487
noncomputable def c968tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcb03200340310cc430d03f0cc03f00f000000c0003003fc
noncomputable def c968tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333cfcf303f0cecf38f0fc03b3f23fcb0f2ccc8f3233cb30e
noncomputable def c968t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c968tl c968tr
noncomputable def c968S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c968t⟩
theorem c968tl_closed : every (GhostNGram.checkLocal c968M c968S 1) c968tl.values = true := by
  decide +kernel
theorem c968tr_closed : every (GhostNGram.checkLocal c968M c968S 1) c968tr.values = true := by
  decide +kernel
theorem c968t_closed : every (GhostNGram.checkLocal c968M c968S 1) c968t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c968tl c968tr (by decide +kernel) c968tl_closed c968tr_closed
noncomputable def c968 : VerifiedNonhalting4 := ⟨c968M,
  GhostNGram.check_neverHalts c968M c968S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c968t_closed)⟩
noncomputable def c969M : Machine 4 := unpackMachine4 3877829487
noncomputable def c969tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xc34c00d330340031003f003fc00cc43cc00c30330c0ccc000000cc0033c00003033cc0
noncomputable def c969tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3ccf0f03c30cf30cf8c03e330f8300f0c3c83c3230cc80c32300c83032330c83cf2
noncomputable def c969t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49933) c969tl c969tr
noncomputable def c969S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 3 3 2 0x3300), c969t⟩
theorem c969tl_closed : every (GhostNGram.checkLocal c969M c969S 2) c969tl.values = true := by
  decide +kernel
theorem c969tr_closed : every (GhostNGram.checkLocal c969M c969S 2) c969tr.values = true := by
  decide +kernel
theorem c969t_closed : every (GhostNGram.checkLocal c969M c969S 2) c969t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49933) c969tl c969tr (by decide +kernel) c969tl_closed c969tr_closed
noncomputable def c969 : VerifiedNonhalting4 := ⟨c969M,
  GhostNGram.check_neverHalts c969M c969S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c969t_closed)⟩
noncomputable def c970M : Machine 4 := unpackMachine4 3906637487
noncomputable def c970t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3c3c003303f0f2ccc8f32cfcb03200c430d3f000000c00cc003f0c32
noncomputable def c970S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c970t⟩
theorem c970t_closed : every (GhostNGram.checkLocal c970M c970S 1) c970t.values = true := by
  decide +kernel
noncomputable def c970 : VerifiedNonhalting4 := ⟨c970M,
  GhostNGram.check_neverHalts c970M c970S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c970t_closed)⟩
noncomputable def c971M : Machine 4 := unpackMachine4 4226637487
noncomputable def c971t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf0f000cc0fc3cb3323ccb3f2c0c80310c34fc00000cc003f0c32
noncomputable def c971S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c971t⟩
theorem c971t_closed : every (GhostNGram.checkLocal c971M c971S 1) c971t.values = true := by
  decide +kernel
noncomputable def c971 : VerifiedNonhalting4 := ⟨c971M,
  GhostNGram.check_neverHalts c971M c971S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c971t_closed)⟩
noncomputable def c972M : Machine 4 := unpackMachine4 4290637487
noncomputable def c972t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf0f000cc0fc3cb3323ccb3f2c0c80310c34fc00000cc003f0c32
noncomputable def c972S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c972t⟩
theorem c972t_closed : every (GhostNGram.checkLocal c972M c972S 1) c972t.values = true := by
  decide +kernel
noncomputable def c972 : VerifiedNonhalting4 := ⟨c972M,
  GhostNGram.check_neverHalts c972M c972S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c972t_closed)⟩
noncomputable def c973M : Machine 4 := unpackMachine4 4418637487
noncomputable def c973t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf0f000cc0fc3cb3323ccb3f2c0c80310c34fc00000cc003f0c32
noncomputable def c973S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c973t⟩
theorem c973t_closed : every (GhostNGram.checkLocal c973M c973S 1) c973t.values = true := by
  decide +kernel
noncomputable def c973 : VerifiedNonhalting4 := ⟨c973M,
  GhostNGram.check_neverHalts c973M c973S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c973t_closed)⟩
noncomputable def c974M : Machine 4 := unpackMachine4 4546637487
noncomputable def c974tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30d03f00310034cc00000c003c00fc0
noncomputable def c974tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c3c033303f0f230cb3323ccb3f2
noncomputable def c974t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c974tl c974tr
noncomputable def c974S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c974t⟩
theorem c974tl_closed : every (GhostNGram.checkLocal c974M c974S 1) c974tl.values = true := by
  decide +kernel
theorem c974tr_closed : every (GhostNGram.checkLocal c974M c974S 1) c974tr.values = true := by
  decide +kernel
theorem c974t_closed : every (GhostNGram.checkLocal c974M c974S 1) c974t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c974tl c974tr (by decide +kernel) c974tl_closed c974tr_closed
noncomputable def c974 : VerifiedNonhalting4 := ⟨c974M,
  GhostNGram.check_neverHalts c974M c974S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c974t_closed)⟩
noncomputable def c975M : Machine 4 := unpackMachine4 4674637487
noncomputable def c975t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf0f00ccc0fc3cb3323ccb3f2c0c80310c34fc00000cc003f0c32
noncomputable def c975S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c975t⟩
theorem c975t_closed : every (GhostNGram.checkLocal c975M c975S 1) c975t.values = true := by
  decide +kernel
noncomputable def c975 : VerifiedNonhalting4 := ⟨c975M,
  GhostNGram.check_neverHalts c975M c975S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c975t_closed)⟩
noncomputable def c976M : Machine 4 := unpackMachine4 4738637487
noncomputable def c976tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x4af93e684d5a75af961356ad6be5800127e4f9a00088007e5800000000400000000b8944d5a001f96135680ebe58
noncomputable def c976tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x9d00fc9e2ab6c0000e0811b0000382000a000162809aad7cc350001c9f309409a80fcc35026a75f30d400000fc745
noncomputable def c976tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 8833) c976tll c976tlr
noncomputable def c976trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x88000b2f00007e3920c0004f984834d5a0002c7eadb1d6b5f20274b5f278aadb00075f2ab6c03ad7caadb2d6b5f2
noncomputable def c976trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x9aaf936f30013c9f2b8c09a80076f3026a7e4dbcc0049f98d574d5a03f2d3d3569d7cb4f4d5ab5f2d3c004af98d57
noncomputable def c976tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1208994491) c976trl c976trr
noncomputable def c976t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 42175285730) c976tl c976tr
noncomputable def c976S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x1c9f16be1d7c01f8be4cfc9ad6b3ad603ac0038000), (unpackWindows 5 3 5 0x13500229ab40048000), c976t⟩
theorem c976tll_closed : every (GhostNGram.checkLocal c976M c976S 2) c976tll.values = true := by
  decide +kernel
theorem c976tlr_closed : every (GhostNGram.checkLocal c976M c976S 2) c976tlr.values = true := by
  decide +kernel
theorem c976tl_closed : every (GhostNGram.checkLocal c976M c976S 2) c976tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 8833) c976tll c976tlr (by decide +kernel) c976tll_closed c976tlr_closed
theorem c976trl_closed : every (GhostNGram.checkLocal c976M c976S 2) c976trl.values = true := by
  decide +kernel
theorem c976trr_closed : every (GhostNGram.checkLocal c976M c976S 2) c976trr.values = true := by
  decide +kernel
theorem c976tr_closed : every (GhostNGram.checkLocal c976M c976S 2) c976tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1208994491) c976trl c976trr (by decide +kernel) c976trl_closed c976trr_closed
theorem c976t_closed : every (GhostNGram.checkLocal c976M c976S 2) c976t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 42175285730) c976tl c976tr (by decide +kernel) c976tl_closed c976tr_closed
noncomputable def c976 : VerifiedNonhalting4 := ⟨c976M,
  GhostNGram.check_neverHalts c976M c976S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c976t_closed)⟩
noncomputable def c977M : Machine 4 := unpackMachine4 5058637487
noncomputable def c977tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30c830dc0c80fc0000cc03f00031
noncomputable def c977tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c3c3f3303c0333ccb0f2cfc80f3
noncomputable def c977t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c977tl c977tr
noncomputable def c977S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c977t⟩
theorem c977tl_closed : every (GhostNGram.checkLocal c977M c977S 1) c977tl.values = true := by
  decide +kernel
theorem c977tr_closed : every (GhostNGram.checkLocal c977M c977S 1) c977tr.values = true := by
  decide +kernel
theorem c977t_closed : every (GhostNGram.checkLocal c977M c977S 1) c977t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c977tl c977tr (by decide +kernel) c977tl_closed c977tr_closed
noncomputable def c977 : VerifiedNonhalting4 := ⟨c977M,
  GhostNGram.check_neverHalts c977M c977S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c977t_closed)⟩
noncomputable def c978M : Machine 4 := unpackMachine4 3842653487
noncomputable def c978t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303f03230c80310000cc003f033d
noncomputable def c978S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c978t⟩
theorem c978t_closed : every (GhostNGram.checkLocal c978M c978S 1) c978t.values = true := by
  decide +kernel
noncomputable def c978 : VerifiedNonhalting4 := ⟨c978M,
  GhostNGram.check_neverHalts c978M c978S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c978t_closed)⟩
noncomputable def c979M : Machine 4 := unpackMachine4 3845861487
noncomputable def c979tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0c7cfc00c4c31f3000fc00030003300cfc
noncomputable def c979tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf03fc32f038c0ffcf7032f3c433d3cf4c32
noncomputable def c979t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3313) c979tl c979tr
noncomputable def c979S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c979t⟩
theorem c979tl_closed : every (GhostNGram.checkLocal c979M c979S 1) c979tl.values = true := by
  decide +kernel
theorem c979tr_closed : every (GhostNGram.checkLocal c979M c979S 1) c979tr.values = true := by
  decide +kernel
theorem c979t_closed : every (GhostNGram.checkLocal c979M c979S 1) c979t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3313) c979tl c979tr (by decide +kernel) c979tl_closed c979tr_closed
noncomputable def c979 : VerifiedNonhalting4 := ⟨c979M,
  GhostNGram.check_neverHalts c979M c979S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c979t_closed)⟩
noncomputable def c980M : Machine 4 := unpackMachine4 3871461487
noncomputable def c980t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303f03230cbc0e00c4cf10000cc003f033d
noncomputable def c980S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c980t⟩
theorem c980t_closed : every (GhostNGram.checkLocal c980M c980S 1) c980t.values = true := by
  decide +kernel
noncomputable def c980 : VerifiedNonhalting4 := ⟨c980M,
  GhostNGram.check_neverHalts c980M c980S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c980t_closed)⟩
noncomputable def c981M : Machine 4 := unpackMachine4 3877861487
noncomputable def c981tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf1f3c7cfc00c7c31f3000fc0003c003300cfc
noncomputable def c981tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf03fc32f0f8c0ffcf7032f0f433d3cf4c32
noncomputable def c981t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c981tl c981tr
noncomputable def c981S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c981t⟩
theorem c981tl_closed : every (GhostNGram.checkLocal c981M c981S 1) c981tl.values = true := by
  decide +kernel
theorem c981tr_closed : every (GhostNGram.checkLocal c981M c981S 1) c981tr.values = true := by
  decide +kernel
theorem c981t_closed : every (GhostNGram.checkLocal c981M c981S 1) c981t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c981tl c981tr (by decide +kernel) c981tl_closed c981tr_closed
noncomputable def c981 : VerifiedNonhalting4 := ⟨c981M,
  GhostNGram.check_neverHalts c981M c981S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c981t_closed)⟩
noncomputable def c982M : Machine 4 := unpackMachine4 3845869487
noncomputable def c982t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x333f00e303cc32ccf703233cb031cff0031c3f000033000fc0ff033d
noncomputable def c982S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c982t⟩
theorem c982t_closed : every (GhostNGram.checkLocal c982M c982S 1) c982t.values = true := by
  decide +kernel
noncomputable def c982 : VerifiedNonhalting4 := ⟨c982M,
  GhostNGram.check_neverHalts c982M c982S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c982t_closed)⟩
noncomputable def c983M : Machine 4 := unpackMachine4 3877869487
noncomputable def c983tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30310ff33fc00c40fc0000c0033030fc
noncomputable def c983tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccf33cb03e303f032c0f433dccf4c32
noncomputable def c983t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c983tl c983tr
noncomputable def c983S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c983t⟩
theorem c983tl_closed : every (GhostNGram.checkLocal c983M c983S 1) c983tl.values = true := by
  decide +kernel
theorem c983tr_closed : every (GhostNGram.checkLocal c983M c983S 1) c983tr.values = true := by
  decide +kernel
theorem c983t_closed : every (GhostNGram.checkLocal c983M c983S 1) c983t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c983tl c983tr (by decide +kernel) c983tl_closed c983tr_closed
noncomputable def c983 : VerifiedNonhalting4 := ⟨c983M,
  GhostNGram.check_neverHalts c983M c983S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c983t_closed)⟩
noncomputable def c984M : Machine 4 := unpackMachine4 3906677487
noncomputable def c984tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0c4c3133f3cfc00c703c03f0cc00003000f3030fc
noncomputable def c984tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x303fc0f300ccc3f30f03230c8f3d0cf733dfcf7c32
noncomputable def c984t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15409) c984tl c984tr
noncomputable def c984S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c984t⟩
theorem c984tl_closed : every (GhostNGram.checkLocal c984M c984S 1) c984tl.values = true := by
  decide +kernel
theorem c984tr_closed : every (GhostNGram.checkLocal c984M c984S 1) c984tr.values = true := by
  decide +kernel
theorem c984t_closed : every (GhostNGram.checkLocal c984M c984S 1) c984t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15409) c984tl c984tr (by decide +kernel) c984tl_closed c984tr_closed
noncomputable def c984 : VerifiedNonhalting4 := ⟨c984M,
  GhostNGram.check_neverHalts c984M c984S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c984t_closed)⟩
noncomputable def c985M : Machine 4 := unpackMachine4 3970677487
noncomputable def c985t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x330cc0f30cb33dc0c8c03c0f4031c0c40fc0000cc0c3f033d
noncomputable def c985S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c985t⟩
theorem c985t_closed : every (GhostNGram.checkLocal c985M c985S 1) c985t.values = true := by
  decide +kernel
noncomputable def c985 : VerifiedNonhalting4 := ⟨c985M,
  GhostNGram.check_neverHalts c985M c985S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c985t_closed)⟩
noncomputable def c986M : Machine 4 := unpackMachine4 4226677487
noncomputable def c986t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303f03230c8cc303f00310000cc00cf033d
noncomputable def c986S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c986t⟩
theorem c986t_closed : every (GhostNGram.checkLocal c986M c986S 1) c986t.values = true := by
  decide +kernel
noncomputable def c986 : VerifiedNonhalting4 := ⟨c986M,
  GhostNGram.check_neverHalts c986M c986S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c986t_closed)⟩
noncomputable def c987M : Machine 4 := unpackMachine4 4290677487
noncomputable def c987t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0fc0c8c32330c0310000cc003f033d
noncomputable def c987S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c987t⟩
theorem c987t_closed : every (GhostNGram.checkLocal c987M c987S 1) c987t.values = true := by
  decide +kernel
noncomputable def c987 : VerifiedNonhalting4 := ⟨c987M,
  GhostNGram.check_neverHalts c987M c987S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c987t_closed)⟩
noncomputable def c988M : Machine 4 := unpackMachine4 4546677487
noncomputable def c988tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3d03f003130f7cc00003c003303c3c
noncomputable def c988tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303ccf3f3ccc323cf7f3dc0cbc33
noncomputable def c988t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c988tl c988tr
noncomputable def c988S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c988t⟩
theorem c988tl_closed : every (GhostNGram.checkLocal c988M c988S 1) c988tl.values = true := by
  decide +kernel
theorem c988tr_closed : every (GhostNGram.checkLocal c988M c988S 1) c988tr.values = true := by
  decide +kernel
theorem c988t_closed : every (GhostNGram.checkLocal c988M c988S 1) c988t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c988tl c988tr (by decide +kernel) c988tl_closed c988tr_closed
noncomputable def c988 : VerifiedNonhalting4 := ⟨c988M,
  GhostNGram.check_neverHalts c988M c988S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c988t_closed)⟩
noncomputable def c989M : Machine 4 := unpackMachine4 4610677487
noncomputable def c989tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf4031f0c7c3d03f0cfc0000cc0f303cfc
noncomputable def c989tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0f33cfcf3303fc32fcf703230cbc33
noncomputable def c989t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3901) c989tl c989tr
noncomputable def c989S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c989t⟩
theorem c989tl_closed : every (GhostNGram.checkLocal c989M c989S 1) c989tl.values = true := by
  decide +kernel
theorem c989tr_closed : every (GhostNGram.checkLocal c989M c989S 1) c989tr.values = true := by
  decide +kernel
theorem c989t_closed : every (GhostNGram.checkLocal c989M c989S 1) c989t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3901) c989tl c989tr (by decide +kernel) c989tl_closed c989tr_closed
noncomputable def c989 : VerifiedNonhalting4 := ⟨c989M,
  GhostNGram.check_neverHalts c989M c989S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c989t_closed)⟩
noncomputable def c990M : Machine 4 := unpackMachine4 4738677487
noncomputable def c990t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x303fc0f33cf03230cbcf33cf40310cf7cc00000cc003f3f3d
noncomputable def c990S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c990t⟩
theorem c990t_closed : every (GhostNGram.checkLocal c990M c990S 1) c990t.values = true := by
  decide +kernel
noncomputable def c990 : VerifiedNonhalting4 := ⟨c990M,
  GhostNGram.check_neverHalts c990M c990S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c990t_closed)⟩
noncomputable def c991M : Machine 4 := unpackMachine4 3845893487
noncomputable def c991tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf3000cc0c330030c0000030000c030330c0
noncomputable def c991tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30cc4c03100cc4c3fc003f0c0fc00ff00031
noncomputable def c991tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212160) c991tll c991tlr
noncomputable def c991tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xcf33f30cf0f33f300f30c38300f0c33f3cf2cc3c83cf2cc0c8c33d300c830320c3c8c00e
noncomputable def c991t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 829) c991tl c991tr
noncomputable def c991S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c991t⟩
theorem c991tll_closed : every (GhostNGram.checkLocal c991M c991S 2) c991tll.values = true := by
  decide +kernel
theorem c991tlr_closed : every (GhostNGram.checkLocal c991M c991S 2) c991tlr.values = true := by
  decide +kernel
theorem c991tl_closed : every (GhostNGram.checkLocal c991M c991S 2) c991tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212160) c991tll c991tlr (by decide +kernel) c991tll_closed c991tlr_closed
theorem c991tr_closed : every (GhostNGram.checkLocal c991M c991S 2) c991tr.values = true := by
  decide +kernel
theorem c991t_closed : every (GhostNGram.checkLocal c991M c991S 2) c991t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 829) c991tl c991tr (by decide +kernel) c991tl_closed c991tr_closed
noncomputable def c991 : VerifiedNonhalting4 := ⟨c991M,
  GhostNGram.check_neverHalts c991M c991S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c991t_closed)⟩
noncomputable def c992M : Machine 4 := unpackMachine4 3877893487
noncomputable def c992tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3100cc73cc0003f003fccc3000cc00000330000c3003cc0
noncomputable def c992tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30cf0f33cc03e30cf8300f0c0c830f200cf4c33d300c83cf2
noncomputable def c992t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49213) c992tl c992tr
noncomputable def c992S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 3 3 2 0x3300), c992t⟩
theorem c992tl_closed : every (GhostNGram.checkLocal c992M c992S 2) c992tl.values = true := by
  decide +kernel
theorem c992tr_closed : every (GhostNGram.checkLocal c992M c992S 2) c992tr.values = true := by
  decide +kernel
theorem c992t_closed : every (GhostNGram.checkLocal c992M c992S 2) c992t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49213) c992tl c992tr (by decide +kernel) c992tl_closed c992tr_closed
noncomputable def c992 : VerifiedNonhalting4 := ⟨c992M,
  GhostNGram.check_neverHalts c992M c992S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c992t_closed)⟩
noncomputable def c993M : Machine 4 := unpackMachine4 3845901487
noncomputable def c993tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf03f330c0003f3c0c00000300003030030c0
noncomputable def c993tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3ccc43331cccc40031ccff0f3fcfcff3c031
noncomputable def c993tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13308) c993tll c993tlr
noncomputable def c993trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcc0c8c0320c0c8033d033c4fcf1ff3c7c33d
noncomputable def c993trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc33f300f3c33ff30efc3cbc00e0cc38300f
noncomputable def c993tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61682) c993trl c993trr
noncomputable def c993t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258865) c993tl c993tr
noncomputable def c993S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 6 3 2 0xfcfcc3f00), c993t⟩
theorem c993tll_closed : every (GhostNGram.checkLocal c993M c993S 2) c993tll.values = true := by
  decide +kernel
theorem c993tlr_closed : every (GhostNGram.checkLocal c993M c993S 2) c993tlr.values = true := by
  decide +kernel
theorem c993tl_closed : every (GhostNGram.checkLocal c993M c993S 2) c993tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13308) c993tll c993tlr (by decide +kernel) c993tll_closed c993tlr_closed
theorem c993trl_closed : every (GhostNGram.checkLocal c993M c993S 2) c993trl.values = true := by
  decide +kernel
theorem c993trr_closed : every (GhostNGram.checkLocal c993M c993S 2) c993trr.values = true := by
  decide +kernel
theorem c993tr_closed : every (GhostNGram.checkLocal c993M c993S 2) c993tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61682) c993trl c993trr (by decide +kernel) c993trl_closed c993trr_closed
theorem c993t_closed : every (GhostNGram.checkLocal c993M c993S 2) c993t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258865) c993tl c993tr (by decide +kernel) c993tl_closed c993tr_closed
noncomputable def c993 : VerifiedNonhalting4 := ⟨c993M,
  GhostNGram.check_neverHalts c993M c993S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c993t_closed)⟩
noncomputable def c994M : Machine 4 := unpackMachine4 3861909487
noncomputable def c994tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc0c8c3200f40310cc433d03f03c03f00f000000c0033003fc
noncomputable def c994tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333cfcf303f0cecf38f0fc03b3f23fcb0f23cc80f233cb30e
noncomputable def c994t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c994tl c994tr
noncomputable def c994S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c994t⟩
theorem c994tl_closed : every (GhostNGram.checkLocal c994M c994S 1) c994tl.values = true := by
  decide +kernel
theorem c994tr_closed : every (GhostNGram.checkLocal c994M c994S 1) c994tr.values = true := by
  decide +kernel
theorem c994t_closed : every (GhostNGram.checkLocal c994M c994S 1) c994t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c994tl c994tr (by decide +kernel) c994tl_closed c994tr_closed
noncomputable def c994 : VerifiedNonhalting4 := ⟨c994M,
  GhostNGram.check_neverHalts c994M c994S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c994t_closed)⟩
noncomputable def c995M : Machine 4 := unpackMachine4 3970717487
noncomputable def c995t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3c3c0c3303f0f2ccc8f32cfcb03200f433d03f00003300fc000c4c32
noncomputable def c995S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c995t⟩
theorem c995t_closed : every (GhostNGram.checkLocal c995M c995S 1) c995t.values = true := by
  decide +kernel
noncomputable def c995 : VerifiedNonhalting4 := ⟨c995M,
  GhostNGram.check_neverHalts c995M c995S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c995t_closed)⟩
noncomputable def c996M : Machine 4 := unpackMachine4 4226717487
noncomputable def c996t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3c3c0c3303f0f2ccc8f32cfcb03200c433d3f000000c00cc003f0c32
noncomputable def c996S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c996t⟩
theorem c996t_closed : every (GhostNGram.checkLocal c996M c996S 1) c996t.values = true := by
  decide +kernel
noncomputable def c996 : VerifiedNonhalting4 := ⟨c996M,
  GhostNGram.check_neverHalts c996M c996S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c996t_closed)⟩
noncomputable def c997M : Machine 4 := unpackMachine4 4418717487
noncomputable def c997tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30c833dc0c80fc0000cc03f00031
noncomputable def c997tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c3c0c3303c0033ccb0f2cfc8303
noncomputable def c997t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c997tl c997tr
noncomputable def c997S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c997t⟩
theorem c997tl_closed : every (GhostNGram.checkLocal c997M c997S 1) c997tl.values = true := by
  decide +kernel
theorem c997tr_closed : every (GhostNGram.checkLocal c997M c997S 1) c997tr.values = true := by
  decide +kernel
theorem c997t_closed : every (GhostNGram.checkLocal c997M c997S 1) c997t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c997tl c997tr (by decide +kernel) c997tl_closed c997tr_closed
noncomputable def c997 : VerifiedNonhalting4 := ⟨c997M,
  GhostNGram.check_neverHalts c997M c997S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c997t_closed)⟩
noncomputable def c998M : Machine 4 := unpackMachine4 4738717487
noncomputable def c998t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf0f03ccc0fc3cb3323ccb3f2c0c80310cf4fc00000cc003f0c32
noncomputable def c998S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c998t⟩
theorem c998t_closed : every (GhostNGram.checkLocal c998M c998S 1) c998t.values = true := by
  decide +kernel
noncomputable def c998 : VerifiedNonhalting4 := ⟨c998M,
  GhostNGram.check_neverHalts c998M c998S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c998t_closed)⟩
noncomputable def c999M : Machine 4 := unpackMachine4 5058717487
noncomputable def c999t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3c3c3f3303f3f23ccb0f203ccc320cf703203f00003300fc000c7332
noncomputable def c999S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c999t⟩
theorem c999t_closed : every (GhostNGram.checkLocal c999M c999S 1) c999t.values = true := by
  decide +kernel
noncomputable def c999 : VerifiedNonhalting4 := ⟨c999M,
  GhostNGram.check_neverHalts c999M c999S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c999t_closed)⟩
noncomputable def c1000M : Machine 4 := unpackMachine4 5314565487
noncomputable def c1000tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0c43313ff3ffc00c70fc0ff30c000000c003f33fc
noncomputable def c1000tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333fccfc00f00f303ccf2f3c80323cc7f3130c8003
noncomputable def c1000t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13105) c1000tl c1000tr
noncomputable def c1000S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1000t⟩
theorem c1000tl_closed : every (GhostNGram.checkLocal c1000M c1000S 1) c1000tl.values = true := by
  decide +kernel
theorem c1000tr_closed : every (GhostNGram.checkLocal c1000M c1000S 1) c1000tr.values = true := by
  decide +kernel
theorem c1000t_closed : every (GhostNGram.checkLocal c1000M c1000S 1) c1000t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13105) c1000tl c1000tr (by decide +kernel) c1000tl_closed c1000tr_closed
noncomputable def c1000 : VerifiedNonhalting4 := ⟨c1000M,
  GhostNGram.check_neverHalts c1000M c1000S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1000t_closed)⟩
noncomputable def c1001M : Machine 4 := unpackMachine4 5634565487
noncomputable def c1001t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 6 0xc00cc0f00c400003f0c32
noncomputable def c1001S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1001t⟩
theorem c1001t_closed : every (GhostNGram.checkLocal c1001M c1001S 1) c1001t.values = true := by
  decide +kernel
noncomputable def c1001 : VerifiedNonhalting4 := ⟨c1001M,
  GhostNGram.check_neverHalts c1001M c1001S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1001t_closed)⟩
noncomputable def c1002M : Machine 4 := unpackMachine4 5826629487
noncomputable def c1002t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc03c3032300cc0031000033000003f0c00d
noncomputable def c1002S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c1002t⟩
theorem c1002t_closed : every (GhostNGram.checkLocal c1002M c1002S 2) c1002t.values = true := by
  decide +kernel
noncomputable def c1002 : VerifiedNonhalting4 := ⟨c1002M,
  GhostNGram.check_neverHalts c1002M c1002S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1002t_closed)⟩
noncomputable def c1003M : Machine 4 := unpackMachine4 6146629487
noncomputable def c1003tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x231a0009c58a468002716231a2713c50a4689c4f14011a0009c580000e3ae2500088009c500000000040000061c71000000002e25011a2713c50
noncomputable def c1003tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x8c6804ae3b2918812b8ec8d2204ae3b011a012b8ec002204ae3b0118812b8ec046804b716231a012dc58a46804b7162318812b8ec
noncomputable def c1003tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2425314384984) c1003tlll c1003tllr
noncomputable def c1003tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2348e26b8ec00000008a04118e26b8ec8c6389ae3b2918e26b8eca46296ae3b2348a5ab8ec002296ae3b0118a5ab8ec8c6296ae3b0008e26b8ec
noncomputable def c1003tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xa46296e3744008a5b8dd1046296e3746318a5b8dd18c6204e37469188138dd1000004e1d140088138dd1046204e37463488138dd1
noncomputable def c1003tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 59646593) c1003tlrl c1003tlrr
noncomputable def c1003tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2824479095020) c1003tll c1003tlr
noncomputable def c1003trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2800058a000b871d62a31a0138dd9a46804e3764000270e382a46389e3746348e278dd1002389e3744118e278dd18c6389e374411a0138dd9
noncomputable def c1003trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x468000120c11da7135e28c769c4d78a91da7135e2047604b578a31d812d5e28c76002578a91d80095e28d36002578a91d812d5e2
noncomputable def c1003trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 76638361058) c1003trll c1003trlr
noncomputable def c1003trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xa46200268bc008e1c7a2f046200268be3188009a2fa4680002c9e34b0000b27a5ac000120c11a270ea1f8c680002c9c0088000a2f
noncomputable def c1003trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x8d2c0025b8e31a0009b378d2804e26ee31a0138b4f04629c4e8be318a713a2f046204b68be318812da2fa46204b68be918a713a2f
noncomputable def c1003trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2424643295791) c1003trrl c1003trrr
noncomputable def c1003tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2425314346115) c1003trl c1003trr
noncomputable def c1003t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2424682810833) c1003tl c1003tr
noncomputable def c1003S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x4e1389a70e025a00270e38000), (unpackWindows 10 3 5 0x234b52348c6808d2348d2318c6208c40088000), c1003t⟩
theorem c1003tlll_closed : every (GhostNGram.checkLocal c1003M c1003S 2) c1003tlll.values = true := by
  decide +kernel
theorem c1003tllr_closed : every (GhostNGram.checkLocal c1003M c1003S 2) c1003tllr.values = true := by
  decide +kernel
theorem c1003tll_closed : every (GhostNGram.checkLocal c1003M c1003S 2) c1003tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2425314384984) c1003tlll c1003tllr (by decide +kernel) c1003tlll_closed c1003tllr_closed
theorem c1003tlrl_closed : every (GhostNGram.checkLocal c1003M c1003S 2) c1003tlrl.values = true := by
  decide +kernel
theorem c1003tlrr_closed : every (GhostNGram.checkLocal c1003M c1003S 2) c1003tlrr.values = true := by
  decide +kernel
theorem c1003tlr_closed : every (GhostNGram.checkLocal c1003M c1003S 2) c1003tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 59646593) c1003tlrl c1003tlrr (by decide +kernel) c1003tlrl_closed c1003tlrr_closed
theorem c1003tl_closed : every (GhostNGram.checkLocal c1003M c1003S 2) c1003tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2824479095020) c1003tll c1003tlr (by decide +kernel) c1003tll_closed c1003tlr_closed
theorem c1003trll_closed : every (GhostNGram.checkLocal c1003M c1003S 2) c1003trll.values = true := by
  decide +kernel
theorem c1003trlr_closed : every (GhostNGram.checkLocal c1003M c1003S 2) c1003trlr.values = true := by
  decide +kernel
theorem c1003trl_closed : every (GhostNGram.checkLocal c1003M c1003S 2) c1003trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 76638361058) c1003trll c1003trlr (by decide +kernel) c1003trll_closed c1003trlr_closed
theorem c1003trrl_closed : every (GhostNGram.checkLocal c1003M c1003S 2) c1003trrl.values = true := by
  decide +kernel
theorem c1003trrr_closed : every (GhostNGram.checkLocal c1003M c1003S 2) c1003trrr.values = true := by
  decide +kernel
theorem c1003trr_closed : every (GhostNGram.checkLocal c1003M c1003S 2) c1003trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2424643295791) c1003trrl c1003trrr (by decide +kernel) c1003trrl_closed c1003trrr_closed
theorem c1003tr_closed : every (GhostNGram.checkLocal c1003M c1003S 2) c1003tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2425314346115) c1003trl c1003trr (by decide +kernel) c1003trl_closed c1003trr_closed
theorem c1003t_closed : every (GhostNGram.checkLocal c1003M c1003S 2) c1003t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2424682810833) c1003tl c1003tr (by decide +kernel) c1003tl_closed c1003tr_closed
noncomputable def c1003 : VerifiedNonhalting4 := ⟨c1003M,
  GhostNGram.check_neverHalts c1003M c1003S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1003t_closed)⟩
noncomputable def c1004M : Machine 4 := unpackMachine4 6146709487
noncomputable def c1004tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x2348812b8ec8c6204ae3b2918812b8ec002204ae3b291a0009c588d2c0027160118812b8ec0468002716234a012dc4800220027140000000b8940000000040000061e71000000f3ae25231a0009c58
noncomputable def c1004tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x8d2204e374411a25b8dd18c6204e37440088138dd1046204e37469188138dd10000f388a0691a25ab8ec00000008a0411a25ab8ec8c6804ae3b291a012b8ec8c6896ae3b000001387c5
noncomputable def c1004tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 75700025580) c1004tll c1004tlr
noncomputable def c1004trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x468000120e34b00004838d36002578a31d80095e2a476002578a34d812d5e2000b879d628000270f382000a000162a31a0138dd9a46896e374411a0138dd9a46804e376411d80095e2
noncomputable def c1004trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x8d2804e24fe94900096e38d2204b68be9188009a2f8d2200268be91a0009b37046200268bc0088000a2f0023879e8be91a0000b2704689c3e87e31a0000b278d2c0002c9e3188009a2f
noncomputable def c1004tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2846221141123) c1004trl c1004trr
noncomputable def c1004t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2412200562129) c1004tl c1004tr
noncomputable def c1004S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x9c270f025a00270f38000), (unpackWindows 11 3 5 0x11a5a34a52348c6808d2348d2318c6208c40088000), c1004t⟩
theorem c1004tll_closed : every (GhostNGram.checkLocal c1004M c1004S 2) c1004tll.values = true := by
  decide +kernel
theorem c1004tlr_closed : every (GhostNGram.checkLocal c1004M c1004S 2) c1004tlr.values = true := by
  decide +kernel
theorem c1004tl_closed : every (GhostNGram.checkLocal c1004M c1004S 2) c1004tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 75700025580) c1004tll c1004tlr (by decide +kernel) c1004tll_closed c1004tlr_closed
theorem c1004trl_closed : every (GhostNGram.checkLocal c1004M c1004S 2) c1004trl.values = true := by
  decide +kernel
theorem c1004trr_closed : every (GhostNGram.checkLocal c1004M c1004S 2) c1004trr.values = true := by
  decide +kernel
theorem c1004tr_closed : every (GhostNGram.checkLocal c1004M c1004S 2) c1004tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2846221141123) c1004trl c1004trr (by decide +kernel) c1004trl_closed c1004trr_closed
theorem c1004t_closed : every (GhostNGram.checkLocal c1004M c1004S 2) c1004t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2412200562129) c1004tl c1004tr (by decide +kernel) c1004tl_closed c1004tr_closed
noncomputable def c1004 : VerifiedNonhalting4 := ⟨c1004M,
  GhostNGram.check_neverHalts c1004M c1004S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1004t_closed)⟩
noncomputable def c1005M : Machine 4 := unpackMachine4 6236165487
noncomputable def c1005tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc0c8c0f10c3c4003200ff000310000000c0003f00331
noncomputable def c1005tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc33cc0333003c300fcc038f00e00038c00e0c03b0033
noncomputable def c1005t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12530) c1005tl c1005tr
noncomputable def c1005S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0x3300), c1005t⟩
theorem c1005tl_closed : every (GhostNGram.checkLocal c1005M c1005S 2) c1005tl.values = true := by
  decide +kernel
theorem c1005tr_closed : every (GhostNGram.checkLocal c1005M c1005S 2) c1005tr.values = true := by
  decide +kernel
theorem c1005t_closed : every (GhostNGram.checkLocal c1005M c1005S 2) c1005t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12530) c1005tl c1005tr (by decide +kernel) c1005tl_closed c1005tr_closed
noncomputable def c1005 : VerifiedNonhalting4 := ⟨c1005M,
  GhostNGram.check_neverHalts c1005M c1005S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1005t_closed)⟩
noncomputable def c1006M : Machine 4 := unpackMachine4 6268165487
noncomputable def c1006tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x1ef947ab7ec7c9f1eadfb00f947ab7ec7bdf1eadfb0007c7ab7ec03df1eadfb24f7c7ab7ec93e578f71200f95e3dc487be578f7120000000b7940000000040000045a71000000d3ade51f295e3dc50
noncomputable def c1006tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x2800058a952800277440005e2d38293e51ee37240f947b8dc97be51ee372652a0009dd193df1ee37240f7c7b8dc97bdf1ee37240078009dc900000008a0400034e2281001f1ee3725f27c7b8dc9
noncomputable def c1006tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2540816742380) c1006tll c1006tlr
noncomputable def c1006trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x254a00004839528005e3b80f90000483001e005e3ba4fdde3d5e27cb778f578a52a00178ee03f778f5789f2902f1ed294a80bc7b4a94d8000ba603f60002e9a54d8000ba600000bc5af9efdde3d5e2
noncomputable def c1006trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x7be40bc65de4f902f197794a8000297df290017a4794a8005e91e54a0000a5f7c9f78f64bdef7de3d92f93df78f64bc007c5a792f03e578b647c007800092f03df78f64bdf2902f1a37
noncomputable def c1006tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2837362771075) c1006trl c1006trr
noncomputable def c1006t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 744125834) c1006tl c1006tr
noncomputable def c1006S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x2f1e801705e378b62d38000), (unpackWindows 12 3 5 0x95292951f2949f27be407c9f27c9ef7bde07bc0078000), c1006t⟩
theorem c1006tll_closed : every (GhostNGram.checkLocal c1006M c1006S 2) c1006tll.values = true := by
  decide +kernel
theorem c1006tlr_closed : every (GhostNGram.checkLocal c1006M c1006S 2) c1006tlr.values = true := by
  decide +kernel
theorem c1006tl_closed : every (GhostNGram.checkLocal c1006M c1006S 2) c1006tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2540816742380) c1006tll c1006tlr (by decide +kernel) c1006tll_closed c1006tlr_closed
theorem c1006trl_closed : every (GhostNGram.checkLocal c1006M c1006S 2) c1006trl.values = true := by
  decide +kernel
theorem c1006trr_closed : every (GhostNGram.checkLocal c1006M c1006S 2) c1006trr.values = true := by
  decide +kernel
theorem c1006tr_closed : every (GhostNGram.checkLocal c1006M c1006S 2) c1006tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2837362771075) c1006trl c1006trr (by decide +kernel) c1006trl_closed c1006trr_closed
theorem c1006t_closed : every (GhostNGram.checkLocal c1006M c1006S 2) c1006t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 744125834) c1006tl c1006tr (by decide +kernel) c1006tl_closed c1006tr_closed
noncomputable def c1006 : VerifiedNonhalting4 := ⟨c1006M,
  GhostNGram.check_neverHalts c1006M c1006S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1006t_closed)⟩
noncomputable def c1007M : Machine 4 := unpackMachine4 6274613487
noncomputable def c1007tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xcff2333c83cf2303c830320f0c830f2000c400fc00ff033c0000000c000ff000f0d
noncomputable def c1007tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc33c3ccf0f03c300f3303ccf0fc3fcccf33c0fcccc33300cf0c33c3cccc00f
noncomputable def c1007t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196659) c1007tl c1007tr
noncomputable def c1007S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 3 3 2 0x3300), c1007t⟩
theorem c1007tl_closed : every (GhostNGram.checkLocal c1007M c1007S 2) c1007tl.values = true := by
  decide +kernel
theorem c1007tr_closed : every (GhostNGram.checkLocal c1007M c1007S 2) c1007tr.values = true := by
  decide +kernel
theorem c1007t_closed : every (GhostNGram.checkLocal c1007M c1007S 2) c1007t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196659) c1007tl c1007tr (by decide +kernel) c1007tl_closed c1007tr_closed
noncomputable def c1007 : VerifiedNonhalting4 := ⟨c1007M,
  GhostNGram.check_neverHalts c1007M c1007S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1007t_closed)⟩
noncomputable def c1008M : Machine 4 := unpackMachine4 6274629487
noncomputable def c1008tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xf3c830f2333c83c320c0c80c32303c8033100ff000310ff0000000030033c0003f00f0d
noncomputable def c1008tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3ccf33c3c30cf3303cc00f0c03c3c0fc0fcf0f3333ccf0c33c00ccc033330cf0ff3
noncomputable def c1008t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53234) c1008tl c1008tr
noncomputable def c1008S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 3 3 2 0x3300), c1008t⟩
theorem c1008tl_closed : every (GhostNGram.checkLocal c1008M c1008S 2) c1008tl.values = true := by
  decide +kernel
theorem c1008tr_closed : every (GhostNGram.checkLocal c1008M c1008S 2) c1008tr.values = true := by
  decide +kernel
theorem c1008t_closed : every (GhostNGram.checkLocal c1008M c1008S 2) c1008t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53234) c1008tl c1008tr (by decide +kernel) c1008tl_closed c1008tr_closed
noncomputable def c1008 : VerifiedNonhalting4 := ⟨c1008M,
  GhostNGram.check_neverHalts c1008M c1008S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1008t_closed)⟩
noncomputable def c1009M : Machine 4 := unpackMachine4 6274637487
noncomputable def c1009tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x4edf6ff56273b7dbfd589cec04ff562d3b013fd58b5b004ff560000013f7cc001e04ff560000000b994000000004000004127100000093ae65013b013fd58
noncomputable def c1009tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x4e6dfae7d2739b7eb9f4b5a69fae7d276b27eb9f40026dfae7d0139a7eb9f49ce69fae7d2d3b6abfd5804edaaff56273b6abfd5800269fae7d2d39a7eb9f4
noncomputable def c1009tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3108346002776) c1009tlll c1009tllr
noncomputable def c1009tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x4e69febb66739a7faed900009388a0400027fa83d00269febb66d39d7eb9f4b5a75fae7d0139d7eb9f4b5a6dfae7d0009d7eb9f49ce75fae7d00000002281
noncomputable def c1009tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xb5a75febb6676b27faee104e75febb66739d7faed9b4e75febb66d39b7faed9b5a6dfebb64139b7faed9b5a69febb64009b7faed99ce6dfebb64009d7faed9
noncomputable def c1009tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3107853414105) c1009tlrl c1009tlrr
noncomputable def c1009tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3107870128628) c1009tll c1009tlr
noncomputable def c1009trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xb4fa04fd7aad6e813f5ea9dadfd57f8813e813f5ea9cfa04fd7aa76b0009fe2b62c0027f880098009fda000a0001628002c12758a03ec0027f8a76b27edfe2
noncomputable def c1009trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x4eda826c7c0fb0000c27b5b0000120f16c00004830001fd4120ed3eeabf5ea04ec000120c13eeabf5ea9cfbf6fd7aad3efdbf5ea9cfbaafd7a9f6c0000483
noncomputable def c1009trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 85628548586) c1009trll c1009trlr
noncomputable def c1009trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xb4e7f6fecbc139eabfb2fb5a604fecbc139fdbfb2f9ce7f6fecbc139813fb2f9ce604fecbc0098000b2fb62c000309e76b7f50c270027049ecbed39813fb2f
noncomputable def c1009trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x273b27edb7f9cedfd56dfe73b0009b7fb4ec0026dfed6c0009b7f9dac9feb15ed6c013f6ebb4e7aafecbe76b013fc37b5b09feab0c0078009b7f
noncomputable def c1009trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2695606565679) c1009trrl c1009trrr
noncomputable def c1009tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2708782189607) c1009trl c1009trr
noncomputable def c1009t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 111186818) c1009tl c1009tr
noncomputable def c1009S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x1aaffedf813f4ff5fd57fa827edd41200260938000), (unpackWindows 14 3 5 0x2d6c5b169dad69da73b027603ed6b4ed39ce7304e6004c0078000), c1009t⟩
theorem c1009tlll_closed : every (GhostNGram.checkLocal c1009M c1009S 2) c1009tlll.values = true := by
  decide +kernel
theorem c1009tllr_closed : every (GhostNGram.checkLocal c1009M c1009S 2) c1009tllr.values = true := by
  decide +kernel
theorem c1009tll_closed : every (GhostNGram.checkLocal c1009M c1009S 2) c1009tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3108346002776) c1009tlll c1009tllr (by decide +kernel) c1009tlll_closed c1009tllr_closed
theorem c1009tlrl_closed : every (GhostNGram.checkLocal c1009M c1009S 2) c1009tlrl.values = true := by
  decide +kernel
theorem c1009tlrr_closed : every (GhostNGram.checkLocal c1009M c1009S 2) c1009tlrr.values = true := by
  decide +kernel
theorem c1009tlr_closed : every (GhostNGram.checkLocal c1009M c1009S 2) c1009tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3107853414105) c1009tlrl c1009tlrr (by decide +kernel) c1009tlrl_closed c1009tlrr_closed
theorem c1009tl_closed : every (GhostNGram.checkLocal c1009M c1009S 2) c1009tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3107870128628) c1009tll c1009tlr (by decide +kernel) c1009tll_closed c1009tlr_closed
theorem c1009trll_closed : every (GhostNGram.checkLocal c1009M c1009S 2) c1009trll.values = true := by
  decide +kernel
theorem c1009trlr_closed : every (GhostNGram.checkLocal c1009M c1009S 2) c1009trlr.values = true := by
  decide +kernel
theorem c1009trl_closed : every (GhostNGram.checkLocal c1009M c1009S 2) c1009trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 85628548586) c1009trll c1009trlr (by decide +kernel) c1009trll_closed c1009trlr_closed
theorem c1009trrl_closed : every (GhostNGram.checkLocal c1009M c1009S 2) c1009trrl.values = true := by
  decide +kernel
theorem c1009trrr_closed : every (GhostNGram.checkLocal c1009M c1009S 2) c1009trrr.values = true := by
  decide +kernel
theorem c1009trr_closed : every (GhostNGram.checkLocal c1009M c1009S 2) c1009trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2695606565679) c1009trrl c1009trrr (by decide +kernel) c1009trrl_closed c1009trrr_closed
theorem c1009tr_closed : every (GhostNGram.checkLocal c1009M c1009S 2) c1009tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2708782189607) c1009trl c1009trr (by decide +kernel) c1009trl_closed c1009trr_closed
theorem c1009t_closed : every (GhostNGram.checkLocal c1009M c1009S 2) c1009t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 111186818) c1009tl c1009tr (by decide +kernel) c1009tl_closed c1009tr_closed
noncomputable def c1009 : VerifiedNonhalting4 := ⟨c1009M,
  GhostNGram.check_neverHalts c1009M c1009S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1009t_closed)⟩
noncomputable def c1010M : Machine 4 := unpackMachine4 6274709487
noncomputable def c1010tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2d3b013fd58001e04ff56013b013fd589cec04ff56000044eb994000000004000006a271000000002e650000013f7cc
noncomputable def c1010tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x276b27eb9f49ce69fae7d2d39a7eb9f4b5a69fae7d0009a7eb9f404edf6ff56273b7dbfd58b4edf6ff560139a7eb9f4
noncomputable def c1010tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3121368792408) c1010tlll c1010tllr
noncomputable def c1010tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x139a7faed900011388a0400027fa8bd00269febb66d69b7eb9f404e6dfae7d2739b7eb9f4b4e6dfae7d00000002281
noncomputable def c1010tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x7f51382b4e6dfebb66d69b7faed99dac9febb84139b7faed9b4e69febb66d69a7faed90026dfebb66739b7faed9
noncomputable def c1010tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2695536553689) c1010tlrl c1010tlrr
noncomputable def c1010tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2608773620) c1010tll c1010tlr
noncomputable def c1010trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2d3e813f5eab62c0027f8813e813f5ea9cfa04fd7a80fb0009fe2000ba89d62a76b27edfd200260027f6a76b0009fe2
noncomputable def c1010trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xfb0000c27b5b0000120f16c000048304edfd46c7c13b000048304fbf6fd7aa73efdbf5eab4fbf6fd7a9f6c0000483
noncomputable def c1010trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3122039879146) c1010trll c1010trlr
noncomputable def c1010trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2739fdbfb2fb4e604fecbed69813fb2f04e7f6fecbc139813fb2fb62c000309c0098000b2f0027a89ecbe739813fb2f
noncomputable def c1010trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x9cec9fb6dfed3b0009b7fb5b00026dfc0078009b7f9dac04ff0de76b27faa47b5a804fdbae73b0009b7f
noncomputable def c1010trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3107943349039) c1010trrl c1010trrr
noncomputable def c1010tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2708782189607) c1010trl c1010trr
noncomputable def c1010t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 671090058) c1010tl c1010tr
noncomputable def c1010S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0xfb7e04fd3fd7f514fda00275138000), (unpackWindows 14 3 5 0x2d6c5b169dad69da73b027603ed6b4ed39ce7304e6004c0078000), c1010t⟩
theorem c1010tlll_closed : every (GhostNGram.checkLocal c1010M c1010S 2) c1010tlll.values = true := by
  decide +kernel
theorem c1010tllr_closed : every (GhostNGram.checkLocal c1010M c1010S 2) c1010tllr.values = true := by
  decide +kernel
theorem c1010tll_closed : every (GhostNGram.checkLocal c1010M c1010S 2) c1010tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3121368792408) c1010tlll c1010tllr (by decide +kernel) c1010tlll_closed c1010tllr_closed
theorem c1010tlrl_closed : every (GhostNGram.checkLocal c1010M c1010S 2) c1010tlrl.values = true := by
  decide +kernel
theorem c1010tlrr_closed : every (GhostNGram.checkLocal c1010M c1010S 2) c1010tlrr.values = true := by
  decide +kernel
theorem c1010tlr_closed : every (GhostNGram.checkLocal c1010M c1010S 2) c1010tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2695536553689) c1010tlrl c1010tlrr (by decide +kernel) c1010tlrl_closed c1010tlrr_closed
theorem c1010tl_closed : every (GhostNGram.checkLocal c1010M c1010S 2) c1010tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2608773620) c1010tll c1010tlr (by decide +kernel) c1010tll_closed c1010tlr_closed
theorem c1010trll_closed : every (GhostNGram.checkLocal c1010M c1010S 2) c1010trll.values = true := by
  decide +kernel
theorem c1010trlr_closed : every (GhostNGram.checkLocal c1010M c1010S 2) c1010trlr.values = true := by
  decide +kernel
theorem c1010trl_closed : every (GhostNGram.checkLocal c1010M c1010S 2) c1010trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3122039879146) c1010trll c1010trlr (by decide +kernel) c1010trll_closed c1010trlr_closed
theorem c1010trrl_closed : every (GhostNGram.checkLocal c1010M c1010S 2) c1010trrl.values = true := by
  decide +kernel
theorem c1010trrr_closed : every (GhostNGram.checkLocal c1010M c1010S 2) c1010trrr.values = true := by
  decide +kernel
theorem c1010trr_closed : every (GhostNGram.checkLocal c1010M c1010S 2) c1010trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3107943349039) c1010trrl c1010trrr (by decide +kernel) c1010trrl_closed c1010trrr_closed
theorem c1010tr_closed : every (GhostNGram.checkLocal c1010M c1010S 2) c1010tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2708782189607) c1010trl c1010trr (by decide +kernel) c1010trl_closed c1010trr_closed
theorem c1010t_closed : every (GhostNGram.checkLocal c1010M c1010S 2) c1010t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 671090058) c1010tl c1010tr (by decide +kernel) c1010tl_closed c1010tr_closed
noncomputable def c1010 : VerifiedNonhalting4 := ⟨c1010M,
  GhostNGram.check_neverHalts c1010M c1010S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1010t_closed)⟩
noncomputable def c1011M : Machine 4 := unpackMachine4 6274717487
noncomputable def c1011tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2d3b013fd58001e04ff56013b013fd589cec04ff56000024eb9940000000040000045271000000002e650000013f7cc
noncomputable def c1011tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x9dac9fae7d2769a7eb9f4b5a69fae7d2739a7eb9f49dadf6ff580009a7eb9f404e69fae7d2d39a7eb9f4
noncomputable def c1011tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3121368792408) c1011tlll c1011tllr
noncomputable def c1011tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x9ce69febb64009a7faed904e69febb6400024e22819cecdfae7d2d3b37eb9f400000008a0400027fa8bd
noncomputable def c1011tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xa000162a76b27faee10001a8a4e0a73b37faed99da69febb66d69a7faed904ecdfebb66d3b37faed9
noncomputable def c1011tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3107853414105) c1011tlrl c1011tlrr
noncomputable def c1011tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 84615805428) c1011tll c1011tlr
noncomputable def c1011trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xb4fa04fd7a813e813f5ea9cfa04fd7aa76b0009fe2b5b09fb7f480098009fda03ec0027f8ad8b0009fe2
noncomputable def c1011trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x3ec000309c0007f5148304eda8a6c7ed6c00004839dbbf6fd7a813b00004837db0000120f16c0000483
noncomputable def c1011trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3122039879146) c1011trll c1011trlr
noncomputable def c1011trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xb5a604fecbe739813fb2fb4e604fecbc009c527b2fb62c000309e76b7f51c2700260002cbc139813fb2f
noncomputable def c1011trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xb4ec9fb6dfed3b0009b7fb5b00026dfc0078009b7f9dac04ff0ded6c27faa47b62804fdbae73b0009b7f
noncomputable def c1011trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2708511390511) c1011trrl c1011trrr
noncomputable def c1011tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2708782189607) c1011trl c1011trr
noncomputable def c1011t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 743601546) c1011tl c1011tr
noncomputable def c1011S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x7dbf027e9febfa8a7edd45200262938000), (unpackWindows 15 3 5 0x16b62d8b4ed6b4ed39d813b01f6b5a73b4ed39ce7304e6004c0078000), c1011t⟩
theorem c1011tlll_closed : every (GhostNGram.checkLocal c1011M c1011S 2) c1011tlll.values = true := by
  decide +kernel
theorem c1011tllr_closed : every (GhostNGram.checkLocal c1011M c1011S 2) c1011tllr.values = true := by
  decide +kernel
theorem c1011tll_closed : every (GhostNGram.checkLocal c1011M c1011S 2) c1011tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3121368792408) c1011tlll c1011tllr (by decide +kernel) c1011tlll_closed c1011tllr_closed
theorem c1011tlrl_closed : every (GhostNGram.checkLocal c1011M c1011S 2) c1011tlrl.values = true := by
  decide +kernel
theorem c1011tlrr_closed : every (GhostNGram.checkLocal c1011M c1011S 2) c1011tlrr.values = true := by
  decide +kernel
theorem c1011tlr_closed : every (GhostNGram.checkLocal c1011M c1011S 2) c1011tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3107853414105) c1011tlrl c1011tlrr (by decide +kernel) c1011tlrl_closed c1011tlrr_closed
theorem c1011tl_closed : every (GhostNGram.checkLocal c1011M c1011S 2) c1011tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 84615805428) c1011tll c1011tlr (by decide +kernel) c1011tll_closed c1011tlr_closed
theorem c1011trll_closed : every (GhostNGram.checkLocal c1011M c1011S 2) c1011trll.values = true := by
  decide +kernel
theorem c1011trlr_closed : every (GhostNGram.checkLocal c1011M c1011S 2) c1011trlr.values = true := by
  decide +kernel
theorem c1011trl_closed : every (GhostNGram.checkLocal c1011M c1011S 2) c1011trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3122039879146) c1011trll c1011trlr (by decide +kernel) c1011trll_closed c1011trlr_closed
theorem c1011trrl_closed : every (GhostNGram.checkLocal c1011M c1011S 2) c1011trrl.values = true := by
  decide +kernel
theorem c1011trrr_closed : every (GhostNGram.checkLocal c1011M c1011S 2) c1011trrr.values = true := by
  decide +kernel
theorem c1011trr_closed : every (GhostNGram.checkLocal c1011M c1011S 2) c1011trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2708511390511) c1011trrl c1011trrr (by decide +kernel) c1011trrl_closed c1011trrr_closed
theorem c1011tr_closed : every (GhostNGram.checkLocal c1011M c1011S 2) c1011tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2708782189607) c1011trl c1011trr (by decide +kernel) c1011trl_closed c1011trr_closed
theorem c1011t_closed : every (GhostNGram.checkLocal c1011M c1011S 2) c1011t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 743601546) c1011tl c1011tr (by decide +kernel) c1011tl_closed c1011tr_closed
noncomputable def c1011 : VerifiedNonhalting4 := ⟨c1011M,
  GhostNGram.check_neverHalts c1011M c1011S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1011t_closed)⟩
noncomputable def c1012M : Machine 4 := unpackMachine4 7874613487
noncomputable def c1012tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0c80310c3403c0000cc03f000fc
noncomputable def c1012tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c3cf03303f3f2ccc8f32c3c8c03
noncomputable def c1012t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c1012tl c1012tr
noncomputable def c1012S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1012t⟩
theorem c1012tl_closed : every (GhostNGram.checkLocal c1012M c1012S 1) c1012tl.values = true := by
  decide +kernel
theorem c1012tr_closed : every (GhostNGram.checkLocal c1012M c1012S 1) c1012tr.values = true := by
  decide +kernel
theorem c1012t_closed : every (GhostNGram.checkLocal c1012M c1012S 1) c1012t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c1012tl c1012tr (by decide +kernel) c1012tl_closed c1012tr_closed
noncomputable def c1012 : VerifiedNonhalting4 := ⟨c1012M,
  GhostNGram.check_neverHalts c1012M c1012S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1012t_closed)⟩
noncomputable def c1013M : Machine 4 := unpackMachine4 7874621487
noncomputable def c1013tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0c80310c3403c0000cc03f000fc
noncomputable def c1013tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c3cf03303f3f2ccc8f32c3c8c03
noncomputable def c1013t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c1013tl c1013tr
noncomputable def c1013S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1013t⟩
theorem c1013tl_closed : every (GhostNGram.checkLocal c1013M c1013S 1) c1013tl.values = true := by
  decide +kernel
theorem c1013tr_closed : every (GhostNGram.checkLocal c1013M c1013S 1) c1013tr.values = true := by
  decide +kernel
theorem c1013t_closed : every (GhostNGram.checkLocal c1013M c1013S 1) c1013t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c1013tl c1013tr (by decide +kernel) c1013tl_closed c1013tr_closed
noncomputable def c1013 : VerifiedNonhalting4 := ⟨c1013M,
  GhostNGram.check_neverHalts c1013M c1013S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1013t_closed)⟩
noncomputable def c1014M : Machine 4 := unpackMachine4 7874653487
noncomputable def c1014t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303f03230c8c0303f00310000cc000f033d
noncomputable def c1014S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1014t⟩
theorem c1014t_closed : every (GhostNGram.checkLocal c1014M c1014S 1) c1014t.values = true := by
  decide +kernel
noncomputable def c1014 : VerifiedNonhalting4 := ⟨c1014M,
  GhostNGram.check_neverHalts c1014M c1014S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1014t_closed)⟩
noncomputable def c1015M : Machine 4 := unpackMachine4 11039365487
noncomputable def c1015tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0c8f3200c83313cc4c3200c43fc3ff00fc00000c033f0c31
noncomputable def c1015tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333fccf3c3cc0ff03ff0f00cc30e3c3800e33cbcf2303800f
noncomputable def c1015t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c1015tl c1015tr
noncomputable def c1015S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1015t⟩
theorem c1015tl_closed : every (GhostNGram.checkLocal c1015M c1015S 1) c1015tl.values = true := by
  decide +kernel
theorem c1015tr_closed : every (GhostNGram.checkLocal c1015M c1015S 1) c1015tr.values = true := by
  decide +kernel
theorem c1015t_closed : every (GhostNGram.checkLocal c1015M c1015S 1) c1015t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c1015tl c1015tr (by decide +kernel) c1015tl_closed c1015tr_closed
noncomputable def c1015 : VerifiedNonhalting4 := ⟨c1015M,
  GhostNGram.check_neverHalts c1015M c1015S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1015t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part062
