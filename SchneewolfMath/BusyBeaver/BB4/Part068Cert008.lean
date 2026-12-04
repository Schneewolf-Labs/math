import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part068
noncomputable def c844M : Machine 4 := unpackMachine4 4665767487
noncomputable def c844tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc2c30bc3100c7031c00b0fc0ff303c000003c03f33fc
noncomputable def c844tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333cfcfcff8c33303f0fe33f8fc20f0b3c2c0f83fe
noncomputable def c844t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3266) c844tl c844tr
noncomputable def c844S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c844t⟩
theorem c844tl_closed : every (GhostNGram.checkLocal c844M c844S 1) c844tl.values = true := by
  decide +kernel
theorem c844tr_closed : every (GhostNGram.checkLocal c844M c844S 1) c844tr.values = true := by
  decide +kernel
theorem c844t_closed : every (GhostNGram.checkLocal c844M c844S 1) c844t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3266) c844tl c844tr (by decide +kernel) c844tl_closed c844tr_closed
noncomputable def c844 : VerifiedNonhalting4 := ⟨c844M,
  GhostNGram.check_neverHalts c844M c844S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c844t_closed)⟩
noncomputable def c845M : Machine 4 := unpackMachine4 5945767487
noncomputable def c845tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc43fccff00fc000003cc0f30fc
noncomputable def c845tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f083c2cf0b0c230c7c310308cc2
noncomputable def c845tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12337) c845tll c845tlr
noncomputable def c845tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3f3c3cfcf3f0cf303c0cf333c00fc0ccc33cffb0fe33f83fe00cf00f
noncomputable def c845t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c845tl c845tr
noncomputable def c845S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c845t⟩
theorem c845tll_closed : every (GhostNGram.checkLocal c845M c845S 1) c845tll.values = true := by
  decide +kernel
theorem c845tlr_closed : every (GhostNGram.checkLocal c845M c845S 1) c845tlr.values = true := by
  decide +kernel
theorem c845tl_closed : every (GhostNGram.checkLocal c845M c845S 1) c845tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12337) c845tll c845tlr (by decide +kernel) c845tll_closed c845tlr_closed
theorem c845tr_closed : every (GhostNGram.checkLocal c845M c845S 1) c845tr.values = true := by
  decide +kernel
theorem c845t_closed : every (GhostNGram.checkLocal c845M c845S 1) c845t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c845tl c845tr (by decide +kernel) c845tl_closed c845tr_closed
noncomputable def c845 : VerifiedNonhalting4 := ⟨c845M,
  GhostNGram.check_neverHalts c845M c845S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c845t_closed)⟩
noncomputable def c846M : Machine 4 := unpackMachine4 12345767487
noncomputable def c846tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf0c4fc31000c430313c0c40cfc00ff00c3c00000003c003f00ffc
noncomputable def c846tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xfc2003f8fff10030803c23c3c4fcf13ccc43f313fcc4f3f1
noncomputable def c846tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13105) c846tll c846tlr
noncomputable def c846trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcccc3f330c0cc0c330f0cc0ffe0fff803fe033f83cfe0cff80033
noncomputable def c846trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33cf0ff3c3f0f0c33c3ccf00c3c330f0c03c0c0f0f03c0f0f
noncomputable def c846tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15) c846trl c846trr
noncomputable def c846t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12542) c846tl c846tr
noncomputable def c846S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c846t⟩
theorem c846tll_closed : every (GhostNGram.checkLocal c846M c846S 2) c846tll.values = true := by
  decide +kernel
theorem c846tlr_closed : every (GhostNGram.checkLocal c846M c846S 2) c846tlr.values = true := by
  decide +kernel
theorem c846tl_closed : every (GhostNGram.checkLocal c846M c846S 2) c846tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13105) c846tll c846tlr (by decide +kernel) c846tll_closed c846tlr_closed
theorem c846trl_closed : every (GhostNGram.checkLocal c846M c846S 2) c846trl.values = true := by
  decide +kernel
theorem c846trr_closed : every (GhostNGram.checkLocal c846M c846S 2) c846trr.values = true := by
  decide +kernel
theorem c846tr_closed : every (GhostNGram.checkLocal c846M c846S 2) c846tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15) c846trl c846trr (by decide +kernel) c846trl_closed c846trr_closed
theorem c846t_closed : every (GhostNGram.checkLocal c846M c846S 2) c846t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12542) c846tl c846tr (by decide +kernel) c846tl_closed c846tr_closed
noncomputable def c846 : VerifiedNonhalting4 := ⟨c846M,
  GhostNGram.check_neverHalts c846M c846S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c846t_closed)⟩
noncomputable def c847M : Machine 4 := unpackMachine4 14905767487
noncomputable def c847tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xaceb76e66d2b3a80b79b4002176e66d213addb99b4000c0009e5000800b79b40000000040213a8000794acea0001e5213a80b79b4
noncomputable def c847tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xc02ddaf800016ed81a9d5e0016e980678005bae33d60000a04000000228184eb96e66d2b3ae5b99b4abd20000a040000045302
noncomputable def c847tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2254150068) c847tll c847tlr
noncomputable def c847trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x9d665bb735a13ae5b96ceaceb96e5b3810996edcd684eb76e5b3ab3addb96ceacea02ddaf8000372d842002176e5b3800865b96ce
noncomputable def c847trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2759b72dae704265bb6b9e75996edae70426dcb6b9c1098005adf9d66dcb735a7578000483019e000162e7598005adf
noncomputable def c847tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 71327472854) c847trl c847trr
noncomputable def c847t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2283446957758) c847tl c847tr
noncomputable def c847S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0xcb7376e405bb72d2dda00140010000), (unpackWindows 9 3 5 0x567584eb3acc10980109d5e033c0030000), c847t⟩
theorem c847tll_closed : every (GhostNGram.checkLocal c847M c847S 2) c847tll.values = true := by
  decide +kernel
theorem c847tlr_closed : every (GhostNGram.checkLocal c847M c847S 2) c847tlr.values = true := by
  decide +kernel
theorem c847tl_closed : every (GhostNGram.checkLocal c847M c847S 2) c847tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2254150068) c847tll c847tlr (by decide +kernel) c847tll_closed c847tlr_closed
theorem c847trl_closed : every (GhostNGram.checkLocal c847M c847S 2) c847trl.values = true := by
  decide +kernel
theorem c847trr_closed : every (GhostNGram.checkLocal c847M c847S 2) c847trr.values = true := by
  decide +kernel
theorem c847tr_closed : every (GhostNGram.checkLocal c847M c847S 2) c847tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 71327472854) c847trl c847trr (by decide +kernel) c847trl_closed c847trr_closed
theorem c847t_closed : every (GhostNGram.checkLocal c847M c847S 2) c847t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2283446957758) c847tl c847tr (by decide +kernel) c847tl_closed c847tr_closed
noncomputable def c847 : VerifiedNonhalting4 := ⟨c847M,
  GhostNGram.check_neverHalts c847M c847S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c847t_closed)⟩
noncomputable def c848M : Machine 4 := unpackMachine4 17465767487
noncomputable def c848tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc20f08c31f0c7c0203f03fc000300000f0031
noncomputable def c848tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ffcc3330fccff0ff8ffe03f8cfef3fbffe
noncomputable def c848t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c848tl c848tr
noncomputable def c848S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c848t⟩
theorem c848tl_closed : every (GhostNGram.checkLocal c848M c848S 1) c848tl.values = true := by
  decide +kernel
theorem c848tr_closed : every (GhostNGram.checkLocal c848M c848S 1) c848tr.values = true := by
  decide +kernel
theorem c848t_closed : every (GhostNGram.checkLocal c848M c848S 1) c848t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c848tl c848tr (by decide +kernel) c848tl_closed c848tr_closed
noncomputable def c848 : VerifiedNonhalting4 := ⟨c848M,
  GhostNGram.check_neverHalts c848M c848S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c848t_closed)⟩
noncomputable def c849M : Machine 4 := unpackMachine4 18745767487
noncomputable def c849tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3f80c20f08cfe0ff0031000003c03f3c31
noncomputable def c849tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffccfff3fcffff0ccc3f3ffbffe30cfc3f
noncomputable def c849t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1022) c849tl c849tr
noncomputable def c849S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c849t⟩
theorem c849tl_closed : every (GhostNGram.checkLocal c849M c849S 1) c849tl.values = true := by
  decide +kernel
theorem c849tr_closed : every (GhostNGram.checkLocal c849M c849S 1) c849tr.values = true := by
  decide +kernel
theorem c849t_closed : every (GhostNGram.checkLocal c849M c849S 1) c849t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1022) c849tl c849tr (by decide +kernel) c849tl_closed c849tr_closed
noncomputable def c849 : VerifiedNonhalting4 := ⟨c849M,
  GhostNGram.check_neverHalts c849M c849S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c849t_closed)⟩
noncomputable def c850M : Machine 4 := unpackMachine4 21305767487
noncomputable def c850t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33fcfff30cccfe0ff8c3f0308031f0c40fc000003c0ff03c2
noncomputable def c850S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c850t⟩
theorem c850t_closed : every (GhostNGram.checkLocal c850M c850S 1) c850t.values = true := by
  decide +kernel
noncomputable def c850 : VerifiedNonhalting4 := ⟨c850M,
  GhostNGram.check_neverHalts c850M c850S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c850t_closed)⟩
noncomputable def c851M : Machine 4 := unpackMachine4 23865767487
noncomputable def c851t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfff30fccff0ff80fe33f8c330308031f0c40fc000003c0ff03c2
noncomputable def c851S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c851t⟩
theorem c851t_closed : every (GhostNGram.checkLocal c851M c851S 1) c851t.values = true := by
  decide +kernel
noncomputable def c851 : VerifiedNonhalting4 := ⟨c851M,
  GhostNGram.check_neverHalts c851M c851S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c851t_closed)⟩
noncomputable def c852M : Machine 4 := unpackMachine4 8508967487
noncomputable def c852tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3cfc40c313f0c4ff31030f00031000000f00000f0f031
noncomputable def c852tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfcf0f0cc3f3300f3c3ffe0030830fe0f3f83033
noncomputable def c852t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65521) c852tl c852tr
noncomputable def c852S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 2 3 2 0xc0), c852t⟩
theorem c852tl_closed : every (GhostNGram.checkLocal c852M c852S 2) c852tl.values = true := by
  decide +kernel
theorem c852tr_closed : every (GhostNGram.checkLocal c852M c852S 2) c852tr.values = true := by
  decide +kernel
theorem c852t_closed : every (GhostNGram.checkLocal c852M c852S 2) c852t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65521) c852tl c852tr (by decide +kernel) c852tl_closed c852tr_closed
noncomputable def c852 : VerifiedNonhalting4 := ⟨c852M,
  GhostNGram.check_neverHalts c852M c852S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c852t_closed)⟩
noncomputable def c853M : Machine 4 := unpackMachine4 17468967487
noncomputable def c853t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffccfe30cfc31000003c00c40c2
noncomputable def c853S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c853t⟩
theorem c853t_closed : every (GhostNGram.checkLocal c853M c853S 1) c853t.values = true := by
  decide +kernel
noncomputable def c853 : VerifiedNonhalting4 := ⟨c853M,
  GhostNGram.check_neverHalts c853M c853S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c853t_closed)⟩
noncomputable def c854M : Machine 4 := unpackMachine4 18748967487
noncomputable def c854t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fff0ffcfff33ffc33f0ffcfff3f80c233f8031000003cf0c4c33
noncomputable def c854S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c854t⟩
theorem c854t_closed : every (GhostNGram.checkLocal c854M c854S 1) c854t.values = true := by
  decide +kernel
noncomputable def c854 : VerifiedNonhalting4 := ⟨c854M,
  GhostNGram.check_neverHalts c854M c854S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c854t_closed)⟩
noncomputable def c855M : Machine 4 := unpackMachine4 851367487
noncomputable def c855tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf031fc0c7f33c0ccf0f33c000c4f03cfc0f0003c00003c0000c0f0033c
noncomputable def c855tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf0f3fc3cff0330c0ccf0330c3cc30ce3c338f00efc00800c2fc03bf0ce
noncomputable def c855t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61442) c855tl c855tr
noncomputable def c855S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0xfcf0c0), c855t⟩
theorem c855tl_closed : every (GhostNGram.checkLocal c855M c855S 2) c855tl.values = true := by
  decide +kernel
theorem c855tr_closed : every (GhostNGram.checkLocal c855M c855S 2) c855tr.values = true := by
  decide +kernel
theorem c855t_closed : every (GhostNGram.checkLocal c855M c855S 2) c855t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61442) c855tl c855tr (by decide +kernel) c855tl_closed c855tr_closed
noncomputable def c855 : VerifiedNonhalting4 := ⟨c855M,
  GhostNGram.check_neverHalts c855M c855S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c855t_closed)⟩
noncomputable def c856M : Machine 4 := unpackMachine4 854575487
noncomputable def c856tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x333c00f303c0cf00c00003000cc030c0
noncomputable def c856tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0d3cc7f313034331c0c4c31f0c7331
noncomputable def c856tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 49) c856tll c856tlr
noncomputable def c856trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cc2030b0c2330bc02cc34f0dfc37f02
noncomputable def c856trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33ccc333cccccefc380cec33bcce
noncomputable def c856tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15374) c856trl c856trr
noncomputable def c856t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 781) c856tl c856tr
noncomputable def c856S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c856t⟩
theorem c856tll_closed : every (GhostNGram.checkLocal c856M c856S 1) c856tll.values = true := by
  decide +kernel
theorem c856tlr_closed : every (GhostNGram.checkLocal c856M c856S 1) c856tlr.values = true := by
  decide +kernel
theorem c856tl_closed : every (GhostNGram.checkLocal c856M c856S 1) c856tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 49) c856tll c856tlr (by decide +kernel) c856tll_closed c856tlr_closed
theorem c856trl_closed : every (GhostNGram.checkLocal c856M c856S 1) c856trl.values = true := by
  decide +kernel
theorem c856trr_closed : every (GhostNGram.checkLocal c856M c856S 1) c856trr.values = true := by
  decide +kernel
theorem c856tr_closed : every (GhostNGram.checkLocal c856M c856S 1) c856tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15374) c856trl c856trr (by decide +kernel) c856trl_closed c856trr_closed
theorem c856t_closed : every (GhostNGram.checkLocal c856M c856S 1) c856t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 781) c856tl c856tr (by decide +kernel) c856tl_closed c856tr_closed
noncomputable def c856 : VerifiedNonhalting4 := ⟨c856M,
  GhostNGram.check_neverHalts c856M c856S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c856t_closed)⟩
noncomputable def c857M : Machine 4 := unpackMachine4 854591487
noncomputable def c857tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xccf003cc0f033ccc000c000030000c030c0
noncomputable def c857tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0d3cc7f313034331c0c4c31f0c7331
noncomputable def c857tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 49) c857tll c857tlr
noncomputable def c857trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x330bf02030b0c2c00bc02cc34f0dfc37302
noncomputable def c857trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf3f338c333ccf0cef03bf0e0338cce
noncomputable def c857tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15554) c857trl c857trr
noncomputable def c857t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 781) c857tl c857tr
noncomputable def c857S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c857t⟩
theorem c857tll_closed : every (GhostNGram.checkLocal c857M c857S 1) c857tll.values = true := by
  decide +kernel
theorem c857tlr_closed : every (GhostNGram.checkLocal c857M c857S 1) c857tlr.values = true := by
  decide +kernel
theorem c857tl_closed : every (GhostNGram.checkLocal c857M c857S 1) c857tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 49) c857tll c857tlr (by decide +kernel) c857tll_closed c857tlr_closed
theorem c857trl_closed : every (GhostNGram.checkLocal c857M c857S 1) c857trl.values = true := by
  decide +kernel
theorem c857trr_closed : every (GhostNGram.checkLocal c857M c857S 1) c857trr.values = true := by
  decide +kernel
theorem c857tr_closed : every (GhostNGram.checkLocal c857M c857S 1) c857tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15554) c857trl c857trr (by decide +kernel) c857trl_closed c857trr_closed
theorem c857t_closed : every (GhostNGram.checkLocal c857M c857S 1) c857t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 781) c857tl c857tr (by decide +kernel) c857tl_closed c857tr_closed
noncomputable def c857 : VerifiedNonhalting4 := ⟨c857M,
  GhostNGram.check_neverHalts c857M c857S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c857t_closed)⟩
noncomputable def c858M : Machine 4 := unpackMachine4 854599487
noncomputable def c858tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30c7c31ccf0031c0c403cc0f33000003000c30033c
noncomputable def c858tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf0dfc37c0d0c3730d003700dccc4f31fcc4c0d
noncomputable def c858tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c858tll c858tlr
noncomputable def c858trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfc380ce303bc0e3c3b0c2330bf02f008f02030bcc2
noncomputable def c858trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30f333cf3333ccc0f3c0ccc33333bcce00cc333
noncomputable def c858tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12494) c858trl c858trr
noncomputable def c858t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c858tl c858tr
noncomputable def c858S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c858t⟩
theorem c858tll_closed : every (GhostNGram.checkLocal c858M c858S 1) c858tll.values = true := by
  decide +kernel
theorem c858tlr_closed : every (GhostNGram.checkLocal c858M c858S 1) c858tlr.values = true := by
  decide +kernel
theorem c858tl_closed : every (GhostNGram.checkLocal c858M c858S 1) c858tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c858tll c858tlr (by decide +kernel) c858tll_closed c858tlr_closed
theorem c858trl_closed : every (GhostNGram.checkLocal c858M c858S 1) c858trl.values = true := by
  decide +kernel
theorem c858trr_closed : every (GhostNGram.checkLocal c858M c858S 1) c858trr.values = true := by
  decide +kernel
theorem c858tr_closed : every (GhostNGram.checkLocal c858M c858S 1) c858tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12494) c858trl c858trr (by decide +kernel) c858trl_closed c858trr_closed
theorem c858t_closed : every (GhostNGram.checkLocal c858M c858S 1) c858t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c858tl c858tr (by decide +kernel) c858tl_closed c858tr_closed
noncomputable def c858 : VerifiedNonhalting4 := ⟨c858M,
  GhostNGram.check_neverHalts c858M c858S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c858t_closed)⟩
noncomputable def c859M : Machine 4 := unpackMachine4 854615487
noncomputable def c859tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3c0cf003cc0f0c3cf003300000300030030c0
noncomputable def c859tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc034f31fcc400df0c433100c703130c7331
noncomputable def c859tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13116) c859tll c859tlr
noncomputable def c859trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcc2f30bf02030b0c23c37f0df03430dcc37c02
noncomputable def c859trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33cfc333ccff33333bccefc380cec338c33
noncomputable def c859tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15374) c859trl c859trr
noncomputable def c859t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c859tl c859tr
noncomputable def c859S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c859t⟩
theorem c859tll_closed : every (GhostNGram.checkLocal c859M c859S 1) c859tll.values = true := by
  decide +kernel
theorem c859tlr_closed : every (GhostNGram.checkLocal c859M c859S 1) c859tlr.values = true := by
  decide +kernel
theorem c859tl_closed : every (GhostNGram.checkLocal c859M c859S 1) c859tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13116) c859tll c859tlr (by decide +kernel) c859tll_closed c859tlr_closed
theorem c859trl_closed : every (GhostNGram.checkLocal c859M c859S 1) c859trl.values = true := by
  decide +kernel
theorem c859trr_closed : every (GhostNGram.checkLocal c859M c859S 1) c859trr.values = true := by
  decide +kernel
theorem c859tr_closed : every (GhostNGram.checkLocal c859M c859S 1) c859tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15374) c859trl c859trr (by decide +kernel) c859trl_closed c859trr_closed
theorem c859t_closed : every (GhostNGram.checkLocal c859M c859S 1) c859t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c859tl c859tr (by decide +kernel) c859tl_closed c859tr_closed
noncomputable def c859 : VerifiedNonhalting4 := ⟨c859M,
  GhostNGram.check_neverHalts c859M c859S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c859t_closed)⟩
noncomputable def c860M : Machine 4 := unpackMachine4 854623487
noncomputable def c860tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x31c0f033cccf30c00003000cc0003c
noncomputable def c860tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0dfcc400dc03733130c7c310cc4f31
noncomputable def c860tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12337) c860tll c860tlr
noncomputable def c860trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcc2fc080c2c30bf0d0c3730d3c37c02
noncomputable def c860trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf3f338c333ccf0cef03bf0e0338cce
noncomputable def c860tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15554) c860trl c860trr
noncomputable def c860t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15373) c860tl c860tr
noncomputable def c860S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c860t⟩
theorem c860tll_closed : every (GhostNGram.checkLocal c860M c860S 1) c860tll.values = true := by
  decide +kernel
theorem c860tlr_closed : every (GhostNGram.checkLocal c860M c860S 1) c860tlr.values = true := by
  decide +kernel
theorem c860tl_closed : every (GhostNGram.checkLocal c860M c860S 1) c860tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12337) c860tll c860tlr (by decide +kernel) c860tll_closed c860tlr_closed
theorem c860trl_closed : every (GhostNGram.checkLocal c860M c860S 1) c860trl.values = true := by
  decide +kernel
theorem c860trr_closed : every (GhostNGram.checkLocal c860M c860S 1) c860trr.values = true := by
  decide +kernel
theorem c860tr_closed : every (GhostNGram.checkLocal c860M c860S 1) c860tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15554) c860trl c860trr (by decide +kernel) c860trl_closed c860trr_closed
theorem c860t_closed : every (GhostNGram.checkLocal c860M c860S 1) c860t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15373) c860tl c860tr (by decide +kernel) c860tl_closed c860tr_closed
noncomputable def c860 : VerifiedNonhalting4 := ⟨c860M,
  GhostNGram.check_neverHalts c860M c860S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c860t_closed)⟩
noncomputable def c861M : Machine 4 := unpackMachine4 854631487
noncomputable def c861tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x31c0c703c0cf333ccc030c000030000c0003c
noncomputable def c861tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30dcc3700d3037c0d3cc7f31f0c4331ccc400d
noncomputable def c861tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3121) c861tll c861tlr
noncomputable def c861trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cc200380c2c308cc2300bc02fc34002c00bf02
noncomputable def c861trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33cfcce30ccf33033b0ce303bc0efc38cce
noncomputable def c861tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12302) c861trl c861trr
noncomputable def c861t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3853) c861tl c861tr
noncomputable def c861S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c861t⟩
theorem c861tll_closed : every (GhostNGram.checkLocal c861M c861S 1) c861tll.values = true := by
  decide +kernel
theorem c861tlr_closed : every (GhostNGram.checkLocal c861M c861S 1) c861tlr.values = true := by
  decide +kernel
theorem c861tl_closed : every (GhostNGram.checkLocal c861M c861S 1) c861tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3121) c861tll c861tlr (by decide +kernel) c861tll_closed c861tlr_closed
theorem c861trl_closed : every (GhostNGram.checkLocal c861M c861S 1) c861trl.values = true := by
  decide +kernel
theorem c861trr_closed : every (GhostNGram.checkLocal c861M c861S 1) c861trr.values = true := by
  decide +kernel
theorem c861tr_closed : every (GhostNGram.checkLocal c861M c861S 1) c861tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12302) c861trl c861trr (by decide +kernel) c861trl_closed c861trr_closed
theorem c861t_closed : every (GhostNGram.checkLocal c861M c861S 1) c861t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3853) c861tl c861tr (by decide +kernel) c861tl_closed c861tr_closed
noncomputable def c861 : VerifiedNonhalting4 := ⟨c861M,
  GhostNGram.check_neverHalts c861M c861S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c861t_closed)⟩
noncomputable def c862M : Machine 4 := unpackMachine4 854655487
noncomputable def c862tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0f0cc0f30003ccc03f000003000f0030c0
noncomputable def c862tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f310cc73313cc4c31ccf0031c0c7c31
noncomputable def c862tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 828) c862tll c862tlr
noncomputable def c862trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x330bf02030b0c23cf7f3df0f433dccf7c02
noncomputable def c862trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf3f338c333ccf0cef03bf0e0338cce
noncomputable def c862tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15554) c862trl c862trr
noncomputable def c862t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c862tl c862tr
noncomputable def c862S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c862t⟩
theorem c862tll_closed : every (GhostNGram.checkLocal c862M c862S 1) c862tll.values = true := by
  decide +kernel
theorem c862tlr_closed : every (GhostNGram.checkLocal c862M c862S 1) c862tlr.values = true := by
  decide +kernel
theorem c862tl_closed : every (GhostNGram.checkLocal c862M c862S 1) c862tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 828) c862tll c862tlr (by decide +kernel) c862tll_closed c862tlr_closed
theorem c862trl_closed : every (GhostNGram.checkLocal c862M c862S 1) c862trl.values = true := by
  decide +kernel
theorem c862trr_closed : every (GhostNGram.checkLocal c862M c862S 1) c862trr.values = true := by
  decide +kernel
theorem c862tr_closed : every (GhostNGram.checkLocal c862M c862S 1) c862tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15554) c862trl c862trr (by decide +kernel) c862trl_closed c862trr_closed
theorem c862t_closed : every (GhostNGram.checkLocal c862M c862S 1) c862t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c862tl c862tr (by decide +kernel) c862tl_closed c862tr_closed
noncomputable def c862 : VerifiedNonhalting4 := ⟨c862M,
  GhostNGram.check_neverHalts c862M c862S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c862t_closed)⟩
noncomputable def c863M : Machine 4 := unpackMachine4 854663487
noncomputable def c863tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x333d3ffc4033d3cfc4f0f10cfc43ff103cc400313c0c4003c00003c00003cf030f1
noncomputable def c863tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3ff30c0cc33f30ff38f3ce03f38ffce00f3830ce3c33800c20fcf4f0020330833ce
noncomputable def c863t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3901) c863tl c863tr
noncomputable def c863S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x3f3c3f00), (unpackWindows 3 3 2 0xf0c0), c863t⟩
theorem c863tl_closed : every (GhostNGram.checkLocal c863M c863S 2) c863tl.values = true := by
  decide +kernel
theorem c863tr_closed : every (GhostNGram.checkLocal c863M c863S 2) c863tr.values = true := by
  decide +kernel
theorem c863t_closed : every (GhostNGram.checkLocal c863M c863S 2) c863t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3901) c863tl c863tr (by decide +kernel) c863tl_closed c863tr_closed
noncomputable def c863 : VerifiedNonhalting4 := ⟨c863M,
  GhostNGram.check_neverHalts c863M c863S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c863t_closed)⟩
noncomputable def c864M : Machine 4 := unpackMachine4 854671487
noncomputable def c864tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x31c0f033cccf30c00003000cc0003c
noncomputable def c864tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0f7f3130f733130c7c310cc4f31
noncomputable def c864tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12337) c864tll c864tlr
noncomputable def c864trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cc2030b0c2330bc02ccf4f3dfcf7f02
noncomputable def c864trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33ccc333cccccefc380cec33bcce
noncomputable def c864tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15374) c864trl c864trr
noncomputable def c864t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c864tl c864tr
noncomputable def c864S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c864t⟩
theorem c864tll_closed : every (GhostNGram.checkLocal c864M c864S 1) c864tll.values = true := by
  decide +kernel
theorem c864tlr_closed : every (GhostNGram.checkLocal c864M c864S 1) c864tlr.values = true := by
  decide +kernel
theorem c864tl_closed : every (GhostNGram.checkLocal c864M c864S 1) c864tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12337) c864tll c864tlr (by decide +kernel) c864tll_closed c864tlr_closed
theorem c864trl_closed : every (GhostNGram.checkLocal c864M c864S 1) c864trl.values = true := by
  decide +kernel
theorem c864trr_closed : every (GhostNGram.checkLocal c864M c864S 1) c864trr.values = true := by
  decide +kernel
theorem c864tr_closed : every (GhostNGram.checkLocal c864M c864S 1) c864tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15374) c864trl c864trr (by decide +kernel) c864trl_closed c864trr_closed
theorem c864t_closed : every (GhostNGram.checkLocal c864M c864S 1) c864t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c864tl c864tr (by decide +kernel) c864tl_closed c864tr_closed
noncomputable def c864 : VerifiedNonhalting4 := ⟨c864M,
  GhostNGram.check_neverHalts c864M c864S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c864t_closed)⟩
noncomputable def c865M : Machine 4 := unpackMachine4 854679487
noncomputable def c865tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0c433cccf0031c30003c0003000cc0303c
noncomputable def c865tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x333d30f7c3d0cf4f31f0c4331ccc7f31
noncomputable def c865tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3121) c865tll c865tlr
noncomputable def c865trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f0e330bcc2f0380c2fcf7c02fc0b0c2
noncomputable def c865trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf33ccff3333ccc33c338ccef33bc33
noncomputable def c865tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 206) c865trl c865trr
noncomputable def c865t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3901) c865tl c865tr
noncomputable def c865S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c865t⟩
theorem c865tll_closed : every (GhostNGram.checkLocal c865M c865S 1) c865tll.values = true := by
  decide +kernel
theorem c865tlr_closed : every (GhostNGram.checkLocal c865M c865S 1) c865tlr.values = true := by
  decide +kernel
theorem c865tl_closed : every (GhostNGram.checkLocal c865M c865S 1) c865tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3121) c865tll c865tlr (by decide +kernel) c865tll_closed c865tlr_closed
theorem c865trl_closed : every (GhostNGram.checkLocal c865M c865S 1) c865trl.values = true := by
  decide +kernel
theorem c865trr_closed : every (GhostNGram.checkLocal c865M c865S 1) c865trr.values = true := by
  decide +kernel
theorem c865tr_closed : every (GhostNGram.checkLocal c865M c865S 1) c865tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 206) c865trl c865trr (by decide +kernel) c865trl_closed c865trr_closed
theorem c865t_closed : every (GhostNGram.checkLocal c865M c865S 1) c865t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3901) c865tl c865tr (by decide +kernel) c865tl_closed c865tr_closed
noncomputable def c865 : VerifiedNonhalting4 := ⟨c865M,
  GhostNGram.check_neverHalts c865M c865S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c865t_closed)⟩
noncomputable def c866M : Machine 4 := unpackMachine4 854711487
noncomputable def c866tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x31c0f033cccf30c00003000cc0003c
noncomputable def c866tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0f7f3130f733130c7c310cc4f31
noncomputable def c866tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12337) c866tll c866tlr
noncomputable def c866trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cc2030b0c2330bc02ccf4f3dfcf7f02
noncomputable def c866trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33ccc333cccccefc380cec33bcce
noncomputable def c866tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15374) c866trl c866trr
noncomputable def c866t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c866tl c866tr
noncomputable def c866S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c866t⟩
theorem c866tll_closed : every (GhostNGram.checkLocal c866M c866S 1) c866tll.values = true := by
  decide +kernel
theorem c866tlr_closed : every (GhostNGram.checkLocal c866M c866S 1) c866tlr.values = true := by
  decide +kernel
theorem c866tl_closed : every (GhostNGram.checkLocal c866M c866S 1) c866tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12337) c866tll c866tlr (by decide +kernel) c866tll_closed c866tlr_closed
theorem c866trl_closed : every (GhostNGram.checkLocal c866M c866S 1) c866trl.values = true := by
  decide +kernel
theorem c866trr_closed : every (GhostNGram.checkLocal c866M c866S 1) c866trr.values = true := by
  decide +kernel
theorem c866tr_closed : every (GhostNGram.checkLocal c866M c866S 1) c866tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15374) c866trl c866trr (by decide +kernel) c866trl_closed c866trr_closed
theorem c866t_closed : every (GhostNGram.checkLocal c866M c866S 1) c866t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c866tl c866tr (by decide +kernel) c866tl_closed c866tr_closed
noncomputable def c866 : VerifiedNonhalting4 := ⟨c866M,
  GhostNGram.check_neverHalts c866M c866S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c866t_closed)⟩
noncomputable def c867M : Machine 4 := unpackMachine4 854719487
noncomputable def c867tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x33d60000c080006210ba5000c29e1af40004f10bd500000008a04cf5800299900000000401eb30000100000c0009e500004210ba5
noncomputable def c867tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x4f0da9b0001085d20c0006217483019e000162c004e21085e019e014f0b800a8a7883600130842178004cf1085e
noncomputable def c867t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 283394) c867tl c867tr
noncomputable def c867S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x29e0029cf10c42108400010000), (unpackWindows 4 3 5 0x19e67ac0030000), c867t⟩
theorem c867tl_closed : every (GhostNGram.checkLocal c867M c867S 2) c867tl.values = true := by
  decide +kernel
theorem c867tr_closed : every (GhostNGram.checkLocal c867M c867S 2) c867tr.values = true := by
  decide +kernel
theorem c867t_closed : every (GhostNGram.checkLocal c867M c867S 2) c867t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 283394) c867tl c867tr (by decide +kernel) c867tl_closed c867tr_closed
noncomputable def c867 : VerifiedNonhalting4 := ⟨c867M,
  GhostNGram.check_neverHalts c867M c867S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c867t_closed)⟩
noncomputable def c868M : Machine 4 := unpackMachine4 857767487
noncomputable def c868tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x333c00c403cc0f033ccc000c000030000c030c0
noncomputable def c868tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf008002c008c02ccc4f3130c7c310cc7f31
noncomputable def c868tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12337) c868tll c868tlr
noncomputable def c868trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0ef03bcc2003b00e030b0c2cc08f02fc08cc2
noncomputable def c868trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33cfcce30ccf33033b0cecc38f0efc38cce
noncomputable def c868tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 782) c868trl c868trr
noncomputable def c868t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 770) c868tl c868tr
noncomputable def c868S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c868t⟩
theorem c868tll_closed : every (GhostNGram.checkLocal c868M c868S 1) c868tll.values = true := by
  decide +kernel
theorem c868tlr_closed : every (GhostNGram.checkLocal c868M c868S 1) c868tlr.values = true := by
  decide +kernel
theorem c868tl_closed : every (GhostNGram.checkLocal c868M c868S 1) c868tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12337) c868tll c868tlr (by decide +kernel) c868tll_closed c868tlr_closed
theorem c868trl_closed : every (GhostNGram.checkLocal c868M c868S 1) c868trl.values = true := by
  decide +kernel
theorem c868trr_closed : every (GhostNGram.checkLocal c868M c868S 1) c868trr.values = true := by
  decide +kernel
theorem c868tr_closed : every (GhostNGram.checkLocal c868M c868S 1) c868tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 782) c868trl c868trr (by decide +kernel) c868trl_closed c868trr_closed
theorem c868t_closed : every (GhostNGram.checkLocal c868M c868S 1) c868t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 770) c868tl c868tr (by decide +kernel) c868tl_closed c868tr_closed
noncomputable def c868 : VerifiedNonhalting4 := ⟨c868M,
  GhostNGram.check_neverHalts c868M c868S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c868t_closed)⟩
noncomputable def c869M : Machine 4 := unpackMachine4 3420967487
noncomputable def c869tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0c70fc00c703c000300000f00fc
noncomputable def c869tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf30b0c2330bc02f0c40f1c3c40c2
noncomputable def c869tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3121) c869tll c869tlr
noncomputable def c869trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30ccccef3380cecf08fc2ff0b0ce
noncomputable def c869trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc3f30f3c3cc0fccccf33fccc30f
noncomputable def c869tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 819) c869trl c869trr
noncomputable def c869t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c869tl c869tr
noncomputable def c869S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c869t⟩
theorem c869tll_closed : every (GhostNGram.checkLocal c869M c869S 1) c869tll.values = true := by
  decide +kernel
theorem c869tlr_closed : every (GhostNGram.checkLocal c869M c869S 1) c869tlr.values = true := by
  decide +kernel
theorem c869tl_closed : every (GhostNGram.checkLocal c869M c869S 1) c869tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3121) c869tll c869tlr (by decide +kernel) c869tll_closed c869tlr_closed
theorem c869trl_closed : every (GhostNGram.checkLocal c869M c869S 1) c869trl.values = true := by
  decide +kernel
theorem c869trr_closed : every (GhostNGram.checkLocal c869M c869S 1) c869trr.values = true := by
  decide +kernel
theorem c869tr_closed : every (GhostNGram.checkLocal c869M c869S 1) c869tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 819) c869trl c869trr (by decide +kernel) c869trl_closed c869trr_closed
theorem c869t_closed : every (GhostNGram.checkLocal c869M c869S 1) c869t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c869tl c869tr (by decide +kernel) c869tl_closed c869tr_closed
noncomputable def c869 : VerifiedNonhalting4 := ⟨c869M,
  GhostNGram.check_neverHalts c869M c869S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c869t_closed)⟩
noncomputable def c870M : Machine 4 := unpackMachine4 8540967487
noncomputable def c870tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xcd48002899335228ca365a9b465195000000008a04000514e281000d4539a50000468a71800000000401a930000100000c0009a51a9b0051950
noncomputable def c870tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x34a34537019b1a292eccd4ca34b2a019a000122c0030a34537019a0146898066c651a2633520000c0800000453020000a714c08cd48a34b2a
noncomputable def c870t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 881754056921) c870tl c870tr
noncomputable def c870S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x251a0a34946428ca3288051a29d1a280010000), (unpackWindows 4 3 5 0x19a66a40030000), c870t⟩
theorem c870tl_closed : every (GhostNGram.checkLocal c870M c870S 2) c870tl.values = true := by
  decide +kernel
theorem c870tr_closed : every (GhostNGram.checkLocal c870M c870S 2) c870tr.values = true := by
  decide +kernel
theorem c870t_closed : every (GhostNGram.checkLocal c870M c870S 2) c870t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 881754056921) c870tl c870tr (by decide +kernel) c870tl_closed c870tr_closed
noncomputable def c870 : VerifiedNonhalting4 := ⟨c870M,
  GhostNGram.check_neverHalts c870M c870S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c870t_closed)⟩
noncomputable def c871M : Machine 4 := unpackMachine4 9820967487
noncomputable def c871tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x33520009e65b583e4a6bc00000008a05b5800026bc00000000401a930000100000c0009a500033e4a6bc
noncomputable def c871tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x19a013e49800000453020001253cc08cd480003020000f929e64cdabe4a7c1836af929f060d48000302
noncomputable def c871tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2256065800089) c871tll c871tlr
noncomputable def c871tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x6d60a7c94ddb5809f2537000ca7c94deb06a9f2aabac1a27caaac066a9f2aab000c27c94deb06800048bac1b253e558066800048b836b253e128cda804f84a836a013e128cdac94f84a019b253e55806689f2aab
noncomputable def c871t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2956682656038) c871tl c871tr
noncomputable def c871S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0xa7c84f9494f009ef9280010000), (unpackWindows 9 3 5 0x41b5336adac2b0680cd835266a40030000), c871t⟩
theorem c871tll_closed : every (GhostNGram.checkLocal c871M c871S 2) c871tll.values = true := by
  decide +kernel
theorem c871tlr_closed : every (GhostNGram.checkLocal c871M c871S 2) c871tlr.values = true := by
  decide +kernel
theorem c871tl_closed : every (GhostNGram.checkLocal c871M c871S 2) c871tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2256065800089) c871tll c871tlr (by decide +kernel) c871tll_closed c871tlr_closed
theorem c871tr_closed : every (GhostNGram.checkLocal c871M c871S 2) c871tr.values = true := by
  decide +kernel
theorem c871t_closed : every (GhostNGram.checkLocal c871M c871S 2) c871t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2956682656038) c871tl c871tr (by decide +kernel) c871tl_closed c871tr_closed
noncomputable def c871 : VerifiedNonhalting4 := ⟨c871M,
  GhostNGram.check_neverHalts c871M c871S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c871t_closed)⟩
noncomputable def c872M : Machine 4 := unpackMachine4 16220967487
noncomputable def c872tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xcf58002999019a014efa70f8800028100000008a070f88000489ad700015f72b5c00097dc00000000401eb30000100000c0009e5015c00537dc
noncomputable def c872tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xae1e001791815c0137e36ad7004df8d80030a77e36019e014f4b815c00b7e36ae1a0026fc4cf5800030200000114c0ab5c00b7e36
noncomputable def c872tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2991042092017) c872tll c872tlr
noncomputable def c872trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xc29e9afeb87800089700013bf2a6eb8780008a7ad6a04df1c800a8a77c72056a02df1cab5a80b7c72056a04df1c8067800058b
noncomputable def c872trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xad6a9bf2b8eb5a96fcae3002a9bf2b8c15aa6fcae3ae1e000a33c00a96fcae3ad7002f1afc15c013c6bfad7004f1afc15a96fcae3
noncomputable def c872tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 93416310463) c872trl c872trr
noncomputable def c872t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2991310544454) c872tl c872tr
noncomputable def c872S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0x14ee04dc05b8053001200140010000), (unpackWindows 10 3 5 0x2b5c02b8ad6a0ad400ad70f019e67ac0030000), c872t⟩
theorem c872tll_closed : every (GhostNGram.checkLocal c872M c872S 2) c872tll.values = true := by
  decide +kernel
theorem c872tlr_closed : every (GhostNGram.checkLocal c872M c872S 2) c872tlr.values = true := by
  decide +kernel
theorem c872tl_closed : every (GhostNGram.checkLocal c872M c872S 2) c872tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2991042092017) c872tll c872tlr (by decide +kernel) c872tll_closed c872tlr_closed
theorem c872trl_closed : every (GhostNGram.checkLocal c872M c872S 2) c872trl.values = true := by
  decide +kernel
theorem c872trr_closed : every (GhostNGram.checkLocal c872M c872S 2) c872trr.values = true := by
  decide +kernel
theorem c872tr_closed : every (GhostNGram.checkLocal c872M c872S 2) c872tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 93416310463) c872trl c872trr (by decide +kernel) c872trl_closed c872trr_closed
theorem c872t_closed : every (GhostNGram.checkLocal c872M c872S 2) c872t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2991310544454) c872tl c872tr (by decide +kernel) c872tl_closed c872tr_closed
noncomputable def c872 : VerifiedNonhalting4 := ⟨c872M,
  GhostNGram.check_neverHalts c872M c872S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c872t_closed)⟩
noncomputable def c873M : Machine 4 := unpackMachine4 21340967487
noncomputable def c873tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x33d2000a66400353175bc00000008a0400051b0281000d46c1e500004e8d81800000000401e930000100000c0009e50003531b5ac
noncomputable def c873tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x1973a637bc0030a746bf019f3a3530c065ce98ddf33d229d30d8067800048b00000114c080003605302019e014e898067ce98ba7
noncomputable def c873t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 890266190594) c873tl c873tr
noncomputable def c873S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x13a6053a0053a3613a340010000), (unpackWindows 4 3 5 0x19e67a40030000), c873t⟩
theorem c873tl_closed : every (GhostNGram.checkLocal c873M c873S 2) c873tl.values = true := by
  decide +kernel
theorem c873tr_closed : every (GhostNGram.checkLocal c873M c873S 2) c873tr.values = true := by
  decide +kernel
theorem c873t_closed : every (GhostNGram.checkLocal c873M c873S 2) c873t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 890266190594) c873tl c873tr (by decide +kernel) c873tl_closed c873tr_closed
noncomputable def c873 : VerifiedNonhalting4 := ⟨c873M,
  GhostNGram.check_neverHalts c873M c873S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c873t_closed)⟩
noncomputable def c874M : Machine 4 := unpackMachine4 2163367487
noncomputable def c874t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xcc33f30330c33f30fe0030830fe0c0ccf03130ff00031300f00000f0000003c00ff0f002
noncomputable def c874S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 5 3 2 0xfcc3300), c874t⟩
theorem c874t_closed : every (GhostNGram.checkLocal c874M c874S 2) c874t.values = true := by
  decide +kernel
noncomputable def c874 : VerifiedNonhalting4 := ⟨c874M,
  GhostNGram.check_neverHalts c874M c874S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c874t_closed)⟩
noncomputable def c875M : Machine 4 := unpackMachine4 6003367487
noncomputable def c875tlll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 9 0x18f7a15db2400001e84d4860b6100955db246d84025576c90000600008f140000000000800f246000002004091800000800000684d48f14
noncomputable def c875tllr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 8 0x3db60255d790106d87a135e4018b60255d790062d87a135e406d841e8576c9000067a134b3c00018255d2cf0f6d87a135e40
noncomputable def c875tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 200181883984676) c875tlll c875tllr
noncomputable def c875tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 8 0x62d575e858463db84d7a1616106e135e85858409000095190000000021404000084d4850118f2400025464018b84d7a161
noncomputable def c875tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 8 0x6d84000957498018f00255d262d840009574980000002146026106d575e858463c9000006026102400001808000035214602
noncomputable def c875tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 109793689182561) c875tlrl c875tlrr
noncomputable def c875tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 288999916133952) c875tll c875tlr
noncomputable def c875trll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 9 0x18f75e84d6e0063cd7a135b8b61035e84d6e6d840d7a135b863c975e8573600019d7a134b863c935e8573661024d7a15cd9840975e85736
noncomputable def c875trlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 8 0x63de84d252c018b35e858370062dd7a160dcb6100000090b6d841d7a135b98409002557760063c0000242db6100000090b
noncomputable def c875trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 200181813890414) c875trll c875trlr
noncomputable def c875trrl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 8 0x2d841e84d25ed841b75e8585f0062c009561dd841b35e8585f41b600002415d841b0025585f18f6cd7a1617c63db75e8585f
noncomputable def c875trrr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 8 0x41b61575e421c62d855d790873db61575e421cf6d884d790872d840255d25edb6100957497b18b62135e421d06d884d79087
noncomputable def c875trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 481656860526971) c875trrl c875trrr
noncomputable def c875tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 108679852494935) c875trl c875trr
noncomputable def c875t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 26674220334) c875tl c875tr
noncomputable def c875S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 6 0x75e84d7a155d7a135e09574009584d49e84d000080000), (unpackWindows 13 3 6 0x1841b18f6d06d83db6062d86d840b6100063c018b6102463c9000180000), c875t⟩
theorem c875tlll_closed : every (GhostNGram.checkLocal c875M c875S 2) c875tlll.values = true := by
  decide +kernel
theorem c875tllr_closed : every (GhostNGram.checkLocal c875M c875S 2) c875tllr.values = true := by
  decide +kernel
theorem c875tll_closed : every (GhostNGram.checkLocal c875M c875S 2) c875tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 200181883984676) c875tlll c875tllr (by decide +kernel) c875tlll_closed c875tllr_closed
theorem c875tlrl_closed : every (GhostNGram.checkLocal c875M c875S 2) c875tlrl.values = true := by
  decide +kernel
theorem c875tlrr_closed : every (GhostNGram.checkLocal c875M c875S 2) c875tlrr.values = true := by
  decide +kernel
theorem c875tlr_closed : every (GhostNGram.checkLocal c875M c875S 2) c875tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 109793689182561) c875tlrl c875tlrr (by decide +kernel) c875tlrl_closed c875tlrr_closed
theorem c875tl_closed : every (GhostNGram.checkLocal c875M c875S 2) c875tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 288999916133952) c875tll c875tlr (by decide +kernel) c875tll_closed c875tlr_closed
theorem c875trll_closed : every (GhostNGram.checkLocal c875M c875S 2) c875trll.values = true := by
  decide +kernel
theorem c875trlr_closed : every (GhostNGram.checkLocal c875M c875S 2) c875trlr.values = true := by
  decide +kernel
theorem c875trl_closed : every (GhostNGram.checkLocal c875M c875S 2) c875trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 200181813890414) c875trll c875trlr (by decide +kernel) c875trll_closed c875trlr_closed
theorem c875trrl_closed : every (GhostNGram.checkLocal c875M c875S 2) c875trrl.values = true := by
  decide +kernel
theorem c875trrr_closed : every (GhostNGram.checkLocal c875M c875S 2) c875trrr.values = true := by
  decide +kernel
theorem c875trr_closed : every (GhostNGram.checkLocal c875M c875S 2) c875trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 481656860526971) c875trrl c875trrr (by decide +kernel) c875trrl_closed c875trrr_closed
theorem c875tr_closed : every (GhostNGram.checkLocal c875M c875S 2) c875tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 108679852494935) c875trl c875trr (by decide +kernel) c875trl_closed c875trr_closed
theorem c875t_closed : every (GhostNGram.checkLocal c875M c875S 2) c875t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 26674220334) c875tl c875tr (by decide +kernel) c875tl_closed c875tr_closed
noncomputable def c875 : VerifiedNonhalting4 := ⟨c875M,
  GhostNGram.check_neverHalts c875M c875S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c875t_closed)⟩
noncomputable def c876M : Machine 4 := unpackMachine4 8563367487
noncomputable def c876tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf33cfc0f0033c0ccf0303c00003c000000f0f03c
noncomputable def c876tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf0313cff3f3fc000c403fc0c3f0f0fcfc3f033fc
noncomputable def c876tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258876) c876tll c876tlr
noncomputable def c876trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30330c3f8f0fefc3f8f03e3c00bf0020030bf03e
noncomputable def c876trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f0cffc03c30cf3c33ff0f3fc0cc30f33c3ccf00f
noncomputable def c876tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61491) c876trl c876trr
noncomputable def c876t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258097) c876tl c876tr
noncomputable def c876S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0xfcf0c0), c876t⟩
theorem c876tll_closed : every (GhostNGram.checkLocal c876M c876S 2) c876tll.values = true := by
  decide +kernel
theorem c876tlr_closed : every (GhostNGram.checkLocal c876M c876S 2) c876tlr.values = true := by
  decide +kernel
theorem c876tl_closed : every (GhostNGram.checkLocal c876M c876S 2) c876tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258876) c876tll c876tlr (by decide +kernel) c876tll_closed c876tlr_closed
theorem c876trl_closed : every (GhostNGram.checkLocal c876M c876S 2) c876trl.values = true := by
  decide +kernel
theorem c876trr_closed : every (GhostNGram.checkLocal c876M c876S 2) c876trr.values = true := by
  decide +kernel
theorem c876tr_closed : every (GhostNGram.checkLocal c876M c876S 2) c876tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61491) c876trl c876trr (by decide +kernel) c876trl_closed c876trr_closed
theorem c876t_closed : every (GhostNGram.checkLocal c876M c876S 2) c876t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258097) c876tl c876tr (by decide +kernel) c876tl_closed c876tr_closed
noncomputable def c876 : VerifiedNonhalting4 := ⟨c876M,
  GhostNGram.check_neverHalts c876M c876S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c876t_closed)⟩
noncomputable def c877M : Machine 4 := unpackMachine4 11123367487
noncomputable def c877tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0xd814c08cf4800030200000114c0800059b0281000c29ed6f0000000228133d2000a664067dad5ca400016b36060067ced5ca4000d66c1e5000000001007a4c0000400003000279400013b360600035acd5bc
noncomputable def c877tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x196014edbccfcced6b5733f36b5ad5c067dacd4c301976b5acdc067cecd4c333f229dad5c067800048b019f3b59b98067dad66e633d33b5aad80030a766ae000d6b59ab8cf48a76ab633d36b5aad8065ced6b37
noncomputable def c877t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 27783413158) c877tl c877tr
noncomputable def c877S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x5ad69dac29d8029d9b0b59b3b340010000), (unpackWindows 4 3 5 0x19e67a40030000), c877t⟩
theorem c877tl_closed : every (GhostNGram.checkLocal c877M c877S 2) c877tl.values = true := by
  decide +kernel
theorem c877tr_closed : every (GhostNGram.checkLocal c877M c877S 2) c877tr.values = true := by
  decide +kernel
theorem c877t_closed : every (GhostNGram.checkLocal c877M c877S 2) c877t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 27783413158) c877tl c877tr (by decide +kernel) c877tl_closed c877tr_closed
noncomputable def c877 : VerifiedNonhalting4 := ⟨c877M,
  GhostNGram.check_neverHalts c877M c877S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c877t_closed)⟩
noncomputable def c878M : Machine 4 := unpackMachine4 12403367487
noncomputable def c878tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x30a3b5bc019fc8d729013f0a36e3004fdc8db8c0003000279400000000401e9300001000001c8ec4000034762794
noncomputable def c878tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xcf48000302002628f23e4009f23c8f900271b723e4000476228104fd1e4796013f5b91e5800000008a04cf48002899
noncomputable def c878tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 85631245912) c878tll c878tlr
noncomputable def c878trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xcf4db91aee00011e477380005b91dce33d31e46bb80098a36f320001b114c080678051da600271b33cc8009f236f32
noncomputable def c878trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x658051b6f33f31e46d5ccfcdb91b57019fc8d999c0030a3662f019fc8ed22c000598c99b00011b3266c00346cc63f
noncomputable def c878tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 27783070859) c878trl c878trr
noncomputable def c878t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 283394) c878tl c878tr
noncomputable def c878S : GhostNGram.Certificate 4 := ⟨(unpackWindows 13 3 5 0x46dce47828f391df236146d6e463c880518d991d880010000), (unpackWindows 5 3 5 0x13019e67a40030000), c878t⟩
theorem c878tll_closed : every (GhostNGram.checkLocal c878M c878S 2) c878tll.values = true := by
  decide +kernel
theorem c878tlr_closed : every (GhostNGram.checkLocal c878M c878S 2) c878tlr.values = true := by
  decide +kernel
theorem c878tl_closed : every (GhostNGram.checkLocal c878M c878S 2) c878tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 85631245912) c878tll c878tlr (by decide +kernel) c878tll_closed c878tlr_closed
theorem c878trl_closed : every (GhostNGram.checkLocal c878M c878S 2) c878trl.values = true := by
  decide +kernel
theorem c878trr_closed : every (GhostNGram.checkLocal c878M c878S 2) c878trr.values = true := by
  decide +kernel
theorem c878tr_closed : every (GhostNGram.checkLocal c878M c878S 2) c878tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 27783070859) c878trl c878trr (by decide +kernel) c878trl_closed c878trr_closed
theorem c878t_closed : every (GhostNGram.checkLocal c878M c878S 2) c878t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 283394) c878tl c878tr (by decide +kernel) c878tl_closed c878tr_closed
noncomputable def c878 : VerifiedNonhalting4 := ⟨c878M,
  GhostNGram.check_neverHalts c878M c878S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c878t_closed)⟩
noncomputable def c879M : Machine 4 := unpackMachine4 14963367487
noncomputable def c879tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x313c0c433fc3cff3f3fc3c0f3f03c00003c000000f003fc
noncomputable def c879tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf0fffc3fc3033fc0cc30ff0c3f8f0fe3c00bf0020030bf0fe
noncomputable def c879t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258097) c879tl c879tr
noncomputable def c879S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0xfcf0c0), c879t⟩
theorem c879tl_closed : every (GhostNGram.checkLocal c879M c879S 2) c879tl.values = true := by
  decide +kernel
theorem c879tr_closed : every (GhostNGram.checkLocal c879M c879S 2) c879tr.values = true := by
  decide +kernel
theorem c879t_closed : every (GhostNGram.checkLocal c879M c879S 2) c879t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258097) c879tl c879tr (by decide +kernel) c879tl_closed c879tr_closed
noncomputable def c879 : VerifiedNonhalting4 := ⟨c879M,
  GhostNGram.check_neverHalts c879M c879S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c879t_closed)⟩
noncomputable def c880M : Machine 4 := unpackMachine4 17523367487
noncomputable def c880tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf031fc0c7f3fc0cff0f3fc000c4f0fcfc3f0003c00003c0000c3f003fc
noncomputable def c880tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf0fffc3fff03f0c0ccf03f0c3fc30fe3c3f8f03efc00800c2fc0fbf0fe
noncomputable def c880t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61442) c880tl c880tr
noncomputable def c880S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0xfcf0c0), c880t⟩
theorem c880tl_closed : every (GhostNGram.checkLocal c880M c880S 2) c880tl.values = true := by
  decide +kernel
theorem c880tr_closed : every (GhostNGram.checkLocal c880M c880S 2) c880tr.values = true := by
  decide +kernel
theorem c880t_closed : every (GhostNGram.checkLocal c880M c880S 2) c880t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61442) c880tl c880tr (by decide +kernel) c880tl_closed c880tr_closed
noncomputable def c880 : VerifiedNonhalting4 := ⟨c880M,
  GhostNGram.check_neverHalts c880M c880S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c880t_closed)⟩
noncomputable def c881M : Machine 4 := unpackMachine4 18803367487
noncomputable def c881tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f0313c00bf3fc000c4f03100ff033fc00003c000000f0f3fc
noncomputable def c881tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf0fffc3fcf03ffc0fc30fffc3f830330030830fe3c3fbf033
noncomputable def c881t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258050) c881tl c881tr
noncomputable def c881S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0xfcf0c0), c881t⟩
theorem c881tl_closed : every (GhostNGram.checkLocal c881M c881S 2) c881tl.values = true := by
  decide +kernel
theorem c881tr_closed : every (GhostNGram.checkLocal c881M c881S 2) c881tr.values = true := by
  decide +kernel
theorem c881t_closed : every (GhostNGram.checkLocal c881M c881S 2) c881t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258050) c881tl c881tr (by decide +kernel) c881tl_closed c881tr_closed
noncomputable def c881 : VerifiedNonhalting4 := ⟨c881M,
  GhostNGram.check_neverHalts c881M c881S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c881t_closed)⟩
noncomputable def c882M : Machine 4 := unpackMachine4 21363367487
noncomputable def c882t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30330c3fcf0020030830fe00ff0003100003c000000f0f031
noncomputable def c882S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0xf0c0), c882t⟩
theorem c882t_closed : every (GhostNGram.checkLocal c882M c882S 2) c882t.values = true := by
  decide +kernel
noncomputable def c882 : VerifiedNonhalting4 := ⟨c882M,
  GhostNGram.check_neverHalts c882M c882S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c882t_closed)⟩
noncomputable def c883M : Machine 4 := unpackMachine4 23923367487
noncomputable def c883tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xc3f800c2033080f31000c4f0313c0080ffc00ff033fc000f00000f00000fc003cf03ffc
noncomputable def c883tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xffff3cffc3fff3c3fc3ff30c3fc33ff0c0cc3ffe3fff8f3fe00ff833fe03ff833f3
noncomputable def c883t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61694) c883tl c883tr
noncomputable def c883S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x3f3c3f00), (unpackWindows 3 3 2 0xf0c0), c883t⟩
theorem c883tl_closed : every (GhostNGram.checkLocal c883M c883S 2) c883tl.values = true := by
  decide +kernel
theorem c883tr_closed : every (GhostNGram.checkLocal c883M c883S 2) c883tr.values = true := by
  decide +kernel
theorem c883t_closed : every (GhostNGram.checkLocal c883M c883S 2) c883t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61694) c883tl c883tr (by decide +kernel) c883tl_closed c883tr_closed
noncomputable def c883 : VerifiedNonhalting4 := ⟨c883M,
  GhostNGram.check_neverHalts c883M c883S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c883t_closed)⟩
noncomputable def c884M : Machine 4 := unpackMachine4 25203367487
noncomputable def c884tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc2000c4f0313c00803fc00003c000000f00ffc
noncomputable def c884tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3fff00ffc33ff03ffc0ff30cff83ffe0c0cc30ff
noncomputable def c884t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12542) c884tl c884tr
noncomputable def c884S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c884t⟩
theorem c884tl_closed : every (GhostNGram.checkLocal c884M c884S 2) c884tl.values = true := by
  decide +kernel
theorem c884tr_closed : every (GhostNGram.checkLocal c884M c884S 2) c884tr.values = true := by
  decide +kernel
theorem c884t_closed : every (GhostNGram.checkLocal c884M c884S 2) c884t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12542) c884tl c884tr (by decide +kernel) c884tl_closed c884tr_closed
noncomputable def c884 : VerifiedNonhalting4 := ⟨c884M,
  GhostNGram.check_neverHalts c884M c884S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c884t_closed)⟩
noncomputable def c885M : Machine 4 := unpackMachine4 886583487
noncomputable def c885t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc3f8303300f34f00200308f03100034003c00003c000000c400cd
noncomputable def c885S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0xf0c0), c885t⟩
theorem c885t_closed : every (GhostNGram.checkLocal c885M c885S 2) c885t.values = true := by
  decide +kernel
noncomputable def c885 : VerifiedNonhalting4 := ⟨c885M,
  GhostNGram.check_neverHalts c885M c885S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c885t_closed)⟩
noncomputable def c886M : Machine 4 := unpackMachine4 886663487
noncomputable def c886tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c3f4f03dfc0f430fd000c4f03100003c000000f3f031
noncomputable def c886tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc0cc30fe3c3fbf0fefcff4f00200ff433fd3cff400c2
noncomputable def c886t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258301) c886tl c886tr
noncomputable def c886S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0xfcf0c0), c886t⟩
theorem c886tl_closed : every (GhostNGram.checkLocal c886M c886S 2) c886tl.values = true := by
  decide +kernel
theorem c886tr_closed : every (GhostNGram.checkLocal c886M c886S 2) c886tr.values = true := by
  decide +kernel
theorem c886t_closed : every (GhostNGram.checkLocal c886M c886S 2) c886t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258301) c886tl c886tr (by decide +kernel) c886tl_closed c886tr_closed
noncomputable def c886 : VerifiedNonhalting4 := ⟨c886M,
  GhostNGram.check_neverHalts c886M c886S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c886t_closed)⟩
noncomputable def c887M : Machine 4 := unpackMachine4 886671487
noncomputable def c887t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc0ccf0020030830fe000c4f03100003c000000f003fd
noncomputable def c887S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0xf0c0), c887t⟩
theorem c887t_closed : every (GhostNGram.checkLocal c887M c887S 2) c887t.values = true := by
  decide +kernel
noncomputable def c887 : VerifiedNonhalting4 := ⟨c887M,
  GhostNGram.check_neverHalts c887M c887S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c887t_closed)⟩
noncomputable def c888M : Machine 4 := unpackMachine4 886719487
noncomputable def c888t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc0cc0ff30cff800c20c3f83ffe03ff4f03100ff4003c00003c000000c4f002
noncomputable def c888S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c888t⟩
theorem c888t_closed : every (GhostNGram.checkLocal c888M c888S 2) c888t.values = true := by
  decide +kernel
noncomputable def c888 : VerifiedNonhalting4 := ⟨c888M,
  GhostNGram.check_neverHalts c888M c888S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c888t_closed)⟩
noncomputable def c889M : Machine 4 := unpackMachine4 14969767487
noncomputable def c889tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x865799ac84eb95e66b00085d799ac84eb75e66b2b3add799ac002027de6b213a89f79ac00000000401a930000100000c0009a52b3a89f79ac
noncomputable def c889tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x19a013ee9aad4800030200000114c080003eeb81a33520009e66ad4800279984ea0009af2b3a80026bc00000008a04cd48000302
noncomputable def c889tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2970747378092) c889tll c889tlr
noncomputable def c889trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2b3ae5795ce0426fbaf35ab3add795ce002195e573a13ae5795ce0000bcae1080085d795ce000c27dd6da13a89f75b6acea27dd6da13add795ce
noncomputable def c889trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x9d66bcaeb9c109beebae79d66fbaeb9c109af2bae79d5a000122c109804fadf0426bcaf35a759af2bcd6019a000122e759804fadf
noncomputable def c889tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2704150543574) c889trl c889trr
noncomputable def c889t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2703279586214) c889tl c889tr
noncomputable def c889S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0xcaf375e44fb804f5e56fbac0010000), (unpackWindows 11 3 5 0x159d613aceb30426004275680cdab5266a40030000), c889t⟩
theorem c889tll_closed : every (GhostNGram.checkLocal c889M c889S 2) c889tll.values = true := by
  decide +kernel
theorem c889tlr_closed : every (GhostNGram.checkLocal c889M c889S 2) c889tlr.values = true := by
  decide +kernel
theorem c889tl_closed : every (GhostNGram.checkLocal c889M c889S 2) c889tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2970747378092) c889tll c889tlr (by decide +kernel) c889tll_closed c889tlr_closed
theorem c889trl_closed : every (GhostNGram.checkLocal c889M c889S 2) c889trl.values = true := by
  decide +kernel
theorem c889trr_closed : every (GhostNGram.checkLocal c889M c889S 2) c889trr.values = true := by
  decide +kernel
theorem c889tr_closed : every (GhostNGram.checkLocal c889M c889S 2) c889tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2704150543574) c889trl c889trr (by decide +kernel) c889trl_closed c889trr_closed
theorem c889t_closed : every (GhostNGram.checkLocal c889M c889S 2) c889t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2703279586214) c889tl c889tr (by decide +kernel) c889tl_closed c889tr_closed
noncomputable def c889 : VerifiedNonhalting4 := ⟨c889M,
  GhostNGram.check_neverHalts c889M c889S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c889t_closed)⟩
noncomputable def c890M : Machine 4 := unpackMachine4 21372967487
noncomputable def c890tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf0020030800313c0c40f31000f00f3c00003c00003f000ffc
noncomputable def c890tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfffc3ff300ffc33ff3fff830330c3f8f0fe3cff833f3
noncomputable def c890t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3266) c890tl c890tr
noncomputable def c890S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x3f3c3f00), (unpackWindows 3 3 2 0xf0c0), c890t⟩
theorem c890tl_closed : every (GhostNGram.checkLocal c890M c890S 2) c890tl.values = true := by
  decide +kernel
theorem c890tr_closed : every (GhostNGram.checkLocal c890M c890S 2) c890tr.values = true := by
  decide +kernel
theorem c890t_closed : every (GhostNGram.checkLocal c890M c890S 2) c890t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3266) c890tl c890tr (by decide +kernel) c890tl_closed c890tr_closed
noncomputable def c890 : VerifiedNonhalting4 := ⟨c890M,
  GhostNGram.check_neverHalts c890M c890S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c890t_closed)⟩
noncomputable def c891M : Machine 4 := unpackMachine4 2323367487
noncomputable def c891tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x33f00031000f00c3c003f0c30030300cc0000000c00000c00ccc0
noncomputable def c891tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf03c330f0f0cc33330c03c00ce033383331030c43c31003083033
noncomputable def c891t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12337) c891tl c891tr
noncomputable def c891S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 2 3 2 0xc0), c891t⟩
theorem c891tl_closed : every (GhostNGram.checkLocal c891M c891S 2) c891tl.values = true := by
  decide +kernel
theorem c891tr_closed : every (GhostNGram.checkLocal c891M c891S 2) c891tr.values = true := by
  decide +kernel
theorem c891t_closed : every (GhostNGram.checkLocal c891M c891S 2) c891t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12337) c891tl c891tr (by decide +kernel) c891tl_closed c891tr_closed
noncomputable def c891 : VerifiedNonhalting4 := ⟨c891M,
  GhostNGram.check_neverHalts c891M c891S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c891t_closed)⟩
noncomputable def c892M : Machine 4 := unpackMachine4 2326567487
noncomputable def c892tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc70310ff00fcc3f33fc0cf003cc0f33000003000c30333c
noncomputable def c892tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3c3cccf33ccc333cccc0f033b0c23308f310cc7331030b0ce
noncomputable def c892t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3121) c892tl c892tr
noncomputable def c892S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c892t⟩
theorem c892tl_closed : every (GhostNGram.checkLocal c892M c892S 1) c892tl.values = true := by
  decide +kernel
theorem c892tr_closed : every (GhostNGram.checkLocal c892M c892S 1) c892tr.values = true := by
  decide +kernel
theorem c892t_closed : every (GhostNGram.checkLocal c892M c892S 1) c892t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3121) c892tl c892tr (by decide +kernel) c892tl_closed c892tr_closed
noncomputable def c892 : VerifiedNonhalting4 := ⟨c892M,
  GhostNGram.check_neverHalts c892M c892S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c892t_closed)⟩
noncomputable def c893M : Machine 4 := unpackMachine4 2332967487
noncomputable def c893tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xfc303f0c03c00cf0c33c03300ccc000000c00030300003c
noncomputable def c893tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x30803310ccc73331000c43031333f003fc30ff33031
noncomputable def c893tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3324) c893tll c893tlr
noncomputable def c893trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc3cc03330cccf333333338303300338c0ce0333b3033
noncomputable def c893trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcf33c30cfcc33c3ccfcc03c330f0f3cf3cf30c03f330f
noncomputable def c893tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209139) c893trl c893trr
noncomputable def c893t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3266) c893tl c893tr
noncomputable def c893S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c893t⟩
theorem c893tll_closed : every (GhostNGram.checkLocal c893M c893S 2) c893tll.values = true := by
  decide +kernel
theorem c893tlr_closed : every (GhostNGram.checkLocal c893M c893S 2) c893tlr.values = true := by
  decide +kernel
theorem c893tl_closed : every (GhostNGram.checkLocal c893M c893S 2) c893tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3324) c893tll c893tlr (by decide +kernel) c893tll_closed c893tlr_closed
theorem c893trl_closed : every (GhostNGram.checkLocal c893M c893S 2) c893trl.values = true := by
  decide +kernel
theorem c893trr_closed : every (GhostNGram.checkLocal c893M c893S 2) c893trr.values = true := by
  decide +kernel
theorem c893tr_closed : every (GhostNGram.checkLocal c893M c893S 2) c893tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209139) c893trl c893trr (by decide +kernel) c893trl_closed c893trr_closed
theorem c893t_closed : every (GhostNGram.checkLocal c893M c893S 2) c893t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3266) c893tl c893tr (by decide +kernel) c893tl_closed c893tr_closed
noncomputable def c893 : VerifiedNonhalting4 := ⟨c893M,
  GhostNGram.check_neverHalts c893M c893S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c893t_closed)⟩
noncomputable def c894M : Machine 4 := unpackMachine4 2358567487
noncomputable def c894tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcfc4ff130c4031c0c43f10ff00fcc3f003c0003000c0f33fc
noncomputable def c894tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccf3f3cc330ffb3fe303cfc203f83c2c308cc2cf0b0fe
noncomputable def c894t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c894tl c894tr
noncomputable def c894S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c894t⟩
theorem c894tl_closed : every (GhostNGram.checkLocal c894M c894S 1) c894tl.values = true := by
  decide +kernel
theorem c894tr_closed : every (GhostNGram.checkLocal c894M c894S 1) c894tr.values = true := by
  decide +kernel
theorem c894t_closed : every (GhostNGram.checkLocal c894M c894S 1) c894t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c894tl c894tr (by decide +kernel) c894tl_closed c894tr_closed
noncomputable def c894 : VerifiedNonhalting4 := ⟨c894M,
  GhostNGram.check_neverHalts c894M c894S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c894t_closed)⟩
noncomputable def c895M : Machine 4 := unpackMachine4 2364967487
noncomputable def c895tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x30b303103cc4003103ff0cffc0c0c4c0fc03cf000fc000f00000300000fc0300f0c3fc
noncomputable def c895tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x33fcfccf3c3fcfcc33c300fcc03c33cfccfcc03f30cfcc3033003f8c0fecc0cc3ff3
noncomputable def c895t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3266) c895tl c895tr
noncomputable def c895S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x3f3c3f00), (unpackWindows 4 3 2 0xcc3300), c895t⟩
theorem c895tl_closed : every (GhostNGram.checkLocal c895M c895S 2) c895tl.values = true := by
  decide +kernel
theorem c895tr_closed : every (GhostNGram.checkLocal c895M c895S 2) c895tr.values = true := by
  decide +kernel
theorem c895t_closed : every (GhostNGram.checkLocal c895M c895S 2) c895t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3266) c895tl c895tr (by decide +kernel) c895tl_closed c895tr_closed
noncomputable def c895 : VerifiedNonhalting4 := ⟨c895M,
  GhostNGram.check_neverHalts c895M c895S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c895t_closed)⟩
noncomputable def c896M : Machine 4 := unpackMachine4 4864167487
noncomputable def c896t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc33303f0c2c0080c2330b0fc00c703c000003c03f3031
noncomputable def c896S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c896t⟩
theorem c896t_closed : every (GhostNGram.checkLocal c896M c896S 1) c896t.values = true := by
  decide +kernel
noncomputable def c896 : VerifiedNonhalting4 := ⟨c896M,
  GhostNGram.check_neverHalts c896M c896S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c896t_closed)⟩
noncomputable def c897M : Machine 4 := unpackMachine4 6144183487
noncomputable def c897t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30ccc0f03083c2c0cc03103c403c0000cc003f030d
noncomputable def c897S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c897t⟩
theorem c897t_closed : every (GhostNGram.checkLocal c897M c897S 1) c897t.values = true := by
  decide +kernel
noncomputable def c897 : VerifiedNonhalting4 := ⟨c897M,
  GhostNGram.check_neverHalts c897M c897S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c897t_closed)⟩
noncomputable def c898M : Machine 4 := unpackMachine4 6144191487
noncomputable def c898t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303c0c2c0ccc3303f00310000cc000f030d
noncomputable def c898S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c898t⟩
theorem c898t_closed : every (GhostNGram.checkLocal c898M c898S 1) c898t.values = true := by
  decide +kernel
noncomputable def c898 : VerifiedNonhalting4 := ⟨c898M,
  GhostNGram.check_neverHalts c898M c898S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c898t_closed)⟩
noncomputable def c899M : Machine 4 := unpackMachine4 6144215487
noncomputable def c899tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xc03303c3400c2000c400fc033f0030d000f033c00ff0030c0000000c000f3000c3c
noncomputable def c899tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcc3c3f0f0c03cc3f333fcc3c0f303cccf330fcccc333330cc3c330ccccccf3
noncomputable def c899t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12339) c899tl c899tr
noncomputable def c899S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c899t⟩
theorem c899tl_closed : every (GhostNGram.checkLocal c899M c899S 2) c899tl.values = true := by
  decide +kernel
theorem c899tr_closed : every (GhostNGram.checkLocal c899M c899S 2) c899tr.values = true := by
  decide +kernel
theorem c899t_closed : every (GhostNGram.checkLocal c899M c899S 2) c899t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12339) c899tl c899tr (by decide +kernel) c899tl_closed c899tr_closed
noncomputable def c899 : VerifiedNonhalting4 := ⟨c899M,
  GhostNGram.check_neverHalts c899M c899S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c899t_closed)⟩
noncomputable def c900M : Machine 4 := unpackMachine4 6144223487
noncomputable def c900tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xc03303c3400c2030c40cfc000c4030d030f03fc0000f03cc00000030c00cf0000fc
noncomputable def c900tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcc3c3f0f0c03cc3f333fcc3c0f303cccf330fcccc333330cc3c330ccccccf3
noncomputable def c900t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12339) c900tl c900tr
noncomputable def c900S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c900t⟩
theorem c900tl_closed : every (GhostNGram.checkLocal c900M c900S 2) c900tl.values = true := by
  decide +kernel
theorem c900tr_closed : every (GhostNGram.checkLocal c900M c900S 2) c900tr.values = true := by
  decide +kernel
theorem c900t_closed : every (GhostNGram.checkLocal c900M c900S 2) c900t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12339) c900tl c900tr (by decide +kernel) c900tl_closed c900tr_closed
noncomputable def c900 : VerifiedNonhalting4 := ⟨c900M,
  GhostNGram.check_neverHalts c900M c900S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c900t_closed)⟩
noncomputable def c901M : Machine 4 := unpackMachine4 6144231487
noncomputable def c901tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3008030d03c340031003f00cfc030c4003c0cf003fc00c300000000c000f000f3000c3c
noncomputable def c901tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfc3c3c0f0cc3ccff3333ccc3f30c03c3f330cccccf330f0ccc0330c0cccc3330cccc0f3
noncomputable def c901t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 194) c901tl c901tr
noncomputable def c901S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c901t⟩
theorem c901tl_closed : every (GhostNGram.checkLocal c901M c901S 2) c901tl.values = true := by
  decide +kernel
theorem c901tr_closed : every (GhostNGram.checkLocal c901M c901S 2) c901tr.values = true := by
  decide +kernel
theorem c901t_closed : every (GhostNGram.checkLocal c901M c901S 2) c901t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 194) c901tl c901tr (by decide +kernel) c901tl_closed c901tr_closed
noncomputable def c901 : VerifiedNonhalting4 := ⟨c901M,
  GhostNGram.check_neverHalts c901M c901S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c901t_closed)⟩
noncomputable def c902M : Machine 4 := unpackMachine4 6144255487
noncomputable def c902t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303c0c2c0ccc3303f00310000cc000f033d
noncomputable def c902S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c902t⟩
theorem c902t_closed : every (GhostNGram.checkLocal c902M c902S 1) c902t.values = true := by
  decide +kernel
noncomputable def c902 : VerifiedNonhalting4 := ⟨c902M,
  GhostNGram.check_neverHalts c902M c902S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c902t_closed)⟩
noncomputable def c903M : Machine 4 := unpackMachine4 6144271487
noncomputable def c903t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x303f03330cf0c2ccf40c2330b031c3f0031c0f0000330003c03f033d
noncomputable def c903S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c903t⟩
theorem c903t_closed : every (GhostNGram.checkLocal c903M c903S 1) c903t.values = true := by
  decide +kernel
noncomputable def c903 : VerifiedNonhalting4 := ⟨c903M,
  GhostNGram.check_neverHalts c903M c903S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c903t_closed)⟩
noncomputable def c904M : Machine 4 := unpackMachine4 6144303487
noncomputable def c904tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33d03cf40cfc000c40cf10ff00003c0000030c00cf0000fc
noncomputable def c904tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc3ccff30c03c330f303ccccf300f08c0330c0ccc3f3
noncomputable def c904t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 194) c904tl c904tr
noncomputable def c904S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 2 3 2 0xc0), c904t⟩
theorem c904tl_closed : every (GhostNGram.checkLocal c904M c904S 2) c904tl.values = true := by
  decide +kernel
theorem c904tr_closed : every (GhostNGram.checkLocal c904M c904S 2) c904tr.values = true := by
  decide +kernel
theorem c904t_closed : every (GhostNGram.checkLocal c904M c904S 2) c904t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 194) c904tl c904tr (by decide +kernel) c904tl_closed c904tr_closed
noncomputable def c904 : VerifiedNonhalting4 := ⟨c904M,
  GhostNGram.check_neverHalts c904M c904S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c904t_closed)⟩
noncomputable def c905M : Machine 4 := unpackMachine4 15104191487
noncomputable def c905t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc3f3308c330308c0dc00b0c200c40fcc3f003c0003c00c0f3031
noncomputable def c905S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c905t⟩
theorem c905t_closed : every (GhostNGram.checkLocal c905M c905S 1) c905t.values = true := by
  decide +kernel
noncomputable def c905 : VerifiedNonhalting4 := ⟨c905M,
  GhostNGram.check_neverHalts c905M c905S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c905t_closed)⟩
noncomputable def c906M : Machine 4 := unpackMachine4 15104199487
noncomputable def c906tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcf3f3cff0003cf0f3cc00f03f000003c003300fc0
noncomputable def c906tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30d3c343313037c0d3ff3ffc33f3cfc0ff0031
noncomputable def c906tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 252) c906tll c906tlr
noncomputable def c906trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf3f3cff3303cf0f3f0cf333030b03330ccf33
noncomputable def c906trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffff3f33ffcff30ffc3fcfccff3ffccf3f
noncomputable def c906tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1011) c906trl c906trr
noncomputable def c906t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16141) c906tl c906tr
noncomputable def c906S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c906t⟩
theorem c906tll_closed : every (GhostNGram.checkLocal c906M c906S 1) c906tll.values = true := by
  decide +kernel
theorem c906tlr_closed : every (GhostNGram.checkLocal c906M c906S 1) c906tlr.values = true := by
  decide +kernel
theorem c906tl_closed : every (GhostNGram.checkLocal c906M c906S 1) c906tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 252) c906tll c906tlr (by decide +kernel) c906tll_closed c906tlr_closed
theorem c906trl_closed : every (GhostNGram.checkLocal c906M c906S 1) c906trl.values = true := by
  decide +kernel
theorem c906trr_closed : every (GhostNGram.checkLocal c906M c906S 1) c906trr.values = true := by
  decide +kernel
theorem c906tr_closed : every (GhostNGram.checkLocal c906M c906S 1) c906tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1011) c906trl c906trr (by decide +kernel) c906trl_closed c906trr_closed
theorem c906t_closed : every (GhostNGram.checkLocal c906M c906S 1) c906t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16141) c906tl c906tr (by decide +kernel) c906tl_closed c906tr_closed
noncomputable def c906 : VerifiedNonhalting4 := ⟨c906M,
  GhostNGram.check_neverHalts c906M c906S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c906t_closed)⟩
noncomputable def c907M : Machine 4 := unpackMachine4 15104215487
noncomputable def c907t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3f30340c230cc0fc0003c0000f0031
noncomputable def c907S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c907t⟩
theorem c907t_closed : every (GhostNGram.checkLocal c907M c907S 1) c907t.values = true := by
  decide +kernel
noncomputable def c907 : VerifiedNonhalting4 := ⟨c907M,
  GhostNGram.check_neverHalts c907M c907S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c907t_closed)⟩
noncomputable def c908M : Machine 4 := unpackMachine4 15104223487
noncomputable def c908t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30fcc0d0308c3303f00310003c0000f000d
noncomputable def c908S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c908t⟩
theorem c908t_closed : every (GhostNGram.checkLocal c908M c908S 1) c908t.values = true := by
  decide +kernel
noncomputable def c908 : VerifiedNonhalting4 := ⟨c908M,
  GhostNGram.check_neverHalts c908M c908S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c908t_closed)⟩
noncomputable def c909M : Machine 4 := unpackMachine4 15104239487
noncomputable def c909tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3c0303cc000f0f000000c00f003f00
noncomputable def c909tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3313ff3ffc00c7cfcfcf00fc33f03fc
noncomputable def c909tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 828) c909tll c909tlr
noncomputable def c909trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3300ccc33f0cff0d3037c0d3c340c2
noncomputable def c909trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cff3cfff3f33fcc3f33cfcf300ffc3f
noncomputable def c909tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16179) c909trl c909trr
noncomputable def c909t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13) c909tl c909tr
noncomputable def c909S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c909t⟩
theorem c909tll_closed : every (GhostNGram.checkLocal c909M c909S 1) c909tll.values = true := by
  decide +kernel
theorem c909tlr_closed : every (GhostNGram.checkLocal c909M c909S 1) c909tlr.values = true := by
  decide +kernel
theorem c909tl_closed : every (GhostNGram.checkLocal c909M c909S 1) c909tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 828) c909tll c909tlr (by decide +kernel) c909tll_closed c909tlr_closed
theorem c909trl_closed : every (GhostNGram.checkLocal c909M c909S 1) c909trl.values = true := by
  decide +kernel
theorem c909trr_closed : every (GhostNGram.checkLocal c909M c909S 1) c909trr.values = true := by
  decide +kernel
theorem c909tr_closed : every (GhostNGram.checkLocal c909M c909S 1) c909tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16179) c909trl c909trr (by decide +kernel) c909trl_closed c909trr_closed
theorem c909t_closed : every (GhostNGram.checkLocal c909M c909S 1) c909t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13) c909tl c909tr (by decide +kernel) c909tl_closed c909tr_closed
noncomputable def c909 : VerifiedNonhalting4 := ⟨c909M,
  GhostNGram.check_neverHalts c909M c909S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c909t_closed)⟩
noncomputable def c910M : Machine 4 := unpackMachine4 15104295487
noncomputable def c910t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3f30f40c230cc0fc0003c0000f0031
noncomputable def c910S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c910t⟩
theorem c910t_closed : every (GhostNGram.checkLocal c910M c910S 1) c910t.values = true := by
  decide +kernel
noncomputable def c910 : VerifiedNonhalting4 := ⟨c910M,
  GhostNGram.check_neverHalts c910M c910S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c910t_closed)⟩
noncomputable def c911M : Machine 4 := unpackMachine4 15104303487
noncomputable def c911tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0f40fd0fc7ffc00c4c3df3f00fc33f003c0003c00f0f03fc
noncomputable def c911tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ffffff33fcc3ff0ffcff30cc0c20f08ffdf3f43fdfff7c33
noncomputable def c911t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c911tl c911tr
noncomputable def c911S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c911t⟩
theorem c911tl_closed : every (GhostNGram.checkLocal c911M c911S 1) c911tl.values = true := by
  decide +kernel
theorem c911tr_closed : every (GhostNGram.checkLocal c911M c911S 1) c911tr.values = true := by
  decide +kernel
theorem c911t_closed : every (GhostNGram.checkLocal c911M c911S 1) c911t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c911tl c911tr (by decide +kernel) c911tl_closed c911tr_closed
noncomputable def c911 : VerifiedNonhalting4 := ⟨c911M,
  GhostNGram.check_neverHalts c911M c911S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c911t_closed)⟩
noncomputable def c912M : Machine 4 := unpackMachine4 15104319487
noncomputable def c912tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3103f0cfcf3f0c3c0003c0000f3c3c
noncomputable def c912tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfff0fc0ff33ffc33f0f40c230ccc3f
noncomputable def c912t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c912tl c912tr
noncomputable def c912S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c912t⟩
theorem c912tl_closed : every (GhostNGram.checkLocal c912M c912S 1) c912tl.values = true := by
  decide +kernel
theorem c912tr_closed : every (GhostNGram.checkLocal c912M c912S 1) c912tr.values = true := by
  decide +kernel
theorem c912t_closed : every (GhostNGram.checkLocal c912M c912S 1) c912t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c912tl c912tr (by decide +kernel) c912tl_closed c912tr_closed
noncomputable def c912 : VerifiedNonhalting4 := ⟨c912M,
  GhostNGram.check_neverHalts c912M c912S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c912t_closed)⟩
noncomputable def c913M : Machine 4 := unpackMachine4 16409767487
noncomputable def c913tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3cfc4f0f13f3c4f331030c4fc313fcc40031003f00cfc000f0000000c000f00030f0f031
noncomputable def c913tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfcfc3c3f0ccfc3f330f0cc33330c0fc3fce0f33833ce03c380c0200308030e0c3383033
noncomputable def c913t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65521) c913tl c913tr
noncomputable def c913S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c913t⟩
theorem c913tl_closed : every (GhostNGram.checkLocal c913M c913S 2) c913tl.values = true := by
  decide +kernel
theorem c913tr_closed : every (GhostNGram.checkLocal c913M c913S 2) c913tr.values = true := by
  decide +kernel
theorem c913t_closed : every (GhostNGram.checkLocal c913M c913S 2) c913t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65521) c913tl c913tr (by decide +kernel) c913tl_closed c913tr_closed
noncomputable def c913 : VerifiedNonhalting4 := ⟨c913M,
  GhostNGram.check_neverHalts c913M c913S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c913t_closed)⟩
noncomputable def c914M : Machine 4 := unpackMachine4 17683367487
noncomputable def c914tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfccf0033c0ccf0f33c0c0f0f03c00003c000000f3f03c
noncomputable def c914tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf0313cff3f3fc000c403fc0c3f0f0fcfc3f033fc
noncomputable def c914tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 252) c914tll c914tlr
noncomputable def c914trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c0ccf0cefc33830333c03bf00e3c00bf0020030830ce
noncomputable def c914trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f0fffc0fc30ff3c3fc303f0c3ccf0f3fc3ccf03f
noncomputable def c914tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258099) c914trl c914trr
noncomputable def c914t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258097) c914tl c914tr
noncomputable def c914S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0xfcf0c0), c914t⟩
theorem c914tll_closed : every (GhostNGram.checkLocal c914M c914S 2) c914tll.values = true := by
  decide +kernel
theorem c914tlr_closed : every (GhostNGram.checkLocal c914M c914S 2) c914tlr.values = true := by
  decide +kernel
theorem c914tl_closed : every (GhostNGram.checkLocal c914M c914S 2) c914tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 252) c914tll c914tlr (by decide +kernel) c914tll_closed c914tlr_closed
theorem c914trl_closed : every (GhostNGram.checkLocal c914M c914S 2) c914trl.values = true := by
  decide +kernel
theorem c914trr_closed : every (GhostNGram.checkLocal c914M c914S 2) c914trr.values = true := by
  decide +kernel
theorem c914tr_closed : every (GhostNGram.checkLocal c914M c914S 2) c914tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258099) c914trl c914trr (by decide +kernel) c914trl_closed c914trr_closed
theorem c914t_closed : every (GhostNGram.checkLocal c914M c914S 2) c914t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258097) c914tl c914tr (by decide +kernel) c914tl_closed c914tr_closed
noncomputable def c914 : VerifiedNonhalting4 := ⟨c914M,
  GhostNGram.check_neverHalts c914M c914S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c914t_closed)⟩
noncomputable def c915M : Machine 4 := unpackMachine4 17692967487
noncomputable def c915tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x30800313c0c4f002300f000fc00003c000000f0c0fc
noncomputable def c915tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc33f0c0ff303f00cfc3033cc30830cecc33b3033
noncomputable def c915t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12482) c915tl c915tr
noncomputable def c915S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 5 3 2 0xfcc3300), c915t⟩
theorem c915tl_closed : every (GhostNGram.checkLocal c915M c915S 2) c915tl.values = true := by
  decide +kernel
theorem c915tr_closed : every (GhostNGram.checkLocal c915M c915S 2) c915tr.values = true := by
  decide +kernel
theorem c915t_closed : every (GhostNGram.checkLocal c915M c915S 2) c915t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12482) c915tl c915tr (by decide +kernel) c915tl_closed c915tr_closed
noncomputable def c915 : VerifiedNonhalting4 := ⟨c915M,
  GhostNGram.check_neverHalts c915M c915S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c915t_closed)⟩
noncomputable def c916M : Machine 4 := unpackMachine4 17715367487
noncomputable def c916tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3c0c7f031fcff033fc3cff00031fc3f030fc3c3f0003c00003c000003f003fc
noncomputable def c916tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3c3fff0fffc0fc303f3c0fc30fffc3f830fe3c3f8f03efc00800c2fc0f83033
noncomputable def c916t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61442) c916tl c916tr
noncomputable def c916S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0xfcf0c0), c916t⟩
theorem c916tl_closed : every (GhostNGram.checkLocal c916M c916S 2) c916tl.values = true := by
  decide +kernel
theorem c916tr_closed : every (GhostNGram.checkLocal c916M c916S 2) c916tr.values = true := by
  decide +kernel
theorem c916t_closed : every (GhostNGram.checkLocal c916M c916S 2) c916t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61442) c916tl c916tr (by decide +kernel) c916tl_closed c916tr_closed
noncomputable def c916 : VerifiedNonhalting4 := ⟨c916M,
  GhostNGram.check_neverHalts c916M c916S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c916t_closed)⟩
noncomputable def c917M : Machine 4 := unpackMachine4 17724967487
noncomputable def c917t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc0fc03ff0030830fe0c0cc00313c0c4003c00003c000003f0f002
noncomputable def c917S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0xf0c0), c917t⟩
theorem c917t_closed : every (GhostNGram.checkLocal c917M c917S 2) c917t.values = true := by
  decide +kernel
noncomputable def c917 : VerifiedNonhalting4 := ⟨c917M,
  GhostNGram.check_neverHalts c917M c917S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c917t_closed)⟩
noncomputable def c918M : Machine 4 := unpackMachine4 1139391487
noncomputable def c918tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cd00c4331033403c00000c00f0033c
noncomputable def c918tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fccf3333cc3fe00f833e03f8c33
noncomputable def c918t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c918tl c918tr
noncomputable def c918S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c918t⟩
theorem c918tl_closed : every (GhostNGram.checkLocal c918M c918S 1) c918tl.values = true := by
  decide +kernel
theorem c918tr_closed : every (GhostNGram.checkLocal c918M c918S 1) c918tr.values = true := by
  decide +kernel
theorem c918t_closed : every (GhostNGram.checkLocal c918M c918S 1) c918t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c918tl c918tr (by decide +kernel) c918tl_closed c918tr_closed
noncomputable def c918 : VerifiedNonhalting4 := ⟨c918M,
  GhostNGram.check_neverHalts c918M c918S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c918t_closed)⟩
noncomputable def c919M : Machine 4 := unpackMachine4 1088215487
noncomputable def c919t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ccff30308c333ccc031033403c00003000cf03cd
noncomputable def c919S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c919t⟩
theorem c919t_closed : every (GhostNGram.checkLocal c919M c919S 1) c919t.values = true := by
  decide +kernel
noncomputable def c919 : VerifiedNonhalting4 := ⟨c919M,
  GhostNGram.check_neverHalts c919M c919S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c919t_closed)⟩
noncomputable def c920M : Machine 4 := unpackMachine4 1088223487
noncomputable def c920t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ccff30308c333ccc331033433c000003c00c43cd
noncomputable def c920S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c920t⟩
theorem c920t_closed : every (GhostNGram.checkLocal c920M c920S 1) c920t.values = true := by
  decide +kernel
noncomputable def c920 : VerifiedNonhalting4 := ⟨c920M,
  GhostNGram.check_neverHalts c920M c920S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c920t_closed)⟩
noncomputable def c921M : Machine 4 := unpackMachine4 1088231487
noncomputable def c921t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xff33ccccf303083cd0c08c330cc433c00c43c000000c000f00cd
noncomputable def c921S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c921t⟩
theorem c921t_closed : every (GhostNGram.checkLocal c921M c921S 1) c921t.values = true := by
  decide +kernel
noncomputable def c921 : VerifiedNonhalting4 := ⟨c921M,
  GhostNGram.check_neverHalts c921M c921S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c921t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part068
