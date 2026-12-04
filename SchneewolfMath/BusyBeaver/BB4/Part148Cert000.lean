import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part148
noncomputable def c0M : Machine 4 := unpackMachine4 777452577
noncomputable def c0tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cf130370f1c0c40f133c4c0cf030c3000c30300030031
noncomputable def c0tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33cfcf3f0380f3c3cc00ec03803203370cdc0c8c0e
noncomputable def c0t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15373) c0tl c0tr
noncomputable def c0S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c0t⟩
theorem c0tl_closed : every (GhostNGram.checkLocal c0M c0S 1) c0tl.values = true := by
  decide +kernel
theorem c0tr_closed : every (GhostNGram.checkLocal c0M c0S 1) c0tr.values = true := by
  decide +kernel
theorem c0t_closed : every (GhostNGram.checkLocal c0M c0S 1) c0t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15373) c0tl c0tr (by decide +kernel) c0tl_closed c0tr_closed
noncomputable def c0 : VerifiedNonhalting4 := ⟨c0M,
  GhostNGram.check_neverHalts c0M c0S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c0t_closed)⟩
noncomputable def c1M : Machine 4 := unpackMachine4 841452577
noncomputable def c1tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3340f1c3c40cd303003100c0c300033031
noncomputable def c1tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf303cf0f333ccc0ec0c800ec03bc0e
noncomputable def c1t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c1tl c1tr
noncomputable def c1S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c1t⟩
theorem c1tl_closed : every (GhostNGram.checkLocal c1M c1S 1) c1tl.values = true := by
  decide +kernel
theorem c1tr_closed : every (GhostNGram.checkLocal c1M c1S 1) c1tr.values = true := by
  decide +kernel
theorem c1t_closed : every (GhostNGram.checkLocal c1M c1S 1) c1t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c1tl c1tr (by decide +kernel) c1tl_closed c1tr_closed
noncomputable def c1 : VerifiedNonhalting4 := ⟨c1M,
  GhostNGram.check_neverHalts c1M c1S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1t_closed)⟩
noncomputable def c2M : Machine 4 := unpackMachine4 3848996577
noncomputable def c2t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30e003c0320fc40cd0038ccc00c40f000c0c3030300f1
noncomputable def c2S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2t⟩
theorem c2t_closed : every (GhostNGram.checkLocal c2M c2S 1) c2t.values = true := by
  decide +kernel
noncomputable def c2 : VerifiedNonhalting4 := ⟨c2M,
  GhostNGram.check_neverHalts c2M c2S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2t_closed)⟩
noncomputable def c3M : Machine 4 := unpackMachine4 16648996577
noncomputable def c3tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x33300cc0cc30300ccc033330c333c00cf0c33c33030000c030300c3c03cf0
noncomputable def c3tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x303c40cf1003c40331c0cc700f1c00c4fccc000c43ccccc330f0cccf330c031
noncomputable def c3tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12492) c3tll c3tlr
noncomputable def c3trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc0cc8c3320c0c803cdc0f340332c033433f10033703f1333c403f130fc4c0cd
noncomputable def c3trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3fc0cff000fcc30e0cc3b003f00c3b0c0e33038300ec0038c00e0303b030e
noncomputable def c3tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 14) c3trl c3trr
noncomputable def c3t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 199921) c3tl c3tr
noncomputable def c3S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xccc00), c3t⟩
theorem c3tll_closed : every (GhostNGram.checkLocal c3M c3S 2) c3tll.values = true := by
  decide +kernel
theorem c3tlr_closed : every (GhostNGram.checkLocal c3M c3S 2) c3tlr.values = true := by
  decide +kernel
theorem c3tl_closed : every (GhostNGram.checkLocal c3M c3S 2) c3tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12492) c3tll c3tlr (by decide +kernel) c3tll_closed c3tlr_closed
theorem c3trl_closed : every (GhostNGram.checkLocal c3M c3S 2) c3trl.values = true := by
  decide +kernel
theorem c3trr_closed : every (GhostNGram.checkLocal c3M c3S 2) c3trr.values = true := by
  decide +kernel
theorem c3tr_closed : every (GhostNGram.checkLocal c3M c3S 2) c3tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 14) c3trl c3trr (by decide +kernel) c3trl_closed c3trr_closed
theorem c3t_closed : every (GhostNGram.checkLocal c3M c3S 2) c3t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 199921) c3tl c3tr (by decide +kernel) c3tl_closed c3tr_closed
noncomputable def c3 : VerifiedNonhalting4 := ⟨c3M,
  GhostNGram.check_neverHalts c3M c3S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3t_closed)⟩
noncomputable def c4M : Machine 4 := unpackMachine4 199108577
noncomputable def c4t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc30334302003803100c0c3030300f1
noncomputable def c4S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c4t⟩
theorem c4t_closed : every (GhostNGram.checkLocal c4M c4S 1) c4t.values = true := by
  decide +kernel
noncomputable def c4 : VerifiedNonhalting4 := ⟨c4M,
  GhostNGram.check_neverHalts c4M c4S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4t_closed)⟩
noncomputable def c5M : Machine 4 := unpackMachine4 839108577
noncomputable def c5tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3340f1c3c403100c0c303033031
noncomputable def c5tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3ccc0e03cc00e0c0b3023c0b00e
noncomputable def c5t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c5tl c5tr
noncomputable def c5S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c5t⟩
theorem c5tl_closed : every (GhostNGram.checkLocal c5M c5S 1) c5tl.values = true := by
  decide +kernel
theorem c5tr_closed : every (GhostNGram.checkLocal c5M c5S 1) c5tr.values = true := by
  decide +kernel
theorem c5t_closed : every (GhostNGram.checkLocal c5M c5S 1) c5t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c5tl c5tr (by decide +kernel) c5tl_closed c5tr_closed
noncomputable def c5 : VerifiedNonhalting4 := ⟨c5M,
  GhostNGram.check_neverHalts c5M c5S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5t_closed)⟩
noncomputable def c6M : Machine 4 := unpackMachine4 775908577
noncomputable def c6tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccc3f30c0c3fc3ff03c33f3033c3c3000c0c303cc3cf0
noncomputable def c6tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30e00cc3020f34fcd00383f10334f3130c433103c4ccd
noncomputable def c6t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 49) c6tl c6tr
noncomputable def c6S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c6t⟩
theorem c6tl_closed : every (GhostNGram.checkLocal c6M c6S 1) c6tl.values = true := by
  decide +kernel
theorem c6tr_closed : every (GhostNGram.checkLocal c6M c6S 1) c6tr.values = true := by
  decide +kernel
theorem c6t_closed : every (GhostNGram.checkLocal c6M c6S 1) c6t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 49) c6tl c6tr (by decide +kernel) c6tl_closed c6tr_closed
noncomputable def c6 : VerifiedNonhalting4 := ⟨c6M,
  GhostNGram.check_neverHalts c6M c6S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c6t_closed)⟩
noncomputable def c7M : Machine 4 := unpackMachine4 200708577
noncomputable def c7t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf30f00e330ff32ccc8f32003b0cdc3c40cd00c403030c0c0c03c4332
noncomputable def c7S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c7t⟩
theorem c7t_closed : every (GhostNGram.checkLocal c7M c7S 1) c7t.values = true := by
  decide +kernel
noncomputable def c7 : VerifiedNonhalting4 := ⟨c7M,
  GhostNGram.check_neverHalts c7M c7S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c7t_closed)⟩
noncomputable def c8M : Machine 4 := unpackMachine4 840708577
noncomputable def c8tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30cd03c70f1033403100c0c303033031
noncomputable def c8tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3cfc0e33cc00eccc8f32fccb00e
noncomputable def c8t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c8tl c8tr
noncomputable def c8S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c8t⟩
theorem c8tl_closed : every (GhostNGram.checkLocal c8M c8S 1) c8tl.values = true := by
  decide +kernel
theorem c8tr_closed : every (GhostNGram.checkLocal c8M c8S 1) c8tr.values = true := by
  decide +kernel
theorem c8t_closed : every (GhostNGram.checkLocal c8M c8S 1) c8t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c8tl c8tr (by decide +kernel) c8tl_closed c8tr_closed
noncomputable def c8 : VerifiedNonhalting4 := ⟨c8M,
  GhostNGram.check_neverHalts c8M c8S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c8t_closed)⟩
noncomputable def c9M : Machine 4 := unpackMachine4 841508577
noncomputable def c9tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xf0ccb033230ccb00cdf03c400cd00ccb00f1c00c400f1cc03000300c0c0300c000c4c0f1
noncomputable def c9tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3fcf3cf3ccfcf3f33cf0cf3333cc3cf3fcc3b330e3cc3bc00ec0038c00e0cc380cf3
noncomputable def c9t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 14) c9tl c9tr
noncomputable def c9S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c9t⟩
theorem c9tl_closed : every (GhostNGram.checkLocal c9M c9S 2) c9tl.values = true := by
  decide +kernel
theorem c9tr_closed : every (GhostNGram.checkLocal c9M c9S 2) c9tr.values = true := by
  decide +kernel
theorem c9t_closed : every (GhostNGram.checkLocal c9M c9S 2) c9t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 14) c9tl c9tr (by decide +kernel) c9tl_closed c9tr_closed
noncomputable def c9 : VerifiedNonhalting4 := ⟨c9M,
  GhostNGram.check_neverHalts c9M c9S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c9t_closed)⟩
noncomputable def c10M : Machine 4 := unpackMachine4 200556577
noncomputable def c10tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3340f1c3c403100c0c303033031
noncomputable def c10tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c0c303cc0f00e03cb0f20038c0e
noncomputable def c10t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c10tl c10tr
noncomputable def c10S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c10t⟩
theorem c10tl_closed : every (GhostNGram.checkLocal c10M c10S 1) c10tl.values = true := by
  decide +kernel
theorem c10tr_closed : every (GhostNGram.checkLocal c10M c10S 1) c10tr.values = true := by
  decide +kernel
theorem c10t_closed : every (GhostNGram.checkLocal c10M c10S 1) c10t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c10tl c10tr (by decide +kernel) c10tl_closed c10tr_closed
noncomputable def c10 : VerifiedNonhalting4 := ⟨c10M,
  GhostNGram.check_neverHalts c10M c10S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c10t_closed)⟩
noncomputable def c11M : Machine 4 := unpackMachine4 1542476577
noncomputable def c11t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c00e0c0c0c300c40f100c0c3030300cd
noncomputable def c11S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c11t⟩
theorem c11t_closed : every (GhostNGram.checkLocal c11M c11S 1) c11t.values = true := by
  decide +kernel
noncomputable def c11 : VerifiedNonhalting4 := ⟨c11M,
  GhostNGram.check_neverHalts c11M c11S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c11t_closed)⟩
noncomputable def c12M : Machine 4 := unpackMachine4 520556577
noncomputable def c12tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x31c0c4f0c3330fcc33c0ff000c0c303cc0c0c
noncomputable def c12tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cdcf3730d03370cd0fc73f1ccc40f1c3c700d
noncomputable def c12tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c12tll c12tlr
noncomputable def c12trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0ef03bff2003b00e3ccbf32c0c8c32f0cbcf2
noncomputable def c12trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc0c303cc0cf03ff38c03cc3bf0ef33bc03
noncomputable def c12tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 782) c12trl c12trr
noncomputable def c12t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c12tl c12tr
noncomputable def c12S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c12t⟩
theorem c12tll_closed : every (GhostNGram.checkLocal c12M c12S 1) c12tll.values = true := by
  decide +kernel
theorem c12tlr_closed : every (GhostNGram.checkLocal c12M c12S 1) c12tlr.values = true := by
  decide +kernel
theorem c12tl_closed : every (GhostNGram.checkLocal c12M c12S 1) c12tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c12tll c12tlr (by decide +kernel) c12tll_closed c12tlr_closed
theorem c12trl_closed : every (GhostNGram.checkLocal c12M c12S 1) c12trl.values = true := by
  decide +kernel
theorem c12trr_closed : every (GhostNGram.checkLocal c12M c12S 1) c12trr.values = true := by
  decide +kernel
theorem c12tr_closed : every (GhostNGram.checkLocal c12M c12S 1) c12tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 782) c12trl c12trr (by decide +kernel) c12trl_closed c12trr_closed
theorem c12t_closed : every (GhostNGram.checkLocal c12M c12S 1) c12t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c12tl c12tr (by decide +kernel) c12tl_closed c12tr_closed
noncomputable def c12 : VerifiedNonhalting4 := ⟨c12M,
  GhostNGram.check_neverHalts c12M c12S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c12t_closed)⟩
noncomputable def c13M : Machine 4 := unpackMachine4 774476577
noncomputable def c13tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3c40f1c3c4cf1f03003100c0c303033031
noncomputable def c13tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f330ccf3333cccc0ec33400ec03bc0e
noncomputable def c13t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c13tl c13tr
noncomputable def c13S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c13t⟩
theorem c13tl_closed : every (GhostNGram.checkLocal c13M c13S 1) c13tl.values = true := by
  decide +kernel
theorem c13tr_closed : every (GhostNGram.checkLocal c13M c13S 1) c13tr.values = true := by
  decide +kernel
theorem c13t_closed : every (GhostNGram.checkLocal c13M c13S 1) c13t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c13tl c13tr (by decide +kernel) c13tl_closed c13tr_closed
noncomputable def c13 : VerifiedNonhalting4 := ⟨c13M,
  GhostNGram.check_neverHalts c13M c13S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c13t_closed)⟩
noncomputable def c14M : Machine 4 := unpackMachine4 838636577
noncomputable def c14tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cf103370f1c0c40f133c4c0cf030c3000c3030c030031
noncomputable def c14tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ccff33f038333cccc00ec038cc2300bc02f308c0e
noncomputable def c14t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c14tl c14tr
noncomputable def c14S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c14t⟩
theorem c14tl_closed : every (GhostNGram.checkLocal c14M c14S 1) c14tl.values = true := by
  decide +kernel
theorem c14tr_closed : every (GhostNGram.checkLocal c14M c14S 1) c14tr.values = true := by
  decide +kernel
theorem c14t_closed : every (GhostNGram.checkLocal c14M c14S 1) c14t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c14tl c14tr (by decide +kernel) c14tl_closed c14tr_closed
noncomputable def c14 : VerifiedNonhalting4 := ⟨c14M,
  GhostNGram.check_neverHalts c14M c14S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c14t_closed)⟩
noncomputable def c15M : Machine 4 := unpackMachine4 838796577
noncomputable def c15tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3370f1c0340cd00c703100c0c3030300f1
noncomputable def c15tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfccc333ccccf33c038c33330bcc2003bc33
noncomputable def c15t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c15tl c15tr
noncomputable def c15S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c15t⟩
theorem c15tl_closed : every (GhostNGram.checkLocal c15M c15S 1) c15tl.values = true := by
  decide +kernel
theorem c15tr_closed : every (GhostNGram.checkLocal c15M c15S 1) c15tr.values = true := by
  decide +kernel
theorem c15t_closed : every (GhostNGram.checkLocal c15M c15S 1) c15t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c15tl c15tr (by decide +kernel) c15tl_closed c15tr_closed
noncomputable def c15 : VerifiedNonhalting4 := ⟨c15M,
  GhostNGram.check_neverHalts c15M c15S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c15t_closed)⟩
noncomputable def c16M : Machine 4 := unpackMachine4 838956577
noncomputable def c16t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfccf3333ccf00ef30800e0ccf0cdc3c40cd00c403030c0c0c03c4cc2
noncomputable def c16S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c16t⟩
theorem c16t_closed : every (GhostNGram.checkLocal c16M c16S 1) c16t.values = true := by
  decide +kernel
noncomputable def c16 : VerifiedNonhalting4 := ⟨c16M,
  GhostNGram.check_neverHalts c16M c16S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c16t_closed)⟩
noncomputable def c17M : Machine 4 := unpackMachine4 840236577
noncomputable def c17tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3340f1c3c40cdf03003100c0c303033031
noncomputable def c17tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f330ccf3333cccc0ef3c800ec03bc0e
noncomputable def c17t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c17tl c17tr
noncomputable def c17S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c17t⟩
theorem c17tl_closed : every (GhostNGram.checkLocal c17M c17S 1) c17tl.values = true := by
  decide +kernel
theorem c17tr_closed : every (GhostNGram.checkLocal c17M c17S 1) c17tr.values = true := by
  decide +kernel
theorem c17t_closed : every (GhostNGram.checkLocal c17M c17S 1) c17t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c17tl c17tr (by decide +kernel) c17tl_closed c17tr_closed
noncomputable def c17 : VerifiedNonhalting4 := ⟨c17M,
  GhostNGram.check_neverHalts c17M c17S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c17t_closed)⟩
noncomputable def c18M : Machine 4 := unpackMachine4 840556577
noncomputable def c18tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30cd03c70f1033403100c0c303033031
noncomputable def c18tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfccf3333ccfc0ef3c800ec038333
noncomputable def c18t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c18tl c18tr
noncomputable def c18S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c18t⟩
theorem c18tl_closed : every (GhostNGram.checkLocal c18M c18S 1) c18tl.values = true := by
  decide +kernel
theorem c18tr_closed : every (GhostNGram.checkLocal c18M c18S 1) c18tr.values = true := by
  decide +kernel
theorem c18t_closed : every (GhostNGram.checkLocal c18M c18S 1) c18t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c18tl c18tr (by decide +kernel) c18tl_closed c18tr_closed
noncomputable def c18 : VerifiedNonhalting4 := ⟨c18M,
  GhostNGram.check_neverHalts c18M c18S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c18t_closed)⟩
noncomputable def c19M : Machine 4 := unpackMachine4 2182476577
noncomputable def c19tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3c40cd03c70f133c7c0c00c4c3000c30303033031
noncomputable def c19tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cf3f03cf33fccccf3f038333003b00e303b333
noncomputable def c19t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c19tl c19tr
noncomputable def c19S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c19t⟩
theorem c19tl_closed : every (GhostNGram.checkLocal c19M c19S 1) c19tl.values = true := by
  decide +kernel
theorem c19tr_closed : every (GhostNGram.checkLocal c19M c19S 1) c19tr.values = true := by
  decide +kernel
theorem c19t_closed : every (GhostNGram.checkLocal c19M c19S 1) c19t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c19tl c19tr (by decide +kernel) c19tl_closed c19tr_closed
noncomputable def c19 : VerifiedNonhalting4 := ⟨c19M,
  GhostNGram.check_neverHalts c19M c19S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c19t_closed)⟩
noncomputable def c20M : Machine 4 := unpackMachine4 8582476577
noncomputable def c20t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf03c00e0ccccf300c40f100c0c3030300cd
noncomputable def c20S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c20t⟩
theorem c20t_closed : every (GhostNGram.checkLocal c20M c20S 1) c20t.values = true := by
  decide +kernel
noncomputable def c20 : VerifiedNonhalting4 := ⟨c20M,
  GhostNGram.check_neverHalts c20M c20S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c20t_closed)⟩
noncomputable def c21M : Machine 4 := unpackMachine4 11142476577
noncomputable def c21tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3b0f103370cd00c703100c0c3030300f1
noncomputable def c21tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0ffccccf3f3cf333303bc0e0cccf33
noncomputable def c21t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12302) c21tl c21tr
noncomputable def c21S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c21t⟩
theorem c21tl_closed : every (GhostNGram.checkLocal c21M c21S 1) c21tl.values = true := by
  decide +kernel
theorem c21tr_closed : every (GhostNGram.checkLocal c21M c21S 1) c21tr.values = true := by
  decide +kernel
theorem c21t_closed : every (GhostNGram.checkLocal c21M c21S 1) c21t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12302) c21tl c21tr (by decide +kernel) c21tl_closed c21tr_closed
noncomputable def c21 : VerifiedNonhalting4 := ⟨c21M,
  GhostNGram.check_neverHalts c21M c21S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c21t_closed)⟩
noncomputable def c22M : Machine 4 := unpackMachine4 21382476577
noncomputable def c22t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33cfc3f003830e0ccc03103c4c0c00c0c3033300cd
noncomputable def c22S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c22t⟩
theorem c22t_closed : every (GhostNGram.checkLocal c22M c22S 1) c22t.values = true := by
  decide +kernel
noncomputable def c22 : VerifiedNonhalting4 := ⟨c22M,
  GhostNGram.check_neverHalts c22M c22S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c22t_closed)⟩
noncomputable def c23M : Machine 4 := unpackMachine4 1160556577
noncomputable def c23tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0c43313330fcc00c4ff03030f3000c0c3033c0f0c
noncomputable def c23tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30cd0f3430dcc340cdcfc400d03c70f10fc700d
noncomputable def c23tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13105) c23tll c23tlr
noncomputable def c23trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c3bf0ef03830ecc3800ec038cf203cb0f2f3c8c0e
noncomputable def c23trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf33fccfc330ccf33300cf033c338ccef338c33
noncomputable def c23tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 206) c23trl c23trr
noncomputable def c23t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13261) c23tl c23tr
noncomputable def c23S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c23t⟩
theorem c23tll_closed : every (GhostNGram.checkLocal c23M c23S 1) c23tll.values = true := by
  decide +kernel
theorem c23tlr_closed : every (GhostNGram.checkLocal c23M c23S 1) c23tlr.values = true := by
  decide +kernel
theorem c23tl_closed : every (GhostNGram.checkLocal c23M c23S 1) c23tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13105) c23tll c23tlr (by decide +kernel) c23tll_closed c23tlr_closed
theorem c23trl_closed : every (GhostNGram.checkLocal c23M c23S 1) c23trl.values = true := by
  decide +kernel
theorem c23trr_closed : every (GhostNGram.checkLocal c23M c23S 1) c23trr.values = true := by
  decide +kernel
theorem c23tr_closed : every (GhostNGram.checkLocal c23M c23S 1) c23tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 206) c23trl c23trr (by decide +kernel) c23trl_closed c23trr_closed
theorem c23t_closed : every (GhostNGram.checkLocal c23M c23S 1) c23t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13261) c23tl c23tr (by decide +kernel) c23tl_closed c23tr_closed
noncomputable def c23 : VerifiedNonhalting4 := ⟨c23M,
  GhostNGram.check_neverHalts c23M c23S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c23t_closed)⟩
noncomputable def c24M : Machine 4 := unpackMachine4 3849076577
noncomputable def c24t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x333f00e303f0320ff73fd00380fd03c70f1303003030c0cf000c70fd
noncomputable def c24S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c24t⟩
theorem c24t_closed : every (GhostNGram.checkLocal c24M c24S 1) c24t.values = true := by
  decide +kernel
noncomputable def c24 : VerifiedNonhalting4 := ⟨c24M,
  GhostNGram.check_neverHalts c24M c24S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c24t_closed)⟩
noncomputable def c25M : Machine 4 := unpackMachine4 3849396577
noncomputable def c25t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ce303f03233c800e00c40f100c0c3030300fd
noncomputable def c25S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c25t⟩
theorem c25t_closed : every (GhostNGram.checkLocal c25M c25S 1) c25t.values = true := by
  decide +kernel
noncomputable def c25 : VerifiedNonhalting4 := ⟨c25M,
  GhostNGram.check_neverHalts c25M c25S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c25t_closed)⟩
noncomputable def c26M : Machine 4 := unpackMachine4 16649076577
noncomputable def c26t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30e30fc0fdf0c800e333003100c0c3030300f1
noncomputable def c26S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c26t⟩
theorem c26t_closed : every (GhostNGram.checkLocal c26M c26S 1) c26t.values = true := by
  decide +kernel
noncomputable def c26 : VerifiedNonhalting4 := ⟨c26M,
  GhostNGram.check_neverHalts c26M c26S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c26t_closed)⟩
noncomputable def c27M : Machine 4 := unpackMachine4 18310516577
noncomputable def c27t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3f03f400ef00c03100c0c3030300f1
noncomputable def c27S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c27t⟩
theorem c27t_closed : every (GhostNGram.checkLocal c27M c27S 1) c27t.values = true := by
  decide +kernel
noncomputable def c27 : VerifiedNonhalting4 := ⟨c27M,
  GhostNGram.check_neverHalts c27M c27S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c27t_closed)⟩
noncomputable def c28M : Machine 4 := unpackMachine4 18950516577
noncomputable def c28t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3330fc0fd003830e333003100c0c3030300f1
noncomputable def c28S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c28t⟩
theorem c28t_closed : every (GhostNGram.checkLocal c28M c28S 1) c28t.values = true := by
  decide +kernel
noncomputable def c28 : VerifiedNonhalting4 := ⟨c28M,
  GhostNGram.check_neverHalts c28M c28S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c28t_closed)⟩
noncomputable def c29M : Machine 4 := unpackMachine4 20486996577
noncomputable def c29t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xe30fc0fd0c080c2033003100c0c3030300f1
noncomputable def c29S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c29t⟩
theorem c29t_closed : every (GhostNGram.checkLocal c29M c29S 1) c29t.values = true := by
  decide +kernel
noncomputable def c29 : VerifiedNonhalting4 := ⟨c29M,
  GhostNGram.check_neverHalts c29M c29S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c29t_closed)⟩
noncomputable def c30M : Machine 4 := unpackMachine4 20488596577
noncomputable def c30tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f703103c70f103330cc00c0c303030031
noncomputable def c30tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30fc00ec03bc0efcc8cf20ccb3323ccbcf2
noncomputable def c30t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c30tl c30tr
noncomputable def c30S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c30t⟩
theorem c30tl_closed : every (GhostNGram.checkLocal c30M c30S 1) c30tl.values = true := by
  decide +kernel
theorem c30tr_closed : every (GhostNGram.checkLocal c30M c30S 1) c30tr.values = true := by
  decide +kernel
theorem c30t_closed : every (GhostNGram.checkLocal c30M c30S 1) c30t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c30tl c30tr (by decide +kernel) c30tl_closed c30tr_closed
noncomputable def c30 : VerifiedNonhalting4 := ⟨c30M,
  GhostNGram.check_neverHalts c30M c30S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c30t_closed)⟩
noncomputable def c31M : Machine 4 := unpackMachine4 3847188577
noncomputable def c31t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf03f43c2003803100c0c3030300f1
noncomputable def c31S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c31t⟩
theorem c31t_closed : every (GhostNGram.checkLocal c31M c31S 1) c31t.values = true := by
  decide +kernel
noncomputable def c31 : VerifiedNonhalting4 := ⟨c31M,
  GhostNGram.check_neverHalts c31M c31S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c31t_closed)⟩
noncomputable def c32M : Machine 4 := unpackMachine4 16647188577
noncomputable def c32tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f40f1c3c403100c0c303033031
noncomputable def c32tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3fcc0e03fc00e0f0b3c23f0b00e
noncomputable def c32t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c32tl c32tr
noncomputable def c32S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c32t⟩
theorem c32tl_closed : every (GhostNGram.checkLocal c32M c32S 1) c32tl.values = true := by
  decide +kernel
theorem c32tr_closed : every (GhostNGram.checkLocal c32M c32S 1) c32tr.values = true := by
  decide +kernel
theorem c32t_closed : every (GhostNGram.checkLocal c32M c32S 1) c32t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c32tl c32tr (by decide +kernel) c32tl_closed c32tr_closed
noncomputable def c32 : VerifiedNonhalting4 := ⟨c32M,
  GhostNGram.check_neverHalts c32M c32S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c32t_closed)⟩
noncomputable def c33M : Machine 4 := unpackMachine4 775988577
noncomputable def c33tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf1fc3300031c00c7300c000c030300c030f0cc
noncomputable def c33tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c2fcfc400fdc03f733f1303c7c0f10cfc4f3f1
noncomputable def c33tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196849) c33tll c33tlr
noncomputable def c33trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf30ef0038330eccc3b000e30f0bc3c200038c00e
noncomputable def c33trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xffccf3f333fccfcf3303ccf0f3333ccc3f33
noncomputable def c33tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258830) c33trl c33trr
noncomputable def c33t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197570) c33tl c33tr
noncomputable def c33S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c33t⟩
theorem c33tll_closed : every (GhostNGram.checkLocal c33M c33S 2) c33tll.values = true := by
  decide +kernel
theorem c33tlr_closed : every (GhostNGram.checkLocal c33M c33S 2) c33tlr.values = true := by
  decide +kernel
theorem c33tl_closed : every (GhostNGram.checkLocal c33M c33S 2) c33tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196849) c33tll c33tlr (by decide +kernel) c33tll_closed c33tlr_closed
theorem c33trl_closed : every (GhostNGram.checkLocal c33M c33S 2) c33trl.values = true := by
  decide +kernel
theorem c33trr_closed : every (GhostNGram.checkLocal c33M c33S 2) c33trr.values = true := by
  decide +kernel
theorem c33tr_closed : every (GhostNGram.checkLocal c33M c33S 2) c33tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258830) c33trl c33trr (by decide +kernel) c33trl_closed c33trr_closed
theorem c33t_closed : every (GhostNGram.checkLocal c33M c33S 2) c33t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197570) c33tl c33tr (by decide +kernel) c33tl_closed c33tr_closed
noncomputable def c33 : VerifiedNonhalting4 := ⟨c33M,
  GhostNGram.check_neverHalts c33M c33S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c33t_closed)⟩
noncomputable def c34M : Machine 4 := unpackMachine4 3848788577
noncomputable def c34t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf33f00e333fff2cfc8ff2003b0fdc3c40fd00c403030c0c0c03c43f2
noncomputable def c34S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c34t⟩
theorem c34t_closed : every (GhostNGram.checkLocal c34M c34S 1) c34t.values = true := by
  decide +kernel
noncomputable def c34 : VerifiedNonhalting4 := ⟨c34M,
  GhostNGram.check_neverHalts c34M c34S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c34t_closed)⟩
noncomputable def c35M : Machine 4 := unpackMachine4 16648788577
noncomputable def c35tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30fd03c70f103f403100c0c303033031
noncomputable def c35tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ffc0e33fc00ecfc8ff2ffcb00e
noncomputable def c35t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c35tl c35tr
noncomputable def c35S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c35t⟩
theorem c35tl_closed : every (GhostNGram.checkLocal c35M c35S 1) c35tl.values = true := by
  decide +kernel
theorem c35tr_closed : every (GhostNGram.checkLocal c35M c35S 1) c35tr.values = true := by
  decide +kernel
theorem c35t_closed : every (GhostNGram.checkLocal c35M c35S 1) c35t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c35tl c35tr (by decide +kernel) c35tl_closed c35tr_closed
noncomputable def c35 : VerifiedNonhalting4 := ⟨c35M,
  GhostNGram.check_neverHalts c35M c35S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c35t_closed)⟩
noncomputable def c36M : Machine 4 := unpackMachine4 72476577
noncomputable def c36tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cf103f70f1c0c40f133c40ccc330c0c00c0c30f030031
noncomputable def c36tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f0ffc3f0383c3cf0c00ec038f320ccb332fcc8c0e
noncomputable def c36t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c36tl c36tr
noncomputable def c36S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c36t⟩
theorem c36tl_closed : every (GhostNGram.checkLocal c36M c36S 1) c36tl.values = true := by
  decide +kernel
theorem c36tr_closed : every (GhostNGram.checkLocal c36M c36S 1) c36tr.values = true := by
  decide +kernel
theorem c36t_closed : every (GhostNGram.checkLocal c36M c36S 1) c36t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c36tl c36tr (by decide +kernel) c36tl_closed c36tr_closed
noncomputable def c36 : VerifiedNonhalting4 := ⟨c36M,
  GhostNGram.check_neverHalts c36M c36S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c36t_closed)⟩
noncomputable def c37M : Machine 4 := unpackMachine4 72636577
noncomputable def c37tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3f433203c70f103f70cc00c4c0c00c0c300333031
noncomputable def c37tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfc3ff0fc0e0f0f3c3f3c800e3ccbf3233cb00e
noncomputable def c37t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c37tl c37tr
noncomputable def c37S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c37t⟩
theorem c37tl_closed : every (GhostNGram.checkLocal c37M c37S 1) c37tl.values = true := by
  decide +kernel
theorem c37tr_closed : every (GhostNGram.checkLocal c37M c37S 1) c37tr.values = true := by
  decide +kernel
theorem c37t_closed : every (GhostNGram.checkLocal c37M c37S 1) c37t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c37tl c37tr (by decide +kernel) c37tl_closed c37tr_closed
noncomputable def c37 : VerifiedNonhalting4 := ⟨c37M,
  GhostNGram.check_neverHalts c37M c37S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c37t_closed)⟩
noncomputable def c38M : Machine 4 := unpackMachine4 72796577
noncomputable def c38tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3f7cf103f70f1c0c40f133c70ccf0300ccc030030c0c0c303030031
noncomputable def c38tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff0f3c33f0fcc3f00ccc30f0cc0e003b00e3ccbc320ccb332fccbc0e
noncomputable def c38t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c38tl c38tr
noncomputable def c38S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c38t⟩
theorem c38tl_closed : every (GhostNGram.checkLocal c38M c38S 1) c38tl.values = true := by
  decide +kernel
theorem c38tr_closed : every (GhostNGram.checkLocal c38M c38S 1) c38tr.values = true := by
  decide +kernel
theorem c38t_closed : every (GhostNGram.checkLocal c38M c38S 1) c38t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c38tl c38tr (by decide +kernel) c38tl_closed c38tr_closed
noncomputable def c38 : VerifiedNonhalting4 := ⟨c38M,
  GhostNGram.check_neverHalts c38M c38S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c38t_closed)⟩
noncomputable def c39M : Machine 4 := unpackMachine4 4102556577
noncomputable def c39t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf03f400e0f0c03100c0c3030300f1
noncomputable def c39S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c39t⟩
theorem c39t_closed : every (GhostNGram.checkLocal c39M c39S 1) c39t.values = true := by
  decide +kernel
noncomputable def c39 : VerifiedNonhalting4 := ⟨c39M,
  GhostNGram.check_neverHalts c39M c39S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c39t_closed)⟩
noncomputable def c40M : Machine 4 := unpackMachine4 16902556577
noncomputable def c40tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f40f1c3c403100c0c303033031
noncomputable def c40tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3fcfc303fc3c3003b00e303b3c3
noncomputable def c40t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c40tl c40tr
noncomputable def c40S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c40t⟩
theorem c40tl_closed : every (GhostNGram.checkLocal c40M c40S 1) c40tl.values = true := by
  decide +kernel
theorem c40tr_closed : every (GhostNGram.checkLocal c40M c40S 1) c40tr.values = true := by
  decide +kernel
theorem c40t_closed : every (GhostNGram.checkLocal c40M c40S 1) c40t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c40tl c40tr (by decide +kernel) c40tl_closed c40tr_closed
noncomputable def c40 : VerifiedNonhalting4 := ⟨c40M,
  GhostNGram.check_neverHalts c40M c40S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c40t_closed)⟩
noncomputable def c41M : Machine 4 := unpackMachine4 520476577
noncomputable def c41tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x31f330fccff33c0c00c0c303030ccc
noncomputable def c41tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffc73f13fc7cf103c70f133c43f1
noncomputable def c41tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12337) c41tll c41tlr
noncomputable def c41trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303800ec038f32c3f4332cccbf32
noncomputable def c41trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff0f3c33f0ff0e0c3b30e3c383c3
noncomputable def c41tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15374) c41trl c41trr
noncomputable def c41t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c41tl c41tr
noncomputable def c41S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c41t⟩
theorem c41tll_closed : every (GhostNGram.checkLocal c41M c41S 1) c41tll.values = true := by
  decide +kernel
theorem c41tlr_closed : every (GhostNGram.checkLocal c41M c41S 1) c41tlr.values = true := by
  decide +kernel
theorem c41tl_closed : every (GhostNGram.checkLocal c41M c41S 1) c41tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12337) c41tll c41tlr (by decide +kernel) c41tll_closed c41tlr_closed
theorem c41trl_closed : every (GhostNGram.checkLocal c41M c41S 1) c41trl.values = true := by
  decide +kernel
theorem c41trr_closed : every (GhostNGram.checkLocal c41M c41S 1) c41trr.values = true := by
  decide +kernel
theorem c41tr_closed : every (GhostNGram.checkLocal c41M c41S 1) c41tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15374) c41trl c41trr (by decide +kernel) c41trl_closed c41trr_closed
theorem c41t_closed : every (GhostNGram.checkLocal c41M c41S 1) c41t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c41tl c41tr (by decide +kernel) c41tl_closed c41tr_closed
noncomputable def c41 : VerifiedNonhalting4 := ⟨c41M,
  GhostNGram.check_neverHalts c41M c41S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c41t_closed)⟩
noncomputable def c42M : Machine 4 := unpackMachine4 520636577
noncomputable def c42tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f100c703103c4ccc00c0c303030fcc
noncomputable def c42tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f320ccb3323ccb0fdcfc703d03f73fd
noncomputable def c42tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c42tll c42tlr
noncomputable def c42trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf0ef03830ecc3800ef3c8ff2ffcb00e
noncomputable def c42trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff0f3c33f0fcc3f33bfce330c3c3
noncomputable def c42tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16142) c42trl c42trr
noncomputable def c42t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c42tl c42tr
noncomputable def c42S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c42t⟩
theorem c42tll_closed : every (GhostNGram.checkLocal c42M c42S 1) c42tll.values = true := by
  decide +kernel
theorem c42tlr_closed : every (GhostNGram.checkLocal c42M c42S 1) c42tlr.values = true := by
  decide +kernel
theorem c42tl_closed : every (GhostNGram.checkLocal c42M c42S 1) c42tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c42tll c42tlr (by decide +kernel) c42tll_closed c42tlr_closed
theorem c42trl_closed : every (GhostNGram.checkLocal c42M c42S 1) c42trl.values = true := by
  decide +kernel
theorem c42trr_closed : every (GhostNGram.checkLocal c42M c42S 1) c42trr.values = true := by
  decide +kernel
theorem c42tr_closed : every (GhostNGram.checkLocal c42M c42S 1) c42tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16142) c42trl c42trr (by decide +kernel) c42trl_closed c42trr_closed
theorem c42t_closed : every (GhostNGram.checkLocal c42M c42S 1) c42t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c42tl c42tr (by decide +kernel) c42tl_closed c42tr_closed
noncomputable def c42 : VerifiedNonhalting4 := ⟨c42M,
  GhostNGram.check_neverHalts c42M c42S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c42t_closed)⟩
noncomputable def c43M : Machine 4 := unpackMachine4 838556577
noncomputable def c43tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3f70f1c0f40fd00c703100c0c3030300f1
noncomputable def c43tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffcc3f3cfccff3f338cf3c03bc0e333bcf3
noncomputable def c43t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 14) c43tl c43tr
noncomputable def c43S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c43t⟩
theorem c43tl_closed : every (GhostNGram.checkLocal c43M c43S 1) c43tl.values = true := by
  decide +kernel
theorem c43tr_closed : every (GhostNGram.checkLocal c43M c43S 1) c43tr.values = true := by
  decide +kernel
theorem c43t_closed : every (GhostNGram.checkLocal c43M c43S 1) c43t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 14) c43tl c43tr (by decide +kernel) c43tl_closed c43tr_closed
noncomputable def c43 : VerifiedNonhalting4 := ⟨c43M,
  GhostNGram.check_neverHalts c43M c43S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c43t_closed)⟩
noncomputable def c44M : Machine 4 := unpackMachine4 4742556577
noncomputable def c44t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf33fff3333f3f3c0383f33fcf0fdc3c40fd00c403030c0c0c03c400e
noncomputable def c44S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c44t⟩
theorem c44t_closed : every (GhostNGram.checkLocal c44M c44S 1) c44t.values = true := by
  decide +kernel
noncomputable def c44 : VerifiedNonhalting4 := ⟨c44M,
  GhostNGram.check_neverHalts c44M c44S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c44t_closed)⟩
noncomputable def c45M : Machine 4 := unpackMachine4 17542556577
noncomputable def c45tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30fd03c70f103f403100c0c303033031
noncomputable def c45tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ffff333ff3f3c03bc0e0fccff3
noncomputable def c45t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 14) c45tl c45tr
noncomputable def c45S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c45t⟩
theorem c45tl_closed : every (GhostNGram.checkLocal c45M c45S 1) c45tl.values = true := by
  decide +kernel
theorem c45tr_closed : every (GhostNGram.checkLocal c45M c45S 1) c45tr.values = true := by
  decide +kernel
theorem c45t_closed : every (GhostNGram.checkLocal c45M c45S 1) c45t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 14) c45tl c45tr (by decide +kernel) c45tl_closed c45tr_closed
noncomputable def c45 : VerifiedNonhalting4 := ⟨c45M,
  GhostNGram.check_neverHalts c45M c45S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c45t_closed)⟩
noncomputable def c46M : Machine 4 := unpackMachine4 1160636577
noncomputable def c46tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fdc0f40fdc3f403100c0c3030300f1
noncomputable def c46tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcccf30fcc3ce0fc800e3338fce
noncomputable def c46t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c46tl c46tr
noncomputable def c46S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c46t⟩
theorem c46tl_closed : every (GhostNGram.checkLocal c46M c46S 1) c46tl.values = true := by
  decide +kernel
theorem c46tr_closed : every (GhostNGram.checkLocal c46M c46S 1) c46tr.values = true := by
  decide +kernel
theorem c46t_closed : every (GhostNGram.checkLocal c46M c46S 1) c46t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c46tl c46tr (by decide +kernel) c46tl_closed c46tr_closed
noncomputable def c46 : VerifiedNonhalting4 := ⟨c46M,
  GhostNGram.check_neverHalts c46M c46S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c46t_closed)⟩
noncomputable def c47M : Machine 4 := unpackMachine4 777996577
noncomputable def c47tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3370f133c7cf1f03003100c0c3030300f1
noncomputable def c47tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfccc333ccccf33c038c0e000b002003bc0e
noncomputable def c47t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c47tl c47tr
noncomputable def c47S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c47t⟩
theorem c47tl_closed : every (GhostNGram.checkLocal c47M c47S 1) c47tl.values = true := by
  decide +kernel
theorem c47tr_closed : every (GhostNGram.checkLocal c47M c47S 1) c47tr.values = true := by
  decide +kernel
theorem c47t_closed : every (GhostNGram.checkLocal c47M c47S 1) c47t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c47tl c47tr (by decide +kernel) c47tl_closed c47tr_closed
noncomputable def c47 : VerifiedNonhalting4 := ⟨c47M,
  GhostNGram.check_neverHalts c47M c47S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c47t_closed)⟩
noncomputable def c48M : Machine 4 := unpackMachine4 841996577
noncomputable def c48tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30cd000b0f1c0340cd00c703100c0c3030300f1
noncomputable def c48tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfccc333ccccf33c038c33330bcc2003bc33
noncomputable def c48t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c48tl c48tr
noncomputable def c48S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c48t⟩
theorem c48tl_closed : every (GhostNGram.checkLocal c48M c48S 1) c48tl.values = true := by
  decide +kernel
theorem c48tr_closed : every (GhostNGram.checkLocal c48M c48S 1) c48tr.values = true := by
  decide +kernel
theorem c48t_closed : every (GhostNGram.checkLocal c48M c48S 1) c48t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c48tl c48tr (by decide +kernel) c48tl_closed c48tr_closed
noncomputable def c48 : VerifiedNonhalting4 := ⟨c48M,
  GhostNGram.check_neverHalts c48M c48S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c48t_closed)⟩
noncomputable def c49M : Machine 4 := unpackMachine4 20490036577
noncomputable def c49t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xe30fc0fd0008302033003100c0c3030300f1
noncomputable def c49S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c49t⟩
theorem c49t_closed : every (GhostNGram.checkLocal c49M c49S 1) c49t.values = true := by
  decide +kernel
noncomputable def c49 : VerifiedNonhalting4 := ⟨c49M,
  GhostNGram.check_neverHalts c49M c49S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c49t_closed)⟩
noncomputable def c50M : Machine 4 := unpackMachine4 842076577
noncomputable def c50tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3f70f103f403100c0c3030300f1
noncomputable def c50tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcf3f33fcfcce003b00e33383f3
noncomputable def c50t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 2) c50tl c50tr
noncomputable def c50S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c50t⟩
theorem c50tl_closed : every (GhostNGram.checkLocal c50M c50S 1) c50tl.values = true := by
  decide +kernel
theorem c50tr_closed : every (GhostNGram.checkLocal c50M c50S 1) c50tr.values = true := by
  decide +kernel
theorem c50t_closed : every (GhostNGram.checkLocal c50M c50S 1) c50t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 2) c50tl c50tr (by decide +kernel) c50tl_closed c50tr_closed
noncomputable def c50 : VerifiedNonhalting4 := ⟨c50M,
  GhostNGram.check_neverHalts c50M c50S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c50t_closed)⟩
noncomputable def c51M : Machine 4 := unpackMachine4 138292577
noncomputable def c51t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x30c0c0e0000c0302003340002000380cf1000c400f10c03000300c0c003300cc30000d
noncomputable def c51S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 1 3 2 0x0), c51t⟩
theorem c51t_closed : every (GhostNGram.checkLocal c51M c51S 2) c51t.values = true := by
  decide +kernel
noncomputable def c51 : VerifiedNonhalting4 := ⟨c51M,
  GhostNGram.check_neverHalts c51M c51S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c51t_closed)⟩
noncomputable def c52M : Machine 4 := unpackMachine4 138308577
noncomputable def c52t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0c3000830200380f10034c0c00c0c3000c40cd
noncomputable def c52S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c52t⟩
theorem c52t_closed : every (GhostNGram.checkLocal c52M c52S 1) c52t.values = true := by
  decide +kernel
noncomputable def c52 : VerifiedNonhalting4 := ⟨c52M,
  GhostNGram.check_neverHalts c52M c52S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c52t_closed)⟩
noncomputable def c53M : Machine 4 := unpackMachine4 138316577
noncomputable def c53t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0c002003800300c40f100c0c3030300cd
noncomputable def c53S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c53t⟩
theorem c53t_closed : every (GhostNGram.checkLocal c53M c53S 1) c53t.values = true := by
  decide +kernel
noncomputable def c53 : VerifiedNonhalting4 := ⟨c53M,
  GhostNGram.check_neverHalts c53M c53S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c53t_closed)⟩
noncomputable def c54M : Machine 4 := unpackMachine4 458292577
noncomputable def c54tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc4c0c3c300313cc0cf000c0c300cc0ff0
noncomputable def c54tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3000c303030c30203343cd000800e
noncomputable def c54t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c54tl c54tr
noncomputable def c54S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c54t⟩
theorem c54tl_closed : every (GhostNGram.checkLocal c54M c54S 1) c54tl.values = true := by
  decide +kernel
theorem c54tr_closed : every (GhostNGram.checkLocal c54M c54S 1) c54tr.values = true := by
  decide +kernel
theorem c54t_closed : every (GhostNGram.checkLocal c54M c54S 1) c54t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c54tl c54tr (by decide +kernel) c54tl_closed c54tr_closed
noncomputable def c54 : VerifiedNonhalting4 := ⟨c54M,
  GhostNGram.check_neverHalts c54M c54S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c54t_closed)⟩
noncomputable def c55M : Machine 4 := unpackMachine4 714292577
noncomputable def c55t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcc00f300038000200c080c0e033c4330c003c40330000c030300c03000cd
noncomputable def c55S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 1 3 2 0x0), c55t⟩
theorem c55t_closed : every (GhostNGram.checkLocal c55M c55S 2) c55t.values = true := by
  decide +kernel
noncomputable def c55 : VerifiedNonhalting4 := ⟨c55M,
  GhostNGram.check_neverHalts c55M c55S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c55t_closed)⟩
noncomputable def c56M : Machine 4 := unpackMachine4 714308577
noncomputable def c56t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cc302003803303c40cd00c0c303030002
noncomputable def c56S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c56t⟩
theorem c56t_closed : every (GhostNGram.checkLocal c56M c56S 1) c56t.values = true := by
  decide +kernel
noncomputable def c56 : VerifiedNonhalting4 := ⟨c56M,
  GhostNGram.check_neverHalts c56M c56S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c56t_closed)⟩
noncomputable def c57M : Machine 4 := unpackMachine4 778292577
noncomputable def c57tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30f10c3343031003c700f13c030030c000c0f0300c033030c
noncomputable def c57tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x333c0ccc300e000cf003333008000e300080c02c300b000e
noncomputable def c57t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 2) c57tl c57tr
noncomputable def c57S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xccc00), c57t⟩
theorem c57tl_closed : every (GhostNGram.checkLocal c57M c57S 2) c57tl.values = true := by
  decide +kernel
theorem c57tr_closed : every (GhostNGram.checkLocal c57M c57S 2) c57tr.values = true := by
  decide +kernel
theorem c57t_closed : every (GhostNGram.checkLocal c57M c57S 2) c57t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 2) c57tl c57tr (by decide +kernel) c57tl_closed c57tr_closed
noncomputable def c57 : VerifiedNonhalting4 := ⟨c57M,
  GhostNGram.check_neverHalts c57M c57S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c57t_closed)⟩
noncomputable def c58M : Machine 4 := unpackMachine4 778372577
noncomputable def c58t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcc03303cc3023ff40020038c3d30c40f10330030f0c0c0c0f30cfd
noncomputable def c58S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c58t⟩
theorem c58t_closed : every (GhostNGram.checkLocal c58M c58S 1) c58t.values = true := by
  decide +kernel
noncomputable def c58 : VerifiedNonhalting4 := ⟨c58M,
  GhostNGram.check_neverHalts c58M c58S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c58t_closed)⟩
noncomputable def c59M : Machine 4 := unpackMachine4 778388577
noncomputable def c59t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ce00cc00200380ce30c40f100c3c303030cfd
noncomputable def c59S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c59t⟩
theorem c59t_closed : every (GhostNGram.checkLocal c59M c59S 1) c59t.values = true := by
  decide +kernel
noncomputable def c59 : VerifiedNonhalting4 := ⟨c59M,
  GhostNGram.check_neverHalts c59M c59S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c59t_closed)⟩
noncomputable def c60M : Machine 4 := unpackMachine4 18954244577
noncomputable def c60tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x80302003c403f103fc400cc0c33003f0000c000f00c03033cc
noncomputable def c60tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x303f003fcf033003cc003f03c38003300f08000e00c383033
noncomputable def c60t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 194) c60tl c60tr
noncomputable def c60S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 2 3 2 0xc0), c60t⟩
theorem c60tl_closed : every (GhostNGram.checkLocal c60M c60S 2) c60tl.values = true := by
  decide +kernel
theorem c60tr_closed : every (GhostNGram.checkLocal c60M c60S 2) c60tr.values = true := by
  decide +kernel
theorem c60t_closed : every (GhostNGram.checkLocal c60M c60S 2) c60t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 194) c60tl c60tr (by decide +kernel) c60tl_closed c60tr_closed
noncomputable def c60 : VerifiedNonhalting4 := ⟨c60M,
  GhostNGram.check_neverHalts c60M c60S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c60t_closed)⟩
noncomputable def c61M : Machine 4 := unpackMachine4 842876577
noncomputable def c61tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30fd03c70f103f403100c0c303033031
noncomputable def c61tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcf3f33fcfcce003b00e33383f3
noncomputable def c61t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 2) c61tl c61tr
noncomputable def c61S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c61t⟩
theorem c61tl_closed : every (GhostNGram.checkLocal c61M c61S 1) c61tl.values = true := by
  decide +kernel
theorem c61tr_closed : every (GhostNGram.checkLocal c61M c61S 1) c61tr.values = true := by
  decide +kernel
theorem c61t_closed : every (GhostNGram.checkLocal c61M c61S 1) c61t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 2) c61tl c61tr (by decide +kernel) c61tl_closed c61tr_closed
noncomputable def c61 : VerifiedNonhalting4 := ⟨c61M,
  GhostNGram.check_neverHalts c61M c61S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c61t_closed)⟩
noncomputable def c62M : Machine 4 := unpackMachine4 779092577
noncomputable def c62tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c30c0c0c33cf000c3c30fcc3ff0
noncomputable def c62tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc3020038fcd3cc40f13334002
noncomputable def c62t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3121) c62tl c62tr
noncomputable def c62S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c62t⟩
theorem c62tl_closed : every (GhostNGram.checkLocal c62M c62S 1) c62tl.values = true := by
  decide +kernel
theorem c62tr_closed : every (GhostNGram.checkLocal c62M c62S 1) c62tr.values = true := by
  decide +kernel
theorem c62t_closed : every (GhostNGram.checkLocal c62M c62S 1) c62t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3121) c62tl c62tr (by decide +kernel) c62tl_closed c62tr_closed
noncomputable def c62 : VerifiedNonhalting4 := ⟨c62M,
  GhostNGram.check_neverHalts c62M c62S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c62t_closed)⟩
noncomputable def c63M : Machine 4 := unpackMachine4 779108577
noncomputable def c63tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x2c008ccd33c7cf1f334c31f0c4c0c00c3c30f0300f1
noncomputable def c63tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf33fccfc3300ccc330ccc30e3c38c0ec30800ef03bf0e
noncomputable def c63t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c63tl c63tr
noncomputable def c63S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c63t⟩
theorem c63tl_closed : every (GhostNGram.checkLocal c63M c63S 1) c63tl.values = true := by
  decide +kernel
theorem c63tr_closed : every (GhostNGram.checkLocal c63M c63S 1) c63tr.values = true := by
  decide +kernel
theorem c63t_closed : every (GhostNGram.checkLocal c63M c63S 1) c63t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c63tl c63tr (by decide +kernel) c63tl_closed c63tr_closed
noncomputable def c63 : VerifiedNonhalting4 := ⟨c63M,
  GhostNGram.check_neverHalts c63M c63S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c63t_closed)⟩
noncomputable def c64M : Machine 4 := unpackMachine4 779172577
noncomputable def c64tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf30c0c3c33cf000c3c30fcc3ff0
noncomputable def c64tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc3020038ffd3cc40f133f4002
noncomputable def c64t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3121) c64tl c64tr
noncomputable def c64S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c64t⟩
theorem c64tl_closed : every (GhostNGram.checkLocal c64M c64S 1) c64tl.values = true := by
  decide +kernel
theorem c64tr_closed : every (GhostNGram.checkLocal c64M c64S 1) c64tr.values = true := by
  decide +kernel
theorem c64t_closed : every (GhostNGram.checkLocal c64M c64S 1) c64t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3121) c64tl c64tr (by decide +kernel) c64tl_closed c64tr_closed
noncomputable def c64 : VerifiedNonhalting4 := ⟨c64M,
  GhostNGram.check_neverHalts c64M c64S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c64t_closed)⟩
noncomputable def c65M : Machine 4 := unpackMachine4 779188577
noncomputable def c65t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ce00cc00200380ce30c40f100c3c303030cfd
noncomputable def c65S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c65t⟩
theorem c65t_closed : every (GhostNGram.checkLocal c65M c65S 1) c65t.values = true := by
  decide +kernel
noncomputable def c65 : VerifiedNonhalting4 := ⟨c65M,
  GhostNGram.check_neverHalts c65M c65S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c65t_closed)⟩
noncomputable def c66M : Machine 4 := unpackMachine4 779436577
noncomputable def c66tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc334cf1f3c40cdf0300f100c0c3030330f1
noncomputable def c66tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f330ccf3333cccc0ec0c800ec03bc0e
noncomputable def c66t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c66tl c66tr
noncomputable def c66S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c66t⟩
theorem c66tl_closed : every (GhostNGram.checkLocal c66M c66S 1) c66tl.values = true := by
  decide +kernel
theorem c66tr_closed : every (GhostNGram.checkLocal c66M c66S 1) c66tr.values = true := by
  decide +kernel
theorem c66t_closed : every (GhostNGram.checkLocal c66M c66S 1) c66t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c66tl c66tr (by decide +kernel) c66tl_closed c66tr_closed
noncomputable def c66 : VerifiedNonhalting4 := ⟨c66M,
  GhostNGram.check_neverHalts c66M c66S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c66t_closed)⟩
noncomputable def c67M : Machine 4 := unpackMachine4 843436577
noncomputable def c67tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0c80cdc334032f0300f100c0c3030330f1
noncomputable def c67tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f330ccf3333cccc0ef3c800ec03bc0e
noncomputable def c67t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c67tl c67tr
noncomputable def c67S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c67t⟩
theorem c67tl_closed : every (GhostNGram.checkLocal c67M c67S 1) c67tl.values = true := by
  decide +kernel
theorem c67tr_closed : every (GhostNGram.checkLocal c67M c67S 1) c67tr.values = true := by
  decide +kernel
theorem c67t_closed : every (GhostNGram.checkLocal c67M c67S 1) c67t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c67tl c67tr (by decide +kernel) c67tl_closed c67tr_closed
noncomputable def c67 : VerifiedNonhalting4 := ⟨c67M,
  GhostNGram.check_neverHalts c67M c67S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c67t_closed)⟩
noncomputable def c68M : Machine 4 := unpackMachine4 843516577
noncomputable def c68t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffcf3f33fcfccec038cce0fcc03203f70fd03c403030c0c0cc3c400e
noncomputable def c68S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c68t⟩
theorem c68t_closed : every (GhostNGram.checkLocal c68M c68S 1) c68t.values = true := by
  decide +kernel
noncomputable def c68 : VerifiedNonhalting4 := ⟨c68M,
  GhostNGram.check_neverHalts c68M c68S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c68t_closed)⟩
noncomputable def c69M : Machine 4 := unpackMachine4 20491556577
noncomputable def c69tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c433cc0c0c403f0000c0f0300c3c0300c
noncomputable def c69tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3fc0f0e300fc03f20c33403cd000c8000e
noncomputable def c69t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4081) c69tl c69tr
noncomputable def c69S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 2 3 2 0xc0), c69t⟩
theorem c69tl_closed : every (GhostNGram.checkLocal c69M c69S 2) c69tl.values = true := by
  decide +kernel
theorem c69tr_closed : every (GhostNGram.checkLocal c69M c69S 2) c69tr.values = true := by
  decide +kernel
theorem c69t_closed : every (GhostNGram.checkLocal c69M c69S 2) c69t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4081) c69tl c69tr (by decide +kernel) c69tl_closed c69tr_closed
noncomputable def c69 : VerifiedNonhalting4 := ⟨c69M,
  GhostNGram.check_neverHalts c69M c69S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c69t_closed)⟩
noncomputable def c70M : Machine 4 := unpackMachine4 1291596577
noncomputable def c70t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3c30e003c0f2333403200383f130c40f13030030f0c00f03330c0d
noncomputable def c70S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c70t⟩
theorem c70t_closed : every (GhostNGram.checkLocal c70M c70S 1) c70t.values = true := by
  decide +kernel
noncomputable def c70 : VerifiedNonhalting4 := ⟨c70M,
  GhostNGram.check_neverHalts c70M c70S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c70t_closed)⟩
noncomputable def c71M : Machine 4 := unpackMachine4 2571596577
noncomputable def c71t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f33340320038c3100c3c3030300f1
noncomputable def c71S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c71t⟩
theorem c71t_closed : every (GhostNGram.checkLocal c71M c71S 1) c71t.values = true := by
  decide +kernel
noncomputable def c71 : VerifiedNonhalting4 := ⟨c71M,
  GhostNGram.check_neverHalts c71M c71S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c71t_closed)⟩
noncomputable def c72M : Machine 4 := unpackMachine4 3851596577
noncomputable def c72t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c30f00c80f200380f13034c0c00c3c3030c4ccd
noncomputable def c72S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c72t⟩
theorem c72t_closed : every (GhostNGram.checkLocal c72M c72S 1) c72t.values = true := by
  decide +kernel
noncomputable def c72 : VerifiedNonhalting4 := ⟨c72M,
  GhostNGram.check_neverHalts c72M c72S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c72t_closed)⟩
noncomputable def c73M : Machine 4 := unpackMachine4 7691596577
noncomputable def c73tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3c0c0c0c4fff03f3c0f3f00c030f3303fcc00c30000c0f0303f0c0f0f0
noncomputable def c73tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc3c0f0f000c80c32000383ccd0cf3400f10ccc43f310c3343fcd
noncomputable def c73t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15409) c73tl c73tr
noncomputable def c73S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c73t⟩
theorem c73tl_closed : every (GhostNGram.checkLocal c73M c73S 2) c73tl.values = true := by
  decide +kernel
theorem c73tr_closed : every (GhostNGram.checkLocal c73M c73S 2) c73tr.values = true := by
  decide +kernel
theorem c73t_closed : every (GhostNGram.checkLocal c73M c73S 2) c73t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15409) c73tl c73tr (by decide +kernel) c73tl_closed c73tr_closed
noncomputable def c73 : VerifiedNonhalting4 := ⟨c73M,
  GhostNGram.check_neverHalts c73M c73S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c73t_closed)⟩
noncomputable def c74M : Machine 4 := unpackMachine4 10251596577
noncomputable def c74tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cccff33c0c3c33f0cf3c3ff000c3c30fcc0c0c
noncomputable def c74tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3334ff13034f0d03c70f1f0c4f31fcc4cf1
noncomputable def c74tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3121) c74tll c74tlr
noncomputable def c74trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33f20038332cccb0f2c0c8c323f37fcd00cbc32
noncomputable def c74trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc3c30fcc3cf0ffc3800f303bc0e3c3b00f
noncomputable def c74tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12302) c74trl c74trr
noncomputable def c74t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c74tl c74tr
noncomputable def c74S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c74t⟩
theorem c74tll_closed : every (GhostNGram.checkLocal c74M c74S 1) c74tll.values = true := by
  decide +kernel
theorem c74tlr_closed : every (GhostNGram.checkLocal c74M c74S 1) c74tlr.values = true := by
  decide +kernel
theorem c74tl_closed : every (GhostNGram.checkLocal c74M c74S 1) c74tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3121) c74tll c74tlr (by decide +kernel) c74tll_closed c74tlr_closed
theorem c74trl_closed : every (GhostNGram.checkLocal c74M c74S 1) c74trl.values = true := by
  decide +kernel
theorem c74trr_closed : every (GhostNGram.checkLocal c74M c74S 1) c74trr.values = true := by
  decide +kernel
theorem c74tr_closed : every (GhostNGram.checkLocal c74M c74S 1) c74tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12302) c74trl c74trr (by decide +kernel) c74trl_closed c74trr_closed
theorem c74t_closed : every (GhostNGram.checkLocal c74M c74S 1) c74t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c74tl c74tr (by decide +kernel) c74tl_closed c74tr_closed
noncomputable def c74 : VerifiedNonhalting4 := ⟨c74M,
  GhostNGram.check_neverHalts c74M c74S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c74t_closed)⟩
noncomputable def c75M : Machine 4 := unpackMachine4 15371596577
noncomputable def c75t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xccfcc0e0cfc00e00cb032c038cf103c70f1f030030f0c0c0c30c4ccd
noncomputable def c75S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c75t⟩
theorem c75t_closed : every (GhostNGram.checkLocal c75M c75S 1) c75t.values = true := by
  decide +kernel
noncomputable def c75 : VerifiedNonhalting4 := ⟨c75M,
  GhostNGram.check_neverHalts c75M c75S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c75t_closed)⟩
noncomputable def c76M : Machine 4 := unpackMachine4 16651596577
noncomputable def c76tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccd03c7c0d3334c3100c3c303033c31
noncomputable def c76tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3ff0fc33f3cfc00ef0c8cf2f3c8c3f
noncomputable def c76t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c76tl c76tr
noncomputable def c76S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c76t⟩
theorem c76tl_closed : every (GhostNGram.checkLocal c76M c76S 1) c76tl.values = true := by
  decide +kernel
theorem c76tr_closed : every (GhostNGram.checkLocal c76M c76S 1) c76tr.values = true := by
  decide +kernel
theorem c76t_closed : every (GhostNGram.checkLocal c76M c76S 1) c76t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c76tl c76tr (by decide +kernel) c76tl_closed c76tr_closed
noncomputable def c76 : VerifiedNonhalting4 := ⟨c76M,
  GhostNGram.check_neverHalts c76M c76S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c76t_closed)⟩
noncomputable def c77M : Machine 4 := unpackMachine4 20491596577
noncomputable def c77tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfcf0003c0f0f0033c0f330000c0f0303f0c0ff30
noncomputable def c77tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f310c0c43c310ccc430cc3ffc0300c0f0303ccc
noncomputable def c77tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62448) c77tll c77tlr
noncomputable def c77trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3fcd0c3343ccd0cf34330d00fc4300d0f0343f0d
noncomputable def c77trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf3f000fc0c3f00cfc000e030c800f2033c8030e
noncomputable def c77tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50) c77trl c77trr
noncomputable def c77t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c77tl c77tr
noncomputable def c77S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c77t⟩
theorem c77tll_closed : every (GhostNGram.checkLocal c77M c77S 2) c77tll.values = true := by
  decide +kernel
theorem c77tlr_closed : every (GhostNGram.checkLocal c77M c77S 2) c77tlr.values = true := by
  decide +kernel
theorem c77tl_closed : every (GhostNGram.checkLocal c77M c77S 2) c77tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62448) c77tll c77tlr (by decide +kernel) c77tll_closed c77tlr_closed
theorem c77trl_closed : every (GhostNGram.checkLocal c77M c77S 2) c77trl.values = true := by
  decide +kernel
theorem c77trr_closed : every (GhostNGram.checkLocal c77M c77S 2) c77trr.values = true := by
  decide +kernel
theorem c77tr_closed : every (GhostNGram.checkLocal c77M c77S 2) c77tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50) c77trl c77trr (by decide +kernel) c77trl_closed c77trr_closed
theorem c77t_closed : every (GhostNGram.checkLocal c77M c77S 2) c77t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c77tl c77tr (by decide +kernel) c77tl_closed c77tr_closed
noncomputable def c77 : VerifiedNonhalting4 := ⟨c77M,
  GhostNGram.check_neverHalts c77M c77S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c77t_closed)⟩
noncomputable def c78M : Machine 4 := unpackMachine4 21771596577
noncomputable def c78tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c30c0cf033cf000c3c30fcc3ff0
noncomputable def c78tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc70f133c4f31f333fcc30c40f1
noncomputable def c78tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16140) c78tll c78tlr
noncomputable def c78trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3c8332ccc80323c34ccd3f37032
noncomputable def c78trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xccff03f0cfcf0e003b00e303803f
noncomputable def c78tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c78trl c78trr
noncomputable def c78t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c78tl c78tr
noncomputable def c78S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c78t⟩
theorem c78tll_closed : every (GhostNGram.checkLocal c78M c78S 1) c78tll.values = true := by
  decide +kernel
theorem c78tlr_closed : every (GhostNGram.checkLocal c78M c78S 1) c78tlr.values = true := by
  decide +kernel
theorem c78tl_closed : every (GhostNGram.checkLocal c78M c78S 1) c78tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16140) c78tll c78tlr (by decide +kernel) c78tll_closed c78tlr_closed
theorem c78trl_closed : every (GhostNGram.checkLocal c78M c78S 1) c78trl.values = true := by
  decide +kernel
theorem c78trr_closed : every (GhostNGram.checkLocal c78M c78S 1) c78trr.values = true := by
  decide +kernel
theorem c78tr_closed : every (GhostNGram.checkLocal c78M c78S 1) c78tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c78trl c78trr (by decide +kernel) c78trl_closed c78trr_closed
theorem c78t_closed : every (GhostNGram.checkLocal c78M c78S 1) c78t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c78tl c78tr (by decide +kernel) c78tl_closed c78tr_closed
noncomputable def c78 : VerifiedNonhalting4 := ⟨c78M,
  GhostNGram.check_neverHalts c78M c78S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c78t_closed)⟩
noncomputable def c79M : Machine 4 := unpackMachine4 23051596577
noncomputable def c79tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cccff33c0c3c33f0cf3c3ff000c3c30fcc0c0c
noncomputable def c79tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3337c0d3c37f0d33c4ff13cc40f1c3c4c0d
noncomputable def c79tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3121) c79tll c79tlr
noncomputable def c79trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x38cf20fcb3f2ccc80f200cb0320ccb0f2
noncomputable def c79trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xccff03f30fc33f033b0ce303830e3c3803f
noncomputable def c79tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12302) c79trl c79trr
noncomputable def c79t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c79tl c79tr
noncomputable def c79S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c79t⟩
theorem c79tll_closed : every (GhostNGram.checkLocal c79M c79S 1) c79tll.values = true := by
  decide +kernel
theorem c79tlr_closed : every (GhostNGram.checkLocal c79M c79S 1) c79tlr.values = true := by
  decide +kernel
theorem c79tl_closed : every (GhostNGram.checkLocal c79M c79S 1) c79tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3121) c79tll c79tlr (by decide +kernel) c79tll_closed c79tlr_closed
theorem c79trl_closed : every (GhostNGram.checkLocal c79M c79S 1) c79trl.values = true := by
  decide +kernel
theorem c79trr_closed : every (GhostNGram.checkLocal c79M c79S 1) c79trr.values = true := by
  decide +kernel
theorem c79tr_closed : every (GhostNGram.checkLocal c79M c79S 1) c79tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12302) c79trl c79trr (by decide +kernel) c79trl_closed c79trr_closed
theorem c79t_closed : every (GhostNGram.checkLocal c79M c79S 1) c79t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c79tl c79tr (by decide +kernel) c79tl_closed c79tr_closed
noncomputable def c79 : VerifiedNonhalting4 := ⟨c79M,
  GhostNGram.check_neverHalts c79M c79S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c79t_closed)⟩
noncomputable def c80M : Machine 4 := unpackMachine4 1291676577
noncomputable def c80tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf130c40f1c3c7c0c00c3c3030300cc
noncomputable def c80tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33cfc038c0e0f3f33200cb0320cc800e
noncomputable def c80t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c80tl c80tr
noncomputable def c80S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c80t⟩
theorem c80tl_closed : every (GhostNGram.checkLocal c80M c80S 1) c80tl.values = true := by
  decide +kernel
theorem c80tr_closed : every (GhostNGram.checkLocal c80M c80S 1) c80tr.values = true := by
  decide +kernel
theorem c80t_closed : every (GhostNGram.checkLocal c80M c80S 1) c80t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c80tl c80tr (by decide +kernel) c80tl_closed c80tr_closed
noncomputable def c80 : VerifiedNonhalting4 := ⟨c80M,
  GhostNGram.check_neverHalts c80M c80S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c80t_closed)⟩
noncomputable def c81M : Machine 4 := unpackMachine4 3851676577
noncomputable def c81t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3c03200380ce30c40f100c3c303030cfd
noncomputable def c81S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c81t⟩
theorem c81t_closed : every (GhostNGram.checkLocal c81M c81S 1) c81t.values = true := by
  decide +kernel
noncomputable def c81 : VerifiedNonhalting4 := ⟨c81M,
  GhostNGram.check_neverHalts c81M c81S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c81t_closed)⟩
noncomputable def c82M : Machine 4 := unpackMachine4 10251676577
noncomputable def c82tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c4c3103c70f1f033ccc00c3c303033fcc
noncomputable def c82tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3323ff4032c0c8cfd3fc7ff130f7cfd
noncomputable def c82tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c82tll c82tlr
noncomputable def c82trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf03800ec038c0ec3c83f23ccbf3203cb3f2
noncomputable def c82trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcf0f3f3cf3f3c0cfcc38f0efc3b0cf
noncomputable def c82tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 782) c82trl c82trr
noncomputable def c82t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c82tl c82tr
noncomputable def c82S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c82t⟩
theorem c82tll_closed : every (GhostNGram.checkLocal c82M c82S 1) c82tll.values = true := by
  decide +kernel
theorem c82tlr_closed : every (GhostNGram.checkLocal c82M c82S 1) c82tlr.values = true := by
  decide +kernel
theorem c82tl_closed : every (GhostNGram.checkLocal c82M c82S 1) c82tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c82tll c82tlr (by decide +kernel) c82tll_closed c82tlr_closed
theorem c82trl_closed : every (GhostNGram.checkLocal c82M c82S 1) c82trl.values = true := by
  decide +kernel
theorem c82trr_closed : every (GhostNGram.checkLocal c82M c82S 1) c82trr.values = true := by
  decide +kernel
theorem c82tr_closed : every (GhostNGram.checkLocal c82M c82S 1) c82tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 782) c82trl c82trr (by decide +kernel) c82trl_closed c82trr_closed
theorem c82t_closed : every (GhostNGram.checkLocal c82M c82S 1) c82t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c82tl c82tr (by decide +kernel) c82tl_closed c82tr_closed
noncomputable def c82 : VerifiedNonhalting4 := ⟨c82M,
  GhostNGram.check_neverHalts c82M c82S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c82t_closed)⟩
noncomputable def c83M : Machine 4 := unpackMachine4 14091676577
noncomputable def c83t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fc3ff003803203c830e30f4c3103c4c0c00c3c303330cfd
noncomputable def c83S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c83t⟩
theorem c83t_closed : every (GhostNGram.checkLocal c83M c83S 1) c83t.values = true := by
  decide +kernel
noncomputable def c83 : VerifiedNonhalting4 := ⟨c83M,
  GhostNGram.check_neverHalts c83M c83S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c83t_closed)⟩
noncomputable def c84M : Machine 4 := unpackMachine4 15371676577
noncomputable def c84t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff33f40320038c3100c3c3030300f1
noncomputable def c84S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c84t⟩
theorem c84t_closed : every (GhostNGram.checkLocal c84M c84S 1) c84t.values = true := by
  decide +kernel
noncomputable def c84 : VerifiedNonhalting4 := ⟨c84M,
  GhostNGram.check_neverHalts c84M c84S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c84t_closed)⟩
noncomputable def c85M : Machine 4 := unpackMachine4 16651676577
noncomputable def c85t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ffcfff00e00c800e33380f1c3c4c0c00c3c3030c4cfd
noncomputable def c85S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c85t⟩
theorem c85t_closed : every (GhostNGram.checkLocal c85M c85S 1) c85t.values = true := by
  decide +kernel
noncomputable def c85 : VerifiedNonhalting4 := ⟨c85M,
  GhostNGram.check_neverHalts c85M c85S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c85t_closed)⟩
noncomputable def c86M : Machine 4 := unpackMachine4 20491676577
noncomputable def c86tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f13f30c3103c4c0c00c3c300fc0ccc
noncomputable def c86tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff003830e03fc0f233f4ffd00c83f2
noncomputable def c86t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c86tl c86tr
noncomputable def c86S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c86t⟩
theorem c86tl_closed : every (GhostNGram.checkLocal c86M c86S 1) c86tl.values = true := by
  decide +kernel
theorem c86tr_closed : every (GhostNGram.checkLocal c86M c86S 1) c86tr.values = true := by
  decide +kernel
theorem c86t_closed : every (GhostNGram.checkLocal c86M c86S 1) c86t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c86tl c86tr (by decide +kernel) c86tl_closed c86tr_closed
noncomputable def c86 : VerifiedNonhalting4 := ⟨c86M,
  GhostNGram.check_neverHalts c86M c86S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c86t_closed)⟩
noncomputable def c87M : Machine 4 := unpackMachine4 21771676577
noncomputable def c87tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3d30c40f10fc4ccc00c3c303030fcc
noncomputable def c87tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffc30e03fc3f23ff403203c800e
noncomputable def c87t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c87tl c87tr
noncomputable def c87S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c87t⟩
theorem c87tl_closed : every (GhostNGram.checkLocal c87M c87S 1) c87tl.values = true := by
  decide +kernel
theorem c87tr_closed : every (GhostNGram.checkLocal c87M c87S 1) c87tr.values = true := by
  decide +kernel
theorem c87t_closed : every (GhostNGram.checkLocal c87M c87S 1) c87t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c87tl c87tr (by decide +kernel) c87tl_closed c87tr_closed
noncomputable def c87 : VerifiedNonhalting4 := ⟨c87M,
  GhostNGram.check_neverHalts c87M c87S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c87t_closed)⟩
noncomputable def c88M : Machine 4 := unpackMachine4 23051676577
noncomputable def c88t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xe0ffcffd00c83f230c40f100c3c303030cfd
noncomputable def c88S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c88t⟩
theorem c88t_closed : every (GhostNGram.checkLocal c88M c88S 1) c88t.values = true := by
  decide +kernel
noncomputable def c88 : VerifiedNonhalting4 := ⟨c88M,
  GhostNGram.check_neverHalts c88M c88S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c88t_closed)⟩
noncomputable def c89M : Machine 4 := unpackMachine4 139892577
noncomputable def c89tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x20d300037150000000ca040006697281000aecd11701068dcacc8000aacd11720d30000281041aa52b3200002b34bc00000ecd2f00002800040c00000000601a628000180041a01bb260106b94acc8
noncomputable def c89tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x1068dd9953041aa56654c106b9599530020ecd1a8800800006a20020acd1a8810680003030000002205a0d90dca565836401b95960d9294a5650020e5668d40080dd9a358364e5295940006688816
noncomputable def c89t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2190842421) c89tl c89tr
noncomputable def c89S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x3765caca9597668acd00370dca7294a5280018000), (unpackWindows 4 3 5 0x2008360d30000), c89t⟩
theorem c89tl_closed : every (GhostNGram.checkLocal c89M c89S 2) c89tl.values = true := by
  decide +kernel
theorem c89tr_closed : every (GhostNGram.checkLocal c89M c89S 2) c89tr.values = true := by
  decide +kernel
theorem c89t_closed : every (GhostNGram.checkLocal c89M c89S 2) c89t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2190842421) c89tl c89tr (by decide +kernel) c89tl_closed c89tr_closed
noncomputable def c89 : VerifiedNonhalting4 := ⟨c89M,
  GhostNGram.check_neverHalts c89M c89S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c89t_closed)⟩
noncomputable def c90M : Machine 4 := unpackMachine4 139908577
noncomputable def c90tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3230cb00d03370cdc0c40f100c0c3030330f1
noncomputable def c90tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf30cc03f00ccc3fcc800e0ccb3323ccb00e
noncomputable def c90t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c90tl c90tr
noncomputable def c90S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c90t⟩
theorem c90tl_closed : every (GhostNGram.checkLocal c90M c90S 1) c90tl.values = true := by
  decide +kernel
theorem c90tr_closed : every (GhostNGram.checkLocal c90M c90S 1) c90tr.values = true := by
  decide +kernel
theorem c90t_closed : every (GhostNGram.checkLocal c90M c90S 1) c90t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c90tl c90tr (by decide +kernel) c90tl_closed c90tr_closed
noncomputable def c90 : VerifiedNonhalting4 := ⟨c90M,
  GhostNGram.check_neverHalts c90M c90S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c90t_closed)⟩
noncomputable def c91M : Machine 4 := unpackMachine4 139916577
noncomputable def c91t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf030c0f303c0380320038c0303340f1c3c4c0c00c0c30c0c70cd
noncomputable def c91S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c91t⟩
theorem c91t_closed : every (GhostNGram.checkLocal c91M c91S 1) c91t.values = true := by
  decide +kernel
noncomputable def c91 : VerifiedNonhalting4 := ⟨c91M,
  GhostNGram.check_neverHalts c91M c91S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c91t_closed)⟩
noncomputable def c92M : Machine 4 := unpackMachine4 139996577
noncomputable def c92t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfc30f0f3c3c0380320038c0303f40f1c3c4c0c00c0c30c0c70fd
noncomputable def c92S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c92t⟩
theorem c92t_closed : every (GhostNGram.checkLocal c92M c92S 1) c92t.values = true := by
  decide +kernel
noncomputable def c92 : VerifiedNonhalting4 := ⟨c92M,
  GhostNGram.check_neverHalts c92M c92S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c92t_closed)⟩
noncomputable def c93M : Machine 4 := unpackMachine4 715892577
noncomputable def c93tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf10c030030c03c30f3f0000c0f0303c3c0fff0
noncomputable def c93tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfccc30330cccc0c320cf343fcd000c8000e
noncomputable def c93t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12493) c93tl c93tr
noncomputable def c93S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcf0fc300), (unpackWindows 2 3 2 0xc0), c93t⟩
theorem c93tl_closed : every (GhostNGram.checkLocal c93M c93S 2) c93tl.values = true := by
  decide +kernel
theorem c93tr_closed : every (GhostNGram.checkLocal c93M c93S 2) c93tr.values = true := by
  decide +kernel
theorem c93t_closed : every (GhostNGram.checkLocal c93M c93S 2) c93t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12493) c93tl c93tr (by decide +kernel) c93tl_closed c93tr_closed
noncomputable def c93 : VerifiedNonhalting4 := ⟨c93M,
  GhostNGram.check_neverHalts c93M c93S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c93t_closed)⟩
noncomputable def c94M : Machine 4 := unpackMachine4 715988577
noncomputable def c94t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30cc00e03383ce03c4cfd00c3c303030032
noncomputable def c94S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c94t⟩
theorem c94t_closed : every (GhostNGram.checkLocal c94M c94S 1) c94t.values = true := by
  decide +kernel
noncomputable def c94 : VerifiedNonhalting4 := ⟨c94M,
  GhostNGram.check_neverHalts c94M c94S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c94t_closed)⟩
noncomputable def c95M : Machine 4 := unpackMachine4 779892577
noncomputable def c95t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc0cc30f300038003200cc80c0e3c034f031003c4300c000c3f0300cc30f0cd
noncomputable def c95S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 3 3 2 0xf0c0), c95t⟩
theorem c95t_closed : every (GhostNGram.checkLocal c95M c95S 2) c95t.values = true := by
  decide +kernel
noncomputable def c95 : VerifiedNonhalting4 := ⟨c95M,
  GhostNGram.check_neverHalts c95M c95S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c95t_closed)⟩
noncomputable def c96M : Machine 4 := unpackMachine4 779988577
noncomputable def c96tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x32c3c4cfdf3f7c3100c3c3030300f1
noncomputable def c96tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30ccfceff383cec0380cec33b3ce
noncomputable def c96t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 14) c96tl c96tr
noncomputable def c96S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c96t⟩
theorem c96tl_closed : every (GhostNGram.checkLocal c96M c96S 1) c96tl.values = true := by
  decide +kernel
theorem c96tr_closed : every (GhostNGram.checkLocal c96M c96S 1) c96tr.values = true := by
  decide +kernel
theorem c96t_closed : every (GhostNGram.checkLocal c96M c96S 1) c96t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 14) c96tl c96tr (by decide +kernel) c96tl_closed c96tr_closed
noncomputable def c96 : VerifiedNonhalting4 := ⟨c96M,
  GhostNGram.check_neverHalts c96M c96S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c96t_closed)⟩
noncomputable def c97M : Machine 4 := unpackMachine4 1099892577
noncomputable def c97t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33ccff330cc3320038f330f340f10334c0c00c03303c30032
noncomputable def c97S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c97t⟩
theorem c97t_closed : every (GhostNGram.checkLocal c97M c97S 1) c97t.values = true := by
  decide +kernel
noncomputable def c97 : VerifiedNonhalting4 := ⟨c97M,
  GhostNGram.check_neverHalts c97M c97S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c97t_closed)⟩
noncomputable def c98M : Machine 4 := unpackMachine4 1099916577
noncomputable def c98t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33ccff30ccc00e30ccf3300c80cd0f34f0c00c0c0c03c4332
noncomputable def c98S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c98t⟩
theorem c98t_closed : every (GhostNGram.checkLocal c98M c98S 1) c98t.values = true := by
  decide +kernel
noncomputable def c98 : VerifiedNonhalting4 := ⟨c98M,
  GhostNGram.check_neverHalts c98M c98S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c98t_closed)⟩
noncomputable def c99M : Machine 4 := unpackMachine4 460748577
noncomputable def c99tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3c4f31fcc40f1303033100c0cf0f3c3331
noncomputable def c99tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc30cccef3380c300c800ecff4ffdfff700e
noncomputable def c99t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c99tl c99tr
noncomputable def c99S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c99t⟩
theorem c99tl_closed : every (GhostNGram.checkLocal c99M c99S 1) c99tl.values = true := by
  decide +kernel
theorem c99tr_closed : every (GhostNGram.checkLocal c99M c99S 1) c99tr.values = true := by
  decide +kernel
theorem c99t_closed : every (GhostNGram.checkLocal c99M c99S 1) c99t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c99tl c99tr (by decide +kernel) c99tl_closed c99tr_closed
noncomputable def c99 : VerifiedNonhalting4 := ⟨c99M,
  GhostNGram.check_neverHalts c99M c99S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c99t_closed)⟩
noncomputable def c100M : Machine 4 := unpackMachine4 141348577
noncomputable def c100t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc302030800e00c40f100c0c3030300cd
noncomputable def c100S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c100t⟩
theorem c100t_closed : every (GhostNGram.checkLocal c100M c100S 1) c100t.values = true := by
  decide +kernel
noncomputable def c100 : VerifiedNonhalting4 := ⟨c100M,
  GhostNGram.check_neverHalts c100M c100S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c100t_closed)⟩
noncomputable def c101M : Machine 4 := unpackMachine4 142948577
noncomputable def c101tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x332c3c40cdc33403100c0c3030300f1
noncomputable def c101tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3003c03bc0e000fcf23ccbf3233c800e
noncomputable def c101t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c101tl c101tr
noncomputable def c101S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c101t⟩
theorem c101tl_closed : every (GhostNGram.checkLocal c101M c101S 1) c101tl.values = true := by
  decide +kernel
theorem c101tr_closed : every (GhostNGram.checkLocal c101M c101S 1) c101tr.values = true := by
  decide +kernel
theorem c101t_closed : every (GhostNGram.checkLocal c101M c101S 1) c101t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c101tl c101tr (by decide +kernel) c101tl_closed c101tr_closed
noncomputable def c101 : VerifiedNonhalting4 := ⟨c101M,
  GhostNGram.check_neverHalts c101M c101S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c101t_closed)⟩
noncomputable def c102M : Machine 4 := unpackMachine4 205172577
noncomputable def c102t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xc0c0c0e0000c00c2003340002000380cf1000c400f10c03000300c0c003300cc30000d
noncomputable def c102S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 1 3 2 0x0), c102t⟩
theorem c102t_closed : every (GhostNGram.checkLocal c102M c102S 2) c102t.values = true := by
  decide +kernel
noncomputable def c102 : VerifiedNonhalting4 := ⟨c102M,
  GhostNGram.check_neverHalts c102M c102S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c102t_closed)⟩
noncomputable def c103M : Machine 4 := unpackMachine4 205188577
noncomputable def c103t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0020c0800e00c40f100c0c3030300cd
noncomputable def c103S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c103t⟩
theorem c103t_closed : every (GhostNGram.checkLocal c103M c103S 1) c103t.values = true := by
  decide +kernel
noncomputable def c103 : VerifiedNonhalting4 := ⟨c103M,
  GhostNGram.check_neverHalts c103M c103S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c103t_closed)⟩
noncomputable def c104M : Machine 4 := unpackMachine4 205196577
noncomputable def c104t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc30300080c200380f10034c0c00c0c3000c40cd
noncomputable def c104S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c104t⟩
theorem c104t_closed : every (GhostNGram.checkLocal c104M c104S 1) c104t.values = true := by
  decide +kernel
noncomputable def c104 : VerifiedNonhalting4 := ⟨c104M,
  GhostNGram.check_neverHalts c104M c104S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c104t_closed)⟩
noncomputable def c105M : Machine 4 := unpackMachine4 205260577
noncomputable def c105t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3030c00e03f40020c3803103c4c0c00c0c3033303f1
noncomputable def c105S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c105t⟩
theorem c105t_closed : every (GhostNGram.checkLocal c105M c105S 1) c105t.values = true := by
  decide +kernel
noncomputable def c105 : VerifiedNonhalting4 := ⟨c105M,
  GhostNGram.check_neverHalts c105M c105S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c105t_closed)⟩
noncomputable def c106M : Machine 4 := unpackMachine4 205972577
noncomputable def c106tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc4c0c3c300313cc0cf000c0c300cc0ff0
noncomputable def c106tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3030f0800e000c30203343cd00080c2
noncomputable def c106t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c106tl c106tr
noncomputable def c106S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c106t⟩
theorem c106tl_closed : every (GhostNGram.checkLocal c106M c106S 1) c106tl.values = true := by
  decide +kernel
theorem c106tr_closed : every (GhostNGram.checkLocal c106M c106S 1) c106tr.values = true := by
  decide +kernel
theorem c106t_closed : every (GhostNGram.checkLocal c106M c106S 1) c106t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c106tl c106tr (by decide +kernel) c106tl_closed c106tr_closed
noncomputable def c106 : VerifiedNonhalting4 := ⟨c106M,
  GhostNGram.check_neverHalts c106M c106S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c106t_closed)⟩
noncomputable def c107M : Machine 4 := unpackMachine4 206060577
noncomputable def c107t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3030c00e03f40020c3803103c4c0c00c0c3033303f1
noncomputable def c107S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c107t⟩
theorem c107t_closed : every (GhostNGram.checkLocal c107M c107S 1) c107t.values = true := by
  decide +kernel
noncomputable def c107 : VerifiedNonhalting4 := ⟨c107M,
  GhostNGram.check_neverHalts c107M c107S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c107t_closed)⟩
noncomputable def c108M : Machine 4 := unpackMachine4 206612577
noncomputable def c108t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc0303000380032003c80c0e033c4330c003c40330000c030300c03000cd
noncomputable def c108S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 1 3 2 0x0), c108t⟩
theorem c108t_closed : every (GhostNGram.checkLocal c108M c108S 2) c108t.values = true := by
  decide +kernel
noncomputable def c108 : VerifiedNonhalting4 := ⟨c108M,
  GhostNGram.check_neverHalts c108M c108S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c108t_closed)⟩
noncomputable def c109M : Machine 4 := unpackMachine4 206636577
noncomputable def c109t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0c0f2003800303c40cd00c0c303030032
noncomputable def c109S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c109t⟩
theorem c109t_closed : every (GhostNGram.checkLocal c109M c109S 1) c109t.values = true := by
  decide +kernel
noncomputable def c109 : VerifiedNonhalting4 := ⟨c109M,
  GhostNGram.check_neverHalts c109M c109S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c109t_closed)⟩
noncomputable def c110M : Machine 4 := unpackMachine4 206700577
noncomputable def c110t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0c300c800e0c380f10fc4c0c00c0c3033300fd
noncomputable def c110S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c110t⟩
theorem c110t_closed : every (GhostNGram.checkLocal c110M c110S 1) c110t.values = true := by
  decide +kernel
noncomputable def c110 : VerifiedNonhalting4 := ⟨c110M,
  GhostNGram.check_neverHalts c110M c110S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c110t_closed)⟩
noncomputable def c111M : Machine 4 := unpackMachine4 206708577
noncomputable def c111t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0c30fc800e0c380f103f4c0c00c0c303330032
noncomputable def c111S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c111t⟩
theorem c111t_closed : every (GhostNGram.checkLocal c111M c111S 1) c111t.values = true := by
  decide +kernel
noncomputable def c111 : VerifiedNonhalting4 := ⟨c111M,
  GhostNGram.check_neverHalts c111M c111S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c111t_closed)⟩
noncomputable def c112M : Machine 4 := unpackMachine4 206772577
noncomputable def c112tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30310c030030c03c30f3f0000c0f0303c3c0fff0
noncomputable def c112tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3000c80c320003833cd0fcc400f10c3343fcd
noncomputable def c112t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13105) c112tl c112tr
noncomputable def c112S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcf0fc300), (unpackWindows 2 3 2 0xc0), c112t⟩
theorem c112tl_closed : every (GhostNGram.checkLocal c112M c112S 2) c112tl.values = true := by
  decide +kernel
theorem c112tr_closed : every (GhostNGram.checkLocal c112M c112S 2) c112tr.values = true := by
  decide +kernel
theorem c112t_closed : every (GhostNGram.checkLocal c112M c112S 2) c112t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13105) c112tl c112tr (by decide +kernel) c112tl_closed c112tr_closed
noncomputable def c112 : VerifiedNonhalting4 := ⟨c112M,
  GhostNGram.check_neverHalts c112M c112S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c112t_closed)⟩
noncomputable def c113M : Machine 4 := unpackMachine4 206788577
noncomputable def c113t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3030c032003830e30c40f100c3c303030ccd
noncomputable def c113S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c113t⟩
theorem c113t_closed : every (GhostNGram.checkLocal c113M c113S 1) c113t.values = true := by
  decide +kernel
noncomputable def c113 : VerifiedNonhalting4 := ⟨c113M,
  GhostNGram.check_neverHalts c113M c113S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c113t_closed)⟩
noncomputable def c114M : Machine 4 := unpackMachine4 206852577
noncomputable def c114tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c3cc00f3303cc30f30f0cc000c0f0300c033f0cc
noncomputable def c114tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcc3f7f3f10c3f733f1003c700f10cfc4f3f1
noncomputable def c114tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12337) c114tll c114tlr
noncomputable def c114trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xffccb3f323fccbcf3203ccb0f3233cc83f32
noncomputable def c114trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf030c00033030cf30ec0038330eccc3bf30e
noncomputable def c114tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 14) c114trl c114trr
noncomputable def c114t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50) c114tl c114tr
noncomputable def c114S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c114t⟩
theorem c114tll_closed : every (GhostNGram.checkLocal c114M c114S 2) c114tll.values = true := by
  decide +kernel
theorem c114tlr_closed : every (GhostNGram.checkLocal c114M c114S 2) c114tlr.values = true := by
  decide +kernel
theorem c114tl_closed : every (GhostNGram.checkLocal c114M c114S 2) c114tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12337) c114tll c114tlr (by decide +kernel) c114tll_closed c114tlr_closed
theorem c114trl_closed : every (GhostNGram.checkLocal c114M c114S 2) c114trl.values = true := by
  decide +kernel
theorem c114trr_closed : every (GhostNGram.checkLocal c114M c114S 2) c114trr.values = true := by
  decide +kernel
theorem c114tr_closed : every (GhostNGram.checkLocal c114M c114S 2) c114tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 14) c114trl c114trr (by decide +kernel) c114trl_closed c114trr_closed
theorem c114t_closed : every (GhostNGram.checkLocal c114M c114S 2) c114t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50) c114tl c114tr (by decide +kernel) c114tl_closed c114tr_closed
noncomputable def c114 : VerifiedNonhalting4 := ⟨c114M,
  GhostNGram.check_neverHalts c114M c114S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c114t_closed)⟩
noncomputable def c115M : Machine 4 := unpackMachine4 207364577
noncomputable def c115t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3030c032003830e33300f100c00f030303f1
noncomputable def c115S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c115t⟩
theorem c115t_closed : every (GhostNGram.checkLocal c115M c115S 1) c115t.values = true := by
  decide +kernel
noncomputable def c115 : VerifiedNonhalting4 := ⟨c115M,
  GhostNGram.check_neverHalts c115M c115S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c115t_closed)⟩
noncomputable def c116M : Machine 4 := unpackMachine4 461348577
noncomputable def c116t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc302030800e00c40f100c0c3030300cd
noncomputable def c116S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c116t⟩
theorem c116t_closed : every (GhostNGram.checkLocal c116M c116S 1) c116t.values = true := by
  decide +kernel
noncomputable def c116 : VerifiedNonhalting4 := ⟨c116M,
  GhostNGram.check_neverHalts c116M c116S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c116t_closed)⟩
noncomputable def c117M : Machine 4 := unpackMachine4 717348577
noncomputable def c117t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x330c080c200380f100c0c3030300cd
noncomputable def c117S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c117t⟩
theorem c117t_closed : every (GhostNGram.checkLocal c117M c117S 1) c117t.values = true := by
  decide +kernel
noncomputable def c117 : VerifiedNonhalting4 := ⟨c117M,
  GhostNGram.check_neverHalts c117M c117S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c117t_closed)⟩
noncomputable def c118M : Machine 4 := unpackMachine4 718948577
noncomputable def c118tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x333203370cd0cc80f100c0c3030330f1
noncomputable def c118tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0cfc0e00cc00efcc8cf2f3cb00e
noncomputable def c118t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c118tl c118tr
noncomputable def c118S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c118t⟩
theorem c118tl_closed : every (GhostNGram.checkLocal c118M c118S 1) c118tl.values = true := by
  decide +kernel
theorem c118tr_closed : every (GhostNGram.checkLocal c118M c118S 1) c118tr.values = true := by
  decide +kernel
theorem c118t_closed : every (GhostNGram.checkLocal c118M c118S 1) c118t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c118tl c118tr (by decide +kernel) c118tl_closed c118tr_closed
noncomputable def c118 : VerifiedNonhalting4 := ⟨c118M,
  GhostNGram.check_neverHalts c118M c118S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c118t_closed)⟩
noncomputable def c119M : Machine 4 := unpackMachine4 781332577
noncomputable def c119t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x380033030080302003083031003c4300c000c0f03000c3030cd
noncomputable def c119S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 2 3 2 0xc0), c119t⟩
theorem c119t_closed : every (GhostNGram.checkLocal c119M c119S 2) c119t.values = true := by
  decide +kernel
noncomputable def c119 : VerifiedNonhalting4 := ⟨c119M,
  GhostNGram.check_neverHalts c119M c119S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c119t_closed)⟩
noncomputable def c120M : Machine 4 := unpackMachine4 782292577
noncomputable def c120tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x30c03c30300c3cfc0fff00f030ff303c3c0fc30000c0f0303ccc0fcf0
noncomputable def c120tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcc0c330ff340c020003830cd0f3343f310f0c43331003c433cd
noncomputable def c120t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12337) c120tl c120tr
noncomputable def c120S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c120t⟩
theorem c120tl_closed : every (GhostNGram.checkLocal c120M c120S 2) c120tl.values = true := by
  decide +kernel
theorem c120tr_closed : every (GhostNGram.checkLocal c120M c120S 2) c120tr.values = true := by
  decide +kernel
theorem c120t_closed : every (GhostNGram.checkLocal c120M c120S 2) c120t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12337) c120tl c120tr (by decide +kernel) c120tl_closed c120tr_closed
noncomputable def c120 : VerifiedNonhalting4 := ⟨c120M,
  GhostNGram.check_neverHalts c120M c120S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c120t_closed)⟩
noncomputable def c121M : Machine 4 := unpackMachine4 782932577
noncomputable def c121tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcc3373031003c430cd00c33c30c000c0f0300c0303031
noncomputable def c121tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf00cc000efc0380033fccc8f0f23f0cbfc320cccbf0f2
noncomputable def c121t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3122) c121tl c121tr
noncomputable def c121S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 6 3 2 0xfcfcc3f00), c121t⟩
theorem c121tl_closed : every (GhostNGram.checkLocal c121M c121S 2) c121tl.values = true := by
  decide +kernel
theorem c121tr_closed : every (GhostNGram.checkLocal c121M c121S 2) c121tr.values = true := by
  decide +kernel
theorem c121t_closed : every (GhostNGram.checkLocal c121M c121S 2) c121t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3122) c121tl c121tr (by decide +kernel) c121tl_closed c121tr_closed
noncomputable def c121 : VerifiedNonhalting4 := ⟨c121M,
  GhostNGram.check_neverHalts c121M c121S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c121t_closed)⟩
noncomputable def c122M : Machine 4 := unpackMachine4 783732577
noncomputable def c122tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3c3030310f030fff00c030030c3f3c0ff303c3c0fc30000c0f0303ccc0f3f0
noncomputable def c122tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcc0c3303fc800f200fc8000e0ff343ccd0cf3400f10ccc43f310c3340c32
noncomputable def c122t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15409) c122tl c122tr
noncomputable def c122S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c122t⟩
theorem c122tl_closed : every (GhostNGram.checkLocal c122M c122S 2) c122tl.values = true := by
  decide +kernel
theorem c122tr_closed : every (GhostNGram.checkLocal c122M c122S 2) c122tr.values = true := by
  decide +kernel
theorem c122t_closed : every (GhostNGram.checkLocal c122M c122S 2) c122t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15409) c122tl c122tr (by decide +kernel) c122tl_closed c122tr_closed
noncomputable def c122 : VerifiedNonhalting4 := ⟨c122M,
  GhostNGram.check_neverHalts c122M c122S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c122t_closed)⟩
noncomputable def c123M : Machine 4 := unpackMachine4 783892577
noncomputable def c123tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x303100c300f0c0c030fff0000303c0c3f3c0ff303c3c0fc30000c0f0303ccc0f3f0
noncomputable def c123tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xf3000cc0c33030c83fcd000c8000e0f3343c0d0c33400f10ccc43f310c03433cd
noncomputable def c123t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15409) c123tl c123tr
noncomputable def c123S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c123t⟩
theorem c123tl_closed : every (GhostNGram.checkLocal c123M c123S 2) c123tl.values = true := by
  decide +kernel
theorem c123tr_closed : every (GhostNGram.checkLocal c123M c123S 2) c123tr.values = true := by
  decide +kernel
theorem c123t_closed : every (GhostNGram.checkLocal c123M c123S 2) c123t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15409) c123tl c123tr (by decide +kernel) c123tl_closed c123tr_closed
noncomputable def c123 : VerifiedNonhalting4 := ⟨c123M,
  GhostNGram.check_neverHalts c123M c123S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c123t_closed)⟩
noncomputable def c124M : Machine 4 := unpackMachine4 780868577
noncomputable def c124t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3303ccccd003830e30c40f100c3c303030c0d
noncomputable def c124S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c124t⟩
theorem c124t_closed : every (GhostNGram.checkLocal c124M c124S 1) c124t.values = true := by
  decide +kernel
noncomputable def c124 : VerifiedNonhalting4 := ⟨c124M,
  GhostNGram.check_neverHalts c124M c124S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c124t_closed)⟩
noncomputable def c125M : Machine 4 := unpackMachine4 8460876577
noncomputable def c125tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3c0c0c0c4fff03f3c0f3f00c030f3303fcc00c30000c0f0303f0c0f0f0
noncomputable def c125tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc3c0f0f000380033030cc3ccd0cf3400f10ccc43f310c3343fcd
noncomputable def c125t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15409) c125tl c125tr
noncomputable def c125S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c125t⟩
theorem c125tl_closed : every (GhostNGram.checkLocal c125M c125S 2) c125tl.values = true := by
  decide +kernel
theorem c125tr_closed : every (GhostNGram.checkLocal c125M c125S 2) c125tr.values = true := by
  decide +kernel
theorem c125t_closed : every (GhostNGram.checkLocal c125M c125S 2) c125t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15409) c125tl c125tr (by decide +kernel) c125tl_closed c125tr_closed
noncomputable def c125 : VerifiedNonhalting4 := ⟨c125M,
  GhostNGram.check_neverHalts c125M c125S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c125t_closed)⟩
noncomputable def c126M : Machine 4 := unpackMachine4 21260876577
noncomputable def c126tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfcf0003c0f0f0033c0f330000c0f0303f0c0ff30
noncomputable def c126tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f310c0c43c310ccc430cc3ffc0300c0f0303ccc
noncomputable def c126tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62448) c126tll c126tlr
noncomputable def c126trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3fcd0c3343ccd0cf34330d00fc4300d0f0343f0d
noncomputable def c126trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf3f000fc0c3f00cfc00f300c380033030cc0cf3
noncomputable def c126tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 14) c126trl c126trr
noncomputable def c126t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c126tl c126tr
noncomputable def c126S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c126t⟩
theorem c126tll_closed : every (GhostNGram.checkLocal c126M c126S 2) c126tll.values = true := by
  decide +kernel
theorem c126tlr_closed : every (GhostNGram.checkLocal c126M c126S 2) c126tlr.values = true := by
  decide +kernel
theorem c126tl_closed : every (GhostNGram.checkLocal c126M c126S 2) c126tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62448) c126tll c126tlr (by decide +kernel) c126tll_closed c126tlr_closed
theorem c126trl_closed : every (GhostNGram.checkLocal c126M c126S 2) c126trl.values = true := by
  decide +kernel
theorem c126trr_closed : every (GhostNGram.checkLocal c126M c126S 2) c126trr.values = true := by
  decide +kernel
theorem c126tr_closed : every (GhostNGram.checkLocal c126M c126S 2) c126tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 14) c126trl c126trr (by decide +kernel) c126trl_closed c126trr_closed
theorem c126t_closed : every (GhostNGram.checkLocal c126M c126S 2) c126t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c126tl c126tr (by decide +kernel) c126tl_closed c126tr_closed
noncomputable def c126 : VerifiedNonhalting4 := ⟨c126M,
  GhostNGram.check_neverHalts c126M c126S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c126t_closed)⟩
noncomputable def c127M : Machine 4 := unpackMachine4 8460916577
noncomputable def c127t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0f33f400e00ccc3100c3c3030300f1
noncomputable def c127S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c127t⟩
theorem c127t_closed : every (GhostNGram.checkLocal c127M c127S 1) c127t.values = true := by
  decide +kernel
noncomputable def c127 : VerifiedNonhalting4 := ⟨c127M,
  GhostNGram.check_neverHalts c127M c127S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c127t_closed)⟩
noncomputable def c128M : Machine 4 := unpackMachine4 21260916577
noncomputable def c128tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3d33f7c3103c70f13333ccc00c3c303030c31
noncomputable def c128tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30f3f0fc033f0cc0f3cc38f0e003b00e0c3bf0e
noncomputable def c128t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c128tl c128tr
noncomputable def c128S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c128t⟩
theorem c128tl_closed : every (GhostNGram.checkLocal c128M c128S 1) c128tl.values = true := by
  decide +kernel
theorem c128tr_closed : every (GhostNGram.checkLocal c128M c128S 1) c128tr.values = true := by
  decide +kernel
theorem c128t_closed : every (GhostNGram.checkLocal c128M c128S 1) c128t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c128tl c128tr (by decide +kernel) c128tl_closed c128tr_closed
noncomputable def c128 : VerifiedNonhalting4 := ⟨c128M,
  GhostNGram.check_neverHalts c128M c128S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c128t_closed)⟩
noncomputable def c129M : Machine 4 := unpackMachine4 782372577
noncomputable def c129t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x30cc000e000cc3ffd003c430fd03c08303100f300fcc3ffc000303c0c0f3f00c0303f31
noncomputable def c129S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x3f3c3f00), (unpackWindows 2 3 2 0xc0), c129t⟩
theorem c129t_closed : every (GhostNGram.checkLocal c129M c129S 2) c129t.values = true := by
  decide +kernel
noncomputable def c129 : VerifiedNonhalting4 := ⟨c129M,
  GhostNGram.check_neverHalts c129M c129S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c129t_closed)⟩
noncomputable def c130M : Machine 4 := unpackMachine4 783812577
noncomputable def c130t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xe000cc03f203cc80cf203fc83031003c4300c000c0f03000f3030fd
noncomputable def c130S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 2 3 2 0xc0), c130t⟩
theorem c130t_closed : every (GhostNGram.checkLocal c130M c130S 2) c130t.values = true := by
  decide +kernel
noncomputable def c130 : VerifiedNonhalting4 := ⟨c130M,
  GhostNGram.check_neverHalts c130M c130S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c130t_closed)⟩
noncomputable def c131M : Machine 4 := unpackMachine4 783972577
noncomputable def c131t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xcf300038003300cc83f3d0c3f40f32003c403cc0c0c4300c000c0f03003330333d
noncomputable def c131S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30fc300), (unpackWindows 2 3 2 0xc0), c131t⟩
theorem c131t_closed : every (GhostNGram.checkLocal c131M c131S 2) c131t.values = true := by
  decide +kernel
noncomputable def c131 : VerifiedNonhalting4 := ⟨c131M,
  GhostNGram.check_neverHalts c131M c131S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c131t_closed)⟩
noncomputable def c132M : Machine 4 := unpackMachine4 4620948577
noncomputable def c132t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c00e0f3803330c40f100c3c303030cfd
noncomputable def c132S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c132t⟩
theorem c132t_closed : every (GhostNGram.checkLocal c132M c132S 1) c132t.values = true := by
  decide +kernel
noncomputable def c132 : VerifiedNonhalting4 := ⟨c132M,
  GhostNGram.check_neverHalts c132M c132S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c132t_closed)⟩
noncomputable def c133M : Machine 4 := unpackMachine4 5900948577
noncomputable def c133t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf033c00e0f3803330c40f100c3c303030cfd
noncomputable def c133S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c133t⟩
theorem c133t_closed : every (GhostNGram.checkLocal c133M c133S 1) c133t.values = true := by
  decide +kernel
noncomputable def c133 : VerifiedNonhalting4 := ⟨c133M,
  GhostNGram.check_neverHalts c133M c133S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c133t_closed)⟩
noncomputable def c134M : Machine 4 := unpackMachine4 8460948577
noncomputable def c134tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf033cf0ffc0c0c0cc333000c3030f0c3f30
noncomputable def c134tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30f70f133c4ff130c4f31fc33cccff300f1
noncomputable def c134tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3852) c134tll c134tlr
noncomputable def c134trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf380cec3383cec038c0e33f4ffd0038f0e
noncomputable def c134trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf003c30f033f0f3c0cc333cccf3f3
noncomputable def c134tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 51) c134trl c134trr
noncomputable def c134t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3901) c134tl c134tr
noncomputable def c134S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c134t⟩
theorem c134tll_closed : every (GhostNGram.checkLocal c134M c134S 1) c134tll.values = true := by
  decide +kernel
theorem c134tlr_closed : every (GhostNGram.checkLocal c134M c134S 1) c134tlr.values = true := by
  decide +kernel
theorem c134tl_closed : every (GhostNGram.checkLocal c134M c134S 1) c134tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3852) c134tll c134tlr (by decide +kernel) c134tll_closed c134tlr_closed
theorem c134trl_closed : every (GhostNGram.checkLocal c134M c134S 1) c134trl.values = true := by
  decide +kernel
theorem c134trr_closed : every (GhostNGram.checkLocal c134M c134S 1) c134trr.values = true := by
  decide +kernel
theorem c134tr_closed : every (GhostNGram.checkLocal c134M c134S 1) c134tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 51) c134trl c134trr (by decide +kernel) c134trl_closed c134trr_closed
theorem c134t_closed : every (GhostNGram.checkLocal c134M c134S 1) c134t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3901) c134tl c134tr (by decide +kernel) c134tl_closed c134tr_closed
noncomputable def c134 : VerifiedNonhalting4 := ⟨c134M,
  GhostNGram.check_neverHalts c134M c134S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c134t_closed)⟩
noncomputable def c135M : Machine 4 := unpackMachine4 12300948577
noncomputable def c135tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfd03c70f133c7c0c00c3c303030c31
noncomputable def c135tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfc0cc333cccf3cec038c0e0f38033
noncomputable def c135t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 14) c135tl c135tr
noncomputable def c135S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c135t⟩
theorem c135tl_closed : every (GhostNGram.checkLocal c135M c135S 1) c135tl.values = true := by
  decide +kernel
theorem c135tr_closed : every (GhostNGram.checkLocal c135M c135S 1) c135tr.values = true := by
  decide +kernel
theorem c135t_closed : every (GhostNGram.checkLocal c135M c135S 1) c135t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 14) c135tl c135tr (by decide +kernel) c135tl_closed c135tr_closed
noncomputable def c135 : VerifiedNonhalting4 := ⟨c135M,
  GhostNGram.check_neverHalts c135M c135S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c135t_closed)⟩
noncomputable def c136M : Machine 4 := unpackMachine4 14860948577
noncomputable def c136t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fc00e0f3803330c40f100c3c303030cfd
noncomputable def c136S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c136t⟩
theorem c136t_closed : every (GhostNGram.checkLocal c136M c136S 1) c136t.values = true := by
  decide +kernel
noncomputable def c136 : VerifiedNonhalting4 := ⟨c136M,
  GhostNGram.check_neverHalts c136M c136S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c136t_closed)⟩
noncomputable def c137M : Machine 4 := unpackMachine4 16140948577
noncomputable def c137t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f03fc3ce00380ce00cc0f130f4c0c00c3c3030c4cfd
noncomputable def c137S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c137t⟩
theorem c137t_closed : every (GhostNGram.checkLocal c137M c137S 1) c137t.values = true := by
  decide +kernel
noncomputable def c137 : VerifiedNonhalting4 := ⟨c137M,
  GhostNGram.check_neverHalts c137M c137S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c137t_closed)⟩
noncomputable def c138M : Machine 4 := unpackMachine4 17420948577
noncomputable def c138t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xff00cf0330f3b00e303b3ce33f40f1c3c4c0c00c3c3030c400e
noncomputable def c138S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c138t⟩
theorem c138t_closed : every (GhostNGram.checkLocal c138M c138S 1) c138t.values = true := by
  decide +kernel
noncomputable def c138 : VerifiedNonhalting4 := ⟨c138M,
  GhostNGram.check_neverHalts c138M c138S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c138t_closed)⟩
noncomputable def c139M : Machine 4 := unpackMachine4 18700948577
noncomputable def c139tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3b0f133f7cfd30c7c3100c3c3030300f1
noncomputable def c139tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30fff0ccc3f03fffce0f3b3ce3f38033
noncomputable def c139t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12302) c139tl c139tr
noncomputable def c139S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c139t⟩
theorem c139tl_closed : every (GhostNGram.checkLocal c139M c139S 1) c139tl.values = true := by
  decide +kernel
theorem c139tr_closed : every (GhostNGram.checkLocal c139M c139S 1) c139tr.values = true := by
  decide +kernel
theorem c139t_closed : every (GhostNGram.checkLocal c139M c139S 1) c139t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12302) c139tl c139tr (by decide +kernel) c139tl_closed c139tr_closed
noncomputable def c139 : VerifiedNonhalting4 := ⟨c139M,
  GhostNGram.check_neverHalts c139M c139S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c139t_closed)⟩
noncomputable def c140M : Machine 4 := unpackMachine4 21260948577
noncomputable def c140tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f130f4fcc30c40f10fc0c0c00c3c3003c0ccc
noncomputable def c140tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff0ffc0f30fcc03f03383ce3ff400e0c38033
noncomputable def c140t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c140tl c140tr
noncomputable def c140S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c140t⟩
theorem c140tl_closed : every (GhostNGram.checkLocal c140M c140S 1) c140tl.values = true := by
  decide +kernel
theorem c140tr_closed : every (GhostNGram.checkLocal c140M c140S 1) c140tr.values = true := by
  decide +kernel
theorem c140t_closed : every (GhostNGram.checkLocal c140M c140S 1) c140t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c140tl c140tr (by decide +kernel) c140tl_closed c140tr_closed
noncomputable def c140 : VerifiedNonhalting4 := ⟨c140M,
  GhostNGram.check_neverHalts c140M c140S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c140t_closed)⟩
noncomputable def c141M : Machine 4 := unpackMachine4 22540948577
noncomputable def c141tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30f40f10fc4ccc00c3c303030c31
noncomputable def c141tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc0f300fc3ce003830e0338033
noncomputable def c141t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c141tl c141tr
noncomputable def c141S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c141t⟩
theorem c141tl_closed : every (GhostNGram.checkLocal c141M c141S 1) c141tl.values = true := by
  decide +kernel
theorem c141tr_closed : every (GhostNGram.checkLocal c141M c141S 1) c141tr.values = true := by
  decide +kernel
theorem c141t_closed : every (GhostNGram.checkLocal c141M c141S 1) c141t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c141tl c141tr (by decide +kernel) c141tl_closed c141tr_closed
noncomputable def c141 : VerifiedNonhalting4 := ⟨c141M,
  GhostNGram.check_neverHalts c141M c141S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c141t_closed)⟩
noncomputable def c142M : Machine 4 := unpackMachine4 25100948577
noncomputable def c142t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f303fc00e0f3803330c40f100c3c303030cfd
noncomputable def c142S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c142t⟩
theorem c142t_closed : every (GhostNGram.checkLocal c142M c142S 1) c142t.values = true := by
  decide +kernel
noncomputable def c142 : VerifiedNonhalting4 := ⟨c142M,
  GhostNGram.check_neverHalts c142M c142S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c142t_closed)⟩
noncomputable def c143M : Machine 4 := unpackMachine4 8460956577
noncomputable def c143tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xdbaab872fa000e0d00e5813aab80397a4eaae0002800030c00000000601cb28000180000159e8600002d67a30c
noncomputable def c143tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x16e5813a4d55b9600012340e58003695001c9d572b40004f43281000a36e8d500e580002810000000ca040003755281
noncomputable def c143tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1975323547724) c143tll c143tlr
noncomputable def c143trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x7000059b00013d19c580e580707760397aac1dd80000006716002e9d567940e5806dee90397aacfba40003746716
noncomputable def c143trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x1aacf57dcb700035c372dc9d5570c007006dd2f001d59e966dcb70009d2f72dc9d274bc0006ab9bbb
noncomputable def c143tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1893442971) c143trl c143trr
noncomputable def c143t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1573544764629) c143tl c143tr
noncomputable def c143S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x159e86dd693a02749d57559806d4e9200240018000), (unpackWindows 4 3 5 0x72dc00380e58000), c143t⟩
theorem c143tll_closed : every (GhostNGram.checkLocal c143M c143S 2) c143tll.values = true := by
  decide +kernel
theorem c143tlr_closed : every (GhostNGram.checkLocal c143M c143S 2) c143tlr.values = true := by
  decide +kernel
theorem c143tl_closed : every (GhostNGram.checkLocal c143M c143S 2) c143tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1975323547724) c143tll c143tlr (by decide +kernel) c143tll_closed c143tlr_closed
theorem c143trl_closed : every (GhostNGram.checkLocal c143M c143S 2) c143trl.values = true := by
  decide +kernel
theorem c143trr_closed : every (GhostNGram.checkLocal c143M c143S 2) c143trr.values = true := by
  decide +kernel
theorem c143tr_closed : every (GhostNGram.checkLocal c143M c143S 2) c143tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1893442971) c143trl c143trr (by decide +kernel) c143trl_closed c143trr_closed
theorem c143t_closed : every (GhostNGram.checkLocal c143M c143S 2) c143t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1573544764629) c143tl c143tr (by decide +kernel) c143tl_closed c143tr_closed
noncomputable def c143 : VerifiedNonhalting4 := ⟨c143M,
  GhostNGram.check_neverHalts c143M c143S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c143t_closed)⟩
noncomputable def c144M : Machine 4 := unpackMachine4 21260956577
noncomputable def c144tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f13f30c3103c4c0c00c3c300fc0ccc
noncomputable def c144tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff03cc3f303fc30e33f4ffd0038033
noncomputable def c144t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c144tl c144tr
noncomputable def c144S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c144t⟩
theorem c144tl_closed : every (GhostNGram.checkLocal c144M c144S 1) c144tl.values = true := by
  decide +kernel
theorem c144tr_closed : every (GhostNGram.checkLocal c144M c144S 1) c144tr.values = true := by
  decide +kernel
theorem c144t_closed : every (GhostNGram.checkLocal c144M c144S 1) c144t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c144tl c144tr (by decide +kernel) c144tl_closed c144tr_closed
noncomputable def c144 : VerifiedNonhalting4 := ⟨c144M,
  GhostNGram.check_neverHalts c144M c144S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c144t_closed)⟩
noncomputable def c145M : Machine 4 := unpackMachine4 845172577
noncomputable def c145tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x20d300037150000000ca040005717281000aeae11701068dcaac8000aaae11720d30000281041aa52ab200002ab8bc00000eae2f00002800040c00000000601a628000180041a01baa60106b94aac8
noncomputable def c145tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x83ab86a300200001a8c0082ab86a3041ae5565880005708816041aa5565881068dd5962041a0000c0a0d90dca555836401b95560d9294a5550020e5570d40080dd5c358364e5295540000008816
noncomputable def c145t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2190826549) c145tl c145tr
noncomputable def c145S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0xeae155c0dd572aaa5540370dca7294a5280018000), (unpackWindows 4 3 5 0x2008360d30000), c145t⟩
theorem c145tl_closed : every (GhostNGram.checkLocal c145M c145S 2) c145tl.values = true := by
  decide +kernel
theorem c145tr_closed : every (GhostNGram.checkLocal c145M c145S 2) c145tr.values = true := by
  decide +kernel
theorem c145t_closed : every (GhostNGram.checkLocal c145M c145S 2) c145t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2190826549) c145tl c145tr (by decide +kernel) c145tl_closed c145tr_closed
noncomputable def c145 : VerifiedNonhalting4 := ⟨c145M,
  GhostNGram.check_neverHalts c145M c145S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c145t_closed)⟩
noncomputable def c146M : Machine 4 := unpackMachine4 845188577
noncomputable def c146t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33003b00ecc08c020c08f0203340f1c3c4c0c00c0c30c0c70cd
noncomputable def c146S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c146t⟩
theorem c146t_closed : every (GhostNGram.checkLocal c146M c146S 1) c146t.values = true := by
  decide +kernel
noncomputable def c146 : VerifiedNonhalting4 := ⟨c146M,
  GhostNGram.check_neverHalts c146M c146S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c146t_closed)⟩
noncomputable def c147M : Machine 4 := unpackMachine4 845196577
noncomputable def c147tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc02f00b00d03370cdc0c40f100c0c3030330f1
noncomputable def c147tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfccc333ccccf3300ccc33f30800ec03bc33
noncomputable def c147t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3266) c147tl c147tr
noncomputable def c147S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c147t⟩
theorem c147tl_closed : every (GhostNGram.checkLocal c147M c147S 1) c147tl.values = true := by
  decide +kernel
theorem c147tr_closed : every (GhostNGram.checkLocal c147M c147S 1) c147tr.values = true := by
  decide +kernel
theorem c147t_closed : every (GhostNGram.checkLocal c147M c147S 1) c147t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3266) c147tl c147tr (by decide +kernel) c147tl_closed c147tr_closed
noncomputable def c147 : VerifiedNonhalting4 := ⟨c147M,
  GhostNGram.check_neverHalts c147M c147S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c147t_closed)⟩
noncomputable def c148M : Machine 4 := unpackMachine4 845260577
noncomputable def c148tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fc40fdc3c43f1cfc7cccc0c4c0c00c0c3033300f1
noncomputable def c148tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3c3ccf0e00cf033303830e300800ec03b30e
noncomputable def c148t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c148tl c148tr
noncomputable def c148S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c148t⟩
theorem c148tl_closed : every (GhostNGram.checkLocal c148M c148S 1) c148tl.values = true := by
  decide +kernel
theorem c148tr_closed : every (GhostNGram.checkLocal c148M c148S 1) c148tr.values = true := by
  decide +kernel
theorem c148t_closed : every (GhostNGram.checkLocal c148M c148S 1) c148t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c148tl c148tr (by decide +kernel) c148tl_closed c148tr_closed
noncomputable def c148 : VerifiedNonhalting4 := ⟨c148M,
  GhostNGram.check_neverHalts c148M c148S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c148t_closed)⟩
noncomputable def c149M : Machine 4 := unpackMachine4 845268577
noncomputable def c149t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33003b00ecf08c020f08fc203f40f1c3c4c0c00c0c30c0c70fd
noncomputable def c149S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c149t⟩
theorem c149t_closed : every (GhostNGram.checkLocal c149M c149S 1) c149t.values = true := by
  decide +kernel
noncomputable def c149 : VerifiedNonhalting4 := ⟨c149M,
  GhostNGram.check_neverHalts c149M c149S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c149t_closed)⟩
noncomputable def c150M : Machine 4 := unpackMachine4 846076577
noncomputable def c150tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3b03d300b0f100c0c0c03c403d
noncomputable def c150tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3cf0f333cf033303bc0e00cc0f3
noncomputable def c150t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12302) c150tl c150tr
noncomputable def c150S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c150t⟩
theorem c150tl_closed : every (GhostNGram.checkLocal c150M c150S 1) c150tl.values = true := by
  decide +kernel
theorem c150tr_closed : every (GhostNGram.checkLocal c150M c150S 1) c150tr.values = true := by
  decide +kernel
theorem c150t_closed : every (GhostNGram.checkLocal c150M c150S 1) c150t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12302) c150tl c150tr (by decide +kernel) c150tl_closed c150tr_closed
noncomputable def c150 : VerifiedNonhalting4 := ⟨c150M,
  GhostNGram.check_neverHalts c150M c150S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c150t_closed)⟩
noncomputable def c151M : Machine 4 := unpackMachine4 846612577
noncomputable def c151tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc30c0c030f00c00c303330000c0f03000cc0f330
noncomputable def c151tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcf3340ccd0f33430cd3cc3000f1033c730cd
noncomputable def c151tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13068) c151tll c151tlr
noncomputable def c151trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xecc3c83cf2cf3cb3c32cc0c80c320f0c830f2
noncomputable def c151trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30cccc03300ccf3c0ecc0380c0e0f0380033
noncomputable def c151tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12302) c151trl c151trr
noncomputable def c151t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12338) c151tl c151tr
noncomputable def c151S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c151t⟩
theorem c151tll_closed : every (GhostNGram.checkLocal c151M c151S 2) c151tll.values = true := by
  decide +kernel
theorem c151tlr_closed : every (GhostNGram.checkLocal c151M c151S 2) c151tlr.values = true := by
  decide +kernel
theorem c151tl_closed : every (GhostNGram.checkLocal c151M c151S 2) c151tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13068) c151tll c151tlr (by decide +kernel) c151tll_closed c151tlr_closed
theorem c151trl_closed : every (GhostNGram.checkLocal c151M c151S 2) c151trl.values = true := by
  decide +kernel
theorem c151trr_closed : every (GhostNGram.checkLocal c151M c151S 2) c151trr.values = true := by
  decide +kernel
theorem c151tr_closed : every (GhostNGram.checkLocal c151M c151S 2) c151tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12302) c151trl c151trr (by decide +kernel) c151trl_closed c151trr_closed
theorem c151t_closed : every (GhostNGram.checkLocal c151M c151S 2) c151t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12338) c151tl c151tr (by decide +kernel) c151tl_closed c151tr_closed
noncomputable def c151 : VerifiedNonhalting4 := ⟨c151M,
  GhostNGram.check_neverHalts c151M c151S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c151t_closed)⟩
noncomputable def c152M : Machine 4 := unpackMachine4 846628577
noncomputable def c152t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf300cf0330c3b00e303b30e30cb0f13334c0c00c3c3003c400e
noncomputable def c152S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c152t⟩
theorem c152t_closed : every (GhostNGram.checkLocal c152M c152S 1) c152t.values = true := by
  decide +kernel
noncomputable def c152 : VerifiedNonhalting4 := ⟨c152M,
  GhostNGram.check_neverHalts c152M c152S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c152t_closed)⟩
noncomputable def c153M : Machine 4 := unpackMachine4 846772577
noncomputable def c153t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcc03330003830320c3c80c0e3c034f031003c4300c000c3f0300cc30f0cd
noncomputable def c153S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 3 3 2 0xf0c0), c153t⟩
theorem c153t_closed : every (GhostNGram.checkLocal c153M c153S 2) c153t.values = true := by
  decide +kernel
noncomputable def c153 : VerifiedNonhalting4 := ⟨c153M,
  GhostNGram.check_neverHalts c153M c153S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c153t_closed)⟩
noncomputable def c154M : Machine 4 := unpackMachine4 846788577
noncomputable def c154tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x38ccdf334c32f0c40f100c3c3030330f1
noncomputable def c154tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f300cf03303ccf0e303830ecc3bf0e
noncomputable def c154t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12302) c154tl c154tr
noncomputable def c154S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c154t⟩
theorem c154tl_closed : every (GhostNGram.checkLocal c154M c154S 1) c154tl.values = true := by
  decide +kernel
theorem c154tr_closed : every (GhostNGram.checkLocal c154M c154S 1) c154tr.values = true := by
  decide +kernel
theorem c154t_closed : every (GhostNGram.checkLocal c154M c154S 1) c154t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12302) c154tl c154tr (by decide +kernel) c154tl_closed c154tr_closed
noncomputable def c154 : VerifiedNonhalting4 := ⟨c154M,
  GhostNGram.check_neverHalts c154M c154S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c154t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part148
