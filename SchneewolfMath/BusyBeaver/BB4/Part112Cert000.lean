import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part112
noncomputable def c0M : Machine 4 := unpackMachine4 20622593217
noncomputable def c0t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc03f00c800e03380c10f040f000c0c3000040cd
noncomputable def c0S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c0t⟩
theorem c0t_closed : every (GhostNGram.checkLocal c0M c0S 1) c0t.values = true := by
  decide +kernel
noncomputable def c0 : VerifiedNonhalting4 := ⟨c0M,
  GhostNGram.check_neverHalts c0M c0S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c0t_closed)⟩
noncomputable def c1M : Machine 4 := unpackMachine4 142609217
noncomputable def c1t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x30030c000e00334003200c3800c1033040330000c0303000004000d
noncomputable def c1S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 1 3 2 0x0), c1t⟩
theorem c1t_closed : every (GhostNGram.checkLocal c1M c1S 2) c1t.values = true := by
  decide +kernel
noncomputable def c1 : VerifiedNonhalting4 := ⟨c1M,
  GhostNGram.check_neverHalts c1M c1S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1t_closed)⟩
noncomputable def c2M : Machine 4 := unpackMachine4 142617237
noncomputable def c2tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc10c073013c04c0c00c303030c0001
noncomputable def c2tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3c800ec03803233040cdc3340f2
noncomputable def c2t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12481) c2tl c2tr
noncomputable def c2S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2t⟩
theorem c2tl_closed : every (GhostNGram.checkLocal c2M c2S 1) c2tl.values = true := by
  decide +kernel
theorem c2tr_closed : every (GhostNGram.checkLocal c2M c2S 1) c2tr.values = true := by
  decide +kernel
theorem c2t_closed : every (GhostNGram.checkLocal c2M c2S 1) c2t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12481) c2tl c2tr (by decide +kernel) c2tl_closed c2tr_closed
noncomputable def c2 : VerifiedNonhalting4 := ⟨c2M,
  GhostNGram.check_neverHalts c2M c2S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2t_closed)⟩
noncomputable def c3M : Machine 4 := unpackMachine4 142617257
noncomputable def c3tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c04301cc0400100c0c303033001
noncomputable def c3tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0f20038032c3040cdc3340f2
noncomputable def c3t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c3tl c3tr
noncomputable def c3S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c3t⟩
theorem c3tl_closed : every (GhostNGram.checkLocal c3M c3S 1) c3tl.values = true := by
  decide +kernel
theorem c3tr_closed : every (GhostNGram.checkLocal c3M c3S 1) c3tr.values = true := by
  decide +kernel
theorem c3t_closed : every (GhostNGram.checkLocal c3M c3S 1) c3t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c3tl c3tr (by decide +kernel) c3tl_closed c3tr_closed
noncomputable def c3 : VerifiedNonhalting4 := ⟨c3M,
  GhostNGram.check_neverHalts c3M c3S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3t_closed)⟩
noncomputable def c4M : Machine 4 := unpackMachine4 142617277
noncomputable def c4tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3073013c0400100c0c303030301
noncomputable def c4tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0f2003b03203370cd00c80f2
noncomputable def c4t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12481) c4tl c4tr
noncomputable def c4S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c4t⟩
theorem c4tl_closed : every (GhostNGram.checkLocal c4M c4S 1) c4tl.values = true := by
  decide +kernel
theorem c4tr_closed : every (GhostNGram.checkLocal c4M c4S 1) c4tr.values = true := by
  decide +kernel
theorem c4t_closed : every (GhostNGram.checkLocal c4M c4S 1) c4t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12481) c4tl c4tr (by decide +kernel) c4tl_closed c4tr_closed
noncomputable def c4 : VerifiedNonhalting4 := ⟨c4M,
  GhostNGram.check_neverHalts c4M c4S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4t_closed)⟩
noncomputable def c5M : Machine 4 := unpackMachine4 142617297
noncomputable def c5tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3073013c0400100c0c303030301
noncomputable def c5tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc00c00e000c0f203370cd00cb0f2
noncomputable def c5t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12481) c5tl c5tr
noncomputable def c5S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c5t⟩
theorem c5tl_closed : every (GhostNGram.checkLocal c5M c5S 1) c5tl.values = true := by
  decide +kernel
theorem c5tr_closed : every (GhostNGram.checkLocal c5M c5S 1) c5tr.values = true := by
  decide +kernel
theorem c5t_closed : every (GhostNGram.checkLocal c5M c5S 1) c5t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12481) c5tl c5tr (by decide +kernel) c5tl_closed c5tr_closed
noncomputable def c5 : VerifiedNonhalting4 := ⟨c5M,
  GhostNGram.check_neverHalts c5M c5S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5t_closed)⟩
noncomputable def c6M : Machine 4 := unpackMachine4 142617337
noncomputable def c6t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x38003033403203c80010c0400c00c0c3030300c1
noncomputable def c6S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c6t⟩
theorem c6t_closed : every (GhostNGram.checkLocal c6M c6S 1) c6t.values = true := by
  decide +kernel
noncomputable def c6 : VerifiedNonhalting4 := ⟨c6M,
  GhostNGram.check_neverHalts c6M c6S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c6t_closed)⟩
noncomputable def c7M : Machine 4 := unpackMachine4 142617377
noncomputable def c7t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xe000c0cd00c80f2000430100c0c3030300c1
noncomputable def c7S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c7t⟩
theorem c7t_closed : every (GhostNGram.checkLocal c7M c7S 1) c7t.values = true := by
  decide +kernel
noncomputable def c7 : VerifiedNonhalting4 := ⟨c7M,
  GhostNGram.check_neverHalts c7M c7S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c7t_closed)⟩
noncomputable def c8M : Machine 4 := unpackMachine4 142617457
noncomputable def c8tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f010c073013c0400100c0c3030f3c01
noncomputable def c8tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303cb0f20038032c3040cdc337032
noncomputable def c8t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c8tl c8tr
noncomputable def c8S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c8t⟩
theorem c8tl_closed : every (GhostNGram.checkLocal c8M c8S 1) c8tl.values = true := by
  decide +kernel
theorem c8tr_closed : every (GhostNGram.checkLocal c8M c8S 1) c8tr.values = true := by
  decide +kernel
theorem c8t_closed : every (GhostNGram.checkLocal c8M c8S 1) c8t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c8tl c8tr (by decide +kernel) c8tl_closed c8tr_closed
noncomputable def c8 : VerifiedNonhalting4 := ⟨c8M,
  GhostNGram.check_neverHalts c8M c8S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c8t_closed)⟩
noncomputable def c9M : Machine 4 := unpackMachine4 142617477
noncomputable def c9tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x110ad9d69b8aaea01da6e110a80769b8aaeb675a6e2aba800058c000000006010438000180aace000060110a800058c
noncomputable def c9tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x23100000806abada765cc442b69d9732abad9d65cc442b69da6e2aba80765cc442a01d973110ad9d65cc
noncomputable def c9tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2936376093112) c9tlll c9tllr
noncomputable def c9tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2abada7672d442a01d9cb6abad9d672d442b6759cb61558003b1d231001da0458820003b1d5d56000ec76aba807672d
noncomputable def c9tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x6220eb3ad55755baceb558556eb3ad561558eceb552311675a1048c45a768415d563b3ad558880eceb55
noncomputable def c9tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1171144533805) c9tlrl c9tlrr
noncomputable def c9tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 12801) c9tll c9tlr
noncomputable def c9trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x1755ced3b555d56eb4ed56155bad3b556220eb4ed561558ed3b5585573b3ad558884eceb555d563b4ed558880ed3b55
noncomputable def c9trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x6220000eb697558003ada8556000eb6a155800038262213b4ed5588200003825d560000e08002000060e
noncomputable def c9trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2290776619861) c9trll c9trlr
noncomputable def c9trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x17558ed3ada5d573b3ab6a155ceceada62213b3ab6a155baceada85563b3ab698880eceada5d56eb3ab698883aceada
noncomputable def c9trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x118000100e155ced3ada62213b4eb698883ad3ada62203b4eb69755bad3ada8556eb4eb69755ced3ada
noncomputable def c9trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2290709510874) c9trrl c9trrr
noncomputable def c9tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1603514723034) c9trl c9trr
noncomputable def c9t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1603581832021) c9tl c9tr
noncomputable def c9S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x169daceb00769da6eb4c769cece759c3b380018000), (unpackWindows 10 3 5 0x110ad57562200232155aeab2310c4100020000), c9t⟩
theorem c9tlll_closed : every (GhostNGram.checkLocal c9M c9S 2) c9tlll.values = true := by
  decide +kernel
theorem c9tllr_closed : every (GhostNGram.checkLocal c9M c9S 2) c9tllr.values = true := by
  decide +kernel
theorem c9tll_closed : every (GhostNGram.checkLocal c9M c9S 2) c9tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2936376093112) c9tlll c9tllr (by decide +kernel) c9tlll_closed c9tllr_closed
theorem c9tlrl_closed : every (GhostNGram.checkLocal c9M c9S 2) c9tlrl.values = true := by
  decide +kernel
theorem c9tlrr_closed : every (GhostNGram.checkLocal c9M c9S 2) c9tlrr.values = true := by
  decide +kernel
theorem c9tlr_closed : every (GhostNGram.checkLocal c9M c9S 2) c9tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1171144533805) c9tlrl c9tlrr (by decide +kernel) c9tlrl_closed c9tlrr_closed
theorem c9tl_closed : every (GhostNGram.checkLocal c9M c9S 2) c9tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 12801) c9tll c9tlr (by decide +kernel) c9tll_closed c9tlr_closed
theorem c9trll_closed : every (GhostNGram.checkLocal c9M c9S 2) c9trll.values = true := by
  decide +kernel
theorem c9trlr_closed : every (GhostNGram.checkLocal c9M c9S 2) c9trlr.values = true := by
  decide +kernel
theorem c9trl_closed : every (GhostNGram.checkLocal c9M c9S 2) c9trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2290776619861) c9trll c9trlr (by decide +kernel) c9trll_closed c9trlr_closed
theorem c9trrl_closed : every (GhostNGram.checkLocal c9M c9S 2) c9trrl.values = true := by
  decide +kernel
theorem c9trrr_closed : every (GhostNGram.checkLocal c9M c9S 2) c9trrr.values = true := by
  decide +kernel
theorem c9trr_closed : every (GhostNGram.checkLocal c9M c9S 2) c9trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2290709510874) c9trrl c9trrr (by decide +kernel) c9trrl_closed c9trrr_closed
theorem c9tr_closed : every (GhostNGram.checkLocal c9M c9S 2) c9tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1603514723034) c9trl c9trr (by decide +kernel) c9trl_closed c9trr_closed
theorem c9t_closed : every (GhostNGram.checkLocal c9M c9S 2) c9t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1603581832021) c9tl c9tr (by decide +kernel) c9tl_closed c9tr_closed
noncomputable def c9 : VerifiedNonhalting4 := ⟨c9M,
  GhostNGram.check_neverHalts c9M c9S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c9t_closed)⟩
noncomputable def c10M : Machine 4 := unpackMachine4 142617497
noncomputable def c10tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f010c073013c0400100c0c3030f3001
noncomputable def c10tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c03c3c800e000c032c3040cdc3340f2
noncomputable def c10t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c10tl c10tr
noncomputable def c10S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c10t⟩
theorem c10tl_closed : every (GhostNGram.checkLocal c10M c10S 1) c10tl.values = true := by
  decide +kernel
theorem c10tr_closed : every (GhostNGram.checkLocal c10M c10S 1) c10tr.values = true := by
  decide +kernel
theorem c10t_closed : every (GhostNGram.checkLocal c10M c10S 1) c10t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c10tl c10tr (by decide +kernel) c10tl_closed c10tr_closed
noncomputable def c10 : VerifiedNonhalting4 := ⟨c10M,
  GhostNGram.check_neverHalts c10M c10S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c10t_closed)⟩
noncomputable def c11M : Machine 4 := unpackMachine4 142633217
noncomputable def c11t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30300c800e000c0c100c0c3000040cd
noncomputable def c11S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c11t⟩
theorem c11t_closed : every (GhostNGram.checkLocal c11M c11S 1) c11t.values = true := by
  decide +kernel
noncomputable def c11 : VerifiedNonhalting4 := ⟨c11M,
  GhostNGram.check_neverHalts c11M c11S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c11t_closed)⟩
noncomputable def c12M : Machine 4 := unpackMachine4 24462673217
noncomputable def c12t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3f03fc00e000c3c303040fd00c0c300004032
noncomputable def c12S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c12t⟩
theorem c12t_closed : every (GhostNGram.checkLocal c12M c12S 1) c12t.values = true := by
  decide +kernel
noncomputable def c12 : VerifiedNonhalting4 := ⟨c12M,
  GhostNGram.check_neverHalts c12M c12S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c12t_closed)⟩
noncomputable def c13M : Machine 4 := unpackMachine4 2702689217
noncomputable def c13tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfd03043c100f43f000c0c3003c0001
noncomputable def c13tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c00f033c3ce00c800e0338003
noncomputable def c13t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c13tl c13tr
noncomputable def c13S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c13t⟩
theorem c13tl_closed : every (GhostNGram.checkLocal c13M c13S 1) c13tl.values = true := by
  decide +kernel
theorem c13tr_closed : every (GhostNGram.checkLocal c13M c13S 1) c13tr.values = true := by
  decide +kernel
theorem c13t_closed : every (GhostNGram.checkLocal c13M c13S 1) c13t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c13tl c13tr (by decide +kernel) c13tl_closed c13tr_closed
noncomputable def c13 : VerifiedNonhalting4 := ⟨c13M,
  GhostNGram.check_neverHalts c13M c13S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c13t_closed)⟩
noncomputable def c14M : Machine 4 := unpackMachine4 3982689217
noncomputable def c14t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cf003c0cf0f3800e033800303f40c10f043f000c0c300004032
noncomputable def c14S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c14t⟩
theorem c14t_closed : every (GhostNGram.checkLocal c14M c14S 1) c14t.values = true := by
  decide +kernel
noncomputable def c14 : VerifiedNonhalting4 := ⟨c14M,
  GhostNGram.check_neverHalts c14M c14S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c14t_closed)⟩
noncomputable def c15M : Machine 4 := unpackMachine4 5262689217
noncomputable def c15t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cf003c0cf0f3800e033800303f40c10f043f000c0c300004032
noncomputable def c15S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c15t⟩
theorem c15t_closed : every (GhostNGram.checkLocal c15M c15S 1) c15t.values = true := by
  decide +kernel
noncomputable def c15 : VerifiedNonhalting4 := ⟨c15M,
  GhostNGram.check_neverHalts c15M c15S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c15t_closed)⟩
noncomputable def c16M : Machine 4 := unpackMachine4 7822689217
noncomputable def c16tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3f0400c10330403c1003c003f0000c0303000cc00001
noncomputable def c16tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33c00030030c000f00c3800ce003f400320003803ce
noncomputable def c16t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61) c16tl c16tr
noncomputable def c16S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0x3c3300), (unpackWindows 1 3 2 0x0), c16t⟩
theorem c16tl_closed : every (GhostNGram.checkLocal c16M c16S 2) c16tl.values = true := by
  decide +kernel
theorem c16tr_closed : every (GhostNGram.checkLocal c16M c16S 2) c16tr.values = true := by
  decide +kernel
theorem c16t_closed : every (GhostNGram.checkLocal c16M c16S 2) c16t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61) c16tl c16tr (by decide +kernel) c16tl_closed c16tr_closed
noncomputable def c16 : VerifiedNonhalting4 := ⟨c16M,
  GhostNGram.check_neverHalts c16M c16S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c16t_closed)⟩
noncomputable def c17M : Machine 4 := unpackMachine4 10382689217
noncomputable def c17tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfd00040c10f043f000c0c3033c0ff0
noncomputable def c17tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf000c00f033c0ce00c833200383ce
noncomputable def c17t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c17tl c17tr
noncomputable def c17S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c17t⟩
theorem c17tl_closed : every (GhostNGram.checkLocal c17M c17S 1) c17tl.values = true := by
  decide +kernel
theorem c17tr_closed : every (GhostNGram.checkLocal c17M c17S 1) c17tr.values = true := by
  decide +kernel
theorem c17t_closed : every (GhostNGram.checkLocal c17M c17S 1) c17t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c17tl c17tr (by decide +kernel) c17tl_closed c17tr_closed
noncomputable def c17 : VerifiedNonhalting4 := ⟨c17M,
  GhostNGram.check_neverHalts c17M c17S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c17t_closed)⟩
noncomputable def c18M : Machine 4 := unpackMachine4 11662689217
noncomputable def c18t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3c00f033c00303383ce0c0c0320f040fd000403030c03f0030400e
noncomputable def c18S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c18t⟩
theorem c18t_closed : every (GhostNGram.checkLocal c18M c18S 1) c18t.values = true := by
  decide +kernel
noncomputable def c18 : VerifiedNonhalting4 := ⟨c18M,
  GhostNGram.check_neverHalts c18M c18S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c18t_closed)⟩
noncomputable def c19M : Machine 4 := unpackMachine4 16782689217
noncomputable def c19tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc3f04cfc10030700c103f04c3f00000403f0000c03030c0fc30001
noncomputable def c19tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3ff00ff30f3800033000c300e00f380032003f700fd0003b03ce
noncomputable def c19t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16321) c19tl c19tr
noncomputable def c19S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xccc00), c19t⟩
theorem c19tl_closed : every (GhostNGram.checkLocal c19M c19S 2) c19tl.values = true := by
  decide +kernel
theorem c19tr_closed : every (GhostNGram.checkLocal c19M c19S 2) c19tr.values = true := by
  decide +kernel
theorem c19t_closed : every (GhostNGram.checkLocal c19M c19S 2) c19t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16321) c19tl c19tr (by decide +kernel) c19tl_closed c19tr_closed
noncomputable def c19 : VerifiedNonhalting4 := ⟨c19M,
  GhostNGram.check_neverHalts c19M c19S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c19t_closed)⟩
noncomputable def c20M : Machine 4 := unpackMachine4 18062689217
noncomputable def c20tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3cfc13ff040fc10030700c1c3f07c3f00000403f0000c03030c0fc3c001
noncomputable def c20tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3ff00ff0000cf0030c0fc03cec0f3b0032c03f400320003bc3ce
noncomputable def c20t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 253) c20tl c20tr
noncomputable def c20S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 5 3 2 0xf0fcc00), c20t⟩
theorem c20tl_closed : every (GhostNGram.checkLocal c20M c20S 2) c20tl.values = true := by
  decide +kernel
theorem c20tr_closed : every (GhostNGram.checkLocal c20M c20S 2) c20tr.values = true := by
  decide +kernel
theorem c20t_closed : every (GhostNGram.checkLocal c20M c20S 2) c20t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 253) c20tl c20tr (by decide +kernel) c20tl_closed c20tr_closed
noncomputable def c20 : VerifiedNonhalting4 := ⟨c20M,
  GhostNGram.check_neverHalts c20M c20S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c20t_closed)⟩
noncomputable def c21M : Machine 4 := unpackMachine4 20622689217
noncomputable def c21t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffc03f03fc3ce00380ce000c0fd03043c10fc003030c00f00004032
noncomputable def c21S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c21t⟩
theorem c21t_closed : every (GhostNGram.checkLocal c21M c21S 1) c21t.values = true := by
  decide +kernel
noncomputable def c21 : VerifiedNonhalting4 := ⟨c21M,
  GhostNGram.check_neverHalts c21M c21S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c21t_closed)⟩
noncomputable def c22M : Machine 4 := unpackMachine4 21902689217
noncomputable def c22t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff00fc0ff0f3800e033800303f40c10f043f000c0c300004032
noncomputable def c22S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c22t⟩
theorem c22t_closed : every (GhostNGram.checkLocal c22M c22S 1) c22t.values = true := by
  decide +kernel
noncomputable def c22 : VerifiedNonhalting4 := ⟨c22M,
  GhostNGram.check_neverHalts c22M c22S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c22t_closed)⟩
noncomputable def c23M : Machine 4 := unpackMachine4 24462689217
noncomputable def c23tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff43c100f40fd0fc000100c0c3003c00c1
noncomputable def c23tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff0f0c03f03fc00300380ce0f380c3
noncomputable def c23t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c23tl c23tr
noncomputable def c23S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c23t⟩
theorem c23tl_closed : every (GhostNGram.checkLocal c23M c23S 1) c23tl.values = true := by
  decide +kernel
theorem c23tr_closed : every (GhostNGram.checkLocal c23M c23S 1) c23tr.values = true := by
  decide +kernel
theorem c23t_closed : every (GhostNGram.checkLocal c23M c23S 1) c23t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c23tl c23tr (by decide +kernel) c23tl_closed c23tr_closed
noncomputable def c23 : VerifiedNonhalting4 := ⟨c23M,
  GhostNGram.check_neverHalts c23M c23S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c23t_closed)⟩
noncomputable def c24M : Machine 4 := unpackMachine4 1422697217
noncomputable def c24t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3003c03200380ce03043c100c0c3000040fd
noncomputable def c24S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c24t⟩
theorem c24t_closed : every (GhostNGram.checkLocal c24M c24S 1) c24t.values = true := by
  decide +kernel
noncomputable def c24 : VerifiedNonhalting4 := ⟨c24M,
  GhostNGram.check_neverHalts c24M c24S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c24t_closed)⟩
noncomputable def c25M : Machine 4 := unpackMachine4 2702697217
noncomputable def c25t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3003c03200380ce03043c100c0c3000040fd
noncomputable def c25S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c25t⟩
theorem c25t_closed : every (GhostNGram.checkLocal c25M c25S 1) c25t.values = true := by
  decide +kernel
noncomputable def c25 : VerifiedNonhalting4 := ⟨c25M,
  GhostNGram.check_neverHalts c25M c25S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c25t_closed)⟩
noncomputable def c26M : Machine 4 := unpackMachine4 3982697217
noncomputable def c26t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3003c03200380ce03043c100c0c3000040fd
noncomputable def c26S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c26t⟩
theorem c26t_closed : every (GhostNGram.checkLocal c26M c26S 1) c26t.values = true := by
  decide +kernel
noncomputable def c26 : VerifiedNonhalting4 := ⟨c26M,
  GhostNGram.check_neverHalts c26M c26S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c26t_closed)⟩
noncomputable def c27M : Machine 4 := unpackMachine4 5262697217
noncomputable def c27t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3003c03200380ce03043c100c0c3000040fd
noncomputable def c27S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c27t⟩
theorem c27t_closed : every (GhostNGram.checkLocal c27M c27S 1) c27t.values = true := by
  decide +kernel
noncomputable def c27 : VerifiedNonhalting4 := ⟨c27M,
  GhostNGram.check_neverHalts c27M c27S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c27t_closed)⟩
noncomputable def c28M : Machine 4 := unpackMachine4 7822697217
noncomputable def c28t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3003c03200380ce03043c100c0c3000040fd
noncomputable def c28S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c28t⟩
theorem c28t_closed : every (GhostNGram.checkLocal c28M c28S 1) c28t.values = true := by
  decide +kernel
noncomputable def c28 : VerifiedNonhalting4 := ⟨c28M,
  GhostNGram.check_neverHalts c28M c28S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c28t_closed)⟩
noncomputable def c29M : Machine 4 := unpackMachine4 9102697217
noncomputable def c29t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3003c03200380ce03043c100c0c3000040fd
noncomputable def c29S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c29t⟩
theorem c29t_closed : every (GhostNGram.checkLocal c29M c29S 1) c29t.values = true := by
  decide +kernel
noncomputable def c29 : VerifiedNonhalting4 := ⟨c29M,
  GhostNGram.check_neverHalts c29M c29S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c29t_closed)⟩
noncomputable def c30M : Machine 4 := unpackMachine4 10382697217
noncomputable def c30t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3003c03200380ce03043c100c0c3000040fd
noncomputable def c30S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c30t⟩
theorem c30t_closed : every (GhostNGram.checkLocal c30M c30S 1) c30t.values = true := by
  decide +kernel
noncomputable def c30 : VerifiedNonhalting4 := ⟨c30M,
  GhostNGram.check_neverHalts c30M c30S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c30t_closed)⟩
noncomputable def c31M : Machine 4 := unpackMachine4 11662697217
noncomputable def c31t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3003c03200380ce03043c100c0c3000040fd
noncomputable def c31S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c31t⟩
theorem c31t_closed : every (GhostNGram.checkLocal c31M c31S 1) c31t.values = true := by
  decide +kernel
noncomputable def c31 : VerifiedNonhalting4 := ⟨c31M,
  GhostNGram.check_neverHalts c31M c31S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c31t_closed)⟩
noncomputable def c32M : Machine 4 := unpackMachine4 14222697217
noncomputable def c32t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x300fc03200380ce03043c100c0c3000040fd
noncomputable def c32S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c32t⟩
theorem c32t_closed : every (GhostNGram.checkLocal c32M c32S 1) c32t.values = true := by
  decide +kernel
noncomputable def c32 : VerifiedNonhalting4 := ⟨c32M,
  GhostNGram.check_neverHalts c32M c32S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c32t_closed)⟩
noncomputable def c33M : Machine 4 := unpackMachine4 15502697217
noncomputable def c33tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfc1c3043c1cf04c0100c0c3000040c1
noncomputable def c33tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff0ce000c00ec3f4032c0c80ce
noncomputable def c33t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c33tl c33tr
noncomputable def c33S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c33t⟩
theorem c33tl_closed : every (GhostNGram.checkLocal c33M c33S 1) c33tl.values = true := by
  decide +kernel
theorem c33tr_closed : every (GhostNGram.checkLocal c33M c33S 1) c33tr.values = true := by
  decide +kernel
theorem c33t_closed : every (GhostNGram.checkLocal c33M c33S 1) c33t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c33tl c33tr (by decide +kernel) c33tl_closed c33tr_closed
noncomputable def c33 : VerifiedNonhalting4 := ⟨c33M,
  GhostNGram.check_neverHalts c33M c33S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c33t_closed)⟩
noncomputable def c34M : Machine 4 := unpackMachine4 16782697217
noncomputable def c34tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x30cb3fd00c8cfd03f70fd0ff73c1c3043c1000403030c3c300304fc1
noncomputable def c34tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33ffc3fc3ffc0ff00300fc0ff3f383cecf3b0ce30380ce3338003
noncomputable def c34t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 14) c34tl c34tr
noncomputable def c34S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c34t⟩
theorem c34tl_closed : every (GhostNGram.checkLocal c34M c34S 1) c34tl.values = true := by
  decide +kernel
theorem c34tr_closed : every (GhostNGram.checkLocal c34M c34S 1) c34tr.values = true := by
  decide +kernel
theorem c34t_closed : every (GhostNGram.checkLocal c34M c34S 1) c34t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 14) c34tl c34tr (by decide +kernel) c34tl_closed c34tr_closed
noncomputable def c34 : VerifiedNonhalting4 := ⟨c34M,
  GhostNGram.check_neverHalts c34M c34S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c34t_closed)⟩
noncomputable def c35M : Machine 4 := unpackMachine4 18062697217
noncomputable def c35tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfc1c3043c1cf0700100c0c3000040c1
noncomputable def c35tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc003300c0cec3f4032003b0ce
noncomputable def c35t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c35tl c35tr
noncomputable def c35S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c35t⟩
theorem c35tl_closed : every (GhostNGram.checkLocal c35M c35S 1) c35tl.values = true := by
  decide +kernel
theorem c35tr_closed : every (GhostNGram.checkLocal c35M c35S 1) c35tr.values = true := by
  decide +kernel
theorem c35t_closed : every (GhostNGram.checkLocal c35M c35S 1) c35t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c35tl c35tr (by decide +kernel) c35tl_closed c35tr_closed
noncomputable def c35 : VerifiedNonhalting4 := ⟨c35M,
  GhostNGram.check_neverHalts c35M c35S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c35t_closed)⟩
noncomputable def c36M : Machine 4 := unpackMachine4 20622697217
noncomputable def c36t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc03f00c800e03380c10f040f000c0c3000040fd
noncomputable def c36S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c36t⟩
theorem c36t_closed : every (GhostNGram.checkLocal c36M c36S 1) c36t.values = true := by
  decide +kernel
noncomputable def c36 : VerifiedNonhalting4 := ⟨c36M,
  GhostNGram.check_neverHalts c36M c36S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c36t_closed)⟩
noncomputable def c37M : Machine 4 := unpackMachine4 21902697217
noncomputable def c37t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x300fc03200380ce03043c100c0c3000040fd
noncomputable def c37S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c37t⟩
theorem c37t_closed : every (GhostNGram.checkLocal c37M c37S 1) c37t.values = true := by
  decide +kernel
noncomputable def c37 : VerifiedNonhalting4 := ⟨c37M,
  GhostNGram.check_neverHalts c37M c37S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c37t_closed)⟩
noncomputable def c38M : Machine 4 := unpackMachine4 24462697217
noncomputable def c38t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc300fc0ce00c800e000c3c100f400100c0c3003040fd
noncomputable def c38S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c38t⟩
theorem c38t_closed : every (GhostNGram.checkLocal c38M c38S 1) c38t.values = true := by
  decide +kernel
noncomputable def c38 : VerifiedNonhalting4 := ⟨c38M,
  GhostNGram.check_neverHalts c38M c38S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c38t_closed)⟩
noncomputable def c39M : Machine 4 := unpackMachine4 142705237
noncomputable def c39tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3040010304ccc00c0c30c033ccc
noncomputable def c39tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfff2003b3f2c3f40320fc8ff2
noncomputable def c39t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c39tl c39tr
noncomputable def c39S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c39t⟩
theorem c39tl_closed : every (GhostNGram.checkLocal c39M c39S 1) c39tl.values = true := by
  decide +kernel
theorem c39tr_closed : every (GhostNGram.checkLocal c39M c39S 1) c39tr.values = true := by
  decide +kernel
theorem c39t_closed : every (GhostNGram.checkLocal c39M c39S 1) c39t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c39tl c39tr (by decide +kernel) c39tl_closed c39tr_closed
noncomputable def c39 : VerifiedNonhalting4 := ⟨c39M,
  GhostNGram.check_neverHalts c39M c39S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c39t_closed)⟩
noncomputable def c40M : Machine 4 := unpackMachine4 142705257
noncomputable def c40tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0f700103070c13333ccc00c0c30f030001
noncomputable def c40tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcff2ffc800ef3c83f2c3f403233cb3f2
noncomputable def c40t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c40tl c40tr
noncomputable def c40S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c40t⟩
theorem c40tl_closed : every (GhostNGram.checkLocal c40M c40S 1) c40tl.values = true := by
  decide +kernel
theorem c40tr_closed : every (GhostNGram.checkLocal c40M c40S 1) c40tr.values = true := by
  decide +kernel
theorem c40t_closed : every (GhostNGram.checkLocal c40M c40S 1) c40t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c40tl c40tr (by decide +kernel) c40tl_closed c40tr_closed
noncomputable def c40 : VerifiedNonhalting4 := ⟨c40M,
  GhostNGram.check_neverHalts c40M c40S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c40t_closed)⟩
noncomputable def c41M : Machine 4 := unpackMachine4 142705277
noncomputable def c41tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f40c1c307ccc00c0c303330001
noncomputable def c41tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc00ec038ff200c83f2cfcbff2
noncomputable def c41t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c41tl c41tr
noncomputable def c41S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c41t⟩
theorem c41tl_closed : every (GhostNGram.checkLocal c41M c41S 1) c41tl.values = true := by
  decide +kernel
theorem c41tr_closed : every (GhostNGram.checkLocal c41M c41S 1) c41tr.values = true := by
  decide +kernel
theorem c41t_closed : every (GhostNGram.checkLocal c41M c41S 1) c41t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c41tl c41tr (by decide +kernel) c41tl_closed c41tr_closed
noncomputable def c41 : VerifiedNonhalting4 := ⟨c41M,
  GhostNGram.check_neverHalts c41M c41S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c41t_closed)⟩
noncomputable def c42M : Machine 4 := unpackMachine4 142705337
noncomputable def c42tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x5208000ee740024a9bc29229000008058a400002010000000c8048a40072a44629001ca9100450e54da000000000601043800018073143953681488800395c
noncomputable def c42tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x261401c9d4d9850072753733039515b804500004037314000100c8a40077892629001de248002000050ec29c000d92548200003825398000143804c0e5456e
noncomputable def c42t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1436207922217) c42tl c42tr
noncomputable def c42S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x1ca801c80018000), (unpackWindows 13 3 5 0x3998013185394e6330a2614e62804531482290a4100020000), c42t⟩
theorem c42tl_closed : every (GhostNGram.checkLocal c42M c42S 2) c42tl.values = true := by
  decide +kernel
theorem c42tr_closed : every (GhostNGram.checkLocal c42M c42S 2) c42tr.values = true := by
  decide +kernel
theorem c42t_closed : every (GhostNGram.checkLocal c42M c42S 2) c42t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1436207922217) c42tl c42tr (by decide +kernel) c42tl_closed c42tr_closed
noncomputable def c42 : VerifiedNonhalting4 := ⟨c42M,
  GhostNGram.check_neverHalts c42M c42S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c42t_closed)⟩
noncomputable def c43M : Machine 4 := unpackMachine4 142705377
noncomputable def c43t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc30c380030fc803203c800e00f40010304c0c00c0c3033300fd
noncomputable def c43S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c43t⟩
theorem c43t_closed : every (GhostNGram.checkLocal c43M c43S 1) c43t.values = true := by
  decide +kernel
noncomputable def c43 : VerifiedNonhalting4 := ⟨c43M,
  GhostNGram.check_neverHalts c43M c43S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c43t_closed)⟩
noncomputable def c44M : Machine 4 := unpackMachine4 142705477
noncomputable def c44tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30fd03070c103f7cfc00c0c3033f0001
noncomputable def c44tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc00fc0e000fff20fcb3f23fc800e
noncomputable def c44t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c44tl c44tr
noncomputable def c44S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c44t⟩
theorem c44tl_closed : every (GhostNGram.checkLocal c44M c44S 1) c44tl.values = true := by
  decide +kernel
theorem c44tr_closed : every (GhostNGram.checkLocal c44M c44S 1) c44tr.values = true := by
  decide +kernel
theorem c44t_closed : every (GhostNGram.checkLocal c44M c44S 1) c44t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c44tl c44tr (by decide +kernel) c44tl_closed c44tr_closed
noncomputable def c44 : VerifiedNonhalting4 := ⟨c44M,
  GhostNGram.check_neverHalts c44M c44S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c44t_closed)⟩
noncomputable def c45M : Machine 4 := unpackMachine4 1423361217
noncomputable def c45t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c00e033800303043c100c00f00004032
noncomputable def c45S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c45t⟩
theorem c45t_closed : every (GhostNGram.checkLocal c45M c45S 1) c45t.values = true := by
  decide +kernel
noncomputable def c45 : VerifiedNonhalting4 := ⟨c45M,
  GhostNGram.check_neverHalts c45M c45S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c45t_closed)⟩
noncomputable def c46M : Machine 4 := unpackMachine4 2703361217
noncomputable def c46t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c00e033800303043c100c00f00004032
noncomputable def c46S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c46t⟩
theorem c46t_closed : every (GhostNGram.checkLocal c46M c46S 1) c46t.values = true := by
  decide +kernel
noncomputable def c46 : VerifiedNonhalting4 := ⟨c46M,
  GhostNGram.check_neverHalts c46M c46S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c46t_closed)⟩
noncomputable def c47M : Machine 4 := unpackMachine4 3983361217
noncomputable def c47t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c00e033800303043c100c00f00004032
noncomputable def c47S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c47t⟩
theorem c47t_closed : every (GhostNGram.checkLocal c47M c47S 1) c47t.values = true := by
  decide +kernel
noncomputable def c47 : VerifiedNonhalting4 := ⟨c47M,
  GhostNGram.check_neverHalts c47M c47S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c47t_closed)⟩
noncomputable def c48M : Machine 4 := unpackMachine4 5263361217
noncomputable def c48t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c00e033800303043c100c00f00004032
noncomputable def c48S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c48t⟩
theorem c48t_closed : every (GhostNGram.checkLocal c48M c48S 1) c48t.values = true := by
  decide +kernel
noncomputable def c48 : VerifiedNonhalting4 := ⟨c48M,
  GhostNGram.check_neverHalts c48M c48S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c48t_closed)⟩
noncomputable def c49M : Machine 4 := unpackMachine4 7823361217
noncomputable def c49t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c00e033800303043c100c00f00004032
noncomputable def c49S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c49t⟩
theorem c49t_closed : every (GhostNGram.checkLocal c49M c49S 1) c49t.values = true := by
  decide +kernel
noncomputable def c49 : VerifiedNonhalting4 := ⟨c49M,
  GhostNGram.check_neverHalts c49M c49S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c49t_closed)⟩
noncomputable def c50M : Machine 4 := unpackMachine4 9103361217
noncomputable def c50t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c00e033800303043c100c00f00004032
noncomputable def c50S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c50t⟩
theorem c50t_closed : every (GhostNGram.checkLocal c50M c50S 1) c50t.values = true := by
  decide +kernel
noncomputable def c50 : VerifiedNonhalting4 := ⟨c50M,
  GhostNGram.check_neverHalts c50M c50S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c50t_closed)⟩
noncomputable def c51M : Machine 4 := unpackMachine4 10383361217
noncomputable def c51t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c00e033800303043c100c00f00004032
noncomputable def c51S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c51t⟩
theorem c51t_closed : every (GhostNGram.checkLocal c51M c51S 1) c51t.values = true := by
  decide +kernel
noncomputable def c51 : VerifiedNonhalting4 := ⟨c51M,
  GhostNGram.check_neverHalts c51M c51S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c51t_closed)⟩
noncomputable def c52M : Machine 4 := unpackMachine4 11663361217
noncomputable def c52t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c00e033800303043c100c00f00004032
noncomputable def c52S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c52t⟩
theorem c52t_closed : every (GhostNGram.checkLocal c52M c52S 1) c52t.values = true := by
  decide +kernel
noncomputable def c52 : VerifiedNonhalting4 := ⟨c52M,
  GhostNGram.check_neverHalts c52M c52S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c52t_closed)⟩
noncomputable def c53M : Machine 4 := unpackMachine4 14223377217
noncomputable def c53t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x300fc00e033403203380c10f040f000c0c30000400d
noncomputable def c53S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c53t⟩
theorem c53t_closed : every (GhostNGram.checkLocal c53M c53S 1) c53t.values = true := by
  decide +kernel
noncomputable def c53 : VerifiedNonhalting4 := ⟨c53M,
  GhostNGram.check_neverHalts c53M c53S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c53t_closed)⟩
noncomputable def c54M : Machine 4 := unpackMachine4 14223385217
noncomputable def c54t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc03f00c800e03380c10f040f000c0c3000040cd
noncomputable def c54S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c54t⟩
theorem c54t_closed : every (GhostNGram.checkLocal c54M c54S 1) c54t.values = true := by
  decide +kernel
noncomputable def c54 : VerifiedNonhalting4 := ⟨c54M,
  GhostNGram.check_neverHalts c54M c54S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c54t_closed)⟩
noncomputable def c55M : Machine 4 := unpackMachine4 14223393217
noncomputable def c55t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc03f00c800e03380c10f040f000c0c3000040cd
noncomputable def c55S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c55t⟩
theorem c55t_closed : every (GhostNGram.checkLocal c55M c55S 1) c55t.values = true := by
  decide +kernel
noncomputable def c55 : VerifiedNonhalting4 := ⟨c55M,
  GhostNGram.check_neverHalts c55M c55S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c55t_closed)⟩
noncomputable def c56M : Machine 4 := unpackMachine4 14223409217
noncomputable def c56tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf0400c10330400f0000c0303000cc00001
noncomputable def c56tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc00030030c030e0033400320003800ce
noncomputable def c56t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13) c56tl c56tr
noncomputable def c56S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 1 3 2 0x0), c56t⟩
theorem c56tl_closed : every (GhostNGram.checkLocal c56M c56S 2) c56tl.values = true := by
  decide +kernel
theorem c56tr_closed : every (GhostNGram.checkLocal c56M c56S 2) c56tr.values = true := by
  decide +kernel
theorem c56t_closed : every (GhostNGram.checkLocal c56M c56S 2) c56t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13) c56tl c56tr (by decide +kernel) c56tl_closed c56tr_closed
noncomputable def c56 : VerifiedNonhalting4 := ⟨c56M,
  GhostNGram.check_neverHalts c56M c56S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c56t_closed)⟩
noncomputable def c57M : Machine 4 := unpackMachine4 14223425217
noncomputable def c57tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf0400cd0ffc00001003040cf00f3c000f0000c030300c3c033f0
noncomputable def c57tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33f03cfc0cce0000c003f03cc8000e03f34003200cc800ce
noncomputable def c57t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 973) c57tl c57tr
noncomputable def c57S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 1 3 2 0x0), c57t⟩
theorem c57tl_closed : every (GhostNGram.checkLocal c57M c57S 2) c57tl.values = true := by
  decide +kernel
theorem c57tr_closed : every (GhostNGram.checkLocal c57M c57S 2) c57tr.values = true := by
  decide +kernel
theorem c57t_closed : every (GhostNGram.checkLocal c57M c57S 2) c57t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 973) c57tl c57tr (by decide +kernel) c57tl_closed c57tr_closed
noncomputable def c57 : VerifiedNonhalting4 := ⟨c57M,
  GhostNGram.check_neverHalts c57M c57S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c57t_closed)⟩
noncomputable def c58M : Machine 4 := unpackMachine4 14223433217
noncomputable def c58t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30300fc0ce00c800e000c0c10f040f000c0c3000040cd
noncomputable def c58S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c58t⟩
theorem c58t_closed : every (GhostNGram.checkLocal c58M c58S 1) c58t.values = true := by
  decide +kernel
noncomputable def c58 : VerifiedNonhalting4 := ⟨c58M,
  GhostNGram.check_neverHalts c58M c58S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c58t_closed)⟩
noncomputable def c59M : Machine 4 := unpackMachine4 14223457217
noncomputable def c59tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3df0f7c0103043c133c3cf000c0c3003c0001
noncomputable def c59tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x300ff03200380ce3ff7ffd33f7cfd0ff4032
noncomputable def c59t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c59tl c59tr
noncomputable def c59S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c59t⟩
theorem c59tl_closed : every (GhostNGram.checkLocal c59M c59S 1) c59tl.values = true := by
  decide +kernel
theorem c59tr_closed : every (GhostNGram.checkLocal c59M c59S 1) c59tr.values = true := by
  decide +kernel
theorem c59t_closed : every (GhostNGram.checkLocal c59M c59S 1) c59t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c59tl c59tr (by decide +kernel) c59tl_closed c59tr_closed
noncomputable def c59 : VerifiedNonhalting4 := ⟨c59M,
  GhostNGram.check_neverHalts c59M c59S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c59t_closed)⟩
noncomputable def c60M : Machine 4 := unpackMachine4 14223465217
noncomputable def c60tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f070c10f073c1c3c000100c0c3003c00c1
noncomputable def c60tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fc338003c00cc0ec3f403200380ce
noncomputable def c60t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c60tl c60tr
noncomputable def c60S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c60t⟩
theorem c60tl_closed : every (GhostNGram.checkLocal c60M c60S 1) c60tl.values = true := by
  decide +kernel
theorem c60tr_closed : every (GhostNGram.checkLocal c60M c60S 1) c60tr.values = true := by
  decide +kernel
theorem c60t_closed : every (GhostNGram.checkLocal c60M c60S 1) c60t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c60tl c60tr (by decide +kernel) c60tl_closed c60tr_closed
noncomputable def c60 : VerifiedNonhalting4 := ⟨c60M,
  GhostNGram.check_neverHalts c60M c60S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c60t_closed)⟩
noncomputable def c61M : Machine 4 := unpackMachine4 14223473217
noncomputable def c61tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f40c10f040f000c0c30f0c0001
noncomputable def c61tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0fc03f30fc0cef3f40320038003
noncomputable def c61t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c61tl c61tr
noncomputable def c61S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c61t⟩
theorem c61tl_closed : every (GhostNGram.checkLocal c61M c61S 1) c61tl.values = true := by
  decide +kernel
theorem c61tr_closed : every (GhostNGram.checkLocal c61M c61S 1) c61tr.values = true := by
  decide +kernel
theorem c61t_closed : every (GhostNGram.checkLocal c61M c61S 1) c61t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c61tl c61tr (by decide +kernel) c61tl_closed c61tr_closed
noncomputable def c61 : VerifiedNonhalting4 := ⟨c61M,
  GhostNGram.check_neverHalts c61M c61S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c61t_closed)⟩
noncomputable def c62M : Machine 4 := unpackMachine4 14223497217
noncomputable def c62t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc03f00c800e03380c10f040f000c0c3000040fd
noncomputable def c62S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c62t⟩
theorem c62t_closed : every (GhostNGram.checkLocal c62M c62S 1) c62t.values = true := by
  decide +kernel
noncomputable def c62 : VerifiedNonhalting4 := ⟨c62M,
  GhostNGram.check_neverHalts c62M c62S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c62t_closed)⟩
noncomputable def c63M : Machine 4 := unpackMachine4 14223513217
noncomputable def c63t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c300fc0ce00c800e000c0c10f040f000c0c3000040fd
noncomputable def c63S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c63t⟩
theorem c63t_closed : every (GhostNGram.checkLocal c63M c63S 1) c63t.values = true := by
  decide +kernel
noncomputable def c63 : VerifiedNonhalting4 := ⟨c63M,
  GhostNGram.check_neverHalts c63M c63S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c63t_closed)⟩
noncomputable def c64M : Machine 4 := unpackMachine4 15503409217
noncomputable def c64tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3c1000343001003040cc1003c030f0000c0033003cc00001
noncomputable def c64tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3c3000fc00ce0000c00c300038030e00f340032300c80f0e
noncomputable def c64t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 205) c64tl c64tr
noncomputable def c64S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xf0fc300), (unpackWindows 2 3 2 0xc0), c64t⟩
theorem c64tl_closed : every (GhostNGram.checkLocal c64M c64S 2) c64tl.values = true := by
  decide +kernel
theorem c64tr_closed : every (GhostNGram.checkLocal c64M c64S 2) c64tr.values = true := by
  decide +kernel
theorem c64t_closed : every (GhostNGram.checkLocal c64M c64S 2) c64t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 205) c64tl c64tr (by decide +kernel) c64tl_closed c64tr_closed
noncomputable def c64 : VerifiedNonhalting4 := ⟨c64M,
  GhostNGram.check_neverHalts c64M c64S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c64t_closed)⟩
noncomputable def c65M : Machine 4 := unpackMachine4 15503425217
noncomputable def c65tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf3c30cf0333c030f0000c000f0c03c00cf0
noncomputable def c65tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf34c3c10cf0403c10c00400c1c030703c1
noncomputable def c65tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1) c65tll c65tlr
noncomputable def c65trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc0338000e0033b0f32000c8c03203cc8cf32
noncomputable def c65trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc3cff003f03cfc00030333b0cce33338003f
noncomputable def c65tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49358) c65trl c65trr
noncomputable def c65t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197581) c65tl c65tr
noncomputable def c65S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xfcc3f00), (unpackWindows 4 3 2 0xccc00), c65t⟩
theorem c65tll_closed : every (GhostNGram.checkLocal c65M c65S 2) c65tll.values = true := by
  decide +kernel
theorem c65tlr_closed : every (GhostNGram.checkLocal c65M c65S 2) c65tlr.values = true := by
  decide +kernel
theorem c65tl_closed : every (GhostNGram.checkLocal c65M c65S 2) c65tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1) c65tll c65tlr (by decide +kernel) c65tll_closed c65tlr_closed
theorem c65trl_closed : every (GhostNGram.checkLocal c65M c65S 2) c65trl.values = true := by
  decide +kernel
theorem c65trr_closed : every (GhostNGram.checkLocal c65M c65S 2) c65trr.values = true := by
  decide +kernel
theorem c65tr_closed : every (GhostNGram.checkLocal c65M c65S 2) c65tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49358) c65trl c65trr (by decide +kernel) c65trl_closed c65trr_closed
theorem c65t_closed : every (GhostNGram.checkLocal c65M c65S 2) c65t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197581) c65tl c65tr (by decide +kernel) c65tl_closed c65tr_closed
noncomputable def c65 : VerifiedNonhalting4 := ⟨c65M,
  GhostNGram.check_neverHalts c65M c65S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c65t_closed)⟩
noncomputable def c66M : Machine 4 := unpackMachine4 15503465217
noncomputable def c66tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33c13f040c1c3043c133c000100c00f0c3c0c01
noncomputable def c66tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0fccce000c03f00380cecff4032c0cb0ce
noncomputable def c66t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c66tl c66tr
noncomputable def c66S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c66t⟩
theorem c66tl_closed : every (GhostNGram.checkLocal c66M c66S 1) c66tl.values = true := by
  decide +kernel
theorem c66tr_closed : every (GhostNGram.checkLocal c66M c66S 1) c66tr.values = true := by
  decide +kernel
theorem c66t_closed : every (GhostNGram.checkLocal c66M c66S 1) c66t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c66tl c66tr (by decide +kernel) c66tl_closed c66tr_closed
noncomputable def c66 : VerifiedNonhalting4 := ⟨c66M,
  GhostNGram.check_neverHalts c66M c66S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c66t_closed)⟩
noncomputable def c67M : Machine 4 := unpackMachine4 15503505217
noncomputable def c67tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfd0ff40c10f04c3d0fc000100c00f033c0c01
noncomputable def c67tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffc00300fc0ff00380ce00cb0320fc83ce
noncomputable def c67t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c67tl c67tr
noncomputable def c67S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c67t⟩
theorem c67tl_closed : every (GhostNGram.checkLocal c67M c67S 1) c67tl.values = true := by
  decide +kernel
theorem c67tr_closed : every (GhostNGram.checkLocal c67M c67S 1) c67tr.values = true := by
  decide +kernel
theorem c67t_closed : every (GhostNGram.checkLocal c67M c67S 1) c67t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c67tl c67tr (by decide +kernel) c67tl_closed c67tr_closed
noncomputable def c67 : VerifiedNonhalting4 := ⟨c67M,
  GhostNGram.check_neverHalts c67M c67S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c67t_closed)⟩
noncomputable def c68M : Machine 4 := unpackMachine4 16783361237
noncomputable def c68t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x300fc00e00c8c320338001030400c00c00f003303c1
noncomputable def c68S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c68t⟩
theorem c68t_closed : every (GhostNGram.checkLocal c68M c68S 1) c68t.values = true := by
  decide +kernel
noncomputable def c68 : VerifiedNonhalting4 := ⟨c68M,
  GhostNGram.check_neverHalts c68M c68S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c68t_closed)⟩
noncomputable def c69M : Machine 4 := unpackMachine4 16783361277
noncomputable def c69t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc03f30c800e03380c10f040cc00c00f00004032
noncomputable def c69S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c69t⟩
theorem c69t_closed : every (GhostNGram.checkLocal c69M c69S 1) c69t.values = true := by
  decide +kernel
noncomputable def c69 : VerifiedNonhalting4 := ⟨c69M,
  GhostNGram.check_neverHalts c69M c69S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c69t_closed)⟩
noncomputable def c70M : Machine 4 := unpackMachine4 16783361297
noncomputable def c70t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc03f30c800e03380c10f040cc00c00f00004032
noncomputable def c70S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c70t⟩
theorem c70t_closed : every (GhostNGram.checkLocal c70M c70S 1) c70t.values = true := by
  decide +kernel
noncomputable def c70 : VerifiedNonhalting4 := ⟨c70M,
  GhostNGram.check_neverHalts c70M c70S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c70t_closed)⟩
noncomputable def c71M : Machine 4 := unpackMachine4 16783361357
noncomputable def c71tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x130fc000ccc033003f0000c000f0c03c303f0
noncomputable def c71tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfc100f0703c130f0400c100c07030130c0700c1
noncomputable def c71tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196609) c71tll c71tlr
noncomputable def c71trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcec03c8000e0c038303233f043fc1000c800f2
noncomputable def c71trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc03fc003f003fc000300f3b03ce30f38c003
noncomputable def c71tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196814) c71trl c71trr
noncomputable def c71t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 200641) c71tl c71tr
noncomputable def c71S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xccc00), c71t⟩
theorem c71tll_closed : every (GhostNGram.checkLocal c71M c71S 2) c71tll.values = true := by
  decide +kernel
theorem c71tlr_closed : every (GhostNGram.checkLocal c71M c71S 2) c71tlr.values = true := by
  decide +kernel
theorem c71tl_closed : every (GhostNGram.checkLocal c71M c71S 2) c71tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196609) c71tll c71tlr (by decide +kernel) c71tll_closed c71tlr_closed
theorem c71trl_closed : every (GhostNGram.checkLocal c71M c71S 2) c71trl.values = true := by
  decide +kernel
theorem c71trr_closed : every (GhostNGram.checkLocal c71M c71S 2) c71trr.values = true := by
  decide +kernel
theorem c71tr_closed : every (GhostNGram.checkLocal c71M c71S 2) c71tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196814) c71trl c71trr (by decide +kernel) c71trl_closed c71trr_closed
theorem c71t_closed : every (GhostNGram.checkLocal c71M c71S 2) c71t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 200641) c71tl c71tr (by decide +kernel) c71tl_closed c71tr_closed
noncomputable def c71 : VerifiedNonhalting4 := ⟨c71M,
  GhostNGram.check_neverHalts c71M c71S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c71t_closed)⟩
noncomputable def c72M : Machine 4 := unpackMachine4 16783361377
noncomputable def c72tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc0c803320030403c1000c803cc03f300cf0000c000f0003300001
noncomputable def c72tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33f03cfc0cce0000c003f0ffc8000e0c3c83cf20cfc800ce
noncomputable def c72t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3890) c72tl c72tr
noncomputable def c72S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 1 3 2 0x0), c72t⟩
theorem c72tl_closed : every (GhostNGram.checkLocal c72M c72S 2) c72tl.values = true := by
  decide +kernel
theorem c72tr_closed : every (GhostNGram.checkLocal c72M c72S 2) c72tr.values = true := by
  decide +kernel
theorem c72t_closed : every (GhostNGram.checkLocal c72M c72S 2) c72t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3890) c72tl c72tr (by decide +kernel) c72tl_closed c72tr_closed
noncomputable def c72 : VerifiedNonhalting4 := ⟨c72M,
  GhostNGram.check_neverHalts c72M c72S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c72t_closed)⟩
noncomputable def c73M : Machine 4 := unpackMachine4 16783361397
noncomputable def c73t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30300fc0ce30c800e000c0c10f040cc00c00f00004032
noncomputable def c73S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c73t⟩
theorem c73t_closed : every (GhostNGram.checkLocal c73M c73S 1) c73t.values = true := by
  decide +kernel
noncomputable def c73 : VerifiedNonhalting4 := ⟨c73M,
  GhostNGram.check_neverHalts c73M c73S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c73t_closed)⟩
noncomputable def c74M : Machine 4 := unpackMachine4 16783361477
noncomputable def c74tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf040c1c3043c103f30fc00c00f0c3c0001
noncomputable def c74tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fc338003c00cc0e00c8c3200380ce
noncomputable def c74t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c74tl c74tr
noncomputable def c74S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c74t⟩
theorem c74tl_closed : every (GhostNGram.checkLocal c74M c74S 1) c74tl.values = true := by
  decide +kernel
theorem c74tr_closed : every (GhostNGram.checkLocal c74M c74S 1) c74tr.values = true := by
  decide +kernel
theorem c74t_closed : every (GhostNGram.checkLocal c74M c74S 1) c74t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c74tl c74tr (by decide +kernel) c74tl_closed c74tr_closed
noncomputable def c74 : VerifiedNonhalting4 := ⟨c74M,
  GhostNGram.check_neverHalts c74M c74S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c74t_closed)⟩
noncomputable def c75M : Machine 4 := unpackMachine4 16783361497
noncomputable def c75tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf040010304cfc00c00f003f3cfc
noncomputable def c75tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0fc03f30fc0ce30cbc320038003
noncomputable def c75t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c75tl c75tr
noncomputable def c75S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c75t⟩
theorem c75tl_closed : every (GhostNGram.checkLocal c75M c75S 1) c75tl.values = true := by
  decide +kernel
theorem c75tr_closed : every (GhostNGram.checkLocal c75M c75S 1) c75tr.values = true := by
  decide +kernel
theorem c75t_closed : every (GhostNGram.checkLocal c75M c75S 1) c75t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c75tl c75tr (by decide +kernel) c75tl_closed c75tr_closed
noncomputable def c75 : VerifiedNonhalting4 := ⟨c75M,
  GhostNGram.check_neverHalts c75M c75S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c75t_closed)⟩
noncomputable def c76M : Machine 4 := unpackMachine4 16783361537
noncomputable def c76tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3f0703c130f0700c1c000400c100f0700fc30fc000fc00fc00030003c300f0c0fc00001
noncomputable def c76tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xc03fc003f003fc0003c0f38c3ce3000f00ce0c03800ce0c0c8cfc10ff0400320003803ce
noncomputable def c76t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 200641) c76tl c76tr
noncomputable def c76S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xccc00), c76t⟩
theorem c76tl_closed : every (GhostNGram.checkLocal c76M c76S 2) c76tl.values = true := by
  decide +kernel
theorem c76tr_closed : every (GhostNGram.checkLocal c76M c76S 2) c76tr.values = true := by
  decide +kernel
theorem c76t_closed : every (GhostNGram.checkLocal c76M c76S 2) c76t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 200641) c76tl c76tr (by decide +kernel) c76tl_closed c76tr_closed
noncomputable def c76 : VerifiedNonhalting4 := ⟨c76M,
  GhostNGram.check_neverHalts c76M c76S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c76t_closed)⟩
noncomputable def c77M : Machine 4 := unpackMachine4 16783361557
noncomputable def c77t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc03f30c800e03380c10f040fc00c00f00004032
noncomputable def c77S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c77t⟩
theorem c77t_closed : every (GhostNGram.checkLocal c77M c77S 1) c77t.values = true := by
  decide +kernel
noncomputable def c77 : VerifiedNonhalting4 := ⟨c77M,
  GhostNGram.check_neverHalts c77M c77S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c77t_closed)⟩
noncomputable def c78M : Machine 4 := unpackMachine4 16783361577
noncomputable def c78tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x1051f77dcc54d8001f7319360007dcc01147ddf7300005f777c0000000006008a4000779000017ddde415850007dcc
noncomputable def c78tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x97dddf415365f77dcc64d97ddf7301055f77dcc54d87ddf7319361f77dcc01157ddf7309455f77dcc
noncomputable def c78tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 637030333900) c78tlll c78tllr
noncomputable def c78tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x26c980003820009bbbe8a54820000382c2a60000e080006eef8112290000080400000032010001bbbc80404500efc21
noncomputable def c78tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x9b2603eeeca0a980fbbb2a2a603eeec804a6efbbaa22b003eeea80026efbbaa0021bbeeea88a980fbbb2
noncomputable def c78tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 536872206) c78tlrl c78tlrr
noncomputable def c78tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 18555041760) c78tll c78tlr
noncomputable def c78trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x85f7753e00207ddd4f804a1f7753e00097ddd4f88ac000753e82a7bbeeeca8a9eefbbb29b27bbeeec80021f7753e
noncomputable def c78trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x9b267ddd9ba0a99f7766ea2a67ddd9ba6c9800766e22a6001d9ba0a9800766ea2a6001d9b88a99f7766e
noncomputable def c78trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 19964327230) c78trll c78trlr
noncomputable def c78trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x11403ee77d536000099f64d8000267c045000040382a77ddd9ba8a9df7766e9b277ddd9b9585000099f
noncomputable def c78trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x64d9bbee77c9456efb9df54d9bbee77c0456efb9df251403ee77d53600fb9df64d803ee77c1056efb9df
noncomputable def c78trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 70062684639) c78trrl c78trrr
noncomputable def c78tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 595355727470) c78trl c78trr
noncomputable def c78t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 595371998130) c78tl c78tr
noncomputable def c78S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x377d80fbbeee7ddc0038000), (unpackWindows 16 3 5 0x22b002526c9d15382a6454c008326c54d8ac28945020a011445200020000), c78t⟩
theorem c78tlll_closed : every (GhostNGram.checkLocal c78M c78S 2) c78tlll.values = true := by
  decide +kernel
theorem c78tllr_closed : every (GhostNGram.checkLocal c78M c78S 2) c78tllr.values = true := by
  decide +kernel
theorem c78tll_closed : every (GhostNGram.checkLocal c78M c78S 2) c78tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 637030333900) c78tlll c78tllr (by decide +kernel) c78tlll_closed c78tllr_closed
theorem c78tlrl_closed : every (GhostNGram.checkLocal c78M c78S 2) c78tlrl.values = true := by
  decide +kernel
theorem c78tlrr_closed : every (GhostNGram.checkLocal c78M c78S 2) c78tlrr.values = true := by
  decide +kernel
theorem c78tlr_closed : every (GhostNGram.checkLocal c78M c78S 2) c78tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 536872206) c78tlrl c78tlrr (by decide +kernel) c78tlrl_closed c78tlrr_closed
theorem c78tl_closed : every (GhostNGram.checkLocal c78M c78S 2) c78tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 18555041760) c78tll c78tlr (by decide +kernel) c78tll_closed c78tlr_closed
theorem c78trll_closed : every (GhostNGram.checkLocal c78M c78S 2) c78trll.values = true := by
  decide +kernel
theorem c78trlr_closed : every (GhostNGram.checkLocal c78M c78S 2) c78trlr.values = true := by
  decide +kernel
theorem c78trl_closed : every (GhostNGram.checkLocal c78M c78S 2) c78trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 19964327230) c78trll c78trlr (by decide +kernel) c78trll_closed c78trlr_closed
theorem c78trrl_closed : every (GhostNGram.checkLocal c78M c78S 2) c78trrl.values = true := by
  decide +kernel
theorem c78trrr_closed : every (GhostNGram.checkLocal c78M c78S 2) c78trrr.values = true := by
  decide +kernel
theorem c78trr_closed : every (GhostNGram.checkLocal c78M c78S 2) c78trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 70062684639) c78trrl c78trrr (by decide +kernel) c78trrl_closed c78trrr_closed
theorem c78tr_closed : every (GhostNGram.checkLocal c78M c78S 2) c78tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 595355727470) c78trl c78trr (by decide +kernel) c78trl_closed c78trr_closed
theorem c78t_closed : every (GhostNGram.checkLocal c78M c78S 2) c78t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 595371998130) c78tl c78tr (by decide +kernel) c78tl_closed c78tr_closed
noncomputable def c78 : VerifiedNonhalting4 := ⟨c78M,
  GhostNGram.check_neverHalts c78M c78S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c78t_closed)⟩
noncomputable def c79M : Machine 4 := unpackMachine4 18063361217
noncomputable def c79tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf040c1c30400100c00f0c3c3001
noncomputable def c79tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc003300c0ce3f04032003b0ce
noncomputable def c79t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13249) c79tl c79tr
noncomputable def c79S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c79t⟩
theorem c79tl_closed : every (GhostNGram.checkLocal c79M c79S 1) c79tl.values = true := by
  decide +kernel
theorem c79tr_closed : every (GhostNGram.checkLocal c79M c79S 1) c79tr.values = true := by
  decide +kernel
theorem c79t_closed : every (GhostNGram.checkLocal c79M c79S 1) c79t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13249) c79tl c79tr (by decide +kernel) c79tl_closed c79tr_closed
noncomputable def c79 : VerifiedNonhalting4 := ⟨c79M,
  GhostNGram.check_neverHalts c79M c79S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c79t_closed)⟩
noncomputable def c80M : Machine 4 := unpackMachine4 20623361217
noncomputable def c80t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc00e033800303043c100c00f00004032
noncomputable def c80S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c80t⟩
theorem c80t_closed : every (GhostNGram.checkLocal c80M c80S 1) c80t.values = true := by
  decide +kernel
noncomputable def c80 : VerifiedNonhalting4 := ⟨c80M,
  GhostNGram.check_neverHalts c80M c80S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c80t_closed)⟩
noncomputable def c81M : Machine 4 := unpackMachine4 21903361217
noncomputable def c81t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc00e033800303043c100c00f00004032
noncomputable def c81S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c81t⟩
theorem c81t_closed : every (GhostNGram.checkLocal c81M c81S 1) c81t.values = true := by
  decide +kernel
noncomputable def c81 : VerifiedNonhalting4 := ⟨c81M,
  GhostNGram.check_neverHalts c81M c81S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c81t_closed)⟩
noncomputable def c82M : Machine 4 := unpackMachine4 23183361217
noncomputable def c82t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffc03f03fc3ce00380ce000c0f20f04032000403003c03f003043f2
noncomputable def c82S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c82t⟩
theorem c82t_closed : every (GhostNGram.checkLocal c82M c82S 1) c82t.values = true := by
  decide +kernel
noncomputable def c82 : VerifiedNonhalting4 := ⟨c82M,
  GhostNGram.check_neverHalts c82M c82S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c82t_closed)⟩
noncomputable def c83M : Machine 4 := unpackMachine4 24463369217
noncomputable def c83t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30c03f00380ce000c3c1003400100c00f00304032
noncomputable def c83S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c83t⟩
theorem c83t_closed : every (GhostNGram.checkLocal c83M c83S 1) c83t.values = true := by
  decide +kernel
noncomputable def c83 : VerifiedNonhalting4 := ⟨c83M,
  GhostNGram.check_neverHalts c83M c83S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c83t_closed)⟩
noncomputable def c84M : Machine 4 := unpackMachine4 7823945217
noncomputable def c84tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33043c10c040c1c3073303cc0c3000c30300cc0001
noncomputable def c84tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfc8ff23cc80f233c803230cb0fd0cf40fd0ff4332
noncomputable def c84tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c84tll c84tlr
noncomputable def c84trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc00c3030f38fce000cf0e033830ec038c0ecc38cce
noncomputable def c84trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3f3cfcc3c0cfc33c00fc03c3c3030f0c3cf0c30f
noncomputable def c84tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13059) c84trl c84trr
noncomputable def c84t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 14) c84tl c84tr
noncomputable def c84S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c84t⟩
theorem c84tll_closed : every (GhostNGram.checkLocal c84M c84S 1) c84tll.values = true := by
  decide +kernel
theorem c84tlr_closed : every (GhostNGram.checkLocal c84M c84S 1) c84tlr.values = true := by
  decide +kernel
theorem c84tl_closed : every (GhostNGram.checkLocal c84M c84S 1) c84tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c84tll c84tlr (by decide +kernel) c84tll_closed c84tlr_closed
theorem c84trl_closed : every (GhostNGram.checkLocal c84M c84S 1) c84trl.values = true := by
  decide +kernel
theorem c84trr_closed : every (GhostNGram.checkLocal c84M c84S 1) c84trr.values = true := by
  decide +kernel
theorem c84tr_closed : every (GhostNGram.checkLocal c84M c84S 1) c84tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13059) c84trl c84trr (by decide +kernel) c84trl_closed c84trr_closed
theorem c84t_closed : every (GhostNGram.checkLocal c84M c84S 1) c84t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 14) c84tl c84tr (by decide +kernel) c84tl_closed c84tr_closed
noncomputable def c84 : VerifiedNonhalting4 := ⟨c84M,
  GhostNGram.check_neverHalts c84M c84S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c84t_closed)⟩
noncomputable def c85M : Machine 4 := unpackMachine4 20623945217
noncomputable def c85tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc83c100f400100c00f00fc00c1
noncomputable def c85tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffc03f03fc00300380ce0f380c3
noncomputable def c85t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c85tl c85tr
noncomputable def c85S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c85t⟩
theorem c85tl_closed : every (GhostNGram.checkLocal c85M c85S 1) c85tl.values = true := by
  decide +kernel
theorem c85tr_closed : every (GhostNGram.checkLocal c85M c85S 1) c85tr.values = true := by
  decide +kernel
theorem c85t_closed : every (GhostNGram.checkLocal c85M c85S 1) c85t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c85tl c85tr (by decide +kernel) c85tl_closed c85tr_closed
noncomputable def c85 : VerifiedNonhalting4 := ⟨c85M,
  GhostNGram.check_neverHalts c85M c85S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c85t_closed)⟩
noncomputable def c86M : Machine 4 := unpackMachine4 1423969217
noncomputable def c86t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30c00f00380ce000c3c100f400100c00f00304032
noncomputable def c86S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c86t⟩
theorem c86t_closed : every (GhostNGram.checkLocal c86M c86S 1) c86t.values = true := by
  decide +kernel
noncomputable def c86 : VerifiedNonhalting4 := ⟨c86M,
  GhostNGram.check_neverHalts c86M c86S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c86t_closed)⟩
noncomputable def c87M : Machine 4 := unpackMachine4 16783969217
noncomputable def c87tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3d00c83c1cf04fc100040c100c00f0c3c30c1
noncomputable def c87tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffc3fc0c3c30c03fc3380030038c0e033b003
noncomputable def c87t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c87tl c87tr
noncomputable def c87S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c87t⟩
theorem c87tl_closed : every (GhostNGram.checkLocal c87M c87S 1) c87tl.values = true := by
  decide +kernel
theorem c87tr_closed : every (GhostNGram.checkLocal c87M c87S 1) c87tr.values = true := by
  decide +kernel
theorem c87t_closed : every (GhostNGram.checkLocal c87M c87S 1) c87t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c87tl c87tr (by decide +kernel) c87tl_closed c87tr_closed
noncomputable def c87 : VerifiedNonhalting4 := ⟨c87M,
  GhostNGram.check_neverHalts c87M c87S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c87t_closed)⟩
noncomputable def c88M : Machine 4 := unpackMachine4 18063969217
noncomputable def c88tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f070c10f073c1000700100c00f0c3c00c1
noncomputable def c88tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f300c0c3c30f0ce00c800e0338003
noncomputable def c88t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c88tl c88tr
noncomputable def c88S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c88t⟩
theorem c88tl_closed : every (GhostNGram.checkLocal c88M c88S 1) c88tl.values = true := by
  decide +kernel
theorem c88tr_closed : every (GhostNGram.checkLocal c88M c88S 1) c88tr.values = true := by
  decide +kernel
theorem c88t_closed : every (GhostNGram.checkLocal c88M c88S 1) c88t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c88tl c88tr (by decide +kernel) c88tl_closed c88tr_closed
noncomputable def c88 : VerifiedNonhalting4 := ⟨c88M,
  GhostNGram.check_neverHalts c88M c88S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c88t_closed)⟩
noncomputable def c89M : Machine 4 := unpackMachine4 20686593217
noncomputable def c89t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x300fc03200380ce03043c100c0c3003c00cd
noncomputable def c89S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c89t⟩
theorem c89t_closed : every (GhostNGram.checkLocal c89M c89S 1) c89t.values = true := by
  decide +kernel
noncomputable def c89 : VerifiedNonhalting4 := ⟨c89M,
  GhostNGram.check_neverHalts c89M c89S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c89t_closed)⟩
noncomputable def c90M : Machine 4 := unpackMachine4 206609217
noncomputable def c90t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30030c003200038030e003040cc1000c0303000cc000cd
noncomputable def c90S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 1 3 2 0x0), c90t⟩
theorem c90t_closed : every (GhostNGram.checkLocal c90M c90S 2) c90t.values = true := by
  decide +kernel
noncomputable def c90 : VerifiedNonhalting4 := ⟨c90M,
  GhostNGram.check_neverHalts c90M c90S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c90t_closed)⟩
noncomputable def c91M : Machine 4 := unpackMachine4 206617237
noncomputable def c91tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30c1cc04f010304c0c00c303030c0301
noncomputable def c91tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc00ec0380f203370cd00cb0f2
noncomputable def c91t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3265) c91tl c91tr
noncomputable def c91S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c91t⟩
theorem c91tl_closed : every (GhostNGram.checkLocal c91M c91S 1) c91tl.values = true := by
  decide +kernel
theorem c91tr_closed : every (GhostNGram.checkLocal c91M c91S 1) c91tr.values = true := by
  decide +kernel
theorem c91t_closed : every (GhostNGram.checkLocal c91M c91S 1) c91t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3265) c91tl c91tr (by decide +kernel) c91tl_closed c91tr_closed
noncomputable def c91 : VerifiedNonhalting4 := ⟨c91M,
  GhostNGram.check_neverHalts c91M c91S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c91t_closed)⟩
noncomputable def c92M : Machine 4 := unpackMachine4 206617257
noncomputable def c92t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0f2003803203370cd03c80c1cc04f01c00403030c0c0c0c070c1
noncomputable def c92S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c92t⟩
theorem c92t_closed : every (GhostNGram.checkLocal c92M c92S 1) c92t.values = true := by
  decide +kernel
noncomputable def c92 : VerifiedNonhalting4 := ⟨c92M,
  GhostNGram.check_neverHalts c92M c92S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c92t_closed)⟩
noncomputable def c93M : Machine 4 := unpackMachine4 206617277
noncomputable def c93t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0f2003b032c33403203cb0c13c040c10c0403030c0c0ccc040cd
noncomputable def c93S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c93t⟩
theorem c93t_closed : every (GhostNGram.checkLocal c93M c93S 1) c93t.values = true := by
  decide +kernel
noncomputable def c93 : VerifiedNonhalting4 := ⟨c93M,
  GhostNGram.check_neverHalts c93M c93S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c93t_closed)⟩
noncomputable def c94M : Machine 4 := unpackMachine4 206617297
noncomputable def c94t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc00c00e000c0f2c334032c3cb0c13c040c10c0403030c0c0ccc040cd
noncomputable def c94S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c94t⟩
theorem c94t_closed : every (GhostNGram.checkLocal c94M c94S 1) c94t.values = true := by
  decide +kernel
noncomputable def c94 : VerifiedNonhalting4 := ⟨c94M,
  GhostNGram.check_neverHalts c94M c94S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c94t_closed)⟩
noncomputable def c95M : Machine 4 := unpackMachine4 206617337
noncomputable def c95t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xe000c0cd00c80f2303030100c0c3000300c1
noncomputable def c95S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c95t⟩
theorem c95t_closed : every (GhostNGram.checkLocal c95M c95S 1) c95t.values = true := by
  decide +kernel
noncomputable def c95 : VerifiedNonhalting4 := ⟨c95M,
  GhostNGram.check_neverHalts c95M c95S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c95t_closed)⟩
noncomputable def c96M : Machine 4 := unpackMachine4 206617377
noncomputable def c96t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc03203c800e0c040c100c0c3030300cd
noncomputable def c96S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c96t⟩
theorem c96t_closed : every (GhostNGram.checkLocal c96M c96S 1) c96t.values = true := by
  decide +kernel
noncomputable def c96 : VerifiedNonhalting4 := ⟨c96M,
  GhostNGram.check_neverHalts c96M c96S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c96t_closed)⟩
noncomputable def c97M : Machine 4 := unpackMachine4 206617457
noncomputable def c97tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc1cc04f01fc07c0100c0c3030f0301
noncomputable def c97tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0f2003b03203370cd00c80f2
noncomputable def c97t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12481) c97tl c97tr
noncomputable def c97S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c97t⟩
theorem c97tl_closed : every (GhostNGram.checkLocal c97M c97S 1) c97tl.values = true := by
  decide +kernel
theorem c97tr_closed : every (GhostNGram.checkLocal c97M c97S 1) c97tr.values = true := by
  decide +kernel
theorem c97t_closed : every (GhostNGram.checkLocal c97M c97S 1) c97t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12481) c97tl c97tr (by decide +kernel) c97tl_closed c97tr_closed
noncomputable def c97 : VerifiedNonhalting4 := ⟨c97M,
  GhostNGram.check_neverHalts c97M c97S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c97t_closed)⟩
noncomputable def c98M : Machine 4 := unpackMachine4 206617477
noncomputable def c98tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2abada769b8642b69da6e190a80769b8aaeb675a6e190ad9d69b8aaea000163198a800058c000000006018838000180aace0000602aba80769b8
noncomputable def c98tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xc556000ec748c40003b1d5d56000ec761558003b1daaeb69d973190ada765cc642a01d9732abad9d65cc642b67597300000003201
noncomputable def c98tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2936281720268) c98tlll c98tllr
noncomputable def c98tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x119675a106abada7672d642b69d9cb598ada7672daaeb6759cb590ad9d672daaea01d9cb590a807672d662a01d9cb598ad9d672d
noncomputable def c98tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x2330eb3ad56155baceb55c556eb3ad548c83aceb5523203b3ad548cc0eceb555d563b3ad561558eceb55c5563b3ad55755baceb55
noncomputable def c98tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 18885339201) c98tlrl c98tlrr
noncomputable def c98tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 18790968353) c98tll c98tlr
noncomputable def c98trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x8556eb4ed571558ed3b5523203b4ed55755bad3b5523313b3ad557558ed3b5585573b3ad57155ceceb5523213b3ad561558ed3b55
noncomputable def c98trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x800018388c400003825d560000e0b1558000382c5573b4ed548c84ed3b552320eb4ed55755ced3b5585573b4ed5404659d6861
noncomputable def c98trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3390267276117) c98trll c98trlr
noncomputable def c98trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x85573b3ab6a155baceada2320eb3ab69755ceceada85563b3ab688c80eceada8556000eb688cc0003ada5d563b3ab69755baceada
noncomputable def c98trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x118000100d755ced3ada85573b4eb688c84ed3ada5d56eb4eb6a155bad3ada5d563b4eb6a1558ed3ada23203b4eb688c83ad3ada
noncomputable def c98trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 603525540570) c98trrl c98trrr
noncomputable def c98tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1603499211482) c98trl c98trr
noncomputable def c98t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1603581832021) c98tl c98tr
noncomputable def c98S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x169daceb00769da6eb4c769cece759c3b380018000), (unpackWindows 12 3 5 0x2330cc5590ad57523200233155c2ab5d5646200020000), c98t⟩
theorem c98tlll_closed : every (GhostNGram.checkLocal c98M c98S 2) c98tlll.values = true := by
  decide +kernel
theorem c98tllr_closed : every (GhostNGram.checkLocal c98M c98S 2) c98tllr.values = true := by
  decide +kernel
theorem c98tll_closed : every (GhostNGram.checkLocal c98M c98S 2) c98tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2936281720268) c98tlll c98tllr (by decide +kernel) c98tlll_closed c98tllr_closed
theorem c98tlrl_closed : every (GhostNGram.checkLocal c98M c98S 2) c98tlrl.values = true := by
  decide +kernel
theorem c98tlrr_closed : every (GhostNGram.checkLocal c98M c98S 2) c98tlrr.values = true := by
  decide +kernel
theorem c98tlr_closed : every (GhostNGram.checkLocal c98M c98S 2) c98tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 18885339201) c98tlrl c98tlrr (by decide +kernel) c98tlrl_closed c98tlrr_closed
theorem c98tl_closed : every (GhostNGram.checkLocal c98M c98S 2) c98tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 18790968353) c98tll c98tlr (by decide +kernel) c98tll_closed c98tlr_closed
theorem c98trll_closed : every (GhostNGram.checkLocal c98M c98S 2) c98trll.values = true := by
  decide +kernel
theorem c98trlr_closed : every (GhostNGram.checkLocal c98M c98S 2) c98trlr.values = true := by
  decide +kernel
theorem c98trl_closed : every (GhostNGram.checkLocal c98M c98S 2) c98trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3390267276117) c98trll c98trlr (by decide +kernel) c98trll_closed c98trlr_closed
theorem c98trrl_closed : every (GhostNGram.checkLocal c98M c98S 2) c98trrl.values = true := by
  decide +kernel
theorem c98trrr_closed : every (GhostNGram.checkLocal c98M c98S 2) c98trrr.values = true := by
  decide +kernel
theorem c98trr_closed : every (GhostNGram.checkLocal c98M c98S 2) c98trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 603525540570) c98trrl c98trrr (by decide +kernel) c98trrl_closed c98trrr_closed
theorem c98tr_closed : every (GhostNGram.checkLocal c98M c98S 2) c98tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1603499211482) c98trl c98trr (by decide +kernel) c98trl_closed c98trr_closed
theorem c98t_closed : every (GhostNGram.checkLocal c98M c98S 2) c98t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1603581832021) c98tl c98tr (by decide +kernel) c98tl_closed c98tr_closed
noncomputable def c98 : VerifiedNonhalting4 := ⟨c98M,
  GhostNGram.check_neverHalts c98M c98S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c98t_closed)⟩
noncomputable def c99M : Machine 4 := unpackMachine4 206617497
noncomputable def c99tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30c13c07f01030430100c0c3030f3301
noncomputable def c99tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf00c00e000c0f2c334032c0cb0f2
noncomputable def c99t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c99tl c99tr
noncomputable def c99S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c99t⟩
theorem c99tl_closed : every (GhostNGram.checkLocal c99M c99S 1) c99tl.values = true := by
  decide +kernel
theorem c99tr_closed : every (GhostNGram.checkLocal c99M c99S 1) c99tr.values = true := by
  decide +kernel
theorem c99t_closed : every (GhostNGram.checkLocal c99M c99S 1) c99t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c99tl c99tr (by decide +kernel) c99tl_closed c99tr_closed
noncomputable def c99 : VerifiedNonhalting4 := ⟨c99M,
  GhostNGram.check_neverHalts c99M c99S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c99t_closed)⟩
noncomputable def c100M : Machine 4 := unpackMachine4 206633237
noncomputable def c100tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30cdc304cc10334c0c00c303030c00c1
noncomputable def c100tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c0c303cc0f00e03cb0f20038003
noncomputable def c100t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c100tl c100tr
noncomputable def c100S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c100t⟩
theorem c100tl_closed : every (GhostNGram.checkLocal c100M c100S 1) c100tl.values = true := by
  decide +kernel
theorem c100tr_closed : every (GhostNGram.checkLocal c100M c100S 1) c100tr.values = true := by
  decide +kernel
theorem c100t_closed : every (GhostNGram.checkLocal c100M c100S 1) c100t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c100tl c100tr (by decide +kernel) c100tl_closed c100tr_closed
noncomputable def c100 : VerifiedNonhalting4 := ⟨c100M,
  GhostNGram.check_neverHalts c100M c100S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c100t_closed)⟩
noncomputable def c101M : Machine 4 := unpackMachine4 206633257
noncomputable def c101t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3c0c303cc0c00e03cb0f2000f0cdc3040cdc00403030c0c0c0304032
noncomputable def c101S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c101t⟩
theorem c101t_closed : every (GhostNGram.checkLocal c101M c101S 1) c101t.values = true := by
  decide +kernel
noncomputable def c101 : VerifiedNonhalting4 := ⟨c101M,
  GhostNGram.check_neverHalts c101M c101S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c101t_closed)⟩
noncomputable def c102M : Machine 4 := unpackMachine4 206633277
noncomputable def c102t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3c0c303cc0c00e03cb0f2000c03203370cd030403030c0c0cc307032
noncomputable def c102S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c102t⟩
theorem c102t_closed : every (GhostNGram.checkLocal c102M c102S 1) c102t.values = true := by
  decide +kernel
noncomputable def c102 : VerifiedNonhalting4 := ⟨c102M,
  GhostNGram.check_neverHalts c102M c102S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c102t_closed)⟩
noncomputable def c103M : Machine 4 := unpackMachine4 206633297
noncomputable def c103t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3c0c303cc0c003c3c800ec00c03203370cd030403030c0c0cc3040f2
noncomputable def c103S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c103t⟩
theorem c103t_closed : every (GhostNGram.checkLocal c103M c103S 1) c103t.values = true := by
  decide +kernel
noncomputable def c103 : VerifiedNonhalting4 := ⟨c103M,
  GhostNGram.check_neverHalts c103M c103S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c103t_closed)⟩
noncomputable def c104M : Machine 4 := unpackMachine4 206633337
noncomputable def c104t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30c0c03203c800e30300c100c0c3000300cd
noncomputable def c104S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c104t⟩
theorem c104t_closed : every (GhostNGram.checkLocal c104M c104S 1) c104t.values = true := by
  decide +kernel
noncomputable def c104 : VerifiedNonhalting4 := ⟨c104M,
  GhostNGram.check_neverHalts c104M c104S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c104t_closed)⟩
noncomputable def c105M : Machine 4 := unpackMachine4 206633377
noncomputable def c105t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0c0f2003800303040cd00c0c303030032
noncomputable def c105S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c105t⟩
theorem c105t_closed : every (GhostNGram.checkLocal c105M c105S 1) c105t.values = true := by
  decide +kernel
noncomputable def c105 : VerifiedNonhalting4 := ⟨c105M,
  GhostNGram.check_neverHalts c105M c105S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c105t_closed)⟩
noncomputable def c106M : Machine 4 := unpackMachine4 206633457
noncomputable def c106tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x32c3040cdc337c0100c0c3030f00c1
noncomputable def c106tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc0f3033c0c00303cb0f20038303
noncomputable def c106t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c106tl c106tr
noncomputable def c106S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c106t⟩
theorem c106tl_closed : every (GhostNGram.checkLocal c106M c106S 1) c106tl.values = true := by
  decide +kernel
theorem c106tr_closed : every (GhostNGram.checkLocal c106M c106S 1) c106tr.values = true := by
  decide +kernel
theorem c106t_closed : every (GhostNGram.checkLocal c106M c106S 1) c106t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c106tl c106tr (by decide +kernel) c106tl_closed c106tr_closed
noncomputable def c106 : VerifiedNonhalting4 := ⟨c106M,
  GhostNGram.check_neverHalts c106M c106S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c106t_closed)⟩
noncomputable def c107M : Machine 4 := unpackMachine4 206633497
noncomputable def c107tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303203370cd00c80c100c0c3030f30c1
noncomputable def c107tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc0f3033c0fc03c3c800e000c303
noncomputable def c107t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c107tl c107tr
noncomputable def c107S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c107t⟩
theorem c107tl_closed : every (GhostNGram.checkLocal c107M c107S 1) c107tl.values = true := by
  decide +kernel
theorem c107tr_closed : every (GhostNGram.checkLocal c107M c107S 1) c107tr.values = true := by
  decide +kernel
theorem c107t_closed : every (GhostNGram.checkLocal c107M c107S 1) c107t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c107tl c107tr (by decide +kernel) c107tl_closed c107tr_closed
noncomputable def c107 : VerifiedNonhalting4 := ⟨c107M,
  GhostNGram.check_neverHalts c107M c107S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c107t_closed)⟩
noncomputable def c108M : Machine 4 := unpackMachine4 24526673217
noncomputable def c108t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3f03fc3c3000c0c300fc03200380c100c0c3003f40ce
noncomputable def c108S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c108t⟩
theorem c108t_closed : every (GhostNGram.checkLocal c108M c108S 1) c108t.values = true := by
  decide +kernel
noncomputable def c108 : VerifiedNonhalting4 := ⟨c108M,
  GhostNGram.check_neverHalts c108M c108S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c108t_closed)⟩
noncomputable def c109M : Machine 4 := unpackMachine4 2766689217
noncomputable def c109tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfd03043c100f43f000c0c3003c0001
noncomputable def c109tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c00f033c3ce00c800e0338003
noncomputable def c109t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c109tl c109tr
noncomputable def c109S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c109t⟩
theorem c109tl_closed : every (GhostNGram.checkLocal c109M c109S 1) c109tl.values = true := by
  decide +kernel
theorem c109tr_closed : every (GhostNGram.checkLocal c109M c109S 1) c109tr.values = true := by
  decide +kernel
theorem c109t_closed : every (GhostNGram.checkLocal c109M c109S 1) c109t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c109tl c109tr (by decide +kernel) c109tl_closed c109tr_closed
noncomputable def c109 : VerifiedNonhalting4 := ⟨c109M,
  GhostNGram.check_neverHalts c109M c109S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c109t_closed)⟩
noncomputable def c110M : Machine 4 := unpackMachine4 4046689217
noncomputable def c110t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33c3cf000c0ce0f3800f00c83c103f43f000c0c30030400e
noncomputable def c110S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c110t⟩
theorem c110t_closed : every (GhostNGram.checkLocal c110M c110S 1) c110t.values = true := by
  decide +kernel
noncomputable def c110 : VerifiedNonhalting4 := ⟨c110M,
  GhostNGram.check_neverHalts c110M c110S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c110t_closed)⟩
noncomputable def c111M : Machine 4 := unpackMachine4 5326689217
noncomputable def c111t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33c3cf000c0ce0f3800f00c83c103f43f000c0c30030400e
noncomputable def c111S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c111t⟩
theorem c111t_closed : every (GhostNGram.checkLocal c111M c111S 1) c111t.values = true := by
  decide +kernel
noncomputable def c111 : VerifiedNonhalting4 := ⟨c111M,
  GhostNGram.check_neverHalts c111M c111S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c111t_closed)⟩
noncomputable def c112M : Machine 4 := unpackMachine4 7886689217
noncomputable def c112t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xcf0000c00c300c3800320003803ce03f0400c1033040330000c0303000fc000fd
noncomputable def c112S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0x3c3300), (unpackWindows 1 3 2 0x0), c112t⟩
theorem c112t_closed : every (GhostNGram.checkLocal c112M c112S 2) c112t.values = true := by
  decide +kernel
noncomputable def c112 : VerifiedNonhalting4 := ⟨c112M,
  GhostNGram.check_neverHalts c112M c112S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c112t_closed)⟩
noncomputable def c113M : Machine 4 := unpackMachine4 10446689217
noncomputable def c113tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fd03043c103f43f000c0c3033c0ff0
noncomputable def c113tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c00f033c3ce0cc800e0338003
noncomputable def c113t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c113tl c113tr
noncomputable def c113S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c113t⟩
theorem c113tl_closed : every (GhostNGram.checkLocal c113M c113S 1) c113tl.values = true := by
  decide +kernel
theorem c113tr_closed : every (GhostNGram.checkLocal c113M c113S 1) c113tr.values = true := by
  decide +kernel
theorem c113t_closed : every (GhostNGram.checkLocal c113M c113S 1) c113t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c113tl c113tr (by decide +kernel) c113tl_closed c113tr_closed
noncomputable def c113 : VerifiedNonhalting4 := ⟨c113M,
  GhostNGram.check_neverHalts c113M c113S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c113t_closed)⟩
noncomputable def c114M : Machine 4 := unpackMachine4 16846689217
noncomputable def c114tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xff0400fd03f070fc133f04c3f00030403f0000c03030c0fc300c1
noncomputable def c114tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xffc03fcc3ce0000cc0030c03803ce000cb00320003b03ce
noncomputable def c114t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196861) c114tl c114tr
noncomputable def c114S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xccc00), c114t⟩
theorem c114tl_closed : every (GhostNGram.checkLocal c114M c114S 2) c114tl.values = true := by
  decide +kernel
theorem c114tr_closed : every (GhostNGram.checkLocal c114M c114S 2) c114tr.values = true := by
  decide +kernel
theorem c114t_closed : every (GhostNGram.checkLocal c114M c114S 2) c114t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196861) c114tl c114tr (by decide +kernel) c114tl_closed c114tr_closed
noncomputable def c114 : VerifiedNonhalting4 := ⟨c114M,
  GhostNGram.check_neverHalts c114M c114S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c114t_closed)⟩
noncomputable def c115M : Machine 4 := unpackMachine4 20686689217
noncomputable def c115t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff00fc0ff0f3800e033800303f40c10f040f000c0c300fc0032
noncomputable def c115S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c115t⟩
theorem c115t_closed : every (GhostNGram.checkLocal c115M c115S 1) c115t.values = true := by
  decide +kernel
noncomputable def c115 : VerifiedNonhalting4 := ⟨c115M,
  GhostNGram.check_neverHalts c115M c115S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c115t_closed)⟩
noncomputable def c116M : Machine 4 := unpackMachine4 21966689217
noncomputable def c116t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fc3ff000c0ce0f3803f00c83c103f43f000c0c30030400e
noncomputable def c116S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c116t⟩
theorem c116t_closed : every (GhostNGram.checkLocal c116M c116S 1) c116t.values = true := by
  decide +kernel
noncomputable def c116 : VerifiedNonhalting4 := ⟨c116M,
  GhostNGram.check_neverHalts c116M c116S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c116t_closed)⟩
noncomputable def c117M : Machine 4 := unpackMachine4 24526689217
noncomputable def c117t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffc03f03fc0c30f380030f0c00e03f4032030403030c03f00f040ce
noncomputable def c117S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c117t⟩
theorem c117t_closed : every (GhostNGram.checkLocal c117M c117S 1) c117t.values = true := by
  decide +kernel
noncomputable def c117 : VerifiedNonhalting4 := ⟨c117M,
  GhostNGram.check_neverHalts c117M c117S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c117t_closed)⟩
noncomputable def c118M : Machine 4 := unpackMachine4 1486697217
noncomputable def c118t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c00e03380030f040fd00c0c300304032
noncomputable def c118S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c118t⟩
theorem c118t_closed : every (GhostNGram.checkLocal c118M c118S 1) c118t.values = true := by
  decide +kernel
noncomputable def c118 : VerifiedNonhalting4 := ⟨c118M,
  GhostNGram.check_neverHalts c118M c118S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c118t_closed)⟩
noncomputable def c119M : Machine 4 := unpackMachine4 2766697217
noncomputable def c119t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3003c03200380ce03043c100c0c3000040fd
noncomputable def c119S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c119t⟩
theorem c119t_closed : every (GhostNGram.checkLocal c119M c119S 1) c119t.values = true := by
  decide +kernel
noncomputable def c119 : VerifiedNonhalting4 := ⟨c119M,
  GhostNGram.check_neverHalts c119M c119S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c119t_closed)⟩
noncomputable def c120M : Machine 4 := unpackMachine4 4046697217
noncomputable def c120t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c00e03380030f040fd00c0c300304032
noncomputable def c120S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c120t⟩
theorem c120t_closed : every (GhostNGram.checkLocal c120M c120S 1) c120t.values = true := by
  decide +kernel
noncomputable def c120 : VerifiedNonhalting4 := ⟨c120M,
  GhostNGram.check_neverHalts c120M c120S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c120t_closed)⟩
noncomputable def c121M : Machine 4 := unpackMachine4 5326697217
noncomputable def c121t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c00e03380030f040fd00c0c300304032
noncomputable def c121S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c121t⟩
theorem c121t_closed : every (GhostNGram.checkLocal c121M c121S 1) c121t.values = true := by
  decide +kernel
noncomputable def c121 : VerifiedNonhalting4 := ⟨c121M,
  GhostNGram.check_neverHalts c121M c121S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c121t_closed)⟩
noncomputable def c122M : Machine 4 := unpackMachine4 7886697217
noncomputable def c122t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c00e03380030f040fd00c0c300304032
noncomputable def c122S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c122t⟩
theorem c122t_closed : every (GhostNGram.checkLocal c122M c122S 1) c122t.values = true := by
  decide +kernel
noncomputable def c122 : VerifiedNonhalting4 := ⟨c122M,
  GhostNGram.check_neverHalts c122M c122S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c122t_closed)⟩
noncomputable def c123M : Machine 4 := unpackMachine4 9166697217
noncomputable def c123t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3003c03200380ce03043c100c0c3000040fd
noncomputable def c123S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c123t⟩
theorem c123t_closed : every (GhostNGram.checkLocal c123M c123S 1) c123t.values = true := by
  decide +kernel
noncomputable def c123 : VerifiedNonhalting4 := ⟨c123M,
  GhostNGram.check_neverHalts c123M c123S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c123t_closed)⟩
noncomputable def c124M : Machine 4 := unpackMachine4 10446697217
noncomputable def c124t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c00e03380030f040fd00c0c300304032
noncomputable def c124S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c124t⟩
theorem c124t_closed : every (GhostNGram.checkLocal c124M c124S 1) c124t.values = true := by
  decide +kernel
noncomputable def c124 : VerifiedNonhalting4 := ⟨c124M,
  GhostNGram.check_neverHalts c124M c124S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c124t_closed)⟩
noncomputable def c125M : Machine 4 := unpackMachine4 11726697217
noncomputable def c125t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c00e03380030f040fd00c0c300304032
noncomputable def c125S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c125t⟩
theorem c125t_closed : every (GhostNGram.checkLocal c125M c125S 1) c125t.values = true := by
  decide +kernel
noncomputable def c125 : VerifiedNonhalting4 := ⟨c125M,
  GhostNGram.check_neverHalts c125M c125S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c125t_closed)⟩
noncomputable def c126M : Machine 4 := unpackMachine4 14286697217
noncomputable def c126t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc00e03380030f040fd00c0c300304032
noncomputable def c126S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c126t⟩
theorem c126t_closed : every (GhostNGram.checkLocal c126M c126S 1) c126t.values = true := by
  decide +kernel
noncomputable def c126 : VerifiedNonhalting4 := ⟨c126M,
  GhostNGram.check_neverHalts c126M c126S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c126t_closed)⟩
noncomputable def c127M : Machine 4 := unpackMachine4 15566697217
noncomputable def c127tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f043c1cf040c100c0c3030070c1
noncomputable def c127tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff0ce000c00ec3f4032c0c80ce
noncomputable def c127t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c127tl c127tr
noncomputable def c127S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c127t⟩
theorem c127tl_closed : every (GhostNGram.checkLocal c127M c127S 1) c127tl.values = true := by
  decide +kernel
theorem c127tr_closed : every (GhostNGram.checkLocal c127M c127S 1) c127tr.values = true := by
  decide +kernel
theorem c127t_closed : every (GhostNGram.checkLocal c127M c127S 1) c127t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c127tl c127tr (by decide +kernel) c127tl_closed c127tr_closed
noncomputable def c127 : VerifiedNonhalting4 := ⟨c127M,
  GhostNGram.check_neverHalts c127M c127S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c127t_closed)⟩
noncomputable def c128M : Machine 4 := unpackMachine4 16846697217
noncomputable def c128tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc32cff403233f40fdc3f43fdcf070c10f07c3000c0c300304fc1
noncomputable def c128tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33ffc3fc3ffc0ff00300fc0ff3f383cecf3b0ce30380ce3338003
noncomputable def c128t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 14) c128tl c128tr
noncomputable def c128S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c128t⟩
theorem c128tl_closed : every (GhostNGram.checkLocal c128M c128S 1) c128tl.values = true := by
  decide +kernel
theorem c128tr_closed : every (GhostNGram.checkLocal c128M c128S 1) c128tr.values = true := by
  decide +kernel
theorem c128t_closed : every (GhostNGram.checkLocal c128M c128S 1) c128t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 14) c128tl c128tr (by decide +kernel) c128tl_closed c128tr_closed
noncomputable def c128 : VerifiedNonhalting4 := ⟨c128M,
  GhostNGram.check_neverHalts c128M c128S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c128t_closed)⟩
noncomputable def c129M : Machine 4 := unpackMachine4 18126697217
noncomputable def c129tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f73c13f070c100c0c3003043c1
noncomputable def c129tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc003300c0ce00cb032003b0ce
noncomputable def c129t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c129tl c129tr
noncomputable def c129S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c129t⟩
theorem c129tl_closed : every (GhostNGram.checkLocal c129M c129S 1) c129tl.values = true := by
  decide +kernel
theorem c129tr_closed : every (GhostNGram.checkLocal c129M c129S 1) c129tr.values = true := by
  decide +kernel
theorem c129t_closed : every (GhostNGram.checkLocal c129M c129S 1) c129t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c129tl c129tr (by decide +kernel) c129tl_closed c129tr_closed
noncomputable def c129 : VerifiedNonhalting4 := ⟨c129M,
  GhostNGram.check_neverHalts c129M c129S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c129t_closed)⟩
noncomputable def c130M : Machine 4 := unpackMachine4 20686697217
noncomputable def c130t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x300fc03200380ce03043c100c0c3003c00fd
noncomputable def c130S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c130t⟩
theorem c130t_closed : every (GhostNGram.checkLocal c130M c130S 1) c130t.values = true := by
  decide +kernel
noncomputable def c130 : VerifiedNonhalting4 := ⟨c130M,
  GhostNGram.check_neverHalts c130M c130S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c130t_closed)⟩
noncomputable def c131M : Machine 4 := unpackMachine4 21966697217
noncomputable def c131t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc00e03380030f040fd00c0c300304032
noncomputable def c131S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c131t⟩
theorem c131t_closed : every (GhostNGram.checkLocal c131M c131S 1) c131t.values = true := by
  decide +kernel
noncomputable def c131 : VerifiedNonhalting4 := ⟨c131M,
  GhostNGram.check_neverHalts c131M c131S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c131t_closed)⟩
noncomputable def c132M : Machine 4 := unpackMachine4 24526697217
noncomputable def c132t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc300fc00e03380030f040fd00c0c300304032
noncomputable def c132S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c132t⟩
theorem c132t_closed : every (GhostNGram.checkLocal c132M c132S 1) c132t.values = true := by
  decide +kernel
noncomputable def c132 : VerifiedNonhalting4 := ⟨c132M,
  GhostNGram.check_neverHalts c132M c132S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c132t_closed)⟩
noncomputable def c133M : Machine 4 := unpackMachine4 206705237
noncomputable def c133t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfff2003b3f200c83f23fc80fd03070c1333003030c300cf3330fd
noncomputable def c133S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c133t⟩
theorem c133t_closed : every (GhostNGram.checkLocal c133M c133S 1) c133t.values = true := by
  decide +kernel
noncomputable def c133 : VerifiedNonhalting4 := ⟨c133M,
  GhostNGram.check_neverHalts c133M c133S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c133t_closed)⟩
noncomputable def c134M : Machine 4 := unpackMachine4 206705257
noncomputable def c134tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f40c1c30703d3333ccc00c0c30f033001
noncomputable def c134tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33fcbff200383f200c8cf2f3cb3f2
noncomputable def c134t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c134tl c134tr
noncomputable def c134S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c134t⟩
theorem c134tl_closed : every (GhostNGram.checkLocal c134M c134S 1) c134tl.values = true := by
  decide +kernel
theorem c134tr_closed : every (GhostNGram.checkLocal c134M c134S 1) c134tr.values = true := by
  decide +kernel
theorem c134t_closed : every (GhostNGram.checkLocal c134M c134S 1) c134t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c134tl c134tr (by decide +kernel) c134tl_closed c134tr_closed
noncomputable def c134 : VerifiedNonhalting4 := ⟨c134M,
  GhostNGram.check_neverHalts c134M c134S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c134t_closed)⟩
noncomputable def c135M : Machine 4 := unpackMachine4 206705277
noncomputable def c135t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc00ec038ff20fcb3f2ffcb0fdc3040fdf33003030c0ccc0304032
noncomputable def c135S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c135t⟩
theorem c135t_closed : every (GhostNGram.checkLocal c135M c135S 1) c135t.values = true := by
  decide +kernel
noncomputable def c135 : VerifiedNonhalting4 := ⟨c135M,
  GhostNGram.check_neverHalts c135M c135S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c135t_closed)⟩
noncomputable def c136M : Machine 4 := unpackMachine4 206705337
noncomputable def c136tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xffc030f00f3c033f00f0c03330000c03030030c03f30
noncomputable def c136tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3ccc03c303f0c0c330030c0c0300c0c0f030330c
noncomputable def c136tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12) c136tll c136tlr
noncomputable def c136trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3cc80032030c80332033f403fd0ff3000c1003f40ffd
noncomputable def c136trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf030000c0c0300c0c000e033c803f203fc80c0e
noncomputable def c136tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 242) c136trl c136trr
noncomputable def c136t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13260) c136tl c136tr
noncomputable def c136S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 1 3 2 0x0), c136t⟩
theorem c136tll_closed : every (GhostNGram.checkLocal c136M c136S 2) c136tll.values = true := by
  decide +kernel
theorem c136tlr_closed : every (GhostNGram.checkLocal c136M c136S 2) c136tlr.values = true := by
  decide +kernel
theorem c136tl_closed : every (GhostNGram.checkLocal c136M c136S 2) c136tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12) c136tll c136tlr (by decide +kernel) c136tll_closed c136tlr_closed
theorem c136trl_closed : every (GhostNGram.checkLocal c136M c136S 2) c136trl.values = true := by
  decide +kernel
theorem c136trr_closed : every (GhostNGram.checkLocal c136M c136S 2) c136trr.values = true := by
  decide +kernel
theorem c136tr_closed : every (GhostNGram.checkLocal c136M c136S 2) c136tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 242) c136trl c136trr (by decide +kernel) c136trl_closed c136trr_closed
theorem c136t_closed : every (GhostNGram.checkLocal c136M c136S 2) c136t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13260) c136tl c136tr (by decide +kernel) c136tl_closed c136tr_closed
noncomputable def c136 : VerifiedNonhalting4 := ⟨c136M,
  GhostNGram.check_neverHalts c136M c136S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c136t_closed)⟩
noncomputable def c137M : Machine 4 := unpackMachine4 206705377
noncomputable def c137t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3030c3f2003830e03040fd00c0c303330032
noncomputable def c137S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c137t⟩
theorem c137t_closed : every (GhostNGram.checkLocal c137M c137S 1) c137t.values = true := by
  decide +kernel
noncomputable def c137 : VerifiedNonhalting4 := ⟨c137M,
  GhostNGram.check_neverHalts c137M c137S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c137t_closed)⟩
noncomputable def c138M : Machine 4 := unpackMachine4 206705477
noncomputable def c138tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3f70c103f7cfc00c0c3033f00c1
noncomputable def c138tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc00fc0e000fff20fcb3f23fc800e
noncomputable def c138t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c138tl c138tr
noncomputable def c138S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c138t⟩
theorem c138tl_closed : every (GhostNGram.checkLocal c138M c138S 1) c138tl.values = true := by
  decide +kernel
theorem c138tr_closed : every (GhostNGram.checkLocal c138M c138S 1) c138tr.values = true := by
  decide +kernel
theorem c138t_closed : every (GhostNGram.checkLocal c138M c138S 1) c138t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c138tl c138tr (by decide +kernel) c138tl_closed c138tr_closed
noncomputable def c138 : VerifiedNonhalting4 := ⟨c138M,
  GhostNGram.check_neverHalts c138M c138S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c138t_closed)⟩
noncomputable def c139M : Machine 4 := unpackMachine4 1486713217
noncomputable def c139t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c0ce000c3c303f403200c0c30030400e
noncomputable def c139S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c139t⟩
theorem c139t_closed : every (GhostNGram.checkLocal c139M c139S 1) c139t.values = true := by
  decide +kernel
noncomputable def c139 : VerifiedNonhalting4 := ⟨c139M,
  GhostNGram.check_neverHalts c139M c139S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c139t_closed)⟩
noncomputable def c140M : Machine 4 := unpackMachine4 2766713217
noncomputable def c140t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3003c00e033800303040fd00c0c300004032
noncomputable def c140S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c140t⟩
theorem c140t_closed : every (GhostNGram.checkLocal c140M c140S 1) c140t.values = true := by
  decide +kernel
noncomputable def c140 : VerifiedNonhalting4 := ⟨c140M,
  GhostNGram.check_neverHalts c140M c140S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c140t_closed)⟩
noncomputable def c141M : Machine 4 := unpackMachine4 4046713217
noncomputable def c141t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c0ce000c3c303f403200c0c30030400e
noncomputable def c141S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c141t⟩
theorem c141t_closed : every (GhostNGram.checkLocal c141M c141S 1) c141t.values = true := by
  decide +kernel
noncomputable def c141 : VerifiedNonhalting4 := ⟨c141M,
  GhostNGram.check_neverHalts c141M c141S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c141t_closed)⟩
noncomputable def c142M : Machine 4 := unpackMachine4 5326713217
noncomputable def c142t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c0ce000c3c303f403200c0c30030400e
noncomputable def c142S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c142t⟩
theorem c142t_closed : every (GhostNGram.checkLocal c142M c142S 1) c142t.values = true := by
  decide +kernel
noncomputable def c142 : VerifiedNonhalting4 := ⟨c142M,
  GhostNGram.check_neverHalts c142M c142S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c142t_closed)⟩
noncomputable def c143M : Machine 4 := unpackMachine4 7886713217
noncomputable def c143t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c0ce000c3c303f403200c0c30030400e
noncomputable def c143S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c143t⟩
theorem c143t_closed : every (GhostNGram.checkLocal c143M c143S 1) c143t.values = true := by
  decide +kernel
noncomputable def c143 : VerifiedNonhalting4 := ⟨c143M,
  GhostNGram.check_neverHalts c143M c143S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c143t_closed)⟩
noncomputable def c144M : Machine 4 := unpackMachine4 9166713217
noncomputable def c144t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3003c00e033800303040fd00c0c300004032
noncomputable def c144S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c144t⟩
theorem c144t_closed : every (GhostNGram.checkLocal c144M c144S 1) c144t.values = true := by
  decide +kernel
noncomputable def c144 : VerifiedNonhalting4 := ⟨c144M,
  GhostNGram.check_neverHalts c144M c144S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c144t_closed)⟩
noncomputable def c145M : Machine 4 := unpackMachine4 10446713217
noncomputable def c145t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c0ce000c3c303f403200c0c30030400e
noncomputable def c145S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c145t⟩
theorem c145t_closed : every (GhostNGram.checkLocal c145M c145S 1) c145t.values = true := by
  decide +kernel
noncomputable def c145 : VerifiedNonhalting4 := ⟨c145M,
  GhostNGram.check_neverHalts c145M c145S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c145t_closed)⟩
noncomputable def c146M : Machine 4 := unpackMachine4 11726713217
noncomputable def c146t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c0ce000c3c303f403200c0c30030400e
noncomputable def c146S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c146t⟩
theorem c146t_closed : every (GhostNGram.checkLocal c146M c146S 1) c146t.values = true := by
  decide +kernel
noncomputable def c146 : VerifiedNonhalting4 := ⟨c146M,
  GhostNGram.check_neverHalts c146M c146S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c146t_closed)⟩
noncomputable def c147M : Machine 4 := unpackMachine4 14286713217
noncomputable def c147t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc0ce000c3c303f403200c0c30030400e
noncomputable def c147S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c147t⟩
theorem c147t_closed : every (GhostNGram.checkLocal c147M c147S 1) c147t.values = true := by
  decide +kernel
noncomputable def c147 : VerifiedNonhalting4 := ⟨c147M,
  GhostNGram.check_neverHalts c147M c147S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c147t_closed)⟩
noncomputable def c148M : Machine 4 := unpackMachine4 15566713217
noncomputable def c148tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc80fdc3f40c100c0c3030070c1
noncomputable def c148tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3c33f0c00300380cec3383c3
noncomputable def c148t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c148tl c148tr
noncomputable def c148S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c148t⟩
theorem c148tl_closed : every (GhostNGram.checkLocal c148M c148S 1) c148tl.values = true := by
  decide +kernel
theorem c148tr_closed : every (GhostNGram.checkLocal c148M c148S 1) c148tr.values = true := by
  decide +kernel
theorem c148t_closed : every (GhostNGram.checkLocal c148M c148S 1) c148t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c148tl c148tr (by decide +kernel) c148tl_closed c148tr_closed
noncomputable def c148 : VerifiedNonhalting4 := ⟨c148M,
  GhostNGram.check_neverHalts c148M c148S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c148t_closed)⟩
noncomputable def c149M : Machine 4 := unpackMachine4 16846713217
noncomputable def c149tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc32003b0fd33f403203070c100c0c30f0c00fd
noncomputable def c149tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcffc03fc0fc3ff0f0f3c3c338cce000cfc3
noncomputable def c149t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 206) c149tl c149tr
noncomputable def c149S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c149t⟩
theorem c149tl_closed : every (GhostNGram.checkLocal c149M c149S 1) c149tl.values = true := by
  decide +kernel
theorem c149tr_closed : every (GhostNGram.checkLocal c149M c149S 1) c149tr.values = true := by
  decide +kernel
theorem c149t_closed : every (GhostNGram.checkLocal c149M c149S 1) c149t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 206) c149tl c149tr (by decide +kernel) c149tl_closed c149tr_closed
noncomputable def c149 : VerifiedNonhalting4 := ⟨c149M,
  GhostNGram.check_neverHalts c149M c149S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c149t_closed)⟩
noncomputable def c150M : Machine 4 := unpackMachine4 18126713217
noncomputable def c150tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0cb0fd00cb0c100c0c3003040fd
noncomputable def c150tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3c33f0cc03033b0ce000c3c3
noncomputable def c150t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 14) c150tl c150tr
noncomputable def c150S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c150t⟩
theorem c150tl_closed : every (GhostNGram.checkLocal c150M c150S 1) c150tl.values = true := by
  decide +kernel
theorem c150tr_closed : every (GhostNGram.checkLocal c150M c150S 1) c150tr.values = true := by
  decide +kernel
theorem c150t_closed : every (GhostNGram.checkLocal c150M c150S 1) c150t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 14) c150tl c150tr (by decide +kernel) c150tl_closed c150tr_closed
noncomputable def c150 : VerifiedNonhalting4 := ⟨c150M,
  GhostNGram.check_neverHalts c150M c150S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c150t_closed)⟩
noncomputable def c151M : Machine 4 := unpackMachine4 20686713217
noncomputable def c151t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0c03f00380ce000c3c103f40f000c0c300304032
noncomputable def c151S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c151t⟩
theorem c151t_closed : every (GhostNGram.checkLocal c151M c151S 1) c151t.values = true := by
  decide +kernel
noncomputable def c151 : VerifiedNonhalting4 := ⟨c151M,
  GhostNGram.check_neverHalts c151M c151S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c151t_closed)⟩
noncomputable def c152M : Machine 4 := unpackMachine4 21966713217
noncomputable def c152t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc0ce000c3c303f403200c0c30030400e
noncomputable def c152S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c152t⟩
theorem c152t_closed : every (GhostNGram.checkLocal c152M c152S 1) c152t.values = true := by
  decide +kernel
noncomputable def c152 : VerifiedNonhalting4 := ⟨c152M,
  GhostNGram.check_neverHalts c152M c152S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c152t_closed)⟩
noncomputable def c153M : Machine 4 := unpackMachine4 24526713217
noncomputable def c153t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c300fc0ce000c0c303f403200c0c30030400e
noncomputable def c153S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c153t⟩
theorem c153t_closed : every (GhostNGram.checkLocal c153M c153S 1) c153t.values = true := by
  decide +kernel
noncomputable def c153 : VerifiedNonhalting4 := ⟨c153M,
  GhostNGram.check_neverHalts c153M c153S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c153t_closed)⟩
noncomputable def c154M : Machine 4 := unpackMachine4 1487361217
noncomputable def c154t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf00380ce000c3c100c00f00304032
noncomputable def c154S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c154t⟩
theorem c154t_closed : every (GhostNGram.checkLocal c154M c154S 1) c154t.values = true := by
  decide +kernel
noncomputable def c154 : VerifiedNonhalting4 := ⟨c154M,
  GhostNGram.check_neverHalts c154M c154S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c154t_closed)⟩
noncomputable def c155M : Machine 4 := unpackMachine4 2767361217
noncomputable def c155t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c00e033800303043c100c00f00004032
noncomputable def c155S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c155t⟩
theorem c155t_closed : every (GhostNGram.checkLocal c155M c155S 1) c155t.values = true := by
  decide +kernel
noncomputable def c155 : VerifiedNonhalting4 := ⟨c155M,
  GhostNGram.check_neverHalts c155M c155S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c155t_closed)⟩
noncomputable def c156M : Machine 4 := unpackMachine4 14287377217
noncomputable def c156t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x300fc00e033403203380c10f040f000c0c30000400d
noncomputable def c156S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c156t⟩
theorem c156t_closed : every (GhostNGram.checkLocal c156M c156S 1) c156t.values = true := by
  decide +kernel
noncomputable def c156 : VerifiedNonhalting4 := ⟨c156M,
  GhostNGram.check_neverHalts c156M c156S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c156t_closed)⟩
noncomputable def c157M : Machine 4 := unpackMachine4 14287385217
noncomputable def c157t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x300fc03200380ce03043c100c0c3003c00cd
noncomputable def c157S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c157t⟩
theorem c157t_closed : every (GhostNGram.checkLocal c157M c157S 1) c157t.values = true := by
  decide +kernel
noncomputable def c157 : VerifiedNonhalting4 := ⟨c157M,
  GhostNGram.check_neverHalts c157M c157S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c157t_closed)⟩
noncomputable def c158M : Machine 4 := unpackMachine4 14287393217
noncomputable def c158t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x300fc03200380ce03043c100c0c3003c00cd
noncomputable def c158S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c158t⟩
theorem c158t_closed : every (GhostNGram.checkLocal c158M c158S 1) c158t.values = true := by
  decide +kernel
noncomputable def c158 : VerifiedNonhalting4 := ⟨c158M,
  GhostNGram.check_neverHalts c158M c158S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c158t_closed)⟩
noncomputable def c159M : Machine 4 := unpackMachine4 14287409217
noncomputable def c159t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3f0000c00c300c3800320003800ce00f0400c1033040330000c03030003c000cd
noncomputable def c159S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 1 3 2 0x0), c159t⟩
theorem c159t_closed : every (GhostNGram.checkLocal c159M c159S 2) c159t.values = true := by
  decide +kernel
noncomputable def c159 : VerifiedNonhalting4 := ⟨c159M,
  GhostNGram.check_neverHalts c159M c159S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c159t_closed)⟩
noncomputable def c160M : Machine 4 := unpackMachine4 14287425217
noncomputable def c160tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3c10033433f00ffc000c10c3c00cf0000c03030003c03cf0
noncomputable def c160tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33f03cfc0cce0000c003f03cc8000e03f34003200cc800ce
noncomputable def c160t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 973) c160tl c160tr
noncomputable def c160S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 1 3 2 0x0), c160t⟩
theorem c160tl_closed : every (GhostNGram.checkLocal c160M c160S 2) c160tl.values = true := by
  decide +kernel
theorem c160tr_closed : every (GhostNGram.checkLocal c160M c160S 2) c160tr.values = true := by
  decide +kernel
theorem c160t_closed : every (GhostNGram.checkLocal c160M c160S 2) c160t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 973) c160tl c160tr (by decide +kernel) c160tl_closed c160tr_closed
noncomputable def c160 : VerifiedNonhalting4 := ⟨c160M,
  GhostNGram.check_neverHalts c160M c160S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c160t_closed)⟩
noncomputable def c161M : Machine 4 := unpackMachine4 14287457217
noncomputable def c161tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3d03f40c10f04c3d33c3cf000c0c3003c3c01
noncomputable def c161tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc00e0338003fff4032f3f43fd3ff7032
noncomputable def c161t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c161tl c161tr
noncomputable def c161S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c161t⟩
theorem c161tl_closed : every (GhostNGram.checkLocal c161M c161S 1) c161tl.values = true := by
  decide +kernel
theorem c161tr_closed : every (GhostNGram.checkLocal c161M c161S 1) c161tr.values = true := by
  decide +kernel
theorem c161t_closed : every (GhostNGram.checkLocal c161M c161S 1) c161t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c161tl c161tr (by decide +kernel) c161tl_closed c161tr_closed
noncomputable def c161 : VerifiedNonhalting4 := ⟨c161M,
  GhostNGram.check_neverHalts c161M c161S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c161t_closed)⟩
noncomputable def c162M : Machine 4 := unpackMachine4 14287465217
noncomputable def c162tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfc1c3043c1cf070f000c0c3003c00c1
noncomputable def c162tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fc338003c00cc0ec3f403200380ce
noncomputable def c162t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c162tl c162tr
noncomputable def c162S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c162t⟩
theorem c162tl_closed : every (GhostNGram.checkLocal c162M c162S 1) c162tl.values = true := by
  decide +kernel
theorem c162tr_closed : every (GhostNGram.checkLocal c162M c162S 1) c162tr.values = true := by
  decide +kernel
theorem c162t_closed : every (GhostNGram.checkLocal c162M c162S 1) c162t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c162tl c162tr (by decide +kernel) c162tl_closed c162tr_closed
noncomputable def c162 : VerifiedNonhalting4 := ⟨c162M,
  GhostNGram.check_neverHalts c162M c162S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c162t_closed)⟩
noncomputable def c163M : Machine 4 := unpackMachine4 14287473217
noncomputable def c163t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0fc03f30fc0ce00c800e000ccfd0f040fd03c003030c3c300307cfd
noncomputable def c163S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c163t⟩
theorem c163t_closed : every (GhostNGram.checkLocal c163M c163S 1) c163t.values = true := by
  decide +kernel
noncomputable def c163 : VerifiedNonhalting4 := ⟨c163M,
  GhostNGram.check_neverHalts c163M c163S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c163t_closed)⟩
noncomputable def c164M : Machine 4 := unpackMachine4 14287497217
noncomputable def c164t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x300fc03200380ce03043c100c0c3003c00fd
noncomputable def c164S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c164t⟩
theorem c164t_closed : every (GhostNGram.checkLocal c164M c164S 1) c164t.values = true := by
  decide +kernel
noncomputable def c164 : VerifiedNonhalting4 := ⟨c164M,
  GhostNGram.check_neverHalts c164M c164S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c164t_closed)⟩
noncomputable def c165M : Machine 4 := unpackMachine4 14287513217
noncomputable def c165t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0c03f00380ce000c3c103f40f000c0c300304032
noncomputable def c165S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c165t⟩
theorem c165t_closed : every (GhostNGram.checkLocal c165M c165S 1) c165t.values = true := by
  decide +kernel
noncomputable def c165 : VerifiedNonhalting4 := ⟨c165M,
  GhostNGram.check_neverHalts c165M c165S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c165t_closed)⟩
noncomputable def c166M : Machine 4 := unpackMachine4 15567409217
noncomputable def c166tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf0400c10330430f0000c00f30003c03001
noncomputable def c166tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc000300f0c0f0e000c8c0320003800ce
noncomputable def c166t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 973) c166tl c166tr
noncomputable def c166S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0x3c3f00), (unpackWindows 2 3 2 0xc0), c166t⟩
theorem c166tl_closed : every (GhostNGram.checkLocal c166M c166S 2) c166tl.values = true := by
  decide +kernel
theorem c166tr_closed : every (GhostNGram.checkLocal c166M c166S 2) c166tr.values = true := by
  decide +kernel
theorem c166t_closed : every (GhostNGram.checkLocal c166M c166S 2) c166t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 973) c166tl c166tr (by decide +kernel) c166tl_closed c166tr_closed
noncomputable def c166 : VerifiedNonhalting4 := ⟨c166M,
  GhostNGram.check_neverHalts c166M c166S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c166t_closed)⟩
noncomputable def c167M : Machine 4 := unpackMachine4 15567425217
noncomputable def c167tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf3c30cf0333c030f0000c000f0c03c00cf0
noncomputable def c167tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc0f3433c100f3703c10030700c100f04c3c1
noncomputable def c167tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12289) c167tll c167tlr
noncomputable def c167tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xc3cff003f03cfc0003c3338ccce000fcc0ce0033b00ce33cc8c03203ccb0f32000380cce
noncomputable def c167t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50) c167tl c167tr
noncomputable def c167S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xfcc3f00), (unpackWindows 4 3 2 0xccc00), c167t⟩
theorem c167tll_closed : every (GhostNGram.checkLocal c167M c167S 2) c167tll.values = true := by
  decide +kernel
theorem c167tlr_closed : every (GhostNGram.checkLocal c167M c167S 2) c167tlr.values = true := by
  decide +kernel
theorem c167tl_closed : every (GhostNGram.checkLocal c167M c167S 2) c167tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12289) c167tll c167tlr (by decide +kernel) c167tll_closed c167tlr_closed
theorem c167tr_closed : every (GhostNGram.checkLocal c167M c167S 2) c167tr.values = true := by
  decide +kernel
theorem c167t_closed : every (GhostNGram.checkLocal c167M c167S 2) c167t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50) c167tl c167tr (by decide +kernel) c167tl_closed c167tr_closed
noncomputable def c167 : VerifiedNonhalting4 := ⟨c167M,
  GhostNGram.check_neverHalts c167M c167S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c167t_closed)⟩
noncomputable def c168M : Machine 4 := unpackMachine4 15567465217
noncomputable def c168tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f070c10f073c133c0c0100c00f0c3c00c1
noncomputable def c168tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0fccce000c03f00380cecff4032c0cb0ce
noncomputable def c168t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c168tl c168tr
noncomputable def c168S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c168t⟩
theorem c168tl_closed : every (GhostNGram.checkLocal c168M c168S 1) c168tl.values = true := by
  decide +kernel
theorem c168tr_closed : every (GhostNGram.checkLocal c168M c168S 1) c168tr.values = true := by
  decide +kernel
theorem c168t_closed : every (GhostNGram.checkLocal c168M c168S 1) c168t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c168tl c168tr (by decide +kernel) c168tl_closed c168tr_closed
noncomputable def c168 : VerifiedNonhalting4 := ⟨c168M,
  GhostNGram.check_neverHalts c168M c168S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c168t_closed)⟩
noncomputable def c169M : Machine 4 := unpackMachine4 15567505217
noncomputable def c169tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff43c130f4cfd0fc0c0100c00f033c00c1
noncomputable def c169tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffc00300fc0ff00380ce00cb0320fc83ce
noncomputable def c169t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c169tl c169tr
noncomputable def c169S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c169t⟩
theorem c169tl_closed : every (GhostNGram.checkLocal c169M c169S 1) c169tl.values = true := by
  decide +kernel
theorem c169tr_closed : every (GhostNGram.checkLocal c169M c169S 1) c169tr.values = true := by
  decide +kernel
theorem c169t_closed : every (GhostNGram.checkLocal c169M c169S 1) c169t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c169tl c169tr (by decide +kernel) c169tl_closed c169tr_closed
noncomputable def c169 : VerifiedNonhalting4 := ⟨c169M,
  GhostNGram.check_neverHalts c169M c169S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c169t_closed)⟩
noncomputable def c170M : Machine 4 := unpackMachine4 16847361237
noncomputable def c170t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc03f30c800e03380c10f0400c00c00f00330032
noncomputable def c170S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c170t⟩
theorem c170t_closed : every (GhostNGram.checkLocal c170M c170S 1) c170t.values = true := by
  decide +kernel
noncomputable def c170 : VerifiedNonhalting4 := ⟨c170M,
  GhostNGram.check_neverHalts c170M c170S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c170t_closed)⟩
noncomputable def c171M : Machine 4 := unpackMachine4 16847361277
noncomputable def c171t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x300fcc3200380ce03043c100c00f00330032
noncomputable def c171S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c171t⟩
theorem c171t_closed : every (GhostNGram.checkLocal c171M c171S 1) c171t.values = true := by
  decide +kernel
noncomputable def c171 : VerifiedNonhalting4 := ⟨c171M,
  GhostNGram.check_neverHalts c171M c171S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c171t_closed)⟩
noncomputable def c172M : Machine 4 := unpackMachine4 16847361297
noncomputable def c172t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x300fcc3200380ce03043c100c00f00330032
noncomputable def c172S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c172t⟩
theorem c172t_closed : every (GhostNGram.checkLocal c172M c172S 1) c172t.values = true := by
  decide +kernel
noncomputable def c172 : VerifiedNonhalting4 := ⟨c172M,
  GhostNGram.check_neverHalts c172M c172S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c172t_closed)⟩
noncomputable def c173M : Machine 4 := unpackMachine4 16847361337
noncomputable def c173t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3f0000c00c300c3830320003800ce00f0400c10330400f0000c00330003300032
noncomputable def c173S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 1 3 2 0x0), c173t⟩
theorem c173t_closed : every (GhostNGram.checkLocal c173M c173S 2) c173t.values = true := by
  decide +kernel
noncomputable def c173 : VerifiedNonhalting4 := ⟨c173M,
  GhostNGram.check_neverHalts c173M c173S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c173t_closed)⟩
noncomputable def c174M : Machine 4 := unpackMachine4 16847361357
noncomputable def c174tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc04c3f00033300cc303c003f0000c000f0c03c303f0
noncomputable def c174tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30fc130f0433c103f0403c130c0400c1c030703c1
noncomputable def c174tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197377) c174tll c174tlr
noncomputable def c174trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc0338000e0c03800ce0c0c800f20ff040032c00cb00f2
noncomputable def c174trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x300ff000ff003f003fc000300f3b03ce30f38c003
noncomputable def c174tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49358) c174trl c174trr
noncomputable def c174t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53185) c174tl c174tr
noncomputable def c174S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xccc00), c174t⟩
theorem c174tll_closed : every (GhostNGram.checkLocal c174M c174S 2) c174tll.values = true := by
  decide +kernel
theorem c174tlr_closed : every (GhostNGram.checkLocal c174M c174S 2) c174tlr.values = true := by
  decide +kernel
theorem c174tl_closed : every (GhostNGram.checkLocal c174M c174S 2) c174tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197377) c174tll c174tlr (by decide +kernel) c174tll_closed c174tlr_closed
theorem c174trl_closed : every (GhostNGram.checkLocal c174M c174S 2) c174trl.values = true := by
  decide +kernel
theorem c174trr_closed : every (GhostNGram.checkLocal c174M c174S 2) c174trr.values = true := by
  decide +kernel
theorem c174tr_closed : every (GhostNGram.checkLocal c174M c174S 2) c174tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49358) c174trl c174trr (by decide +kernel) c174trl_closed c174trr_closed
theorem c174t_closed : every (GhostNGram.checkLocal c174M c174S 2) c174t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53185) c174tl c174tr (by decide +kernel) c174tl_closed c174tr_closed
noncomputable def c174 : VerifiedNonhalting4 := ⟨c174M,
  GhostNGram.check_neverHalts c174M c174S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c174t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part112
