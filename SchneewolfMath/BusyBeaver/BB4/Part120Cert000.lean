import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part120
noncomputable def c0M : Machine 4 := unpackMachine4 173761217
noncomputable def c0t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x300c00200fb03e03070c100c3030c004cc1
noncomputable def c0S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c0t⟩
theorem c0t_closed : every (GhostNGram.checkLocal c0M c0S 1) c0t.values = true := by
  decide +kernel
noncomputable def c0 : VerifiedNonhalting4 := ⟨c0M,
  GhostNGram.check_neverHalts c0M c0S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c0t_closed)⟩
noncomputable def c1M : Machine 4 := unpackMachine4 174609217
noncomputable def c1tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x46d14abc06e1a002af00046814abc0011aa52af0000051f4790000000006010438000180235001c9e400002af4790
noncomputable def c1tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x25e8fa35c3600001435a82000391d011a393f0840003e8f201011aabd1f808d400002010000000c8040005e8f201
noncomputable def c1tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 19023834048) c1tll c1tlr
noncomputable def c1trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x1a8200003822360a5295748d8514a55d23617a295748d8000a55d0008a55e8d40025157a352360abd14f48d8014a55d
noncomputable def c1trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x46d157853011b7a3e14c0468157853011aa55e14c0468000403237001c9af800251f46be0008abd1af9b86800384b
noncomputable def c1tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 536872590) c1trl c1trr
noncomputable def c1t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 608813021749) c1tl c1tr
noncomputable def c1S : GhostNGram.Certificate 4 := ⟨(unpackWindows 14 3 5 0x28aba95702aeabd28fa0072bd1f7a2a8a5294a029400280018000), (unpackWindows 7 3 5 0x46e1b86808d2350d4100020000), c1t⟩
theorem c1tll_closed : every (GhostNGram.checkLocal c1M c1S 2) c1tll.values = true := by
  decide +kernel
theorem c1tlr_closed : every (GhostNGram.checkLocal c1M c1S 2) c1tlr.values = true := by
  decide +kernel
theorem c1tl_closed : every (GhostNGram.checkLocal c1M c1S 2) c1tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 19023834048) c1tll c1tlr (by decide +kernel) c1tll_closed c1tlr_closed
theorem c1trl_closed : every (GhostNGram.checkLocal c1M c1S 2) c1trl.values = true := by
  decide +kernel
theorem c1trr_closed : every (GhostNGram.checkLocal c1M c1S 2) c1trr.values = true := by
  decide +kernel
theorem c1tr_closed : every (GhostNGram.checkLocal c1M c1S 2) c1tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 536872590) c1trl c1trr (by decide +kernel) c1trl_closed c1trr_closed
theorem c1t_closed : every (GhostNGram.checkLocal c1M c1S 2) c1t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 608813021749) c1tl c1tr (by decide +kernel) c1tl_closed c1tr_closed
noncomputable def c1 : VerifiedNonhalting4 := ⟨c1M,
  GhostNGram.check_neverHalts c1M c1S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1t_closed)⟩
noncomputable def c2M : Machine 4 := unpackMachine4 174617237
noncomputable def c2tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc10c073013c04c0c00c303030c3001
noncomputable def c2tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc03c3c803ec0f803233040cdc3340f2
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
noncomputable def c3M : Machine 4 := unpackMachine4 174617257
noncomputable def c3t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x300f0f200f803203370cd03c80c1cc04f01c00403030c0c0c0c070c1
noncomputable def c3S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c3t⟩
theorem c3t_closed : every (GhostNGram.checkLocal c3M c3S 1) c3t.values = true := by
  decide +kernel
noncomputable def c3 : VerifiedNonhalting4 := ⟨c3M,
  GhostNGram.check_neverHalts c3M c3S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3t_closed)⟩
noncomputable def c4M : Machine 4 := unpackMachine4 174617277
noncomputable def c4tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3073013c0700100c0c303030301
noncomputable def c4tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x300f0f200fb03203370cd00c80f2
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
noncomputable def c5M : Machine 4 := unpackMachine4 174617297
noncomputable def c5tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc10c073013c0400100c0c303033001
noncomputable def c5tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x300c03ec00c0f203370cd00cb0f2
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
noncomputable def c6M : Machine 4 := unpackMachine4 174617337
noncomputable def c6tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c070010c07301003300c00c303030c0c0c
noncomputable def c6tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x300f0f200fb03ec334032c304cc103340f2
noncomputable def c6t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c6tl c6tr
noncomputable def c6S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c6t⟩
theorem c6tl_closed : every (GhostNGram.checkLocal c6M c6S 1) c6tl.values = true := by
  decide +kernel
theorem c6tr_closed : every (GhostNGram.checkLocal c6M c6S 1) c6tr.values = true := by
  decide +kernel
theorem c6t_closed : every (GhostNGram.checkLocal c6M c6S 1) c6t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c6tl c6tr (by decide +kernel) c6tl_closed c6tr_closed
noncomputable def c6 : VerifiedNonhalting4 := ⟨c6M,
  GhostNGram.check_neverHalts c6M c6S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c6t_closed)⟩
noncomputable def c7M : Machine 4 := unpackMachine4 174617377
noncomputable def c7tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3073013c0700100c0c303030301
noncomputable def c7tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x300c03ec0f80f203370cd00cb0f2
noncomputable def c7t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12481) c7tl c7tr
noncomputable def c7S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c7t⟩
theorem c7tl_closed : every (GhostNGram.checkLocal c7M c7S 1) c7tl.values = true := by
  decide +kernel
theorem c7tr_closed : every (GhostNGram.checkLocal c7M c7S 1) c7tr.values = true := by
  decide +kernel
theorem c7t_closed : every (GhostNGram.checkLocal c7M c7S 1) c7t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12481) c7tl c7tr (by decide +kernel) c7tl_closed c7tr_closed
noncomputable def c7 : VerifiedNonhalting4 := ⟨c7M,
  GhostNGram.check_neverHalts c7M c7S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c7t_closed)⟩
noncomputable def c8M : Machine 4 := unpackMachine4 174617457
noncomputable def c8tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f010c073013c0700100c0c3030f3c01
noncomputable def c8tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0303cb0f200f8032c3040cdc337032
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
noncomputable def c9M : Machine 4 := unpackMachine4 174617477
noncomputable def c9tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x110ad9d69b8aaea01da6e110a80769b8aaeb675a6e2aba800058c000000006010438000180aace000060110a800058c
noncomputable def c9tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x23500000806abada765cc442b69d9732abad9d65cc442b69da6e2aba80765cc442a01d973110ad9d65cc
noncomputable def c9tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2936376093112) c9tlll c9tllr
noncomputable def c9tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2abada7672d442a01d9cb6abad9d672d442b6759cb61558003b1d235001da045a820003b1d5d56000ec76aba807672d
noncomputable def c9tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x6a20eb3ad55755baceb558556eb3ad561558eceb552351675a1048d45a768415d563b3ad55a880eceb55
noncomputable def c9tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1171144533805) c9tlrl c9tlrr
noncomputable def c9tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 12801) c9tll c9tlr
noncomputable def c9trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x1755ced3b555d56eb4ed56155bad3b556a20eb4ed561558ed3b5585573b3ad55a884eceb555d563b4ed55a880ed3b55
noncomputable def c9trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x6a20000eb697558003ada8556000eb6a15580003826a213b4ed55a8200003825d560000e08002000068e
noncomputable def c9trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2290776619861) c9trll c9trlr
noncomputable def c9trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x17558ed3ada5d573b3ab6a155ceceada6a213b3ab6a155baceada85563b3ab69a880eceada5d56eb3ab69a883aceada
noncomputable def c9trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x11a000100e155ced3ada6a213b4eb69a883ad3ada6a203b4eb69755bad3ada8556eb4eb69755ced3ada
noncomputable def c9trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2290709510874) c9trrl c9trrr
noncomputable def c9tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1603514723034) c9trl c9trr
noncomputable def c9t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1603581832021) c9tl c9tr
noncomputable def c9S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x169daceb00769da6eb4c769cece759c3b380018000), (unpackWindows 10 3 5 0x110ad5756a200236155aeab2350d4100020000), c9t⟩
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
noncomputable def c10M : Machine 4 := unpackMachine4 174617497
noncomputable def c10tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc1cc04f01fc0700100c0c3030f0301
noncomputable def c10tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf00c03e300c0f203370cd00cb0f2
noncomputable def c10t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12481) c10tl c10tr
noncomputable def c10S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c10t⟩
theorem c10tl_closed : every (GhostNGram.checkLocal c10M c10S 1) c10tl.values = true := by
  decide +kernel
theorem c10tr_closed : every (GhostNGram.checkLocal c10M c10S 1) c10tr.values = true := by
  decide +kernel
theorem c10t_closed : every (GhostNGram.checkLocal c10M c10S 1) c10t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12481) c10tl c10tr (by decide +kernel) c10tl_closed c10tr_closed
noncomputable def c10 : VerifiedNonhalting4 := ⟨c10M,
  GhostNGram.check_neverHalts c10M c10S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c10t_closed)⟩
noncomputable def c11M : Machine 4 := unpackMachine4 174625217
noncomputable def c11tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc334ccdc0340c1c3040cdffc3cf03fc3c3000c0c3033c3001
noncomputable def c11tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcc33f0f33e00f833e300c332ccc8032cf34fcd30c8f32
noncomputable def c11t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c11tl c11tr
noncomputable def c11S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c11t⟩
theorem c11tl_closed : every (GhostNGram.checkLocal c11M c11S 1) c11tl.values = true := by
  decide +kernel
theorem c11tr_closed : every (GhostNGram.checkLocal c11M c11S 1) c11tr.values = true := by
  decide +kernel
theorem c11t_closed : every (GhostNGram.checkLocal c11M c11S 1) c11t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c11tl c11tr (by decide +kernel) c11tl_closed c11tr_closed
noncomputable def c11 : VerifiedNonhalting4 := ⟨c11M,
  GhostNGram.check_neverHalts c11M c11S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c11t_closed)⟩
noncomputable def c12M : Machine 4 := unpackMachine4 174633217
noncomputable def c12t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33033c0cc0300c803e0c0f0c1033700100c0c3003070cd
noncomputable def c12S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c12t⟩
theorem c12t_closed : every (GhostNGram.checkLocal c12M c12S 1) c12t.values = true := by
  decide +kernel
noncomputable def c12 : VerifiedNonhalting4 := ⟨c12M,
  GhostNGram.check_neverHalts c12M c12S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c12t_closed)⟩
noncomputable def c13M : Machine 4 := unpackMachine4 24494673217
noncomputable def c13t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3fcc3f03ff3c3300c3c33f0c03203f70fd030403030c3001c30403e
noncomputable def c13S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c13t⟩
theorem c13t_closed : every (GhostNGram.checkLocal c13M c13S 1) c13t.values = true := by
  decide +kernel
noncomputable def c13 : VerifiedNonhalting4 := ⟨c13M,
  GhostNGram.check_neverHalts c13M c13S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c13t_closed)⟩
noncomputable def c14M : Machine 4 := unpackMachine4 2734689217
noncomputable def c14tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfc1c0f43c103070c1cf073f03fc0cf000c0c300fc3001
noncomputable def c14tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccf3f3cc030ffb3fe303c03e03fb3fdc3f43fd00cb0fe
noncomputable def c14t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c14tl c14tr
noncomputable def c14S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c14t⟩
theorem c14tl_closed : every (GhostNGram.checkLocal c14M c14S 1) c14tl.values = true := by
  decide +kernel
theorem c14tr_closed : every (GhostNGram.checkLocal c14M c14S 1) c14tr.values = true := by
  decide +kernel
theorem c14t_closed : every (GhostNGram.checkLocal c14M c14S 1) c14t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c14tl c14tr (by decide +kernel) c14tl_closed c14tr_closed
noncomputable def c14 : VerifiedNonhalting4 := ⟨c14M,
  GhostNGram.check_neverHalts c14M c14S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c14t_closed)⟩
noncomputable def c15M : Machine 4 := unpackMachine4 4014689217
noncomputable def c15tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfdc3f73c1c3043c13f04ff0c0043f000c0c30cfc00c1
noncomputable def c15tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccf3f3cc030ffb3fe303f03e03fb032cff403200fb0fe
noncomputable def c15t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c15tl c15tr
noncomputable def c15S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c15t⟩
theorem c15tl_closed : every (GhostNGram.checkLocal c15M c15S 1) c15tl.values = true := by
  decide +kernel
theorem c15tr_closed : every (GhostNGram.checkLocal c15M c15S 1) c15tr.values = true := by
  decide +kernel
theorem c15t_closed : every (GhostNGram.checkLocal c15M c15S 1) c15t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c15tl c15tr (by decide +kernel) c15tl_closed c15tr_closed
noncomputable def c15 : VerifiedNonhalting4 := ⟨c15M,
  GhostNGram.check_neverHalts c15M c15S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c15t_closed)⟩
noncomputable def c16M : Machine 4 := unpackMachine4 5294689217
noncomputable def c16tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x304001c0073f000c0c300fc0ff0
noncomputable def c16tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc83fdcff40fd0f073c13f070fd
noncomputable def c16tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12481) c16tll c16tlr
noncomputable def c16tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3f3c3cfcf3f0cf303c0cf333c00fc00cc03cff80fec3f83fe000f00f
noncomputable def c16t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c16tl c16tr
noncomputable def c16S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c16t⟩
theorem c16tll_closed : every (GhostNGram.checkLocal c16M c16S 1) c16tll.values = true := by
  decide +kernel
theorem c16tlr_closed : every (GhostNGram.checkLocal c16M c16S 1) c16tlr.values = true := by
  decide +kernel
theorem c16tl_closed : every (GhostNGram.checkLocal c16M c16S 1) c16tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12481) c16tll c16tlr (by decide +kernel) c16tll_closed c16tlr_closed
theorem c16tr_closed : every (GhostNGram.checkLocal c16M c16S 1) c16tr.values = true := by
  decide +kernel
theorem c16t_closed : every (GhostNGram.checkLocal c16M c16S 1) c16t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c16tl c16tr (by decide +kernel) c16tl_closed c16tr_closed
noncomputable def c16 : VerifiedNonhalting4 := ⟨c16M,
  GhostNGram.check_neverHalts c16M c16S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c16t_closed)⟩
noncomputable def c17M : Machine 4 := unpackMachine4 9134689217
noncomputable def c17tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x22d0000080400039d36900116374db400004db369000000000601043800018022d001c5a4000035d3690
noncomputable def c17tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x8373a6b48ba006e9ad000936ba6b40458e2da210000d9b48040003a6d2015a08000e2740023a6d9ad
noncomputable def c17tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 12801) c17tll c17tlr
noncomputable def c17tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x116e739d3c0458dce74f0116d739d3c045806e74f5d16000dd1c045ba6d74f011736b9d3c00239d35b60008374d6d800235d35b622e801c56d800239ce9ad5a080000e08002000058e000936cd6d80458000403
noncomputable def c17t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 593291693) c17tl c17tr
noncomputable def c17S : GhostNGram.Certificate 4 := ⟨(unpackWindows 13 3 5 0x39d36ba6374e6d98071739cd7386e74dae00dce9b40018000), (unpackWindows 6 3 5 0x8ba008b22d0b4100020000), c17t⟩
theorem c17tll_closed : every (GhostNGram.checkLocal c17M c17S 2) c17tll.values = true := by
  decide +kernel
theorem c17tlr_closed : every (GhostNGram.checkLocal c17M c17S 2) c17tlr.values = true := by
  decide +kernel
theorem c17tl_closed : every (GhostNGram.checkLocal c17M c17S 2) c17tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 12801) c17tll c17tlr (by decide +kernel) c17tll_closed c17tlr_closed
theorem c17tr_closed : every (GhostNGram.checkLocal c17M c17S 2) c17tr.values = true := by
  decide +kernel
theorem c17t_closed : every (GhostNGram.checkLocal c17M c17S 2) c17t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 593291693) c17tl c17tr (by decide +kernel) c17tl_closed c17tr_closed
noncomputable def c17 : VerifiedNonhalting4 := ⟨c17M,
  GhostNGram.check_neverHalts c17M c17S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c17t_closed)⟩
noncomputable def c18M : Machine 4 := unpackMachine4 10414689217
noncomputable def c18tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff40fdc3f4fc10f073c1c0f40c13fc30010fc003030c0cf0cfc30c1
noncomputable def c18tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfcf303cccf330f3fe300cfc3c3fb33e03fb03e00c803e0cf83fe
noncomputable def c18t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c18tl c18tr
noncomputable def c18S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c18t⟩
theorem c18tl_closed : every (GhostNGram.checkLocal c18M c18S 1) c18tl.values = true := by
  decide +kernel
theorem c18tr_closed : every (GhostNGram.checkLocal c18M c18S 1) c18tr.values = true := by
  decide +kernel
theorem c18t_closed : every (GhostNGram.checkLocal c18M c18S 1) c18t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c18tl c18tr (by decide +kernel) c18tl_closed c18tr_closed
noncomputable def c18 : VerifiedNonhalting4 := ⟨c18M,
  GhostNGram.check_neverHalts c18M c18S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c18t_closed)⟩
noncomputable def c19M : Machine 4 := unpackMachine4 16814689217
noncomputable def c19tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3fc133f07cfc103f0400c1c03070fc130004c3f0f0fc003f0000c03030c0fc3c001
noncomputable def c19tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x330fffc00c30fff0ffb03fe30ff830033c0fb0032000f800fd3ff07ffc1c03f403fe
noncomputable def c19t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212929) c19tl c19tr
noncomputable def c19S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c19t⟩
theorem c19tl_closed : every (GhostNGram.checkLocal c19M c19S 2) c19tl.values = true := by
  decide +kernel
theorem c19tr_closed : every (GhostNGram.checkLocal c19M c19S 2) c19tr.values = true := by
  decide +kernel
theorem c19t_closed : every (GhostNGram.checkLocal c19M c19S 2) c19t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212929) c19tl c19tr (by decide +kernel) c19tl_closed c19tr_closed
noncomputable def c19 : VerifiedNonhalting4 := ⟨c19M,
  GhostNGram.check_neverHalts c19M c19S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c19t_closed)⟩
noncomputable def c20M : Machine 4 := unpackMachine4 18094689217
noncomputable def c20tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3fc133f07cfc103f0400c1c03070fc130004c3f0f0fc003f0000c03030c0fc3c001
noncomputable def c20tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x330ff3c0fc30ff0c00cc3fef0ffbf00300ffb0032000f800fd3ff07ffc1c03f703fe
noncomputable def c20t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212929) c20tl c20tr
noncomputable def c20S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c20t⟩
theorem c20tl_closed : every (GhostNGram.checkLocal c20M c20S 2) c20tl.values = true := by
  decide +kernel
theorem c20tr_closed : every (GhostNGram.checkLocal c20M c20S 2) c20tr.values = true := by
  decide +kernel
theorem c20t_closed : every (GhostNGram.checkLocal c20M c20S 2) c20t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212929) c20tl c20tr (by decide +kernel) c20tl_closed c20tr_closed
noncomputable def c20 : VerifiedNonhalting4 := ⟨c20M,
  GhostNGram.check_neverHalts c20M c20S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c20t_closed)⟩
noncomputable def c21M : Machine 4 := unpackMachine4 21934689217
noncomputable def c21tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f040fdc3043c1cf04ff0c0043f000c0c30cfc00c1
noncomputable def c21tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33fcfffcff8c0330fc0fec3f80320ff73fd00f83fe
noncomputable def c21t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c21tl c21tr
noncomputable def c21S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c21t⟩
theorem c21tl_closed : every (GhostNGram.checkLocal c21M c21S 1) c21tl.values = true := by
  decide +kernel
theorem c21tr_closed : every (GhostNGram.checkLocal c21M c21S 1) c21tr.values = true := by
  decide +kernel
theorem c21t_closed : every (GhostNGram.checkLocal c21M c21S 1) c21t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c21tl c21tr (by decide +kernel) c21tl_closed c21tr_closed
noncomputable def c21 : VerifiedNonhalting4 := ⟨c21M,
  GhostNGram.check_neverHalts c21M c21S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c21t_closed)⟩
noncomputable def c22M : Machine 4 := unpackMachine4 23214689217
noncomputable def c22tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f040fdc3043c1cf04ff0c0043f000c0c30cfc00c1
noncomputable def c22tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33fcfffcff8c0330fc0fec3f80320ff73fd00f83fe
noncomputable def c22t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c22tl c22tr
noncomputable def c22S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c22t⟩
theorem c22tl_closed : every (GhostNGram.checkLocal c22M c22S 1) c22tl.values = true := by
  decide +kernel
theorem c22tr_closed : every (GhostNGram.checkLocal c22M c22S 1) c22tr.values = true := by
  decide +kernel
theorem c22t_closed : every (GhostNGram.checkLocal c22M c22S 1) c22t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c22tl c22tr (by decide +kernel) c22tl_closed c22tr_closed
noncomputable def c22 : VerifiedNonhalting4 := ⟨c22M,
  GhostNGram.check_neverHalts c22M c22S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c22t_closed)⟩
noncomputable def c23M : Machine 4 := unpackMachine4 24494689217
noncomputable def c23tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc83fdcff40fdcf04fc1c3f70c1c0040c1cfc003030c03f03fc03c1
noncomputable def c23tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfff0fff3ffc3fcc3f03fccffcf0cc030f0c3fe03fb0fecff8fc3
noncomputable def c23t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c23tl c23tr
noncomputable def c23S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c23t⟩
theorem c23tl_closed : every (GhostNGram.checkLocal c23M c23S 1) c23tl.values = true := by
  decide +kernel
theorem c23tr_closed : every (GhostNGram.checkLocal c23M c23S 1) c23tr.values = true := by
  decide +kernel
theorem c23t_closed : every (GhostNGram.checkLocal c23M c23S 1) c23t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c23tl c23tr (by decide +kernel) c23tl_closed c23tr_closed
noncomputable def c23 : VerifiedNonhalting4 := ⟨c23M,
  GhostNGram.check_neverHalts c23M c23S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c23t_closed)⟩
noncomputable def c24M : Machine 4 := unpackMachine4 1454697217
noncomputable def c24tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33c1c304cc10f0700100c303030c00c1
noncomputable def c24tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0f03fb0fe300c03e03f70fd00cb03e
noncomputable def c24t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c24tl c24tr
noncomputable def c24S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c24t⟩
theorem c24tl_closed : every (GhostNGram.checkLocal c24M c24S 1) c24tl.values = true := by
  decide +kernel
theorem c24tr_closed : every (GhostNGram.checkLocal c24M c24S 1) c24tr.values = true := by
  decide +kernel
theorem c24t_closed : every (GhostNGram.checkLocal c24M c24S 1) c24t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c24tl c24tr (by decide +kernel) c24tl_closed c24tr_closed
noncomputable def c24 : VerifiedNonhalting4 := ⟨c24M,
  GhostNGram.check_neverHalts c24M c24S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c24t_closed)⟩
noncomputable def c25M : Machine 4 := unpackMachine4 2734697217
noncomputable def c25t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x303f0fe300c03ec3f403203f8fc10f073c1030403030c3001c3040fd
noncomputable def c25S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c25t⟩
theorem c25t_closed : every (GhostNGram.checkLocal c25M c25S 1) c25t.values = true := by
  decide +kernel
noncomputable def c25 : VerifiedNonhalting4 := ⟨c25M,
  GhostNGram.check_neverHalts c25M c25S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c25t_closed)⟩
noncomputable def c26M : Machine 4 := unpackMachine4 4014697217
noncomputable def c26tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f043c1cf040c100c0c30c0070c1
noncomputable def c26tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303f0fe300c03ec3f4032c0c80fe
noncomputable def c26t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c26tl c26tr
noncomputable def c26S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c26t⟩
theorem c26tl_closed : every (GhostNGram.checkLocal c26M c26S 1) c26tl.values = true := by
  decide +kernel
theorem c26tr_closed : every (GhostNGram.checkLocal c26M c26S 1) c26tr.values = true := by
  decide +kernel
theorem c26t_closed : every (GhostNGram.checkLocal c26M c26S 1) c26t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c26tl c26tr (by decide +kernel) c26tl_closed c26tr_closed
noncomputable def c26 : VerifiedNonhalting4 := ⟨c26M,
  GhostNGram.check_neverHalts c26M c26S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c26t_closed)⟩
noncomputable def c27M : Machine 4 := unpackMachine4 5294697217
noncomputable def c27tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfc1c3043c1cf0700100c0c3000040c1
noncomputable def c27tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303f003300c0fec3f403200fb0fe
noncomputable def c27t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c27tl c27tr
noncomputable def c27S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c27t⟩
theorem c27tl_closed : every (GhostNGram.checkLocal c27M c27S 1) c27tl.values = true := by
  decide +kernel
theorem c27tr_closed : every (GhostNGram.checkLocal c27M c27S 1) c27tr.values = true := by
  decide +kernel
theorem c27t_closed : every (GhostNGram.checkLocal c27M c27S 1) c27t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c27tl c27tr (by decide +kernel) c27tl_closed c27tr_closed
noncomputable def c27 : VerifiedNonhalting4 := ⟨c27M,
  GhostNGram.check_neverHalts c27M c27S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c27t_closed)⟩
noncomputable def c28M : Machine 4 := unpackMachine4 9134697217
noncomputable def c28tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf43c1cf04fc103070c100c0c30c004cc1
noncomputable def c28tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0f03fb0fe300c03e03f70fd00cb03e
noncomputable def c28t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12349) c28tl c28tr
noncomputable def c28S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c28t⟩
theorem c28tl_closed : every (GhostNGram.checkLocal c28M c28S 1) c28tl.values = true := by
  decide +kernel
theorem c28tr_closed : every (GhostNGram.checkLocal c28M c28S 1) c28tr.values = true := by
  decide +kernel
theorem c28t_closed : every (GhostNGram.checkLocal c28M c28S 1) c28t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12349) c28tl c28tr (by decide +kernel) c28tl_closed c28tr_closed
noncomputable def c28 : VerifiedNonhalting4 := ⟨c28M,
  GhostNGram.check_neverHalts c28M c28S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c28t_closed)⟩
noncomputable def c29M : Machine 4 := unpackMachine4 10414697217
noncomputable def c29tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f043c1cf040c100c0c30c0070c1
noncomputable def c29tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303f0fe300f03ec3f403200f80fe
noncomputable def c29t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c29tl c29tr
noncomputable def c29S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c29t⟩
theorem c29tl_closed : every (GhostNGram.checkLocal c29M c29S 1) c29tl.values = true := by
  decide +kernel
theorem c29tr_closed : every (GhostNGram.checkLocal c29M c29S 1) c29tr.values = true := by
  decide +kernel
theorem c29t_closed : every (GhostNGram.checkLocal c29M c29S 1) c29t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c29tl c29tr (by decide +kernel) c29tl_closed c29tr_closed
noncomputable def c29 : VerifiedNonhalting4 := ⟨c29M,
  GhostNGram.check_neverHalts c29M c29S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c29t_closed)⟩
noncomputable def c30M : Machine 4 := unpackMachine4 11694697217
noncomputable def c30tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f43c1cf04fc1c0040c100c0c3000070c1
noncomputable def c30tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303cc03003f00fc3f800300c803e03fb003
noncomputable def c30t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c30tl c30tr
noncomputable def c30S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c30t⟩
theorem c30tl_closed : every (GhostNGram.checkLocal c30M c30S 1) c30tl.values = true := by
  decide +kernel
theorem c30tr_closed : every (GhostNGram.checkLocal c30M c30S 1) c30tr.values = true := by
  decide +kernel
theorem c30t_closed : every (GhostNGram.checkLocal c30M c30S 1) c30t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c30tl c30tr (by decide +kernel) c30tl_closed c30tr_closed
noncomputable def c30 : VerifiedNonhalting4 := ⟨c30M,
  GhostNGram.check_neverHalts c30M c30S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c30t_closed)⟩
noncomputable def c31M : Machine 4 := unpackMachine4 15534697217
noncomputable def c31tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfc1c3043c1cf07c0100c0c30c0040c1
noncomputable def c31tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3f03fb0fe300f03203f70fd00c803e
noncomputable def c31t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16321) c31tl c31tr
noncomputable def c31S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c31t⟩
theorem c31tl_closed : every (GhostNGram.checkLocal c31M c31S 1) c31tl.values = true := by
  decide +kernel
theorem c31tr_closed : every (GhostNGram.checkLocal c31M c31S 1) c31tr.values = true := by
  decide +kernel
theorem c31t_closed : every (GhostNGram.checkLocal c31M c31S 1) c31t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16321) c31tl c31tr (by decide +kernel) c31tl_closed c31tr_closed
noncomputable def c31 : VerifiedNonhalting4 := ⟨c31M,
  GhostNGram.check_neverHalts c31M c31S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c31t_closed)⟩
noncomputable def c32M : Machine 4 := unpackMachine4 16814697217
noncomputable def c32tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfc1c3043c1cf0700100c0c30f0c00c1
noncomputable def c32tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfff73fd3ff7cfd03f70fd33f43fd
noncomputable def c32tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16321) c32tll c32tlr
noncomputable def c32trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcffbcfe0ff80fef0c803ef0fb0fe
noncomputable def c32trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffffcff3fffc3f300fc0330fccff
noncomputable def c32tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16382) c32trl c32trr
noncomputable def c32t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c32tl c32tr
noncomputable def c32S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c32t⟩
theorem c32tll_closed : every (GhostNGram.checkLocal c32M c32S 1) c32tll.values = true := by
  decide +kernel
theorem c32tlr_closed : every (GhostNGram.checkLocal c32M c32S 1) c32tlr.values = true := by
  decide +kernel
theorem c32tl_closed : every (GhostNGram.checkLocal c32M c32S 1) c32tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16321) c32tll c32tlr (by decide +kernel) c32tll_closed c32tlr_closed
theorem c32trl_closed : every (GhostNGram.checkLocal c32M c32S 1) c32trl.values = true := by
  decide +kernel
theorem c32trr_closed : every (GhostNGram.checkLocal c32M c32S 1) c32trr.values = true := by
  decide +kernel
theorem c32tr_closed : every (GhostNGram.checkLocal c32M c32S 1) c32tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16382) c32trl c32trr (by decide +kernel) c32trl_closed c32trr_closed
theorem c32t_closed : every (GhostNGram.checkLocal c32M c32S 1) c32t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c32tl c32tr (by decide +kernel) c32tl_closed c32tr_closed
noncomputable def c32 : VerifiedNonhalting4 := ⟨c32M,
  GhostNGram.check_neverHalts c32M c32S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c32t_closed)⟩
noncomputable def c33M : Machine 4 := unpackMachine4 18094697217
noncomputable def c33tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fc10f073c13f040c100c0c30c0070c1
noncomputable def c33tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fcc03f00c0fec3f403200fb0fe
noncomputable def c33t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c33tl c33tr
noncomputable def c33S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c33t⟩
theorem c33tl_closed : every (GhostNGram.checkLocal c33M c33S 1) c33tl.values = true := by
  decide +kernel
theorem c33tr_closed : every (GhostNGram.checkLocal c33M c33S 1) c33tr.values = true := by
  decide +kernel
theorem c33t_closed : every (GhostNGram.checkLocal c33M c33S 1) c33t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c33tl c33tr (by decide +kernel) c33tl_closed c33tr_closed
noncomputable def c33 : VerifiedNonhalting4 := ⟨c33M,
  GhostNGram.check_neverHalts c33M c33S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c33t_closed)⟩
noncomputable def c34M : Machine 4 := unpackMachine4 21934697217
noncomputable def c34t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x30ff0fe300c03ec3f403203f8fc10f073c1030403030c3001c3040fd
noncomputable def c34S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c34t⟩
theorem c34t_closed : every (GhostNGram.checkLocal c34M c34S 1) c34t.values = true := by
  decide +kernel
noncomputable def c34 : VerifiedNonhalting4 := ⟨c34M,
  GhostNGram.check_neverHalts c34M c34S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c34t_closed)⟩
noncomputable def c35M : Machine 4 := unpackMachine4 23214697217
noncomputable def c35t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x30ff0fe300c03ec3f403203f8fc10f073c1030403030c3001c3040fd
noncomputable def c35S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c35t⟩
theorem c35t_closed : every (GhostNGram.checkLocal c35M c35S 1) c35t.values = true := by
  decide +kernel
noncomputable def c35 : VerifiedNonhalting4 := ⟨c35M,
  GhostNGram.check_neverHalts c35M c35S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c35t_closed)⟩
noncomputable def c36M : Machine 4 := unpackMachine4 24494697217
noncomputable def c36tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3f73c13f040fd03070c100c0c30c0043c1
noncomputable def c36tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3fcfc330fc0ff300c3c300f80fec3fb3c3
noncomputable def c36t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c36tl c36tr
noncomputable def c36S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c36t⟩
theorem c36tl_closed : every (GhostNGram.checkLocal c36M c36S 1) c36tl.values = true := by
  decide +kernel
theorem c36tr_closed : every (GhostNGram.checkLocal c36M c36S 1) c36tr.values = true := by
  decide +kernel
theorem c36t_closed : every (GhostNGram.checkLocal c36M c36S 1) c36t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c36tl c36tr (by decide +kernel) c36tl_closed c36tr_closed
noncomputable def c36 : VerifiedNonhalting4 := ⟨c36M,
  GhostNGram.check_neverHalts c36M c36S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c36t_closed)⟩
noncomputable def c37M : Machine 4 := unpackMachine4 174705237
noncomputable def c37tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3070010304ccc00c0c30c033ccc
noncomputable def c37tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x300fff200fb3f2c3f40320fc8ff2
noncomputable def c37t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c37tl c37tr
noncomputable def c37S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c37t⟩
theorem c37tl_closed : every (GhostNGram.checkLocal c37M c37S 1) c37tl.values = true := by
  decide +kernel
theorem c37tr_closed : every (GhostNGram.checkLocal c37M c37S 1) c37tr.values = true := by
  decide +kernel
theorem c37t_closed : every (GhostNGram.checkLocal c37M c37S 1) c37t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c37tl c37tr (by decide +kernel) c37tl_closed c37tr_closed
noncomputable def c37 : VerifiedNonhalting4 := ⟨c37M,
  GhostNGram.check_neverHalts c37M c37S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c37t_closed)⟩
noncomputable def c38M : Machine 4 := unpackMachine4 174705257
noncomputable def c38tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f40c1c30703d3333ccc00c0c30f033001
noncomputable def c38tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc033fcbff200f83f200c8cf2f3cb3f2
noncomputable def c38t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c38tl c38tr
noncomputable def c38S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c38t⟩
theorem c38tl_closed : every (GhostNGram.checkLocal c38M c38S 1) c38tl.values = true := by
  decide +kernel
theorem c38tr_closed : every (GhostNGram.checkLocal c38M c38S 1) c38tr.values = true := by
  decide +kernel
theorem c38t_closed : every (GhostNGram.checkLocal c38M c38S 1) c38t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c38tl c38tr (by decide +kernel) c38tl_closed c38tr_closed
noncomputable def c38 : VerifiedNonhalting4 := ⟨c38M,
  GhostNGram.check_neverHalts c38M c38S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c38t_closed)⟩
noncomputable def c39M : Machine 4 := unpackMachine4 174705277
noncomputable def c39tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f40c1c307ccc00c0c303333001
noncomputable def c39tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x300c03ec0f8ff200c83f2cfcbff2
noncomputable def c39t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c39tl c39tr
noncomputable def c39S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c39t⟩
theorem c39tl_closed : every (GhostNGram.checkLocal c39M c39S 1) c39tl.values = true := by
  decide +kernel
theorem c39tr_closed : every (GhostNGram.checkLocal c39M c39S 1) c39tr.values = true := by
  decide +kernel
theorem c39t_closed : every (GhostNGram.checkLocal c39M c39S 1) c39t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c39tl c39tr (by decide +kernel) c39tl_closed c39tr_closed
noncomputable def c39 : VerifiedNonhalting4 := ⟨c39M,
  GhostNGram.check_neverHalts c39M c39S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c39t_closed)⟩
noncomputable def c40M : Machine 4 := unpackMachine4 174705337
noncomputable def c40tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x5372a4422dd4dca911cc5ee54db822d001ca9118b40072a4401163953681cc58e54da00000000060104380001800001b950600045ee54db8
noncomputable def c40tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x5b992a6f2b40004a832015a08000ee740024a9bcad22d000008058b400002015a22000e570008ca9b9645ba32a6e5900000003201
noncomputable def c40tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1698478631492) c40tll c40tlr
noncomputable def c40trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x62d001de2480020e5458e0009b9516388b400778925a080000e08002000058e62dc000d9248b74a9b64962dd2a6d9256e6000058e
noncomputable def c40trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x73174dc9d4c0458072753731601c9d4c045d3727535b99b9517b8045800040322dd4de62c98b753798b25b9839517b9cc58000403
noncomputable def c40tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 87529618) c40trl c40trr
noncomputable def c40t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 598879516233) c40tl c40tr
noncomputable def c40S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x12a6f72a0e54a6e401c80018000), (unpackWindows 10 3 5 0x18b7116e5b98e62c045b16822d0b4100020000), c40t⟩
theorem c40tll_closed : every (GhostNGram.checkLocal c40M c40S 2) c40tll.values = true := by
  decide +kernel
theorem c40tlr_closed : every (GhostNGram.checkLocal c40M c40S 2) c40tlr.values = true := by
  decide +kernel
theorem c40tl_closed : every (GhostNGram.checkLocal c40M c40S 2) c40tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1698478631492) c40tll c40tlr (by decide +kernel) c40tll_closed c40tlr_closed
theorem c40trl_closed : every (GhostNGram.checkLocal c40M c40S 2) c40trl.values = true := by
  decide +kernel
theorem c40trr_closed : every (GhostNGram.checkLocal c40M c40S 2) c40trr.values = true := by
  decide +kernel
theorem c40tr_closed : every (GhostNGram.checkLocal c40M c40S 2) c40tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 87529618) c40trl c40trr (by decide +kernel) c40trl_closed c40trr_closed
theorem c40t_closed : every (GhostNGram.checkLocal c40M c40S 2) c40t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 598879516233) c40tl c40tr (by decide +kernel) c40tl_closed c40tr_closed
noncomputable def c40 : VerifiedNonhalting4 := ⟨c40M,
  GhostNGram.check_neverHalts c40M c40S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c40t_closed)⟩
noncomputable def c41M : Machine 4 := unpackMachine4 174705377
noncomputable def c41tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33cbcf2c3f703d03f40320307cccc007c0c00c0c3033330c1
noncomputable def c41tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x330fcc3300cf3efcfbc030cf8c3ef0fbff2cfc8ff200fb33e
noncomputable def c41t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c41tl c41tr
noncomputable def c41S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c41t⟩
theorem c41tl_closed : every (GhostNGram.checkLocal c41M c41S 1) c41tl.values = true := by
  decide +kernel
theorem c41tr_closed : every (GhostNGram.checkLocal c41M c41S 1) c41tr.values = true := by
  decide +kernel
theorem c41t_closed : every (GhostNGram.checkLocal c41M c41S 1) c41t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c41tl c41tr (by decide +kernel) c41tl_closed c41tr_closed
noncomputable def c41 : VerifiedNonhalting4 := ⟨c41M,
  GhostNGram.check_neverHalts c41M c41S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c41t_closed)⟩
noncomputable def c42M : Machine 4 := unpackMachine4 174705477
noncomputable def c42tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30fd03070c103f7cfc00c0c3033f3001
noncomputable def c42tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf00fc3e300fff20fcb3f23fc803e
noncomputable def c42t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c42tl c42tr
noncomputable def c42S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c42t⟩
theorem c42tl_closed : every (GhostNGram.checkLocal c42M c42S 1) c42tl.values = true := by
  decide +kernel
theorem c42tr_closed : every (GhostNGram.checkLocal c42M c42S 1) c42tr.values = true := by
  decide +kernel
theorem c42t_closed : every (GhostNGram.checkLocal c42M c42S 1) c42t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c42tl c42tr (by decide +kernel) c42tl_closed c42tr_closed
noncomputable def c42 : VerifiedNonhalting4 := ⟨c42M,
  GhostNGram.check_neverHalts c42M c42S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c42t_closed)⟩
noncomputable def c43M : Machine 4 := unpackMachine4 174713217
noncomputable def c43t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33c33f0cc0300c803e0f0f0c103f700100c0c3003070fd
noncomputable def c43S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c43t⟩
theorem c43t_closed : every (GhostNGram.checkLocal c43M c43S 1) c43t.values = true := by
  decide +kernel
noncomputable def c43 : VerifiedNonhalting4 := ⟨c43M,
  GhostNGram.check_neverHalts c43M c43S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c43t_closed)⟩
noncomputable def c44M : Machine 4 := unpackMachine4 1455361217
noncomputable def c44tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c103070c133070f000c303003c3001
noncomputable def c44tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303f0fe300f03e3f0403200f80fe
noncomputable def c44t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13249) c44tl c44tr
noncomputable def c44S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c44t⟩
theorem c44tl_closed : every (GhostNGram.checkLocal c44M c44S 1) c44tl.values = true := by
  decide +kernel
theorem c44tr_closed : every (GhostNGram.checkLocal c44M c44S 1) c44tr.values = true := by
  decide +kernel
theorem c44t_closed : every (GhostNGram.checkLocal c44M c44S 1) c44t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13249) c44tl c44tr (by decide +kernel) c44tl_closed c44tr_closed
noncomputable def c44 : VerifiedNonhalting4 := ⟨c44M,
  GhostNGram.check_neverHalts c44M c44S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c44t_closed)⟩
noncomputable def c45M : Machine 4 := unpackMachine4 2735361217
noncomputable def c45t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc0fc3f8c0300f8fc100c80fe0f040c1c3070f000c00f0c0073c1
noncomputable def c45S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c45t⟩
theorem c45t_closed : every (GhostNGram.checkLocal c45M c45S 1) c45t.values = true := by
  decide +kernel
noncomputable def c45 : VerifiedNonhalting4 := ⟨c45M,
  GhostNGram.check_neverHalts c45M c45S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c45t_closed)⟩
noncomputable def c46M : Machine 4 := unpackMachine4 4015409217
noncomputable def c46tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fc300133c03f0cfc0f3003c033000c0c30ccc30f0
noncomputable def c46tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30cd0f3700dcc340cd0f073c103070c13304fc1
noncomputable def c46tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13057) c46tll c46tlr
noncomputable def c46trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcfb33ecfc803ec0f80f2c3c833200cb032ccc83f2
noncomputable def c46trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccf3f3cfc3303cf0f300cf03c3f83fecff8cc3
noncomputable def c46tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c46trl c46trr
noncomputable def c46t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13261) c46tl c46tr
noncomputable def c46S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c46t⟩
theorem c46tll_closed : every (GhostNGram.checkLocal c46M c46S 1) c46tll.values = true := by
  decide +kernel
theorem c46tlr_closed : every (GhostNGram.checkLocal c46M c46S 1) c46tlr.values = true := by
  decide +kernel
theorem c46tl_closed : every (GhostNGram.checkLocal c46M c46S 1) c46tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13057) c46tll c46tlr (by decide +kernel) c46tll_closed c46tlr_closed
theorem c46trl_closed : every (GhostNGram.checkLocal c46M c46S 1) c46trl.values = true := by
  decide +kernel
theorem c46trr_closed : every (GhostNGram.checkLocal c46M c46S 1) c46trr.values = true := by
  decide +kernel
theorem c46tr_closed : every (GhostNGram.checkLocal c46M c46S 1) c46tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c46trl c46trr (by decide +kernel) c46trl_closed c46trr_closed
theorem c46t_closed : every (GhostNGram.checkLocal c46M c46S 1) c46t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13261) c46tl c46tr (by decide +kernel) c46tl_closed c46tr_closed
noncomputable def c46 : VerifiedNonhalting4 := ⟨c46M,
  GhostNGram.check_neverHalts c46M c46S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c46t_closed)⟩
noncomputable def c47M : Machine 4 := unpackMachine4 4015465217
noncomputable def c47tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3fc10ff73c1c3043c13f07cf0c0070f000c00f033c00c1
noncomputable def c47tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x303fc0f33fbcfe300c03e03f80323ff7ffdc0cb0fe
noncomputable def c47t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c47tl c47tr
noncomputable def c47S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c47t⟩
theorem c47tl_closed : every (GhostNGram.checkLocal c47M c47S 1) c47tl.values = true := by
  decide +kernel
theorem c47tr_closed : every (GhostNGram.checkLocal c47M c47S 1) c47tr.values = true := by
  decide +kernel
theorem c47t_closed : every (GhostNGram.checkLocal c47M c47S 1) c47t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c47tl c47tr (by decide +kernel) c47tl_closed c47tr_closed
noncomputable def c47 : VerifiedNonhalting4 := ⟨c47M,
  GhostNGram.check_neverHalts c47M c47S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c47t_closed)⟩
noncomputable def c48M : Machine 4 := unpackMachine4 4015489217
noncomputable def c48tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33c13f070c1c0040c10f043f0cfc30f000c00f033c0ff0
noncomputable def c48tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccf3f3cc030ffb3fe303f03e03fb032cff403200fb0fe
noncomputable def c48t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c48tl c48tr
noncomputable def c48S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c48t⟩
theorem c48tl_closed : every (GhostNGram.checkLocal c48M c48S 1) c48tl.values = true := by
  decide +kernel
theorem c48tr_closed : every (GhostNGram.checkLocal c48M c48S 1) c48tr.values = true := by
  decide +kernel
theorem c48t_closed : every (GhostNGram.checkLocal c48M c48S 1) c48t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c48tl c48tr (by decide +kernel) c48tl_closed c48tr_closed
noncomputable def c48 : VerifiedNonhalting4 := ⟨c48M,
  GhostNGram.check_neverHalts c48M c48S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c48t_closed)⟩
noncomputable def c49M : Machine 4 := unpackMachine4 5295361217
noncomputable def c49tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf040c1c30400100c00f0c3c3001
noncomputable def c49tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303f003300c0fe3f0403200fb0fe
noncomputable def c49t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13249) c49tl c49tr
noncomputable def c49S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c49t⟩
theorem c49tl_closed : every (GhostNGram.checkLocal c49M c49S 1) c49tl.values = true := by
  decide +kernel
theorem c49tr_closed : every (GhostNGram.checkLocal c49M c49S 1) c49tr.values = true := by
  decide +kernel
theorem c49t_closed : every (GhostNGram.checkLocal c49M c49S 1) c49t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13249) c49tl c49tr (by decide +kernel) c49tl_closed c49tr_closed
noncomputable def c49 : VerifiedNonhalting4 := ⟨c49M,
  GhostNGram.check_neverHalts c49M c49S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c49t_closed)⟩
noncomputable def c50M : Machine 4 := unpackMachine4 7855361237
noncomputable def c50tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc307001030400c00c00f0c3c300c
noncomputable def c50tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303f0fe300c03ecf04fc100c80fe
noncomputable def c50t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c50tl c50tr
noncomputable def c50S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c50t⟩
theorem c50tl_closed : every (GhostNGram.checkLocal c50M c50S 1) c50tl.values = true := by
  decide +kernel
theorem c50tr_closed : every (GhostNGram.checkLocal c50M c50S 1) c50tr.values = true := by
  decide +kernel
theorem c50t_closed : every (GhostNGram.checkLocal c50M c50S 1) c50t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c50tl c50tr (by decide +kernel) c50tl_closed c50tr_closed
noncomputable def c50 : VerifiedNonhalting4 := ⟨c50M,
  GhostNGram.check_neverHalts c50M c50S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c50t_closed)⟩
noncomputable def c51M : Machine 4 := unpackMachine4 7855361257
noncomputable def c51tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30c10007001030400c00c00f0c3c300c
noncomputable def c51tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303f0fe300c03ecf04fc100c80fe
noncomputable def c51t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c51tl c51tr
noncomputable def c51S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c51t⟩
theorem c51tl_closed : every (GhostNGram.checkLocal c51M c51S 1) c51tl.values = true := by
  decide +kernel
theorem c51tr_closed : every (GhostNGram.checkLocal c51M c51S 1) c51tr.values = true := by
  decide +kernel
theorem c51t_closed : every (GhostNGram.checkLocal c51M c51S 1) c51t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c51tl c51tr (by decide +kernel) c51tl_closed c51tr_closed
noncomputable def c51 : VerifiedNonhalting4 := ⟨c51M,
  GhostNGram.check_neverHalts c51M c51S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c51t_closed)⟩
noncomputable def c52M : Machine 4 := unpackMachine4 7855361277
noncomputable def c52tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc307001030400c00c00f0c3c300c
noncomputable def c52tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303f0fe300c03ecf04fc100c80fe
noncomputable def c52t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c52tl c52tr
noncomputable def c52S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c52t⟩
theorem c52tl_closed : every (GhostNGram.checkLocal c52M c52S 1) c52tl.values = true := by
  decide +kernel
theorem c52tr_closed : every (GhostNGram.checkLocal c52M c52S 1) c52tr.values = true := by
  decide +kernel
theorem c52t_closed : every (GhostNGram.checkLocal c52M c52S 1) c52t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c52tl c52tr (by decide +kernel) c52tl_closed c52tr_closed
noncomputable def c52 : VerifiedNonhalting4 := ⟨c52M,
  GhostNGram.check_neverHalts c52M c52S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c52t_closed)⟩
noncomputable def c53M : Machine 4 := unpackMachine4 7855361297
noncomputable def c53tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30c10007001030400c00c00f0c3c300c
noncomputable def c53tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0fc3f8003300c03ecf04fc100c80fe
noncomputable def c53t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c53tl c53tr
noncomputable def c53S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c53t⟩
theorem c53tl_closed : every (GhostNGram.checkLocal c53M c53S 1) c53tl.values = true := by
  decide +kernel
theorem c53tr_closed : every (GhostNGram.checkLocal c53M c53S 1) c53tr.values = true := by
  decide +kernel
theorem c53t_closed : every (GhostNGram.checkLocal c53M c53S 1) c53t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c53tl c53tr (by decide +kernel) c53tl_closed c53tr_closed
noncomputable def c53 : VerifiedNonhalting4 := ⟨c53M,
  GhostNGram.check_neverHalts c53M c53S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c53t_closed)⟩
noncomputable def c54M : Machine 4 := unpackMachine4 7855361377
noncomputable def c54tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x1278c80404580eda21000909424b08b400002010000000c804002424f92c22e800424b0000424f180000000006000003e4f18022d0001da400023e5092c
noncomputable def c54tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x116084a0fc045ca1283f0116000100d745800081f011727ca0fc0004a1279222e8001d6d8002424f58e000800016380023e4f58e000127c9e4804582127d2
noncomputable def c54t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1546725098370) c54tl c54tr
noncomputable def c54S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x2509021293e50941f280010849ef93c0038000), (unpackWindows 5 3 5 0x1174011645a00020000), c54t⟩
theorem c54tl_closed : every (GhostNGram.checkLocal c54M c54S 2) c54tl.values = true := by
  decide +kernel
theorem c54tr_closed : every (GhostNGram.checkLocal c54M c54S 2) c54tr.values = true := by
  decide +kernel
theorem c54t_closed : every (GhostNGram.checkLocal c54M c54S 2) c54t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1546725098370) c54tl c54tr (by decide +kernel) c54tl_closed c54tr_closed
noncomputable def c54 : VerifiedNonhalting4 := ⟨c54M,
  GhostNGram.check_neverHalts c54M c54S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c54t_closed)⟩
noncomputable def c55M : Machine 4 := unpackMachine4 7855361397
noncomputable def c55tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0700103070c1003300c00c00f0c3c0001
noncomputable def c55tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0f000f003300c0fe3f0403200fb0fe
noncomputable def c55t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13249) c55tl c55tr
noncomputable def c55S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c55t⟩
theorem c55tl_closed : every (GhostNGram.checkLocal c55M c55S 1) c55tl.values = true := by
  decide +kernel
theorem c55tr_closed : every (GhostNGram.checkLocal c55M c55S 1) c55tr.values = true := by
  decide +kernel
theorem c55t_closed : every (GhostNGram.checkLocal c55M c55S 1) c55t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13249) c55tl c55tr (by decide +kernel) c55tl_closed c55tr_closed
noncomputable def c55 : VerifiedNonhalting4 := ⟨c55M,
  GhostNGram.check_neverHalts c55M c55S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c55t_closed)⟩
noncomputable def c56M : Machine 4 := unpackMachine4 7855361477
noncomputable def c56tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30c10f070fcc0040c100f303c00c00f0c3c00fc
noncomputable def c56tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c03303c0fec3f8c0330c803e3f07fc100c8c3e
noncomputable def c56t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13249) c56tl c56tr
noncomputable def c56S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c56t⟩
theorem c56tl_closed : every (GhostNGram.checkLocal c56M c56S 1) c56tl.values = true := by
  decide +kernel
theorem c56tr_closed : every (GhostNGram.checkLocal c56M c56S 1) c56tr.values = true := by
  decide +kernel
theorem c56t_closed : every (GhostNGram.checkLocal c56M c56S 1) c56t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13249) c56tl c56tr (by decide +kernel) c56tl_closed c56tr_closed
noncomputable def c56 : VerifiedNonhalting4 := ⟨c56M,
  GhostNGram.check_neverHalts c56M c56S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c56t_closed)⟩
noncomputable def c57M : Machine 4 := unpackMachine4 7855361497
noncomputable def c57tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc307001030403c00c00f0c3c303c
noncomputable def c57tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303f0fe300c03ecf04fc100c80fe
noncomputable def c57t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c57tl c57tr
noncomputable def c57S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c57t⟩
theorem c57tl_closed : every (GhostNGram.checkLocal c57M c57S 1) c57tl.values = true := by
  decide +kernel
theorem c57tr_closed : every (GhostNGram.checkLocal c57M c57S 1) c57tr.values = true := by
  decide +kernel
theorem c57t_closed : every (GhostNGram.checkLocal c57M c57S 1) c57t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c57tl c57tr (by decide +kernel) c57tl_closed c57tr_closed
noncomputable def c57 : VerifiedNonhalting4 := ⟨c57M,
  GhostNGram.check_neverHalts c57M c57S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c57t_closed)⟩
noncomputable def c58M : Machine 4 := unpackMachine4 7855361557
noncomputable def c58tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcc1c0040c1c30403c00c00f0c3c303c
noncomputable def c58tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0f03fb0fe300c03ecf04fc100cb03e
noncomputable def c58t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c58tl c58tr
noncomputable def c58S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c58t⟩
theorem c58tl_closed : every (GhostNGram.checkLocal c58M c58S 1) c58tl.values = true := by
  decide +kernel
theorem c58tr_closed : every (GhostNGram.checkLocal c58M c58S 1) c58tr.values = true := by
  decide +kernel
theorem c58t_closed : every (GhostNGram.checkLocal c58M c58S 1) c58t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c58tl c58tr (by decide +kernel) c58tl_closed c58tr_closed
noncomputable def c58 : VerifiedNonhalting4 := ⟨c58M,
  GhostNGram.check_neverHalts c58M c58S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c58t_closed)⟩
noncomputable def c59M : Machine 4 := unpackMachine4 7855361577
noncomputable def c59tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x1378c80404580eda21000909c26b08b400002010000000c804002426f9ac22e800426b0000426f180000000006000003e6f18022d0001da400023e709ac
noncomputable def c59tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x116084e0fc045ce1383f0116000100d745800081f011737ce0fc0004e1379222e8001d6d8002426f58e000800016380023e6f58e000137cde4804582137d2
noncomputable def c59t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1546725098370) c59tl c59tr
noncomputable def c59S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x270982139be709c1f38001084def9bc0038000), (unpackWindows 5 3 5 0x1174011645a00020000), c59t⟩
theorem c59tl_closed : every (GhostNGram.checkLocal c59M c59S 2) c59tl.values = true := by
  decide +kernel
theorem c59tr_closed : every (GhostNGram.checkLocal c59M c59S 2) c59tr.values = true := by
  decide +kernel
theorem c59t_closed : every (GhostNGram.checkLocal c59M c59S 2) c59t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1546725098370) c59tl c59tr (by decide +kernel) c59tl_closed c59tr_closed
noncomputable def c59 : VerifiedNonhalting4 := ⟨c59M,
  GhostNGram.check_neverHalts c59M c59S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c59t_closed)⟩
noncomputable def c60M : Machine 4 := unpackMachine4 9135369217
noncomputable def c60tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf070c10f0700100c00f0c3c00c1
noncomputable def c60tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303f0fe300c03e003700d00c80fe
noncomputable def c60t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c60tl c60tr
noncomputable def c60S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c60t⟩
theorem c60tl_closed : every (GhostNGram.checkLocal c60M c60S 1) c60tl.values = true := by
  decide +kernel
theorem c60tr_closed : every (GhostNGram.checkLocal c60M c60S 1) c60tr.values = true := by
  decide +kernel
theorem c60t_closed : every (GhostNGram.checkLocal c60M c60S 1) c60t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c60tl c60tr (by decide +kernel) c60tl_closed c60tr_closed
noncomputable def c60 : VerifiedNonhalting4 := ⟨c60M,
  GhostNGram.check_neverHalts c60M c60S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c60t_closed)⟩
noncomputable def c61M : Machine 4 := unpackMachine4 9135409217
noncomputable def c61tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33f0c0040f0c3c03f00cc333000c303030c0f30
noncomputable def c61tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc3400dc03430d0f073c103070c13304fc1
noncomputable def c61tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13057) c61tll c61tlr
noncomputable def c61trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x333e03f803ec0f833e0cc80f2c3373cd00c83f2
noncomputable def c61trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f3cc0f3c3cccf3c0ccc30ffb3fe300cfc3
noncomputable def c61tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12542) c61trl c61trr
noncomputable def c61t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c61tl c61tr
noncomputable def c61S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c61t⟩
theorem c61tll_closed : every (GhostNGram.checkLocal c61M c61S 1) c61tll.values = true := by
  decide +kernel
theorem c61tlr_closed : every (GhostNGram.checkLocal c61M c61S 1) c61tlr.values = true := by
  decide +kernel
theorem c61tl_closed : every (GhostNGram.checkLocal c61M c61S 1) c61tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13057) c61tll c61tlr (by decide +kernel) c61tll_closed c61tlr_closed
theorem c61trl_closed : every (GhostNGram.checkLocal c61M c61S 1) c61trl.values = true := by
  decide +kernel
theorem c61trr_closed : every (GhostNGram.checkLocal c61M c61S 1) c61trr.values = true := by
  decide +kernel
theorem c61tr_closed : every (GhostNGram.checkLocal c61M c61S 1) c61tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12542) c61trl c61trr (by decide +kernel) c61trl_closed c61trr_closed
theorem c61t_closed : every (GhostNGram.checkLocal c61M c61S 1) c61t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c61tl c61tr (by decide +kernel) c61tl_closed c61tr_closed
noncomputable def c61 : VerifiedNonhalting4 := ⟨c61M,
  GhostNGram.check_neverHalts c61M c61S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c61t_closed)⟩
noncomputable def c62M : Machine 4 := unpackMachine4 9135489217
noncomputable def c62tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3301cfc0ff0c004cf000c00f0c3c03f0
noncomputable def c62tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30fdc0f433dccf4fc1c3043c1cf0403d
noncomputable def c62tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c62tll c62tlr
noncomputable def c62trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30fe00f833e03f80f2cff40320cc83f2
noncomputable def c62trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcf303cf0f333ccc3cff8c033c0cfc3
noncomputable def c62tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1022) c62trl c62trr
noncomputable def c62t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c62tl c62tr
noncomputable def c62S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c62t⟩
theorem c62tll_closed : every (GhostNGram.checkLocal c62M c62S 1) c62tll.values = true := by
  decide +kernel
theorem c62tlr_closed : every (GhostNGram.checkLocal c62M c62S 1) c62tlr.values = true := by
  decide +kernel
theorem c62tl_closed : every (GhostNGram.checkLocal c62M c62S 1) c62tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c62tll c62tlr (by decide +kernel) c62tll_closed c62tlr_closed
theorem c62trl_closed : every (GhostNGram.checkLocal c62M c62S 1) c62trl.values = true := by
  decide +kernel
theorem c62trr_closed : every (GhostNGram.checkLocal c62M c62S 1) c62trr.values = true := by
  decide +kernel
theorem c62tr_closed : every (GhostNGram.checkLocal c62M c62S 1) c62tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1022) c62trl c62trr (by decide +kernel) c62trl_closed c62trr_closed
theorem c62t_closed : every (GhostNGram.checkLocal c62M c62S 1) c62t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c62tl c62tr (by decide +kernel) c62tl_closed c62tr_closed
noncomputable def c62 : VerifiedNonhalting4 := ⟨c62M,
  GhostNGram.check_neverHalts c62M c62S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c62t_closed)⟩
noncomputable def c63M : Machine 4 := unpackMachine4 10415361217
noncomputable def c63t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x303f0fe300f03e00c803e03fb3c1c3043c1c00403003c30f00304fc1
noncomputable def c63S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c63t⟩
theorem c63t_closed : every (GhostNGram.checkLocal c63M c63S 1) c63t.values = true := by
  decide +kernel
noncomputable def c63 : VerifiedNonhalting4 := ⟨c63M,
  GhostNGram.check_neverHalts c63M c63S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c63t_closed)⟩
noncomputable def c64M : Machine 4 := unpackMachine4 11695361217
noncomputable def c64tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f070c10f073c1000700100c00f0c3c00c1
noncomputable def c64tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0f300c00fc03c00300f80fec3fb003
noncomputable def c64t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c64tl c64tr
noncomputable def c64S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c64t⟩
theorem c64tl_closed : every (GhostNGram.checkLocal c64M c64S 1) c64tl.values = true := by
  decide +kernel
theorem c64tr_closed : every (GhostNGram.checkLocal c64M c64S 1) c64tr.values = true := by
  decide +kernel
theorem c64t_closed : every (GhostNGram.checkLocal c64M c64S 1) c64t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c64tl c64tr (by decide +kernel) c64tl_closed c64tr_closed
noncomputable def c64 : VerifiedNonhalting4 := ⟨c64M,
  GhostNGram.check_neverHalts c64M c64S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c64t_closed)⟩
noncomputable def c65M : Machine 4 := unpackMachine4 14255377217
noncomputable def c65tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c1c0040c1c3070f000c3c3003c0001
noncomputable def c65tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3f03fb0fe300c0323f0700d333403e
noncomputable def c65t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13249) c65tl c65tr
noncomputable def c65S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c65t⟩
theorem c65tl_closed : every (GhostNGram.checkLocal c65M c65S 1) c65tl.values = true := by
  decide +kernel
theorem c65tr_closed : every (GhostNGram.checkLocal c65M c65S 1) c65tr.values = true := by
  decide +kernel
theorem c65t_closed : every (GhostNGram.checkLocal c65M c65S 1) c65t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13249) c65tl c65tr (by decide +kernel) c65tl_closed c65tr_closed
noncomputable def c65 : VerifiedNonhalting4 := ⟨c65M,
  GhostNGram.check_neverHalts c65M c65S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c65t_closed)⟩
noncomputable def c66M : Machine 4 := unpackMachine4 14255385217
noncomputable def c66tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33c103070c10f070f000c3c3003c3001
noncomputable def c66tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30ff0fe300f03e333403200f80fe
noncomputable def c66t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c66tl c66tr
noncomputable def c66S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c66t⟩
theorem c66tl_closed : every (GhostNGram.checkLocal c66M c66S 1) c66tl.values = true := by
  decide +kernel
theorem c66tr_closed : every (GhostNGram.checkLocal c66M c66S 1) c66tr.values = true := by
  decide +kernel
theorem c66t_closed : every (GhostNGram.checkLocal c66M c66S 1) c66t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c66tl c66tr (by decide +kernel) c66tl_closed c66tr_closed
noncomputable def c66 : VerifiedNonhalting4 := ⟨c66M,
  GhostNGram.check_neverHalts c66M c66S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c66t_closed)⟩
noncomputable def c67M : Machine 4 := unpackMachine4 14255393217
noncomputable def c67tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33c13f040c1c3043c103c30f000c0c30f0c3001
noncomputable def c67tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30fcc0300ff03f00f80fec334ccd00cb0fe
noncomputable def c67t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c67tl c67tr
noncomputable def c67S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c67t⟩
theorem c67tl_closed : every (GhostNGram.checkLocal c67M c67S 1) c67tl.values = true := by
  decide +kernel
theorem c67tr_closed : every (GhostNGram.checkLocal c67M c67S 1) c67tr.values = true := by
  decide +kernel
theorem c67t_closed : every (GhostNGram.checkLocal c67M c67S 1) c67t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c67tl c67tr (by decide +kernel) c67tl_closed c67tr_closed
noncomputable def c67 : VerifiedNonhalting4 := ⟨c67M,
  GhostNGram.check_neverHalts c67M c67S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c67t_closed)⟩
noncomputable def c68M : Machine 4 := unpackMachine4 14255433217
noncomputable def c68tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc0304c0010030430f0000c0f030303c330f0
noncomputable def c68tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc0f3730cd00f3733c1c0f04c3c10cf0430cd
noncomputable def c68tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 961) c68tll c68tlr
noncomputable def c68tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x30cfc033fc0cfc303f0fc0f3f03cc0ff0f030c00c0f03c03fb0032000f800fe303f8cf03
noncomputable def c68t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50125) c68tl c68tr
noncomputable def c68S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 5 3 2 0x330ccc00), c68t⟩
theorem c68tll_closed : every (GhostNGram.checkLocal c68M c68S 2) c68tll.values = true := by
  decide +kernel
theorem c68tlr_closed : every (GhostNGram.checkLocal c68M c68S 2) c68tlr.values = true := by
  decide +kernel
theorem c68tl_closed : every (GhostNGram.checkLocal c68M c68S 2) c68tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 961) c68tll c68tlr (by decide +kernel) c68tll_closed c68tlr_closed
theorem c68tr_closed : every (GhostNGram.checkLocal c68M c68S 2) c68tr.values = true := by
  decide +kernel
theorem c68t_closed : every (GhostNGram.checkLocal c68M c68S 2) c68t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50125) c68tl c68tr (by decide +kernel) c68tl_closed c68tr_closed
noncomputable def c68 : VerifiedNonhalting4 := ⟨c68M,
  GhostNGram.check_neverHalts c68M c68S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c68t_closed)⟩
noncomputable def c69M : Machine 4 := unpackMachine4 14255457217
noncomputable def c69tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f07fc10f040c1c3073c1c004cf0f3c00f000c3c30c3c3c01
noncomputable def c69tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc0330fc0fec0c803ec3f8ffdfff43fd33f7cfdcff4032
noncomputable def c69t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c69tl c69tr
noncomputable def c69S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c69t⟩
theorem c69tl_closed : every (GhostNGram.checkLocal c69M c69S 1) c69tl.values = true := by
  decide +kernel
theorem c69tr_closed : every (GhostNGram.checkLocal c69M c69S 1) c69tr.values = true := by
  decide +kernel
theorem c69t_closed : every (GhostNGram.checkLocal c69M c69S 1) c69t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c69tl c69tr (by decide +kernel) c69tl_closed c69tr_closed
noncomputable def c69 : VerifiedNonhalting4 := ⟨c69M,
  GhostNGram.check_neverHalts c69M c69S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c69t_closed)⟩
noncomputable def c70M : Machine 4 := unpackMachine4 14255465217
noncomputable def c70tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f070c10f073c1c3c300100c3c3003c00c1
noncomputable def c70tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30ff0fe300fc0300fbc3e33f7cfd00c80fe
noncomputable def c70t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16321) c70tl c70tr
noncomputable def c70S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c70t⟩
theorem c70tl_closed : every (GhostNGram.checkLocal c70M c70S 1) c70tl.values = true := by
  decide +kernel
theorem c70tr_closed : every (GhostNGram.checkLocal c70M c70S 1) c70tr.values = true := by
  decide +kernel
theorem c70t_closed : every (GhostNGram.checkLocal c70M c70S 1) c70t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16321) c70tl c70tr (by decide +kernel) c70tl_closed c70tr_closed
noncomputable def c70 : VerifiedNonhalting4 := ⟨c70M,
  GhostNGram.check_neverHalts c70M c70S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c70t_closed)⟩
noncomputable def c71M : Machine 4 := unpackMachine4 14255473217
noncomputable def c71tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f070c10f073c1c3c300100c3c3003c00c1
noncomputable def c71tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3fc3f8c0330fc03e33f7cfd00c80fe
noncomputable def c71t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16321) c71tl c71tr
noncomputable def c71S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c71t⟩
theorem c71tl_closed : every (GhostNGram.checkLocal c71M c71S 1) c71tl.values = true := by
  decide +kernel
theorem c71tr_closed : every (GhostNGram.checkLocal c71M c71S 1) c71tr.values = true := by
  decide +kernel
theorem c71t_closed : every (GhostNGram.checkLocal c71M c71S 1) c71t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16321) c71tl c71tr (by decide +kernel) c71tl_closed c71tr_closed
noncomputable def c71 : VerifiedNonhalting4 := ⟨c71M,
  GhostNGram.check_neverHalts c71M c71S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c71t_closed)⟩
noncomputable def c72M : Machine 4 := unpackMachine4 15535465217
noncomputable def c72tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfc1ff043c103070c1cf07cf0c0070f000c00f033c3c01
noncomputable def c72tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3ff0ffcfec3f8cfe300f03200fbffdcff4ffd00c80fe
noncomputable def c72t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c72tl c72tr
noncomputable def c72S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c72t⟩
theorem c72tl_closed : every (GhostNGram.checkLocal c72M c72S 1) c72tl.values = true := by
  decide +kernel
theorem c72tr_closed : every (GhostNGram.checkLocal c72M c72S 1) c72tr.values = true := by
  decide +kernel
theorem c72t_closed : every (GhostNGram.checkLocal c72M c72S 1) c72t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c72tl c72tr (by decide +kernel) c72tl_closed c72tr_closed
noncomputable def c72 : VerifiedNonhalting4 := ⟨c72M,
  GhostNGram.check_neverHalts c72M c72S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c72t_closed)⟩
noncomputable def c73M : Machine 4 := unpackMachine4 15535505217
noncomputable def c73tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xccf07f0010030433c1fc3c0c001000c0c0f03c3c0f001
noncomputable def c73tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x303fb0032f00c8003eccff4f3fd3c3f7f0fd0cff7f3fd
noncomputable def c73tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258109) c73tll c73tlr
noncomputable def c73trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3fff8cffe0fffb3ffe3cffbf3fefc3f833feccff80ffe
noncomputable def c73trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f3ff0cfff33ff3cffcf0ff0c00f303ffc0fff0ff
noncomputable def c73tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 262142) c73trl c73trr
noncomputable def c73t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61694) c73tl c73tr
noncomputable def c73S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0xfcfcc3300), c73t⟩
theorem c73tll_closed : every (GhostNGram.checkLocal c73M c73S 2) c73tll.values = true := by
  decide +kernel
theorem c73tlr_closed : every (GhostNGram.checkLocal c73M c73S 2) c73tlr.values = true := by
  decide +kernel
theorem c73tl_closed : every (GhostNGram.checkLocal c73M c73S 2) c73tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258109) c73tll c73tlr (by decide +kernel) c73tll_closed c73tlr_closed
theorem c73trl_closed : every (GhostNGram.checkLocal c73M c73S 2) c73trl.values = true := by
  decide +kernel
theorem c73trr_closed : every (GhostNGram.checkLocal c73M c73S 2) c73trr.values = true := by
  decide +kernel
theorem c73tr_closed : every (GhostNGram.checkLocal c73M c73S 2) c73tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 262142) c73trl c73trr (by decide +kernel) c73trl_closed c73trr_closed
theorem c73t_closed : every (GhostNGram.checkLocal c73M c73S 2) c73t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61694) c73tl c73tr (by decide +kernel) c73tl_closed c73tr_closed
noncomputable def c73 : VerifiedNonhalting4 := ⟨c73M,
  GhostNGram.check_neverHalts c73M c73S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c73t_closed)⟩
noncomputable def c74M : Machine 4 := unpackMachine4 16815361237
noncomputable def c74tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c1c0040c1c30700c00c00f0c3c0ccc
noncomputable def c74tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30ff0fe300c03e3f04032f0c80fe
noncomputable def c74t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13249) c74tl c74tr
noncomputable def c74S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c74t⟩
theorem c74tl_closed : every (GhostNGram.checkLocal c74M c74S 1) c74tl.values = true := by
  decide +kernel
theorem c74tr_closed : every (GhostNGram.checkLocal c74M c74S 1) c74tr.values = true := by
  decide +kernel
theorem c74t_closed : every (GhostNGram.checkLocal c74M c74S 1) c74t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13249) c74tl c74tr (by decide +kernel) c74tl_closed c74tr_closed
noncomputable def c74 : VerifiedNonhalting4 := ⟨c74M,
  GhostNGram.check_neverHalts c74M c74S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c74t_closed)⟩
noncomputable def c75M : Machine 4 := unpackMachine4 16815361277
noncomputable def c75tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33c103070c10f04ccc00c00f0c3c3001
noncomputable def c75tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30ff0fe300f03e00cbc3200f80fe
noncomputable def c75t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c75tl c75tr
noncomputable def c75S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c75t⟩
theorem c75tl_closed : every (GhostNGram.checkLocal c75M c75S 1) c75tl.values = true := by
  decide +kernel
theorem c75tr_closed : every (GhostNGram.checkLocal c75M c75S 1) c75tr.values = true := by
  decide +kernel
theorem c75t_closed : every (GhostNGram.checkLocal c75M c75S 1) c75t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c75tl c75tr (by decide +kernel) c75tl_closed c75tr_closed
noncomputable def c75 : VerifiedNonhalting4 := ⟨c75M,
  GhostNGram.check_neverHalts c75M c75S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c75t_closed)⟩
noncomputable def c76M : Machine 4 := unpackMachine4 16815361297
noncomputable def c76tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c1cf0700103070c103330cc00c00f0c3c0ccc
noncomputable def c76tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30fcc0300ff03f00f80fe00c8c32f0cb0fe
noncomputable def c76t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c76tl c76tr
noncomputable def c76S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c76t⟩
theorem c76tl_closed : every (GhostNGram.checkLocal c76M c76S 1) c76tl.values = true := by
  decide +kernel
theorem c76tr_closed : every (GhostNGram.checkLocal c76M c76S 1) c76tr.values = true := by
  decide +kernel
theorem c76t_closed : every (GhostNGram.checkLocal c76M c76S 1) c76t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c76tl c76tr (by decide +kernel) c76tl_closed c76tr_closed
noncomputable def c76 : VerifiedNonhalting4 := ⟨c76M,
  GhostNGram.check_neverHalts c76M c76S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c76t_closed)⟩
noncomputable def c77M : Machine 4 := unpackMachine4 16815361397
noncomputable def c77tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x300103073cc3f33fcc3333ccc00c00f0c3c03cc
noncomputable def c77tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ff200f8cf2f3c8ff2ff040320f073c13f07c32
noncomputable def c77tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12481) c77tll c77tlr
noncomputable def c77trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33033c0cc03f00c3030ffb3fe03fb0fef3fbffe
noncomputable def c77trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffccfff3fcfffccfcf3f30ffc3f0cfff3f
noncomputable def c77tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16131) c77trl c77trr
noncomputable def c77t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c77tl c77tr
noncomputable def c77S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c77t⟩
theorem c77tll_closed : every (GhostNGram.checkLocal c77M c77S 1) c77tll.values = true := by
  decide +kernel
theorem c77tlr_closed : every (GhostNGram.checkLocal c77M c77S 1) c77tlr.values = true := by
  decide +kernel
theorem c77tl_closed : every (GhostNGram.checkLocal c77M c77S 1) c77tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12481) c77tll c77tlr (by decide +kernel) c77tll_closed c77tlr_closed
theorem c77trl_closed : every (GhostNGram.checkLocal c77M c77S 1) c77trl.values = true := by
  decide +kernel
theorem c77trr_closed : every (GhostNGram.checkLocal c77M c77S 1) c77trr.values = true := by
  decide +kernel
theorem c77tr_closed : every (GhostNGram.checkLocal c77M c77S 1) c77tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16131) c77trl c77trr (by decide +kernel) c77trl_closed c77trr_closed
theorem c77t_closed : every (GhostNGram.checkLocal c77M c77S 1) c77t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c77tl c77tr (by decide +kernel) c77tl_closed c77tr_closed
noncomputable def c77 : VerifiedNonhalting4 := ⟨c77M,
  GhostNGram.check_neverHalts c77M c77S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c77t_closed)⟩
noncomputable def c78M : Machine 4 := unpackMachine4 16815361477
noncomputable def c78tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf040c1c3043c133f3cfc00c00f0c3c3001
noncomputable def c78tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30ff0fe300fc0300fbc3eff04032f0c80fe
noncomputable def c78t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c78tl c78tr
noncomputable def c78S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c78t⟩
theorem c78tl_closed : every (GhostNGram.checkLocal c78M c78S 1) c78tl.values = true := by
  decide +kernel
theorem c78tr_closed : every (GhostNGram.checkLocal c78M c78S 1) c78tr.values = true := by
  decide +kernel
theorem c78t_closed : every (GhostNGram.checkLocal c78M c78S 1) c78t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c78tl c78tr (by decide +kernel) c78tl_closed c78tr_closed
noncomputable def c78 : VerifiedNonhalting4 := ⟨c78M,
  GhostNGram.check_neverHalts c78M c78S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c78t_closed)⟩
noncomputable def c79M : Machine 4 := unpackMachine4 16815361497
noncomputable def c79tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf040c1c3043c133f3cfc00c00f0c3c3001
noncomputable def c79tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3fc3f8c0330fc03eff04032f0c80fe
noncomputable def c79t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c79tl c79tr
noncomputable def c79S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c79t⟩
theorem c79tl_closed : every (GhostNGram.checkLocal c79M c79S 1) c79tl.values = true := by
  decide +kernel
theorem c79tr_closed : every (GhostNGram.checkLocal c79M c79S 1) c79tr.values = true := by
  decide +kernel
theorem c79t_closed : every (GhostNGram.checkLocal c79M c79S 1) c79t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c79tl c79tr (by decide +kernel) c79tl_closed c79tr_closed
noncomputable def c79 : VerifiedNonhalting4 := ⟨c79M,
  GhostNGram.check_neverHalts c79M c79S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c79t_closed)⟩
noncomputable def c80M : Machine 4 := unpackMachine4 16815361577
noncomputable def c80tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3fc100cb3c1c3043c13f07cfcc0070f000c00f033f00c1
noncomputable def c80tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfff3ffc03fff8c0330fc3fecff80fe00fbc3ec3f8ffe
noncomputable def c80t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c80tl c80tr
noncomputable def c80S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c80t⟩
theorem c80tl_closed : every (GhostNGram.checkLocal c80M c80S 1) c80tl.values = true := by
  decide +kernel
theorem c80tr_closed : every (GhostNGram.checkLocal c80M c80S 1) c80tr.values = true := by
  decide +kernel
theorem c80t_closed : every (GhostNGram.checkLocal c80M c80S 1) c80t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c80tl c80tr (by decide +kernel) c80tl_closed c80tr_closed
noncomputable def c80 : VerifiedNonhalting4 := ⟨c80M,
  GhostNGram.check_neverHalts c80M c80S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c80t_closed)⟩
noncomputable def c81M : Machine 4 := unpackMachine4 16815361597
noncomputable def c81tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3fc100cb3c1c3043c13f07cfcc0070f000c00f033f00c1
noncomputable def c81tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fffffff0fc3ffcfffcfe300f0fe00f80fe33f8c3f
noncomputable def c81t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c81tl c81tr
noncomputable def c81S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c81t⟩
theorem c81tl_closed : every (GhostNGram.checkLocal c81M c81S 1) c81tl.values = true := by
  decide +kernel
theorem c81tr_closed : every (GhostNGram.checkLocal c81M c81S 1) c81tr.values = true := by
  decide +kernel
theorem c81t_closed : every (GhostNGram.checkLocal c81M c81S 1) c81t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c81tl c81tr (by decide +kernel) c81tl_closed c81tr_closed
noncomputable def c81 : VerifiedNonhalting4 := ⟨c81M,
  GhostNGram.check_neverHalts c81M c81S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c81t_closed)⟩
noncomputable def c82M : Machine 4 := unpackMachine4 18095361217
noncomputable def c82tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf070c10f0700100c00f0c3c00c1
noncomputable def c82tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fcc03f00c0feff0403200fb0fe
noncomputable def c82t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c82tl c82tr
noncomputable def c82S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c82t⟩
theorem c82tl_closed : every (GhostNGram.checkLocal c82M c82S 1) c82tl.values = true := by
  decide +kernel
theorem c82tr_closed : every (GhostNGram.checkLocal c82M c82S 1) c82tr.values = true := by
  decide +kernel
theorem c82t_closed : every (GhostNGram.checkLocal c82M c82S 1) c82t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c82tl c82tr (by decide +kernel) c82tl_closed c82tr_closed
noncomputable def c82 : VerifiedNonhalting4 := ⟨c82M,
  GhostNGram.check_neverHalts c82M c82S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c82t_closed)⟩
noncomputable def c83M : Machine 4 := unpackMachine4 20655361237
noncomputable def c83tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30c1c333001030400c00c00f0c3c00cc
noncomputable def c83tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30ff0fe300c03ecf04fc100c80fe
noncomputable def c83t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c83tl c83tr
noncomputable def c83S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c83t⟩
theorem c83tl_closed : every (GhostNGram.checkLocal c83M c83S 1) c83tl.values = true := by
  decide +kernel
theorem c83tr_closed : every (GhostNGram.checkLocal c83M c83S 1) c83tr.values = true := by
  decide +kernel
theorem c83t_closed : every (GhostNGram.checkLocal c83M c83S 1) c83t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c83tl c83tr (by decide +kernel) c83tl_closed c83tr_closed
noncomputable def c83 : VerifiedNonhalting4 := ⟨c83M,
  GhostNGram.check_neverHalts c83M c83S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c83t_closed)⟩
noncomputable def c84M : Machine 4 := unpackMachine4 20655361277
noncomputable def c84tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc30700103040cc00c00f0c3c30cc
noncomputable def c84tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30ff0fe300c03ecf04fc100c80fe
noncomputable def c84t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c84tl c84tr
noncomputable def c84S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c84t⟩
theorem c84tl_closed : every (GhostNGram.checkLocal c84M c84S 1) c84tl.values = true := by
  decide +kernel
theorem c84tr_closed : every (GhostNGram.checkLocal c84M c84S 1) c84tr.values = true := by
  decide +kernel
theorem c84t_closed : every (GhostNGram.checkLocal c84M c84S 1) c84t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c84tl c84tr (by decide +kernel) c84tl_closed c84tr_closed
noncomputable def c84 : VerifiedNonhalting4 := ⟨c84M,
  GhostNGram.check_neverHalts c84M c84S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c84t_closed)⟩
noncomputable def c85M : Machine 4 := unpackMachine4 20655361297
noncomputable def c85tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c1c0040c1c3040cc00c00f0c3c30cc
noncomputable def c85tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fcc0300fc0fe3f0403200fb0fe
noncomputable def c85t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13249) c85tl c85tr
noncomputable def c85S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c85t⟩
theorem c85tl_closed : every (GhostNGram.checkLocal c85M c85S 1) c85tl.values = true := by
  decide +kernel
theorem c85tr_closed : every (GhostNGram.checkLocal c85M c85S 1) c85tr.values = true := by
  decide +kernel
theorem c85t_closed : every (GhostNGram.checkLocal c85M c85S 1) c85t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13249) c85tl c85tr (by decide +kernel) c85tl_closed c85tr_closed
noncomputable def c85 : VerifiedNonhalting4 := ⟨c85M,
  GhostNGram.check_neverHalts c85M c85S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c85t_closed)⟩
noncomputable def c86M : Machine 4 := unpackMachine4 20655361377
noncomputable def c86tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcf0700323000400c100f04c0cc033300cf0000c0c0f000330cccc
noncomputable def c86tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x333fcccfc30030c0ff303f303f80cfe0ccc8003e003f8ccfe
noncomputable def c86t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 818) c86tl c86tr
noncomputable def c86S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 3 3 2 0x3300), c86t⟩
theorem c86tl_closed : every (GhostNGram.checkLocal c86M c86S 2) c86tl.values = true := by
  decide +kernel
theorem c86tr_closed : every (GhostNGram.checkLocal c86M c86S 2) c86tr.values = true := by
  decide +kernel
theorem c86t_closed : every (GhostNGram.checkLocal c86M c86S 2) c86t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 818) c86tl c86tr (by decide +kernel) c86tl_closed c86tr_closed
noncomputable def c86 : VerifiedNonhalting4 := ⟨c86M,
  GhostNGram.check_neverHalts c86M c86S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c86t_closed)⟩
noncomputable def c87M : Machine 4 := unpackMachine4 20655361397
noncomputable def c87tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf040c1c3043c103330cc00c00f0c3c3001
noncomputable def c87tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3f0c0f3033c0f0fe00c803e03f8c03
noncomputable def c87t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c87tl c87tr
noncomputable def c87S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c87t⟩
theorem c87tl_closed : every (GhostNGram.checkLocal c87M c87S 1) c87tl.values = true := by
  decide +kernel
theorem c87tr_closed : every (GhostNGram.checkLocal c87M c87S 1) c87tr.values = true := by
  decide +kernel
theorem c87t_closed : every (GhostNGram.checkLocal c87M c87S 1) c87t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c87tl c87tr (by decide +kernel) c87tl_closed c87tr_closed
noncomputable def c87 : VerifiedNonhalting4 := ⟨c87M,
  GhostNGram.check_neverHalts c87M c87S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c87t_closed)⟩
noncomputable def c88M : Machine 4 := unpackMachine4 20655361477
noncomputable def c88tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf040c1c3043c103f30fc00c00f0c3c3001
noncomputable def c88tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3fc3f8c03f00cc3eff0403200f80fe
noncomputable def c88t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c88tl c88tr
noncomputable def c88S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c88t⟩
theorem c88tl_closed : every (GhostNGram.checkLocal c88M c88S 1) c88tl.values = true := by
  decide +kernel
theorem c88tr_closed : every (GhostNGram.checkLocal c88M c88S 1) c88tr.values = true := by
  decide +kernel
theorem c88t_closed : every (GhostNGram.checkLocal c88M c88S 1) c88t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c88tl c88tr (by decide +kernel) c88tl_closed c88tr_closed
noncomputable def c88 : VerifiedNonhalting4 := ⟨c88M,
  GhostNGram.check_neverHalts c88M c88S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c88t_closed)⟩
noncomputable def c89M : Machine 4 := unpackMachine4 20655361497
noncomputable def c89tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc30700103040fc00c00f0c3c30fc
noncomputable def c89tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30ff0fe300c03ecf04fc100c80fe
noncomputable def c89t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c89tl c89tr
noncomputable def c89S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c89t⟩
theorem c89tl_closed : every (GhostNGram.checkLocal c89M c89S 1) c89tl.values = true := by
  decide +kernel
theorem c89tr_closed : every (GhostNGram.checkLocal c89M c89S 1) c89tr.values = true := by
  decide +kernel
theorem c89t_closed : every (GhostNGram.checkLocal c89M c89S 1) c89t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c89tl c89tr (by decide +kernel) c89tl_closed c89tr_closed
noncomputable def c89 : VerifiedNonhalting4 := ⟨c89M,
  GhostNGram.check_neverHalts c89M c89S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c89t_closed)⟩
noncomputable def c90M : Machine 4 := unpackMachine4 20655361557
noncomputable def c90tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc30700103040fc00c00f0c3c30fc
noncomputable def c90tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30ff0fe300c03ecf04fc100c80fe
noncomputable def c90t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c90tl c90tr
noncomputable def c90S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c90t⟩
theorem c90tl_closed : every (GhostNGram.checkLocal c90M c90S 1) c90tl.values = true := by
  decide +kernel
theorem c90tr_closed : every (GhostNGram.checkLocal c90M c90S 1) c90tr.values = true := by
  decide +kernel
theorem c90t_closed : every (GhostNGram.checkLocal c90M c90S 1) c90t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c90tl c90tr (by decide +kernel) c90tl_closed c90tr_closed
noncomputable def c90 : VerifiedNonhalting4 := ⟨c90M,
  GhostNGram.check_neverHalts c90M c90S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c90t_closed)⟩
noncomputable def c91M : Machine 4 := unpackMachine4 20655361577
noncomputable def c91tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xfc1c00c8c0010030433c1303f003fc000c0c0f003fc00ffc
noncomputable def c91tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xffff303f0c3fc33ff00ff80ffe03fc8003e303f83003
noncomputable def c91t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13298) c91tl c91tr
noncomputable def c91S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c91t⟩
theorem c91tl_closed : every (GhostNGram.checkLocal c91M c91S 2) c91tl.values = true := by
  decide +kernel
theorem c91tr_closed : every (GhostNGram.checkLocal c91M c91S 2) c91tr.values = true := by
  decide +kernel
theorem c91t_closed : every (GhostNGram.checkLocal c91M c91S 2) c91t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13298) c91tl c91tr (by decide +kernel) c91tl_closed c91tr_closed
noncomputable def c91 : VerifiedNonhalting4 := ⟨c91M,
  GhostNGram.check_neverHalts c91M c91S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c91t_closed)⟩
noncomputable def c92M : Machine 4 := unpackMachine4 21935409217
noncomputable def c92tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0070f00fc33f0ccc0f3000c0c300cc00f0
noncomputable def c92tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc33700dcc340cd0f073c103070c13304fc1
noncomputable def c92tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13057) c92tll c92tlr
noncomputable def c92trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fb03e0cfb33e03c83f2cf340320cc803e
noncomputable def c92trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ffcc3f3cfccff3c0ccc30ffb3fe300cfc3
noncomputable def c92tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12542) c92trl c92trr
noncomputable def c92t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c92tl c92tr
noncomputable def c92S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c92t⟩
theorem c92tll_closed : every (GhostNGram.checkLocal c92M c92S 1) c92tll.values = true := by
  decide +kernel
theorem c92tlr_closed : every (GhostNGram.checkLocal c92M c92S 1) c92tlr.values = true := by
  decide +kernel
theorem c92tl_closed : every (GhostNGram.checkLocal c92M c92S 1) c92tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13057) c92tll c92tlr (by decide +kernel) c92tll_closed c92tlr_closed
theorem c92trl_closed : every (GhostNGram.checkLocal c92M c92S 1) c92trl.values = true := by
  decide +kernel
theorem c92trr_closed : every (GhostNGram.checkLocal c92M c92S 1) c92trr.values = true := by
  decide +kernel
theorem c92tr_closed : every (GhostNGram.checkLocal c92M c92S 1) c92tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12542) c92trl c92trr (by decide +kernel) c92trl_closed c92trr_closed
theorem c92t_closed : every (GhostNGram.checkLocal c92M c92S 1) c92t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c92tl c92tr (by decide +kernel) c92tl_closed c92tr_closed
noncomputable def c92 : VerifiedNonhalting4 := ⟨c92M,
  GhostNGram.check_neverHalts c92M c92S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c92t_closed)⟩
noncomputable def c93M : Machine 4 := unpackMachine4 21935465217
noncomputable def c93tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff043c1cf04fc1c0040c100c00f0c3c30c1
noncomputable def c93tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3fc3f8c03f00cc3ec3f403200f80fe
noncomputable def c93t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c93tl c93tr
noncomputable def c93S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c93t⟩
theorem c93tl_closed : every (GhostNGram.checkLocal c93M c93S 1) c93tl.values = true := by
  decide +kernel
theorem c93tr_closed : every (GhostNGram.checkLocal c93M c93S 1) c93tr.values = true := by
  decide +kernel
theorem c93t_closed : every (GhostNGram.checkLocal c93M c93S 1) c93t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c93tl c93tr (by decide +kernel) c93tl_closed c93tr_closed
noncomputable def c93 : VerifiedNonhalting4 := ⟨c93M,
  GhostNGram.check_neverHalts c93M c93S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c93t_closed)⟩
noncomputable def c94M : Machine 4 := unpackMachine4 21935489217
noncomputable def c94tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfc103f43c103070c1cf073f03fc30f000c00f00fc3001
noncomputable def c94tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33fcfffcff8c0330fc0fec3f80320ff73fd00f83fe
noncomputable def c94t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c94tl c94tr
noncomputable def c94S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c94t⟩
theorem c94tl_closed : every (GhostNGram.checkLocal c94M c94S 1) c94tl.values = true := by
  decide +kernel
theorem c94tr_closed : every (GhostNGram.checkLocal c94M c94S 1) c94tr.values = true := by
  decide +kernel
theorem c94t_closed : every (GhostNGram.checkLocal c94M c94S 1) c94t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c94tl c94tr (by decide +kernel) c94tl_closed c94tr_closed
noncomputable def c94 : VerifiedNonhalting4 := ⟨c94M,
  GhostNGram.check_neverHalts c94M c94S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c94t_closed)⟩
noncomputable def c95M : Machine 4 := unpackMachine4 23215361217
noncomputable def c95t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc3fc3f8c0300f8fc100c80fe0f040c1c3070f000c00f0c0073c1
noncomputable def c95S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c95t⟩
theorem c95t_closed : every (GhostNGram.checkLocal c95M c95S 1) c95t.values = true := by
  decide +kernel
noncomputable def c95 : VerifiedNonhalting4 := ⟨c95M,
  GhostNGram.check_neverHalts c95M c95S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c95t_closed)⟩
noncomputable def c96M : Machine 4 := unpackMachine4 24495409217
noncomputable def c96tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc040c10fc33f0c004f3003c033000c0c30ccc30f0
noncomputable def c96tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33cd00c80cdc3343cd3f0700d33043c1cf0730d
noncomputable def c96tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12481) c96tll c96tlr
noncomputable def c96trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x300cf03c3f83fecff833eccf803e03c83f2c0f80fe
noncomputable def c96trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33ff3fff0ff33fc3ff30fcf3f0f0f3c33f0c0ff
noncomputable def c96tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3267) c96trl c96trr
noncomputable def c96t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c96tl c96tr
noncomputable def c96S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c96t⟩
theorem c96tll_closed : every (GhostNGram.checkLocal c96M c96S 1) c96tll.values = true := by
  decide +kernel
theorem c96tlr_closed : every (GhostNGram.checkLocal c96M c96S 1) c96tlr.values = true := by
  decide +kernel
theorem c96tl_closed : every (GhostNGram.checkLocal c96M c96S 1) c96tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12481) c96tll c96tlr (by decide +kernel) c96tll_closed c96tlr_closed
theorem c96trl_closed : every (GhostNGram.checkLocal c96M c96S 1) c96trl.values = true := by
  decide +kernel
theorem c96trr_closed : every (GhostNGram.checkLocal c96M c96S 1) c96trr.values = true := by
  decide +kernel
theorem c96tr_closed : every (GhostNGram.checkLocal c96M c96S 1) c96tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3267) c96trl c96trr (by decide +kernel) c96trl_closed c96trr_closed
theorem c96t_closed : every (GhostNGram.checkLocal c96M c96S 1) c96t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c96tl c96tr (by decide +kernel) c96tl_closed c96tr_closed
noncomputable def c96 : VerifiedNonhalting4 := ⟨c96M,
  GhostNGram.check_neverHalts c96M c96S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c96t_closed)⟩
noncomputable def c97M : Machine 4 := unpackMachine4 24495465217
noncomputable def c97tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30fd00cbfc1cf04fc103f40c1c3070f000c00f0c0043c1
noncomputable def c97tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ff0ff3f0ffc330ffc030f0f0fe30f80fe300f3c3
noncomputable def c97t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c97tl c97tr
noncomputable def c97S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c97t⟩
theorem c97tl_closed : every (GhostNGram.checkLocal c97M c97S 1) c97tl.values = true := by
  decide +kernel
theorem c97tr_closed : every (GhostNGram.checkLocal c97M c97S 1) c97tr.values = true := by
  decide +kernel
theorem c97t_closed : every (GhostNGram.checkLocal c97M c97S 1) c97t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c97tl c97tr (by decide +kernel) c97tl_closed c97tr_closed
noncomputable def c97 : VerifiedNonhalting4 := ⟨c97M,
  GhostNGram.check_neverHalts c97M c97S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c97t_closed)⟩
noncomputable def c98M : Machine 4 := unpackMachine4 24495489217
noncomputable def c98tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcff70fd0ff4fc10f073c103f40c13fc30010fc003003c30f0cfc30c1
noncomputable def c98tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ffc3ffcfff0ff30fc0ff33ff3c3300c3c30ff803e03fb0fecff8fc3
noncomputable def c98t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c98tl c98tr
noncomputable def c98S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c98t⟩
theorem c98tl_closed : every (GhostNGram.checkLocal c98M c98S 1) c98tl.values = true := by
  decide +kernel
theorem c98tr_closed : every (GhostNGram.checkLocal c98M c98S 1) c98tr.values = true := by
  decide +kernel
theorem c98t_closed : every (GhostNGram.checkLocal c98M c98S 1) c98t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c98tl c98tr (by decide +kernel) c98tl_closed c98tr_closed
noncomputable def c98 : VerifiedNonhalting4 := ⟨c98M,
  GhostNGram.check_neverHalts c98M c98S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c98t_closed)⟩
noncomputable def c99M : Machine 4 := unpackMachine4 1455681237
noncomputable def c99tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30c100cb3ccc0040c103330cc00c000cc0303cc
noncomputable def c99tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f3f3fe300cccf3fc803ec3c83f2cfc83fe
noncomputable def c99t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c99tl c99tr
noncomputable def c99S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c99t⟩
theorem c99tl_closed : every (GhostNGram.checkLocal c99M c99S 1) c99tl.values = true := by
  decide +kernel
theorem c99tr_closed : every (GhostNGram.checkLocal c99M c99S 1) c99tr.values = true := by
  decide +kernel
theorem c99t_closed : every (GhostNGram.checkLocal c99M c99S 1) c99t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c99tl c99tr (by decide +kernel) c99tl_closed c99tr_closed
noncomputable def c99 : VerifiedNonhalting4 := ⟨c99M,
  GhostNGram.check_neverHalts c99M c99S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c99t_closed)⟩
noncomputable def c100M : Machine 4 := unpackMachine4 1455681277
noncomputable def c100tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cb0f2c304cc100cb3ccc00700c00c3030c3300c1
noncomputable def c100tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccf3f3f3fe300cc0fc0f80fecfc8ff200f83fe
noncomputable def c100t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c100tl c100tr
noncomputable def c100S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c100t⟩
theorem c100tl_closed : every (GhostNGram.checkLocal c100M c100S 1) c100tl.values = true := by
  decide +kernel
theorem c100tr_closed : every (GhostNGram.checkLocal c100M c100S 1) c100tr.values = true := by
  decide +kernel
theorem c100t_closed : every (GhostNGram.checkLocal c100M c100S 1) c100t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c100tl c100tr (by decide +kernel) c100tl_closed c100tr_closed
noncomputable def c100 : VerifiedNonhalting4 := ⟨c100M,
  GhostNGram.check_neverHalts c100M c100S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c100t_closed)⟩
noncomputable def c101M : Machine 4 := unpackMachine4 1455681297
noncomputable def c101tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3203c80c10007001c3070cc0f3300c00c000c03333cc
noncomputable def c101tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cf3f3c0cf300c00f333c3fecff8ff20fcb3f200f8003
noncomputable def c101t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c101tl c101tr
noncomputable def c101S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c101t⟩
theorem c101tl_closed : every (GhostNGram.checkLocal c101M c101S 1) c101tl.values = true := by
  decide +kernel
theorem c101tr_closed : every (GhostNGram.checkLocal c101M c101S 1) c101tr.values = true := by
  decide +kernel
theorem c101t_closed : every (GhostNGram.checkLocal c101M c101S 1) c101t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c101tl c101tr (by decide +kernel) c101tl_closed c101tr_closed
noncomputable def c101 : VerifiedNonhalting4 := ⟨c101M,
  GhostNGram.check_neverHalts c101M c101S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c101t_closed)⟩
noncomputable def c102M : Machine 4 := unpackMachine4 1455681357
noncomputable def c102tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x32c0c8f0103070c1cf3300100c300cc330c01
noncomputable def c102tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccf3f3c3fecff8c03cfc8ff2c3c8cf20fc803e
noncomputable def c102t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c102tl c102tr
noncomputable def c102S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c102t⟩
theorem c102tl_closed : every (GhostNGram.checkLocal c102M c102S 1) c102tl.values = true := by
  decide +kernel
theorem c102tr_closed : every (GhostNGram.checkLocal c102M c102S 1) c102tr.values = true := by
  decide +kernel
theorem c102t_closed : every (GhostNGram.checkLocal c102M c102S 1) c102t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c102tl c102tr (by decide +kernel) c102tl_closed c102tr_closed
noncomputable def c102 : VerifiedNonhalting4 := ⟨c102M,
  GhostNGram.check_neverHalts c102M c102S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c102t_closed)⟩
noncomputable def c103M : Machine 4 := unpackMachine4 1455681377
noncomputable def c103tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x33f2cccc8c0f2c00c833c1ccf0433320c304c00100304c0f0000c0c0303033330c1
noncomputable def c103tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcf3f33cf0cc3f3003cc03f330f33ff8ccfe03ff8c0fe000f8c03e033f83003
noncomputable def c103t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209906) c103tl c103tr
noncomputable def c103S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0x3c3300), (unpackWindows 4 3 2 0xcc3300), c103t⟩
theorem c103tl_closed : every (GhostNGram.checkLocal c103M c103S 2) c103tl.values = true := by
  decide +kernel
theorem c103tr_closed : every (GhostNGram.checkLocal c103M c103S 2) c103tr.values = true := by
  decide +kernel
theorem c103t_closed : every (GhostNGram.checkLocal c103M c103S 2) c103t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209906) c103tl c103tr (by decide +kernel) c103tl_closed c103tr_closed
noncomputable def c103 : VerifiedNonhalting4 := ⟨c103M,
  GhostNGram.check_neverHalts c103M c103S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c103t_closed)⟩
noncomputable def c104M : Machine 4 := unpackMachine4 1455681397
noncomputable def c104tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf2c3cb3c1c304cc100cb3ccc00700c00c3030c3300c1
noncomputable def c104tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333cfcf300cf03303c0fe0ff803ecfc8ff2c0fb3fe
noncomputable def c104t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c104tl c104tr
noncomputable def c104S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c104t⟩
theorem c104tl_closed : every (GhostNGram.checkLocal c104M c104S 1) c104tl.values = true := by
  decide +kernel
theorem c104tr_closed : every (GhostNGram.checkLocal c104M c104S 1) c104tr.values = true := by
  decide +kernel
theorem c104t_closed : every (GhostNGram.checkLocal c104M c104S 1) c104t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c104tl c104tr (by decide +kernel) c104tl_closed c104tr_closed
noncomputable def c104 : VerifiedNonhalting4 := ⟨c104M,
  GhostNGram.check_neverHalts c104M c104S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c104t_closed)⟩
noncomputable def c105M : Machine 4 := unpackMachine4 1455681477
noncomputable def c105tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcc1c0040c1c3070fc00c3030c0f33fc
noncomputable def c105tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcb3f23fcb0f200c8c3203c83f2
noncomputable def c105tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15553) c105tll c105tlr
noncomputable def c105trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ff83fecffb0fec0f8c3e03f8cfe
noncomputable def c105trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3fccf3f3fc0f300fc03303cccf
noncomputable def c105tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16382) c105trl c105trr
noncomputable def c105t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c105tl c105tr
noncomputable def c105S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c105t⟩
theorem c105tll_closed : every (GhostNGram.checkLocal c105M c105S 1) c105tll.values = true := by
  decide +kernel
theorem c105tlr_closed : every (GhostNGram.checkLocal c105M c105S 1) c105tlr.values = true := by
  decide +kernel
theorem c105tl_closed : every (GhostNGram.checkLocal c105M c105S 1) c105tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15553) c105tll c105tlr (by decide +kernel) c105tll_closed c105tlr_closed
theorem c105trl_closed : every (GhostNGram.checkLocal c105M c105S 1) c105trl.values = true := by
  decide +kernel
theorem c105trr_closed : every (GhostNGram.checkLocal c105M c105S 1) c105trr.values = true := by
  decide +kernel
theorem c105tr_closed : every (GhostNGram.checkLocal c105M c105S 1) c105tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16382) c105trl c105trr (by decide +kernel) c105trl_closed c105trr_closed
theorem c105t_closed : every (GhostNGram.checkLocal c105M c105S 1) c105t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c105tl c105tr (by decide +kernel) c105tl_closed c105tr_closed
noncomputable def c105 : VerifiedNonhalting4 := ⟨c105M,
  GhostNGram.check_neverHalts c105M c105S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c105t_closed)⟩
noncomputable def c106M : Machine 4 := unpackMachine4 1455681497
noncomputable def c106tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3203c80c1c304cc1c3f33fc00c3030c0f3001
noncomputable def c106tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccf3f3f3fe300cc0f00fb03e0fcb3f23fc83fe
noncomputable def c106t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c106tl c106tr
noncomputable def c106S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c106t⟩
theorem c106tl_closed : every (GhostNGram.checkLocal c106M c106S 1) c106tl.values = true := by
  decide +kernel
theorem c106tr_closed : every (GhostNGram.checkLocal c106M c106S 1) c106tr.values = true := by
  decide +kernel
theorem c106t_closed : every (GhostNGram.checkLocal c106M c106S 1) c106t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c106tl c106tr (by decide +kernel) c106tl_closed c106tr_closed
noncomputable def c106 : VerifiedNonhalting4 := ⟨c106M,
  GhostNGram.check_neverHalts c106M c106S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c106t_closed)⟩
noncomputable def c107M : Machine 4 := unpackMachine4 1455681557
noncomputable def c107tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc80f2c304cc13f073fcc00703c00c3030c3f00c1
noncomputable def c107tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333cfcfcff8c03303f03ec3f8ff20fcb3f200f83fe
noncomputable def c107t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c107tl c107tr
noncomputable def c107S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c107t⟩
theorem c107tl_closed : every (GhostNGram.checkLocal c107M c107S 1) c107tl.values = true := by
  decide +kernel
theorem c107tr_closed : every (GhostNGram.checkLocal c107M c107S 1) c107tr.values = true := by
  decide +kernel
theorem c107t_closed : every (GhostNGram.checkLocal c107M c107S 1) c107t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c107tl c107tr (by decide +kernel) c107tl_closed c107tr_closed
noncomputable def c107 : VerifiedNonhalting4 := ⟨c107M,
  GhostNGram.check_neverHalts c107M c107S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c107t_closed)⟩
noncomputable def c108M : Machine 4 := unpackMachine4 1455681577
noncomputable def c108tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3cb0c100c80f2cff300100c303cc3f00c1
noncomputable def c108tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcfcff8c03333c03e0fcb3f23fc83fe
noncomputable def c108t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c108tl c108tr
noncomputable def c108S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c108t⟩
theorem c108tl_closed : every (GhostNGram.checkLocal c108M c108S 1) c108tl.values = true := by
  decide +kernel
theorem c108tr_closed : every (GhostNGram.checkLocal c108M c108S 1) c108tr.values = true := by
  decide +kernel
theorem c108t_closed : every (GhostNGram.checkLocal c108M c108S 1) c108t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c108tl c108tr (by decide +kernel) c108tl_closed c108tr_closed
noncomputable def c108 : VerifiedNonhalting4 := ⟨c108M,
  GhostNGram.check_neverHalts c108M c108S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c108t_closed)⟩
noncomputable def c109M : Machine 4 := unpackMachine4 2735729217
noncomputable def c109tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30c1c007301030733000c0c300cc0f30
noncomputable def c109tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf2cf340320cc80cdcf0700dcc370cd
noncomputable def c109tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3265) c109tll c109tlr
noncomputable def c109trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fe0cfb33e03f803e0fcb3f23fcb03e
noncomputable def c109trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f3cf0f333cfc3300cf03330cc0f
noncomputable def c109tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13310) c109trl c109trr
noncomputable def c109t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c109tl c109tr
noncomputable def c109S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c109t⟩
theorem c109tll_closed : every (GhostNGram.checkLocal c109M c109S 1) c109tll.values = true := by
  decide +kernel
theorem c109tlr_closed : every (GhostNGram.checkLocal c109M c109S 1) c109tlr.values = true := by
  decide +kernel
theorem c109tl_closed : every (GhostNGram.checkLocal c109M c109S 1) c109tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3265) c109tll c109tlr (by decide +kernel) c109tll_closed c109tlr_closed
theorem c109trl_closed : every (GhostNGram.checkLocal c109M c109S 1) c109trl.values = true := by
  decide +kernel
theorem c109trr_closed : every (GhostNGram.checkLocal c109M c109S 1) c109trr.values = true := by
  decide +kernel
theorem c109tr_closed : every (GhostNGram.checkLocal c109M c109S 1) c109tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13310) c109trl c109trr (by decide +kernel) c109trl_closed c109trr_closed
theorem c109t_closed : every (GhostNGram.checkLocal c109M c109S 1) c109t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c109tl c109tr (by decide +kernel) c109tl_closed c109tr_closed
noncomputable def c109 : VerifiedNonhalting4 := ⟨c109M,
  GhostNGram.check_neverHalts c109M c109S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c109t_closed)⟩
noncomputable def c110M : Machine 4 := unpackMachine4 2735809217
noncomputable def c110tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33fdc3f43fd3f043c1cf0703d0304ff0c0043f000c0cf0cfc30c1
noncomputable def c110tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333cfcf300c3fecff8c0f03f8ff200f83f203cb0f2cfcb0fe
noncomputable def c110t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c110tl c110tr
noncomputable def c110S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c110t⟩
theorem c110tl_closed : every (GhostNGram.checkLocal c110M c110S 1) c110tl.values = true := by
  decide +kernel
theorem c110tr_closed : every (GhostNGram.checkLocal c110M c110S 1) c110tr.values = true := by
  decide +kernel
theorem c110t_closed : every (GhostNGram.checkLocal c110M c110S 1) c110t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c110tl c110tr (by decide +kernel) c110tl_closed c110tr_closed
noncomputable def c110 : VerifiedNonhalting4 := ⟨c110M,
  GhostNGram.check_neverHalts c110M c110S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c110t_closed)⟩
noncomputable def c111M : Machine 4 := unpackMachine4 4015681217
noncomputable def c111tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc80f2c3c8cf2c30403200c30010307032
noncomputable def c111tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f3cc03303cccfc3f83fe3fc803ec0fb3fe
noncomputable def c111t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c111tl c111tr
noncomputable def c111S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c111t⟩
theorem c111tl_closed : every (GhostNGram.checkLocal c111M c111S 1) c111tl.values = true := by
  decide +kernel
theorem c111tr_closed : every (GhostNGram.checkLocal c111M c111S 1) c111tr.values = true := by
  decide +kernel
theorem c111t_closed : every (GhostNGram.checkLocal c111M c111S 1) c111t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c111tl c111tr (by decide +kernel) c111tl_closed c111tr_closed
noncomputable def c111 : VerifiedNonhalting4 := ⟨c111M,
  GhostNGram.check_neverHalts c111M c111S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c111t_closed)⟩
noncomputable def c112M : Machine 4 := unpackMachine4 5295681217
noncomputable def c112tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fc803ec3c83f2cfcb0c100cb00100c000103040f2
noncomputable def c112tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33cf3f3f0cf333c3cf003f00fcff8003300c0cf
noncomputable def c112t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1022) c112tl c112tr
noncomputable def c112S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c112t⟩
theorem c112tl_closed : every (GhostNGram.checkLocal c112M c112S 1) c112tl.values = true := by
  decide +kernel
theorem c112tr_closed : every (GhostNGram.checkLocal c112M c112S 1) c112tr.values = true := by
  decide +kernel
theorem c112t_closed : every (GhostNGram.checkLocal c112M c112S 1) c112t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1022) c112tl c112tr (by decide +kernel) c112tl_closed c112tr_closed
noncomputable def c112 : VerifiedNonhalting4 := ⟨c112M,
  GhostNGram.check_neverHalts c112M c112S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c112t_closed)⟩
noncomputable def c113M : Machine 4 := unpackMachine4 7855681237
noncomputable def c113tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33c100cb0c1c0040c10f0700c0c303f000c00f0003330c
noncomputable def c113tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333cfcfcff8c03303c03e03fb3f2c3c83f23fc83fe
noncomputable def c113t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c113tl c113tr
noncomputable def c113S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c113t⟩
theorem c113tl_closed : every (GhostNGram.checkLocal c113M c113S 1) c113tl.values = true := by
  decide +kernel
theorem c113tr_closed : every (GhostNGram.checkLocal c113M c113S 1) c113tr.values = true := by
  decide +kernel
theorem c113t_closed : every (GhostNGram.checkLocal c113M c113S 1) c113t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c113tl c113tr (by decide +kernel) c113tl_closed c113tr_closed
noncomputable def c113 : VerifiedNonhalting4 := ⟨c113M,
  GhostNGram.check_neverHalts c113M c113S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c113t_closed)⟩
noncomputable def c114M : Machine 4 := unpackMachine4 7855681257
noncomputable def c114tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc80f203070c10f0730c000700c00c000c0c33001
noncomputable def c114tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccf3f3f3fe300cc0f00f80fe0fcb3f23fc83fe
noncomputable def c114t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c114tl c114tr
noncomputable def c114S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c114t⟩
theorem c114tl_closed : every (GhostNGram.checkLocal c114M c114S 1) c114tl.values = true := by
  decide +kernel
theorem c114tr_closed : every (GhostNGram.checkLocal c114M c114S 1) c114tr.values = true := by
  decide +kernel
theorem c114t_closed : every (GhostNGram.checkLocal c114M c114S 1) c114t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c114tl c114tr (by decide +kernel) c114tl_closed c114tr_closed
noncomputable def c114 : VerifiedNonhalting4 := ⟨c114M,
  GhostNGram.check_neverHalts c114M c114S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c114t_closed)⟩
noncomputable def c115M : Machine 4 := unpackMachine4 7855681357
noncomputable def c115tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x303cb003203cc80c01000c00f0c3000400c1
noncomputable def c115tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xff3c30030cf3c003e00fc833f203fc80ffe
noncomputable def c115t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3314) c115tl c115tr
noncomputable def c115S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0x3300), c115t⟩
theorem c115tl_closed : every (GhostNGram.checkLocal c115M c115S 2) c115tl.values = true := by
  decide +kernel
theorem c115tr_closed : every (GhostNGram.checkLocal c115M c115S 2) c115tr.values = true := by
  decide +kernel
theorem c115t_closed : every (GhostNGram.checkLocal c115M c115S 2) c115t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3314) c115tl c115tr (by decide +kernel) c115tl_closed c115tr_closed
noncomputable def c115 : VerifiedNonhalting4 := ⟨c115M,
  GhostNGram.check_neverHalts c115M c115S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c115t_closed)⟩
noncomputable def c116M : Machine 4 := unpackMachine4 7855681377
noncomputable def c116t : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x12603b5d5c0021db59ae0116000100c00035d0692000800016388b40007692011603b6a8800041a73820000739ce0800034e73820000000c8040000000180000876ba1308b400002015a080000e080003a0d382
noncomputable def c116S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x35d03b5ce834076c1a769ce739c0038000), (unpackWindows 4 3 5 0x11645a00020000), c116t⟩
theorem c116t_closed : every (GhostNGram.checkLocal c116M c116S 2) c116t.values = true := by
  decide +kernel
noncomputable def c116 : VerifiedNonhalting4 := ⟨c116M,
  GhostNGram.check_neverHalts c116M c116S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c116t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part120
