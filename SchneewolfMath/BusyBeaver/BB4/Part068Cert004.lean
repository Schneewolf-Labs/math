import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part068
noncomputable def c513M : Machine 4 := unpackMachine4 22567467
noncomputable def c513tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0c433cccf0031c30003c0003000cc0303c
noncomputable def c513tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc33b0c233080ce3008f020cc73313cc40c2
noncomputable def c513t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3121) c513tl c513tr
noncomputable def c513S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c513t⟩
theorem c513tl_closed : every (GhostNGram.checkLocal c513M c513S 1) c513tl.values = true := by
  decide +kernel
theorem c513tr_closed : every (GhostNGram.checkLocal c513M c513S 1) c513tr.values = true := by
  decide +kernel
theorem c513t_closed : every (GhostNGram.checkLocal c513M c513S 1) c513t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3121) c513tl c513tr (by decide +kernel) c513tl_closed c513tr_closed
noncomputable def c513 : VerifiedNonhalting4 := ⟨c513M,
  GhostNGram.check_neverHalts c513M c513S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c513t_closed)⟩
noncomputable def c514M : Machine 4 := unpackMachine4 92967467
noncomputable def c514tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0c4c310cf333c00c70c000f33000003000030303c
noncomputable def c514tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc0cf03033b0ce0c0c0c2c308c02ccc4f313c08cc2
noncomputable def c514t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c514tl c514tr
noncomputable def c514S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c514t⟩
theorem c514tl_closed : every (GhostNGram.checkLocal c514M c514S 1) c514tl.values = true := by
  decide +kernel
theorem c514tr_closed : every (GhostNGram.checkLocal c514M c514S 1) c514tr.values = true := by
  decide +kernel
theorem c514t_closed : every (GhostNGram.checkLocal c514M c514S 1) c514t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c514tl c514tr (by decide +kernel) c514tl_closed c514tr_closed
noncomputable def c514 : VerifiedNonhalting4 := ⟨c514M,
  GhostNGram.check_neverHalts c514M c514S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c514t_closed)⟩
noncomputable def c515M : Machine 4 := unpackMachine4 5276967467
noncomputable def c515t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf000c30330380c20f080ce03c403130c403c000300003f0c02
noncomputable def c515S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c515t⟩
theorem c515t_closed : every (GhostNGram.checkLocal c515M c515S 1) c515t.values = true := by
  decide +kernel
noncomputable def c515 : VerifiedNonhalting4 := ⟨c515M,
  GhostNGram.check_neverHalts c515M c515S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c515t_closed)⟩
noncomputable def c516M : Machine 4 := unpackMachine4 7836967467
noncomputable def c516t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc0c00f30380c20f080ce03c403130c403c000300003f0c02
noncomputable def c516S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c516t⟩
theorem c516t_closed : every (GhostNGram.checkLocal c516M c516S 1) c516t.values = true := by
  decide +kernel
noncomputable def c516 : VerifiedNonhalting4 := ⟨c516M,
  GhostNGram.check_neverHalts c516M c516S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c516t_closed)⟩
noncomputable def c517M : Machine 4 := unpackMachine4 9116967467
noncomputable def c517t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc0c00f30380c20f080ce03c403130c403c000300003f0c02
noncomputable def c517S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c517t⟩
theorem c517t_closed : every (GhostNGram.checkLocal c517M c517S 1) c517t.values = true := by
  decide +kernel
noncomputable def c517 : VerifiedNonhalting4 := ⟨c517M,
  GhostNGram.check_neverHalts c517M c517S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c517t_closed)⟩
noncomputable def c518M : Machine 4 := unpackMachine4 18076967467
noncomputable def c518tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc0203080f1c0c4c31c3c40fcc3f003c0003000c0f0031
noncomputable def c518tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3fc0ff303300c3033c0cc0e033b3c233083c23f0b0ce
noncomputable def c518t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12482) c518tl c518tr
noncomputable def c518S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c518t⟩
theorem c518tl_closed : every (GhostNGram.checkLocal c518M c518S 1) c518tl.values = true := by
  decide +kernel
theorem c518tr_closed : every (GhostNGram.checkLocal c518M c518S 1) c518tr.values = true := by
  decide +kernel
theorem c518t_closed : every (GhostNGram.checkLocal c518M c518S 1) c518t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12482) c518tl c518tr (by decide +kernel) c518tl_closed c518tr_closed
noncomputable def c518 : VerifiedNonhalting4 := ⟨c518M,
  GhostNGram.check_neverHalts c518M c518S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c518t_closed)⟩
noncomputable def c519M : Machine 4 := unpackMachine4 21916967467
noncomputable def c519t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc0c03f30380c20f080ce03c403130c403c000300003f0c02
noncomputable def c519S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c519t⟩
theorem c519t_closed : every (GhostNGram.checkLocal c519M c519S 1) c519t.values = true := by
  decide +kernel
noncomputable def c519 : VerifiedNonhalting4 := ⟨c519M,
  GhostNGram.check_neverHalts c519M c519S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c519t_closed)⟩
noncomputable def c520M : Machine 4 := unpackMachine4 220967467
noncomputable def c520t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30330080c20338031000300000f0c31
noncomputable def c520S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c520t⟩
theorem c520t_closed : every (GhostNGram.checkLocal c520M c520S 1) c520t.values = true := by
  decide +kernel
noncomputable def c520 : VerifiedNonhalting4 := ⟨c520M,
  GhostNGram.check_neverHalts c520M c520S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c520t_closed)⟩
noncomputable def c521M : Machine 4 := unpackMachine4 2844967467
noncomputable def c521t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3003c0c2033830300c4c31000300000f0c02
noncomputable def c521S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c521t⟩
theorem c521t_closed : every (GhostNGram.checkLocal c521M c521S 1) c521t.values = true := by
  decide +kernel
noncomputable def c521 : VerifiedNonhalting4 := ⟨c521M,
  GhostNGram.check_neverHalts c521M c521S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c521t_closed)⟩
noncomputable def c522M : Machine 4 := unpackMachine4 7964967467
noncomputable def c522t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3003c0c2033830300c4c31000300000f0c02
noncomputable def c522S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c522t⟩
theorem c522t_closed : every (GhostNGram.checkLocal c522M c522S 1) c522t.values = true := by
  decide +kernel
noncomputable def c522 : VerifiedNonhalting4 := ⟨c522M,
  GhostNGram.check_neverHalts c522M c522S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c522t_closed)⟩
noncomputable def c523M : Machine 4 := unpackMachine4 9244967467
noncomputable def c523t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3003c0c2033830300c4c31000300000f0c02
noncomputable def c523S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c523t⟩
theorem c523t_closed : every (GhostNGram.checkLocal c523M c523S 1) c523t.values = true := by
  decide +kernel
noncomputable def c523 : VerifiedNonhalting4 := ⟨c523M,
  GhostNGram.check_neverHalts c523M c523S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c523t_closed)⟩
noncomputable def c524M : Machine 4 := unpackMachine4 15644967467
noncomputable def c524t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc300fc0c2033830300c4c31000300000f0c02
noncomputable def c524S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c524t⟩
theorem c524t_closed : every (GhostNGram.checkLocal c524M c524S 1) c524t.values = true := by
  decide +kernel
noncomputable def c524 : VerifiedNonhalting4 := ⟨c524M,
  GhostNGram.check_neverHalts c524M c524S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c524t_closed)⟩
noncomputable def c525M : Machine 4 := unpackMachine4 20764967467
noncomputable def c525tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcc7331c0c733c00c4c31c0f30c000f33000003000030033c
noncomputable def c525tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfc33f030f3033c0f0c3c338cc203380c23008f02c308303
noncomputable def c525t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3889) c525tl c525tr
noncomputable def c525S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c525t⟩
theorem c525tl_closed : every (GhostNGram.checkLocal c525M c525S 1) c525tl.values = true := by
  decide +kernel
theorem c525tr_closed : every (GhostNGram.checkLocal c525M c525S 1) c525tr.values = true := by
  decide +kernel
theorem c525t_closed : every (GhostNGram.checkLocal c525M c525S 1) c525t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3889) c525tl c525tr (by decide +kernel) c525tl_closed c525tr_closed
noncomputable def c525 : VerifiedNonhalting4 := ⟨c525M,
  GhostNGram.check_neverHalts c525M c525S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c525t_closed)⟩
noncomputable def c526M : Machine 4 := unpackMachine4 22044967467
noncomputable def c526t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f0c0c0c330380c20f080ce03c403130c403c000300003f0c02
noncomputable def c526S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c526t⟩
theorem c526t_closed : every (GhostNGram.checkLocal c526M c526S 1) c526t.values = true := by
  decide +kernel
noncomputable def c526 : VerifiedNonhalting4 := ⟨c526M,
  GhostNGram.check_neverHalts c526M c526S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c526t_closed)⟩
noncomputable def c527M : Machine 4 := unpackMachine4 412967467
noncomputable def c527tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc4ccc0000f00c3c33000c30000000c00003000c0c0
noncomputable def c527tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3030030800ce033383c020f0c433310c0083302
noncomputable def c527t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12337) c527tl c527tr
noncomputable def c527S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 2 3 2 0xc0), c527t⟩
theorem c527tl_closed : every (GhostNGram.checkLocal c527M c527S 2) c527tl.values = true := by
  decide +kernel
theorem c527tr_closed : every (GhostNGram.checkLocal c527M c527S 2) c527tr.values = true := by
  decide +kernel
theorem c527t_closed : every (GhostNGram.checkLocal c527M c527S 2) c527t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12337) c527tl c527tr (by decide +kernel) c527tl_closed c527tr_closed
noncomputable def c527 : VerifiedNonhalting4 := ⟨c527M,
  GhostNGram.check_neverHalts c527M c527S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c527t_closed)⟩
noncomputable def c528M : Machine 4 := unpackMachine4 476967467
noncomputable def c528tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc0c4003c030f0003130c00c0c000000c00033000ccc0
noncomputable def c528tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3030030800ce033383c020f0c433310c0083302
noncomputable def c528t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3121) c528tl c528tr
noncomputable def c528S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 2 3 2 0xc0), c528t⟩
theorem c528tl_closed : every (GhostNGram.checkLocal c528M c528S 2) c528tl.values = true := by
  decide +kernel
theorem c528tr_closed : every (GhostNGram.checkLocal c528M c528S 2) c528tr.values = true := by
  decide +kernel
theorem c528t_closed : every (GhostNGram.checkLocal c528M c528S 2) c528t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3121) c528tl c528tr (by decide +kernel) c528tl_closed c528tr_closed
noncomputable def c528 : VerifiedNonhalting4 := ⟨c528M,
  GhostNGram.check_neverHalts c528M c528S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c528t_closed)⟩
noncomputable def c529M : Machine 4 := unpackMachine4 540967467
noncomputable def c529tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30023cc4002c0c733c00c4c31c0f30c000f03000003000cc0033c
noncomputable def c529tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcc0cf03300c003c00c303033800ec03b0c23c080c2330b0ce
noncomputable def c529t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c529tl c529tr
noncomputable def c529S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c529t⟩
theorem c529tl_closed : every (GhostNGram.checkLocal c529M c529S 1) c529tl.values = true := by
  decide +kernel
theorem c529tr_closed : every (GhostNGram.checkLocal c529M c529S 1) c529tr.values = true := by
  decide +kernel
theorem c529t_closed : every (GhostNGram.checkLocal c529M c529S 1) c529t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c529tl c529tr (by decide +kernel) c529tl_closed c529tr_closed
noncomputable def c529 : VerifiedNonhalting4 := ⟨c529M,
  GhostNGram.check_neverHalts c529M c529S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c529t_closed)⟩
noncomputable def c530M : Machine 4 := unpackMachine4 604967467
noncomputable def c530tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc0c4003c030f0003130c00c0c000000c00033000ccc0
noncomputable def c530tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc0c0cce0000c0c030cc0800c20ccc430020f00800ce
noncomputable def c530t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15409) c530tl c530tr
noncomputable def c530S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 2 3 2 0xc0), c530t⟩
theorem c530tl_closed : every (GhostNGram.checkLocal c530M c530S 2) c530tl.values = true := by
  decide +kernel
theorem c530tr_closed : every (GhostNGram.checkLocal c530M c530S 2) c530tr.values = true := by
  decide +kernel
theorem c530t_closed : every (GhostNGram.checkLocal c530M c530S 2) c530t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15409) c530tl c530tr (by decide +kernel) c530tl_closed c530tr_closed
noncomputable def c530 : VerifiedNonhalting4 := ⟨c530M,
  GhostNGram.check_neverHalts c530M c530S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c530t_closed)⟩
noncomputable def c531M : Machine 4 := unpackMachine4 732975467
noncomputable def c531tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x331c0c4c31ccf303c0cf0031f3030c033033000003000030003c
noncomputable def c531tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xccccf33c338cc203383330308c023c0b30d3cc430d3c370c2
noncomputable def c531t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13105) c531tl c531tr
noncomputable def c531S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c531t⟩
theorem c531tl_closed : every (GhostNGram.checkLocal c531M c531S 1) c531tl.values = true := by
  decide +kernel
theorem c531tr_closed : every (GhostNGram.checkLocal c531M c531S 1) c531tr.values = true := by
  decide +kernel
theorem c531t_closed : every (GhostNGram.checkLocal c531M c531S 1) c531t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13105) c531tl c531tr (by decide +kernel) c531tl_closed c531tr_closed
noncomputable def c531 : VerifiedNonhalting4 := ⟨c531M,
  GhostNGram.check_neverHalts c531M c531S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c531t_closed)⟩
noncomputable def c532M : Machine 4 := unpackMachine4 732991467
noncomputable def c532t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xce0ccc30d30080c200f003100030003300c31
noncomputable def c532S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c532t⟩
theorem c532t_closed : every (GhostNGram.checkLocal c532M c532S 1) c532t.values = true := by
  decide +kernel
noncomputable def c532 : VerifiedNonhalting4 := ⟨c532M,
  GhostNGram.check_neverHalts c532M c532S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c532t_closed)⟩
noncomputable def c533M : Machine 4 := unpackMachine4 733015467
noncomputable def c533tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf31c0c4c31ccf303c0cf0031f3030c03300c000003000cc0003c
noncomputable def c533tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xccccf33c338cc203383330308c023c0b30dc03430d3c370c2
noncomputable def c533t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13) c533tl c533tr
noncomputable def c533S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c533t⟩
theorem c533tl_closed : every (GhostNGram.checkLocal c533M c533S 1) c533tl.values = true := by
  decide +kernel
theorem c533tr_closed : every (GhostNGram.checkLocal c533M c533S 1) c533tr.values = true := by
  decide +kernel
theorem c533t_closed : every (GhostNGram.checkLocal c533M c533S 1) c533t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13) c533tl c533tr (by decide +kernel) c533tl_closed c533tr_closed
noncomputable def c533 : VerifiedNonhalting4 := ⟨c533M,
  GhostNGram.check_neverHalts c533M c533S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c533t_closed)⟩
noncomputable def c534M : Machine 4 := unpackMachine4 733023467
noncomputable def c534tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30c4f3100c433cccf303100f0cc0f3033000003000c30303c
noncomputable def c534tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xccccf33c338cc203383330308c023c0b30dc03430d3c370c2
noncomputable def c534t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13) c534tl c534tr
noncomputable def c534S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c534t⟩
theorem c534tl_closed : every (GhostNGram.checkLocal c534M c534S 1) c534tl.values = true := by
  decide +kernel
theorem c534tr_closed : every (GhostNGram.checkLocal c534M c534S 1) c534tr.values = true := by
  decide +kernel
theorem c534t_closed : every (GhostNGram.checkLocal c534M c534S 1) c534t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13) c534tl c534tr (by decide +kernel) c534tl_closed c534tr_closed
noncomputable def c534 : VerifiedNonhalting4 := ⟨c534M,
  GhostNGram.check_neverHalts c534M c534S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c534t_closed)⟩
noncomputable def c535M : Machine 4 := unpackMachine4 733031467
noncomputable def c535tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3300f00fc030c0f00030000030003003300
noncomputable def c535tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc034c313cc400dccf003100f303c0cf3031
noncomputable def c535tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15552) c535tll c535tlr
noncomputable def c535trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3308f02030b0c2000b0020c3730d3c34c02
noncomputable def c535trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3330cc333cccc033c0380cec33b033
noncomputable def c535tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 14) c535trl c535trr
noncomputable def c535t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c535tl c535tr
noncomputable def c535S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c535t⟩
theorem c535tll_closed : every (GhostNGram.checkLocal c535M c535S 1) c535tll.values = true := by
  decide +kernel
theorem c535tlr_closed : every (GhostNGram.checkLocal c535M c535S 1) c535tlr.values = true := by
  decide +kernel
theorem c535tl_closed : every (GhostNGram.checkLocal c535M c535S 1) c535tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15552) c535tll c535tlr (by decide +kernel) c535tll_closed c535tlr_closed
theorem c535trl_closed : every (GhostNGram.checkLocal c535M c535S 1) c535trl.values = true := by
  decide +kernel
theorem c535trr_closed : every (GhostNGram.checkLocal c535M c535S 1) c535trr.values = true := by
  decide +kernel
theorem c535tr_closed : every (GhostNGram.checkLocal c535M c535S 1) c535tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 14) c535trl c535trr (by decide +kernel) c535trl_closed c535trr_closed
theorem c535t_closed : every (GhostNGram.checkLocal c535M c535S 1) c535t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c535tl c535tr (by decide +kernel) c535tl_closed c535tr_closed
noncomputable def c535 : VerifiedNonhalting4 := ⟨c535M,
  GhostNGram.check_neverHalts c535M c535S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c535t_closed)⟩
noncomputable def c536M : Machine 4 := unpackMachine4 733039467
noncomputable def c536tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x30f000310f30030c033300003c0cc003c0030c00300000000c00033000c0c0
noncomputable def c536tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x30cc03330333800c20033800330f008030d0c008000d0f0c43331030343302
noncomputable def c536t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12337) c536tl c536tr
noncomputable def c536S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 2 3 2 0xc0), c536t⟩
theorem c536tl_closed : every (GhostNGram.checkLocal c536M c536S 2) c536tl.values = true := by
  decide +kernel
theorem c536tr_closed : every (GhostNGram.checkLocal c536M c536S 2) c536tr.values = true := by
  decide +kernel
theorem c536t_closed : every (GhostNGram.checkLocal c536M c536S 2) c536t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12337) c536tl c536tr (by decide +kernel) c536tl_closed c536tr_closed
noncomputable def c536 : VerifiedNonhalting4 := ⟨c536M,
  GhostNGram.check_neverHalts c536M c536S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c536t_closed)⟩
noncomputable def c537M : Machine 4 := unpackMachine4 733055467
noncomputable def c537t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xce0ccc33d30080c200f003100030003300c31
noncomputable def c537S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c537t⟩
theorem c537t_closed : every (GhostNGram.checkLocal c537M c537S 1) c537t.values = true := by
  decide +kernel
noncomputable def c537 : VerifiedNonhalting4 := ⟨c537M,
  GhostNGram.check_neverHalts c537M c537S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c537t_closed)⟩
noncomputable def c538M : Machine 4 := unpackMachine4 733063467
noncomputable def c538t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33303383ce3008ff10cf40c230c403c00c4cc000030003f00cf1
noncomputable def c538S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c538t⟩
theorem c538t_closed : every (GhostNGram.checkLocal c538M c538S 1) c538t.values = true := by
  decide +kernel
noncomputable def c538 : VerifiedNonhalting4 := ⟨c538M,
  GhostNGram.check_neverHalts c538M c538S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c538t_closed)⟩
noncomputable def c539M : Machine 4 := unpackMachine4 733071467
noncomputable def c539tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xf33d0ccf7333dcc0c400310c0c4033d300f3f0c0000f030c000000c0003c303c03c
noncomputable def c539tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3cccff3330cccfc0ce00ccf333300338f0c2fc30800c20c00b30020c308c0ce
noncomputable def c539t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258877) c539tl c539tr
noncomputable def c539S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 7 3 2 0x3f3f30fc300), c539t⟩
theorem c539tl_closed : every (GhostNGram.checkLocal c539M c539S 2) c539tl.values = true := by
  decide +kernel
theorem c539tr_closed : every (GhostNGram.checkLocal c539M c539S 2) c539tr.values = true := by
  decide +kernel
theorem c539t_closed : every (GhostNGram.checkLocal c539M c539S 2) c539t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258877) c539tl c539tr (by decide +kernel) c539tl_closed c539tr_closed
noncomputable def c539 : VerifiedNonhalting4 := ⟨c539M,
  GhostNGram.check_neverHalts c539M c539S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c539t_closed)⟩
noncomputable def c540M : Machine 4 := unpackMachine4 733111467
noncomputable def c540tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x303130c733cc0f033c00c4cc0f3033000003000c30003c
noncomputable def c540tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33333ccf0ce33080ce0cccf020308f3d0cf733d300b0c2
noncomputable def c540t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3889) c540tl c540tr
noncomputable def c540S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c540t⟩
theorem c540tl_closed : every (GhostNGram.checkLocal c540M c540S 1) c540tl.values = true := by
  decide +kernel
theorem c540tr_closed : every (GhostNGram.checkLocal c540M c540S 1) c540tr.values = true := by
  decide +kernel
theorem c540t_closed : every (GhostNGram.checkLocal c540M c540S 1) c540t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3889) c540tl c540tr (by decide +kernel) c540tl_closed c540tr_closed
noncomputable def c540 : VerifiedNonhalting4 := ⟨c540M,
  GhostNGram.check_neverHalts c540M c540S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c540t_closed)⟩
noncomputable def c541M : Machine 4 := unpackMachine4 796967467
noncomputable def c541t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3833330080c20338c3133c403c000300000c4ff1
noncomputable def c541S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c541t⟩
theorem c541t_closed : every (GhostNGram.checkLocal c541M c541S 1) c541t.values = true := by
  decide +kernel
noncomputable def c541 : VerifiedNonhalting4 := ⟨c541M,
  GhostNGram.check_neverHalts c541M c541S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c541t_closed)⟩
noncomputable def c542M : Machine 4 := unpackMachine4 860967467
noncomputable def c542tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33002003083031cc0c43002300f3c03c00000c000000f00031
noncomputable def c542tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfcccc3333cccccf3333033bc0ce3c30bf0c2003380333
noncomputable def c542t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12482) c542tl c542tr
noncomputable def c542S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 7 3 2 0x3f3f30fc300), c542t⟩
theorem c542tl_closed : every (GhostNGram.checkLocal c542M c542S 2) c542tl.values = true := by
  decide +kernel
theorem c542tr_closed : every (GhostNGram.checkLocal c542M c542S 2) c542tr.values = true := by
  decide +kernel
theorem c542t_closed : every (GhostNGram.checkLocal c542M c542S 2) c542t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12482) c542tl c542tr (by decide +kernel) c542tl_closed c542tr_closed
noncomputable def c542 : VerifiedNonhalting4 := ⟨c542M,
  GhostNGram.check_neverHalts c542M c542S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c542t_closed)⟩
noncomputable def c543M : Machine 4 := unpackMachine4 3484967467
noncomputable def c543tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc31c3f0031c0c703c000300000f00fc
noncomputable def c543tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33c2330bcc20f080c203c70f1300b0c2
noncomputable def c543tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15409) c543tll c543tlr
noncomputable def c543trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf33f338333cccf0ceff08c0e0338cce
noncomputable def c543trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f0f0c3f30f3c3f00f33cfcf3003fc0f
noncomputable def c543tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16179) c543trl c543trr
noncomputable def c543t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4034) c543tl c543tr
noncomputable def c543S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c543t⟩
theorem c543tll_closed : every (GhostNGram.checkLocal c543M c543S 1) c543tll.values = true := by
  decide +kernel
theorem c543tlr_closed : every (GhostNGram.checkLocal c543M c543S 1) c543tlr.values = true := by
  decide +kernel
theorem c543tl_closed : every (GhostNGram.checkLocal c543M c543S 1) c543tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15409) c543tll c543tlr (by decide +kernel) c543tll_closed c543tlr_closed
theorem c543trl_closed : every (GhostNGram.checkLocal c543M c543S 1) c543trl.values = true := by
  decide +kernel
theorem c543trr_closed : every (GhostNGram.checkLocal c543M c543S 1) c543trr.values = true := by
  decide +kernel
theorem c543tr_closed : every (GhostNGram.checkLocal c543M c543S 1) c543tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16179) c543trl c543trr (by decide +kernel) c543trl_closed c543trr_closed
theorem c543t_closed : every (GhostNGram.checkLocal c543M c543S 1) c543t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4034) c543tl c543tr (by decide +kernel) c543tl_closed c543tr_closed
noncomputable def c543 : VerifiedNonhalting4 := ⟨c543M,
  GhostNGram.check_neverHalts c543M c543S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c543t_closed)⟩
noncomputable def c544M : Machine 4 := unpackMachine4 8604967467
noncomputable def c544tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf0300c300f0c00c0c003000cc0000000c000f0003cc00
noncomputable def c544tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c31000c430313c0c40c3cf3300003c0c0f03c3c
noncomputable def c544tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52416) c544tll c544tlr
noncomputable def c544trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33833023cc0800c23c0083c020ccc4f3310c008fc02
noncomputable def c544trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf30f3c03cfc0f00c3c30f3033383cce00ccc3cf3
noncomputable def c544tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12494) c544trl c544trr
noncomputable def c544t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64561) c544tl c544tr
noncomputable def c544S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 3 3 2 0xf0c0), c544t⟩
theorem c544tll_closed : every (GhostNGram.checkLocal c544M c544S 2) c544tll.values = true := by
  decide +kernel
theorem c544tlr_closed : every (GhostNGram.checkLocal c544M c544S 2) c544tlr.values = true := by
  decide +kernel
theorem c544tl_closed : every (GhostNGram.checkLocal c544M c544S 2) c544tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52416) c544tll c544tlr (by decide +kernel) c544tll_closed c544tlr_closed
theorem c544trl_closed : every (GhostNGram.checkLocal c544M c544S 2) c544trl.values = true := by
  decide +kernel
theorem c544trr_closed : every (GhostNGram.checkLocal c544M c544S 2) c544trr.values = true := by
  decide +kernel
theorem c544tr_closed : every (GhostNGram.checkLocal c544M c544S 2) c544tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12494) c544trl c544trr (by decide +kernel) c544trl_closed c544trr_closed
theorem c544t_closed : every (GhostNGram.checkLocal c544M c544S 2) c544t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64561) c544tl c544tr (by decide +kernel) c544tl_closed c544tr_closed
noncomputable def c544 : VerifiedNonhalting4 := ⟨c544M,
  GhostNGram.check_neverHalts c544M c544S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c544t_closed)⟩
noncomputable def c545M : Machine 4 := unpackMachine4 21404967467
noncomputable def c545tlll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 12 0x1a490f2d1000000a43e1641912029248cf064486a49233c1912249248cf0000690f091140001a43d4445000009243c2000000000000800644800000200000180002445000009243d418
noncomputable def c545tllr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 11 0x88dc0a469a9022371a91a6a4088dc09a69a9022371a69a6a4088dc91a69a9019166469385f088dc00009a9000064009385f0645909a4e17c19165a69385f088dc00269a90
noncomputable def c545tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 1724064719204) c545tlll c545tllr
noncomputable def c545tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 11 0x90f505010064400025c8488dc92491a900000000021404000090f085012237246a46a4088dc0a491a902237000a46a4088dc09a91a9022371a6a46a4088dc6a491a90
noncomputable def c545tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 11 0x1910000080a00646490f202800000021460200000f085180800003d4146024488c291a5dc512236a4697714488c269a5dc5122369a697714488e469a5dc5122392469771
noncomputable def c545tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 301416512395121) c545tlrl c545tlrr
noncomputable def c545tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 150480928283280) c545tll c545tlr
noncomputable def c545trll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 11 0x1166109a6a44e45985a69a913800060025cc46019840002913916610026a44e0062c292490f8018b6a49243e1918426a490f8646169a9243e1918646a490f8018b9249243e
noncomputable def c545trlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 11 0x1122369a91c924488e46a47248644891a5cc8e4488c00a47249122309a91c9200646490f2148644809a5cc8e45984291a913916616a46a44e45986491a9138644869a5cc8e
noncomputable def c545trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 306083287966798) c545trll c545trlr
noncomputable def c545trrl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 11 0x65f0000935f4597c009a4d7c645909a5df3319165a6977ccc645991a5df3300645a5cc648c000692490f2f4488da9247249122392491c920000025cc646c00190025df33
noncomputable def c545trrr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 11 0xa490f8700645a9243e1c645909a90f8719165a6a43e1c645991a90f874597da91a4d7d165f9246935f4597da69a4d7d165f91a6935f4597c291a4d7c001900290f87
noncomputable def c545trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 306072416326495) c545trrl c545trrr
noncomputable def c545tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 301416682429586) c545trl c545trr
noncomputable def c545t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 141736617022) c545tl c545tr
noncomputable def c545S : GhostNGram.Certificate 4 := ⟨(unpackWindows 23 3 6 0x249246a490292491a91a6a409a9000a492469a91a0a46a469a69a68269a0026a469769a5c26970025e43d49243e43c2000080000), (unpackWindows 7 3 6 0x11223191640019006446448000180000), c545t⟩
theorem c545tlll_closed : every (GhostNGram.checkLocal c545M c545S 2) c545tlll.values = true := by
  decide +kernel
theorem c545tllr_closed : every (GhostNGram.checkLocal c545M c545S 2) c545tllr.values = true := by
  decide +kernel
theorem c545tll_closed : every (GhostNGram.checkLocal c545M c545S 2) c545tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 1724064719204) c545tlll c545tllr (by decide +kernel) c545tlll_closed c545tllr_closed
theorem c545tlrl_closed : every (GhostNGram.checkLocal c545M c545S 2) c545tlrl.values = true := by
  decide +kernel
theorem c545tlrr_closed : every (GhostNGram.checkLocal c545M c545S 2) c545tlrr.values = true := by
  decide +kernel
theorem c545tlr_closed : every (GhostNGram.checkLocal c545M c545S 2) c545tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 301416512395121) c545tlrl c545tlrr (by decide +kernel) c545tlrl_closed c545tlrr_closed
theorem c545tl_closed : every (GhostNGram.checkLocal c545M c545S 2) c545tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 150480928283280) c545tll c545tlr (by decide +kernel) c545tll_closed c545tlr_closed
theorem c545trll_closed : every (GhostNGram.checkLocal c545M c545S 2) c545trll.values = true := by
  decide +kernel
theorem c545trlr_closed : every (GhostNGram.checkLocal c545M c545S 2) c545trlr.values = true := by
  decide +kernel
theorem c545trl_closed : every (GhostNGram.checkLocal c545M c545S 2) c545trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 306083287966798) c545trll c545trlr (by decide +kernel) c545trll_closed c545trlr_closed
theorem c545trrl_closed : every (GhostNGram.checkLocal c545M c545S 2) c545trrl.values = true := by
  decide +kernel
theorem c545trrr_closed : every (GhostNGram.checkLocal c545M c545S 2) c545trrr.values = true := by
  decide +kernel
theorem c545trr_closed : every (GhostNGram.checkLocal c545M c545S 2) c545trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 306072416326495) c545trrl c545trrr (by decide +kernel) c545trrl_closed c545trrr_closed
theorem c545tr_closed : every (GhostNGram.checkLocal c545M c545S 2) c545tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 301416682429586) c545trl c545trr (by decide +kernel) c545trl_closed c545trr_closed
theorem c545t_closed : every (GhostNGram.checkLocal c545M c545S 2) c545t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 141736617022) c545tl c545tr (by decide +kernel) c545tl_closed c545tr_closed
noncomputable def c545 : VerifiedNonhalting4 := ⟨c545M,
  GhostNGram.check_neverHalts c545M c545S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c545t_closed)⟩
noncomputable def c546M : Machine 4 := unpackMachine4 2332967467
noncomputable def c546tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x300f00c3c03300ccc0000f3030030c00cc0000000c00000c00c0c0
noncomputable def c546tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcf0c40331030c4cc310f0c400310c0c40cfc00cf0c33c333f33031
noncomputable def c546tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52284) c546tll c546tlr
noncomputable def c546trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x33083cc20030830c2cc30b3c020cc0b3002cccc430020f00b3302
noncomputable def c546trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc0f3303c03330cccf3333303380cce0cc3b330e00338ccce
noncomputable def c546tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212162) c546trl c546trr
noncomputable def c546t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13105) c546tl c546tr
noncomputable def c546S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 4 3 2 0xcc3300), c546t⟩
theorem c546tll_closed : every (GhostNGram.checkLocal c546M c546S 2) c546tll.values = true := by
  decide +kernel
theorem c546tlr_closed : every (GhostNGram.checkLocal c546M c546S 2) c546tlr.values = true := by
  decide +kernel
theorem c546tl_closed : every (GhostNGram.checkLocal c546M c546S 2) c546tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52284) c546tll c546tlr (by decide +kernel) c546tll_closed c546tlr_closed
theorem c546trl_closed : every (GhostNGram.checkLocal c546M c546S 2) c546trl.values = true := by
  decide +kernel
theorem c546trr_closed : every (GhostNGram.checkLocal c546M c546S 2) c546trr.values = true := by
  decide +kernel
theorem c546tr_closed : every (GhostNGram.checkLocal c546M c546S 2) c546tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212162) c546trl c546trr (by decide +kernel) c546trl_closed c546trr_closed
theorem c546t_closed : every (GhostNGram.checkLocal c546M c546S 2) c546t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13105) c546tl c546tr (by decide +kernel) c546tl_closed c546tr_closed
noncomputable def c546 : VerifiedNonhalting4 := ⟨c546M,
  GhostNGram.check_neverHalts c546M c546S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c546t_closed)⟩
noncomputable def c547M : Machine 4 := unpackMachine4 3612967467
noncomputable def c547tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x46f0000a330d140a6cdd447bd3655713def4d955c4f470000a3300030002894000cca8a253114000010000000000400d1400001000001365440228f4d955c4
noncomputable def c547tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xf79c29b2fc40000045302de22000a6862870a6cbf1479c29b2fc400032a228101a2000a684d144d955ec47bc29b2373def0a6c8dc00000008a0638880029a1
noncomputable def c547tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2374859409628) c547tll c547tlr
noncomputable def c547trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xf7bd365fce800300536463451365fcea28f4d97f3a47bd365fce91e88053c32f7a2014f0cb788800040a01a2000102a388800040a01a3365502a28d8053c32
noncomputable def c547trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xf7a229b2b8e28d8a6cae347bd3671cbfdef4d9c72f47a229b2b8c0000a6ca9b34513671cbd1e58a6ce5646f0014d91a2858a6ce56f79629b395a28f4d9c72f
noncomputable def c547tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 4199404615238) c547trl c547trr
noncomputable def c547t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 88363778) c547tl c547tr
noncomputable def c547S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x26ca805314d8ca880010000), (unpackWindows 14 3 5 0x3def23de8a3d146d1bc7a38f7a28f47788c71101a268a00030000), c547t⟩
theorem c547tll_closed : every (GhostNGram.checkLocal c547M c547S 2) c547tll.values = true := by
  decide +kernel
theorem c547tlr_closed : every (GhostNGram.checkLocal c547M c547S 2) c547tlr.values = true := by
  decide +kernel
theorem c547tl_closed : every (GhostNGram.checkLocal c547M c547S 2) c547tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2374859409628) c547tll c547tlr (by decide +kernel) c547tll_closed c547tlr_closed
theorem c547trl_closed : every (GhostNGram.checkLocal c547M c547S 2) c547trl.values = true := by
  decide +kernel
theorem c547trr_closed : every (GhostNGram.checkLocal c547M c547S 2) c547trr.values = true := by
  decide +kernel
theorem c547tr_closed : every (GhostNGram.checkLocal c547M c547S 2) c547tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 4199404615238) c547trl c547trr (by decide +kernel) c547trl_closed c547trr_closed
theorem c547t_closed : every (GhostNGram.checkLocal c547M c547S 2) c547t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 88363778) c547tl c547tr (by decide +kernel) c547tl_closed c547tr_closed
noncomputable def c547 : VerifiedNonhalting4 := ⟨c547M,
  GhostNGram.check_neverHalts c547M c547S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c547t_closed)⟩
noncomputable def c548M : Machine 4 := unpackMachine4 4892967467
noncomputable def c548tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xf3b0014ecc000332a289433b0014ecc10ec0053b30c45000004000004d9510000000000400d140000100445000004000030002894
noncomputable def c548tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x228f0a768ccf450000a3311bc00028cc01bc29da3311ef4d955c401bd365571228f4d955c437bd3655713def4d955c4
noncomputable def c548tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 886658500) c548tlll c548tllr
noncomputable def c548tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xde22000a68400032a228101a2000a68628880029a1345136557b3d144d955ec47bc29da333def0a768cc345029b37500000002281
noncomputable def c548tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x3788800040a00015114c08068800040a8a22000102bde70a769e18a1c29da784de70a769e1479c29da7840000045302
noncomputable def c548tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 27659823585) c548tlrl c548tlrr
noncomputable def c548tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 957520242892) c548tll c548tlr
noncomputable def c548trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xc014d918def4ed3f3a47bd3b4fcebdef4ed3f3af4513b4fce806f4ed3f3a8a36014f0c80034ed3f3a34513b4fcea28f4ed3f3a
noncomputable def c548trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x11e8805345a479629b395bde58a6ce5637a2014d16a2858a6ce56f450014d9191bc0053646019629b3958de58a6ce56
noncomputable def c548trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 898722248262) c548trll c548trlr
noncomputable def c548trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x11e88a6caa3000029b2a6c0688a6caa337a229b2a8d1e70a6cc72019c29b31ca2870a6cc72379c29b31cbde70a6cc72
noncomputable def c548trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x228d8a6cae337bd3671cbd1ef4d9c72ff7bd3671cbc06f4d9c72f000d3671cbcd144d9c72ff4513671cbe28f4d9c72f
noncomputable def c548trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 4254310255267) c548trrl c548trrr
noncomputable def c548tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 4254299665498) c548trl c548trr
noncomputable def c548t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 28132856842) c548tl c548tr
noncomputable def c548S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x29da6ca805314d8ca880010000), (unpackWindows 22 3 5 0x3def23de37bd147806f451b46f1ef451e89bd1de231444068fbce479c6f3a28700cef45068a00030000), c548t⟩
theorem c548tlll_closed : every (GhostNGram.checkLocal c548M c548S 2) c548tlll.values = true := by
  decide +kernel
theorem c548tllr_closed : every (GhostNGram.checkLocal c548M c548S 2) c548tllr.values = true := by
  decide +kernel
theorem c548tll_closed : every (GhostNGram.checkLocal c548M c548S 2) c548tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 886658500) c548tlll c548tllr (by decide +kernel) c548tlll_closed c548tllr_closed
theorem c548tlrl_closed : every (GhostNGram.checkLocal c548M c548S 2) c548tlrl.values = true := by
  decide +kernel
theorem c548tlrr_closed : every (GhostNGram.checkLocal c548M c548S 2) c548tlrr.values = true := by
  decide +kernel
theorem c548tlr_closed : every (GhostNGram.checkLocal c548M c548S 2) c548tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 27659823585) c548tlrl c548tlrr (by decide +kernel) c548tlrl_closed c548tlrr_closed
theorem c548tl_closed : every (GhostNGram.checkLocal c548M c548S 2) c548tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 957520242892) c548tll c548tlr (by decide +kernel) c548tll_closed c548tlr_closed
theorem c548trll_closed : every (GhostNGram.checkLocal c548M c548S 2) c548trll.values = true := by
  decide +kernel
theorem c548trlr_closed : every (GhostNGram.checkLocal c548M c548S 2) c548trlr.values = true := by
  decide +kernel
theorem c548trl_closed : every (GhostNGram.checkLocal c548M c548S 2) c548trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 898722248262) c548trll c548trlr (by decide +kernel) c548trll_closed c548trlr_closed
theorem c548trrl_closed : every (GhostNGram.checkLocal c548M c548S 2) c548trrl.values = true := by
  decide +kernel
theorem c548trrr_closed : every (GhostNGram.checkLocal c548M c548S 2) c548trrr.values = true := by
  decide +kernel
theorem c548trr_closed : every (GhostNGram.checkLocal c548M c548S 2) c548trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 4254310255267) c548trrl c548trrr (by decide +kernel) c548trrl_closed c548trrr_closed
theorem c548tr_closed : every (GhostNGram.checkLocal c548M c548S 2) c548tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 4254299665498) c548trl c548trr (by decide +kernel) c548trl_closed c548trr_closed
theorem c548t_closed : every (GhostNGram.checkLocal c548M c548S 2) c548t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 28132856842) c548tl c548tr (by decide +kernel) c548tl_closed c548tr_closed
noncomputable def c548 : VerifiedNonhalting4 := ⟨c548M,
  GhostNGram.check_neverHalts c548M c548S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c548t_closed)⟩
noncomputable def c549M : Machine 4 := unpackMachine4 6172967467
noncomputable def c549tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcfc300f0033c30cf0ccc000000c00003300003c
noncomputable def c549tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcc00b33310c0080331000c43031cc0c43331
noncomputable def c549tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52476) c549tll c549tlr
noncomputable def c549trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x338330eccc383cc20c30b30c20330b3cc2
noncomputable def c549trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3303f33330303f033303338ccce00ccc3333
noncomputable def c549tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49358) c549trl c549trr
noncomputable def c549t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 194) c549tl c549tr
noncomputable def c549S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c549t⟩
theorem c549tll_closed : every (GhostNGram.checkLocal c549M c549S 2) c549tll.values = true := by
  decide +kernel
theorem c549tlr_closed : every (GhostNGram.checkLocal c549M c549S 2) c549tlr.values = true := by
  decide +kernel
theorem c549tl_closed : every (GhostNGram.checkLocal c549M c549S 2) c549tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52476) c549tll c549tlr (by decide +kernel) c549tll_closed c549tlr_closed
theorem c549trl_closed : every (GhostNGram.checkLocal c549M c549S 2) c549trl.values = true := by
  decide +kernel
theorem c549trr_closed : every (GhostNGram.checkLocal c549M c549S 2) c549trr.values = true := by
  decide +kernel
theorem c549tr_closed : every (GhostNGram.checkLocal c549M c549S 2) c549tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49358) c549trl c549trr (by decide +kernel) c549trl_closed c549trr_closed
theorem c549t_closed : every (GhostNGram.checkLocal c549M c549S 2) c549t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 194) c549tl c549tr (by decide +kernel) c549tl_closed c549tr_closed
noncomputable def c549 : VerifiedNonhalting4 := ⟨c549M,
  GhostNGram.check_neverHalts c549M c549S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c549t_closed)⟩
noncomputable def c550M : Machine 4 := unpackMachine4 10012967467
noncomputable def c550tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc3c330f0ccc0000f0c03c30c00c0c000000c000330000cc0
noncomputable def c550tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3331cccc43c31cf0c40331000c4303130cf00cfc333f33031
noncomputable def c550tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 828) c550tll c550tlr
noncomputable def c550trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3cc2cf30830c2cc3080cc20cc0b3302cc0083c02cf00800c2
noncomputable def c550trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3303c3333ccccc0c0f03338ccceccc3800ce303380333
noncomputable def c550tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13070) c550trl c550trr
noncomputable def c550t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12290) c550tl c550tr
noncomputable def c550S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 4 3 2 0xcc3300), c550t⟩
theorem c550tll_closed : every (GhostNGram.checkLocal c550M c550S 2) c550tll.values = true := by
  decide +kernel
theorem c550tlr_closed : every (GhostNGram.checkLocal c550M c550S 2) c550tlr.values = true := by
  decide +kernel
theorem c550tl_closed : every (GhostNGram.checkLocal c550M c550S 2) c550tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 828) c550tll c550tlr (by decide +kernel) c550tll_closed c550tlr_closed
theorem c550trl_closed : every (GhostNGram.checkLocal c550M c550S 2) c550trl.values = true := by
  decide +kernel
theorem c550trr_closed : every (GhostNGram.checkLocal c550M c550S 2) c550trr.values = true := by
  decide +kernel
theorem c550tr_closed : every (GhostNGram.checkLocal c550M c550S 2) c550tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13070) c550trl c550trr (by decide +kernel) c550trl_closed c550trr_closed
theorem c550t_closed : every (GhostNGram.checkLocal c550M c550S 2) c550t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12290) c550tl c550tr (by decide +kernel) c550tl_closed c550tr_closed
noncomputable def c550 : VerifiedNonhalting4 := ⟨c550M,
  GhostNGram.check_neverHalts c550M c550S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c550t_closed)⟩
noncomputable def c551M : Machine 4 := unpackMachine4 11292967467
noncomputable def c551tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x30f0cc3c33300003c300f0c300303000c0000000c000330000cc0
noncomputable def c551tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3331cccc43c31cf0c40331000c4303130cf00cfc333f33031
noncomputable def c551tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 828) c551tll c551tlr
noncomputable def c551trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xcc20f30800c20c30b30c2cf00833020c00b30020f00b3302
noncomputable def c551trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc0f3303c03330cccf3333303380cce0cc3b330e00338ccce
noncomputable def c551tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212162) c551trl c551trr
noncomputable def c551t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 2) c551tl c551tr
noncomputable def c551S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 4 3 2 0xcc3300), c551t⟩
theorem c551tll_closed : every (GhostNGram.checkLocal c551M c551S 2) c551tll.values = true := by
  decide +kernel
theorem c551tlr_closed : every (GhostNGram.checkLocal c551M c551S 2) c551tlr.values = true := by
  decide +kernel
theorem c551tl_closed : every (GhostNGram.checkLocal c551M c551S 2) c551tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 828) c551tll c551tlr (by decide +kernel) c551tll_closed c551tlr_closed
theorem c551trl_closed : every (GhostNGram.checkLocal c551M c551S 2) c551trl.values = true := by
  decide +kernel
theorem c551trr_closed : every (GhostNGram.checkLocal c551M c551S 2) c551trr.values = true := by
  decide +kernel
theorem c551tr_closed : every (GhostNGram.checkLocal c551M c551S 2) c551tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212162) c551trl c551trr (by decide +kernel) c551trl_closed c551trr_closed
theorem c551t_closed : every (GhostNGram.checkLocal c551M c551S 2) c551t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 2) c551tl c551tr (by decide +kernel) c551tl_closed c551tr_closed
noncomputable def c551 : VerifiedNonhalting4 := ⟨c551M,
  GhostNGram.check_neverHalts c551M c551S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c551t_closed)⟩
noncomputable def c552M : Machine 4 := unpackMachine4 12572967467
noncomputable def c552tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcf0c33c030f0003c300f0cc3c0330000c030300cc0000000c00030c00ccc0
noncomputable def c552tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcc0083c02cccc403310ccc430020f0c43031cc0c4ccfc303f00cfc000c73c31
noncomputable def c552tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 252) c552tll c552tlr
noncomputable def c552trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcc3b330e0f038300ecc03b3c0e0f30b30c20330800c20cc0b33020c30b3cc2
noncomputable def c552trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc0f3303c000f0cccf33333003c3033cc0ccccce303380cce000cc0333
noncomputable def c552tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 206) c552trl c552trr
noncomputable def c552t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 211970) c552tl c552tr
noncomputable def c552S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 4 3 2 0xcc3300), c552t⟩
theorem c552tll_closed : every (GhostNGram.checkLocal c552M c552S 2) c552tll.values = true := by
  decide +kernel
theorem c552tlr_closed : every (GhostNGram.checkLocal c552M c552S 2) c552tlr.values = true := by
  decide +kernel
theorem c552tl_closed : every (GhostNGram.checkLocal c552M c552S 2) c552tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 252) c552tll c552tlr (by decide +kernel) c552tll_closed c552tlr_closed
theorem c552trl_closed : every (GhostNGram.checkLocal c552M c552S 2) c552trl.values = true := by
  decide +kernel
theorem c552trr_closed : every (GhostNGram.checkLocal c552M c552S 2) c552trr.values = true := by
  decide +kernel
theorem c552tr_closed : every (GhostNGram.checkLocal c552M c552S 2) c552tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 206) c552trl c552trr (by decide +kernel) c552trl_closed c552trr_closed
theorem c552t_closed : every (GhostNGram.checkLocal c552M c552S 2) c552t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 211970) c552tl c552tr (by decide +kernel) c552tl_closed c552tr_closed
noncomputable def c552 : VerifiedNonhalting4 := ⟨c552M,
  GhostNGram.check_neverHalts c552M c552S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c552t_closed)⟩
noncomputable def c553M : Machine 4 := unpackMachine4 16412967467
noncomputable def c553tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33f0033c30cf0003c00000c00003300c03c
noncomputable def c553tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcc00b33310c0080331000c43031cc0c43331
noncomputable def c553tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52476) c553tll c553tlr
noncomputable def c553tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x330ff3333030fc033303338ccce0cccc00ce0cc3b330e0f30830c2cc3080cc2cf308c0ce
noncomputable def c553t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 194) c553tl c553tr
noncomputable def c553S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c553t⟩
theorem c553tll_closed : every (GhostNGram.checkLocal c553M c553S 2) c553tll.values = true := by
  decide +kernel
theorem c553tlr_closed : every (GhostNGram.checkLocal c553M c553S 2) c553tlr.values = true := by
  decide +kernel
theorem c553tl_closed : every (GhostNGram.checkLocal c553M c553S 2) c553tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52476) c553tll c553tlr (by decide +kernel) c553tll_closed c553tlr_closed
theorem c553tr_closed : every (GhostNGram.checkLocal c553M c553S 2) c553tr.values = true := by
  decide +kernel
theorem c553t_closed : every (GhostNGram.checkLocal c553M c553S 2) c553t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 194) c553tl c553tr (by decide +kernel) c553tl_closed c553tr_closed
noncomputable def c553 : VerifiedNonhalting4 := ⟨c553M,
  GhostNGram.check_neverHalts c553M c553S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c553t_closed)⟩
noncomputable def c554M : Machine 4 := unpackMachine4 17692967467
noncomputable def c554tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc33c000f0c03c00cf00cc000000c00030300ccc0
noncomputable def c554tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x330020ccc733310c00b3031333f000310c0c40331
noncomputable def c554tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3324) c554tll c554tlr
noncomputable def c554trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3330e0f30b3cc20cc3b30c2ccc0800c20c3080cc2
noncomputable def c554trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x330ff3333030fc0333303380cce333383333
noncomputable def c554tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 206) c554trl c554trr
noncomputable def c554t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13058) c554tl c554tr
noncomputable def c554S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c554t⟩
theorem c554tll_closed : every (GhostNGram.checkLocal c554M c554S 2) c554tll.values = true := by
  decide +kernel
theorem c554tlr_closed : every (GhostNGram.checkLocal c554M c554S 2) c554tlr.values = true := by
  decide +kernel
theorem c554tl_closed : every (GhostNGram.checkLocal c554M c554S 2) c554tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3324) c554tll c554tlr (by decide +kernel) c554tll_closed c554tlr_closed
theorem c554trl_closed : every (GhostNGram.checkLocal c554M c554S 2) c554trl.values = true := by
  decide +kernel
theorem c554trr_closed : every (GhostNGram.checkLocal c554M c554S 2) c554trr.values = true := by
  decide +kernel
theorem c554tr_closed : every (GhostNGram.checkLocal c554M c554S 2) c554tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 206) c554trl c554trr (by decide +kernel) c554trl_closed c554trr_closed
theorem c554t_closed : every (GhostNGram.checkLocal c554M c554S 2) c554t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13058) c554tl c554tr (by decide +kernel) c554tl_closed c554tr_closed
noncomputable def c554 : VerifiedNonhalting4 := ⟨c554M,
  GhostNGram.check_neverHalts c554M c554S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c554t_closed)⟩
noncomputable def c555M : Machine 4 := unpackMachine4 18972967467
noncomputable def c555tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3300200cc430020c0c4ccfc000c7303130cf0c03c00cf00cc000000c000000f00cfc
noncomputable def c555tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x30fccc3f0ccccc0ce00ccf3333ccc3b3cc20cc380cc20c30b30c20f30800ce
noncomputable def c555t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 194) c555tl c555tr
noncomputable def c555S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c555t⟩
theorem c555tl_closed : every (GhostNGram.checkLocal c555M c555S 2) c555tl.values = true := by
  decide +kernel
theorem c555tr_closed : every (GhostNGram.checkLocal c555M c555S 2) c555tr.values = true := by
  decide +kernel
theorem c555t_closed : every (GhostNGram.checkLocal c555M c555S 2) c555t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 194) c555tl c555tr (by decide +kernel) c555tl_closed c555tr_closed
noncomputable def c555 : VerifiedNonhalting4 := ⟨c555M,
  GhostNGram.check_neverHalts c555M c555S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c555t_closed)⟩
noncomputable def c556M : Machine 4 := unpackMachine4 22812967467
noncomputable def c556tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc3c0303000cc033300c30000000c00033000cf00
noncomputable def c556tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3f00f3c33cf0033c300f00c3c330f0c33c
noncomputable def c556tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 60) c556tlll c556tllr
noncomputable def c556tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33310f0c73c3100cc43031033f0ccfc000c73031
noncomputable def c556tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf0083002cc00830f10fcc73f31003c730f1
noncomputable def c556tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209713) c556tlrl c556tlrr
noncomputable def c556tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49404) c556tll c556tlr
noncomputable def c556trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3cc20c30b30c20330b3f020cc0b33020fc0800c2
noncomputable def c556trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcc383c0ecf038300e00f0833c2ccf0b300e
noncomputable def c556trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212162) c556trll c556trlr
noncomputable def c556trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3333333803ce30f38c0ce0fc3b3f0e003380cce
noncomputable def c556trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x330fcc03f030ff3f33ccccc0f330fccc003f
noncomputable def c556trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13107) c556trrl c556trrr
noncomputable def c556tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209678) c556trl c556trr
noncomputable def c556t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 211970) c556tl c556tr
noncomputable def c556S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0xfcc3f0cc00), (unpackWindows 4 3 2 0xcc3300), c556t⟩
theorem c556tlll_closed : every (GhostNGram.checkLocal c556M c556S 2) c556tlll.values = true := by
  decide +kernel
theorem c556tllr_closed : every (GhostNGram.checkLocal c556M c556S 2) c556tllr.values = true := by
  decide +kernel
theorem c556tll_closed : every (GhostNGram.checkLocal c556M c556S 2) c556tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 60) c556tlll c556tllr (by decide +kernel) c556tlll_closed c556tllr_closed
theorem c556tlrl_closed : every (GhostNGram.checkLocal c556M c556S 2) c556tlrl.values = true := by
  decide +kernel
theorem c556tlrr_closed : every (GhostNGram.checkLocal c556M c556S 2) c556tlrr.values = true := by
  decide +kernel
theorem c556tlr_closed : every (GhostNGram.checkLocal c556M c556S 2) c556tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209713) c556tlrl c556tlrr (by decide +kernel) c556tlrl_closed c556tlrr_closed
theorem c556tl_closed : every (GhostNGram.checkLocal c556M c556S 2) c556tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49404) c556tll c556tlr (by decide +kernel) c556tll_closed c556tlr_closed
theorem c556trll_closed : every (GhostNGram.checkLocal c556M c556S 2) c556trll.values = true := by
  decide +kernel
theorem c556trlr_closed : every (GhostNGram.checkLocal c556M c556S 2) c556trlr.values = true := by
  decide +kernel
theorem c556trl_closed : every (GhostNGram.checkLocal c556M c556S 2) c556trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212162) c556trll c556trlr (by decide +kernel) c556trll_closed c556trlr_closed
theorem c556trrl_closed : every (GhostNGram.checkLocal c556M c556S 2) c556trrl.values = true := by
  decide +kernel
theorem c556trrr_closed : every (GhostNGram.checkLocal c556M c556S 2) c556trrr.values = true := by
  decide +kernel
theorem c556trr_closed : every (GhostNGram.checkLocal c556M c556S 2) c556trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13107) c556trrl c556trrr (by decide +kernel) c556trrl_closed c556trrr_closed
theorem c556tr_closed : every (GhostNGram.checkLocal c556M c556S 2) c556tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209678) c556trl c556trr (by decide +kernel) c556trl_closed c556trr_closed
theorem c556t_closed : every (GhostNGram.checkLocal c556M c556S 2) c556t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 211970) c556tl c556tr (by decide +kernel) c556tl_closed c556tr_closed
noncomputable def c556 : VerifiedNonhalting4 := ⟨c556M,
  GhostNGram.check_neverHalts c556M c556S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c556t_closed)⟩
noncomputable def c557M : Machine 4 := unpackMachine4 24092967467
noncomputable def c557tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc3c330f0ccc0000f0c03c30c00c0c000000c000330000cc0
noncomputable def c557tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3331cccc43c31cf0c40331000c4303130cf00cfc333f33031
noncomputable def c557tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 828) c557tll c557tlr
noncomputable def c557trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3cc2cf30830c2cc3080cc20cc0b3302cc0083c02cf00800c2
noncomputable def c557trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x330fc3333ccccc0c3f03338ccceccc3800ce303380333
noncomputable def c557tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13070) c557trl c557trr
noncomputable def c557t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12290) c557tl c557tr
noncomputable def c557S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 4 3 2 0xcc3300), c557t⟩
theorem c557tll_closed : every (GhostNGram.checkLocal c557M c557S 2) c557tll.values = true := by
  decide +kernel
theorem c557tlr_closed : every (GhostNGram.checkLocal c557M c557S 2) c557tlr.values = true := by
  decide +kernel
theorem c557tl_closed : every (GhostNGram.checkLocal c557M c557S 2) c557tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 828) c557tll c557tlr (by decide +kernel) c557tll_closed c557tlr_closed
theorem c557trl_closed : every (GhostNGram.checkLocal c557M c557S 2) c557trl.values = true := by
  decide +kernel
theorem c557trr_closed : every (GhostNGram.checkLocal c557M c557S 2) c557trr.values = true := by
  decide +kernel
theorem c557tr_closed : every (GhostNGram.checkLocal c557M c557S 2) c557tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13070) c557trl c557trr (by decide +kernel) c557trl_closed c557trr_closed
theorem c557t_closed : every (GhostNGram.checkLocal c557M c557S 2) c557t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12290) c557tl c557tr (by decide +kernel) c557tl_closed c557tr_closed
noncomputable def c557 : VerifiedNonhalting4 := ⟨c557M,
  GhostNGram.check_neverHalts c557M c557S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c557t_closed)⟩
noncomputable def c558M : Machine 4 := unpackMachine4 25372967467
noncomputable def c558tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c0303000cc033300c30000000c00033000cf00
noncomputable def c558tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc0fc30cf00f3c33cf0cc3c000f0c03c030f0033c
noncomputable def c558tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50112) c558tlll c558tllr
noncomputable def c558tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x331cc0c43c31cf0c40031333f003fc30ff03031
noncomputable def c558tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3302cc0083c02cf00b3f31cccc40f310fcc43002
noncomputable def c558tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13105) c558tlrl c558tlrr
noncomputable def c558tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3324) c558tll c558tlr
noncomputable def c558trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33c2033083cc2cf30830c20fc0b3f020030b30c2
noncomputable def c558trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30cecfc3800ce3033b330ecc03b3c0e0cc383f0e
noncomputable def c558trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209858) c558trll c558trlr
noncomputable def c558trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30f30cccf3333003cf3cce03338ccce0f3380333
noncomputable def c558trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30cfccc3f00cfcc03f033cc3cf3cf3cc0c3f
noncomputable def c558trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209139) c558trrl c558trrr
noncomputable def c558tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209102) c558trl c558trr
noncomputable def c558t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209666) c558tl c558tr
noncomputable def c558S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0xfcc3f0cc00), (unpackWindows 4 3 2 0xcc3300), c558t⟩
theorem c558tlll_closed : every (GhostNGram.checkLocal c558M c558S 2) c558tlll.values = true := by
  decide +kernel
theorem c558tllr_closed : every (GhostNGram.checkLocal c558M c558S 2) c558tllr.values = true := by
  decide +kernel
theorem c558tll_closed : every (GhostNGram.checkLocal c558M c558S 2) c558tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50112) c558tlll c558tllr (by decide +kernel) c558tlll_closed c558tllr_closed
theorem c558tlrl_closed : every (GhostNGram.checkLocal c558M c558S 2) c558tlrl.values = true := by
  decide +kernel
theorem c558tlrr_closed : every (GhostNGram.checkLocal c558M c558S 2) c558tlrr.values = true := by
  decide +kernel
theorem c558tlr_closed : every (GhostNGram.checkLocal c558M c558S 2) c558tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13105) c558tlrl c558tlrr (by decide +kernel) c558tlrl_closed c558tlrr_closed
theorem c558tl_closed : every (GhostNGram.checkLocal c558M c558S 2) c558tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3324) c558tll c558tlr (by decide +kernel) c558tll_closed c558tlr_closed
theorem c558trll_closed : every (GhostNGram.checkLocal c558M c558S 2) c558trll.values = true := by
  decide +kernel
theorem c558trlr_closed : every (GhostNGram.checkLocal c558M c558S 2) c558trlr.values = true := by
  decide +kernel
theorem c558trl_closed : every (GhostNGram.checkLocal c558M c558S 2) c558trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209858) c558trll c558trlr (by decide +kernel) c558trll_closed c558trlr_closed
theorem c558trrl_closed : every (GhostNGram.checkLocal c558M c558S 2) c558trrl.values = true := by
  decide +kernel
theorem c558trrr_closed : every (GhostNGram.checkLocal c558M c558S 2) c558trrr.values = true := by
  decide +kernel
theorem c558trr_closed : every (GhostNGram.checkLocal c558M c558S 2) c558trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209139) c558trrl c558trrr (by decide +kernel) c558trrl_closed c558trrr_closed
theorem c558tr_closed : every (GhostNGram.checkLocal c558M c558S 2) c558tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209102) c558trl c558trr (by decide +kernel) c558trl_closed c558trr_closed
theorem c558t_closed : every (GhostNGram.checkLocal c558M c558S 2) c558t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209666) c558tl c558tr (by decide +kernel) c558tl_closed c558tr_closed
noncomputable def c558 : VerifiedNonhalting4 := ⟨c558M,
  GhostNGram.check_neverHalts c558M c558S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c558t_closed)⟩
noncomputable def c559M : Machine 4 := unpackMachine4 2396967467
noncomputable def c559tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xc31000c43031003f0003c030f00cfc30300030030c000c0000000c00033000ccc0
noncomputable def c559tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xc0f00ccc000f003383c0e0cc380cce00f0833020030830020ccc40cf10f008300e
noncomputable def c559t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15409) c559tl c559tr
noncomputable def c559S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 2 3 2 0xc0), c559t⟩
theorem c559tl_closed : every (GhostNGram.checkLocal c559M c559S 2) c559tl.values = true := by
  decide +kernel
theorem c559tr_closed : every (GhostNGram.checkLocal c559M c559S 2) c559tr.values = true := by
  decide +kernel
theorem c559t_closed : every (GhostNGram.checkLocal c559M c559S 2) c559t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15409) c559tl c559tr (by decide +kernel) c559tl_closed c559tr_closed
noncomputable def c559 : VerifiedNonhalting4 := ⟨c559M,
  GhostNGram.check_neverHalts c559M c559S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c559t_closed)⟩
noncomputable def c560M : Machine 4 := unpackMachine4 6236967467
noncomputable def c560tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcf1000c43031003c400fc00000c000000f00cfc
noncomputable def c560tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc0f000cc03330003c330e0030803c20c03800ce
noncomputable def c560t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12290) c560tl c560tr
noncomputable def c560S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 2 3 2 0xc0), c560t⟩
theorem c560tl_closed : every (GhostNGram.checkLocal c560M c560S 2) c560tl.values = true := by
  decide +kernel
theorem c560tr_closed : every (GhostNGram.checkLocal c560M c560S 2) c560tr.values = true := by
  decide +kernel
theorem c560t_closed : every (GhostNGram.checkLocal c560M c560S 2) c560t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12290) c560tl c560tr (by decide +kernel) c560tl_closed c560tr_closed
noncomputable def c560 : VerifiedNonhalting4 := ⟨c560M,
  GhostNGram.check_neverHalts c560M c560S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c560t_closed)⟩
noncomputable def c561M : Machine 4 := unpackMachine4 8796967467
noncomputable def c561tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf0c43331000c400fc033f03031000f0c0c033300cc0000000c00030c000c3c
noncomputable def c561tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf0303c0cce0cc3800ce00ccc03c20c03833020c0083c02003083c0e
noncomputable def c561t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3313) c561tl c561tr
noncomputable def c561S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 2 3 2 0xc0), c561t⟩
theorem c561tl_closed : every (GhostNGram.checkLocal c561M c561S 2) c561tl.values = true := by
  decide +kernel
theorem c561tr_closed : every (GhostNGram.checkLocal c561M c561S 2) c561tr.values = true := by
  decide +kernel
theorem c561t_closed : every (GhostNGram.checkLocal c561M c561S 2) c561t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3313) c561tl c561tr (by decide +kernel) c561tl_closed c561tr_closed
noncomputable def c561 : VerifiedNonhalting4 := ⟨c561M,
  GhostNGram.check_neverHalts c561M c561S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c561t_closed)⟩
noncomputable def c562M : Machine 4 := unpackMachine4 10076967467
noncomputable def c562tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf0c43331000c400fc033f03031000f0c0c033300cc0000000c00030c000c3c
noncomputable def c562tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf0303c0cce0cc3800ce00ccc03c20c03833020c0083c02003083c0e
noncomputable def c562t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3313) c562tl c562tr
noncomputable def c562S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 2 3 2 0xc0), c562t⟩
theorem c562tl_closed : every (GhostNGram.checkLocal c562M c562S 2) c562tl.values = true := by
  decide +kernel
theorem c562tr_closed : every (GhostNGram.checkLocal c562M c562S 2) c562tr.values = true := by
  decide +kernel
theorem c562t_closed : every (GhostNGram.checkLocal c562M c562S 2) c562t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3313) c562tl c562tr (by decide +kernel) c562tl_closed c562tr_closed
noncomputable def c562 : VerifiedNonhalting4 := ⟨c562M,
  GhostNGram.check_neverHalts c562M c562S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c562t_closed)⟩
noncomputable def c563M : Machine 4 := unpackMachine4 11356967467
noncomputable def c563tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x33310c0c43c31033f00c3c003f0003133300c300303000c0000000c00033000003c
noncomputable def c563tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3c0c0f03338330e0033803330c03800c200f083c020000830020cc083c0e
noncomputable def c563t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3313) c563tl c563tr
noncomputable def c563S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 2 3 2 0xc0), c563t⟩
theorem c563tl_closed : every (GhostNGram.checkLocal c563M c563S 2) c563tl.values = true := by
  decide +kernel
theorem c563tr_closed : every (GhostNGram.checkLocal c563M c563S 2) c563tr.values = true := by
  decide +kernel
theorem c563t_closed : every (GhostNGram.checkLocal c563M c563S 2) c563t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3313) c563tl c563tr (by decide +kernel) c563tl_closed c563tr_closed
noncomputable def c563 : VerifiedNonhalting4 := ⟨c563M,
  GhostNGram.check_neverHalts c563M c563S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c563t_closed)⟩
noncomputable def c564M : Machine 4 := unpackMachine4 12636967467
noncomputable def c564tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xf10f0c43331000c400fc033f03031000f0c0c033300cc0000000c00030c000c3c
noncomputable def c564tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3c0c0f000cc00ce0333803330f03803c20c03833020c0083c0200308330e
noncomputable def c564t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3313) c564tl c564tr
noncomputable def c564S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 2 3 2 0xc0), c564t⟩
theorem c564tl_closed : every (GhostNGram.checkLocal c564M c564S 2) c564tl.values = true := by
  decide +kernel
theorem c564tr_closed : every (GhostNGram.checkLocal c564M c564S 2) c564tr.values = true := by
  decide +kernel
theorem c564t_closed : every (GhostNGram.checkLocal c564M c564S 2) c564t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3313) c564tl c564tr (by decide +kernel) c564tl_closed c564tr_closed
noncomputable def c564 : VerifiedNonhalting4 := ⟨c564M,
  GhostNGram.check_neverHalts c564M c564S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c564t_closed)⟩
noncomputable def c565M : Machine 4 := unpackMachine4 16476967467
noncomputable def c565tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcf1000c430310ccc400fc00000c000000f00cfc
noncomputable def c565tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc3f033380333000fc330e0030803c20c03800ce
noncomputable def c565t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12290) c565tl c565tr
noncomputable def c565S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 2 3 2 0xc0), c565t⟩
theorem c565tl_closed : every (GhostNGram.checkLocal c565M c565S 2) c565tl.values = true := by
  decide +kernel
theorem c565tr_closed : every (GhostNGram.checkLocal c565M c565S 2) c565tr.values = true := by
  decide +kernel
theorem c565t_closed : every (GhostNGram.checkLocal c565M c565S 2) c565t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12290) c565tl c565tr (by decide +kernel) c565tl_closed c565tr_closed
noncomputable def c565 : VerifiedNonhalting4 := ⟨c565M,
  GhostNGram.check_neverHalts c565M c565S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c565t_closed)⟩
noncomputable def c566M : Machine 4 := unpackMachine4 17756967467
noncomputable def c566tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3331033c40cfc000c4303133300003c00000c0003030000fc
noncomputable def c566tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x30fc0cce00ccc003f0c038330e0cc0800c200f0800ce
noncomputable def c566t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12290) c566tl c566tr
noncomputable def c566S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 2 3 2 0xc0), c566t⟩
theorem c566tl_closed : every (GhostNGram.checkLocal c566M c566S 2) c566tl.values = true := by
  decide +kernel
theorem c566tr_closed : every (GhostNGram.checkLocal c566M c566S 2) c566tr.values = true := by
  decide +kernel
theorem c566t_closed : every (GhostNGram.checkLocal c566M c566S 2) c566t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12290) c566tl c566tr (by decide +kernel) c566tl_closed c566tr_closed
noncomputable def c566 : VerifiedNonhalting4 := ⟨c566M,
  GhostNGram.check_neverHalts c566M c566S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c566t_closed)⟩
noncomputable def c567M : Machine 4 := unpackMachine4 22876967467
noncomputable def c567tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf0c43331000c400fc033f03031000f0c0c033300cc0000000c00030c000c3c
noncomputable def c567tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xfc0c3f03338330e0033803330c03800c200f083c02033c430020cc083c0e
noncomputable def c567t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c567tl c567tr
noncomputable def c567S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 2 3 2 0xc0), c567t⟩
theorem c567tl_closed : every (GhostNGram.checkLocal c567M c567S 2) c567tl.values = true := by
  decide +kernel
theorem c567tr_closed : every (GhostNGram.checkLocal c567M c567S 2) c567tr.values = true := by
  decide +kernel
theorem c567t_closed : every (GhostNGram.checkLocal c567M c567S 2) c567t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c567tl c567tr (by decide +kernel) c567tl_closed c567tr_closed
noncomputable def c567 : VerifiedNonhalting4 := ⟨c567M,
  GhostNGram.check_neverHalts c567M c567S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c567t_closed)⟩
noncomputable def c568M : Machine 4 := unpackMachine4 24156967467
noncomputable def c568tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf0c43331000c400fc033f03031000f0c0c033300cc0000000c00030c000c3c
noncomputable def c568tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f030fc0cce0cc3800ce00ccc03c20c03833020c0083c02003083c0e
noncomputable def c568t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3313) c568tl c568tr
noncomputable def c568S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 2 3 2 0xc0), c568t⟩
theorem c568tl_closed : every (GhostNGram.checkLocal c568M c568S 2) c568tl.values = true := by
  decide +kernel
theorem c568tr_closed : every (GhostNGram.checkLocal c568M c568S 2) c568tr.values = true := by
  decide +kernel
theorem c568t_closed : every (GhostNGram.checkLocal c568M c568S 2) c568t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3313) c568tl c568tr (by decide +kernel) c568tl_closed c568tr_closed
noncomputable def c568 : VerifiedNonhalting4 := ⟨c568M,
  GhostNGram.check_neverHalts c568M c568S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c568t_closed)⟩
noncomputable def c569M : Machine 4 := unpackMachine4 25436967467
noncomputable def c569tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfc33300003c030f0c30000000c00033000c0c0
noncomputable def c569tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc0080cf100fc43c3100ff000310c0c43331
noncomputable def c569tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3324) c569tll c569tlr
noncomputable def c569trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3383c0e0cc380fc20cc0800c200f08300e
noncomputable def c569trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcfc003f030fc00f3033383cce00ccc0cf3
noncomputable def c569tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12494) c569trl c569trr
noncomputable def c569t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15362) c569tl c569tr
noncomputable def c569S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30ccc00), (unpackWindows 2 3 2 0xc0), c569t⟩
theorem c569tll_closed : every (GhostNGram.checkLocal c569M c569S 2) c569tll.values = true := by
  decide +kernel
theorem c569tlr_closed : every (GhostNGram.checkLocal c569M c569S 2) c569tlr.values = true := by
  decide +kernel
theorem c569tl_closed : every (GhostNGram.checkLocal c569M c569S 2) c569tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3324) c569tll c569tlr (by decide +kernel) c569tll_closed c569tlr_closed
theorem c569trl_closed : every (GhostNGram.checkLocal c569M c569S 2) c569trl.values = true := by
  decide +kernel
theorem c569trr_closed : every (GhostNGram.checkLocal c569M c569S 2) c569trr.values = true := by
  decide +kernel
theorem c569tr_closed : every (GhostNGram.checkLocal c569M c569S 2) c569tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12494) c569trl c569trr (by decide +kernel) c569trl_closed c569trr_closed
theorem c569t_closed : every (GhostNGram.checkLocal c569M c569S 2) c569t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15362) c569tl c569tr (by decide +kernel) c569tl_closed c569tr_closed
noncomputable def c569 : VerifiedNonhalting4 := ⟨c569M,
  GhostNGram.check_neverHalts c569M c569S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c569t_closed)⟩
noncomputable def c570M : Machine 4 := unpackMachine4 1180967467
noncomputable def c570tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x303130c433cccf0031c30003c0003000cc0303c
noncomputable def c570tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ccf0ce0ccf333c308cc23008f0203080ce
noncomputable def c570t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3889) c570tl c570tr
noncomputable def c570S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c570t⟩
theorem c570tl_closed : every (GhostNGram.checkLocal c570M c570S 1) c570tl.values = true := by
  decide +kernel
theorem c570tr_closed : every (GhostNGram.checkLocal c570M c570S 1) c570tr.values = true := by
  decide +kernel
theorem c570t_closed : every (GhostNGram.checkLocal c570M c570S 1) c570t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3889) c570tl c570tr (by decide +kernel) c570tl_closed c570tr_closed
noncomputable def c570 : VerifiedNonhalting4 := ⟨c570M,
  GhostNGram.check_neverHalts c570M c570S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c570t_closed)⟩
noncomputable def c571M : Machine 4 := unpackMachine4 1244967467
noncomputable def c571t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfcc0ff3003380333033cc30310c008003c00000c000000c400c2
noncomputable def c571S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3300), (unpackWindows 2 3 2 0xc0), c571t⟩
theorem c571t_closed : every (GhostNGram.checkLocal c571M c571S 2) c571t.values = true := by
  decide +kernel
noncomputable def c571 : VerifiedNonhalting4 := ⟨c571M,
  GhostNGram.check_neverHalts c571M c571S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c571t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part068
