import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part064
noncomputable def c513M : Machine 4 := unpackMachine4 14137293487
noncomputable def c513t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33f8c3ff0c83cd30c80fe0fc403130c7c00000300003f0c0d
noncomputable def c513S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c513t⟩
theorem c513t_closed : every (GhostNGram.checkLocal c513M c513S 1) c513t.values = true := by
  decide +kernel
noncomputable def c513 : VerifiedNonhalting4 := ⟨c513M,
  GhostNGram.check_neverHalts c513M c513S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c513t_closed)⟩
noncomputable def c514M : Machine 4 := unpackMachine4 15417293487
noncomputable def c514tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffc43f1cfc4ff100c703100000fcc3f3c31
noncomputable def c514tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30ff0fe33fbcfe30cbc32cf34fcdff340fe
noncomputable def c514t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c514tl c514tr
noncomputable def c514S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c514t⟩
theorem c514tl_closed : every (GhostNGram.checkLocal c514M c514S 1) c514tl.values = true := by
  decide +kernel
theorem c514tr_closed : every (GhostNGram.checkLocal c514M c514S 1) c514tr.values = true := by
  decide +kernel
theorem c514t_closed : every (GhostNGram.checkLocal c514M c514S 1) c514t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c514tl c514tr (by decide +kernel) c514tl_closed c514tr_closed
noncomputable def c514 : VerifiedNonhalting4 := ⟨c514M,
  GhostNGram.check_neverHalts c514M c514S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c514t_closed)⟩
noncomputable def c515M : Machine 4 := unpackMachine4 16697293487
noncomputable def c515t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30ffc3203f8cfe0fc43cd00000fc00c4c32
noncomputable def c515S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c515t⟩
theorem c515t_closed : every (GhostNGram.checkLocal c515M c515S 1) c515t.values = true := by
  decide +kernel
noncomputable def c515 : VerifiedNonhalting4 := ⟨c515M,
  GhostNGram.check_neverHalts c515M c515S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c515t_closed)⟩
noncomputable def c516M : Machine 4 := unpackMachine4 20537293487
noncomputable def c516t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3f30c80fe33f83f100000fc00c43cd
noncomputable def c516S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c516t⟩
theorem c516t_closed : every (GhostNGram.checkLocal c516M c516S 1) c516t.values = true := by
  decide +kernel
noncomputable def c516 : VerifiedNonhalting4 := ⟨c516M,
  GhostNGram.check_neverHalts c516M c516S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c516t_closed)⟩
noncomputable def c517M : Machine 4 := unpackMachine4 23097293487
noncomputable def c517t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3f30c80fe33f83f100000fc00c43cd
noncomputable def c517S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c517t⟩
theorem c517t_closed : every (GhostNGram.checkLocal c517M c517S 1) c517t.values = true := by
  decide +kernel
noncomputable def c517 : VerifiedNonhalting4 := ⟨c517M,
  GhostNGram.check_neverHalts c517M c517S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c517t_closed)⟩
noncomputable def c518M : Machine 4 := unpackMachine4 1337317247
noncomputable def c518t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf30c80fe33f83f1000000c00c43cd
noncomputable def c518S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c518t⟩
theorem c518t_closed : every (GhostNGram.checkLocal c518M c518S 1) c518t.values = true := by
  decide +kernel
noncomputable def c518 : VerifiedNonhalting4 := ⟨c518M,
  GhostNGram.check_neverHalts c518M c518S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c518t_closed)⟩
noncomputable def c519M : Machine 4 := unpackMachine4 1337317447
noncomputable def c519t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfe033cc32f0c80fe30c43f1000003c00c43cd
noncomputable def c519S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c519t⟩
theorem c519t_closed : every (GhostNGram.checkLocal c519M c519S 1) c519t.values = true := by
  decide +kernel
noncomputable def c519 : VerifiedNonhalting4 := ⟨c519M,
  GhostNGram.check_neverHalts c519M c519S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c519t_closed)⟩
noncomputable def c520M : Machine 4 := unpackMachine4 2681317207
noncomputable def c520t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c0fe33f800300343cd00000310fc4c32
noncomputable def c520S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c520t⟩
theorem c520t_closed : every (GhostNGram.checkLocal c520M c520S 1) c520t.values = true := by
  decide +kernel
noncomputable def c520 : VerifiedNonhalting4 := ⟨c520M,
  GhostNGram.check_neverHalts c520M c520S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c520t_closed)⟩
noncomputable def c521M : Machine 4 := unpackMachine4 3321317207
noncomputable def c521t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33033cc3203f8cfe0fc400d0000c0000c43cd
noncomputable def c521S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c521t⟩
theorem c521t_closed : every (GhostNGram.checkLocal c521M c521S 1) c521t.values = true := by
  decide +kernel
noncomputable def c521 : VerifiedNonhalting4 := ⟨c521M,
  GhostNGram.check_neverHalts c521M c521S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c521t_closed)⟩
noncomputable def c522M : Machine 4 := unpackMachine4 5241317207
noncomputable def c522t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33ccfe000c00f0f34c3200000310fc40fe
noncomputable def c522S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c522t⟩
theorem c522t_closed : every (GhostNGram.checkLocal c522M c522S 1) c522t.values = true := by
  decide +kernel
noncomputable def c522 : VerifiedNonhalting4 := ⟨c522M,
  GhostNGram.check_neverHalts c522M c522S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c522t_closed)⟩
noncomputable def c523M : Machine 4 := unpackMachine4 5881317207
noncomputable def c523t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c0cf03f8cfe00cc00d0f340310000c000fc4c32
noncomputable def c523S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c523t⟩
theorem c523t_closed : every (GhostNGram.checkLocal c523M c523S 1) c523t.values = true := by
  decide +kernel
noncomputable def c523 : VerifiedNonhalting4 := ⟨c523M,
  GhostNGram.check_neverHalts c523M c523S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c523t_closed)⟩
noncomputable def c524M : Machine 4 := unpackMachine4 14137317227
noncomputable def c524t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33f80ff30cbc3203f8c310fc4c0c000300000c43cd
noncomputable def c524S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c524t⟩
theorem c524t_closed : every (GhostNGram.checkLocal c524M c524S 1) c524t.values = true := by
  decide +kernel
noncomputable def c524 : VerifiedNonhalting4 := ⟨c524M,
  GhostNGram.check_neverHalts c524M c524S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c524t_closed)⟩
noncomputable def c525M : Machine 4 := unpackMachine4 14137317247
noncomputable def c525tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf373f13fc70310000c0c00c43f1
noncomputable def c525tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3ffcfe03ff0fe3f34c3203f8cfe
noncomputable def c525t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13261) c525tl c525tr
noncomputable def c525S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c525t⟩
theorem c525tl_closed : every (GhostNGram.checkLocal c525M c525S 1) c525tl.values = true := by
  decide +kernel
theorem c525tr_closed : every (GhostNGram.checkLocal c525M c525S 1) c525tr.values = true := by
  decide +kernel
theorem c525t_closed : every (GhostNGram.checkLocal c525M c525S 1) c525t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13261) c525tl c525tr (by decide +kernel) c525tl_closed c525tr_closed
noncomputable def c525 : VerifiedNonhalting4 := ⟨c525M,
  GhostNGram.check_neverHalts c525M c525S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c525t_closed)⟩
noncomputable def c526M : Machine 4 := unpackMachine4 14137317327
noncomputable def c526t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fcc3203f8cfe00c43f1000000c30303cd
noncomputable def c526S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c526t⟩
theorem c526t_closed : every (GhostNGram.checkLocal c526M c526S 1) c526t.values = true := by
  decide +kernel
noncomputable def c526 : VerifiedNonhalting4 := ⟨c526M,
  GhostNGram.check_neverHalts c526M c526S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c526t_closed)⟩
noncomputable def c527M : Machine 4 := unpackMachine4 14137317447
noncomputable def c527tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf373f13fc7ff1c0c7c310000c3c00c43f1
noncomputable def c527tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3fccfef3f80fff0c80fe3f37fcd30cb0fe
noncomputable def c527t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13261) c527tl c527tr
noncomputable def c527S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c527t⟩
theorem c527tl_closed : every (GhostNGram.checkLocal c527M c527S 1) c527tl.values = true := by
  decide +kernel
theorem c527tr_closed : every (GhostNGram.checkLocal c527M c527S 1) c527tr.values = true := by
  decide +kernel
theorem c527t_closed : every (GhostNGram.checkLocal c527M c527S 1) c527t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13261) c527tl c527tr (by decide +kernel) c527tl_closed c527tr_closed
noncomputable def c527 : VerifiedNonhalting4 := ⟨c527M,
  GhostNGram.check_neverHalts c527M c527S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c527t_closed)⟩
noncomputable def c528M : Machine 4 := unpackMachine4 14137317467
noncomputable def c528t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ffc3203f8cfe0fc43cd0000c3c00c4c32
noncomputable def c528S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c528t⟩
theorem c528t_closed : every (GhostNGram.checkLocal c528M c528S 1) c528t.values = true := by
  decide +kernel
noncomputable def c528 : VerifiedNonhalting4 := ⟨c528M,
  GhostNGram.check_neverHalts c528M c528S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c528t_closed)⟩
noncomputable def c529M : Machine 4 := unpackMachine4 14137317527
noncomputable def c529tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc4ffc00c433103f0cfc00003c030f03fc
noncomputable def c529tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff0ff8ffe03fc0fe30c8cf23fc8cfe
noncomputable def c529t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c529tl c529tr
noncomputable def c529S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c529t⟩
theorem c529tl_closed : every (GhostNGram.checkLocal c529M c529S 1) c529tl.values = true := by
  decide +kernel
theorem c529tr_closed : every (GhostNGram.checkLocal c529M c529S 1) c529tr.values = true := by
  decide +kernel
theorem c529t_closed : every (GhostNGram.checkLocal c529M c529S 1) c529t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c529tl c529tr (by decide +kernel) c529tl_closed c529tr_closed
noncomputable def c529 : VerifiedNonhalting4 := ⟨c529M,
  GhostNGram.check_neverHalts c529M c529S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c529t_closed)⟩
noncomputable def c530M : Machine 4 := unpackMachine4 14137317567
noncomputable def c530t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff30c80fe33f83f10000c3c00c43cd
noncomputable def c530S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c530t⟩
theorem c530t_closed : every (GhostNGram.checkLocal c530M c530S 1) c530t.values = true := by
  decide +kernel
noncomputable def c530 : VerifiedNonhalting4 := ⟨c530M,
  GhostNGram.check_neverHalts c530M c530S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c530t_closed)⟩
noncomputable def c531M : Machine 4 := unpackMachine4 14137317587
noncomputable def c531t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff30c80fe33f83f10000c3c00c43cd
noncomputable def c531S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c531t⟩
theorem c531t_closed : every (GhostNGram.checkLocal c531M c531S 1) c531t.values = true := by
  decide +kernel
noncomputable def c531 : VerifiedNonhalting4 := ⟨c531M,
  GhostNGram.check_neverHalts c531M c531S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c531t_closed)⟩
noncomputable def c532M : Machine 4 := unpackMachine4 15481317207
noncomputable def c532tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33cd3fc4c0d0f343f10000031c0c73f1
noncomputable def c532tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3ff00303fccfe30c80fec3fbcfe
noncomputable def c532t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c532tl c532tr
noncomputable def c532S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c532t⟩
theorem c532tl_closed : every (GhostNGram.checkLocal c532M c532S 1) c532tl.values = true := by
  decide +kernel
theorem c532tr_closed : every (GhostNGram.checkLocal c532M c532S 1) c532tr.values = true := by
  decide +kernel
theorem c532t_closed : every (GhostNGram.checkLocal c532M c532S 1) c532t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c532tl c532tr (by decide +kernel) c532tl_closed c532tr_closed
noncomputable def c532 : VerifiedNonhalting4 := ⟨c532M,
  GhostNGram.check_neverHalts c532M c532S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c532t_closed)⟩
noncomputable def c533M : Machine 4 := unpackMachine4 16121317207
noncomputable def c533tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0d0f34ff1003700dc0c43f10000c0000c73f1
noncomputable def c533tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3fc033c0cc0ffc3f8cfe3f34c3203fbcfe
noncomputable def c533t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13261) c533tl c533tr
noncomputable def c533S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c533t⟩
theorem c533tl_closed : every (GhostNGram.checkLocal c533M c533S 1) c533tl.values = true := by
  decide +kernel
theorem c533tr_closed : every (GhostNGram.checkLocal c533M c533S 1) c533tr.values = true := by
  decide +kernel
theorem c533t_closed : every (GhostNGram.checkLocal c533M c533S 1) c533t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13261) c533tl c533tr (by decide +kernel) c533tl_closed c533tr_closed
noncomputable def c533 : VerifiedNonhalting4 := ⟨c533M,
  GhostNGram.check_neverHalts c533M c533S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c533t_closed)⟩
noncomputable def c534M : Machine 4 := unpackMachine4 18041317207
noncomputable def c534tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf373cdcfc4ff1ffc4c31f0c40310003000c0c43f1
noncomputable def c534tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffc3ffcfef00cc3f03fb0feff34c32f0c8cfe
noncomputable def c534t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c534tl c534tr
noncomputable def c534S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c534t⟩
theorem c534tl_closed : every (GhostNGram.checkLocal c534M c534S 1) c534tl.values = true := by
  decide +kernel
theorem c534tr_closed : every (GhostNGram.checkLocal c534M c534S 1) c534tr.values = true := by
  decide +kernel
theorem c534t_closed : every (GhostNGram.checkLocal c534M c534S 1) c534t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c534tl c534tr (by decide +kernel) c534tl_closed c534tr_closed
noncomputable def c534 : VerifiedNonhalting4 := ⟨c534M,
  GhostNGram.check_neverHalts c534M c534S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c534t_closed)⟩
noncomputable def c535M : Machine 4 := unpackMachine4 18681317207
noncomputable def c535tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0343cdc037ff10034c0dcfc70310fc7c000000c0000c4ff1
noncomputable def c535tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffc3ffc3300cf03330ff0fe33f8c323f37fcd03fbcfe
noncomputable def c535t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13261) c535tl c535tr
noncomputable def c535S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c535t⟩
theorem c535tl_closed : every (GhostNGram.checkLocal c535M c535S 1) c535tl.values = true := by
  decide +kernel
theorem c535tr_closed : every (GhostNGram.checkLocal c535M c535S 1) c535tr.values = true := by
  decide +kernel
theorem c535t_closed : every (GhostNGram.checkLocal c535M c535S 1) c535t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13261) c535tl c535tr (by decide +kernel) c535tl_closed c535tr_closed
noncomputable def c535 : VerifiedNonhalting4 := ⟨c535M,
  GhostNGram.check_neverHalts c535M c535S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c535t_closed)⟩
noncomputable def c536M : Machine 4 := unpackMachine4 8505357207
noncomputable def c536tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3233343cd3f343f1000003133c4ff1
noncomputable def c536tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f3ffbffe0ccccfef0fbf3e03fbcfe
noncomputable def c536t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c536tl c536tr
noncomputable def c536S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c536t⟩
theorem c536tl_closed : every (GhostNGram.checkLocal c536M c536S 1) c536tl.values = true := by
  decide +kernel
theorem c536tr_closed : every (GhostNGram.checkLocal c536M c536S 1) c536tr.values = true := by
  decide +kernel
theorem c536t_closed : every (GhostNGram.checkLocal c536M c536S 1) c536t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c536tl c536tr (by decide +kernel) c536tl_closed c536tr_closed
noncomputable def c536 : VerifiedNonhalting4 := ⟨c536M,
  GhostNGram.check_neverHalts c536M c536S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c536t_closed)⟩
noncomputable def c537M : Machine 4 := unpackMachine4 21305357207
noncomputable def c537tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30c8f3233343cd3f34cf10fc403100000c00cc4ff1
noncomputable def c537tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3330cfc3fe3ffbffe03f8cfe3fcbc3efcfbcfe
noncomputable def c537t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c537tl c537tr
noncomputable def c537S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c537t⟩
theorem c537tl_closed : every (GhostNGram.checkLocal c537M c537S 1) c537tl.values = true := by
  decide +kernel
theorem c537tr_closed : every (GhostNGram.checkLocal c537M c537S 1) c537tr.values = true := by
  decide +kernel
theorem c537t_closed : every (GhostNGram.checkLocal c537M c537S 1) c537t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c537tl c537tr (by decide +kernel) c537tl_closed c537tr_closed
noncomputable def c537 : VerifiedNonhalting4 := ⟨c537M,
  GhostNGram.check_neverHalts c537M c537S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c537t_closed)⟩
noncomputable def c538M : Machine 4 := unpackMachine4 1337373287
noncomputable def c538tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff10fc73f13fc40310000cccf333031
noncomputable def c538tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300fc3f8cfef3f8c32cff4ffdfff40fe
noncomputable def c538t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c538tl c538tr
noncomputable def c538S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c538t⟩
theorem c538tl_closed : every (GhostNGram.checkLocal c538M c538S 1) c538tl.values = true := by
  decide +kernel
theorem c538tr_closed : every (GhostNGram.checkLocal c538M c538S 1) c538tr.values = true := by
  decide +kernel
theorem c538t_closed : every (GhostNGram.checkLocal c538M c538S 1) c538t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c538tl c538tr (by decide +kernel) c538tl_closed c538tr_closed
noncomputable def c538 : VerifiedNonhalting4 := ⟨c538M,
  GhostNGram.check_neverHalts c538M c538S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c538t_closed)⟩
noncomputable def c539M : Machine 4 := unpackMachine4 2617373287
noncomputable def c539tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff10fc73f13fc40310000cccf333031
noncomputable def c539tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300fc3f8cfef3f8c32cff4ffdfff40fe
noncomputable def c539t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c539tl c539tr
noncomputable def c539S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c539t⟩
theorem c539tl_closed : every (GhostNGram.checkLocal c539M c539S 1) c539tl.values = true := by
  decide +kernel
theorem c539tr_closed : every (GhostNGram.checkLocal c539M c539S 1) c539tr.values = true := by
  decide +kernel
theorem c539t_closed : every (GhostNGram.checkLocal c539M c539S 1) c539t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c539tl c539tr (by decide +kernel) c539tl_closed c539tr_closed
noncomputable def c539 : VerifiedNonhalting4 := ⟨c539M,
  GhostNGram.check_neverHalts c539M c539S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c539t_closed)⟩
noncomputable def c540M : Machine 4 := unpackMachine4 3897373287
noncomputable def c540tllll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 13 0x136931e135a543da3c000769d1a4d31e135a543d34c784d695134d31e135a543da4c784d695133d31e135a5468f4c784d695003d31e135a54000000000080000131e135a543cf4c784d695004d31e135a54
noncomputable def c540tlllr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 13 0x9445010000213551405a4cf1e135a743d33c784d69d134cf1e135a74000000002140533cf1e135a7468f3c784d69d003cf1e135a740003c000969d0000f1e135a743cf3c784d69d004cf1e135a74
noncomputable def c540tlll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 341462785055348) c540tllll c540tlllr
noncomputable def c540tllrl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 13 0x1368f84d74f2d0004e135d3cb5a4cf84d74f2d3d33e135d3cb534cf84d74f2d3da3e135d3cb533cf84d74f2d68f3e135d3cb403cf84d74f2d00002135d3c54000f84d74f2d3cf3e135d3cb404cf84d74f2d
noncomputable def c540tllrr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 13 0x3cf84d5533d3cf3e13554cf4000084d5533d3da4e135d3cb5369384d74f2d0003e13554cf4f4d384d74f2d4d34e135d3cb5a3d384d74f2d3cf4e135d3cb533d384d74f2d0134e135d3cb5a4d384d74f2d
noncomputable def c540tllr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 4207001685805) c540tllrl c540tllrr
noncomputable def c540tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 9916181) c540tlll c540tllr
noncomputable def c540tlrll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 13 0x1a3d384d5533d0134e13554cf4f3d384d5533d0004e13554cf403d384d5533d4cf4e13554cf5a4cf84d5533d3da3e13554cf4f4cf84d5533d68f3e13554cf404cf84d5533d4d33e13554cf5368f84d5533d
noncomputable def c540tlrlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 13 0x1a4da84d5533d0000213554d34f4da84d5533d68f6a13554cf404da84d5533d4d36a13554cf403da84d5533d3cf6a13554cf4f69384d5533d4d34e13554cf5a4d384d5533d4da4e13554cf533da84d5533d
noncomputable def c540tlrl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 269189303849789) c540tlrll c540tlrlr
noncomputable def c540tlrrl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 13 0x3d384d5534d3cf4e13554d35368f84d5534d6933e13554d34f68f84d5534d0004e13554d3404cf84d5534d3d33e13554d3533cf84d5534d00f3e13554d34f3cf84d5534d68f3e13554d3534cf84d5534d
noncomputable def c540tlrrr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 13 0x4da84d5534d3d36a13554d3533da84d5534d00f6a13554d34f3da84d5534d68f6a13554d35a4d384d5534d3da4e13554d34f4d384d5534d68f4e13554d3404d384d5534d4d34e13554d35369384d5534d
noncomputable def c540tlrr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 338458536399693) c540tlrrl c540tlrrr
noncomputable def c540tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 66653082445) c540tlrl c540tlrr
noncomputable def c540tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 338441356530493) c540tll c540tlr
noncomputable def c540trlll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 13 0xf3cf84d54b694cf3e13552da4000f84d54b694d36801d77d85a4da0075df6100f3e13552da5a3da0075df610136801d77d84f3da0075df616936a13554d3403da0075df614cf6801d77d84f4da0075df61
noncomputable def c540trllr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 13 0x4d384d54b693d34e13552da533d384d54b6900f4e13552da4f3d384d54b6968f4e13552da4f68f84d54b694da3e13552da534cf84d54b690133e13552da4f4cf84d54b696933e13552da4001384d54b69
noncomputable def c540trll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 461586658839401) c540trlll c540trllr
noncomputable def c540trlrl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 13 0xf69800000702000140000242934da00774f7d0136801dd3df4f4da00774f7d6936801dd3df4f3da00774f7d4cf6801dd3df5369384d54b696934e13552da4f69384d54b6900f6801dd3df5a3da00774f7d
noncomputable def c540trlrr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 13 0x1368f1e13553e0004c784d54f9a4cf1e13553e3d33c784d54f934cf1e13553e3da3c784d54f933cf1e13553e68f3c784d54f803cf1e13553e00000784d54f8000f1e13553e3cf3c784d54f804cf1e13553e
noncomputable def c540trlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 151830) c540trlrl c540trlrr
noncomputable def c540trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 339558048025449) c540trll c540trlr
noncomputable def c540trrll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 13 0x133da1e13553e68f68784d54f803da1e13553e3da4c784d54f936931e13553e3cf68784d54f8f4d31e13553e4d34c784d54f9a3d31e13553e3cf4c784d54f933d31e13553e0134c784d54f9a4d31e13553e
noncomputable def c540trrlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 13 0x134cb1e135d566932c784d755804cb1e135d564cf2c784d7559a3cb1e135d563d32c784d755800051e135d5600f2c784d7559a4da1e13553e3d368784d54f934da1e13553e0001400097518f3cb1e135d56
noncomputable def c540trrl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 5334853965118) c540trrll c540trrlr
noncomputable def c540trrrl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 13 0xf4cf00784d6a4d33c01e135a9a3cf00784d6a3cf3c01e135a933cf00784d6a0133c01e135a9a3da0001e1620003c01e135a8f3da0001e1624da7c0007757803da0001e1624cf680007858803cf00784d6a
noncomputable def c540trrrr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 13 0x134da007858376936801e160dc04da007858373cf6801e160dd33da007858373d36801e160dda3da0000181f00f680000609cf6980001d7863da3c01e135a9368f00784d6a4da6000075e1803da00785837
noncomputable def c540trrr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 462683949780330) c540trrrl c540trrrr
noncomputable def c540trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 271162760355166) c540trrl c540trrr
noncomputable def c540tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 4205277566270) c540trl c540trr
noncomputable def c540t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 339588112798541) c540tl c540tr
noncomputable def c540S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 6 0x1e11e13400090001c0000), (unpackWindows 31 3 6 0x1a4da4d368f4da01369a3da4cf68f3da00f6936933da4da4d34d34cf4d30134da3d34cf4cf3d300f4c00134da3cf68f6933d34cf3d33c04cf68f3d33cf3cf3c03cf0003c0000), c540t⟩
theorem c540tllll_closed : every (GhostNGram.checkLocal c540M c540S 2) c540tllll.values = true := by
  decide +kernel
theorem c540tlllr_closed : every (GhostNGram.checkLocal c540M c540S 2) c540tlllr.values = true := by
  decide +kernel
theorem c540tlll_closed : every (GhostNGram.checkLocal c540M c540S 2) c540tlll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 341462785055348) c540tllll c540tlllr (by decide +kernel) c540tllll_closed c540tlllr_closed
theorem c540tllrl_closed : every (GhostNGram.checkLocal c540M c540S 2) c540tllrl.values = true := by
  decide +kernel
theorem c540tllrr_closed : every (GhostNGram.checkLocal c540M c540S 2) c540tllrr.values = true := by
  decide +kernel
theorem c540tllr_closed : every (GhostNGram.checkLocal c540M c540S 2) c540tllr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 4207001685805) c540tllrl c540tllrr (by decide +kernel) c540tllrl_closed c540tllrr_closed
theorem c540tll_closed : every (GhostNGram.checkLocal c540M c540S 2) c540tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 9916181) c540tlll c540tllr (by decide +kernel) c540tlll_closed c540tllr_closed
theorem c540tlrll_closed : every (GhostNGram.checkLocal c540M c540S 2) c540tlrll.values = true := by
  decide +kernel
theorem c540tlrlr_closed : every (GhostNGram.checkLocal c540M c540S 2) c540tlrlr.values = true := by
  decide +kernel
theorem c540tlrl_closed : every (GhostNGram.checkLocal c540M c540S 2) c540tlrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 269189303849789) c540tlrll c540tlrlr (by decide +kernel) c540tlrll_closed c540tlrlr_closed
theorem c540tlrrl_closed : every (GhostNGram.checkLocal c540M c540S 2) c540tlrrl.values = true := by
  decide +kernel
theorem c540tlrrr_closed : every (GhostNGram.checkLocal c540M c540S 2) c540tlrrr.values = true := by
  decide +kernel
theorem c540tlrr_closed : every (GhostNGram.checkLocal c540M c540S 2) c540tlrr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 338458536399693) c540tlrrl c540tlrrr (by decide +kernel) c540tlrrl_closed c540tlrrr_closed
theorem c540tlr_closed : every (GhostNGram.checkLocal c540M c540S 2) c540tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 66653082445) c540tlrl c540tlrr (by decide +kernel) c540tlrl_closed c540tlrr_closed
theorem c540tl_closed : every (GhostNGram.checkLocal c540M c540S 2) c540tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 338441356530493) c540tll c540tlr (by decide +kernel) c540tll_closed c540tlr_closed
theorem c540trlll_closed : every (GhostNGram.checkLocal c540M c540S 2) c540trlll.values = true := by
  decide +kernel
theorem c540trllr_closed : every (GhostNGram.checkLocal c540M c540S 2) c540trllr.values = true := by
  decide +kernel
theorem c540trll_closed : every (GhostNGram.checkLocal c540M c540S 2) c540trll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 461586658839401) c540trlll c540trllr (by decide +kernel) c540trlll_closed c540trllr_closed
theorem c540trlrl_closed : every (GhostNGram.checkLocal c540M c540S 2) c540trlrl.values = true := by
  decide +kernel
theorem c540trlrr_closed : every (GhostNGram.checkLocal c540M c540S 2) c540trlrr.values = true := by
  decide +kernel
theorem c540trlr_closed : every (GhostNGram.checkLocal c540M c540S 2) c540trlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 151830) c540trlrl c540trlrr (by decide +kernel) c540trlrl_closed c540trlrr_closed
theorem c540trl_closed : every (GhostNGram.checkLocal c540M c540S 2) c540trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 339558048025449) c540trll c540trlr (by decide +kernel) c540trll_closed c540trlr_closed
theorem c540trrll_closed : every (GhostNGram.checkLocal c540M c540S 2) c540trrll.values = true := by
  decide +kernel
theorem c540trrlr_closed : every (GhostNGram.checkLocal c540M c540S 2) c540trrlr.values = true := by
  decide +kernel
theorem c540trrl_closed : every (GhostNGram.checkLocal c540M c540S 2) c540trrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 5334853965118) c540trrll c540trrlr (by decide +kernel) c540trrll_closed c540trrlr_closed
theorem c540trrrl_closed : every (GhostNGram.checkLocal c540M c540S 2) c540trrrl.values = true := by
  decide +kernel
theorem c540trrrr_closed : every (GhostNGram.checkLocal c540M c540S 2) c540trrrr.values = true := by
  decide +kernel
theorem c540trrr_closed : every (GhostNGram.checkLocal c540M c540S 2) c540trrr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 462683949780330) c540trrrl c540trrrr (by decide +kernel) c540trrrl_closed c540trrrr_closed
theorem c540trr_closed : every (GhostNGram.checkLocal c540M c540S 2) c540trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 271162760355166) c540trrl c540trrr (by decide +kernel) c540trrl_closed c540trrr_closed
theorem c540tr_closed : every (GhostNGram.checkLocal c540M c540S 2) c540tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 4205277566270) c540trl c540trr (by decide +kernel) c540trl_closed c540trr_closed
theorem c540t_closed : every (GhostNGram.checkLocal c540M c540S 2) c540t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 339588112798541) c540tl c540tr (by decide +kernel) c540tl_closed c540tr_closed
noncomputable def c540 : VerifiedNonhalting4 := ⟨c540M,
  GhostNGram.check_neverHalts c540M c540S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c540t_closed)⟩
noncomputable def c541M : Machine 4 := unpackMachine4 7737373287
noncomputable def c541t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfec03c3fd30c80fe00c43f10000c00333003d
noncomputable def c541S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c541t⟩
theorem c541t_closed : every (GhostNGram.checkLocal c541M c541S 1) c541t.values = true := by
  decide +kernel
noncomputable def c541 : VerifiedNonhalting4 := ⟨c541M,
  GhostNGram.check_neverHalts c541M c541S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c541t_closed)⟩
noncomputable def c542M : Machine 4 := unpackMachine4 9017373287
noncomputable def c542t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfec03cc32f0c80fe30c43f10000ccc00c43fd
noncomputable def c542S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c542t⟩
theorem c542t_closed : every (GhostNGram.checkLocal c542M c542S 1) c542t.values = true := by
  decide +kernel
noncomputable def c542 : VerifiedNonhalting4 := ⟨c542M,
  GhostNGram.check_neverHalts c542M c542S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c542t_closed)⟩
noncomputable def c543M : Machine 4 := unpackMachine4 10297373287
noncomputable def c543t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300f30c80fe33f83f10000ccc00c43fd
noncomputable def c543S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c543t⟩
theorem c543t_closed : every (GhostNGram.checkLocal c543M c543S 1) c543t.values = true := by
  decide +kernel
noncomputable def c543 : VerifiedNonhalting4 := ⟨c543M,
  GhostNGram.check_neverHalts c543M c543S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c543t_closed)⟩
noncomputable def c544M : Machine 4 := unpackMachine4 14137373287
noncomputable def c544tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ff100f43f1cfc4ff1f3300310000c003333031
noncomputable def c544tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0ff0fe33fbcfefff4c320ff73fd3ff40fe
noncomputable def c544t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12349) c544tl c544tr
noncomputable def c544S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c544t⟩
theorem c544tl_closed : every (GhostNGram.checkLocal c544M c544S 1) c544tl.values = true := by
  decide +kernel
theorem c544tr_closed : every (GhostNGram.checkLocal c544M c544S 1) c544tr.values = true := by
  decide +kernel
theorem c544t_closed : every (GhostNGram.checkLocal c544M c544S 1) c544t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12349) c544tl c544tr (by decide +kernel) c544tl_closed c544tr_closed
noncomputable def c544 : VerifiedNonhalting4 := ⟨c544M,
  GhostNGram.check_neverHalts c544M c544S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c544t_closed)⟩
noncomputable def c545M : Machine 4 := unpackMachine4 15417373287
noncomputable def c545tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffc43f1cfc4ff100c70310000cccf330c31
noncomputable def c545tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0ff0fe33fbcfe30cbc32cff4ffdfff40fe
noncomputable def c545t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c545tl c545tr
noncomputable def c545S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c545t⟩
theorem c545tl_closed : every (GhostNGram.checkLocal c545M c545S 1) c545tl.values = true := by
  decide +kernel
theorem c545tr_closed : every (GhostNGram.checkLocal c545M c545S 1) c545tr.values = true := by
  decide +kernel
theorem c545t_closed : every (GhostNGram.checkLocal c545M c545S 1) c545t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c545tl c545tr (by decide +kernel) c545tl_closed c545tr_closed
noncomputable def c545 : VerifiedNonhalting4 := ⟨c545M,
  GhostNGram.check_neverHalts c545M c545S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c545t_closed)⟩
noncomputable def c546M : Machine 4 := unpackMachine4 16697373287
noncomputable def c546tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff10fc73f13fc40310000cccf333031
noncomputable def c546tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303fc3f8cfef3f8c32cff4ffdfff40fe
noncomputable def c546t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c546tl c546tr
noncomputable def c546S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c546t⟩
theorem c546tl_closed : every (GhostNGram.checkLocal c546M c546S 1) c546tl.values = true := by
  decide +kernel
theorem c546tr_closed : every (GhostNGram.checkLocal c546M c546S 1) c546tr.values = true := by
  decide +kernel
theorem c546t_closed : every (GhostNGram.checkLocal c546M c546S 1) c546t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c546tl c546tr (by decide +kernel) c546tl_closed c546tr_closed
noncomputable def c546 : VerifiedNonhalting4 := ⟨c546M,
  GhostNGram.check_neverHalts c546M c546S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c546t_closed)⟩
noncomputable def c547M : Machine 4 := unpackMachine4 20537373287
noncomputable def c547t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfec0fc3fd30c80fe00c43f10000cc0333033d
noncomputable def c547S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c547t⟩
theorem c547t_closed : every (GhostNGram.checkLocal c547M c547S 1) c547t.values = true := by
  decide +kernel
noncomputable def c547 : VerifiedNonhalting4 := ⟨c547M,
  GhostNGram.check_neverHalts c547M c547S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c547t_closed)⟩
noncomputable def c548M : Machine 4 := unpackMachine4 23097373287
noncomputable def c548t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcfff03fc3fc3fe03f8cfe3ff8cf20ff4c3200c40003330fcc0fc4ff2
noncomputable def c548S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c548t⟩
theorem c548t_closed : every (GhostNGram.checkLocal c548M c548S 1) c548t.values = true := by
  decide +kernel
noncomputable def c548 : VerifiedNonhalting4 := ⟨c548M,
  GhostNGram.check_neverHalts c548M c548S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c548t_closed)⟩
noncomputable def c549M : Machine 4 := unpackMachine4 1337373487
noncomputable def c549tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc4c31f0c7cfc000300033f0031
noncomputable def c549tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03ccfef3fbc323ff7ffd30c80fe
noncomputable def c549t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c549tl c549tr
noncomputable def c549S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c549t⟩
theorem c549tl_closed : every (GhostNGram.checkLocal c549M c549S 1) c549tl.values = true := by
  decide +kernel
theorem c549tr_closed : every (GhostNGram.checkLocal c549M c549S 1) c549tr.values = true := by
  decide +kernel
theorem c549t_closed : every (GhostNGram.checkLocal c549M c549S 1) c549t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c549tl c549tr (by decide +kernel) c549tl_closed c549tr_closed
noncomputable def c549 : VerifiedNonhalting4 := ⟨c549M,
  GhostNGram.check_neverHalts c549M c549S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c549t_closed)⟩
noncomputable def c550M : Machine 4 := unpackMachine4 2617373487
noncomputable def c550tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff10fc73f13fc40310000cfcf3f3031
noncomputable def c550tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0fc3f8cfef3f8c32cff4ffdfff40fe
noncomputable def c550t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c550tl c550tr
noncomputable def c550S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c550t⟩
theorem c550tl_closed : every (GhostNGram.checkLocal c550M c550S 1) c550tl.values = true := by
  decide +kernel
theorem c550tr_closed : every (GhostNGram.checkLocal c550M c550S 1) c550tr.values = true := by
  decide +kernel
theorem c550t_closed : every (GhostNGram.checkLocal c550M c550S 1) c550t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c550tl c550tr (by decide +kernel) c550tl_closed c550tr_closed
noncomputable def c550 : VerifiedNonhalting4 := ⟨c550M,
  GhostNGram.check_neverHalts c550M c550S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c550t_closed)⟩
noncomputable def c551M : Machine 4 := unpackMachine4 9017373487
noncomputable def c551t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfef03c3fd30c80fe00c43f10003c0033f0c3d
noncomputable def c551S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c551t⟩
theorem c551t_closed : every (GhostNGram.checkLocal c551M c551S 1) c551t.values = true := by
  decide +kernel
noncomputable def c551 : VerifiedNonhalting4 := ⟨c551M,
  GhostNGram.check_neverHalts c551M c551S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c551t_closed)⟩
noncomputable def c552M : Machine 4 := unpackMachine4 14137373487
noncomputable def c552t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33fbc3f0ff4c3203f83f130f4cfc0003c0000c7c3d
noncomputable def c552S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c552t⟩
theorem c552t_closed : every (GhostNGram.checkLocal c552M c552S 1) c552t.values = true := by
  decide +kernel
noncomputable def c552 : VerifiedNonhalting4 := ⟨c552M,
  GhostNGram.check_neverHalts c552M c552S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c552t_closed)⟩
noncomputable def c553M : Machine 4 := unpackMachine4 15417373487
noncomputable def c553t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c3f33fbcfef0cbffd30c80fe0ff7c310fc7cfc0000cfc00c4ffd
noncomputable def c553S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c553t⟩
theorem c553t_closed : every (GhostNGram.checkLocal c553M c553S 1) c553t.values = true := by
  decide +kernel
noncomputable def c553 : VerifiedNonhalting4 := ⟨c553M,
  GhostNGram.check_neverHalts c553M c553S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c553t_closed)⟩
noncomputable def c554M : Machine 4 := unpackMachine4 16697373487
noncomputable def c554t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3fbc3f03f8c32f0c8cfe3ff43f10ff7cfc0000cfc00c7ffd
noncomputable def c554S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c554t⟩
theorem c554t_closed : every (GhostNGram.checkLocal c554M c554S 1) c554t.values = true := by
  decide +kernel
noncomputable def c554 : VerifiedNonhalting4 := ⟨c554M,
  GhostNGram.check_neverHalts c554M c554S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c554t_closed)⟩
noncomputable def c555M : Machine 4 := unpackMachine4 20537373487
noncomputable def c555t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3f30c80fe33f83f10000cfc00c43fd
noncomputable def c555S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c555t⟩
theorem c555t_closed : every (GhostNGram.checkLocal c555M c555S 1) c555t.values = true := by
  decide +kernel
noncomputable def c555 : VerifiedNonhalting4 := ⟨c555M,
  GhostNGram.check_neverHalts c555M c555S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c555t_closed)⟩
noncomputable def c556M : Machine 4 := unpackMachine4 23097373487
noncomputable def c556t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3f30c80fe33f83f10000cfc00c43fd
noncomputable def c556S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c556t⟩
theorem c556t_closed : every (GhostNGram.checkLocal c556M c556S 1) c556t.values = true := by
  decide +kernel
noncomputable def c556 : VerifiedNonhalting4 := ⟨c556M,
  GhostNGram.check_neverHalts c556M c556S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c556t_closed)⟩
noncomputable def c557M : Machine 4 := unpackMachine4 1337397247
noncomputable def c557tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fdcfc4ff1ffc7031000300c00c43f1
noncomputable def c557tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccf33fbcfe333c0fe3ff7ffd30cb0fe
noncomputable def c557t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c557tl c557tr
noncomputable def c557S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c557t⟩
theorem c557tl_closed : every (GhostNGram.checkLocal c557M c557S 1) c557tl.values = true := by
  decide +kernel
theorem c557tr_closed : every (GhostNGram.checkLocal c557M c557S 1) c557tr.values = true := by
  decide +kernel
theorem c557t_closed : every (GhostNGram.checkLocal c557M c557S 1) c557t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c557tl c557tr (by decide +kernel) c557tl_closed c557tr_closed
noncomputable def c557 : VerifiedNonhalting4 := ⟨c557M,
  GhostNGram.check_neverHalts c557M c557S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c557t_closed)⟩
noncomputable def c558M : Machine 4 := unpackMachine4 1337397447
noncomputable def c558tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff73f13fc7ff1c0c4c31000303c00c43f1
noncomputable def c558tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf33ccfef3f8ccff0c80fe3ff7ffd30cb0fe
noncomputable def c558t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c558tl c558tr
noncomputable def c558S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c558t⟩
theorem c558tl_closed : every (GhostNGram.checkLocal c558M c558S 1) c558tl.values = true := by
  decide +kernel
theorem c558tr_closed : every (GhostNGram.checkLocal c558M c558S 1) c558tr.values = true := by
  decide +kernel
theorem c558t_closed : every (GhostNGram.checkLocal c558M c558S 1) c558t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c558tl c558tr (by decide +kernel) c558tl_closed c558tr_closed
noncomputable def c558 : VerifiedNonhalting4 := ⟨c558M,
  GhostNGram.check_neverHalts c558M c558S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c558t_closed)⟩
noncomputable def c559M : Machine 4 := unpackMachine4 2681397207
noncomputable def c559tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0f43fdcfc4ff1ffc4c31f0c40310003000c0c43f1
noncomputable def c559tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccff33ccfef3f8c03f0c80fe3ff7ffd30cb0fe
noncomputable def c559t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c559tl c559tr
noncomputable def c559S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c559t⟩
theorem c559tl_closed : every (GhostNGram.checkLocal c559M c559S 1) c559tl.values = true := by
  decide +kernel
theorem c559tr_closed : every (GhostNGram.checkLocal c559M c559S 1) c559tr.values = true := by
  decide +kernel
theorem c559t_closed : every (GhostNGram.checkLocal c559M c559S 1) c559t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c559tl c559tr (by decide +kernel) c559tl_closed c559tr_closed
noncomputable def c559 : VerifiedNonhalting4 := ⟨c559M,
  GhostNGram.check_neverHalts c559M c559S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c559t_closed)⟩
noncomputable def c560M : Machine 4 := unpackMachine4 3321397207
noncomputable def c560tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0f43fdffc703d30f43f1cfc40310003c00c0c4ff1
noncomputable def c560tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccff33fcfe30cfc3303fb0fe3ff7ffd30c8cfe
noncomputable def c560t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c560tl c560tr
noncomputable def c560S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c560t⟩
theorem c560tl_closed : every (GhostNGram.checkLocal c560M c560S 1) c560tl.values = true := by
  decide +kernel
theorem c560tr_closed : every (GhostNGram.checkLocal c560M c560S 1) c560tr.values = true := by
  decide +kernel
theorem c560t_closed : every (GhostNGram.checkLocal c560M c560S 1) c560t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c560tl c560tr (by decide +kernel) c560tl_closed c560tr_closed
noncomputable def c560 : VerifiedNonhalting4 := ⟨c560M,
  GhostNGram.check_neverHalts c560M c560S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c560t_closed)⟩
noncomputable def c561M : Machine 4 := unpackMachine4 5241397207
noncomputable def c561tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ff7ff10ff73fd0fc73f10000031c0c4ff1
noncomputable def c561tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccf000f00f333ccfe30c80fec3fbcfe
noncomputable def c561t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c561tl c561tr
noncomputable def c561S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c561t⟩
theorem c561tl_closed : every (GhostNGram.checkLocal c561M c561S 1) c561tl.values = true := by
  decide +kernel
theorem c561tr_closed : every (GhostNGram.checkLocal c561M c561S 1) c561tr.values = true := by
  decide +kernel
theorem c561t_closed : every (GhostNGram.checkLocal c561M c561S 1) c561t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c561tl c561tr (by decide +kernel) c561tl_closed c561tr_closed
noncomputable def c561 : VerifiedNonhalting4 := ⟨c561M,
  GhostNGram.check_neverHalts c561M c561S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c561t_closed)⟩
noncomputable def c562M : Machine 4 := unpackMachine4 5561397207
noncomputable def c562tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xff73fdcfc4ff1ffc4c31f0c40310003000c0c43f1
noncomputable def c562tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccff33fcfe000f00f03fb0fefff4c32f0c8cfe
noncomputable def c562t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c562tl c562tr
noncomputable def c562S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c562t⟩
theorem c562tl_closed : every (GhostNGram.checkLocal c562M c562S 1) c562tl.values = true := by
  decide +kernel
theorem c562tr_closed : every (GhostNGram.checkLocal c562M c562S 1) c562tr.values = true := by
  decide +kernel
theorem c562t_closed : every (GhostNGram.checkLocal c562M c562S 1) c562t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c562tl c562tr (by decide +kernel) c562tl_closed c562tr_closed
noncomputable def c562 : VerifiedNonhalting4 := ⟨c562M,
  GhostNGram.check_neverHalts c562M c562S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c562t_closed)⟩
noncomputable def c563M : Machine 4 := unpackMachine4 5881397207
noncomputable def c563tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0f43fdc0f7ff100f4c3dcfc70310fc7c000000c0000c4ff1
noncomputable def c563tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccff33fc3300ccc33c03f0fe33f8c323ff7ffd03fbcfe
noncomputable def c563t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c563tl c563tr
noncomputable def c563S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c563t⟩
theorem c563tl_closed : every (GhostNGram.checkLocal c563M c563S 1) c563tl.values = true := by
  decide +kernel
theorem c563tr_closed : every (GhostNGram.checkLocal c563M c563S 1) c563tr.values = true := by
  decide +kernel
theorem c563t_closed : every (GhostNGram.checkLocal c563M c563S 1) c563t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c563tl c563tr (by decide +kernel) c563tl_closed c563tr_closed
noncomputable def c563 : VerifiedNonhalting4 := ⟨c563M,
  GhostNGram.check_neverHalts c563M c563S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c563t_closed)⟩
noncomputable def c564M : Machine 4 := unpackMachine4 6201397207
noncomputable def c564tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc73313cc7f3100c703100000c0c300331
noncomputable def c564tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf2fff4c3233cb3fd3fc7ff10ff4ffd
noncomputable def c564tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13297) c564tll c564tlr
noncomputable def c564trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf3fe3ffbffe33fbcfeffc80fec3f83fe
noncomputable def c564trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcf0f3f3cf3f3cccfc03c0cfc33fccf
noncomputable def c564tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15) c564trl c564trr
noncomputable def c564t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c564tl c564tr
noncomputable def c564S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c564t⟩
theorem c564tll_closed : every (GhostNGram.checkLocal c564M c564S 1) c564tll.values = true := by
  decide +kernel
theorem c564tlr_closed : every (GhostNGram.checkLocal c564M c564S 1) c564tlr.values = true := by
  decide +kernel
theorem c564tl_closed : every (GhostNGram.checkLocal c564M c564S 1) c564tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13297) c564tll c564tlr (by decide +kernel) c564tll_closed c564tlr_closed
theorem c564trl_closed : every (GhostNGram.checkLocal c564M c564S 1) c564trl.values = true := by
  decide +kernel
theorem c564trr_closed : every (GhostNGram.checkLocal c564M c564S 1) c564trr.values = true := by
  decide +kernel
theorem c564tr_closed : every (GhostNGram.checkLocal c564M c564S 1) c564tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15) c564trl c564trr (by decide +kernel) c564trl_closed c564trr_closed
theorem c564t_closed : every (GhostNGram.checkLocal c564M c564S 1) c564t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c564tl c564tr (by decide +kernel) c564tl_closed c564tr_closed
noncomputable def c564 : VerifiedNonhalting4 := ⟨c564M,
  GhostNGram.check_neverHalts c564M c564S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c564t_closed)⟩
noncomputable def c565M : Machine 4 := unpackMachine4 14137397227
noncomputable def c565tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff7c310fc40310003000f030c31
noncomputable def c565tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ffcfe33fc0fefff4c32f0c8cfe
noncomputable def c565t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c565tl c565tr
noncomputable def c565S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c565t⟩
theorem c565tl_closed : every (GhostNGram.checkLocal c565M c565S 1) c565tl.values = true := by
  decide +kernel
theorem c565tr_closed : every (GhostNGram.checkLocal c565M c565S 1) c565tr.values = true := by
  decide +kernel
theorem c565t_closed : every (GhostNGram.checkLocal c565M c565S 1) c565t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c565tl c565tr (by decide +kernel) c565tl_closed c565tr_closed
noncomputable def c565 : VerifiedNonhalting4 := ⟨c565M,
  GhostNGram.check_neverHalts c565M c565S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c565t_closed)⟩
noncomputable def c566M : Machine 4 := unpackMachine4 14137397247
noncomputable def c566tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fdcfc4ff1ffc70310003c0c00c43f1
noncomputable def c566tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cff33fbcfe33fc0fe3ff7ffd30cb0fe
noncomputable def c566t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c566tl c566tr
noncomputable def c566S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c566t⟩
theorem c566tl_closed : every (GhostNGram.checkLocal c566M c566S 1) c566tl.values = true := by
  decide +kernel
theorem c566tr_closed : every (GhostNGram.checkLocal c566M c566S 1) c566tr.values = true := by
  decide +kernel
theorem c566t_closed : every (GhostNGram.checkLocal c566M c566S 1) c566t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c566tl c566tr (by decide +kernel) c566tl_closed c566tr_closed
noncomputable def c566 : VerifiedNonhalting4 := ⟨c566M,
  GhostNGram.check_neverHalts c566M c566S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c566t_closed)⟩
noncomputable def c567M : Machine 4 := unpackMachine4 14137397327
noncomputable def c567t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfe33fc3fd30c80fef030031000000c30303f1
noncomputable def c567S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c567t⟩
theorem c567t_closed : every (GhostNGram.checkLocal c567M c567S 1) c567t.values = true := by
  decide +kernel
noncomputable def c567 : VerifiedNonhalting4 := ⟨c567M,
  GhostNGram.check_neverHalts c567M c567S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c567t_closed)⟩
noncomputable def c568M : Machine 4 := unpackMachine4 14137397447
noncomputable def c568t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cfff3f8cff03f8c32f0c8cfe3ff43f10ff40310003c3cf0c7ffd
noncomputable def c568S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c568t⟩
theorem c568t_closed : every (GhostNGram.checkLocal c568M c568S 1) c568t.values = true := by
  decide +kernel
noncomputable def c568 : VerifiedNonhalting4 := ⟨c568M,
  GhostNGram.check_neverHalts c568M c568S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c568t_closed)⟩
noncomputable def c569M : Machine 4 := unpackMachine4 14137397467
noncomputable def c569t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33ffcff33fbc3203fbcfefff43fd3ff40310003c3c0fc4c32
noncomputable def c569S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c569t⟩
theorem c569t_closed : every (GhostNGram.checkLocal c569M c569S 1) c569t.values = true := by
  decide +kernel
noncomputable def c569 : VerifiedNonhalting4 := ⟨c569M,
  GhostNGram.check_neverHalts c569M c569S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c569t_closed)⟩
noncomputable def c570M : Machine 4 := unpackMachine4 14137397527
noncomputable def c570tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc4ffcfff003133f3cfc00003c0f0f03fc
noncomputable def c570tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ffc3fe3ff8cff3fc80fe0ff4c3233c8cfe
noncomputable def c570t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c570tl c570tr
noncomputable def c570S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c570t⟩
theorem c570tl_closed : every (GhostNGram.checkLocal c570M c570S 1) c570tl.values = true := by
  decide +kernel
theorem c570tr_closed : every (GhostNGram.checkLocal c570M c570S 1) c570tr.values = true := by
  decide +kernel
theorem c570t_closed : every (GhostNGram.checkLocal c570M c570S 1) c570t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c570tl c570tr (by decide +kernel) c570tl_closed c570tr_closed
noncomputable def c570 : VerifiedNonhalting4 := ⟨c570M,
  GhostNGram.check_neverHalts c570M c570S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c570t_closed)⟩
noncomputable def c571M : Machine 4 := unpackMachine4 14137397567
noncomputable def c571t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcff30c80fe33f83f10003c3c00c43fd
noncomputable def c571S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c571t⟩
theorem c571t_closed : every (GhostNGram.checkLocal c571M c571S 1) c571t.values = true := by
  decide +kernel
noncomputable def c571 : VerifiedNonhalting4 := ⟨c571M,
  GhostNGram.check_neverHalts c571M c571S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c571t_closed)⟩
noncomputable def c572M : Machine 4 := unpackMachine4 14137397587
noncomputable def c572t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcff30c80fe33f83f10003c3c00c43fd
noncomputable def c572S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c572t⟩
theorem c572t_closed : every (GhostNGram.checkLocal c572M c572S 1) c572t.values = true := by
  decide +kernel
noncomputable def c572 : VerifiedNonhalting4 := ⟨c572M,
  GhostNGram.check_neverHalts c572M c572S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c572t_closed)⟩
noncomputable def c573M : Machine 4 := unpackMachine4 15481397207
noncomputable def c573tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xffd0fc7c3d0ff4c31000300000c7c31
noncomputable def c573tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ffc0333fccfe30cbc3203fbcfe
noncomputable def c573t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c573tl c573tr
noncomputable def c573S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c573t⟩
theorem c573tl_closed : every (GhostNGram.checkLocal c573M c573S 1) c573tl.values = true := by
  decide +kernel
theorem c573tr_closed : every (GhostNGram.checkLocal c573M c573S 1) c573tr.values = true := by
  decide +kernel
theorem c573t_closed : every (GhostNGram.checkLocal c573M c573S 1) c573t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c573tl c573tr (by decide +kernel) c573tl_closed c573tr_closed
noncomputable def c573 : VerifiedNonhalting4 := ⟨c573M,
  GhostNGram.check_neverHalts c573M c573S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c573t_closed)⟩
noncomputable def c574M : Machine 4 := unpackMachine4 16121397207
noncomputable def c574t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0cccff30c80fe33f8c3df0f40310003c000fc43fd
noncomputable def c574S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c574t⟩
theorem c574t_closed : every (GhostNGram.checkLocal c574M c574S 1) c574t.values = true := by
  decide +kernel
noncomputable def c574 : VerifiedNonhalting4 := ⟨c574M,
  GhostNGram.check_neverHalts c574M c574S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c574t_closed)⟩
noncomputable def c575M : Machine 4 := unpackMachine4 18041397207
noncomputable def c575tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffd0fc43fd3ff4c31000300000c7c31
noncomputable def c575tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ffc3f33ffcfef0c80fe33fbc03
noncomputable def c575t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c575tl c575tr
noncomputable def c575S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c575t⟩
theorem c575tl_closed : every (GhostNGram.checkLocal c575M c575S 1) c575tl.values = true := by
  decide +kernel
theorem c575tr_closed : every (GhostNGram.checkLocal c575M c575S 1) c575tr.values = true := by
  decide +kernel
theorem c575t_closed : every (GhostNGram.checkLocal c575M c575S 1) c575t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c575tl c575tr (by decide +kernel) c575tl_closed c575tr_closed
noncomputable def c575 : VerifiedNonhalting4 := ⟨c575M,
  GhostNGram.check_neverHalts c575M c575S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c575t_closed)⟩
noncomputable def c576M : Machine 4 := unpackMachine4 18681397207
noncomputable def c576t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c3f33fccfe30c80fef0ccc3df0f40310003c000fc43fd
noncomputable def c576S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c576t⟩
theorem c576t_closed : every (GhostNGram.checkLocal c576M c576S 1) c576t.values = true := by
  decide +kernel
noncomputable def c576 : VerifiedNonhalting4 := ⟨c576M,
  GhostNGram.check_neverHalts c576M c576S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c576t_closed)⟩
noncomputable def c577M : Machine 4 := unpackMachine4 761437227
noncomputable def c577tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3fd30fc7c3f100fc40031c00c703f13cf3033ccccf30c0cc00003000cf0333f3cc
noncomputable def c577tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3fff3cffccfff3f3fcf0ff333fcc3ff3cc3fb00fe0c3f8303230ff7c3fd003f80ff3
noncomputable def c577t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197629) c577tl c577tr
noncomputable def c577S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c577t⟩
theorem c577tl_closed : every (GhostNGram.checkLocal c577M c577S 2) c577tl.values = true := by
  decide +kernel
theorem c577tr_closed : every (GhostNGram.checkLocal c577M c577S 2) c577tr.values = true := by
  decide +kernel
theorem c577t_closed : every (GhostNGram.checkLocal c577M c577S 2) c577t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197629) c577tl c577tr (by decide +kernel) c577tl_closed c577tr_closed
noncomputable def c577 : VerifiedNonhalting4 := ⟨c577M,
  GhostNGram.check_neverHalts c577M c577S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c577t_closed)⟩
noncomputable def c578M : Machine 4 := unpackMachine4 127693247
noncomputable def c578t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3c330c80fe00c4000033000d
noncomputable def c578S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c578t⟩
theorem c578t_closed : every (GhostNGram.checkLocal c578M c578S 1) c578t.values = true := by
  decide +kernel
noncomputable def c578 : VerifiedNonhalting4 := ⟨c578M,
  GhostNGram.check_neverHalts c578M c578S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c578t_closed)⟩
noncomputable def c579M : Machine 4 := unpackMachine4 127701247
noncomputable def c579t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3c330c80fe00c4000033000d
noncomputable def c579S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c579t⟩
theorem c579t_closed : every (GhostNGram.checkLocal c579M c579S 1) c579t.values = true := by
  decide +kernel
noncomputable def c579 : VerifiedNonhalting4 := ⟨c579M,
  GhostNGram.check_neverHalts c579M c579S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c579t_closed)⟩
noncomputable def c580M : Machine 4 := unpackMachine4 127709247
noncomputable def c580tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3400d03343cc000000c0330031
noncomputable def c580tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0c3fe030c03e30c80f20fc80fe
noncomputable def c580t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c580tl c580tr
noncomputable def c580S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c580t⟩
theorem c580tl_closed : every (GhostNGram.checkLocal c580M c580S 1) c580tl.values = true := by
  decide +kernel
theorem c580tr_closed : every (GhostNGram.checkLocal c580M c580S 1) c580tr.values = true := by
  decide +kernel
theorem c580t_closed : every (GhostNGram.checkLocal c580M c580S 1) c580t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c580tl c580tr (by decide +kernel) c580tl_closed c580tr_closed
noncomputable def c580 : VerifiedNonhalting4 := ⟨c580M,
  GhostNGram.check_neverHalts c580M c580S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c580t_closed)⟩
noncomputable def c581M : Machine 4 := unpackMachine4 127717247
noncomputable def c581t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0c0fe000c00d00000cc00c4c32
noncomputable def c581S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c581t⟩
theorem c581t_closed : every (GhostNGram.checkLocal c581M c581S 1) c581t.values = true := by
  decide +kernel
noncomputable def c581 : VerifiedNonhalting4 := ⟨c581M,
  GhostNGram.check_neverHalts c581M c581S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c581t_closed)⟩
noncomputable def c582M : Machine 4 := unpackMachine4 127733247
noncomputable def c582t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3c330c80fe00c4000033000d
noncomputable def c582S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c582t⟩
theorem c582t_closed : every (GhostNGram.checkLocal c582M c582S 1) c582t.values = true := by
  decide +kernel
noncomputable def c582 : VerifiedNonhalting4 := ⟨c582M,
  GhostNGram.check_neverHalts c582M c582S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c582t_closed)⟩
noncomputable def c583M : Machine 4 := unpackMachine4 127741247
noncomputable def c583t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3c330c80fe00c4000033000d
noncomputable def c583S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c583t⟩
theorem c583t_closed : every (GhostNGram.checkLocal c583M c583S 1) c583t.values = true := by
  decide +kernel
noncomputable def c583 : VerifiedNonhalting4 := ⟨c583M,
  GhostNGram.check_neverHalts c583M c583S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c583t_closed)⟩
noncomputable def c584M : Machine 4 := unpackMachine4 127749247
noncomputable def c584t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0c3f203f8f3230c833203c83cd0c340cd00c400003303cc0034032
noncomputable def c584S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c584t⟩
theorem c584t_closed : every (GhostNGram.checkLocal c584M c584S 1) c584t.values = true := by
  decide +kernel
noncomputable def c584 : VerifiedNonhalting4 := ⟨c584M,
  GhostNGram.check_neverHalts c584M c584S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c584t_closed)⟩
noncomputable def c585M : Machine 4 := unpackMachine4 127757247
noncomputable def c585t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0c0fe000c00d00000cc00c4c32
noncomputable def c585S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c585t⟩
theorem c585t_closed : every (GhostNGram.checkLocal c585M c585S 1) c585t.values = true := by
  decide +kernel
noncomputable def c585 : VerifiedNonhalting4 := ⟨c585M,
  GhostNGram.check_neverHalts c585M c585S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c585t_closed)⟩
noncomputable def c586M : Machine 4 := unpackMachine4 127773247
noncomputable def c586t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cc3203f80310000c00033003d
noncomputable def c586S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c586t⟩
theorem c586t_closed : every (GhostNGram.checkLocal c586M c586S 1) c586t.values = true := by
  decide +kernel
noncomputable def c586 : VerifiedNonhalting4 := ⟨c586M,
  GhostNGram.check_neverHalts c586M c586S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c586t_closed)⟩
noncomputable def c587M : Machine 4 := unpackMachine4 127789247
noncomputable def c587t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3c330c80fe00c4000033003d
noncomputable def c587S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c587t⟩
theorem c587t_closed : every (GhostNGram.checkLocal c587M c587S 1) c587t.values = true := by
  decide +kernel
noncomputable def c587 : VerifiedNonhalting4 := ⟨c587M,
  GhostNGram.check_neverHalts c587M c587S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c587t_closed)⟩
noncomputable def c588M : Machine 4 := unpackMachine4 127813247
noncomputable def c588t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0c0fe0ff8cf20ff4c323fc803d00c4331033000003003c00f300fd
noncomputable def c588S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c588t⟩
theorem c588t_closed : every (GhostNGram.checkLocal c588M c588S 1) c588t.values = true := by
  decide +kernel
noncomputable def c588 : VerifiedNonhalting4 := ⟨c588M,
  GhostNGram.check_neverHalts c588M c588S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c588t_closed)⟩
noncomputable def c589M : Machine 4 := unpackMachine4 127829247
noncomputable def c589t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f83c330c80f20fc803d03f43cc00000cc00c43fd
noncomputable def c589S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c589t⟩
theorem c589t_closed : every (GhostNGram.checkLocal c589M c589S 1) c589t.values = true := by
  decide +kernel
noncomputable def c589 : VerifiedNonhalting4 := ⟨c589M,
  GhostNGram.check_neverHalts c589M c589S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c589t_closed)⟩
noncomputable def c590M : Machine 4 := unpackMachine4 127837247
noncomputable def c590t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c330c80fe030c031000000c033003d
noncomputable def c590S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c590t⟩
theorem c590t_closed : every (GhostNGram.checkLocal c590M c590S 1) c590t.values = true := by
  decide +kernel
noncomputable def c590 : VerifiedNonhalting4 := ⟨c590M,
  GhostNGram.check_neverHalts c590M c590S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c590t_closed)⟩
noncomputable def c591M : Machine 4 := unpackMachine4 2687685287
noncomputable def c591t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xf03f83c300c40000330c32
noncomputable def c591S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c591t⟩
theorem c591t_closed : every (GhostNGram.checkLocal c591M c591S 1) c591t.values = true := by
  decide +kernel
noncomputable def c591 : VerifiedNonhalting4 := ⟨c591M,
  GhostNGram.check_neverHalts c591M c591S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c591t_closed)⟩
noncomputable def c592M : Machine 4 := unpackMachine4 127701427
noncomputable def c592t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcf0cfc3c3f8c3203f83c3c0c70fc00c4c3c0003c0003f0c0d
noncomputable def c592S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c592t⟩
theorem c592t_closed : every (GhostNGram.checkLocal c592M c592S 1) c592t.values = true := by
  decide +kernel
noncomputable def c592 : VerifiedNonhalting4 := ⟨c592M,
  GhostNGram.check_neverHalts c592M c592S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c592t_closed)⟩
noncomputable def c593M : Machine 4 := unpackMachine4 127717427
noncomputable def c593t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfc30f0f3c3c3f8c3203fb003c0c70fc00c4c3c0003c0003f0c0d
noncomputable def c593S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c593t⟩
theorem c593t_closed : every (GhostNGram.checkLocal c593M c593S 1) c593t.values = true := by
  decide +kernel
noncomputable def c593 : VerifiedNonhalting4 := ⟨c593M,
  GhostNGram.check_neverHalts c593M c593S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c593t_closed)⟩
noncomputable def c594M : Machine 4 := unpackMachine4 127733427
noncomputable def c594t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f83c30034c0d30c8c3c03f3c000000c0000f0031
noncomputable def c594S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c594t⟩
theorem c594t_closed : every (GhostNGram.checkLocal c594M c594S 1) c594t.values = true := by
  decide +kernel
noncomputable def c594 : VerifiedNonhalting4 := ⟨c594M,
  GhostNGram.check_neverHalts c594M c594S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c594t_closed)⟩
noncomputable def c595M : Machine 4 := unpackMachine4 127741427
noncomputable def c595t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0cc0d30c80fe03f00310003c0030f000d
noncomputable def c595S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c595t⟩
theorem c595t_closed : every (GhostNGram.checkLocal c595M c595S 1) c595t.values = true := by
  decide +kernel
noncomputable def c595 : VerifiedNonhalting4 := ⟨c595M,
  GhostNGram.check_neverHalts c595M c595S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c595t_closed)⟩
noncomputable def c596M : Machine 4 := unpackMachine4 127749427
noncomputable def c596tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x300d003f0003100034003c0000030003c000303c
noncomputable def c596tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf0c00fe0030c0ff20c0c800f200fc8003e
noncomputable def c596t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50) c596tl c596tr
noncomputable def c596S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 2 3 2 0xc0), c596t⟩
theorem c596tl_closed : every (GhostNGram.checkLocal c596M c596S 2) c596tl.values = true := by
  decide +kernel
theorem c596tr_closed : every (GhostNGram.checkLocal c596M c596S 2) c596tr.values = true := by
  decide +kernel
theorem c596t_closed : every (GhostNGram.checkLocal c596M c596S 2) c596t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50) c596tl c596tr (by decide +kernel) c596tl_closed c596tr_closed
noncomputable def c596 : VerifiedNonhalting4 := ⟨c596M,
  GhostNGram.check_neverHalts c596M c596S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c596t_closed)⟩
noncomputable def c597M : Machine 4 := unpackMachine4 127813427
noncomputable def c597t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c330f4c3203f80fc0003c0030f0031
noncomputable def c597S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c597t⟩
theorem c597t_closed : every (GhostNGram.checkLocal c597M c597S 1) c597t.values = true := by
  decide +kernel
noncomputable def c597 : VerifiedNonhalting4 := ⟨c597M,
  GhostNGram.check_neverHalts c597M c597S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c597t_closed)⟩
noncomputable def c598M : Machine 4 := unpackMachine4 127829427
noncomputable def c598t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c330f4c3203f80fc0003c0030f0031
noncomputable def c598S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c598t⟩
theorem c598t_closed : every (GhostNGram.checkLocal c598M c598S 1) c598t.values = true := by
  decide +kernel
noncomputable def c598 : VerifiedNonhalting4 := ⟨c598M,
  GhostNGram.check_neverHalts c598M c598S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c598t_closed)⟩
noncomputable def c599M : Machine 4 := unpackMachine4 127701447
noncomputable def c599t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcf0cfc303fb0fe0f0f03130370fc00000fc00c4c32
noncomputable def c599S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c599t⟩
theorem c599t_closed : every (GhostNGram.checkLocal c599M c599S 1) c599t.values = true := by
  decide +kernel
noncomputable def c599 : VerifiedNonhalting4 := ⟨c599M,
  GhostNGram.check_neverHalts c599M c599S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c599t_closed)⟩
noncomputable def c600M : Machine 4 := unpackMachine4 127717447
noncomputable def c600t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33c33f0f00303fb0fe0f0f03130370fc00000fc00c4c32
noncomputable def c600S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c600t⟩
theorem c600t_closed : every (GhostNGram.checkLocal c600M c600S 1) c600t.values = true := by
  decide +kernel
noncomputable def c600 : VerifiedNonhalting4 := ⟨c600M,
  GhostNGram.check_neverHalts c600M c600S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c600t_closed)⟩
noncomputable def c601M : Machine 4 := unpackMachine4 127741447
noncomputable def c601t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cc3203f800d00000fc00c4c0d
noncomputable def c601S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c601t⟩
theorem c601t_closed : every (GhostNGram.checkLocal c601M c601S 1) c601t.values = true := by
  decide +kernel
noncomputable def c601 : VerifiedNonhalting4 := ⟨c601M,
  GhostNGram.check_neverHalts c601M c601S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c601t_closed)⟩
noncomputable def c602M : Machine 4 := unpackMachine4 127773447
noncomputable def c602t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cc3203f80310003c0003f0c3d
noncomputable def c602S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c602t⟩
theorem c602t_closed : every (GhostNGram.checkLocal c602M c602S 1) c602t.values = true := by
  decide +kernel
noncomputable def c602 : VerifiedNonhalting4 := ⟨c602M,
  GhostNGram.check_neverHalts c602M c602S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c602t_closed)⟩
noncomputable def c603M : Machine 4 := unpackMachine4 127813447
noncomputable def c603t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3c330c80fe00c400003f0c3d
noncomputable def c603S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c603t⟩
theorem c603t_closed : every (GhostNGram.checkLocal c603M c603S 1) c603t.values = true := by
  decide +kernel
noncomputable def c603 : VerifiedNonhalting4 := ⟨c603M,
  GhostNGram.check_neverHalts c603M c603S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c603t_closed)⟩
noncomputable def c604M : Machine 4 := unpackMachine4 127829447
noncomputable def c604t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3c330c80fe00c400003f0c3d
noncomputable def c604S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c604t⟩
theorem c604t_closed : every (GhostNGram.checkLocal c604M c604S 1) c604t.values = true := by
  decide +kernel
noncomputable def c604 : VerifiedNonhalting4 := ⟨c604M,
  GhostNGram.check_neverHalts c604M c604S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c604t_closed)⟩
noncomputable def c605M : Machine 4 := unpackMachine4 2687685487
noncomputable def c605t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f0cc0fc3f83c3cf0f03130cb0fc00000fc00c40fe
noncomputable def c605S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c605t⟩
theorem c605t_closed : every (GhostNGram.checkLocal c605M c605S 1) c605t.values = true := by
  decide +kernel
noncomputable def c605 : VerifiedNonhalting4 := ⟨c605M,
  GhostNGram.check_neverHalts c605M c605S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c605t_closed)⟩
noncomputable def c606M : Machine 4 := unpackMachine4 7807685487
noncomputable def c606tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xfcc430320c0c40cfc000c40c31030f0cfc0000f00f0000000c00030f0000fc
noncomputable def c606tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf3c0fcf0c03c3f0300f0c3f0f0fff830fe033f8fff20fcc8f3f2003f83003
noncomputable def c606t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61490) c606tl c606tr
noncomputable def c606S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 2 3 2 0xc0), c606t⟩
theorem c606tl_closed : every (GhostNGram.checkLocal c606M c606S 2) c606tl.values = true := by
  decide +kernel
theorem c606tr_closed : every (GhostNGram.checkLocal c606M c606S 2) c606tr.values = true := by
  decide +kernel
theorem c606t_closed : every (GhostNGram.checkLocal c606M c606S 2) c606t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61490) c606tl c606tr (by decide +kernel) c606tl_closed c606tr_closed
noncomputable def c606 : VerifiedNonhalting4 := ⟨c606M,
  GhostNGram.check_neverHalts c606M c606S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c606t_closed)⟩
noncomputable def c607M : Machine 4 := unpackMachine4 20607685487
noncomputable def c607t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc3f03f83c300c400003f0c32
noncomputable def c607S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c607t⟩
theorem c607t_closed : every (GhostNGram.checkLocal c607M c607S 1) c607t.values = true := by
  decide +kernel
noncomputable def c607 : VerifiedNonhalting4 := ⟨c607M,
  GhostNGram.check_neverHalts c607M c607S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c607t_closed)⟩
noncomputable def c608M : Machine 4 := unpackMachine4 191693247
noncomputable def c608t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3c330c80fe00c400000300cd
noncomputable def c608S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c608t⟩
theorem c608t_closed : every (GhostNGram.checkLocal c608M c608S 1) c608t.values = true := by
  decide +kernel
noncomputable def c608 : VerifiedNonhalting4 := ⟨c608M,
  GhostNGram.check_neverHalts c608M c608S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c608t_closed)⟩
noncomputable def c609M : Machine 4 := unpackMachine4 191693287
noncomputable def c609t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0c0fe000c0cd000000c00c4c32
noncomputable def c609S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c609t⟩
theorem c609t_closed : every (GhostNGram.checkLocal c609M c609S 1) c609t.values = true := by
  decide +kernel
noncomputable def c609 : VerifiedNonhalting4 := ⟨c609M,
  GhostNGram.check_neverHalts c609M c609S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c609t_closed)⟩
noncomputable def c610M : Machine 4 := unpackMachine4 191693387
noncomputable def c610t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0c0fe000c0cd000000c00c4c32
noncomputable def c610S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c610t⟩
theorem c610t_closed : every (GhostNGram.checkLocal c610M c610S 1) c610t.values = true := by
  decide +kernel
noncomputable def c610 : VerifiedNonhalting4 := ⟨c610M,
  GhostNGram.check_neverHalts c610M c610S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c610t_closed)⟩
noncomputable def c611M : Machine 4 := unpackMachine4 191693427
noncomputable def c611t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c30334c3203f80310000c0000f000d
noncomputable def c611S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c611t⟩
theorem c611t_closed : every (GhostNGram.checkLocal c611M c611S 1) c611t.values = true := by
  decide +kernel
noncomputable def c611 : VerifiedNonhalting4 := ⟨c611M,
  GhostNGram.check_neverHalts c611M c611S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c611t_closed)⟩
noncomputable def c612M : Machine 4 := unpackMachine4 191693467
noncomputable def c612t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3c330c80fe00c400000f00cd
noncomputable def c612S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c612t⟩
theorem c612t_closed : every (GhostNGram.checkLocal c612M c612S 1) c612t.values = true := by
  decide +kernel
noncomputable def c612 : VerifiedNonhalting4 := ⟨c612M,
  GhostNGram.check_neverHalts c612M c612S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c612t_closed)⟩
noncomputable def c613M : Machine 4 := unpackMachine4 191693487
noncomputable def c613t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33c33f0cc0303fb0fe0f0c0cdc334031000003cc0c4c32
noncomputable def c613S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c613t⟩
theorem c613t_closed : every (GhostNGram.checkLocal c613M c613S 1) c613t.values = true := by
  decide +kernel
noncomputable def c613 : VerifiedNonhalting4 := ⟨c613M,
  GhostNGram.check_neverHalts c613M c613S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c613t_closed)⟩
noncomputable def c614M : Machine 4 := unpackMachine4 191701207
noncomputable def c614t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3c330c80fe003400000c40cd
noncomputable def c614S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c614t⟩
theorem c614t_closed : every (GhostNGram.checkLocal c614M c614S 1) c614t.values = true := by
  decide +kernel
noncomputable def c614 : VerifiedNonhalting4 := ⟨c614M,
  GhostNGram.check_neverHalts c614M c614S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c614t_closed)⟩
noncomputable def c615M : Machine 4 := unpackMachine4 1471717207
noncomputable def c615t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xf03f83c3033400000c4c32
noncomputable def c615S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c615t⟩
theorem c615t_closed : every (GhostNGram.checkLocal c615M c615S 1) c615t.values = true := by
  decide +kernel
noncomputable def c615 : VerifiedNonhalting4 := ⟨c615M,
  GhostNGram.check_neverHalts c615M c615S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c615t_closed)⟩
noncomputable def c616M : Machine 4 := unpackMachine4 14271717207
noncomputable def c616t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc0fe000c3c300340cd0000c0000c4c32
noncomputable def c616S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c616t⟩
theorem c616t_closed : every (GhostNGram.checkLocal c616M c616S 1) c616t.values = true := by
  decide +kernel
noncomputable def c616 : VerifiedNonhalting4 := ⟨c616M,
  GhostNGram.check_neverHalts c616M c616S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c616t_closed)⟩
noncomputable def c617M : Machine 4 := unpackMachine4 191773247
noncomputable def c617t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcf0cfc303fb0fe0f0c0fdc3f40310000c0cc0c4c32
noncomputable def c617S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c617t⟩
theorem c617t_closed : every (GhostNGram.checkLocal c617M c617S 1) c617t.values = true := by
  decide +kernel
noncomputable def c617 : VerifiedNonhalting4 := ⟨c617M,
  GhostNGram.check_neverHalts c617M c617S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c617t_closed)⟩
noncomputable def c618M : Machine 4 := unpackMachine4 191773267
noncomputable def c618tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3f43fd00f703d03f4fcc00c4c0c0000c003333031
noncomputable def c618tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcf0cfc3cff8cc30f0c0fec3f8cf2c0c8c32c0f83fe
noncomputable def c618t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c618tl c618tr
noncomputable def c618S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c618t⟩
theorem c618tl_closed : every (GhostNGram.checkLocal c618M c618S 1) c618tl.values = true := by
  decide +kernel
theorem c618tr_closed : every (GhostNGram.checkLocal c618M c618S 1) c618tr.values = true := by
  decide +kernel
theorem c618t_closed : every (GhostNGram.checkLocal c618M c618S 1) c618t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c618tl c618tr (by decide +kernel) c618tl_closed c618tr_closed
noncomputable def c618 : VerifiedNonhalting4 := ⟨c618M,
  GhostNGram.check_neverHalts c618M c618S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c618t_closed)⟩
noncomputable def c619M : Machine 4 := unpackMachine4 191773287
noncomputable def c619t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33c33f0f00303fb0fe0f0c0fdc3f40310000c0cc0c4c32
noncomputable def c619S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c619t⟩
theorem c619t_closed : every (GhostNGram.checkLocal c619M c619S 1) c619t.values = true := by
  decide +kernel
noncomputable def c619 : VerifiedNonhalting4 := ⟨c619M,
  GhostNGram.check_neverHalts c619M c619S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c619t_closed)⟩
noncomputable def c620M : Machine 4 := unpackMachine4 191773487
noncomputable def c620t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f0ffc30f0f0fef00f3c330c80fdc3f40310000c3cc0c40fe
noncomputable def c620S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c620t⟩
theorem c620t_closed : every (GhostNGram.checkLocal c620M c620S 1) c620t.values = true := by
  decide +kernel
noncomputable def c620 : VerifiedNonhalting4 := ⟨c620M,
  GhostNGram.check_neverHalts c620M c620S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c620t_closed)⟩
noncomputable def c621M : Machine 4 := unpackMachine4 14271797207
noncomputable def c621tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3f7c3d03f70310003c0000c4c3d
noncomputable def c621tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fcfc3ff0c3c303fb0fef00f3c3
noncomputable def c621t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c621tl c621tr
noncomputable def c621S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c621t⟩
theorem c621tl_closed : every (GhostNGram.checkLocal c621M c621S 1) c621tl.values = true := by
  decide +kernel
theorem c621tr_closed : every (GhostNGram.checkLocal c621M c621S 1) c621tr.values = true := by
  decide +kernel
theorem c621t_closed : every (GhostNGram.checkLocal c621M c621S 1) c621t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c621tl c621tr (by decide +kernel) c621tl_closed c621tr_closed
noncomputable def c621 : VerifiedNonhalting4 := ⟨c621M,
  GhostNGram.check_neverHalts c621M c621S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c621t_closed)⟩
noncomputable def c622M : Machine 4 := unpackMachine4 1599685247
noncomputable def c622t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xcf03f83c300c40000030c32
noncomputable def c622S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c622t⟩
theorem c622t_closed : every (GhostNGram.checkLocal c622M c622S 1) c622t.values = true := by
  decide +kernel
noncomputable def c622 : VerifiedNonhalting4 := ⟨c622M,
  GhostNGram.check_neverHalts c622M c622S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c622t_closed)⟩
noncomputable def c623M : Machine 4 := unpackMachine4 2879693207
noncomputable def c623t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xcf03f83c3003400000c4c32
noncomputable def c623S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c623t⟩
theorem c623t_closed : every (GhostNGram.checkLocal c623M c623S 1) c623t.values = true := by
  decide +kernel
noncomputable def c623 : VerifiedNonhalting4 := ⟨c623M,
  GhostNGram.check_neverHalts c623M c623S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c623t_closed)⟩
noncomputable def c624M : Machine 4 := unpackMachine4 2879773207
noncomputable def c624t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c0fe0f0c03d0000c0000c4c32
noncomputable def c624S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c624t⟩
theorem c624t_closed : every (GhostNGram.checkLocal c624M c624S 1) c624t.values = true := by
  decide +kernel
noncomputable def c624 : VerifiedNonhalting4 := ⟨c624M,
  GhostNGram.check_neverHalts c624M c624S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c624t_closed)⟩
noncomputable def c625M : Machine 4 := unpackMachine4 14399685227
noncomputable def c625tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0cb03130c4c323030ccc0003000c030031
noncomputable def c625tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33ff03ff0ff0fff3c3c3f8cfe0f0cfc3
noncomputable def c625t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c625tl c625tr
noncomputable def c625S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c625t⟩
theorem c625tl_closed : every (GhostNGram.checkLocal c625M c625S 1) c625tl.values = true := by
  decide +kernel
theorem c625tr_closed : every (GhostNGram.checkLocal c625M c625S 1) c625tr.values = true := by
  decide +kernel
theorem c625t_closed : every (GhostNGram.checkLocal c625M c625S 1) c625t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c625tl c625tr (by decide +kernel) c625tl_closed c625tr_closed
noncomputable def c625 : VerifiedNonhalting4 := ⟨c625M,
  GhostNGram.check_neverHalts c625M c625S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c625t_closed)⟩
noncomputable def c626M : Machine 4 := unpackMachine4 14399685247
noncomputable def c626t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ff0ff0f0f3c33f0cc3203f80310000c0cc0c70fe
noncomputable def c626S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c626t⟩
theorem c626t_closed : every (GhostNGram.checkLocal c626M c626S 1) c626t.values = true := by
  decide +kernel
noncomputable def c626 : VerifiedNonhalting4 := ⟨c626M,
  GhostNGram.check_neverHalts c626M c626S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c626t_closed)⟩
noncomputable def c627M : Machine 4 := unpackMachine4 14399685287
noncomputable def c627t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ff0ffcf0f0030f0cfc3c3f8c3203f80310000c0cc0c4003
noncomputable def c627S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c627t⟩
theorem c627t_closed : every (GhostNGram.checkLocal c627M c627S 1) c627t.values = true := by
  decide +kernel
noncomputable def c627 : VerifiedNonhalting4 := ⟨c627M,
  GhostNGram.check_neverHalts c627M c627S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c627t_closed)⟩
noncomputable def c628M : Machine 4 := unpackMachine4 14399685327
noncomputable def c628t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc0fe0f0c031000000c3030c32
noncomputable def c628S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c628t⟩
theorem c628t_closed : every (GhostNGram.checkLocal c628M c628S 1) c628t.values = true := by
  decide +kernel
noncomputable def c628 : VerifiedNonhalting4 := ⟨c628M,
  GhostNGram.check_neverHalts c628M c628S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c628t_closed)⟩
noncomputable def c629M : Machine 4 := unpackMachine4 14399685467
noncomputable def c629tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3e00c4c32f0c8cfc0000c3cf0f3cfc
noncomputable def c629tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3fc3ff3ffc0ff33fbcfe0f0ccff
noncomputable def c629t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c629tl c629tr
noncomputable def c629S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c629t⟩
theorem c629tl_closed : every (GhostNGram.checkLocal c629M c629S 1) c629tl.values = true := by
  decide +kernel
theorem c629tr_closed : every (GhostNGram.checkLocal c629M c629S 1) c629tr.values = true := by
  decide +kernel
theorem c629t_closed : every (GhostNGram.checkLocal c629M c629S 1) c629t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c629tl c629tr (by decide +kernel) c629tl_closed c629tr_closed
noncomputable def c629 : VerifiedNonhalting4 := ⟨c629M,
  GhostNGram.check_neverHalts c629M c629S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c629t_closed)⟩
noncomputable def c630M : Machine 4 := unpackMachine4 14399685487
noncomputable def c630t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3fffc303ff3c3f00c3c33f0c00303fb0fec0c400030f003130cb003
noncomputable def c630S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c630t⟩
theorem c630t_closed : every (GhostNGram.checkLocal c630M c630S 1) c630t.values = true := by
  decide +kernel
noncomputable def c630 : VerifiedNonhalting4 := ⟨c630M,
  GhostNGram.check_neverHalts c630M c630S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c630t_closed)⟩
noncomputable def c631M : Machine 4 := unpackMachine4 14399685527
noncomputable def c631tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc43fc3ff00fc00003c030f0cfc
noncomputable def c631tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffc3c303fc0fe30c8cf23fc83fe
noncomputable def c631t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c631tl c631tr
noncomputable def c631S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c631t⟩
theorem c631tl_closed : every (GhostNGram.checkLocal c631M c631S 1) c631tl.values = true := by
  decide +kernel
theorem c631tr_closed : every (GhostNGram.checkLocal c631M c631S 1) c631tr.values = true := by
  decide +kernel
theorem c631t_closed : every (GhostNGram.checkLocal c631M c631S 1) c631t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c631tl c631tr (by decide +kernel) c631tl_closed c631tr_closed
noncomputable def c631 : VerifiedNonhalting4 := ⟨c631M,
  GhostNGram.check_neverHalts c631M c631S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c631t_closed)⟩
noncomputable def c632M : Machine 4 := unpackMachine4 14399685567
noncomputable def c632t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xff03f83c300c400030f0c32
noncomputable def c632S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c632t⟩
theorem c632t_closed : every (GhostNGram.checkLocal c632M c632S 1) c632t.values = true := by
  decide +kernel
noncomputable def c632 : VerifiedNonhalting4 := ⟨c632M,
  GhostNGram.check_neverHalts c632M c632S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c632t_closed)⟩
noncomputable def c633M : Machine 4 := unpackMachine4 14399685587
noncomputable def c633t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xff03f83c300c400030f0c32
noncomputable def c633S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c633t⟩
theorem c633t_closed : every (GhostNGram.checkLocal c633M c633S 1) c633t.values = true := by
  decide +kernel
noncomputable def c633 : VerifiedNonhalting4 := ⟨c633M,
  GhostNGram.check_neverHalts c633M c633S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c633t_closed)⟩
noncomputable def c634M : Machine 4 := unpackMachine4 15679773207
noncomputable def c634t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc0fe0f0cc3d0003c0000c4c32
noncomputable def c634S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c634t⟩
theorem c634t_closed : every (GhostNGram.checkLocal c634M c634S 1) c634t.values = true := by
  decide +kernel
noncomputable def c634 : VerifiedNonhalting4 := ⟨c634M,
  GhostNGram.check_neverHalts c634M c634S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c634t_closed)⟩
noncomputable def c635M : Machine 4 := unpackMachine4 767685227
noncomputable def c635t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xff3ffcc3f303fb0fecfcc031c0c4ccc000300cf330c32
noncomputable def c635S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c635t⟩
theorem c635t_closed : every (GhostNGram.checkLocal c635M c635S 1) c635t.values = true := by
  decide +kernel
noncomputable def c635 : VerifiedNonhalting4 := ⟨c635M,
  GhostNGram.check_neverHalts c635M c635S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c635t_closed)⟩
noncomputable def c636M : Machine 4 := unpackMachine4 767693247
noncomputable def c636t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xff3ffcc3f303fb0fecfcf031c037ccc0000ccc00c4c32
noncomputable def c636S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c636t⟩
theorem c636t_closed : every (GhostNGram.checkLocal c636M c636S 1) c636t.values = true := by
  decide +kernel
noncomputable def c636 : VerifiedNonhalting4 := ⟨c636M,
  GhostNGram.check_neverHalts c636M c636S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c636t_closed)⟩
noncomputable def c637M : Machine 4 := unpackMachine4 767701247
noncomputable def c637t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xff3ffcc3f303fb0fecfcf031c037ccc0000ccc00c4c32
noncomputable def c637S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c637t⟩
theorem c637t_closed : every (GhostNGram.checkLocal c637M c637S 1) c637t.values = true := by
  decide +kernel
noncomputable def c637 : VerifiedNonhalting4 := ⟨c637M,
  GhostNGram.check_neverHalts c637M c637S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c637t_closed)⟩
noncomputable def c638M : Machine 4 := unpackMachine4 767709247
noncomputable def c638tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2281025e79b75d12f79e6dd747bde79b75d1faa8007d6400000000400004800bd444eaa001f5900049e6dd74
noncomputable def c638tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x1e6dea6aeac0000e08002800058a0000002e259efd00f3b3502740002cb409d00f3b354bf403cecd53ab0000382
noncomputable def c638tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3667096767261) c638tll c638tlr
noncomputable def c638trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x1faa80f36ead574001e76800480f36ea4eaa03cdba9efd1e6ded67eac001f33809d1e6ded64bf479b7b5809d00079da
noncomputable def c638trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x7bdf36f5fac097cdbd7eb4bdf36f5fadefd00f9adb000136f520c09d00f9adb4bf403e6b6c004cdbd7eb
noncomputable def c638tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1512579) c638trl c638trr
noncomputable def c638t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1351572552910) c638tl c638tr
noncomputable def c638S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0xf33cda002c0038000), (unpackWindows 11 3 5 0x1aae9efd25fa0274fd553aabdef4bde04bc0048000), c638t⟩
theorem c638tll_closed : every (GhostNGram.checkLocal c638M c638S 2) c638tll.values = true := by
  decide +kernel
theorem c638tlr_closed : every (GhostNGram.checkLocal c638M c638S 2) c638tlr.values = true := by
  decide +kernel
theorem c638tl_closed : every (GhostNGram.checkLocal c638M c638S 2) c638tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3667096767261) c638tll c638tlr (by decide +kernel) c638tll_closed c638tlr_closed
theorem c638trl_closed : every (GhostNGram.checkLocal c638M c638S 2) c638trl.values = true := by
  decide +kernel
theorem c638trr_closed : every (GhostNGram.checkLocal c638M c638S 2) c638trr.values = true := by
  decide +kernel
theorem c638tr_closed : every (GhostNGram.checkLocal c638M c638S 2) c638tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1512579) c638trl c638trr (by decide +kernel) c638trl_closed c638trr_closed
theorem c638t_closed : every (GhostNGram.checkLocal c638M c638S 2) c638t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1351572552910) c638tl c638tr (by decide +kernel) c638tl_closed c638tr_closed
noncomputable def c638 : VerifiedNonhalting4 := ⟨c638M,
  GhostNGram.check_neverHalts c638M c638S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c638t_closed)⟩
noncomputable def c639M : Machine 4 := unpackMachine4 767717247
noncomputable def c639t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffcf3f33fcc03303fb0fe0fcf00dc0c400df3300003000ccc00c4c32
noncomputable def c639S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c639t⟩
theorem c639t_closed : every (GhostNGram.checkLocal c639M c639S 1) c639t.values = true := by
  decide +kernel
noncomputable def c639 : VerifiedNonhalting4 := ⟨c639M,
  GhostNGram.check_neverHalts c639M c639S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c639t_closed)⟩
noncomputable def c640M : Machine 4 := unpackMachine4 767733247
noncomputable def c640t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3c034c3203f80310000c00333000d
noncomputable def c640S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c640t⟩
theorem c640t_closed : every (GhostNGram.checkLocal c640M c640S 1) c640t.values = true := by
  decide +kernel
noncomputable def c640 : VerifiedNonhalting4 := ⟨c640M,
  GhostNGram.check_neverHalts c640M c640S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c640t_closed)⟩
noncomputable def c641M : Machine 4 := unpackMachine4 767749247
noncomputable def c641t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3f330c80fe00c4000333300d
noncomputable def c641S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c641t⟩
theorem c641t_closed : every (GhostNGram.checkLocal c641M c641S 1) c641t.values = true := by
  decide +kernel
noncomputable def c641 : VerifiedNonhalting4 := ⟨c641M,
  GhostNGram.check_neverHalts c641M c641S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c641t_closed)⟩
noncomputable def c642M : Machine 4 := unpackMachine4 767773247
noncomputable def c642t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff3cfccff3c3f8c3203f83f300f4031c0c4ccc0000c00f33303d
noncomputable def c642S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c642t⟩
theorem c642t_closed : every (GhostNGram.checkLocal c642M c642S 1) c642t.values = true := by
  decide +kernel
noncomputable def c642 : VerifiedNonhalting4 := ⟨c642M,
  GhostNGram.check_neverHalts c642M c642S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c642t_closed)⟩
noncomputable def c643M : Machine 4 := unpackMachine4 767789247
noncomputable def c643t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xff3ffcc3f303fb0fecfcf031c0f7ccc0000ccc00c4c32
noncomputable def c643S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c643t⟩
theorem c643t_closed : every (GhostNGram.checkLocal c643M c643S 1) c643t.values = true := by
  decide +kernel
noncomputable def c643 : VerifiedNonhalting4 := ⟨c643M,
  GhostNGram.check_neverHalts c643M c643S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c643t_closed)⟩
noncomputable def c644M : Machine 4 := unpackMachine4 767797247
noncomputable def c644tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3dc0c703d30f7ccc0003c003330031
noncomputable def c644tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcf3f33fcfc3303fb0fe30cc3f3
noncomputable def c644t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c644tl c644tr
noncomputable def c644S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c644t⟩
theorem c644tl_closed : every (GhostNGram.checkLocal c644M c644S 1) c644tl.values = true := by
  decide +kernel
theorem c644tr_closed : every (GhostNGram.checkLocal c644M c644S 1) c644tr.values = true := by
  decide +kernel
theorem c644t_closed : every (GhostNGram.checkLocal c644M c644S 1) c644t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c644tl c644tr (by decide +kernel) c644tl_closed c644tr_closed
noncomputable def c644 : VerifiedNonhalting4 := ⟨c644M,
  GhostNGram.check_neverHalts c644M c644S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c644t_closed)⟩
noncomputable def c645M : Machine 4 := unpackMachine4 767813247
noncomputable def c645tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf40310cc703d3f00ccc00000c03300fcc
noncomputable def c645tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f33fc80fe0ff8f32c3f73fd30c8cf2
noncomputable def c645t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13117) c645tl c645tr
noncomputable def c645S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c645t⟩
theorem c645tl_closed : every (GhostNGram.checkLocal c645M c645S 1) c645tl.values = true := by
  decide +kernel
theorem c645tr_closed : every (GhostNGram.checkLocal c645M c645S 1) c645tr.values = true := by
  decide +kernel
theorem c645t_closed : every (GhostNGram.checkLocal c645M c645S 1) c645t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13117) c645tl c645tr (by decide +kernel) c645tl_closed c645tr_closed
noncomputable def c645 : VerifiedNonhalting4 := ⟨c645M,
  GhostNGram.check_neverHalts c645M c645S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c645t_closed)⟩
noncomputable def c646M : Machine 4 := unpackMachine4 767829247
noncomputable def c646t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3fe0fccff230c8cf203fb03dc3f4fcc0000ccc00c73fd
noncomputable def c646S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c646t⟩
theorem c646t_closed : every (GhostNGram.checkLocal c646M c646S 1) c646t.values = true := by
  decide +kernel
noncomputable def c646 : VerifiedNonhalting4 := ⟨c646M,
  GhostNGram.check_neverHalts c646M c646S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c646t_closed)⟩
noncomputable def c647M : Machine 4 := unpackMachine4 767837247
noncomputable def c647t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffcf3f33fcfcf3c3f8cf30fccc32c0c703df330000f030ccc00c40fe
noncomputable def c647S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c647t⟩
theorem c647t_closed : every (GhostNGram.checkLocal c647M c647S 1) c647t.values = true := by
  decide +kernel
noncomputable def c647 : VerifiedNonhalting4 := ⟨c647M,
  GhostNGram.check_neverHalts c647M c647S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c647t_closed)⟩
noncomputable def c648M : Machine 4 := unpackMachine4 8447685267
noncomputable def c648tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfccfc30cccf33030c0000300f030f0c
noncomputable def c648tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf203cb0f233cb33200c703230c8f32
noncomputable def c648tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16332) c648tll c648tlr
noncomputable def c648trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33fe03fb0fe0ffb03ecfc8ff2ffcb33e
noncomputable def c648trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcfffcc3cf3f3c3f3fff8cf3f3ccff3
noncomputable def c648tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4094) c648trl c648trr
noncomputable def c648t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c648tl c648tr
noncomputable def c648S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c648t⟩
theorem c648tll_closed : every (GhostNGram.checkLocal c648M c648S 1) c648tll.values = true := by
  decide +kernel
theorem c648tlr_closed : every (GhostNGram.checkLocal c648M c648S 1) c648tlr.values = true := by
  decide +kernel
theorem c648tl_closed : every (GhostNGram.checkLocal c648M c648S 1) c648tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16332) c648tll c648tlr (by decide +kernel) c648tll_closed c648tlr_closed
theorem c648trl_closed : every (GhostNGram.checkLocal c648M c648S 1) c648trl.values = true := by
  decide +kernel
theorem c648trr_closed : every (GhostNGram.checkLocal c648M c648S 1) c648trr.values = true := by
  decide +kernel
theorem c648tr_closed : every (GhostNGram.checkLocal c648M c648S 1) c648tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4094) c648trl c648trr (by decide +kernel) c648trl_closed c648trr_closed
theorem c648t_closed : every (GhostNGram.checkLocal c648M c648S 1) c648t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c648tl c648tr (by decide +kernel) c648tl_closed c648tr_closed
noncomputable def c648 : VerifiedNonhalting4 := ⟨c648M,
  GhostNGram.check_neverHalts c648M c648S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c648t_closed)⟩
noncomputable def c649M : Machine 4 := unpackMachine4 21247685267
noncomputable def c649tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xff233cbcf2c0c80310cc4c323f33ccc0f33c0c00003c03333fcc
noncomputable def c649tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ffffffffcc3f33fcc3ff33ccffefff83fe03fb0fecffbcf3
noncomputable def c649t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12350) c649tl c649tr
noncomputable def c649S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c649t⟩
theorem c649tl_closed : every (GhostNGram.checkLocal c649M c649S 1) c649tl.values = true := by
  decide +kernel
theorem c649tr_closed : every (GhostNGram.checkLocal c649M c649S 1) c649tr.values = true := by
  decide +kernel
theorem c649t_closed : every (GhostNGram.checkLocal c649M c649S 1) c649t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12350) c649tl c649tr (by decide +kernel) c649tl_closed c649tr_closed
noncomputable def c649 : VerifiedNonhalting4 := ⟨c649M,
  GhostNGram.check_neverHalts c649M c649S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c649t_closed)⟩
noncomputable def c650M : Machine 4 := unpackMachine4 22527685267
noncomputable def c650t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xfff0c3cc03f30cff8c03e003f83ffe0c0c80ff1f00c830cc00000f00c000c4f0f2
noncomputable def c650S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c650t⟩
theorem c650t_closed : every (GhostNGram.checkLocal c650M c650S 2) c650t.values = true := by
  decide +kernel
noncomputable def c650 : VerifiedNonhalting4 := ⟨c650M,
  GhostNGram.check_neverHalts c650M c650S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c650t_closed)⟩
noncomputable def c651M : Machine 4 := unpackMachine4 2047685287
noncomputable def c651t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ff3c03f3f3c3f83f33fcf03130cbccc0000ccc00c40fe
noncomputable def c651S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c651t⟩
theorem c651t_closed : every (GhostNGram.checkLocal c651M c651S 1) c651t.values = true := by
  decide +kernel
noncomputable def c651 : VerifiedNonhalting4 := ⟨c651M,
  GhostNGram.check_neverHalts c651M c651S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c651t_closed)⟩
noncomputable def c652M : Machine 4 := unpackMachine4 3327685287
noncomputable def c652t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ff3c03f3f3c3f83f33fcf03130cbccc0000ccc00c40fe
noncomputable def c652S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c652t⟩
theorem c652t_closed : every (GhostNGram.checkLocal c652M c652S 1) c652t.values = true := by
  decide +kernel
noncomputable def c652 : VerifiedNonhalting4 := ⟨c652M,
  GhostNGram.check_neverHalts c652M c652S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c652t_closed)⟩
noncomputable def c653M : Machine 4 := unpackMachine4 4607685287
noncomputable def c653tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2281025e7db6d912f79f6db647bde7db6d91f6e8007b4c00000000400004800bb444dba001ed300049f6db64
noncomputable def c653tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x1f6e80fb6dab76c001f74800480fb6da4dba03edb680001f6dca6eda80000e08002800058a0000002e25809b0007dd2
noncomputable def c653tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1334124217218) c653tll c653tlr
noncomputable def c653trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x9b00fba370001b6e520eddb0000a1f026c00028bdefb1f6dcf67da8001e7b809b1f6dcf64bec7db73d80000171483
noncomputable def c653trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x7bdfb6e5f6c097edb97db4bdfb6e5f6defb00f3ed37bec03ee8dc09b00f3ed34bec03cfb4c004edb97db
noncomputable def c653tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1304328911415) c653trl c653trr
noncomputable def c653t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1334124247534) c653tl c653tr
noncomputable def c653S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0xfb3eda002c0038000), (unpackWindows 11 3 5 0xfb7536edbb67bec97d809b3def4bde04bc0048000), c653t⟩
theorem c653tll_closed : every (GhostNGram.checkLocal c653M c653S 2) c653tll.values = true := by
  decide +kernel
theorem c653tlr_closed : every (GhostNGram.checkLocal c653M c653S 2) c653tlr.values = true := by
  decide +kernel
theorem c653tl_closed : every (GhostNGram.checkLocal c653M c653S 2) c653tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1334124217218) c653tll c653tlr (by decide +kernel) c653tll_closed c653tlr_closed
theorem c653trl_closed : every (GhostNGram.checkLocal c653M c653S 2) c653trl.values = true := by
  decide +kernel
theorem c653trr_closed : every (GhostNGram.checkLocal c653M c653S 2) c653trr.values = true := by
  decide +kernel
theorem c653tr_closed : every (GhostNGram.checkLocal c653M c653S 2) c653tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1304328911415) c653trl c653trr (by decide +kernel) c653trl_closed c653trr_closed
theorem c653t_closed : every (GhostNGram.checkLocal c653M c653S 2) c653t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1334124247534) c653tl c653tr (by decide +kernel) c653tl_closed c653tr_closed
noncomputable def c653 : VerifiedNonhalting4 := ⟨c653M,
  GhostNGram.check_neverHalts c653M c653S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c653t_closed)⟩
noncomputable def c654M : Machine 4 := unpackMachine4 9727685287
noncomputable def c654tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf2f3c8f3130cbc3200c4c310000ccc3f30331
noncomputable def c654tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf3f00fc33c3cf0ff8ffeffc80fe33f83f3
noncomputable def c654t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c654tl c654tr
noncomputable def c654S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c654t⟩
theorem c654tl_closed : every (GhostNGram.checkLocal c654M c654S 1) c654tl.values = true := by
  decide +kernel
theorem c654tr_closed : every (GhostNGram.checkLocal c654M c654S 1) c654tr.values = true := by
  decide +kernel
theorem c654t_closed : every (GhostNGram.checkLocal c654M c654S 1) c654t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c654tl c654tr (by decide +kernel) c654tl_closed c654tr_closed
noncomputable def c654 : VerifiedNonhalting4 := ⟨c654M,
  GhostNGram.check_neverHalts c654M c654S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c654t_closed)⟩
noncomputable def c655M : Machine 4 := unpackMachine4 11007685287
noncomputable def c655t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x300f03f83f300c40003330c32
noncomputable def c655S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c655t⟩
theorem c655t_closed : every (GhostNGram.checkLocal c655M c655S 1) c655t.values = true := by
  decide +kernel
noncomputable def c655 : VerifiedNonhalting4 := ⟨c655M,
  GhostNGram.check_neverHalts c655M c655S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c655t_closed)⟩
noncomputable def c656M : Machine 4 := unpackMachine4 17407685287
noncomputable def c656t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ff3c0ff3f3c3f83f33fcf03130cbccc0000ccc00c40fe
noncomputable def c656S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c656t⟩
theorem c656t_closed : every (GhostNGram.checkLocal c656M c656S 1) c656t.values = true := by
  decide +kernel
noncomputable def c656 : VerifiedNonhalting4 := ⟨c656M,
  GhostNGram.check_neverHalts c656M c656S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c656t_closed)⟩
noncomputable def c657M : Machine 4 := unpackMachine4 23807685287
noncomputable def c657t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30ffcffc3f303f83fec0fcc3233c8fcc0000ccc00c4ff2
noncomputable def c657S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c657t⟩
theorem c657t_closed : every (GhostNGram.checkLocal c657M c657S 1) c657t.values = true := by
  decide +kernel
noncomputable def c657 : VerifiedNonhalting4 := ⟨c657M,
  GhostNGram.check_neverHalts c657M c657S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c657t_closed)⟩
noncomputable def c658M : Machine 4 := unpackMachine4 767701427
noncomputable def c658t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffcf3f33fcf0fe30c80fe0fccc0d00c703133f0000f003c3cf3f3c0d
noncomputable def c658S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c658t⟩
theorem c658t_closed : every (GhostNGram.checkLocal c658M c658S 1) c658t.values = true := by
  decide +kernel
noncomputable def c658 : VerifiedNonhalting4 := ⟨c658M,
  GhostNGram.check_neverHalts c658M c658S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c658t_closed)⟩
noncomputable def c659M : Machine 4 := unpackMachine4 767733427
noncomputable def c659t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f83f3f03400d3034c3233f0c3cf0f3c000000c0000f0031
noncomputable def c659S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c659t⟩
theorem c659t_closed : every (GhostNGram.checkLocal c659M c659S 1) c659t.values = true := by
  decide +kernel
noncomputable def c659 : VerifiedNonhalting4 := ⟨c659M,
  GhostNGram.check_neverHalts c659M c659S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c659t_closed)⟩
noncomputable def c660M : Machine 4 := unpackMachine4 767741427
noncomputable def c660t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfe0fccc0df034c3233f00310003c00f0f000d
noncomputable def c660S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c660t⟩
theorem c660t_closed : every (GhostNGram.checkLocal c660M c660S 1) c660t.values = true := by
  decide +kernel
noncomputable def c660 : VerifiedNonhalting4 := ⟨c660M,
  GhostNGram.check_neverHalts c660M c660S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c660t_closed)⟩
noncomputable def c661M : Machine 4 := unpackMachine4 767813427
noncomputable def c661t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfe0fcfc3d00c4c3d30c80fc33f0c3c0003c00f0f3cfc
noncomputable def c661S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c661t⟩
theorem c661t_closed : every (GhostNGram.checkLocal c661M c661S 1) c661t.values = true := by
  decide +kernel
noncomputable def c661 : VerifiedNonhalting4 := ⟨c661M,
  GhostNGram.check_neverHalts c661M c661S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c661t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part064
