import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part185
noncomputable def c526M : Machine 4 := unpackMachine4 16195367297
noncomputable def c526t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3300fc0ce30083c20f38c3103c400c00c30300330cf1
noncomputable def c526S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c526t⟩
theorem c526t_closed : every (GhostNGram.checkLocal c526M c526S 1) c526t.values = true := by
  decide +kernel
noncomputable def c526 : VerifiedNonhalting4 := ⟨c526M,
  GhostNGram.check_neverHalts c526M c526S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c526t_closed)⟩
noncomputable def c527M : Machine 4 := unpackMachine4 16259367297
noncomputable def c527t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3300fc0ce00ccc3330c40f100c000c03303c2
noncomputable def c527S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c527t⟩
theorem c527t_closed : every (GhostNGram.checkLocal c527M c527S 1) c527t.values = true := by
  decide +kernel
noncomputable def c527 : VerifiedNonhalting4 := ⟨c527M,
  GhostNGram.check_neverHalts c527M c527S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c527t_closed)⟩
noncomputable def c528M : Machine 4 := unpackMachine4 16451367297
noncomputable def c528t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f0f080ce00ccc3100c000c03300f1
noncomputable def c528S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c528t⟩
theorem c528t_closed : every (GhostNGram.checkLocal c528M c528S 1) c528t.values = true := by
  decide +kernel
noncomputable def c528 : VerifiedNonhalting4 := ⟨c528M,
  GhostNGram.check_neverHalts c528M c528S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c528t_closed)⟩
noncomputable def c529M : Machine 4 := unpackMachine4 16515367297
noncomputable def c529t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc3c2033803330c40f100c000c03300c2
noncomputable def c529S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c529t⟩
theorem c529t_closed : every (GhostNGram.checkLocal c529M c529S 1) c529t.values = true := by
  decide +kernel
noncomputable def c529 : VerifiedNonhalting4 := ⟨c529M,
  GhostNGram.check_neverHalts c529M c529S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c529t_closed)⟩
noncomputable def c530M : Machine 4 := unpackMachine4 16579367297
noncomputable def c530t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3fcc003f000cc00f300fcc00f100f0800cc000c0000c0c0c400ce
noncomputable def c530S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 1 3 2 0x0), c530t⟩
theorem c530t_closed : every (GhostNGram.checkLocal c530M c530S 2) c530t.values = true := by
  decide +kernel
noncomputable def c530 : VerifiedNonhalting4 := ⟨c530M,
  GhostNGram.check_neverHalts c530M c530S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c530t_closed)⟩
noncomputable def c531M : Machine 4 := unpackMachine4 15366575297
noncomputable def c531t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc3c203380f100c00cc30c400d
noncomputable def c531S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c531t⟩
theorem c531t_closed : every (GhostNGram.checkLocal c531M c531S 1) c531t.values = true := by
  decide +kernel
noncomputable def c531 : VerifiedNonhalting4 := ⟨c531M,
  GhostNGram.check_neverHalts c531M c531S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c531t_closed)⟩
noncomputable def c532M : Machine 4 := unpackMachine4 15366591297
noncomputable def c532t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f00083c203380f100c00cc30c400d
noncomputable def c532S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c532t⟩
theorem c532t_closed : every (GhostNGram.checkLocal c532M c532S 1) c532t.values = true := by
  decide +kernel
noncomputable def c532 : VerifiedNonhalting4 := ⟨c532M,
  GhostNGram.check_neverHalts c532M c532S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c532t_closed)⟩
noncomputable def c533M : Machine 4 := unpackMachine4 15366615297
noncomputable def c533t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc3c203380f100c00cc30c400d
noncomputable def c533S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c533t⟩
theorem c533t_closed : every (GhostNGram.checkLocal c533M c533S 1) c533t.values = true := by
  decide +kernel
noncomputable def c533 : VerifiedNonhalting4 := ⟨c533M,
  GhostNGram.check_neverHalts c533M c533S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c533t_closed)⟩
noncomputable def c534M : Machine 4 := unpackMachine4 15366631297
noncomputable def c534t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f00083c203380f100c00cc30c400d
noncomputable def c534S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c534t⟩
theorem c534t_closed : every (GhostNGram.checkLocal c534M c534S 1) c534t.values = true := by
  decide +kernel
noncomputable def c534 : VerifiedNonhalting4 := ⟨c534M,
  GhostNGram.check_neverHalts c534M c534S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c534t_closed)⟩
noncomputable def c535M : Machine 4 := unpackMachine4 15366663297
noncomputable def c535t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc3c203380f100c00cc30c403d
noncomputable def c535S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c535t⟩
theorem c535t_closed : every (GhostNGram.checkLocal c535M c535S 1) c535t.values = true := by
  decide +kernel
noncomputable def c535 : VerifiedNonhalting4 := ⟨c535M,
  GhostNGram.check_neverHalts c535M c535S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c535t_closed)⟩
noncomputable def c536M : Machine 4 := unpackMachine4 15366695297
noncomputable def c536t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffc03f03fc3c233f4ffd033803d03c43f10f3003003c00cc30c4c3d
noncomputable def c536S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c536t⟩
theorem c536t_closed : every (GhostNGram.checkLocal c536M c536S 1) c536t.values = true := by
  decide +kernel
noncomputable def c536 : VerifiedNonhalting4 := ⟨c536M,
  GhostNGram.check_neverHalts c536M c536S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c536t_closed)⟩
noncomputable def c537M : Machine 4 := unpackMachine4 15366703297
noncomputable def c537t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc3c203380f100c00cc30c403d
noncomputable def c537S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c537t⟩
theorem c537t_closed : every (GhostNGram.checkLocal c537M c537S 1) c537t.values = true := by
  decide +kernel
noncomputable def c537 : VerifiedNonhalting4 := ⟨c537M,
  GhostNGram.check_neverHalts c537M c537S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c537t_closed)⟩
noncomputable def c538M : Machine 4 := unpackMachine4 15369767297
noncomputable def c538t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f0f0800e03380f100c00cc30c4002
noncomputable def c538S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c538t⟩
theorem c538t_closed : every (GhostNGram.checkLocal c538M c538S 1) c538t.values = true := by
  decide +kernel
noncomputable def c538 : VerifiedNonhalting4 := ⟨c538M,
  GhostNGram.check_neverHalts c538M c538S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c538t_closed)⟩
noncomputable def c539M : Machine 4 := unpackMachine4 15372967297
noncomputable def c539t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3f0f080ce30c403003300f1
noncomputable def c539S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c539t⟩
theorem c539t_closed : every (GhostNGram.checkLocal c539M c539S 1) c539t.values = true := by
  decide +kernel
noncomputable def c539 : VerifiedNonhalting4 := ⟨c539M,
  GhostNGram.check_neverHalts c539M c539S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c539t_closed)⟩
noncomputable def c540M : Machine 4 := unpackMachine4 15379367297
noncomputable def c540tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcf10c0c400f10c3c400cc000c0033003cc00ccc
noncomputable def c540tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf3f03f38003f00cfc00ce0cfc43ff100f0803ce
noncomputable def c540t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15601) c540tl c540tr
noncomputable def c540S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 1 3 2 0x0), c540t⟩
theorem c540tl_closed : every (GhostNGram.checkLocal c540M c540S 2) c540tl.values = true := by
  decide +kernel
theorem c540tr_closed : every (GhostNGram.checkLocal c540M c540S 2) c540tr.values = true := by
  decide +kernel
theorem c540t_closed : every (GhostNGram.checkLocal c540M c540S 2) c540t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15601) c540tl c540tr (by decide +kernel) c540tl_closed c540tr_closed
noncomputable def c540 : VerifiedNonhalting4 := ⟨c540M,
  GhostNGram.check_neverHalts c540M c540S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c540t_closed)⟩
noncomputable def c541M : Machine 4 := unpackMachine4 15446567297
noncomputable def c541t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc3000fc00ce0330803c20000c303100cc4030c000c0000c0033000f1
noncomputable def c541S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 1 3 2 0x0), c541t⟩
theorem c541t_closed : every (GhostNGram.checkLocal c541M c541S 2) c541t.values = true := by
  decide +kernel
noncomputable def c541 : VerifiedNonhalting4 := ⟨c541M,
  GhostNGram.check_neverHalts c541M c541S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c541t_closed)⟩
noncomputable def c542M : Machine 4 := unpackMachine4 15574567297
noncomputable def c542tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c4303100cc400cc000c0000c00c300031
noncomputable def c542tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc00030030c000e003080cc200f0800ce
noncomputable def c542t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 2) c542tl c542tr
noncomputable def c542S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 1 3 2 0x0), c542t⟩
theorem c542tl_closed : every (GhostNGram.checkLocal c542M c542S 2) c542tl.values = true := by
  decide +kernel
theorem c542tr_closed : every (GhostNGram.checkLocal c542M c542S 2) c542tr.values = true := by
  decide +kernel
theorem c542t_closed : every (GhostNGram.checkLocal c542M c542S 2) c542t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 2) c542tl c542tr (by decide +kernel) c542tl_closed c542tr_closed
noncomputable def c542 : VerifiedNonhalting4 := ⟨c542M,
  GhostNGram.check_neverHalts c542M c542S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c542t_closed)⟩
noncomputable def c543M : Machine 4 := unpackMachine4 15638567297
noncomputable def c543t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc3000fc0cc200f0800ce0c0c40331000c0030c0033000f1
noncomputable def c543S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 1 3 2 0x0), c543t⟩
theorem c543t_closed : every (GhostNGram.checkLocal c543M c543S 2) c543t.values = true := by
  decide +kernel
noncomputable def c543 : VerifiedNonhalting4 := ⟨c543M,
  GhostNGram.check_neverHalts c543M c543S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c543t_closed)⟩
noncomputable def c544M : Machine 4 := unpackMachine4 15766567297
noncomputable def c544tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x33c43cf1003c4033103cc430f1033300f0c003300f30000c0033000c303031
noncomputable def c544tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33f03cfc0fc30330c03c3000fc03ce03f3803c20ffc40cc20033800c3
noncomputable def c544t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13297) c544tl c544tr
noncomputable def c544S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 1 3 2 0x0), c544t⟩
theorem c544tl_closed : every (GhostNGram.checkLocal c544M c544S 2) c544tl.values = true := by
  decide +kernel
theorem c544tr_closed : every (GhostNGram.checkLocal c544M c544S 2) c544tr.values = true := by
  decide +kernel
theorem c544t_closed : every (GhostNGram.checkLocal c544M c544S 2) c544t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13297) c544tl c544tr (by decide +kernel) c544tl_closed c544tr_closed
noncomputable def c544 : VerifiedNonhalting4 := ⟨c544M,
  GhostNGram.check_neverHalts c544M c544S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c544t_closed)⟩
noncomputable def c545M : Machine 4 := unpackMachine4 15830567297
noncomputable def c545t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc3000fc0cc200f0800ce0c0c40331000c0030c0033000f1
noncomputable def c545S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 1 3 2 0x0), c545t⟩
theorem c545t_closed : every (GhostNGram.checkLocal c545M c545S 2) c545t.values = true := by
  decide +kernel
noncomputable def c545 : VerifiedNonhalting4 := ⟨c545M,
  GhostNGram.check_neverHalts c545M c545S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c545t_closed)⟩
noncomputable def c546M : Machine 4 := unpackMachine4 15958567297
noncomputable def c546tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcc430310f0c400cc000c0030c03c300ccc
noncomputable def c546tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x330833f10ffc430f103cc43f31003c43cf1
noncomputable def c546tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13105) c546tll c546tlr
noncomputable def c546tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3cfc0c3f00cfc0fc30330c03c3000fc0f030300c030303f3800ce0333803ce0000c00c3
noncomputable def c546t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 962) c546tl c546tr
noncomputable def c546S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 1 3 2 0x0), c546t⟩
theorem c546tll_closed : every (GhostNGram.checkLocal c546M c546S 2) c546tll.values = true := by
  decide +kernel
theorem c546tlr_closed : every (GhostNGram.checkLocal c546M c546S 2) c546tlr.values = true := by
  decide +kernel
theorem c546tl_closed : every (GhostNGram.checkLocal c546M c546S 2) c546tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13105) c546tll c546tlr (by decide +kernel) c546tll_closed c546tlr_closed
theorem c546tr_closed : every (GhostNGram.checkLocal c546M c546S 2) c546tr.values = true := by
  decide +kernel
theorem c546t_closed : every (GhostNGram.checkLocal c546M c546S 2) c546t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 962) c546tl c546tr (by decide +kernel) c546tl_closed c546tr_closed
noncomputable def c546 : VerifiedNonhalting4 := ⟨c546M,
  GhostNGram.check_neverHalts c546M c546S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c546t_closed)⟩
noncomputable def c547M : Machine 4 := unpackMachine4 16534567297
noncomputable def c547t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf3000fc0cc200f0800ce0c0c40331000c0030c0033000f1
noncomputable def c547S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 1 3 2 0x0), c547t⟩
theorem c547t_closed : every (GhostNGram.checkLocal c547M c547S 2) c547t.values = true := by
  decide +kernel
noncomputable def c547 : VerifiedNonhalting4 := ⟨c547M,
  GhostNGram.check_neverHalts c547M c547S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c547t_closed)⟩
noncomputable def c548M : Machine 4 := unpackMachine4 16598567297
noncomputable def c548t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xff3000fc00f300f0800ce00fcc0331003c400cc000c0030c0c0c40cc2
noncomputable def c548S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x3f3c3300), (unpackWindows 1 3 2 0x0), c548t⟩
theorem c548t_closed : every (GhostNGram.checkLocal c548M c548S 2) c548t.values = true := by
  decide +kernel
noncomputable def c548 : VerifiedNonhalting4 := ⟨c548M,
  GhostNGram.check_neverHalts c548M c548S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c548t_closed)⟩
noncomputable def c549M : Machine 4 := unpackMachine4 15385791297
noncomputable def c549tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cccfc00ccc3330f000c303003c03f0
noncomputable def c549tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30373f13fc4cf130c40f1c3c43f1
noncomputable def c549tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13260) c549tll c549tlr
noncomputable def c549trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf08f020f083023f37002300b302
noncomputable def c549trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffc03f03fc3cec0380cec33b3ce
noncomputable def c549tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4034) c549trl c549trr
noncomputable def c549t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c549tl c549tr
noncomputable def c549S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c549t⟩
theorem c549tll_closed : every (GhostNGram.checkLocal c549M c549S 1) c549tll.values = true := by
  decide +kernel
theorem c549tlr_closed : every (GhostNGram.checkLocal c549M c549S 1) c549tlr.values = true := by
  decide +kernel
theorem c549tl_closed : every (GhostNGram.checkLocal c549M c549S 1) c549tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13260) c549tll c549tlr (by decide +kernel) c549tll_closed c549tlr_closed
theorem c549trl_closed : every (GhostNGram.checkLocal c549M c549S 1) c549trl.values = true := by
  decide +kernel
theorem c549trr_closed : every (GhostNGram.checkLocal c549M c549S 1) c549trr.values = true := by
  decide +kernel
theorem c549tr_closed : every (GhostNGram.checkLocal c549M c549S 1) c549tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4034) c549trl c549trr (by decide +kernel) c549trl_closed c549trr_closed
theorem c549t_closed : every (GhostNGram.checkLocal c549M c549S 1) c549t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c549tl c549tr (by decide +kernel) c549tl_closed c549tr_closed
noncomputable def c549 : VerifiedNonhalting4 := ⟨c549M,
  GhostNGram.check_neverHalts c549M c549S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c549t_closed)⟩
noncomputable def c550M : Machine 4 := unpackMachine4 15385831297
noncomputable def c550tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xff13034cf13cc40f10fc40cc0f300f000c03300fc0c31
noncomputable def c550tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xff0ffc03f03383ce0cfc3c200380023334fcd0c0830e
noncomputable def c550t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3853) c550tl c550tr
noncomputable def c550S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c550t⟩
theorem c550tl_closed : every (GhostNGram.checkLocal c550M c550S 1) c550tl.values = true := by
  decide +kernel
theorem c550tr_closed : every (GhostNGram.checkLocal c550M c550S 1) c550tr.values = true := by
  decide +kernel
theorem c550t_closed : every (GhostNGram.checkLocal c550M c550S 1) c550t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3853) c550tl c550tr (by decide +kernel) c550tl_closed c550tr_closed
noncomputable def c550 : VerifiedNonhalting4 := ⟨c550M,
  GhostNGram.check_neverHalts c550M c550S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c550t_closed)⟩
noncomputable def c551M : Machine 4 := unpackMachine4 15385839297
noncomputable def c551tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fc40f133c43f103303cc00c00f00fc0c31
noncomputable def c551tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffc03f0cfc0ff0f080ce3334fcd0c083ce
noncomputable def c551t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c551tl c551tr
noncomputable def c551S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c551t⟩
theorem c551tl_closed : every (GhostNGram.checkLocal c551M c551S 1) c551tl.values = true := by
  decide +kernel
theorem c551tr_closed : every (GhostNGram.checkLocal c551M c551S 1) c551tr.values = true := by
  decide +kernel
theorem c551t_closed : every (GhostNGram.checkLocal c551M c551S 1) c551t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c551tl c551tr (by decide +kernel) c551tl_closed c551tr_closed
noncomputable def c551 : VerifiedNonhalting4 := ⟨c551M,
  GhostNGram.check_neverHalts c551M c551S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c551t_closed)⟩
noncomputable def c552M : Machine 4 := unpackMachine4 15385863297
noncomputable def c552tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcc4c31f0c4f310fc00cc00c033003c03cc
noncomputable def c552tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f7c3d3cf7f3d3fc7ff133c7cf10fc4c3d
noncomputable def c552tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c552tll c552tlr
noncomputable def c552trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c38c0ef03830e0c083c23ff7ffd000800e
noncomputable def c552trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffc03f0cfc0ff0f38fce0338ccef33bfce
noncomputable def c552tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16142) c552trl c552trr
noncomputable def c552t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c552tl c552tr
noncomputable def c552S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c552t⟩
theorem c552tll_closed : every (GhostNGram.checkLocal c552M c552S 1) c552tll.values = true := by
  decide +kernel
theorem c552tlr_closed : every (GhostNGram.checkLocal c552M c552S 1) c552tlr.values = true := by
  decide +kernel
theorem c552tl_closed : every (GhostNGram.checkLocal c552M c552S 1) c552tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c552tll c552tlr (by decide +kernel) c552tll_closed c552tlr_closed
theorem c552trl_closed : every (GhostNGram.checkLocal c552M c552S 1) c552trl.values = true := by
  decide +kernel
theorem c552trr_closed : every (GhostNGram.checkLocal c552M c552S 1) c552trr.values = true := by
  decide +kernel
theorem c552tr_closed : every (GhostNGram.checkLocal c552M c552S 1) c552tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16142) c552trl c552trr (by decide +kernel) c552trl_closed c552trr_closed
theorem c552t_closed : every (GhostNGram.checkLocal c552M c552S 1) c552t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c552tl c552tr (by decide +kernel) c552tl_closed c552tr_closed
noncomputable def c552 : VerifiedNonhalting4 := ⟨c552M,
  GhostNGram.check_neverHalts c552M c552S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c552t_closed)⟩
noncomputable def c553M : Machine 4 := unpackMachine4 15385895297
noncomputable def c553tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc4c3103c40cc00c00f00fc03cc
noncomputable def c553tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffc03f03fc3c233f4ffd0c080ce
noncomputable def c553t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c553tl c553tr
noncomputable def c553S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c553t⟩
theorem c553tl_closed : every (GhostNGram.checkLocal c553M c553S 1) c553tl.values = true := by
  decide +kernel
theorem c553tr_closed : every (GhostNGram.checkLocal c553M c553S 1) c553tr.values = true := by
  decide +kernel
theorem c553t_closed : every (GhostNGram.checkLocal c553M c553S 1) c553t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c553tl c553tr (by decide +kernel) c553tl_closed c553tr_closed
noncomputable def c553 : VerifiedNonhalting4 := ⟨c553M,
  GhostNGram.check_neverHalts c553M c553S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c553t_closed)⟩
noncomputable def c554M : Machine 4 := unpackMachine4 15385903297
noncomputable def c554tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3d30c40f10fc40cc00c00f00fc03cc
noncomputable def c554tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff033803f03fc30233f43fd3ff43c2
noncomputable def c554t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c554tl c554tr
noncomputable def c554S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c554t⟩
theorem c554tl_closed : every (GhostNGram.checkLocal c554M c554S 1) c554tl.values = true := by
  decide +kernel
theorem c554tr_closed : every (GhostNGram.checkLocal c554M c554S 1) c554tr.values = true := by
  decide +kernel
theorem c554t_closed : every (GhostNGram.checkLocal c554M c554S 1) c554t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c554tl c554tr (by decide +kernel) c554tl_closed c554tr_closed
noncomputable def c554 : VerifiedNonhalting4 := ⟨c554M,
  GhostNGram.check_neverHalts c554M c554S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c554t_closed)⟩
noncomputable def c555M : Machine 4 := unpackMachine4 15385911297
noncomputable def c555tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3d30c40f10fc40cc00c00f00fc03cc
noncomputable def c555tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffc03f03fc0ce3ff43020f083ce
noncomputable def c555t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c555tl c555tr
noncomputable def c555S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c555t⟩
theorem c555tl_closed : every (GhostNGram.checkLocal c555M c555S 1) c555tl.values = true := by
  decide +kernel
theorem c555tr_closed : every (GhostNGram.checkLocal c555M c555S 1) c555tr.values = true := by
  decide +kernel
theorem c555t_closed : every (GhostNGram.checkLocal c555M c555S 1) c555t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c555tl c555tr (by decide +kernel) c555tl_closed c555tr_closed
noncomputable def c555 : VerifiedNonhalting4 := ⟨c555M,
  GhostNGram.check_neverHalts c555M c555S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c555t_closed)⟩
noncomputable def c556M : Machine 4 := unpackMachine4 15385919297
noncomputable def c556tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc4c3103c40cc00c00f00fc03cc
noncomputable def c556tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffc03f03fc3c233f4ffd0c080ce
noncomputable def c556t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c556tl c556tr
noncomputable def c556S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c556t⟩
theorem c556tl_closed : every (GhostNGram.checkLocal c556M c556S 1) c556tl.values = true := by
  decide +kernel
theorem c556tr_closed : every (GhostNGram.checkLocal c556M c556S 1) c556tr.values = true := by
  decide +kernel
theorem c556t_closed : every (GhostNGram.checkLocal c556M c556S 1) c556t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c556tl c556tr (by decide +kernel) c556tl_closed c556tr_closed
noncomputable def c556 : VerifiedNonhalting4 := ⟨c556M,
  GhostNGram.check_neverHalts c556M c556S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c556t_closed)⟩
noncomputable def c557M : Machine 4 := unpackMachine4 15516967297
noncomputable def c557t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc0ce0c0c0f100c00cc30c43c2
noncomputable def c557S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c557t⟩
theorem c557t_closed : every (GhostNGram.checkLocal c557M c557S 1) c557t.values = true := by
  decide +kernel
noncomputable def c557 : VerifiedNonhalting4 := ⟨c557M,
  GhostNGram.check_neverHalts c557M c557S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c557t_closed)⟩
noncomputable def c558M : Machine 4 := unpackMachine4 15580967297
noncomputable def c558t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0c03f0f080ce000c0f100080cc00c000c30c40c2
noncomputable def c558S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c558t⟩
theorem c558t_closed : every (GhostNGram.checkLocal c558M c558S 1) c558t.values = true := by
  decide +kernel
noncomputable def c558 : VerifiedNonhalting4 := ⟨c558M,
  GhostNGram.check_neverHalts c558M c558S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c558t_closed)⟩
noncomputable def c559M : Machine 4 := unpackMachine4 15644967297
noncomputable def c559t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f0338303030c0f100c00cc30c43c2
noncomputable def c559S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c559t⟩
theorem c559t_closed : every (GhostNGram.checkLocal c559M c559S 1) c559t.values = true := by
  decide +kernel
noncomputable def c559 : VerifiedNonhalting4 := ⟨c559M,
  GhostNGram.check_neverHalts c559M c559S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c559t_closed)⟩
noncomputable def c560M : Machine 4 := unpackMachine4 15772967297
noncomputable def c560tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf3c433f10fcc400f10c3c430310f0c400cc000c00c30033303331
noncomputable def c560tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33f03cfc0f03000fc0c3f00f380fce00f0800ce033380303
noncomputable def c560t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16369) c560tl c560tr
noncomputable def c560S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 1 3 2 0x0), c560t⟩
theorem c560tl_closed : every (GhostNGram.checkLocal c560M c560S 2) c560tl.values = true := by
  decide +kernel
theorem c560tr_closed : every (GhostNGram.checkLocal c560M c560S 2) c560tr.values = true := by
  decide +kernel
theorem c560t_closed : every (GhostNGram.checkLocal c560M c560S 2) c560t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16369) c560tl c560tr (by decide +kernel) c560tl_closed c560tr_closed
noncomputable def c560 : VerifiedNonhalting4 := ⟨c560M,
  GhostNGram.check_neverHalts c560M c560S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c560t_closed)⟩
noncomputable def c561M : Machine 4 := unpackMachine4 15836967297
noncomputable def c561tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x33f10c3c43cf10fcc43c310ccc400f10c0c40ccc000c40c0c000c0000c003300c31
noncomputable def c561tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcfc0f3f000fc030303c0c0c3f0000c03ce03f3800ce0030803c2033380c03
noncomputable def c561t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16369) c561tl c561tr
noncomputable def c561S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 1 3 2 0x0), c561t⟩
theorem c561tl_closed : every (GhostNGram.checkLocal c561M c561S 2) c561tl.values = true := by
  decide +kernel
theorem c561tr_closed : every (GhostNGram.checkLocal c561M c561S 2) c561tr.values = true := by
  decide +kernel
theorem c561t_closed : every (GhostNGram.checkLocal c561M c561S 2) c561t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16369) c561tl c561tr (by decide +kernel) c561tl_closed c561tr_closed
noncomputable def c561 : VerifiedNonhalting4 := ⟨c561M,
  GhostNGram.check_neverHalts c561M c561S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c561t_closed)⟩
noncomputable def c562M : Machine 4 := unpackMachine4 15900967297
noncomputable def c562tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3cf10cfc400f10c3c40cf1003300ccc000c0033003cc03031
noncomputable def c562tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3cfc0f03000fc033f00f380fce0300803c2003380303
noncomputable def c562t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16369) c562tl c562tr
noncomputable def c562S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 1 3 2 0x0), c562t⟩
theorem c562tl_closed : every (GhostNGram.checkLocal c562M c562S 2) c562tl.values = true := by
  decide +kernel
theorem c562tr_closed : every (GhostNGram.checkLocal c562M c562S 2) c562tr.values = true := by
  decide +kernel
theorem c562t_closed : every (GhostNGram.checkLocal c562M c562S 2) c562t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16369) c562tl c562tr (by decide +kernel) c562tl_closed c562tr_closed
noncomputable def c562 : VerifiedNonhalting4 := ⟨c562M,
  GhostNGram.check_neverHalts c562M c562S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c562t_closed)⟩
noncomputable def c563M : Machine 4 := unpackMachine4 15964967297
noncomputable def c563tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcfc43ff1003c430f10f3c43c310ccc40ccc000c000cc0c0c43f31
noncomputable def c563tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcfc0f3f03c0c003f030fc00030300c03ce003380cce03f380303
noncomputable def c563t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 962) c563tl c563tr
noncomputable def c563S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 1 3 2 0x0), c563t⟩
theorem c563tl_closed : every (GhostNGram.checkLocal c563M c563S 2) c563tl.values = true := by
  decide +kernel
theorem c563tr_closed : every (GhostNGram.checkLocal c563M c563S 2) c563tr.values = true := by
  decide +kernel
theorem c563t_closed : every (GhostNGram.checkLocal c563M c563S 2) c563t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 962) c563tl c563tr (by decide +kernel) c563tl_closed c563tr_closed
noncomputable def c563 : VerifiedNonhalting4 := ⟨c563M,
  GhostNGram.check_neverHalts c563M c563S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c563t_closed)⟩
noncomputable def c564M : Machine 4 := unpackMachine4 16156967297
noncomputable def c564t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3ccc003f03f3800ce00f3803330ffc430f10cfc43031000c000cc003c403c2
noncomputable def c564S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 1 3 2 0x0), c564t⟩
theorem c564t_closed : every (GhostNGram.checkLocal c564M c564S 2) c564t.values = true := by
  decide +kernel
noncomputable def c564 : VerifiedNonhalting4 := ⟨c564M,
  GhostNGram.check_neverHalts c564M c564S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c564t_closed)⟩
noncomputable def c565M : Machine 4 := unpackMachine4 16220967297
noncomputable def c565tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x300f10c3c7c0cc0c0c400f10033300cc000c0c03030030c0cc
noncomputable def c565tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3cf0bc3c20cf0b33c200f0b03c20c00830c2cc308c3c2
noncomputable def c565tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209137) c565tll c565tlr
noncomputable def c565trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x30ccf003300ccf0333c0f38c3ce0033b00ce00f3bc3ce
noncomputable def c565trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc00fcff33ffccc003ff3ccc3f3303ccf0f3333ccf3f33
noncomputable def c565tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246579) c565trl c565trr
noncomputable def c565t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259010) c565tl c565tr
noncomputable def c565S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c565t⟩
theorem c565tll_closed : every (GhostNGram.checkLocal c565M c565S 2) c565tll.values = true := by
  decide +kernel
theorem c565tlr_closed : every (GhostNGram.checkLocal c565M c565S 2) c565tlr.values = true := by
  decide +kernel
theorem c565tl_closed : every (GhostNGram.checkLocal c565M c565S 2) c565tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209137) c565tll c565tlr (by decide +kernel) c565tll_closed c565tlr_closed
theorem c565trl_closed : every (GhostNGram.checkLocal c565M c565S 2) c565trl.values = true := by
  decide +kernel
theorem c565trr_closed : every (GhostNGram.checkLocal c565M c565S 2) c565trr.values = true := by
  decide +kernel
theorem c565tr_closed : every (GhostNGram.checkLocal c565M c565S 2) c565tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246579) c565trl c565trr (by decide +kernel) c565trl_closed c565trr_closed
theorem c565t_closed : every (GhostNGram.checkLocal c565M c565S 2) c565t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259010) c565tl c565tr (by decide +kernel) c565tl_closed c565tr_closed
noncomputable def c565 : VerifiedNonhalting4 := ⟨c565M,
  GhostNGram.check_neverHalts c565M c565S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c565t_closed)⟩
noncomputable def c566M : Machine 4 := unpackMachine4 16476967297
noncomputable def c566tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33f10c3c40cf10f3c43031000c000cc0333000f1
noncomputable def c566tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf3f03ccc003f00cfc0fce00f0800ce00f380333
noncomputable def c566t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16369) c566tl c566tr
noncomputable def c566S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 1 3 2 0x0), c566t⟩
theorem c566tl_closed : every (GhostNGram.checkLocal c566M c566S 2) c566tl.values = true := by
  decide +kernel
theorem c566tr_closed : every (GhostNGram.checkLocal c566M c566S 2) c566tr.values = true := by
  decide +kernel
theorem c566t_closed : every (GhostNGram.checkLocal c566M c566S 2) c566t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16369) c566tl c566tr (by decide +kernel) c566tl_closed c566tr_closed
noncomputable def c566 : VerifiedNonhalting4 := ⟨c566M,
  GhostNGram.check_neverHalts c566M c566S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c566t_closed)⟩
noncomputable def c567M : Machine 4 := unpackMachine4 16540967297
noncomputable def c567t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf3000fc03c20033803330c0c400f1000c0030c003300cc2
noncomputable def c567S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 1 3 2 0x0), c567t⟩
theorem c567t_closed : every (GhostNGram.checkLocal c567M c567S 2) c567t.values = true := by
  decide +kernel
noncomputable def c567 : VerifiedNonhalting4 := ⟨c567M,
  GhostNGram.check_neverHalts c567M c567S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c567t_closed)⟩
noncomputable def c568M : Machine 4 := unpackMachine4 16604967297
noncomputable def c568tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf083cf10cfc43ff10c0c400f1000c000cc0333030f1
noncomputable def c568tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3cfc0ff3000fc033f03ccc0cf300f380fce00ccc03f3
noncomputable def c568t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 206) c568tl c568tr
noncomputable def c568S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 1 3 2 0x0), c568t⟩
theorem c568tl_closed : every (GhostNGram.checkLocal c568M c568S 2) c568tl.values = true := by
  decide +kernel
theorem c568tr_closed : every (GhostNGram.checkLocal c568M c568S 2) c568tr.values = true := by
  decide +kernel
theorem c568t_closed : every (GhostNGram.checkLocal c568M c568S 2) c568t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 206) c568tl c568tr (by decide +kernel) c568tl_closed c568tr_closed
noncomputable def c568 : VerifiedNonhalting4 := ⟨c568M,
  GhostNGram.check_neverHalts c568M c568S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c568t_closed)⟩
noncomputable def c569M : Machine 4 := unpackMachine4 15459367297
noncomputable def c569t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc00c03f03fb3c23f0b0fec3c4c3103c40cc00c0c0cc3303c2
noncomputable def c569S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c569t⟩
theorem c569t_closed : every (GhostNGram.checkLocal c569M c569S 1) c569t.values = true := by
  decide +kernel
noncomputable def c569 : VerifiedNonhalting4 := ⟨c569M,
  GhostNGram.check_neverHalts c569M c569S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c569t_closed)⟩
noncomputable def c570M : Machine 4 := unpackMachine4 15523367297
noncomputable def c570tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f100c4c3103c40cc00c000c30330cc
noncomputable def c570tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fc3f8003c00cfc2c3083c2cf080fe
noncomputable def c570t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c570tl c570tr
noncomputable def c570S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c570t⟩
theorem c570tl_closed : every (GhostNGram.checkLocal c570M c570S 1) c570tl.values = true := by
  decide +kernel
theorem c570tr_closed : every (GhostNGram.checkLocal c570M c570S 1) c570tr.values = true := by
  decide +kernel
theorem c570t_closed : every (GhostNGram.checkLocal c570M c570S 1) c570t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c570tl c570tr (by decide +kernel) c570tl_closed c570tr_closed
noncomputable def c570 : VerifiedNonhalting4 := ⟨c570M,
  GhostNGram.check_neverHalts c570M c570S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c570t_closed)⟩
noncomputable def c571M : Machine 4 := unpackMachine4 15587367297
noncomputable def c571t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fc3fb0033f083c2cf080fec3c4c3103c40cc00c0c0cc330002
noncomputable def c571S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c571t⟩
theorem c571t_closed : every (GhostNGram.checkLocal c571M c571S 1) c571t.values = true := by
  decide +kernel
noncomputable def c571 : VerifiedNonhalting4 := ⟨c571M,
  GhostNGram.check_neverHalts c571M c571S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c571t_closed)⟩
noncomputable def c572M : Machine 4 := unpackMachine4 15651367297
noncomputable def c572t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f000f00303fb3c23f0b0fec3c4c3103c40cc00c0c0cc3303c2
noncomputable def c572S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c572t⟩
theorem c572t_closed : every (GhostNGram.checkLocal c572M c572S 1) c572t.values = true := by
  decide +kernel
noncomputable def c572 : VerifiedNonhalting4 := ⟨c572M,
  GhostNGram.check_neverHalts c572M c572S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c572t_closed)⟩
noncomputable def c573M : Machine 4 := unpackMachine4 15843367297
noncomputable def c573t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f0f080fec00cc3100c0c0c03300f1
noncomputable def c573S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c573t⟩
theorem c573t_closed : every (GhostNGram.checkLocal c573M c573S 1) c573t.values = true := by
  decide +kernel
noncomputable def c573 : VerifiedNonhalting4 := ⟨c573M,
  GhostNGram.check_neverHalts c573M c573S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c573t_closed)⟩
noncomputable def c574M : Machine 4 := unpackMachine4 15907367297
noncomputable def c574tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c4c3103c70f103330cc00c30303030ccc
noncomputable def c574tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0ff3fec00c03f03fb0fe0f0b3c23f083fe
noncomputable def c574t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c574tl c574tr
noncomputable def c574S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c574t⟩
theorem c574tl_closed : every (GhostNGram.checkLocal c574M c574S 1) c574tl.values = true := by
  decide +kernel
theorem c574tr_closed : every (GhostNGram.checkLocal c574M c574S 1) c574tr.values = true := by
  decide +kernel
theorem c574t_closed : every (GhostNGram.checkLocal c574M c574S 1) c574t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c574tl c574tr (by decide +kernel) c574tl_closed c574tr_closed
noncomputable def c574 : VerifiedNonhalting4 := ⟨c574M,
  GhostNGram.check_neverHalts c574M c574S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c574t_closed)⟩
noncomputable def c575M : Machine 4 := unpackMachine4 15971367297
noncomputable def c575t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc0fec00cc0330c40f100c0c0c03303c2
noncomputable def c575S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c575t⟩
theorem c575t_closed : every (GhostNGram.checkLocal c575M c575S 1) c575t.values = true := by
  decide +kernel
noncomputable def c575 : VerifiedNonhalting4 := ⟨c575M,
  GhostNGram.check_neverHalts c575M c575S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c575t_closed)⟩
noncomputable def c576M : Machine 4 := unpackMachine4 16163367297
noncomputable def c576t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc0cc03f03fb3c23f0b0fec3c4c3103c40cc00c0c0cc3303c2
noncomputable def c576S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c576t⟩
theorem c576t_closed : every (GhostNGram.checkLocal c576M c576S 1) c576t.values = true := by
  decide +kernel
noncomputable def c576 : VerifiedNonhalting4 := ⟨c576M,
  GhostNGram.check_neverHalts c576M c576S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c576t_closed)⟩
noncomputable def c577M : Machine 4 := unpackMachine4 16227367297
noncomputable def c577tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c4c3103c70f103330cc00c30303030ccc
noncomputable def c577tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0ff3fec0cc03f03fb0fe0f0b3c23f083fe
noncomputable def c577t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c577tl c577tr
noncomputable def c577S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c577t⟩
theorem c577tl_closed : every (GhostNGram.checkLocal c577M c577S 1) c577tl.values = true := by
  decide +kernel
theorem c577tr_closed : every (GhostNGram.checkLocal c577M c577S 1) c577tr.values = true := by
  decide +kernel
theorem c577t_closed : every (GhostNGram.checkLocal c577M c577S 1) c577t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c577tl c577tr (by decide +kernel) c577tl_closed c577tr_closed
noncomputable def c577 : VerifiedNonhalting4 := ⟨c577M,
  GhostNGram.check_neverHalts c577M c577S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c577t_closed)⟩
noncomputable def c578M : Machine 4 := unpackMachine4 16291367297
noncomputable def c578tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf080f1c3c70cc00c0c0c0330c31
noncomputable def c578tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcc33f0cf0fe3f0bfc203fb033
noncomputable def c578t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13250) c578tl c578tr
noncomputable def c578S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c578t⟩
theorem c578tl_closed : every (GhostNGram.checkLocal c578M c578S 1) c578tl.values = true := by
  decide +kernel
theorem c578tr_closed : every (GhostNGram.checkLocal c578M c578S 1) c578tr.values = true := by
  decide +kernel
theorem c578t_closed : every (GhostNGram.checkLocal c578M c578S 1) c578t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13250) c578tl c578tr (by decide +kernel) c578tl_closed c578tr_closed
noncomputable def c578 : VerifiedNonhalting4 := ⟨c578M,
  GhostNGram.check_neverHalts c578M c578S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c578t_closed)⟩
noncomputable def c579M : Machine 4 := unpackMachine4 16483367297
noncomputable def c579tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf130c40f1c3c70cc00c0c0c0330ccc
noncomputable def c579tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303fcffb03300ff0fecf08fc203f83fe
noncomputable def c579t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c579tl c579tr
noncomputable def c579S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c579t⟩
theorem c579tl_closed : every (GhostNGram.checkLocal c579M c579S 1) c579tl.values = true := by
  decide +kernel
theorem c579tr_closed : every (GhostNGram.checkLocal c579M c579S 1) c579tr.values = true := by
  decide +kernel
theorem c579t_closed : every (GhostNGram.checkLocal c579M c579S 1) c579t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c579tl c579tr (by decide +kernel) c579tl_closed c579tr_closed
noncomputable def c579 : VerifiedNonhalting4 := ⟨c579M,
  GhostNGram.check_neverHalts c579M c579S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c579t_closed)⟩
noncomputable def c580M : Machine 4 := unpackMachine4 16547367297
noncomputable def c580tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x308c3103c70f130300cc00c000cc0330cc
noncomputable def c580tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fc3f8033c0ccfc233083c2cf080fe
noncomputable def c580t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12482) c580tl c580tr
noncomputable def c580S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c580t⟩
theorem c580tl_closed : every (GhostNGram.checkLocal c580M c580S 1) c580tl.values = true := by
  decide +kernel
theorem c580tr_closed : every (GhostNGram.checkLocal c580M c580S 1) c580tr.values = true := by
  decide +kernel
theorem c580t_closed : every (GhostNGram.checkLocal c580M c580S 1) c580t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12482) c580tl c580tr (by decide +kernel) c580tl_closed c580tr_closed
noncomputable def c580 : VerifiedNonhalting4 := ⟨c580M,
  GhostNGram.check_neverHalts c580M c580S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c580t_closed)⟩
noncomputable def c581M : Machine 4 := unpackMachine4 15398591297
noncomputable def c581t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc3f803f3f083c2cf080fe30340f1c3c70cc00c00cc30c7002
noncomputable def c581S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c581t⟩
theorem c581t_closed : every (GhostNGram.checkLocal c581M c581S 1) c581t.values = true := by
  decide +kernel
noncomputable def c581 : VerifiedNonhalting4 := ⟨c581M,
  GhostNGram.check_neverHalts c581M c581S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c581t_closed)⟩
noncomputable def c582M : Machine 4 := unpackMachine4 15398631297
noncomputable def c582t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f0f0803e03f80f100c00cc30c4c0d
noncomputable def c582S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c582t⟩
theorem c582t_closed : every (GhostNGram.checkLocal c582M c582S 1) c582t.values = true := by
  decide +kernel
noncomputable def c582 : VerifiedNonhalting4 := ⟨c582M,
  GhostNGram.check_neverHalts c582M c582S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c582t_closed)⟩
noncomputable def c583M : Machine 4 := unpackMachine4 15398639297
noncomputable def c583t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc3c203f80f100c00cc30c4c0d
noncomputable def c583S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c583t⟩
theorem c583t_closed : every (GhostNGram.checkLocal c583M c583S 1) c583t.values = true := by
  decide +kernel
noncomputable def c583 : VerifiedNonhalting4 := ⟨c583M,
  GhostNGram.check_neverHalts c583M c583S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c583t_closed)⟩
noncomputable def c584M : Machine 4 := unpackMachine4 15398663297
noncomputable def c584t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3f803f0f080fe33f80f130f4c3100c00ccf0c7c3d
noncomputable def c584S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c584t⟩
theorem c584t_closed : every (GhostNGram.checkLocal c584M c584S 1) c584t.values = true := by
  decide +kernel
noncomputable def c584 : VerifiedNonhalting4 := ⟨c584M,
  GhostNGram.check_neverHalts c584M c584S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c584t_closed)⟩
noncomputable def c585M : Machine 4 := unpackMachine4 15398671297
noncomputable def c585tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3d33f4cf1f3c4c3d30c7c3100c303003300f1
noncomputable def c585tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc3fe3ffbffe03f8cfef0083c2f0fbcfe
noncomputable def c585t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c585tl c585tr
noncomputable def c585S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c585t⟩
theorem c585tl_closed : every (GhostNGram.checkLocal c585M c585S 1) c585tl.values = true := by
  decide +kernel
theorem c585tr_closed : every (GhostNGram.checkLocal c585M c585S 1) c585tr.values = true := by
  decide +kernel
theorem c585t_closed : every (GhostNGram.checkLocal c585M c585S 1) c585t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c585tl c585tr (by decide +kernel) c585tl_closed c585tr_closed
noncomputable def c585 : VerifiedNonhalting4 := ⟨c585M,
  GhostNGram.check_neverHalts c585M c585S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c585t_closed)⟩
noncomputable def c586M : Machine 4 := unpackMachine4 15398695297
noncomputable def c586t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc3c203f80f100c00cc30c4c3d
noncomputable def c586S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c586t⟩
theorem c586t_closed : every (GhostNGram.checkLocal c586M c586S 1) c586t.values = true := by
  decide +kernel
noncomputable def c586 : VerifiedNonhalting4 := ⟨c586M,
  GhostNGram.check_neverHalts c586M c586S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c586t_closed)⟩
noncomputable def c587M : Machine 4 := unpackMachine4 15398703297
noncomputable def c587t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffc03f03fc3c20ff4ffd03f80fd0fc4c3d30c403003303cc03c4cfd
noncomputable def c587S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c587t⟩
theorem c587t_closed : every (GhostNGram.checkLocal c587M c587S 1) c587t.values = true := by
  decide +kernel
noncomputable def c587 : VerifiedNonhalting4 := ⟨c587M,
  GhostNGram.check_neverHalts c587M c587S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c587t_closed)⟩
noncomputable def c588M : Machine 4 := unpackMachine4 15398711297
noncomputable def c588t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc3c203f80f100c00cc30c4c3d
noncomputable def c588S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c588t⟩
theorem c588t_closed : every (GhostNGram.checkLocal c588M c588S 1) c588t.values = true := by
  decide +kernel
noncomputable def c588 : VerifiedNonhalting4 := ⟨c588M,
  GhostNGram.check_neverHalts c588M c588S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c588t_closed)⟩
noncomputable def c589M : Machine 4 := unpackMachine4 15398719297
noncomputable def c589t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff0f080fe00fc0f100c00cc30c4c3d
noncomputable def c589S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c589t⟩
theorem c589t_closed : every (GhostNGram.checkLocal c589M c589S 1) c589t.values = true := by
  decide +kernel
noncomputable def c589 : VerifiedNonhalting4 := ⟨c589M,
  GhostNGram.check_neverHalts c589M c589S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c589t_closed)⟩
noncomputable def c590M : Machine 4 := unpackMachine4 15401767297
noncomputable def c590tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c233c7cf1f008c3100c303003300f1
noncomputable def c590tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcffefffbcfef0f80fe33f83fe
noncomputable def c590t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c590tl c590tr
noncomputable def c590S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c590t⟩
theorem c590tl_closed : every (GhostNGram.checkLocal c590M c590S 1) c590tl.values = true := by
  decide +kernel
theorem c590tr_closed : every (GhostNGram.checkLocal c590M c590S 1) c590tr.values = true := by
  decide +kernel
theorem c590t_closed : every (GhostNGram.checkLocal c590M c590S 1) c590t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c590tl c590tr (by decide +kernel) c590tl_closed c590tr_closed
noncomputable def c590 : VerifiedNonhalting4 := ⟨c590M,
  GhostNGram.check_neverHalts c590M c590S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c590t_closed)⟩
noncomputable def c591M : Machine 4 := unpackMachine4 15404967297
noncomputable def c591t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30ffc3f33fbcfe00fc0f10f08c3100c00ccf0c40fe
noncomputable def c591S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c591t⟩
theorem c591t_closed : every (GhostNGram.checkLocal c591M c591S 1) c591t.values = true := by
  decide +kernel
noncomputable def c591 : VerifiedNonhalting4 := ⟨c591M,
  GhostNGram.check_neverHalts c591M c591S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c591t_closed)⟩
noncomputable def c592M : Machine 4 := unpackMachine4 15411391297
noncomputable def c592tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x30373f13fc70f130c40f10fc43cc03330cccfc003033c03f03fc33cc
noncomputable def c592tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff00fc0ff0ff80fec3fb3fe3f083c2cf08fcd0f373cdc00b03e
noncomputable def c592t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c592tl c592tr
noncomputable def c592S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c592t⟩
theorem c592tl_closed : every (GhostNGram.checkLocal c592M c592S 1) c592tl.values = true := by
  decide +kernel
theorem c592tr_closed : every (GhostNGram.checkLocal c592M c592S 1) c592tr.values = true := by
  decide +kernel
theorem c592t_closed : every (GhostNGram.checkLocal c592M c592S 1) c592t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c592tl c592tr (by decide +kernel) c592tl_closed c592tr_closed
noncomputable def c592 : VerifiedNonhalting4 := ⟨c592M,
  GhostNGram.check_neverHalts c592M c592S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c592t_closed)⟩
noncomputable def c593M : Machine 4 := unpackMachine4 15411399297
noncomputable def c593tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x2d6b1731b25332c5cc6c9596b1731b2500005cae66534780002810000000ca040661731b25b59202e6340cc480b98d0659202e634000300b95b0000000006000030003614000c5cad930cc48000281
noncomputable def c593tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x65ac02e531ed6b00b94c7019802e52bd89a0000797b2680001e5cccb00b94c7b26800172f80660005ca6626800172f8000006530265920016996d648005a65000195ccc08066000048f
noncomputable def c593t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 877381311077) c593tl c593tr
noncomputable def c593S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0xb92e5600140018000), (unpackWindows 11 3 5 0x16b5996b1996b268c4d00665ac9659266240030000), c593t⟩
theorem c593tl_closed : every (GhostNGram.checkLocal c593M c593S 2) c593tl.values = true := by
  decide +kernel
theorem c593tr_closed : every (GhostNGram.checkLocal c593M c593S 2) c593tr.values = true := by
  decide +kernel
theorem c593t_closed : every (GhostNGram.checkLocal c593M c593S 2) c593t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 877381311077) c593tl c593tr (by decide +kernel) c593tl_closed c593tr_closed
noncomputable def c593 : VerifiedNonhalting4 := ⟨c593M,
  GhostNGram.check_neverHalts c593M c593S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c593t_closed)⟩
noncomputable def c594M : Machine 4 := unpackMachine4 15411431297
noncomputable def c594tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fc4c0d03c4cf10fc43cc30c43f000c00f00330f31
noncomputable def c594tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff0ffc3fe00fc33f00f833e3334fcd0f080fe
noncomputable def c594t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3853) c594tl c594tr
noncomputable def c594S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c594t⟩
theorem c594tl_closed : every (GhostNGram.checkLocal c594M c594S 1) c594tl.values = true := by
  decide +kernel
theorem c594tr_closed : every (GhostNGram.checkLocal c594M c594S 1) c594tr.values = true := by
  decide +kernel
theorem c594t_closed : every (GhostNGram.checkLocal c594M c594S 1) c594t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3853) c594tl c594tr (by decide +kernel) c594tl_closed c594tr_closed
noncomputable def c594 : VerifiedNonhalting4 := ⟨c594M,
  GhostNGram.check_neverHalts c594M c594S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c594t_closed)⟩
noncomputable def c595M : Machine 4 := unpackMachine4 15411439297
noncomputable def c595tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff103c4cf10fc43cc00c03f00330c31
noncomputable def c595tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff00fc33f03fc0fe3334fcd0f083fe
noncomputable def c595t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c595tl c595tr
noncomputable def c595S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c595t⟩
theorem c595tl_closed : every (GhostNGram.checkLocal c595M c595S 1) c595tl.values = true := by
  decide +kernel
theorem c595tr_closed : every (GhostNGram.checkLocal c595M c595S 1) c595tr.values = true := by
  decide +kernel
theorem c595t_closed : every (GhostNGram.checkLocal c595M c595S 1) c595t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c595tl c595tr (by decide +kernel) c595tl_closed c595tr_closed
noncomputable def c595 : VerifiedNonhalting4 := ⟨c595M,
  GhostNGram.check_neverHalts c595M c595S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c595t_closed)⟩
noncomputable def c596M : Machine 4 := unpackMachine4 15411463297
noncomputable def c596tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfccff330cc0f333cc3fc3ff000c03f0cfc00cc
noncomputable def c596tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f7ff130f7c3d0fc73f1f0c40f1c3c4ff1
noncomputable def c596tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3121) c596tll c596tlr
noncomputable def c596trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3f8fc2ff080fefff43c20ff73fd3ff73c2
noncomputable def c596trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcffc0ffc3fc3ff3ffbffef3f83fecff803f
noncomputable def c596tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c596trl c596trr
noncomputable def c596t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c596tl c596tr
noncomputable def c596S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c596t⟩
theorem c596tll_closed : every (GhostNGram.checkLocal c596M c596S 1) c596tll.values = true := by
  decide +kernel
theorem c596tlr_closed : every (GhostNGram.checkLocal c596M c596S 1) c596tlr.values = true := by
  decide +kernel
theorem c596tl_closed : every (GhostNGram.checkLocal c596M c596S 1) c596tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3121) c596tll c596tlr (by decide +kernel) c596tll_closed c596tlr_closed
theorem c596trl_closed : every (GhostNGram.checkLocal c596M c596S 1) c596trl.values = true := by
  decide +kernel
theorem c596trr_closed : every (GhostNGram.checkLocal c596M c596S 1) c596trr.values = true := by
  decide +kernel
theorem c596tr_closed : every (GhostNGram.checkLocal c596M c596S 1) c596tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c596trl c596trr (by decide +kernel) c596trl_closed c596trr_closed
theorem c596t_closed : every (GhostNGram.checkLocal c596M c596S 1) c596t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c596tl c596tr (by decide +kernel) c596tl_closed c596tr_closed
noncomputable def c596 : VerifiedNonhalting4 := ⟨c596M,
  GhostNGram.check_neverHalts c596M c596S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c596t_closed)⟩
noncomputable def c597M : Machine 4 := unpackMachine4 15411471297
noncomputable def c597tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf333ccc330cccf330ff0ffc03f000c3030cfc00cc
noncomputable def c597tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ff130f43f1cfc4ff1c3c4cf1ff30c3103c7cf1
noncomputable def c597tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4044) c597tll c597tlr
noncomputable def c597trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fb0fe3f0bfc2f0fbc020f08ffd0ff73fdfff73c2
noncomputable def c597trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffcfff03f03ff0ff3ffbffef3f83fecff803f
noncomputable def c597tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c597trl c597trr
noncomputable def c597t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c597tl c597tr
noncomputable def c597S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c597t⟩
theorem c597tll_closed : every (GhostNGram.checkLocal c597M c597S 1) c597tll.values = true := by
  decide +kernel
theorem c597tlr_closed : every (GhostNGram.checkLocal c597M c597S 1) c597tlr.values = true := by
  decide +kernel
theorem c597tl_closed : every (GhostNGram.checkLocal c597M c597S 1) c597tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4044) c597tll c597tlr (by decide +kernel) c597tll_closed c597tlr_closed
theorem c597trl_closed : every (GhostNGram.checkLocal c597M c597S 1) c597trl.values = true := by
  decide +kernel
theorem c597trr_closed : every (GhostNGram.checkLocal c597M c597S 1) c597trr.values = true := by
  decide +kernel
theorem c597tr_closed : every (GhostNGram.checkLocal c597M c597S 1) c597tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c597trl c597trr (by decide +kernel) c597trl_closed c597trr_closed
theorem c597t_closed : every (GhostNGram.checkLocal c597M c597S 1) c597t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c597tl c597tr (by decide +kernel) c597tl_closed c597tr_closed
noncomputable def c597 : VerifiedNonhalting4 := ⟨c597M,
  GhostNGram.check_neverHalts c597M c597S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c597t_closed)⟩
noncomputable def c598M : Machine 4 := unpackMachine4 15411495297
noncomputable def c598t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff00fc0ff0f08cfd3ff40fe0fc4c3103c40cc00c03f00f30c3d
noncomputable def c598S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c598t⟩
theorem c598t_closed : every (GhostNGram.checkLocal c598M c598S 1) c598t.values = true := by
  decide +kernel
noncomputable def c598 : VerifiedNonhalting4 := ⟨c598M,
  GhostNGram.check_neverHalts c598M c598S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c598t_closed)⟩
noncomputable def c599M : Machine 4 := unpackMachine4 15411503297
noncomputable def c599tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30f40f10fc43cc00c03f00330c31
noncomputable def c599tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffc03f03fc3c233f43fd3ff40fe
noncomputable def c599t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c599tl c599tr
noncomputable def c599S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c599t⟩
theorem c599tl_closed : every (GhostNGram.checkLocal c599M c599S 1) c599tl.values = true := by
  decide +kernel
theorem c599tr_closed : every (GhostNGram.checkLocal c599M c599S 1) c599tr.values = true := by
  decide +kernel
theorem c599t_closed : every (GhostNGram.checkLocal c599M c599S 1) c599t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c599tl c599tr (by decide +kernel) c599tl_closed c599tr_closed
noncomputable def c599 : VerifiedNonhalting4 := ⟨c599M,
  GhostNGram.check_neverHalts c599M c599S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c599t_closed)⟩
noncomputable def c600M : Machine 4 := unpackMachine4 15411511297
noncomputable def c600t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffc03f03fc0fe3ff43c20ff8c3d03c43f10f300300fc00cc30c4cfd
noncomputable def c600S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c600t⟩
theorem c600t_closed : every (GhostNGram.checkLocal c600M c600S 1) c600t.values = true := by
  decide +kernel
noncomputable def c600 : VerifiedNonhalting4 := ⟨c600M,
  GhostNGram.check_neverHalts c600M c600S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c600t_closed)⟩
noncomputable def c601M : Machine 4 := unpackMachine4 15411519297
noncomputable def c601t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff00fc0ff0f08cfd3ff40fe0fc4c3103c40cc00c03f00f30c3d
noncomputable def c601S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c601t⟩
theorem c601t_closed : every (GhostNGram.checkLocal c601M c601S 1) c601t.values = true := by
  decide +kernel
noncomputable def c601 : VerifiedNonhalting4 := ⟨c601M,
  GhostNGram.check_neverHalts c601M c601S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c601t_closed)⟩
noncomputable def c602M : Machine 4 := unpackMachine4 15414591297
noncomputable def c602tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xff130343f1c3c4cf1cfc73cc30c70cc00c00cc0f300f1
noncomputable def c602tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xff0fff3fec3f83fe00fcfc2c0f83c23f37002cf080fe
noncomputable def c602t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c602tl c602tr
noncomputable def c602S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c602t⟩
theorem c602tl_closed : every (GhostNGram.checkLocal c602M c602S 1) c602tl.values = true := by
  decide +kernel
theorem c602tr_closed : every (GhostNGram.checkLocal c602M c602S 1) c602tr.values = true := by
  decide +kernel
theorem c602t_closed : every (GhostNGram.checkLocal c602M c602S 1) c602t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c602tl c602tr (by decide +kernel) c602tl_closed c602tr_closed
noncomputable def c602 : VerifiedNonhalting4 := ⟨c602M,
  GhostNGram.check_neverHalts c602M c602S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c602t_closed)⟩
noncomputable def c603M : Machine 4 := unpackMachine4 15414631297
noncomputable def c603tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0d3c34cf10fc4ff130c4f3100c00cc0f300f1
noncomputable def c603tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffc03f0cfc0ff0cf80fe3f343c200f83fe
noncomputable def c603t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c603tl c603tr
noncomputable def c603S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c603t⟩
theorem c603tl_closed : every (GhostNGram.checkLocal c603M c603S 1) c603tl.values = true := by
  decide +kernel
theorem c603tr_closed : every (GhostNGram.checkLocal c603M c603S 1) c603tr.values = true := by
  decide +kernel
theorem c603t_closed : every (GhostNGram.checkLocal c603M c603S 1) c603t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c603tl c603tr (by decide +kernel) c603tl_closed c603tr_closed
noncomputable def c603 : VerifiedNonhalting4 := ⟨c603M,
  GhostNGram.check_neverHalts c603M c603S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c603t_closed)⟩
noncomputable def c604M : Machine 4 := unpackMachine4 15414639297
noncomputable def c604tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0d33c43f13fc4c3100c00cc0f300f1
noncomputable def c604tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffc33f03fc3fe3f343c203f803f
noncomputable def c604t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c604tl c604tr
noncomputable def c604S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c604t⟩
theorem c604tl_closed : every (GhostNGram.checkLocal c604M c604S 1) c604tl.values = true := by
  decide +kernel
theorem c604tr_closed : every (GhostNGram.checkLocal c604M c604S 1) c604tr.values = true := by
  decide +kernel
theorem c604t_closed : every (GhostNGram.checkLocal c604M c604S 1) c604t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c604tl c604tr (by decide +kernel) c604tl_closed c604tr_closed
noncomputable def c604 : VerifiedNonhalting4 := ⟨c604M,
  GhostNGram.check_neverHalts c604M c604S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c604t_closed)⟩
noncomputable def c605M : Machine 4 := unpackMachine4 15414663297
noncomputable def c605tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f43f130f7c3d30c7c3100c00cc0f300f1
noncomputable def c605tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffcfe00fc0ff0f080fe0ff4ffdfff4cfe
noncomputable def c605t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c605tl c605tr
noncomputable def c605S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c605t⟩
theorem c605tl_closed : every (GhostNGram.checkLocal c605M c605S 1) c605tl.values = true := by
  decide +kernel
theorem c605tr_closed : every (GhostNGram.checkLocal c605M c605S 1) c605tr.values = true := by
  decide +kernel
theorem c605t_closed : every (GhostNGram.checkLocal c605M c605S 1) c605t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c605tl c605tr (by decide +kernel) c605tl_closed c605tr_closed
noncomputable def c605 : VerifiedNonhalting4 := ⟨c605M,
  GhostNGram.check_neverHalts c605M c605S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c605t_closed)⟩
noncomputable def c606M : Machine 4 := unpackMachine4 15414671297
noncomputable def c606tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cfd0ff4c3df3c43f133f4c3103c40cc00c30300f30cf1
noncomputable def c606tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xff0fffffe0ff8ffe00fc0fe33f83c2fff7c02f0fbcfe
noncomputable def c606t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c606tl c606tr
noncomputable def c606S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c606t⟩
theorem c606tl_closed : every (GhostNGram.checkLocal c606M c606S 1) c606tl.values = true := by
  decide +kernel
theorem c606tr_closed : every (GhostNGram.checkLocal c606M c606S 1) c606tr.values = true := by
  decide +kernel
theorem c606t_closed : every (GhostNGram.checkLocal c606M c606S 1) c606t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c606tl c606tr (by decide +kernel) c606tl_closed c606tr_closed
noncomputable def c606 : VerifiedNonhalting4 := ⟨c606M,
  GhostNGram.check_neverHalts c606M c606S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c606t_closed)⟩
noncomputable def c607M : Machine 4 := unpackMachine4 15414695297
noncomputable def c607t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fc3ff03f8ffd0f0803f30f40f10fc43cc00c00cc30c4cfd
noncomputable def c607S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c607t⟩
theorem c607t_closed : every (GhostNGram.checkLocal c607M c607S 1) c607t.values = true := by
  decide +kernel
noncomputable def c607 : VerifiedNonhalting4 := ⟨c607M,
  GhostNGram.check_neverHalts c607M c607S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c607t_closed)⟩
noncomputable def c608M : Machine 4 := unpackMachine4 15414703297
noncomputable def c608t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffc03f03fc3c20ff4ffd03f80fd0fc4c3d30c403003303cc03c4cfd
noncomputable def c608S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c608t⟩
theorem c608t_closed : every (GhostNGram.checkLocal c608M c608S 1) c608t.values = true := by
  decide +kernel
noncomputable def c608 : VerifiedNonhalting4 := ⟨c608M,
  GhostNGram.check_neverHalts c608M c608S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c608t_closed)⟩
noncomputable def c609M : Machine 4 := unpackMachine4 15414711297
noncomputable def c609t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff00fc0ff03f8ffd0f083fe30f40f10fc43cc00c00cc30c4cfd
noncomputable def c609S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c609t⟩
theorem c609t_closed : every (GhostNGram.checkLocal c609M c609S 1) c609t.values = true := by
  decide +kernel
noncomputable def c609 : VerifiedNonhalting4 := ⟨c609M,
  GhostNGram.check_neverHalts c609M c609S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c609t_closed)⟩
noncomputable def c610M : Machine 4 := unpackMachine4 15414719297
noncomputable def c610t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fc3ff03f8ffd0f0803f30f40f10fc43cc00c00cc30c4cfd
noncomputable def c610S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c610t⟩
theorem c610t_closed : every (GhostNGram.checkLocal c610M c610S 1) c610t.values = true := by
  decide +kernel
noncomputable def c610 : VerifiedNonhalting4 := ⟨c610M,
  GhostNGram.check_neverHalts c610M c610S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c610t_closed)⟩
noncomputable def c611M : Machine 4 := unpackMachine4 15417767297
noncomputable def c611t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3f0f080fe30c403003300f1
noncomputable def c611S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c611t⟩
theorem c611t_closed : every (GhostNGram.checkLocal c611M c611S 1) c611t.values = true := by
  decide +kernel
noncomputable def c611 : VerifiedNonhalting4 := ⟨c611M,
  GhostNGram.check_neverHalts c611M c611S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c611t_closed)⟩
noncomputable def c612M : Machine 4 := unpackMachine4 15484967297
noncomputable def c612t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc0fe0f0c0f100c00cc30c43c2
noncomputable def c612S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c612t⟩
theorem c612t_closed : every (GhostNGram.checkLocal c612M c612S 1) c612t.values = true := by
  decide +kernel
noncomputable def c612 : VerifiedNonhalting4 := ⟨c612M,
  GhostNGram.check_neverHalts c612M c612S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c612t_closed)⟩
noncomputable def c613M : Machine 4 := unpackMachine4 15612967297
noncomputable def c613t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc0fe0f0c0f100c00cc30c43c2
noncomputable def c613S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c613t⟩
theorem c613t_closed : every (GhostNGram.checkLocal c613M c613S 1) c613t.values = true := by
  decide +kernel
noncomputable def c613 : VerifiedNonhalting4 := ⟨c613M,
  GhostNGram.check_neverHalts c613M c613S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c613t_closed)⟩
noncomputable def c614M : Machine 4 := unpackMachine4 15804967297
noncomputable def c614t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3cfc0fc3000fc0ffe00f0800fe00f0c33f1003c40cf103330003003cc000cc0c0c43ff1
noncomputable def c614S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 1 3 2 0x0), c614t⟩
theorem c614t_closed : every (GhostNGram.checkLocal c614M c614S 2) c614t.values = true := by
  decide +kernel
noncomputable def c614 : VerifiedNonhalting4 := ⟨c614M,
  GhostNGram.check_neverHalts c614M c614S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c614t_closed)⟩
noncomputable def c615M : Machine 4 := unpackMachine4 15868967297
noncomputable def c615t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3c3000fc0cc200f0800fe0c0c40f31000c00f0c0033000f1
noncomputable def c615S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0x3c3f00), (unpackWindows 1 3 2 0x0), c615t⟩
theorem c615t_closed : every (GhostNGram.checkLocal c615M c615S 2) c615t.values = true := by
  decide +kernel
noncomputable def c615 : VerifiedNonhalting4 := ⟨c615M,
  GhostNGram.check_neverHalts c615M c615S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c615t_closed)⟩
noncomputable def c616M : Machine 4 := unpackMachine4 15996967297
noncomputable def c616tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf0800f10cfc43ff10c0c43c31000c000cc033303f31
noncomputable def c616tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3cfc0fc3000fc0c3f0300c0f03033f80ffe0000c03c3
noncomputable def c616t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 254) c616tl c616tr
noncomputable def c616S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 1 3 2 0x0), c616t⟩
theorem c616tl_closed : every (GhostNGram.checkLocal c616M c616S 2) c616tl.values = true := by
  decide +kernel
theorem c616tr_closed : every (GhostNGram.checkLocal c616M c616S 2) c616tr.values = true := by
  decide +kernel
theorem c616t_closed : every (GhostNGram.checkLocal c616M c616S 2) c616t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 254) c616tl c616tr (by decide +kernel) c616tl_closed c616tr_closed
noncomputable def c616 : VerifiedNonhalting4 := ⟨c616M,
  GhostNGram.check_neverHalts c616M c616S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c616t_closed)⟩
noncomputable def c617M : Machine 4 := unpackMachine4 16124967297
noncomputable def c617tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf080f1c3c43c23333ccc00c00ccc330c31
noncomputable def c617tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303f3fcfff300fc3f3ff080fec3fb3f3
noncomputable def c617t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4034) c617tl c617tr
noncomputable def c617S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c617t⟩
theorem c617tl_closed : every (GhostNGram.checkLocal c617M c617S 1) c617tl.values = true := by
  decide +kernel
theorem c617tr_closed : every (GhostNGram.checkLocal c617M c617S 1) c617tr.values = true := by
  decide +kernel
theorem c617t_closed : every (GhostNGram.checkLocal c617M c617S 1) c617t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4034) c617tl c617tr (by decide +kernel) c617tl_closed c617tr_closed
noncomputable def c617 : VerifiedNonhalting4 := ⟨c617M,
  GhostNGram.check_neverHalts c617M c617S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c617t_closed)⟩
noncomputable def c618M : Machine 4 := unpackMachine4 16636967297
noncomputable def c618t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f003f803f303fcc00f1000c000cc0c0c403c2
noncomputable def c618S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 1 3 2 0x0), c618t⟩
theorem c618t_closed : every (GhostNGram.checkLocal c618M c618S 2) c618t.values = true := by
  decide +kernel
noncomputable def c618 : VerifiedNonhalting4 := ⟨c618M,
  GhostNGram.check_neverHalts c618M c618S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c618t_closed)⟩
noncomputable def c619M : Machine 4 := unpackMachine4 16643367297
noncomputable def c619t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f30083c20f380f100c30300330cf1
noncomputable def c619S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c619t⟩
theorem c619t_closed : every (GhostNGram.checkLocal c619M c619S 1) c619t.values = true := by
  decide +kernel
noncomputable def c619 : VerifiedNonhalting4 := ⟨c619M,
  GhostNGram.check_neverHalts c619M c619S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c619t_closed)⟩
noncomputable def c620M : Machine 4 := unpackMachine4 16646599297
noncomputable def c620t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcc020f083ce03c4cf100c303003300cd
noncomputable def c620S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c620t⟩
theorem c620t_closed : every (GhostNGram.checkLocal c620M c620S 1) c620t.values = true := by
  decide +kernel
noncomputable def c620 : VerifiedNonhalting4 := ⟨c620M,
  GhostNGram.check_neverHalts c620M c620S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c620t_closed)⟩
noncomputable def c621M : Machine 4 := unpackMachine4 16646663297
noncomputable def c621tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3dc0f40f1c3c4cf1c330c3100c30300333c31
noncomputable def c621tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33ce00ff0ce33383cecf08fc203f4c020f080ce
noncomputable def c621t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c621tl c621tr
noncomputable def c621S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c621t⟩
theorem c621tl_closed : every (GhostNGram.checkLocal c621M c621S 1) c621tl.values = true := by
  decide +kernel
theorem c621tr_closed : every (GhostNGram.checkLocal c621M c621S 1) c621tr.values = true := by
  decide +kernel
theorem c621t_closed : every (GhostNGram.checkLocal c621M c621S 1) c621t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c621tl c621tr (by decide +kernel) c621tl_closed c621tr_closed
noncomputable def c621 : VerifiedNonhalting4 := ⟨c621M,
  GhostNGram.check_neverHalts c621M c621S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c621t_closed)⟩
noncomputable def c622M : Machine 4 := unpackMachine4 16646679297
noncomputable def c622tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30fd3008cf1f3c40fdc3300f100c303003330f1
noncomputable def c622tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30fcfceff3803fff083ce0f0b3c23f0b3ce
noncomputable def c622t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c622tl c622tr
noncomputable def c622S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c622t⟩
theorem c622tl_closed : every (GhostNGram.checkLocal c622M c622S 1) c622tl.values = true := by
  decide +kernel
theorem c622tr_closed : every (GhostNGram.checkLocal c622M c622S 1) c622tr.values = true := by
  decide +kernel
theorem c622t_closed : every (GhostNGram.checkLocal c622M c622S 1) c622t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c622tl c622tr (by decide +kernel) c622tl_closed c622tr_closed
noncomputable def c622 : VerifiedNonhalting4 := ⟨c622M,
  GhostNGram.check_neverHalts c622M c622S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c622t_closed)⟩
noncomputable def c623M : Machine 4 := unpackMachine4 16646695297
noncomputable def c623tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x31058129dd0341694a7740d058009dd0c4160027740d058129dd0003039ee0f0003277d6c0000000006020b30000180000c000e05000c277d6c0
noncomputable def c623tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x62004efab71058003b990001beb6e64068013bead0000000ca060ba000048d000dbeb61700680073df8062001cf7e0d058003b99
noncomputable def c623tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3368769723856) c623tll c623tlr
noncomputable def c623trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xd05800030200000194c0a0ba00094ed82e804a53b60ba25294ed343c000e77710f00039dd062094efab40030e7b7c1003039edf040006fadbe1
noncomputable def c623trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x62001cd7bcd05a53ba7601a0000163c068277d5b7c416000e9380004f6fc6200013dbf0680680077f2e062001dfcb8d05813ba76
noncomputable def c623tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 123433730) c623trl c623trr
noncomputable def c623t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 27956330157) c623tl c623tr
noncomputable def c623S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x9df473da53b027601cf7d6a529025200240018000), (unpackWindows 7 3 5 0x6018800d0c416682c0030000), c623t⟩
theorem c623tll_closed : every (GhostNGram.checkLocal c623M c623S 2) c623tll.values = true := by
  decide +kernel
theorem c623tlr_closed : every (GhostNGram.checkLocal c623M c623S 2) c623tlr.values = true := by
  decide +kernel
theorem c623tl_closed : every (GhostNGram.checkLocal c623M c623S 2) c623tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3368769723856) c623tll c623tlr (by decide +kernel) c623tll_closed c623tlr_closed
theorem c623trl_closed : every (GhostNGram.checkLocal c623M c623S 2) c623trl.values = true := by
  decide +kernel
theorem c623trr_closed : every (GhostNGram.checkLocal c623M c623S 2) c623trr.values = true := by
  decide +kernel
theorem c623tr_closed : every (GhostNGram.checkLocal c623M c623S 2) c623tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 123433730) c623trl c623trr (by decide +kernel) c623trl_closed c623trr_closed
theorem c623t_closed : every (GhostNGram.checkLocal c623M c623S 2) c623t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 27956330157) c623tl c623tr (by decide +kernel) c623tl_closed c623tr_closed
noncomputable def c623 : VerifiedNonhalting4 := ⟨c623M,
  GhostNGram.check_neverHalts c623M c623S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c623t_closed)⟩
noncomputable def c624M : Machine 4 := unpackMachine4 16646711297
noncomputable def c624t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcc020f083ce03c4cf100c303003300fd
noncomputable def c624S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c624t⟩
theorem c624t_closed : every (GhostNGram.checkLocal c624M c624S 1) c624t.values = true := by
  decide +kernel
noncomputable def c624 : VerifiedNonhalting4 := ⟨c624M,
  GhostNGram.check_neverHalts c624M c624S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c624t_closed)⟩
noncomputable def c625M : Machine 4 := unpackMachine4 16649767297
noncomputable def c625t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3803f0f0800e0338cf100080cc00c303003c4c02
noncomputable def c625S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c625t⟩
theorem c625t_closed : every (GhostNGram.checkLocal c625M c625S 1) c625t.values = true := by
  decide +kernel
noncomputable def c625 : VerifiedNonhalting4 := ⟨c625M,
  GhostNGram.check_neverHalts c625M c625S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c625t_closed)⟩
noncomputable def c626M : Machine 4 := unpackMachine4 16780967297
noncomputable def c626tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0203080f1c3c4cf103330cc00c30300030031
noncomputable def c626tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fc003c00c03f30383ce0f0b3c23f0b3ce
noncomputable def c626t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12482) c626tl c626tr
noncomputable def c626S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c626t⟩
theorem c626tl_closed : every (GhostNGram.checkLocal c626M c626S 1) c626tl.values = true := by
  decide +kernel
theorem c626tr_closed : every (GhostNGram.checkLocal c626M c626S 1) c626tr.values = true := by
  decide +kernel
theorem c626t_closed : every (GhostNGram.checkLocal c626M c626S 1) c626t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12482) c626tl c626tr (by decide +kernel) c626tl_closed c626tr_closed
noncomputable def c626 : VerifiedNonhalting4 := ⟨c626M,
  GhostNGram.check_neverHalts c626M c626S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c626t_closed)⟩
noncomputable def c627M : Machine 4 := unpackMachine4 17420967297
noncomputable def c627tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0b0f133c4c02c330c3100c303003300f1
noncomputable def c627tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xffcf3b03300ff0ce3f08c0e03383ce
noncomputable def c627t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13250) c627tl c627tr
noncomputable def c627S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c627t⟩
theorem c627tl_closed : every (GhostNGram.checkLocal c627M c627S 1) c627tl.values = true := by
  decide +kernel
theorem c627tr_closed : every (GhostNGram.checkLocal c627M c627S 1) c627tr.values = true := by
  decide +kernel
theorem c627t_closed : every (GhostNGram.checkLocal c627M c627S 1) c627t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13250) c627tl c627tr (by decide +kernel) c627tl_closed c627tr_closed
noncomputable def c627 : VerifiedNonhalting4 := ⟨c627M,
  GhostNGram.check_neverHalts c627M c627S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c627t_closed)⟩
noncomputable def c628M : Machine 4 := unpackMachine4 16659367297
noncomputable def c628tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc03c430f1333300cccc333000f1c0330cf30003300f30000c0c030c3cc0c0cc
noncomputable def c628tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3cff0f3f000fc03cec0f3b003f30f0803c2c0f083cf1c33c4ccf10c00833c2
noncomputable def c628t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3313) c628tl c628tr
noncomputable def c628S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xfcc3f00), (unpackWindows 4 3 2 0xccc00), c628t⟩
theorem c628tl_closed : every (GhostNGram.checkLocal c628M c628S 2) c628tl.values = true := by
  decide +kernel
theorem c628tr_closed : every (GhostNGram.checkLocal c628M c628S 2) c628tr.values = true := by
  decide +kernel
theorem c628t_closed : every (GhostNGram.checkLocal c628M c628S 2) c628t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3313) c628tl c628tr (by decide +kernel) c628tl_closed c628tr_closed
noncomputable def c628 : VerifiedNonhalting4 := ⟨c628M,
  GhostNGram.check_neverHalts c628M c628S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c628t_closed)⟩
noncomputable def c629M : Machine 4 := unpackMachine4 16726567297
noncomputable def c629t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3c3000fc03c20c0080cc200f380f31003c40f0c000c0c0300033030f1
noncomputable def c629S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0x3c3f00), (unpackWindows 2 3 2 0xc0), c629t⟩
theorem c629t_closed : every (GhostNGram.checkLocal c629M c629S 2) c629t.values = true := by
  decide +kernel
noncomputable def c629 : VerifiedNonhalting4 := ⟨c629M,
  GhostNGram.check_neverHalts c629M c629S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c629t_closed)⟩
noncomputable def c630M : Machine 4 := unpackMachine4 16854567297
noncomputable def c630tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf10c3c4003100cc40f3100c300f0c000c0c0300003000cc
noncomputable def c630tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3c3000fc03ce0000c00c300f08000e0c00800c20330800ce
noncomputable def c630t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 2) c630tl c630tr
noncomputable def c630S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xf0fc300), (unpackWindows 2 3 2 0xc0), c630t⟩
theorem c630tl_closed : every (GhostNGram.checkLocal c630M c630S 2) c630tl.values = true := by
  decide +kernel
theorem c630tr_closed : every (GhostNGram.checkLocal c630M c630S 2) c630tr.values = true := by
  decide +kernel
theorem c630t_closed : every (GhostNGram.checkLocal c630M c630S 2) c630t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 2) c630tl c630tr (by decide +kernel) c630tl_closed c630tr_closed
noncomputable def c630 : VerifiedNonhalting4 := ⟨c630M,
  GhostNGram.check_neverHalts c630M c630S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c630t_closed)⟩
noncomputable def c631M : Machine 4 := unpackMachine4 17046567297
noncomputable def c631tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc03330f0c33c3000ccc3cc0cf30000c0c03003cc00f0c
noncomputable def c631tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30f133cc400f1c03c40f31033330ccc333330f31
noncomputable def c631tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49356) c631tll c631tlr
noncomputable def c631trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc0f08ccc20f30803c20c0080cc2c33c4ccf10f3c70cc2
noncomputable def c631trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30f3f000ff003f03cfc03c30cf0803cec0f3b03c3
noncomputable def c631tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50114) c631trl c631trr
noncomputable def c631t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3313) c631tl c631tr
noncomputable def c631S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xfcc3f00), (unpackWindows 4 3 2 0xccc00), c631t⟩
theorem c631tll_closed : every (GhostNGram.checkLocal c631M c631S 2) c631tll.values = true := by
  decide +kernel
theorem c631tlr_closed : every (GhostNGram.checkLocal c631M c631S 2) c631tlr.values = true := by
  decide +kernel
theorem c631tl_closed : every (GhostNGram.checkLocal c631M c631S 2) c631tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49356) c631tll c631tlr (by decide +kernel) c631tll_closed c631tlr_closed
theorem c631trl_closed : every (GhostNGram.checkLocal c631M c631S 2) c631trl.values = true := by
  decide +kernel
theorem c631trr_closed : every (GhostNGram.checkLocal c631M c631S 2) c631trr.values = true := by
  decide +kernel
theorem c631tr_closed : every (GhostNGram.checkLocal c631M c631S 2) c631tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50114) c631trl c631trr (by decide +kernel) c631trl_closed c631trr_closed
theorem c631t_closed : every (GhostNGram.checkLocal c631M c631S 2) c631t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3313) c631tl c631tr (by decide +kernel) c631tl_closed c631tr_closed
noncomputable def c631 : VerifiedNonhalting4 := ⟨c631M,
  GhostNGram.check_neverHalts c631M c631S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c631t_closed)⟩
noncomputable def c632M : Machine 4 := unpackMachine4 17110567297
noncomputable def c632t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3c3000fc03c20c0080cc200f380f31003c40f0c000c0c0300033030f1
noncomputable def c632S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0x3c3f00), (unpackWindows 2 3 2 0xc0), c632t⟩
theorem c632t_closed : every (GhostNGram.checkLocal c632M c632S 2) c632t.values = true := by
  decide +kernel
noncomputable def c632 : VerifiedNonhalting4 := ⟨c632M,
  GhostNGram.check_neverHalts c632M c632S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c632t_closed)⟩
noncomputable def c633M : Machine 4 := unpackMachine4 17238567297
noncomputable def c633tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x653023416000e6640030e7a6c134160000c0800a0e7a834000000006020b30000180000c000e0500000003281
noncomputable def c633tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x1480073c6b01a0000163c00a0e7874300013c3ad4c0003ac840301a001cf4b800021084030001642100c00061d6403
noncomputable def c633t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 83155482) c633tl c633tr
noncomputable def c633S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x73d0e78c3ac01ce7873ac8b21084200018000), (unpackWindows 5 3 5 0x1401a0682c0030000), c633t⟩
theorem c633tl_closed : every (GhostNGram.checkLocal c633M c633S 2) c633tl.values = true := by
  decide +kernel
theorem c633tr_closed : every (GhostNGram.checkLocal c633M c633S 2) c633tr.values = true := by
  decide +kernel
theorem c633t_closed : every (GhostNGram.checkLocal c633M c633S 2) c633t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 83155482) c633tl c633tr (by decide +kernel) c633tl_closed c633tr_closed
noncomputable def c633 : VerifiedNonhalting4 := ⟨c633M,
  GhostNGram.check_neverHalts c633M c633S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c633t_closed)⟩
noncomputable def c634M : Machine 4 := unpackMachine4 17366567297
noncomputable def c634tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x80df662c832637d98b0008597462c832765d18b26c9d97462c002145d18b20c9d17462c000000006018930000180000c000d8526c9d17462c
noncomputable def c634tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x832765d16c60c9d1745b19b2745d16c400859745b13312000de666c480037998326000d8f26c9800363c0000000ca0400851745b1
noncomputable def c634tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2665444501036) c634tll c634tlr
noncomputable def c634trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2e8b8420418ba2e9380003ecb81a019801bec99936006fb2633120000c0a6c48000302000c37d96c60c98df65b19b2637d96c40000065302
noncomputable def c634trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x64d801be76c1063ecb9d364d8fb2e74c106006f9db64d8000123c1062e8b9d30418fb2e9399363ecba4e0198000123d9362e8b9d3
noncomputable def c634tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1732531239502) c634trl c634trr
noncomputable def c634t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2665523660209) c634tl c634tr
noncomputable def c634S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0x1bed65d28ba006f7d96ba2c0018000), (unpackWindows 10 3 5 0x26c9c1930020c9b010600cc9b1266240030000), c634t⟩
theorem c634tll_closed : every (GhostNGram.checkLocal c634M c634S 2) c634tll.values = true := by
  decide +kernel
theorem c634tlr_closed : every (GhostNGram.checkLocal c634M c634S 2) c634tlr.values = true := by
  decide +kernel
theorem c634tl_closed : every (GhostNGram.checkLocal c634M c634S 2) c634tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2665444501036) c634tll c634tlr (by decide +kernel) c634tll_closed c634tlr_closed
theorem c634trl_closed : every (GhostNGram.checkLocal c634M c634S 2) c634trl.values = true := by
  decide +kernel
theorem c634trr_closed : every (GhostNGram.checkLocal c634M c634S 2) c634trr.values = true := by
  decide +kernel
theorem c634tr_closed : every (GhostNGram.checkLocal c634M c634S 2) c634tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1732531239502) c634trl c634trr (by decide +kernel) c634trl_closed c634trr_closed
theorem c634t_closed : every (GhostNGram.checkLocal c634M c634S 2) c634t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2665523660209) c634tl c634tr (by decide +kernel) c634tl_closed c634tr_closed
noncomputable def c634 : VerifiedNonhalting4 := ⟨c634M,
  GhostNGram.check_neverHalts c634M c634S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c634t_closed)⟩
noncomputable def c635M : Machine 4 := unpackMachine4 17878567297
noncomputable def c635t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3fcc003f00f380cc200f0803f30c3c40f31003c40f0c000c0c030003303002
noncomputable def c635S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x3f3c3f00), (unpackWindows 2 3 2 0xc0), c635t⟩
theorem c635t_closed : every (GhostNGram.checkLocal c635M c635S 2) c635t.values = true := by
  decide +kernel
noncomputable def c635 : VerifiedNonhalting4 := ⟨c635M,
  GhostNGram.check_neverHalts c635M c635S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c635t_closed)⟩
noncomputable def c636M : Machine 4 := unpackMachine4 16793767297
noncomputable def c636tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x19c01d73e000b0e59854002c3ae61501670072cf8d2b8000205390e0000814000000006020d30000180837400014300030003814
noncomputable def c636tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xd068000302002c3966ae40030eb9ab9002c3ae6ae4d068003a99d2900000a0790400002810000000ca06d068003a99
noncomputable def c636tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 96368811256) c636tll c636tlr
noncomputable def c636trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x2c3af9d081680075f36002c3979d080030ebe742872000178881680072f3600015cd6c69ba50005e22572000178880680075f36
noncomputable def c636trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x16800756e78720000100c068000068f05a001c9b9dba50000403b41a000e5580004b35b5a00015cd6d695c80000403
noncomputable def c636tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3094121299274) c636trl c636trr
noncomputable def c636t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 414466) c636tl c636tr
noncomputable def c636S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x75c8e5900ea01c80018000), (unpackWindows 13 3 5 0x721cd2b906e800b439057200b400685a0d341add280030000), c636t⟩
theorem c636tll_closed : every (GhostNGram.checkLocal c636M c636S 2) c636tll.values = true := by
  decide +kernel
theorem c636tlr_closed : every (GhostNGram.checkLocal c636M c636S 2) c636tlr.values = true := by
  decide +kernel
theorem c636tl_closed : every (GhostNGram.checkLocal c636M c636S 2) c636tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 96368811256) c636tll c636tlr (by decide +kernel) c636tll_closed c636tlr_closed
theorem c636trl_closed : every (GhostNGram.checkLocal c636M c636S 2) c636trl.values = true := by
  decide +kernel
theorem c636trr_closed : every (GhostNGram.checkLocal c636M c636S 2) c636trr.values = true := by
  decide +kernel
theorem c636tr_closed : every (GhostNGram.checkLocal c636M c636S 2) c636tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3094121299274) c636trl c636trr (by decide +kernel) c636trl_closed c636trr_closed
theorem c636t_closed : every (GhostNGram.checkLocal c636M c636S 2) c636t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 414466) c636tl c636tr (by decide +kernel) c636tl_closed c636tr_closed
noncomputable def c636 : VerifiedNonhalting4 := ⟨c636M,
  GhostNGram.check_neverHalts c636M c636S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c636t_closed)⟩
noncomputable def c637M : Machine 4 := unpackMachine4 17049767297
noncomputable def c637tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3330cccfc300ccc300f0c3c033000c3030ccc03f0
noncomputable def c637tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc020c08ff1000b00233c43f1cf300f1c3c73f1
noncomputable def c637tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 972) c637tll c637tlr
noncomputable def c637trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x330e3c3b00e303830ecf08fc23c08cc20f0800e
noncomputable def c637trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff0ffc3c300fc33f000c3030f3b3ce3f380c3
noncomputable def c637tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3278) c637trl c637trr
noncomputable def c637t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13058) c637tl c637tr
noncomputable def c637S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c637t⟩
theorem c637tll_closed : every (GhostNGram.checkLocal c637M c637S 1) c637tll.values = true := by
  decide +kernel
theorem c637tlr_closed : every (GhostNGram.checkLocal c637M c637S 1) c637tlr.values = true := by
  decide +kernel
theorem c637tl_closed : every (GhostNGram.checkLocal c637M c637S 1) c637tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 972) c637tll c637tlr (by decide +kernel) c637tll_closed c637tlr_closed
theorem c637trl_closed : every (GhostNGram.checkLocal c637M c637S 1) c637trl.values = true := by
  decide +kernel
theorem c637trr_closed : every (GhostNGram.checkLocal c637M c637S 1) c637trr.values = true := by
  decide +kernel
theorem c637tr_closed : every (GhostNGram.checkLocal c637M c637S 1) c637tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3278) c637trl c637trr (by decide +kernel) c637trl_closed c637trr_closed
theorem c637t_closed : every (GhostNGram.checkLocal c637M c637S 1) c637t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13058) c637tl c637tr (by decide +kernel) c637tl_closed c637tr_closed
noncomputable def c637 : VerifiedNonhalting4 := ⟨c637M,
  GhostNGram.check_neverHalts c637M c637S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c637t_closed)⟩
noncomputable def c638M : Machine 4 := unpackMachine4 17433767297
noncomputable def c638tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xb0e59854836c02e615000b0259854836c09661520dd000050c000000006020d30000180837400006000030003814
noncomputable def c638tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x19c01d73e01670072cf86d9c01cb3e01670012cf8002c3ae61520db0eb98546e9c00173c1b670012cf8
noncomputable def c638tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2257825667156) c638tlll c638tllr
noncomputable def c638tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xb0e59ab9837402e6ae400b0259ab9836c0966ae4d068003a996d9c01d73e34a480002810000000ca06d068003a99
noncomputable def c638tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xb41a0002458d06800030200000194c08d068003ae9000c3ae6ae400b0eb9ab9836c3ae6ae6d068003ae9
noncomputable def c638tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2257825667769) c638tlrl c638tlrr
noncomputable def c638tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 96368811256) c638tll c638tlr
noncomputable def c638trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x1b680075f366da001cbcd80680075f3605a001d7cd9b680012f366e94001789a0dd00bc72a05a0004bcd81680072f36
noncomputable def c638trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xb41a000f52a0db0ebe742b41a00035280030ebe742836c0979d0800b0e5e742836c3979d0800b0ebe742
noncomputable def c638trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2955274050) c638trll c638trlr
noncomputable def c638trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xb41a5cd6daad06d735b5a341a5cd6da80005735b5a00012cd6d68d06cb35b5ab41b2cd6d68d06d735b5a
noncomputable def c638trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x6da001d5b9db6800726e705a001d5b9db6800126e701a00001a3db6800056e705a00049b9c16800726e7
noncomputable def c638trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1899717723267) c638trrl c638trrr
noncomputable def c638tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3094121298262) c638trl c638trr
noncomputable def c638t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 91446042) c638tl c638tr
noncomputable def c638S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x75c8e5904b202e403a8072002400140018000), (unpackWindows 11 3 5 0x106ea0db00166da00b400685a0d341add280030000), c638t⟩
theorem c638tlll_closed : every (GhostNGram.checkLocal c638M c638S 2) c638tlll.values = true := by
  decide +kernel
theorem c638tllr_closed : every (GhostNGram.checkLocal c638M c638S 2) c638tllr.values = true := by
  decide +kernel
theorem c638tll_closed : every (GhostNGram.checkLocal c638M c638S 2) c638tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2257825667156) c638tlll c638tllr (by decide +kernel) c638tlll_closed c638tllr_closed
theorem c638tlrl_closed : every (GhostNGram.checkLocal c638M c638S 2) c638tlrl.values = true := by
  decide +kernel
theorem c638tlrr_closed : every (GhostNGram.checkLocal c638M c638S 2) c638tlrr.values = true := by
  decide +kernel
theorem c638tlr_closed : every (GhostNGram.checkLocal c638M c638S 2) c638tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2257825667769) c638tlrl c638tlrr (by decide +kernel) c638tlrl_closed c638tlrr_closed
theorem c638tl_closed : every (GhostNGram.checkLocal c638M c638S 2) c638tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 96368811256) c638tll c638tlr (by decide +kernel) c638tll_closed c638tlr_closed
theorem c638trll_closed : every (GhostNGram.checkLocal c638M c638S 2) c638trll.values = true := by
  decide +kernel
theorem c638trlr_closed : every (GhostNGram.checkLocal c638M c638S 2) c638trlr.values = true := by
  decide +kernel
theorem c638trl_closed : every (GhostNGram.checkLocal c638M c638S 2) c638trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2955274050) c638trll c638trlr (by decide +kernel) c638trll_closed c638trlr_closed
theorem c638trrl_closed : every (GhostNGram.checkLocal c638M c638S 2) c638trrl.values = true := by
  decide +kernel
theorem c638trrr_closed : every (GhostNGram.checkLocal c638M c638S 2) c638trrr.values = true := by
  decide +kernel
theorem c638trr_closed : every (GhostNGram.checkLocal c638M c638S 2) c638trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1899717723267) c638trrl c638trrr (by decide +kernel) c638trrl_closed c638trrr_closed
theorem c638tr_closed : every (GhostNGram.checkLocal c638M c638S 2) c638tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3094121298262) c638trl c638trr (by decide +kernel) c638trl_closed c638trr_closed
theorem c638t_closed : every (GhostNGram.checkLocal c638M c638S 2) c638t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 91446042) c638tl c638tr (by decide +kernel) c638tl_closed c638tr_closed
noncomputable def c638 : VerifiedNonhalting4 := ⟨c638M,
  GhostNGram.check_neverHalts c638M c638S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c638t_closed)⟩
noncomputable def c639M : Machine 4 := unpackMachine4 17689767297
noncomputable def c639tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3330cccfc300ccc300f0c3c033000c3030ccc03f0
noncomputable def c639tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc020c08ff1000b00233c43f1cf300f1c3c73f1
noncomputable def c639tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 972) c639tll c639tlr
noncomputable def c639trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x330e3c3b00e303830ecf08fc23c08cc20f0800e
noncomputable def c639trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff0ffc3f300fc33f00cc3330f3b3ce3f380f3
noncomputable def c639tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3278) c639trl c639trr
noncomputable def c639t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13058) c639tl c639tr
noncomputable def c639S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c639t⟩
theorem c639tll_closed : every (GhostNGram.checkLocal c639M c639S 1) c639tll.values = true := by
  decide +kernel
theorem c639tlr_closed : every (GhostNGram.checkLocal c639M c639S 1) c639tlr.values = true := by
  decide +kernel
theorem c639tl_closed : every (GhostNGram.checkLocal c639M c639S 1) c639tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 972) c639tll c639tlr (by decide +kernel) c639tll_closed c639tlr_closed
theorem c639trl_closed : every (GhostNGram.checkLocal c639M c639S 1) c639trl.values = true := by
  decide +kernel
theorem c639trr_closed : every (GhostNGram.checkLocal c639M c639S 1) c639trr.values = true := by
  decide +kernel
theorem c639tr_closed : every (GhostNGram.checkLocal c639M c639S 1) c639tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3278) c639trl c639trr (by decide +kernel) c639trl_closed c639trr_closed
theorem c639t_closed : every (GhostNGram.checkLocal c639M c639S 1) c639t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13058) c639tl c639tr (by decide +kernel) c639tl_closed c639tr_closed
noncomputable def c639 : VerifiedNonhalting4 := ⟨c639M,
  GhostNGram.check_neverHalts c639M c639S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c639t_closed)⟩
noncomputable def c640M : Machine 4 := unpackMachine4 16796967297
noncomputable def c640tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x31c3303cccf3300c00c303000300cc
noncomputable def c640tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33080c2c30b3f1c3c4cf10fc4c02
noncomputable def c640tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c640tll c640tlr
noncomputable def c640trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ce3f38ccecf08fc230383ce
noncomputable def c640trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfff33f03ff03fcc0cf0300fc33f
noncomputable def c640tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 771) c640trl c640trr
noncomputable def c640t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c640tl c640tr
noncomputable def c640S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c640t⟩
theorem c640tll_closed : every (GhostNGram.checkLocal c640M c640S 1) c640tll.values = true := by
  decide +kernel
theorem c640tlr_closed : every (GhostNGram.checkLocal c640M c640S 1) c640tlr.values = true := by
  decide +kernel
theorem c640tl_closed : every (GhostNGram.checkLocal c640M c640S 1) c640tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c640tll c640tlr (by decide +kernel) c640tll_closed c640tlr_closed
theorem c640trl_closed : every (GhostNGram.checkLocal c640M c640S 1) c640trl.values = true := by
  decide +kernel
theorem c640trr_closed : every (GhostNGram.checkLocal c640M c640S 1) c640trr.values = true := by
  decide +kernel
theorem c640tr_closed : every (GhostNGram.checkLocal c640M c640S 1) c640tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 771) c640trl c640trr (by decide +kernel) c640trl_closed c640trr_closed
theorem c640t_closed : every (GhostNGram.checkLocal c640M c640S 1) c640t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c640tl c640tr (by decide +kernel) c640tl_closed c640tr_closed
noncomputable def c640 : VerifiedNonhalting4 := ⟨c640M,
  GhostNGram.check_neverHalts c640M c640S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c640t_closed)⟩
noncomputable def c641M : Machine 4 := unpackMachine4 17052967297
noncomputable def c641tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xcc48003899331238ce34589a46719d80000000ca04000594f281000d653d85000046ca798000000006018930000180000c000d85189a00719d8
noncomputable def c641tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x34e3653301991b292fccc4ce36a2a0198000123c0030e36533019801c6c980664671b2633120000c0800000653020000a794c08cc48e36a2a
noncomputable def c641t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 877463288017) c641tl c641tr
noncomputable def c641S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x271b0e369c6638ce3388071b29f1b280018000), (unpackWindows 4 3 5 0x19866240030000), c641t⟩
theorem c641tl_closed : every (GhostNGram.checkLocal c641M c641S 2) c641tl.values = true := by
  decide +kernel
theorem c641tr_closed : every (GhostNGram.checkLocal c641M c641S 2) c641tr.values = true := by
  decide +kernel
theorem c641t_closed : every (GhostNGram.checkLocal c641M c641S 2) c641t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 877463288017) c641tl c641tr (by decide +kernel) c641tl_closed c641tr_closed
noncomputable def c641 : VerifiedNonhalting4 := ⟨c641M,
  GhostNGram.check_neverHalts c641M c641S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c641t_closed)⟩
noncomputable def c642M : Machine 4 := unpackMachine4 17116967297
noncomputable def c642tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xcc0030ccf030fc0cff030cc0cf30000c0c030330c0c0f0
noncomputable def c642tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30ccc3333300cc303300ccc30c30cf0c030330c0c3303000cc
noncomputable def c642tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49164) c642tlll c642tllr
noncomputable def c642tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xcf31003c4cc310f0c4c331300c40c3133f300031c00c70c31
noncomputable def c642tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x300c23030833020fc0800c20ffc430020c3c43cf10cfc43c02
noncomputable def c642tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196849) c642tlrl c642tlrr
noncomputable def c642tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50124) c642tll c642tlr
noncomputable def c642trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f0e00338300e0f038330e30f0833c20f30803c2c0f083fc2
noncomputable def c642trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x300030300f0fce0ff380003c0f3833ce0c3383cce00f380fce
noncomputable def c642trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196814) c642trll c642trlr
noncomputable def c642trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30fc3000ff00c3c330f03c303c0f0f0300c0f030330c0ccf03
noncomputable def c642trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc3fff00ffc33ff03ffc0cfc0f3f030ff0c3f00cff0f3f
noncomputable def c642trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196671) c642trrl c642trrr
noncomputable def c642tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 199683) c642trl c642trr
noncomputable def c642t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12482) c642tl c642tr
noncomputable def c642S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 4 3 2 0xccc00), c642t⟩
theorem c642tlll_closed : every (GhostNGram.checkLocal c642M c642S 2) c642tlll.values = true := by
  decide +kernel
theorem c642tllr_closed : every (GhostNGram.checkLocal c642M c642S 2) c642tllr.values = true := by
  decide +kernel
theorem c642tll_closed : every (GhostNGram.checkLocal c642M c642S 2) c642tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49164) c642tlll c642tllr (by decide +kernel) c642tlll_closed c642tllr_closed
theorem c642tlrl_closed : every (GhostNGram.checkLocal c642M c642S 2) c642tlrl.values = true := by
  decide +kernel
theorem c642tlrr_closed : every (GhostNGram.checkLocal c642M c642S 2) c642tlrr.values = true := by
  decide +kernel
theorem c642tlr_closed : every (GhostNGram.checkLocal c642M c642S 2) c642tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196849) c642tlrl c642tlrr (by decide +kernel) c642tlrl_closed c642tlrr_closed
theorem c642tl_closed : every (GhostNGram.checkLocal c642M c642S 2) c642tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50124) c642tll c642tlr (by decide +kernel) c642tll_closed c642tlr_closed
theorem c642trll_closed : every (GhostNGram.checkLocal c642M c642S 2) c642trll.values = true := by
  decide +kernel
theorem c642trlr_closed : every (GhostNGram.checkLocal c642M c642S 2) c642trlr.values = true := by
  decide +kernel
theorem c642trl_closed : every (GhostNGram.checkLocal c642M c642S 2) c642trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196814) c642trll c642trlr (by decide +kernel) c642trll_closed c642trlr_closed
theorem c642trrl_closed : every (GhostNGram.checkLocal c642M c642S 2) c642trrl.values = true := by
  decide +kernel
theorem c642trrr_closed : every (GhostNGram.checkLocal c642M c642S 2) c642trrr.values = true := by
  decide +kernel
theorem c642trr_closed : every (GhostNGram.checkLocal c642M c642S 2) c642trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196671) c642trrl c642trrr (by decide +kernel) c642trrl_closed c642trrr_closed
theorem c642tr_closed : every (GhostNGram.checkLocal c642M c642S 2) c642tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 199683) c642trl c642trr (by decide +kernel) c642trl_closed c642trr_closed
theorem c642t_closed : every (GhostNGram.checkLocal c642M c642S 2) c642t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12482) c642tl c642tr (by decide +kernel) c642tl_closed c642tr_closed
noncomputable def c642 : VerifiedNonhalting4 := ⟨c642M,
  GhostNGram.check_neverHalts c642M c642S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c642t_closed)⟩
noncomputable def c643M : Machine 4 := unpackMachine4 17436967297
noncomputable def c643tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf10f333cc30c40cc00c3030c0330cc
noncomputable def c643tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf08cc20f0bff133c7cf13fc4c02
noncomputable def c643tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c643tll c643tlr
noncomputable def c643trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf3ce3f38cce30380cec3383ce
noncomputable def c643trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfff33f03ff03fccccf3300fc33f
noncomputable def c643tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 819) c643trl c643trr
noncomputable def c643t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4034) c643tl c643tr
noncomputable def c643S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c643t⟩
theorem c643tll_closed : every (GhostNGram.checkLocal c643M c643S 1) c643tll.values = true := by
  decide +kernel
theorem c643tlr_closed : every (GhostNGram.checkLocal c643M c643S 1) c643tlr.values = true := by
  decide +kernel
theorem c643tl_closed : every (GhostNGram.checkLocal c643M c643S 1) c643tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c643tll c643tlr (by decide +kernel) c643tll_closed c643tlr_closed
theorem c643trl_closed : every (GhostNGram.checkLocal c643M c643S 1) c643trl.values = true := by
  decide +kernel
theorem c643trr_closed : every (GhostNGram.checkLocal c643M c643S 1) c643trr.values = true := by
  decide +kernel
theorem c643tr_closed : every (GhostNGram.checkLocal c643M c643S 1) c643tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 819) c643trl c643trr (by decide +kernel) c643trl_closed c643trr_closed
theorem c643t_closed : every (GhostNGram.checkLocal c643M c643S 1) c643t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4034) c643tl c643tr (by decide +kernel) c643tl_closed c643tr_closed
noncomputable def c643 : VerifiedNonhalting4 := ⟨c643M,
  GhostNGram.check_neverHalts c643M c643S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c643t_closed)⟩
noncomputable def c644M : Machine 4 := unpackMachine4 17692967297
noncomputable def c644tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0xccdce338d133120000c08cc480038990000000ca04000616f281333638ce344000470b79866e801c67800030003614000000006018930000180000d85bd8519ba46719e0
noncomputable def c644tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xd38e16cc066470b4bf0198000123c0664716da7000c38e16ccccd8e38a5a333738e2968cc48e38b2e0000b794c080660071c26331338e2cb80664671c6e
noncomputable def c644t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 414466) c644tl c644tr
noncomputable def c644S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x271c0e389c6638ce3388071c2df1c2c0018000), (unpackWindows 5 3 5 0x199b019866240030000), c644t⟩
theorem c644tl_closed : every (GhostNGram.checkLocal c644M c644S 2) c644tl.values = true := by
  decide +kernel
theorem c644tr_closed : every (GhostNGram.checkLocal c644M c644S 2) c644tr.values = true := by
  decide +kernel
theorem c644t_closed : every (GhostNGram.checkLocal c644M c644S 2) c644t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 414466) c644tl c644tr (by decide +kernel) c644tl_closed c644tr_closed
noncomputable def c644 : VerifiedNonhalting4 := ⟨c644M,
  GhostNGram.check_neverHalts c644M c644S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c644t_closed)⟩
noncomputable def c645M : Machine 4 := unpackMachine4 17756967297
noncomputable def c645tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc33c4ccf10c3c400f1c03c40cf1c3330c0cc0333000cc000c0c030c0330cccc
noncomputable def c645tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3cff0f3f000ff0f3333ccf003fc0f3833c200f3b03c20c00803c230f080f33
noncomputable def c645t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15601) c645tl c645tr
noncomputable def c645S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xfcc3f00), (unpackWindows 4 3 2 0xccc00), c645t⟩
theorem c645tl_closed : every (GhostNGram.checkLocal c645M c645S 2) c645tl.values = true := by
  decide +kernel
theorem c645tr_closed : every (GhostNGram.checkLocal c645M c645S 2) c645tr.values = true := by
  decide +kernel
theorem c645t_closed : every (GhostNGram.checkLocal c645M c645S 2) c645t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15601) c645tl c645tr (by decide +kernel) c645tl_closed c645tr_closed
noncomputable def c645 : VerifiedNonhalting4 := ⟨c645M,
  GhostNGram.check_neverHalts c645M c645S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c645t_closed)⟩
noncomputable def c646M : Machine 4 := unpackMachine4 16675367297
noncomputable def c646t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0ff3fe00fcfc20f0b3c20ff8cf103c70f1c330030c0c00cc3330c02
noncomputable def c646S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c646t⟩
theorem c646t_closed : every (GhostNGram.checkLocal c646M c646S 1) c646t.values = true := by
  decide +kernel
noncomputable def c646 : VerifiedNonhalting4 := ⟨c646M,
  GhostNGram.check_neverHalts c646M c646S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c646t_closed)⟩
noncomputable def c647M : Machine 4 := unpackMachine4 16678591297
noncomputable def c647tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33370f133c4c0dc330c3100c303003300f1
noncomputable def c647tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff0fe0ffb3fe3f0b03e30083c2cf080fe
noncomputable def c647t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12290) c647tl c647tr
noncomputable def c647S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c647t⟩
theorem c647tl_closed : every (GhostNGram.checkLocal c647M c647S 1) c647tl.values = true := by
  decide +kernel
theorem c647tr_closed : every (GhostNGram.checkLocal c647M c647S 1) c647tr.values = true := by
  decide +kernel
theorem c647t_closed : every (GhostNGram.checkLocal c647M c647S 1) c647t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12290) c647tl c647tr (by decide +kernel) c647tl_closed c647tr_closed
noncomputable def c647 : VerifiedNonhalting4 := ⟨c647M,
  GhostNGram.check_neverHalts c647M c647S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c647t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part185
