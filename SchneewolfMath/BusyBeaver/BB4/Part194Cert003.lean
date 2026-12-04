import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part194
noncomputable def c212M : Machine 4 := unpackMachine4 149135397
noncomputable def c212tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x33c400f13c3c40f3133c30c03133cc4c00c33fc3cff030fc00030f00c00f30f0fc00f0c
noncomputable def c212tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xf00c30030300c0fce00fc833ce0ff380cf20f33430f23fc34fff13c0343f0d0c3343cf2
noncomputable def c212t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16369) c212tl c212tr
noncomputable def c212S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0xf0c0), c212t⟩
theorem c212tl_closed : every (GhostNGram.checkLocal c212M c212S 2) c212tl.values = true := by
  decide +kernel
theorem c212tr_closed : every (GhostNGram.checkLocal c212M c212S 2) c212tr.values = true := by
  decide +kernel
theorem c212t_closed : every (GhostNGram.checkLocal c212M c212S 2) c212t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16369) c212tl c212tr (by decide +kernel) c212tl_closed c212tr_closed
noncomputable def c212 : VerifiedNonhalting4 := ⟨c212M,
  GhostNGram.check_neverHalts c212M c212S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c212t_closed)⟩
noncomputable def c213M : Machine 4 := unpackMachine4 213135397
noncomputable def c213tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcf0c00c30c30c03c303f30000c0333003cc0c00c
noncomputable def c213tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xccfc73cf10cfc40cf1003c430f1cc3c43cf1
noncomputable def c213tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208945) c213tll c213tlr
noncomputable def c213trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcf3200cc8c33203cc83ccdcffc430cd03334c032
noncomputable def c213trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf00c30030300c0fce3033803ce30f38cfce
noncomputable def c213tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1010) c213trl c213trr
noncomputable def c213t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16369) c213tl c213tr
noncomputable def c213S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0x3300), c213t⟩
theorem c213tll_closed : every (GhostNGram.checkLocal c213M c213S 2) c213tll.values = true := by
  decide +kernel
theorem c213tlr_closed : every (GhostNGram.checkLocal c213M c213S 2) c213tlr.values = true := by
  decide +kernel
theorem c213tl_closed : every (GhostNGram.checkLocal c213M c213S 2) c213tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208945) c213tll c213tlr (by decide +kernel) c213tll_closed c213tlr_closed
theorem c213trl_closed : every (GhostNGram.checkLocal c213M c213S 2) c213trl.values = true := by
  decide +kernel
theorem c213trr_closed : every (GhostNGram.checkLocal c213M c213S 2) c213trr.values = true := by
  decide +kernel
theorem c213tr_closed : every (GhostNGram.checkLocal c213M c213S 2) c213tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1010) c213trl c213trr (by decide +kernel) c213trl_closed c213trr_closed
theorem c213t_closed : every (GhostNGram.checkLocal c213M c213S 2) c213t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16369) c213tl c213tr (by decide +kernel) c213tl_closed c213tr_closed
noncomputable def c213 : VerifiedNonhalting4 := ⟨c213M,
  GhostNGram.check_neverHalts c213M c213S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c213t_closed)⟩
noncomputable def c214M : Machine 4 := unpackMachine4 222735397
noncomputable def c214tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x300c8c0f2cc03430cdcc33400f10c3c4c00c000c0c030cc0c730f1
noncomputable def c214tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f03cfc0c3303ccc0c0f0330f38300330fc8c0ce00f3b3003
noncomputable def c214t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1010) c214tl c214tr
noncomputable def c214S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xcc3300), c214t⟩
theorem c214tl_closed : every (GhostNGram.checkLocal c214M c214S 2) c214tl.values = true := by
  decide +kernel
theorem c214tr_closed : every (GhostNGram.checkLocal c214M c214S 2) c214tr.values = true := by
  decide +kernel
theorem c214t_closed : every (GhostNGram.checkLocal c214M c214S 2) c214t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1010) c214tl c214tr (by decide +kernel) c214tl_closed c214tr_closed
noncomputable def c214 : VerifiedNonhalting4 := ⟨c214M,
  GhostNGram.check_neverHalts c214M c214S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c214t_closed)⟩
noncomputable def c215M : Machine 4 := unpackMachine4 245135397
noncomputable def c215t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x300303c0c03f203f34c032303fb3031003c4c00c000c033f000f3030cd
noncomputable def c215S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0x3300), c215t⟩
theorem c215t_closed : every (GhostNGram.checkLocal c215M c215S 2) c215t.values = true := by
  decide +kernel
noncomputable def c215 : VerifiedNonhalting4 := ⟨c215M,
  GhostNGram.check_neverHalts c215M c215S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c215t_closed)⟩
noncomputable def c216M : Machine 4 := unpackMachine4 254735397
noncomputable def c216tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfcbccdc0c83f203c70f100c300c30c4ccd
noncomputable def c216tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fc30f0f3c33f0cc03ffc80fec3fbc03
noncomputable def c216t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c216tl c216tr
noncomputable def c216S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c216t⟩
theorem c216tl_closed : every (GhostNGram.checkLocal c216M c216S 1) c216tl.values = true := by
  decide +kernel
theorem c216tr_closed : every (GhostNGram.checkLocal c216M c216S 1) c216tr.values = true := by
  decide +kernel
theorem c216t_closed : every (GhostNGram.checkLocal c216M c216S 1) c216t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c216tl c216tr (by decide +kernel) c216tl_closed c216tr_closed
noncomputable def c216 : VerifiedNonhalting4 := ⟨c216M,
  GhostNGram.check_neverHalts c216M c216S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c216t_closed)⟩
noncomputable def c217M : Machine 4 := unpackMachine4 257935397
noncomputable def c217t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x300fc03000cff2ffcb0030fc8ccdf3340f100c300cc3c73f2
noncomputable def c217S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c217t⟩
theorem c217t_closed : every (GhostNGram.checkLocal c217M c217S 1) c217t.values = true := by
  decide +kernel
noncomputable def c217 : VerifiedNonhalting4 := ⟨c217M,
  GhostNGram.check_neverHalts c217M c217S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c217t_closed)⟩
noncomputable def c218M : Machine 4 := unpackMachine4 385935397
noncomputable def c218t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x300c3f2000c0f100c000cc030ccd
noncomputable def c218S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c218t⟩
theorem c218t_closed : every (GhostNGram.checkLocal c218M c218S 1) c218t.values = true := by
  decide +kernel
noncomputable def c218 : VerifiedNonhalting4 := ⟨c218M,
  GhostNGram.check_neverHalts c218M c218S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c218t_closed)⟩
noncomputable def c219M : Machine 4 := unpackMachine4 449935397
noncomputable def c219t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc0333343f203c4030c03000d
noncomputable def c219S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c219t⟩
theorem c219t_closed : every (GhostNGram.checkLocal c219M c219S 1) c219t.values = true := by
  decide +kernel
noncomputable def c219 : VerifiedNonhalting4 := ⟨c219M,
  GhostNGram.check_neverHalts c219M c219S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c219t_closed)⟩
noncomputable def c220M : Machine 4 := unpackMachine4 533135397
noncomputable def c220t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc030fc800e03c4030c030ccd
noncomputable def c220S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c220t⟩
theorem c220t_closed : every (GhostNGram.checkLocal c220M c220S 1) c220t.values = true := by
  decide +kernel
noncomputable def c220 : VerifiedNonhalting4 := ⟨c220M,
  GhostNGram.check_neverHalts c220M c220S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c220t_closed)⟩
noncomputable def c221M : Machine 4 := unpackMachine4 542735397
noncomputable def c221t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x300c30303383f200380033334f3103c730c00c300c30c4032
noncomputable def c221S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c221t⟩
theorem c221t_closed : every (GhostNGram.checkLocal c221M c221S 1) c221t.values = true := by
  decide +kernel
noncomputable def c221 : VerifiedNonhalting4 := ⟨c221M,
  GhostNGram.check_neverHalts c221M c221S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c221t_closed)⟩
noncomputable def c222M : Machine 4 := unpackMachine4 558735397
noncomputable def c222t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc030fc803e03c4030c030ccd
noncomputable def c222S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c222t⟩
theorem c222t_closed : every (GhostNGram.checkLocal c222M c222S 1) c222t.values = true := by
  decide +kernel
noncomputable def c222 : VerifiedNonhalting4 := ⟨c222M,
  GhostNGram.check_neverHalts c222M c222S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c222t_closed)⟩
noncomputable def c223M : Machine 4 := unpackMachine4 565135397
noncomputable def c223t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x300cf030fc8ccd3f3403e03c70cccf3300c00c00f0cc303f1
noncomputable def c223S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c223t⟩
theorem c223t_closed : every (GhostNGram.checkLocal c223M c223S 1) c223t.values = true := by
  decide +kernel
noncomputable def c223 : VerifiedNonhalting4 := ⟨c223M,
  GhostNGram.check_neverHalts c223M c223S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c223t_closed)⟩
noncomputable def c224M : Machine 4 := unpackMachine4 574735397
noncomputable def c224tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccd03c4cf13fc70cc00c300ccc333cc
noncomputable def c224tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cf03030c3fe0cc83f200f8c03
noncomputable def c224t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c224tl c224tr
noncomputable def c224S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c224t⟩
theorem c224tl_closed : every (GhostNGram.checkLocal c224M c224S 1) c224tl.values = true := by
  decide +kernel
theorem c224tr_closed : every (GhostNGram.checkLocal c224M c224S 1) c224tr.values = true := by
  decide +kernel
theorem c224t_closed : every (GhostNGram.checkLocal c224M c224S 1) c224t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c224tl c224tr (by decide +kernel) c224tl_closed c224tr_closed
noncomputable def c224 : VerifiedNonhalting4 := ⟨c224M,
  GhostNGram.check_neverHalts c224M c224S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c224t_closed)⟩
noncomputable def c225M : Machine 4 := unpackMachine4 1857935397
noncomputable def c225t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xf0fc8c0303c4030c030ccd
noncomputable def c225S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c225t⟩
theorem c225t_closed : every (GhostNGram.checkLocal c225M c225S 1) c225t.values = true := by
  decide +kernel
noncomputable def c225 : VerifiedNonhalting4 := ⟨c225M,
  GhostNGram.check_neverHalts c225M c225S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c225t_closed)⟩
noncomputable def c226M : Machine 4 := unpackMachine4 5697935397
noncomputable def c226t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c003300cccd00c300c03c43f2
noncomputable def c226S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c226t⟩
theorem c226t_closed : every (GhostNGram.checkLocal c226M c226S 1) c226t.values = true := by
  decide +kernel
noncomputable def c226 : VerifiedNonhalting4 := ⟨c226M,
  GhostNGram.check_neverHalts c226M c226S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c226t_closed)⟩
noncomputable def c227M : Machine 4 := unpackMachine4 8257935397
noncomputable def c227t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xf0fc8c0303c4030c030ccd
noncomputable def c227S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c227t⟩
theorem c227t_closed : every (GhostNGram.checkLocal c227M c227S 1) c227t.values = true := by
  decide +kernel
noncomputable def c227 : VerifiedNonhalting4 := ⟨c227M,
  GhostNGram.check_neverHalts c227M c227S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c227t_closed)⟩
noncomputable def c228M : Machine 4 := unpackMachine4 12097935397
noncomputable def c228t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c003300cccd00c300c03c43f2
noncomputable def c228S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c228t⟩
theorem c228t_closed : every (GhostNGram.checkLocal c228M c228S 1) c228t.values = true := by
  decide +kernel
noncomputable def c228 : VerifiedNonhalting4 := ⟨c228M,
  GhostNGram.check_neverHalts c228M c228S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c228t_closed)⟩
noncomputable def c229M : Machine 4 := unpackMachine4 14657935397
noncomputable def c229t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0300fcccd0fc8003c0300f100c0c3000300cd
noncomputable def c229S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c229t⟩
theorem c229t_closed : every (GhostNGram.checkLocal c229M c229S 1) c229t.values = true := by
  decide +kernel
noncomputable def c229 : VerifiedNonhalting4 := ⟨c229M,
  GhostNGram.check_neverHalts c229M c229S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c229t_closed)⟩
noncomputable def c230M : Machine 4 := unpackMachine4 18497935397
noncomputable def c230t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3f0fc8c0303c4030c030ccd
noncomputable def c230S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c230t⟩
theorem c230t_closed : every (GhostNGram.checkLocal c230M c230S 1) c230t.values = true := by
  decide +kernel
noncomputable def c230 : VerifiedNonhalting4 := ⟨c230M,
  GhostNGram.check_neverHalts c230M c230S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c230t_closed)⟩
noncomputable def c231M : Machine 4 := unpackMachine4 21057935397
noncomputable def c231t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3c0c03f0fc8ccd3f34c0303c70cccf3300c00c00f0cc303f1
noncomputable def c231S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c231t⟩
theorem c231t_closed : every (GhostNGram.checkLocal c231M c231S 1) c231t.values = true := by
  decide +kernel
noncomputable def c231 : VerifiedNonhalting4 := ⟨c231M,
  GhostNGram.check_neverHalts c231M c231S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c231t_closed)⟩
noncomputable def c232M : Machine 4 := unpackMachine4 22337935397
noncomputable def c232t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3f0fc8c0303c4030c030ccd
noncomputable def c232S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c232t⟩
theorem c232t_closed : every (GhostNGram.checkLocal c232M c232S 1) c232t.values = true := by
  decide +kernel
noncomputable def c232 : VerifiedNonhalting4 := ⟨c232M,
  GhostNGram.check_neverHalts c232M c232S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c232t_closed)⟩
noncomputable def c233M : Machine 4 := unpackMachine4 24897935397
noncomputable def c233t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc300fc003300c30303c4ccd00c300ccc303f2
noncomputable def c233S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c233t⟩
theorem c233t_closed : every (GhostNGram.checkLocal c233M c233S 1) c233t.values = true := by
  decide +kernel
noncomputable def c233 : VerifiedNonhalting4 := ⟨c233M,
  GhostNGram.check_neverHalts c233M c233S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c233t_closed)⟩
noncomputable def c234M : Machine 4 := unpackMachine4 705935397
noncomputable def c234t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc3333343f2c030030f0c00f1
noncomputable def c234S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c234t⟩
theorem c234t_closed : every (GhostNGram.checkLocal c234M c234S 1) c234t.values = true := by
  decide +kernel
noncomputable def c234 : VerifiedNonhalting4 := ⟨c234M,
  GhostNGram.check_neverHalts c234M c234S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c234t_closed)⟩
noncomputable def c235M : Machine 4 := unpackMachine4 789135397
noncomputable def c235t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x30cccce00cc3f203c4ccd0338f3130c7c310c300300cc300ccc33f31
noncomputable def c235S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c235t⟩
theorem c235t_closed : every (GhostNGram.checkLocal c235M c235S 1) c235t.values = true := by
  decide +kernel
noncomputable def c235 : VerifiedNonhalting4 := ⟨c235M,
  GhostNGram.check_neverHalts c235M c235S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c235t_closed)⟩
noncomputable def c236M : Machine 4 := unpackMachine4 821135397
noncomputable def c236tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cf10fc7c3103c4cf1c3303cc00c03f0c0333cc
noncomputable def c236tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cccffe30cc3330fc8cfeffc4ccd3f343fe
noncomputable def c236t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c236tl c236tr
noncomputable def c236S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c236t⟩
theorem c236tl_closed : every (GhostNGram.checkLocal c236M c236S 1) c236tl.values = true := by
  decide +kernel
theorem c236tr_closed : every (GhostNGram.checkLocal c236M c236S 1) c236tr.values = true := by
  decide +kernel
theorem c236t_closed : every (GhostNGram.checkLocal c236M c236S 1) c236t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c236tl c236tr (by decide +kernel) c236tl_closed c236tr_closed
noncomputable def c236 : VerifiedNonhalting4 := ⟨c236M,
  GhostNGram.check_neverHalts c236M c236S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c236t_closed)⟩
noncomputable def c237M : Machine 4 := unpackMachine4 897935397
noncomputable def c237t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3c330fc8c3303c4030c030ccd
noncomputable def c237S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c237t⟩
theorem c237t_closed : every (GhostNGram.checkLocal c237M c237S 1) c237t.values = true := by
  decide +kernel
noncomputable def c237 : VerifiedNonhalting4 := ⟨c237M,
  GhostNGram.check_neverHalts c237M c237S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c237t_closed)⟩
noncomputable def c238M : Machine 4 := unpackMachine4 1025935397
noncomputable def c238t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf3330cc3333f343f133343f2cf300ccc33300c00c00f0cc300f1
noncomputable def c238S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c238t⟩
theorem c238t_closed : every (GhostNGram.checkLocal c238M c238S 1) c238t.values = true := by
  decide +kernel
noncomputable def c238 : VerifiedNonhalting4 := ⟨c238M,
  GhostNGram.check_neverHalts c238M c238S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c238t_closed)⟩
noncomputable def c239M : Machine 4 := unpackMachine4 1089935397
noncomputable def c239t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3333343f200cc0f100c000cc0300cd
noncomputable def c239S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c239t⟩
theorem c239t_closed : every (GhostNGram.checkLocal c239M c239S 1) c239t.values = true := by
  decide +kernel
noncomputable def c239 : VerifiedNonhalting4 := ⟨c239M,
  GhostNGram.check_neverHalts c239M c239S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c239t_closed)⟩
noncomputable def c240M : Machine 4 := unpackMachine4 1173135397
noncomputable def c240t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3333343f2033b30c00c0330c0300f1
noncomputable def c240S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c240t⟩
theorem c240t_closed : every (GhostNGram.checkLocal c240M c240S 1) c240t.values = true := by
  decide +kernel
noncomputable def c240 : VerifiedNonhalting4 := ⟨c240M,
  GhostNGram.check_neverHalts c240M c240S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c240t_closed)⟩
noncomputable def c241M : Machine 4 := unpackMachine4 1182735397
noncomputable def c241tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf133c730cc3333ccc3c33f000c3030ccc300c
noncomputable def c241tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3333ccc0ce0f38c333f340f23034f0d33343f2
noncomputable def c241t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c241tl c241tr
noncomputable def c241S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c241t⟩
theorem c241tl_closed : every (GhostNGram.checkLocal c241M c241S 1) c241tl.values = true := by
  decide +kernel
theorem c241tr_closed : every (GhostNGram.checkLocal c241M c241S 1) c241tr.values = true := by
  decide +kernel
theorem c241t_closed : every (GhostNGram.checkLocal c241M c241S 1) c241t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c241tl c241tr (by decide +kernel) c241tl_closed c241tr_closed
noncomputable def c241 : VerifiedNonhalting4 := ⟨c241M,
  GhostNGram.check_neverHalts c241M c241S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c241t_closed)⟩
noncomputable def c242M : Machine 4 := unpackMachine4 1205135397
noncomputable def c242t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30ccf330fc8ccd3f340fe03c70cccf3300c00c03f0cc303f1
noncomputable def c242S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c242t⟩
theorem c242t_closed : every (GhostNGram.checkLocal c242M c242S 1) c242t.values = true := by
  decide +kernel
noncomputable def c242 : VerifiedNonhalting4 := ⟨c242M,
  GhostNGram.check_neverHalts c242M c242S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c242t_closed)⟩
noncomputable def c243M : Machine 4 := unpackMachine4 1214735397
noncomputable def c243t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf330fcc0fe3f343f230cf3cc03c730c00c300cc330ccd
noncomputable def c243S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c243t⟩
theorem c243t_closed : every (GhostNGram.checkLocal c243M c243S 1) c243t.values = true := by
  decide +kernel
noncomputable def c243 : VerifiedNonhalting4 := ⟨c243M,
  GhostNGram.check_neverHalts c243M c243S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c243t_closed)⟩
noncomputable def c244M : Machine 4 := unpackMachine4 2497935397
noncomputable def c244tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c70cccf3030c00c000cc03330c
noncomputable def c244tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c0f30fccc333f343f200ccf33
noncomputable def c244t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c244tl c244tr
noncomputable def c244S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c244t⟩
theorem c244tl_closed : every (GhostNGram.checkLocal c244M c244S 1) c244tl.values = true := by
  decide +kernel
theorem c244tr_closed : every (GhostNGram.checkLocal c244M c244S 1) c244tr.values = true := by
  decide +kernel
theorem c244t_closed : every (GhostNGram.checkLocal c244M c244S 1) c244t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c244tl c244tr (by decide +kernel) c244tl_closed c244tr_closed
noncomputable def c244 : VerifiedNonhalting4 := ⟨c244M,
  GhostNGram.check_neverHalts c244M c244S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c244t_closed)⟩
noncomputable def c245M : Machine 4 := unpackMachine4 3777935397
noncomputable def c245t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c3f230cc00d00c300c03c4ccd
noncomputable def c245S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c245t⟩
theorem c245t_closed : every (GhostNGram.checkLocal c245M c245S 1) c245t.values = true := by
  decide +kernel
noncomputable def c245 : VerifiedNonhalting4 := ⟨c245M,
  GhostNGram.check_neverHalts c245M c245S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c245t_closed)⟩
noncomputable def c246M : Machine 4 := unpackMachine4 6337935397
noncomputable def c246tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f203c4ccd3f370cc00c300ccc333cc
noncomputable def c246tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c00f0c3c0f330cc3333ccc3f3
noncomputable def c246t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 51) c246tl c246tr
noncomputable def c246S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c246t⟩
theorem c246tl_closed : every (GhostNGram.checkLocal c246M c246S 1) c246tl.values = true := by
  decide +kernel
theorem c246tr_closed : every (GhostNGram.checkLocal c246M c246S 1) c246tr.values = true := by
  decide +kernel
theorem c246t_closed : every (GhostNGram.checkLocal c246M c246S 1) c246t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 51) c246tl c246tr (by decide +kernel) c246tl_closed c246tr_closed
noncomputable def c246 : VerifiedNonhalting4 := ⟨c246M,
  GhostNGram.check_neverHalts c246M c246S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c246t_closed)⟩
noncomputable def c247M : Machine 4 := unpackMachine4 8897935397
noncomputable def c247t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf33343f230cf30c00c0330c0300f1
noncomputable def c247S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c247t⟩
theorem c247t_closed : every (GhostNGram.checkLocal c247M c247S 1) c247t.values = true := by
  decide +kernel
noncomputable def c247 : VerifiedNonhalting4 := ⟨c247M,
  GhostNGram.check_neverHalts c247M c247S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c247t_closed)⟩
noncomputable def c248M : Machine 4 := unpackMachine4 12737935397
noncomputable def c248t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcf03cc3f30ccc3f230ccf3333373cc03c730c00c300cc330fcd
noncomputable def c248S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c248t⟩
theorem c248t_closed : every (GhostNGram.checkLocal c248M c248S 1) c248t.values = true := by
  decide +kernel
noncomputable def c248 : VerifiedNonhalting4 := ⟨c248M,
  GhostNGram.check_neverHalts c248M c248S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c248t_closed)⟩
noncomputable def c249M : Machine 4 := unpackMachine4 15297935397
noncomputable def c249tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30cccf3030ccc30f0c003300c00c0c303cc0c0c
noncomputable def c249tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f03fcf3303cc3f30fc80330334ccd3f34c33
noncomputable def c249t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c249tl c249tr
noncomputable def c249S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c249t⟩
theorem c249tl_closed : every (GhostNGram.checkLocal c249M c249S 1) c249tl.values = true := by
  decide +kernel
theorem c249tr_closed : every (GhostNGram.checkLocal c249M c249S 1) c249tr.values = true := by
  decide +kernel
theorem c249t_closed : every (GhostNGram.checkLocal c249M c249S 1) c249t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c249tl c249tr (by decide +kernel) c249tl_closed c249tr_closed
noncomputable def c249 : VerifiedNonhalting4 := ⟨c249M,
  GhostNGram.check_neverHalts c249M c249S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c249t_closed)⟩
noncomputable def c250M : Machine 4 := unpackMachine4 19137935397
noncomputable def c250t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ffcff30ffc3f03fc3f230cc0f100c300c3337c33
noncomputable def c250S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c250t⟩
theorem c250t_closed : every (GhostNGram.checkLocal c250M c250S 1) c250t.values = true := by
  decide +kernel
noncomputable def c250 : VerifiedNonhalting4 := ⟨c250M,
  GhostNGram.check_neverHalts c250M c250S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c250t_closed)⟩
noncomputable def c251M : Machine 4 := unpackMachine4 21697935397
noncomputable def c251t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ccc0ff0fc8ccd3f34c3303c70cccf3300c00c03f0cc303f1
noncomputable def c251S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c251t⟩
theorem c251t_closed : every (GhostNGram.checkLocal c251M c251S 1) c251t.values = true := by
  decide +kernel
noncomputable def c251 : VerifiedNonhalting4 := ⟨c251M,
  GhostNGram.check_neverHalts c251M c251S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c251t_closed)⟩
noncomputable def c252M : Machine 4 := unpackMachine4 22977935397
noncomputable def c252t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf3303fc3f23334fcd30cf3cc03c730c00c300cc3303f1
noncomputable def c252S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c252t⟩
theorem c252t_closed : every (GhostNGram.checkLocal c252M c252S 1) c252t.values = true := by
  decide +kernel
noncomputable def c252 : VerifiedNonhalting4 := ⟨c252M,
  GhostNGram.check_neverHalts c252M c252S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c252t_closed)⟩
noncomputable def c253M : Machine 4 := unpackMachine4 24257935397
noncomputable def c253t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xff0fc8c3303c4030c030ccd
noncomputable def c253S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c253t⟩
theorem c253t_closed : every (GhostNGram.checkLocal c253M c253S 1) c253t.values = true := by
  decide +kernel
noncomputable def c253 : VerifiedNonhalting4 := ⟨c253M,
  GhostNGram.check_neverHalts c253M c253S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c253t_closed)⟩
noncomputable def c254M : Machine 4 := unpackMachine4 25537935397
noncomputable def c254t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f303fcc333f343f23ccf3cc03c730c00c300cc330ccd
noncomputable def c254S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c254t⟩
theorem c254t_closed : every (GhostNGram.checkLocal c254M c254S 1) c254t.values = true := by
  decide +kernel
noncomputable def c254 : VerifiedNonhalting4 := ⟨c254M,
  GhostNGram.check_neverHalts c254M c254S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c254t_closed)⟩
noncomputable def c255M : Machine 4 := unpackMachine4 1935437
noncomputable def c255t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fcbff20fc8ccdf3373f203340f1c3c403c00c0c30c0f30cd
noncomputable def c255S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c255t⟩
theorem c255t_closed : every (GhostNGram.checkLocal c255M c255S 1) c255t.values = true := by
  decide +kernel
noncomputable def c255 : VerifiedNonhalting4 := ⟨c255M,
  GhostNGram.check_neverHalts c255M c255S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c255t_closed)⟩
noncomputable def c256M : Machine 4 := unpackMachine4 3854735457
noncomputable def c256t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf033b0ce3fc83f2cfcbff2f3370f13334c3100c303c03c4032
noncomputable def c256S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c256t⟩
theorem c256t_closed : every (GhostNGram.checkLocal c256M c256S 1) c256t.values = true := by
  decide +kernel
noncomputable def c256 : VerifiedNonhalting4 := ⟨c256M,
  GhostNGram.check_neverHalts c256M c256S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c256t_closed)⟩
noncomputable def c257M : Machine 4 := unpackMachine4 16654735457
noncomputable def c257tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc32c3c4ccdf337c3100c303c30c40f1
noncomputable def c257tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303f333bcce00fc0cecfc8ff2ffcb0ce
noncomputable def c257t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c257tl c257tr
noncomputable def c257S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c257t⟩
theorem c257tl_closed : every (GhostNGram.checkLocal c257M c257S 1) c257tl.values = true := by
  decide +kernel
theorem c257tr_closed : every (GhostNGram.checkLocal c257M c257S 1) c257tr.values = true := by
  decide +kernel
theorem c257t_closed : every (GhostNGram.checkLocal c257M c257S 1) c257t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c257tl c257tr (by decide +kernel) c257tl_closed c257tr_closed
noncomputable def c257 : VerifiedNonhalting4 := ⟨c257M,
  GhostNGram.check_neverHalts c257M c257S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c257t_closed)⟩
noncomputable def c258M : Machine 4 := unpackMachine4 94735457
noncomputable def c258tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc0fc03fc0cff0300f003f0000c0c030303c0c3f0
noncomputable def c258tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3ff10cfc733f103fc430f133ff33031003c730f1
noncomputable def c258tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50172) c258tll c258tlr
noncomputable def c258trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xff20ff373fcd00fc833cdcc03430cdcc33733cd
noncomputable def c258trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33f03ccc0c0f030fc0ccfce00f38c3ce03f383303
noncomputable def c258tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49358) c258trl c258trr
noncomputable def c258t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212977) c258tl c258tr
noncomputable def c258S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0xcc3300), c258t⟩
theorem c258tll_closed : every (GhostNGram.checkLocal c258M c258S 2) c258tll.values = true := by
  decide +kernel
theorem c258tlr_closed : every (GhostNGram.checkLocal c258M c258S 2) c258tlr.values = true := by
  decide +kernel
theorem c258tl_closed : every (GhostNGram.checkLocal c258M c258S 2) c258tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50172) c258tll c258tlr (by decide +kernel) c258tll_closed c258tlr_closed
theorem c258trl_closed : every (GhostNGram.checkLocal c258M c258S 2) c258trl.values = true := by
  decide +kernel
theorem c258trr_closed : every (GhostNGram.checkLocal c258M c258S 2) c258trr.values = true := by
  decide +kernel
theorem c258tr_closed : every (GhostNGram.checkLocal c258M c258S 2) c258tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49358) c258trl c258trr (by decide +kernel) c258trl_closed c258trr_closed
theorem c258t_closed : every (GhostNGram.checkLocal c258M c258S 2) c258t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212977) c258tl c258tr (by decide +kernel) c258tl_closed c258tr_closed
noncomputable def c258 : VerifiedNonhalting4 := ⟨c258M,
  GhostNGram.check_neverHalts c258M c258S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c258t_closed)⟩
noncomputable def c259M : Machine 4 := unpackMachine4 158735457
noncomputable def c259tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc8ccdf3340f100c303c30c70f1
noncomputable def c259tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc0f3033c0f0ce3fcbff20338303
noncomputable def c259t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c259tl c259tr
noncomputable def c259S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c259t⟩
theorem c259tl_closed : every (GhostNGram.checkLocal c259M c259S 1) c259tl.values = true := by
  decide +kernel
theorem c259tr_closed : every (GhostNGram.checkLocal c259M c259S 1) c259tr.values = true := by
  decide +kernel
theorem c259t_closed : every (GhostNGram.checkLocal c259M c259S 1) c259t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c259tl c259tr (by decide +kernel) c259tl_closed c259tr_closed
noncomputable def c259 : VerifiedNonhalting4 := ⟨c259M,
  GhostNGram.check_neverHalts c259M c259S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c259t_closed)⟩
noncomputable def c260M : Machine 4 := unpackMachine4 222735457
noncomputable def c260tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcc33730f1cc03430cdcc0c400f1000c0c030300f030f1
noncomputable def c260tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcfc0f330303c0c3f0300f38c3ce00fc8c3f2303383303
noncomputable def c260t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49394) c260tl c260tr
noncomputable def c260S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xcc3300), c260t⟩
theorem c260tl_closed : every (GhostNGram.checkLocal c260M c260S 2) c260tl.values = true := by
  decide +kernel
theorem c260tr_closed : every (GhostNGram.checkLocal c260M c260S 2) c260tr.values = true := by
  decide +kernel
theorem c260t_closed : every (GhostNGram.checkLocal c260M c260S 2) c260t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49394) c260tl c260tr (by decide +kernel) c260tl_closed c260tr_closed
noncomputable def c260 : VerifiedNonhalting4 := ⟨c260M,
  GhostNGram.check_neverHalts c260M c260S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c260t_closed)⟩
noncomputable def c261M : Machine 4 := unpackMachine4 414735457
noncomputable def c261tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcfcc400f1cccc73c310ccc43f3133cf0cc3c30cf0c03c000c00c30030f33031
noncomputable def c261tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcc0c3f0333f38ccce30f380303303383ccd00fcb3ff1cf3c733f10c3340cce
noncomputable def c261t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209137) c261tl c261tr
noncomputable def c261S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c261t⟩
theorem c261tl_closed : every (GhostNGram.checkLocal c261M c261S 2) c261tl.values = true := by
  decide +kernel
theorem c261tr_closed : every (GhostNGram.checkLocal c261M c261S 2) c261tr.values = true := by
  decide +kernel
theorem c261t_closed : every (GhostNGram.checkLocal c261M c261S 2) c261t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209137) c261tl c261tr (by decide +kernel) c261tl_closed c261tr_closed
noncomputable def c261 : VerifiedNonhalting4 := ⟨c261M,
  GhostNGram.check_neverHalts c261M c261S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c261t_closed)⟩
noncomputable def c262M : Machine 4 := unpackMachine4 478735457
noncomputable def c262tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xcf1cf3c73031003c730f1300f0c33c000c0033003cc0cf3c
noncomputable def c262tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc0cc3ce33f3833030f33403f2cffc40c0d0c334c0ce
noncomputable def c262t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209905) c262tl c262tr
noncomputable def c262S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0x3300), c262t⟩
theorem c262tl_closed : every (GhostNGram.checkLocal c262M c262S 2) c262tl.values = true := by
  decide +kernel
theorem c262tr_closed : every (GhostNGram.checkLocal c262M c262S 2) c262tr.values = true := by
  decide +kernel
theorem c262t_closed : every (GhostNGram.checkLocal c262M c262S 2) c262t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209905) c262tl c262tr (by decide +kernel) c262tl_closed c262tr_closed
noncomputable def c262 : VerifiedNonhalting4 := ⟨c262M,
  GhostNGram.check_neverHalts c262M c262S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c262t_closed)⟩
noncomputable def c263M : Machine 4 := unpackMachine4 542735457
noncomputable def c263tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf0c43031cc0c4c33c000c0c03c330f0cf3c
noncomputable def c263tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xccfc730f1cf3c73f310ccc733310fcc400f1
noncomputable def c263tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212017) c263tll c263tlr
noncomputable def c263tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfc0c03030cc0ccfce33338c3ce0000cc0ce0303800ce030c830cd0f334003200fc80cce
noncomputable def c263t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212977) c263tl c263tr
noncomputable def c263S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c263t⟩
theorem c263tll_closed : every (GhostNGram.checkLocal c263M c263S 2) c263tll.values = true := by
  decide +kernel
theorem c263tlr_closed : every (GhostNGram.checkLocal c263M c263S 2) c263tlr.values = true := by
  decide +kernel
theorem c263tl_closed : every (GhostNGram.checkLocal c263M c263S 2) c263tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212017) c263tll c263tlr (by decide +kernel) c263tll_closed c263tlr_closed
theorem c263tr_closed : every (GhostNGram.checkLocal c263M c263S 2) c263tr.values = true := by
  decide +kernel
theorem c263t_closed : every (GhostNGram.checkLocal c263M c263S 2) c263t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212977) c263tl c263tr (by decide +kernel) c263tl_closed c263tr_closed
noncomputable def c263 : VerifiedNonhalting4 := ⟨c263M,
  GhostNGram.check_neverHalts c263M c263S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c263t_closed)⟩
noncomputable def c264M : Machine 4 := unpackMachine4 734735457
noncomputable def c264tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x30cdcc3c7300d003c4c3fccc0c430f1303f0f3f0300f0f0f0000c0c0300cfc003fc
noncomputable def c264tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xfccf3f33cccccc3ce0cccc0f333033b3fcd00fc80fcd0cf3733cd0ff3403ce
noncomputable def c264t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209101) c264tl c264tr
noncomputable def c264S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xcc3300), c264t⟩
theorem c264tl_closed : every (GhostNGram.checkLocal c264M c264S 2) c264tl.values = true := by
  decide +kernel
theorem c264tr_closed : every (GhostNGram.checkLocal c264M c264S 2) c264tr.values = true := by
  decide +kernel
theorem c264t_closed : every (GhostNGram.checkLocal c264M c264S 2) c264t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209101) c264tl c264tr (by decide +kernel) c264tl_closed c264tr_closed
noncomputable def c264 : VerifiedNonhalting4 := ⟨c264M,
  GhostNGram.check_neverHalts c264M c264S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c264t_closed)⟩
noncomputable def c265M : Machine 4 := unpackMachine4 1054735457
noncomputable def c265tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x303f00cfc300f0c33c33cf0ccf030fc0c0f0000c0c030033c0cff0
noncomputable def c265tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xffc73ff100fc433f1ccfc430f1cc3c7303130ff0cffc003c73cf1
noncomputable def c265tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52476) c265tll c265tlr
noncomputable def c265trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xff373fcdcf33433cdccf3430cdcc3343f0d0cc37330dcfc343ccd
noncomputable def c265trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f33cfccc3333ccccc0f3330f380fce03fc8c0ce00f38cfce
noncomputable def c265tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1010) c265trl c265trr
noncomputable def c265t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208909) c265tl c265tr
noncomputable def c265S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 4 3 2 0xcc3300), c265t⟩
theorem c265tll_closed : every (GhostNGram.checkLocal c265M c265S 2) c265tll.values = true := by
  decide +kernel
theorem c265tlr_closed : every (GhostNGram.checkLocal c265M c265S 2) c265tlr.values = true := by
  decide +kernel
theorem c265tl_closed : every (GhostNGram.checkLocal c265M c265S 2) c265tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52476) c265tll c265tlr (by decide +kernel) c265tll_closed c265tlr_closed
theorem c265trl_closed : every (GhostNGram.checkLocal c265M c265S 2) c265trl.values = true := by
  decide +kernel
theorem c265trr_closed : every (GhostNGram.checkLocal c265M c265S 2) c265trr.values = true := by
  decide +kernel
theorem c265tr_closed : every (GhostNGram.checkLocal c265M c265S 2) c265tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1010) c265trl c265trr (by decide +kernel) c265trl_closed c265trr_closed
theorem c265t_closed : every (GhostNGram.checkLocal c265M c265S 2) c265t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208909) c265tl c265tr (by decide +kernel) c265tl_closed c265tr_closed
noncomputable def c265 : VerifiedNonhalting4 := ⟨c265M,
  GhostNGram.check_neverHalts c265M c265S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c265t_closed)⟩
noncomputable def c266M : Machine 4 := unpackMachine4 1118735457
noncomputable def c266tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcf3c433f1033c430f1cc3c43cf1cc0c40f3c33cf0033c000c0c03c30cf000f1
noncomputable def c266tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3ccc3f3333f38c3ce03f383333303383ccd00fc830cd0ffc73ff10333403ce
noncomputable def c266t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209905) c266tl c266tr
noncomputable def c266S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0x3300), c266t⟩
theorem c266tl_closed : every (GhostNGram.checkLocal c266M c266S 2) c266tl.values = true := by
  decide +kernel
theorem c266tr_closed : every (GhostNGram.checkLocal c266M c266S 2) c266tr.values = true := by
  decide +kernel
theorem c266t_closed : every (GhostNGram.checkLocal c266M c266S 2) c266t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209905) c266tl c266tr (by decide +kernel) c266tl_closed c266tr_closed
noncomputable def c266 : VerifiedNonhalting4 := ⟨c266M,
  GhostNGram.check_neverHalts c266M c266S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c266t_closed)⟩
noncomputable def c267M : Machine 4 := unpackMachine4 1182735457
noncomputable def c267tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3ff10cfc733f1cc3c73031003c73cf130cf0cff0300f0ccf0000c0c0f030fc0cf3c
noncomputable def c267tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3f330cccc0f3333f38c3ce03f380333303380cf200fc830cd0cc343f0d0f3340cce
noncomputable def c267t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212977) c267tl c267tr
noncomputable def c267S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0x3300), c267t⟩
theorem c267tl_closed : every (GhostNGram.checkLocal c267M c267S 2) c267tl.values = true := by
  decide +kernel
theorem c267tr_closed : every (GhostNGram.checkLocal c267M c267S 2) c267tr.values = true := by
  decide +kernel
theorem c267t_closed : every (GhostNGram.checkLocal c267M c267S 2) c267t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212977) c267tl c267tr (by decide +kernel) c267tl_closed c267tr_closed
noncomputable def c267 : VerifiedNonhalting4 := ⟨c267M,
  GhostNGram.check_neverHalts c267M c267S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c267t_closed)⟩
noncomputable def c268M : Machine 4 := unpackMachine4 3886735457
noncomputable def c268t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc0f03fb0fe3fc83f2cfcbff2f3370f13334c3100c303c03c7032
noncomputable def c268S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c268t⟩
theorem c268t_closed : every (GhostNGram.checkLocal c268M c268S 1) c268t.values = true := by
  decide +kernel
noncomputable def c268 : VerifiedNonhalting4 := ⟨c268M,
  GhostNGram.check_neverHalts c268M c268S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c268t_closed)⟩
noncomputable def c269M : Machine 4 := unpackMachine4 16686735457
noncomputable def c269tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c32c3c4ccdf337c3100c303c30c40f1
noncomputable def c269tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3f33fbcfe30fc0fecfc8ff2ffcb0fe
noncomputable def c269t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c269tl c269tr
noncomputable def c269S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c269t⟩
theorem c269tl_closed : every (GhostNGram.checkLocal c269M c269S 1) c269tl.values = true := by
  decide +kernel
theorem c269tr_closed : every (GhostNGram.checkLocal c269M c269S 1) c269tr.values = true := by
  decide +kernel
theorem c269t_closed : every (GhostNGram.checkLocal c269M c269S 1) c269t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c269tl c269tr (by decide +kernel) c269tl_closed c269tr_closed
noncomputable def c269 : VerifiedNonhalting4 := ⟨c269M,
  GhostNGram.check_neverHalts c269M c269S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c269t_closed)⟩
noncomputable def c270M : Machine 4 := unpackMachine4 126735457
noncomputable def c270tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x330f1cc0373031003c430f1303f003fc000c0c030300f0c3fc
noncomputable def c270tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcff0f33c303f0c3fc300ff8c3fecc33403f2303f833c3
noncomputable def c270t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12493) c270tl c270tr
noncomputable def c270S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xcc3300), c270t⟩
theorem c270tl_closed : every (GhostNGram.checkLocal c270M c270S 2) c270tl.values = true := by
  decide +kernel
theorem c270tr_closed : every (GhostNGram.checkLocal c270M c270S 2) c270tr.values = true := by
  decide +kernel
theorem c270t_closed : every (GhostNGram.checkLocal c270M c270S 2) c270t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12493) c270tl c270tr (by decide +kernel) c270tl_closed c270tr_closed
noncomputable def c270 : VerifiedNonhalting4 := ⟨c270M,
  GhostNGram.check_neverHalts c270M c270S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c270t_closed)⟩
noncomputable def c271M : Machine 4 := unpackMachine4 190735457
noncomputable def c271tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3340cdc334ccd30c40f100c003cc0f30f1
noncomputable def c271tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fc30f0f3c33f0c0fecfc8ff2ffcb0fe
noncomputable def c271t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c271tl c271tr
noncomputable def c271S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c271t⟩
theorem c271tl_closed : every (GhostNGram.checkLocal c271M c271S 1) c271tl.values = true := by
  decide +kernel
theorem c271tr_closed : every (GhostNGram.checkLocal c271M c271S 1) c271tr.values = true := by
  decide +kernel
theorem c271t_closed : every (GhostNGram.checkLocal c271M c271S 1) c271t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c271tl c271tr (by decide +kernel) c271tl_closed c271tr_closed
noncomputable def c271 : VerifiedNonhalting4 := ⟨c271M,
  GhostNGram.check_neverHalts c271M c271S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c271t_closed)⟩
noncomputable def c272M : Machine 4 := unpackMachine4 254735457
noncomputable def c272tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc8ccdf3340f100c303c30c70f1
noncomputable def c272tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff0f3c33f0f0fe3fcbff203f83c3
noncomputable def c272t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c272tl c272tr
noncomputable def c272S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c272t⟩
theorem c272tl_closed : every (GhostNGram.checkLocal c272M c272S 1) c272tl.values = true := by
  decide +kernel
theorem c272tr_closed : every (GhostNGram.checkLocal c272M c272S 1) c272tr.values = true := by
  decide +kernel
theorem c272t_closed : every (GhostNGram.checkLocal c272M c272S 1) c272t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c272tl c272tr (by decide +kernel) c272tl_closed c272tr_closed
noncomputable def c272 : VerifiedNonhalting4 := ⟨c272M,
  GhostNGram.check_neverHalts c272M c272S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c272t_closed)⟩
noncomputable def c273M : Machine 4 := unpackMachine4 446735457
noncomputable def c273tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xccfc400f1033c433f103cf0cf3c000c00f30300f33031
noncomputable def c273tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xff0ccffe0cf0c0fc300fc8c0fecffc430cd0f3340ffe
noncomputable def c273t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16369) c273tl c273tr
noncomputable def c273S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0x3300), c273t⟩
theorem c273tl_closed : every (GhostNGram.checkLocal c273M c273S 2) c273tl.values = true := by
  decide +kernel
theorem c273tr_closed : every (GhostNGram.checkLocal c273M c273S 2) c273tr.values = true := by
  decide +kernel
theorem c273t_closed : every (GhostNGram.checkLocal c273M c273S 2) c273t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16369) c273tl c273tr (by decide +kernel) c273tl_closed c273tr_closed
noncomputable def c273 : VerifiedNonhalting4 := ⟨c273M,
  GhostNGram.check_neverHalts c273M c273S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c273t_closed)⟩
noncomputable def c274M : Machine 4 := unpackMachine4 510735457
noncomputable def c274tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2b5800ad4f4003002b7b6007800ad4f43d6002b53d0f0500aded800000000600078000048c82740001e52b0500aded8
noncomputable def c274tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xf5815bd9a93d6056d9496b5815b652501e056f66a400015b6c1d4e9e0000a040000003281000e000e05407815b6525
noncomputable def c274tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1032000111233) c274tll c274tlr
noncomputable def c274trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x37b3382ad6a56f613400015bd9e100000194e0807a95bd84d3c1200174d6b048005d35000e56f6134f5a95bd84d
noncomputable def c274trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xac1202b6dac00380adb433c1202b6dacf5ab7b3ac282740015af8003b7b3ac201eadeceb0ab5ab7b3ac2
noncomputable def c274tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 32212276902) c274trl c274trr
noncomputable def c274t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2978582616489) c274tl c274tr
noncomputable def c274S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x15bd015a00140018000), (unpackWindows 11 3 5 0x104eab5a9eb501eb5ac0f5800f0ac1278240038000), c274t⟩
theorem c274tll_closed : every (GhostNGram.checkLocal c274M c274S 2) c274tll.values = true := by
  decide +kernel
theorem c274tlr_closed : every (GhostNGram.checkLocal c274M c274S 2) c274tlr.values = true := by
  decide +kernel
theorem c274tl_closed : every (GhostNGram.checkLocal c274M c274S 2) c274tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1032000111233) c274tll c274tlr (by decide +kernel) c274tll_closed c274tlr_closed
theorem c274trl_closed : every (GhostNGram.checkLocal c274M c274S 2) c274trl.values = true := by
  decide +kernel
theorem c274trr_closed : every (GhostNGram.checkLocal c274M c274S 2) c274trr.values = true := by
  decide +kernel
theorem c274tr_closed : every (GhostNGram.checkLocal c274M c274S 2) c274tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 32212276902) c274trl c274trr (by decide +kernel) c274trl_closed c274trr_closed
theorem c274t_closed : every (GhostNGram.checkLocal c274M c274S 2) c274t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2978582616489) c274tl c274tr (by decide +kernel) c274tl_closed c274tr_closed
noncomputable def c274 : VerifiedNonhalting4 := ⟨c274M,
  GhostNGram.check_neverHalts c274M c274S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c274t_closed)⟩
noncomputable def c275M : Machine 4 := unpackMachine4 574735457
noncomputable def c275tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcffc430cd0cfc733f10ffc400f10c3c4cf3c000c0c03ccc0c43cf1
noncomputable def c275tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3f0c3fc333ff80cc30cf0cc0fe00ff803f200cc80f3203cf80ffe
noncomputable def c275t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15565) c275tl c275tr
noncomputable def c275S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0x3300), c275t⟩
theorem c275tl_closed : every (GhostNGram.checkLocal c275M c275S 2) c275tl.values = true := by
  decide +kernel
theorem c275tr_closed : every (GhostNGram.checkLocal c275M c275S 2) c275tr.values = true := by
  decide +kernel
theorem c275t_closed : every (GhostNGram.checkLocal c275M c275S 2) c275t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15565) c275tl c275tr (by decide +kernel) c275tl_closed c275tr_closed
noncomputable def c275 : VerifiedNonhalting4 := ⟨c275M,
  GhostNGram.check_neverHalts c275M c275S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c275t_closed)⟩
noncomputable def c276M : Machine 4 := unpackMachine4 830735457
noncomputable def c276tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc8ccdf3340f100c303c30c70f1
noncomputable def c276tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcf3f33fcf0fe3fcbff203f83f3
noncomputable def c276t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c276tl c276tr
noncomputable def c276S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c276t⟩
theorem c276tl_closed : every (GhostNGram.checkLocal c276M c276S 1) c276tl.values = true := by
  decide +kernel
theorem c276tr_closed : every (GhostNGram.checkLocal c276M c276S 1) c276tr.values = true := by
  decide +kernel
theorem c276t_closed : every (GhostNGram.checkLocal c276M c276S 1) c276t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c276tl c276tr (by decide +kernel) c276tl_closed c276tr_closed
noncomputable def c276 : VerifiedNonhalting4 := ⟨c276M,
  GhostNGram.check_neverHalts c276M c276S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c276t_closed)⟩
noncomputable def c277M : Machine 4 := unpackMachine4 1086735457
noncomputable def c277tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x30cd03fc7300d0c3c73031003c730f103ff0c0fc30ff00ff0000c0c030300f0cffc
noncomputable def c277tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xffcf3ff3ccfccc3fe0cfcc0ff3303f803f203fc83fcd0cf3733cdcff3403fe
noncomputable def c277t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209101) c277tl c277tr
noncomputable def c277S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0xcc3300), c277t⟩
theorem c277tl_closed : every (GhostNGram.checkLocal c277M c277S 2) c277tl.values = true := by
  decide +kernel
theorem c277tr_closed : every (GhostNGram.checkLocal c277M c277S 2) c277tr.values = true := by
  decide +kernel
theorem c277t_closed : every (GhostNGram.checkLocal c277M c277S 2) c277t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209101) c277tl c277tr (by decide +kernel) c277tl_closed c277tr_closed
noncomputable def c277 : VerifiedNonhalting4 := ⟨c277M,
  GhostNGram.check_neverHalts c277M c277S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c277t_closed)⟩
noncomputable def c278M : Machine 4 := unpackMachine4 1150735457
noncomputable def c278t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcfcc0fcd00fc8c0fecc0c400f1000c0c03c00ff030cd
noncomputable def c278S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0x3300), c278t⟩
theorem c278t_closed : every (GhostNGram.checkLocal c278M c278S 2) c278t.values = true := by
  decide +kernel
noncomputable def c278 : VerifiedNonhalting4 := ⟨c278M,
  GhostNGram.check_neverHalts c278M c278S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c278t_closed)⟩
noncomputable def c279M : Machine 4 := unpackMachine4 1214735457
noncomputable def c279tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcc33433cdcc03430f1cc3c430cdcc0c4c3fc33ff0c03c000c0c030303f000f1
noncomputable def c279tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xffcf3ff3ccfcccffe0cfcc0ff330ff8c0fe00ff803f20ff373fcd03fc80ffe
noncomputable def c279t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209869) c279tl c279tr
noncomputable def c279S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0xcc3300), c279t⟩
theorem c279tl_closed : every (GhostNGram.checkLocal c279M c279S 2) c279tl.values = true := by
  decide +kernel
theorem c279tr_closed : every (GhostNGram.checkLocal c279M c279S 2) c279tr.values = true := by
  decide +kernel
theorem c279t_closed : every (GhostNGram.checkLocal c279M c279S 2) c279t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209869) c279tl c279tr (by decide +kernel) c279tl_closed c279tr_closed
noncomputable def c279 : VerifiedNonhalting4 := ⟨c279M,
  GhostNGram.check_neverHalts c279M c279S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c279t_closed)⟩
noncomputable def c280M : Machine 4 := unpackMachine4 1294735477
noncomputable def c280t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x300f333bcce3fc83f2cfcbff2f3370f13337c3100c303c03c4c32
noncomputable def c280S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c280t⟩
theorem c280t_closed : every (GhostNGram.checkLocal c280M c280S 1) c280t.values = true := by
  decide +kernel
noncomputable def c280 : VerifiedNonhalting4 := ⟨c280M,
  GhostNGram.check_neverHalts c280M c280S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c280t_closed)⟩
noncomputable def c281M : Machine 4 := unpackMachine4 2574735477
noncomputable def c281tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf334c323037cf10034ccdc3c7c3103c703c00c303000c4cf1
noncomputable def c281tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33f0cfff3b3ce3f3b00ff33bff2333b3f2c3c83f23fc83ce
noncomputable def c281t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c281tl c281tr
noncomputable def c281S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c281t⟩
theorem c281tl_closed : every (GhostNGram.checkLocal c281M c281S 1) c281tl.values = true := by
  decide +kernel
theorem c281tr_closed : every (GhostNGram.checkLocal c281M c281S 1) c281tr.values = true := by
  decide +kernel
theorem c281t_closed : every (GhostNGram.checkLocal c281M c281S 1) c281t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c281tl c281tr (by decide +kernel) c281tl_closed c281tr_closed
noncomputable def c281 : VerifiedNonhalting4 := ⟨c281M,
  GhostNGram.check_neverHalts c281M c281S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c281t_closed)⟩
noncomputable def c282M : Machine 4 := unpackMachine4 3854735477
noncomputable def c282tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30c8ccdf334032f0c40f100c303c30c70f1
noncomputable def c282tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300f333bcce003c0cecfc8ff2ffcb0ce
noncomputable def c282t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c282tl c282tr
noncomputable def c282S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c282t⟩
theorem c282tl_closed : every (GhostNGram.checkLocal c282M c282S 1) c282tl.values = true := by
  decide +kernel
theorem c282tr_closed : every (GhostNGram.checkLocal c282M c282S 1) c282tr.values = true := by
  decide +kernel
theorem c282t_closed : every (GhostNGram.checkLocal c282M c282S 1) c282t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c282tl c282tr (by decide +kernel) c282tl_closed c282tr_closed
noncomputable def c282 : VerifiedNonhalting4 := ⟨c282M,
  GhostNGram.check_neverHalts c282M c282S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c282t_closed)⟩
noncomputable def c283M : Machine 4 := unpackMachine4 7694735477
noncomputable def c283tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3340f1c3c40cd00f303c00c0c30f0c3c31
noncomputable def c283tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300fffc8ccef33b3f2f334c320fc8ff2
noncomputable def c283t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c283tl c283tr
noncomputable def c283S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c283t⟩
theorem c283tl_closed : every (GhostNGram.checkLocal c283M c283S 1) c283tl.values = true := by
  decide +kernel
theorem c283tr_closed : every (GhostNGram.checkLocal c283M c283S 1) c283tr.values = true := by
  decide +kernel
theorem c283t_closed : every (GhostNGram.checkLocal c283M c283S 1) c283t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c283tl c283tr (by decide +kernel) c283tl_closed c283tr_closed
noncomputable def c283 : VerifiedNonhalting4 := ⟨c283M,
  GhostNGram.check_neverHalts c283M c283S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c283t_closed)⟩
noncomputable def c284M : Machine 4 := unpackMachine4 8974735477
noncomputable def c284tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x766739cb8624e0000a0407665d9cb83cd99cbb2e007601d9cb801d8ece72e00763b2ecb83cd8ecbb2e0076000ecb800000000600076000048c3cd8003b2e0076672ecb8
noncomputable def c284tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x3bb2ebd100019cbaf4400065cebd1000f9ce62c4ec4800ebd10000ecbaf44003e5d98b101e797662c400381d98b1000e000d85407601ceba901e607662c4003bb398b1
noncomputable def c284tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 12929) c284tll c284tlr
noncomputable def c284trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x6731a1e0001975e878ec48005a1e0000e75ce0800065d73820000ecc6878003e72e65d3b120000e08079e5ce65d01e60739974003e5ce65d000eecb99740000065382
noncomputable def c284trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x28ecb9d7c00a672e75f0028ece5d1c00a67397473b140039d7c07a01d974700299765d1d89a0000717000ee75e6c8003bb31a4e00280765d1c07a65d9747
noncomputable def c284tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 31677314342) c284trl c284trr
noncomputable def c284t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 941418077) c284tl c284tr
noncomputable def c284S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x19ce5d9ce5d903b39cb9d9765ce039c00380018000), (unpackWindows 5 3 5 0xf301d876240038000), c284t⟩
theorem c284tll_closed : every (GhostNGram.checkLocal c284M c284S 2) c284tll.values = true := by
  decide +kernel
theorem c284tlr_closed : every (GhostNGram.checkLocal c284M c284S 2) c284tlr.values = true := by
  decide +kernel
theorem c284tl_closed : every (GhostNGram.checkLocal c284M c284S 2) c284tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 12929) c284tll c284tlr (by decide +kernel) c284tll_closed c284tlr_closed
theorem c284trl_closed : every (GhostNGram.checkLocal c284M c284S 2) c284trl.values = true := by
  decide +kernel
theorem c284trr_closed : every (GhostNGram.checkLocal c284M c284S 2) c284trr.values = true := by
  decide +kernel
theorem c284tr_closed : every (GhostNGram.checkLocal c284M c284S 2) c284tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 31677314342) c284trl c284trr (by decide +kernel) c284trl_closed c284trr_closed
theorem c284t_closed : every (GhostNGram.checkLocal c284M c284S 2) c284t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 941418077) c284tl c284tr (by decide +kernel) c284tl_closed c284tr_closed
noncomputable def c284 : VerifiedNonhalting4 := ⟨c284M,
  GhostNGram.check_neverHalts c284M c284S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c284t_closed)⟩
noncomputable def c285M : Machine 4 := unpackMachine4 10254735477
noncomputable def c285t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc03cccef338ff20fcb3f2ffc8c323337ccd03c4030c0f3c31c3c7c32
noncomputable def c285S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c285t⟩
theorem c285t_closed : every (GhostNGram.checkLocal c285M c285S 1) c285t.values = true := by
  decide +kernel
noncomputable def c285 : VerifiedNonhalting4 := ⟨c285M,
  GhostNGram.check_neverHalts c285M c285S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c285t_closed)⟩
noncomputable def c286M : Machine 4 := unpackMachine4 14094735477
noncomputable def c286tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30cd03c70f1033703c00c0c3000f3c31
noncomputable def c286tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303fffc8ccef33b3f2f334c320fc8ff2
noncomputable def c286t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c286tl c286tr
noncomputable def c286S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c286t⟩
theorem c286tl_closed : every (GhostNGram.checkLocal c286M c286S 1) c286tl.values = true := by
  decide +kernel
theorem c286tr_closed : every (GhostNGram.checkLocal c286M c286S 1) c286tr.values = true := by
  decide +kernel
theorem c286t_closed : every (GhostNGram.checkLocal c286M c286S 1) c286t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c286tl c286tr (by decide +kernel) c286tl_closed c286tr_closed
noncomputable def c286 : VerifiedNonhalting4 := ⟨c286M,
  GhostNGram.check_neverHalts c286M c286S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c286t_closed)⟩
noncomputable def c287M : Machine 4 := unpackMachine4 15374735477
noncomputable def c287tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc32c3c4ccdf337c3100c303c30c40f1
noncomputable def c287tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303f333bcce00fc0cecfc8ff2ffcb0ce
noncomputable def c287t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c287tl c287tr
noncomputable def c287S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c287t⟩
theorem c287tl_closed : every (GhostNGram.checkLocal c287M c287S 1) c287tl.values = true := by
  decide +kernel
theorem c287tr_closed : every (GhostNGram.checkLocal c287M c287S 1) c287tr.values = true := by
  decide +kernel
theorem c287t_closed : every (GhostNGram.checkLocal c287M c287S 1) c287t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c287tl c287tr (by decide +kernel) c287tl_closed c287tr_closed
noncomputable def c287 : VerifiedNonhalting4 := ⟨c287M,
  GhostNGram.check_neverHalts c287M c287S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c287t_closed)⟩
noncomputable def c288M : Machine 4 := unpackMachine4 16654735477
noncomputable def c288t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x303f333bcce3fc83f2cfcbff2f3370f13337c3100c303c03c4c32
noncomputable def c288S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c288t⟩
theorem c288t_closed : every (GhostNGram.checkLocal c288M c288S 1) c288t.values = true := by
  decide +kernel
noncomputable def c288 : VerifiedNonhalting4 := ⟨c288M,
  GhostNGram.check_neverHalts c288M c288S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c288t_closed)⟩
noncomputable def c289M : Machine 4 := unpackMachine4 23054735477
noncomputable def c289tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3233c8ccdf3c7c0df3340f1c3c703c00c3030f0c4cf1
noncomputable def c289tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffc3fffcecf38fcec0fcccef338ff20fcb3f2ffc83ce
noncomputable def c289t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c289tl c289tr
noncomputable def c289S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c289t⟩
theorem c289tl_closed : every (GhostNGram.checkLocal c289M c289S 1) c289tl.values = true := by
  decide +kernel
theorem c289tr_closed : every (GhostNGram.checkLocal c289M c289S 1) c289tr.values = true := by
  decide +kernel
theorem c289t_closed : every (GhostNGram.checkLocal c289M c289S 1) c289t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c289tl c289tr (by decide +kernel) c289tl_closed c289tr_closed
noncomputable def c289 : VerifiedNonhalting4 := ⟨c289M,
  GhostNGram.check_neverHalts c289M c289S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c289t_closed)⟩
noncomputable def c290M : Machine 4 := unpackMachine4 1310735477
noncomputable def c290tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c4c0fcf03f0f031c03c0c03c000c30030003c3c03c
noncomputable def c290tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf3cd3c337f0cd0cf37c3f1f03c403f130fc430cd
noncomputable def c290tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49393) c290tll c290tlr
noncomputable def c290trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33ff2fcfc80ff20ffcb33f2cc0c803f20cfc8f3f2
noncomputable def c290trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c30ff003c030f30c3f30cefffcb300e0c338c00f
noncomputable def c290tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65522) c290trl c290trr
noncomputable def c290t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259021) c290tl c290tr
noncomputable def c290S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0x3f3f30fc300), c290t⟩
theorem c290tll_closed : every (GhostNGram.checkLocal c290M c290S 2) c290tll.values = true := by
  decide +kernel
theorem c290tlr_closed : every (GhostNGram.checkLocal c290M c290S 2) c290tlr.values = true := by
  decide +kernel
theorem c290tl_closed : every (GhostNGram.checkLocal c290M c290S 2) c290tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49393) c290tll c290tlr (by decide +kernel) c290tll_closed c290tlr_closed
theorem c290trl_closed : every (GhostNGram.checkLocal c290M c290S 2) c290trl.values = true := by
  decide +kernel
theorem c290trr_closed : every (GhostNGram.checkLocal c290M c290S 2) c290trr.values = true := by
  decide +kernel
theorem c290tr_closed : every (GhostNGram.checkLocal c290M c290S 2) c290tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65522) c290trl c290trr (by decide +kernel) c290trl_closed c290trr_closed
theorem c290t_closed : every (GhostNGram.checkLocal c290M c290S 2) c290t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259021) c290tl c290tr (by decide +kernel) c290tl_closed c290tr_closed
noncomputable def c290 : VerifiedNonhalting4 := ⟨c290M,
  GhostNGram.check_neverHalts c290M c290S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c290t_closed)⟩
noncomputable def c291M : Machine 4 := unpackMachine4 2590735477
noncomputable def c291tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f23337ccd30c80f100c303cf0c70f1
noncomputable def c291tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc3f30f3c3fcce3fcbff2333830f
noncomputable def c291t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c291tl c291tr
noncomputable def c291S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c291t⟩
theorem c291tl_closed : every (GhostNGram.checkLocal c291M c291S 1) c291tl.values = true := by
  decide +kernel
theorem c291tr_closed : every (GhostNGram.checkLocal c291M c291S 1) c291tr.values = true := by
  decide +kernel
theorem c291t_closed : every (GhostNGram.checkLocal c291M c291S 1) c291t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c291tl c291tr (by decide +kernel) c291tl_closed c291tr_closed
noncomputable def c291 : VerifiedNonhalting4 := ⟨c291M,
  GhostNGram.check_neverHalts c291M c291S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c291t_closed)⟩
noncomputable def c292M : Machine 4 := unpackMachine4 7710735477
noncomputable def c292tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x189380002810000000ca04076564a4bc002159292f0000564a7c0000f5929ec0076164a4bc00000000600076000048c000e5929ec0008164a4bc
noncomputable def c292tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x626f5ad6b2609b80b5ac9626e5ad6b2609b96b5ac9626e0016b2609b8005ac9000e000d854003c94f6150001253e07589b80b5ac9
noncomputable def c292tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 76870273) c292tll c292tlr
noncomputable def c292trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x4135acaea8ec496b2baa04125acaea8ec4d6b2baa3b120016478ec480b2baa3b120000e0800000653820000a794e0810480b2baa
noncomputable def c292trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x215ac949c07616b252700205ac949c07656b25273b135ad6578104d6b595e041202d6578ec496b595e04125ad657807600b2527
noncomputable def c292tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1014820985182) c292trl c292trr
noncomputable def c292t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2240855890633) c292tl c292tr
noncomputable def c292S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0xad6a5ad405ad6b22d6402ca4a7d64a2c9400140018000), (unpackWindows 6 3 5 0x800ec041276240038000), c292t⟩
theorem c292tll_closed : every (GhostNGram.checkLocal c292M c292S 2) c292tll.values = true := by
  decide +kernel
theorem c292tlr_closed : every (GhostNGram.checkLocal c292M c292S 2) c292tlr.values = true := by
  decide +kernel
theorem c292tl_closed : every (GhostNGram.checkLocal c292M c292S 2) c292tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 76870273) c292tll c292tlr (by decide +kernel) c292tll_closed c292tlr_closed
theorem c292trl_closed : every (GhostNGram.checkLocal c292M c292S 2) c292trl.values = true := by
  decide +kernel
theorem c292trr_closed : every (GhostNGram.checkLocal c292M c292S 2) c292trr.values = true := by
  decide +kernel
theorem c292tr_closed : every (GhostNGram.checkLocal c292M c292S 2) c292tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1014820985182) c292trl c292trr (by decide +kernel) c292trl_closed c292trr_closed
theorem c292t_closed : every (GhostNGram.checkLocal c292M c292S 2) c292t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2240855890633) c292tl c292tr (by decide +kernel) c292tl_closed c292tr_closed
noncomputable def c292 : VerifiedNonhalting4 := ⟨c292M,
  GhostNGram.check_neverHalts c292M c292S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c292t_closed)⟩
noncomputable def c293M : Machine 4 := unpackMachine4 14110735477
noncomputable def c293tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf34ccdf3340cd03c70f1c3370fcc0f00fcf3c003030c0cf000f3c31
noncomputable def c293tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcff33f3cff03ff33803f0cfcc0e3fcbff20fc8fcdff34c32cfc8cce
noncomputable def c293t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13261) c293tl c293tr
noncomputable def c293S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c293t⟩
theorem c293tl_closed : every (GhostNGram.checkLocal c293M c293S 1) c293tl.values = true := by
  decide +kernel
theorem c293tr_closed : every (GhostNGram.checkLocal c293M c293S 1) c293tr.values = true := by
  decide +kernel
theorem c293t_closed : every (GhostNGram.checkLocal c293M c293S 1) c293t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13261) c293tl c293tr (by decide +kernel) c293tl_closed c293tr_closed
noncomputable def c293 : VerifiedNonhalting4 := ⟨c293M,
  GhostNGram.check_neverHalts c293M c293S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c293t_closed)⟩
noncomputable def c294M : Machine 4 := unpackMachine4 16670735477
noncomputable def c294tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x30f2cc3c8f0cd3c03430cdcc0c8f031003c4c03c000c3c030f00f0f0f1
noncomputable def c294tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x33cffcf3f30cffc33f03cfc33ceccf3830ce0cfcb33f2cc338033f
noncomputable def c294t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1010) c294tl c294tr
noncomputable def c294S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0x3f30fc300), c294t⟩
theorem c294tl_closed : every (GhostNGram.checkLocal c294M c294S 2) c294tl.values = true := by
  decide +kernel
theorem c294tr_closed : every (GhostNGram.checkLocal c294M c294S 2) c294tr.values = true := by
  decide +kernel
theorem c294t_closed : every (GhostNGram.checkLocal c294M c294S 2) c294t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1010) c294tl c294tr (by decide +kernel) c294tl_closed c294tr_closed
noncomputable def c294 : VerifiedNonhalting4 := ⟨c294M,
  GhostNGram.check_neverHalts c294M c294S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c294t_closed)⟩
noncomputable def c295M : Machine 4 := unpackMachine4 20510735477
noncomputable def c295tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x1d94a2d2f00764a8b4bc00212a2d2f0003d28b7b000000000600076000048c000e592dec0008164b4bc
noncomputable def c295tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x125be0740038003615000f45bd854000000328100012a2df00000528b7c0624e0000a04000516f281
noncomputable def c295tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2234037436) c295tll c295tlr
noncomputable def c295trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x3b132a528b8ec49654a2e041259528b8ec4800591e3b120000e0800000653820000b794e0810480b2a2e
noncomputable def c295trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x214a5169c0084a945a701d94a5169c00816545a73b134a528b8104d294a2e01d802c969c0764a945a7
noncomputable def c295tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 70005639726) c295trl c295trr
noncomputable def c295t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 85391389) c295tl c295tr
noncomputable def c295S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x14a5254a1654016545be945ca8b2c9600140018000), (unpackWindows 5 3 5 0x1001d876240038000), c295t⟩
theorem c295tll_closed : every (GhostNGram.checkLocal c295M c295S 2) c295tll.values = true := by
  decide +kernel
theorem c295tlr_closed : every (GhostNGram.checkLocal c295M c295S 2) c295tlr.values = true := by
  decide +kernel
theorem c295tl_closed : every (GhostNGram.checkLocal c295M c295S 2) c295tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2234037436) c295tll c295tlr (by decide +kernel) c295tll_closed c295tlr_closed
theorem c295trl_closed : every (GhostNGram.checkLocal c295M c295S 2) c295trl.values = true := by
  decide +kernel
theorem c295trr_closed : every (GhostNGram.checkLocal c295M c295S 2) c295trr.values = true := by
  decide +kernel
theorem c295tr_closed : every (GhostNGram.checkLocal c295M c295S 2) c295tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 70005639726) c295trl c295trr (by decide +kernel) c295trl_closed c295trr_closed
theorem c295t_closed : every (GhostNGram.checkLocal c295M c295S 2) c295t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 85391389) c295tl c295tr (by decide +kernel) c295tl_closed c295tr_closed
noncomputable def c295 : VerifiedNonhalting4 := ⟨c295M,
  GhostNGram.check_neverHalts c295M c295S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c295t_closed)⟩
noncomputable def c296M : Machine 4 := unpackMachine4 1326735477
noncomputable def c296tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30c83f2f3c4ccdf3340f1c3c703c00c3030f0c4cf1
noncomputable def c296tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccff33cffefffbc0ff3f83fe3fcbff233fb3fe
noncomputable def c296t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c296tl c296tr
noncomputable def c296S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c296t⟩
theorem c296tl_closed : every (GhostNGram.checkLocal c296M c296S 1) c296tl.values = true := by
  decide +kernel
theorem c296tr_closed : every (GhostNGram.checkLocal c296M c296S 1) c296tr.values = true := by
  decide +kernel
theorem c296t_closed : every (GhostNGram.checkLocal c296M c296S 1) c296t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c296tl c296tr (by decide +kernel) c296tl_closed c296tr_closed
noncomputable def c296 : VerifiedNonhalting4 := ⟨c296M,
  GhostNGram.check_neverHalts c296M c296S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c296t_closed)⟩
noncomputable def c297M : Machine 4 := unpackMachine4 2606735477
noncomputable def c297tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf334c32f037cf1c034ccdc3c7c3103c703c00c3030c0c4cf1
noncomputable def c297tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333fccffffb3fe3ffbc0ff3fbff233fb3f2f3c83f23fc83fe
noncomputable def c297t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c297tl c297tr
noncomputable def c297S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c297t⟩
theorem c297tl_closed : every (GhostNGram.checkLocal c297M c297S 1) c297tl.values = true := by
  decide +kernel
theorem c297tr_closed : every (GhostNGram.checkLocal c297M c297S 1) c297tr.values = true := by
  decide +kernel
theorem c297t_closed : every (GhostNGram.checkLocal c297M c297S 1) c297t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c297tl c297tr (by decide +kernel) c297tl_closed c297tr_closed
noncomputable def c297 : VerifiedNonhalting4 := ⟨c297M,
  GhostNGram.check_neverHalts c297M c297S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c297t_closed)⟩
noncomputable def c298M : Machine 4 := unpackMachine4 3886735477
noncomputable def c298tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30c8ccdf337032f0c40f100c303c30c70f1
noncomputable def c298tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0f33fbcfe303c0fecfc8ff2ffcb0fe
noncomputable def c298t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c298tl c298tr
noncomputable def c298S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c298t⟩
theorem c298tl_closed : every (GhostNGram.checkLocal c298M c298S 1) c298tl.values = true := by
  decide +kernel
theorem c298tr_closed : every (GhostNGram.checkLocal c298M c298S 1) c298tr.values = true := by
  decide +kernel
theorem c298t_closed : every (GhostNGram.checkLocal c298M c298S 1) c298t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c298tl c298tr (by decide +kernel) c298tl_closed c298tr_closed
noncomputable def c298 : VerifiedNonhalting4 := ⟨c298M,
  GhostNGram.check_neverHalts c298M c298S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c298t_closed)⟩
noncomputable def c299M : Machine 4 := unpackMachine4 7726735477
noncomputable def c299tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccd03c70f13337c3c00c303c30f3c31
noncomputable def c299tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03ccfef3f8ff2f0c83f2cfcbff2
noncomputable def c299t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c299tl c299tr
noncomputable def c299S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c299t⟩
theorem c299tl_closed : every (GhostNGram.checkLocal c299M c299S 1) c299tl.values = true := by
  decide +kernel
theorem c299tr_closed : every (GhostNGram.checkLocal c299M c299S 1) c299tr.values = true := by
  decide +kernel
theorem c299t_closed : every (GhostNGram.checkLocal c299M c299S 1) c299t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c299tl c299tr (by decide +kernel) c299tl_closed c299tr_closed
noncomputable def c299 : VerifiedNonhalting4 := ⟨c299M,
  GhostNGram.check_neverHalts c299M c299S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c299t_closed)⟩
noncomputable def c300M : Machine 4 := unpackMachine4 14126735477
noncomputable def c300t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0fccfef3f8ff20fcb3f2ffcbccdc3c4ccdf0c4030f0c303c03c4c32
noncomputable def c300S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c300t⟩
theorem c300t_closed : every (GhostNGram.checkLocal c300M c300S 1) c300t.values = true := by
  decide +kernel
noncomputable def c300 : VerifiedNonhalting4 := ⟨c300M,
  GhostNGram.check_neverHalts c300M c300S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c300t_closed)⟩
noncomputable def c301M : Machine 4 := unpackMachine4 15406735477
noncomputable def c301t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c3f33fbcfe3fc83f2cfcbff2f3370f13337c3100c303c03c4c32
noncomputable def c301S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c301t⟩
theorem c301t_closed : every (GhostNGram.checkLocal c301M c301S 1) c301t.values = true := by
  decide +kernel
noncomputable def c301 : VerifiedNonhalting4 := ⟨c301M,
  GhostNGram.check_neverHalts c301M c301S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c301t_closed)⟩
noncomputable def c302M : Machine 4 := unpackMachine4 16686735477
noncomputable def c302t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0fccfef3f8ff20fcb3f2ffc8c323337ccd03c4030c0f3c31c3c7c32
noncomputable def c302S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c302t⟩
theorem c302t_closed : every (GhostNGram.checkLocal c302M c302S 1) c302t.values = true := by
  decide +kernel
noncomputable def c302 : VerifiedNonhalting4 := ⟨c302M,
  GhostNGram.check_neverHalts c302M c302S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c302t_closed)⟩
noncomputable def c303M : Machine 4 := unpackMachine4 21806735477
noncomputable def c303t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c3f33fbcfe3fc83f2cfcbff2f3370f13337c3100c303c03c4c32
noncomputable def c303S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c303t⟩
theorem c303t_closed : every (GhostNGram.checkLocal c303M c303S 1) c303t.values = true := by
  decide +kernel
noncomputable def c303 : VerifiedNonhalting4 := ⟨c303M,
  GhostNGram.check_neverHalts c303M c303S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c303t_closed)⟩
noncomputable def c304M : Machine 4 := unpackMachine4 23086735477
noncomputable def c304t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c3f33fbcfe3fc83f2cfcbff2f3370f13337c3100c303c03c4c32
noncomputable def c304S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c304t⟩
theorem c304t_closed : every (GhostNGram.checkLocal c304M c304S 1) c304t.values = true := by
  decide +kernel
noncomputable def c304 : VerifiedNonhalting4 := ⟨c304M,
  GhostNGram.check_neverHalts c304M c304S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c304t_closed)⟩
noncomputable def c305M : Machine 4 := unpackMachine4 1342735477
noncomputable def c305tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30c83f2c3c4ccdf3370fcf0c703c00c003c03f00f1
noncomputable def c305tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfcfff3f0cf0f3f3cf33fbcfe3fcbff230f80cf
noncomputable def c305t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c305tl c305tr
noncomputable def c305S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c305t⟩
theorem c305tl_closed : every (GhostNGram.checkLocal c305M c305S 1) c305tl.values = true := by
  decide +kernel
theorem c305tr_closed : every (GhostNGram.checkLocal c305M c305S 1) c305tr.values = true := by
  decide +kernel
theorem c305t_closed : every (GhostNGram.checkLocal c305M c305S 1) c305t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c305tl c305tr (by decide +kernel) c305tl_closed c305tr_closed
noncomputable def c305 : VerifiedNonhalting4 := ⟨c305M,
  GhostNGram.check_neverHalts c305M c305S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c305t_closed)⟩
noncomputable def c306M : Machine 4 := unpackMachine4 2622735477
noncomputable def c306tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3340cdc334ccdf0c40f100c003cc0f30f1
noncomputable def c306tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3c3cfcf3cfcfffc8cfe0fcb3f23fcbcfe
noncomputable def c306t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c306tl c306tr
noncomputable def c306S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c306t⟩
theorem c306tl_closed : every (GhostNGram.checkLocal c306M c306S 1) c306tl.values = true := by
  decide +kernel
theorem c306tr_closed : every (GhostNGram.checkLocal c306M c306S 1) c306tr.values = true := by
  decide +kernel
theorem c306t_closed : every (GhostNGram.checkLocal c306M c306S 1) c306t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c306tl c306tr (by decide +kernel) c306tl_closed c306tr_closed
noncomputable def c306 : VerifiedNonhalting4 := ⟨c306M,
  GhostNGram.check_neverHalts c306M c306S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c306t_closed)⟩
noncomputable def c307M : Machine 4 := unpackMachine4 7742735477
noncomputable def c307tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xe000dc54000555191d724e0000a06cd380002810000000ca0400916aa4c492645aa931139b000069400000000600077000048c000e5aaa2e249c96aa8d8
noncomputable def c307tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x7700b55274e6c02d54df3668005a9e049202d72a932480b5caacd9a0000e08000006538204935546595324d5519653b920000e08ee48005a9e
noncomputable def c307t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2515911334741) c307tl c307tr
noncomputable def c307S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0xb52d5400140018000), (unpackWindows 11 3 5 0x124e539b4932002403bb366a649049277240038000), c307t⟩
theorem c307tl_closed : every (GhostNGram.checkLocal c307M c307S 2) c307tl.values = true := by
  decide +kernel
theorem c307tr_closed : every (GhostNGram.checkLocal c307M c307S 2) c307tr.values = true := by
  decide +kernel
theorem c307t_closed : every (GhostNGram.checkLocal c307M c307S 2) c307t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2515911334741) c307tl c307tr (by decide +kernel) c307tl_closed c307tr_closed
noncomputable def c307 : VerifiedNonhalting4 := ⟨c307M,
  GhostNGram.check_neverHalts c307M c307S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c307t_closed)⟩
noncomputable def c308M : Machine 4 := unpackMachine4 14142735477
noncomputable def c308tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30cbc32c3c4ccdf337cfcf0c7c3c00c303c33f00f1
noncomputable def c308tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fffffff3fc3ffcffccfef3fbff2cfc8ff2f0f8cff
noncomputable def c308t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c308tl c308tr
noncomputable def c308S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c308t⟩
theorem c308tl_closed : every (GhostNGram.checkLocal c308M c308S 1) c308tl.values = true := by
  decide +kernel
theorem c308tr_closed : every (GhostNGram.checkLocal c308M c308S 1) c308tr.values = true := by
  decide +kernel
theorem c308t_closed : every (GhostNGram.checkLocal c308M c308S 1) c308t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c308tl c308tr (by decide +kernel) c308tl_closed c308tr_closed
noncomputable def c308 : VerifiedNonhalting4 := ⟨c308M,
  GhostNGram.check_neverHalts c308M c308S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c308t_closed)⟩
noncomputable def c309M : Machine 4 := unpackMachine4 15422735477
noncomputable def c309tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f23337ccd30c80f100c303cf0c70f1
noncomputable def c309tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffff3ff3fffcfe3fcbff233f83ff
noncomputable def c309t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c309tl c309tr
noncomputable def c309S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c309t⟩
theorem c309tl_closed : every (GhostNGram.checkLocal c309M c309S 1) c309tl.values = true := by
  decide +kernel
theorem c309tr_closed : every (GhostNGram.checkLocal c309M c309S 1) c309tr.values = true := by
  decide +kernel
theorem c309t_closed : every (GhostNGram.checkLocal c309M c309S 1) c309t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c309tl c309tr (by decide +kernel) c309tl_closed c309tr_closed
noncomputable def c309 : VerifiedNonhalting4 := ⟨c309M,
  GhostNGram.check_neverHalts c309M c309S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c309t_closed)⟩
noncomputable def c310M : Machine 4 := unpackMachine4 16702735477
noncomputable def c310tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f23337ccd30c80f100c303cf0c70f1
noncomputable def c310tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffff3ff3fffcfe3fcbff233f83ff
noncomputable def c310t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c310tl c310tr
noncomputable def c310S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c310t⟩
theorem c310tl_closed : every (GhostNGram.checkLocal c310M c310S 1) c310tl.values = true := by
  decide +kernel
theorem c310tr_closed : every (GhostNGram.checkLocal c310M c310S 1) c310tr.values = true := by
  decide +kernel
theorem c310t_closed : every (GhostNGram.checkLocal c310M c310S 1) c310t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c310tl c310tr (by decide +kernel) c310tl_closed c310tr_closed
noncomputable def c310 : VerifiedNonhalting4 := ⟨c310M,
  GhostNGram.check_neverHalts c310M c310S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c310t_closed)⟩
noncomputable def c311M : Machine 4 := unpackMachine4 20542735477
noncomputable def c311tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x1d95aad2f00764eab4bc00213aad2f0003d6ab7b000000000600076000048c000e59adec0008166b4bc
noncomputable def c311tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x135be0740038003615000f55bd854000000328100013aadf0000056ab7c0624e0000a04000556f281
noncomputable def c311tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2238362812) c311tll c311tlr
noncomputable def c311trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x3b133ad6ab8ec49675aae041259d6ab8ec4800599e3b120000e0800000653820000b794e0810480b3aae
noncomputable def c311trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x215ad569c0084eb55a701d95ad569c00816755a73b135ad6ab8104d6b5aae01d802cd69c0764eb55a7
noncomputable def c311tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 70009969326) c311trl c311trr
noncomputable def c311t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 89585693) c311tl c311tr
noncomputable def c311S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x15ad675a9675016755beb55ceab2cd600140018000), (unpackWindows 5 3 5 0x1001d876240038000), c311t⟩
theorem c311tll_closed : every (GhostNGram.checkLocal c311M c311S 2) c311tll.values = true := by
  decide +kernel
theorem c311tlr_closed : every (GhostNGram.checkLocal c311M c311S 2) c311tlr.values = true := by
  decide +kernel
theorem c311tl_closed : every (GhostNGram.checkLocal c311M c311S 2) c311tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2238362812) c311tll c311tlr (by decide +kernel) c311tll_closed c311tlr_closed
theorem c311trl_closed : every (GhostNGram.checkLocal c311M c311S 2) c311trl.values = true := by
  decide +kernel
theorem c311trr_closed : every (GhostNGram.checkLocal c311M c311S 2) c311trr.values = true := by
  decide +kernel
theorem c311tr_closed : every (GhostNGram.checkLocal c311M c311S 2) c311tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 70009969326) c311trl c311trr (by decide +kernel) c311trl_closed c311trr_closed
theorem c311t_closed : every (GhostNGram.checkLocal c311M c311S 2) c311t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 89585693) c311tl c311tr (by decide +kernel) c311tl_closed c311tr_closed
noncomputable def c311 : VerifiedNonhalting4 := ⟨c311M,
  GhostNGram.check_neverHalts c311M c311S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c311t_closed)⟩
noncomputable def c312M : Machine 4 := unpackMachine4 23102735477
noncomputable def c312tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xcfcb303200fc8f3cdfc33433cdfcf3430cd3c0c400f1303f00030300f3c03cf03f0f0cd
noncomputable def c312tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3c3ff00ffcc3ff303fc30fecc3fbc0fffffcb3ff23ffc80ff23cfcbf3f20ffcb303e
noncomputable def c312t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209906) c312tl c312tr
noncomputable def c312S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0x3f3f30fc300), c312t⟩
theorem c312tl_closed : every (GhostNGram.checkLocal c312M c312S 2) c312tl.values = true := by
  decide +kernel
theorem c312tr_closed : every (GhostNGram.checkLocal c312M c312S 2) c312tr.values = true := by
  decide +kernel
theorem c312t_closed : every (GhostNGram.checkLocal c312M c312S 2) c312t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209906) c312tl c312tr (by decide +kernel) c312tl_closed c312tr_closed
noncomputable def c312 : VerifiedNonhalting4 := ⟨c312M,
  GhostNGram.check_neverHalts c312M c312S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c312t_closed)⟩
noncomputable def c313M : Machine 4 := unpackMachine4 72335497
noncomputable def c313tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc334cf1f3c40cdc0f00f100c303000f30f1
noncomputable def c313tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x300f3ce3f3bfce3fcbff2f3343f2cfc83ce
noncomputable def c313t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c313tl c313tr
noncomputable def c313S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c313t⟩
theorem c313tl_closed : every (GhostNGram.checkLocal c313M c313S 1) c313tl.values = true := by
  decide +kernel
theorem c313tr_closed : every (GhostNGram.checkLocal c313M c313S 1) c313tr.values = true := by
  decide +kernel
theorem c313t_closed : every (GhostNGram.checkLocal c313M c313S 1) c313t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c313tl c313tr (by decide +kernel) c313tl_closed c313tr_closed
noncomputable def c313 : VerifiedNonhalting4 := ⟨c313M,
  GhostNGram.check_neverHalts c313M c313S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c313t_closed)⟩
noncomputable def c314M : Machine 4 := unpackMachine4 75535497
noncomputable def c314tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ccd00c8cf1f3c4ccd30c40f100c3030c0f30f1
noncomputable def c314tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fce300c3cecf38fce00380cecfc8ff2ffcb0ce
noncomputable def c314t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c314tl c314tr
noncomputable def c314S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c314t⟩
theorem c314tl_closed : every (GhostNGram.checkLocal c314M c314S 1) c314tl.values = true := by
  decide +kernel
theorem c314tr_closed : every (GhostNGram.checkLocal c314M c314S 1) c314tr.values = true := by
  decide +kernel
theorem c314t_closed : every (GhostNGram.checkLocal c314M c314S 1) c314t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c314tl c314tr (by decide +kernel) c314tl_closed c314tr_closed
noncomputable def c314 : VerifiedNonhalting4 := ⟨c314M,
  GhostNGram.check_neverHalts c314M c314S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c314t_closed)⟩
noncomputable def c315M : Machine 4 := unpackMachine4 88335497
noncomputable def c315tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xec8c9c540003232281000158c8a04003800371501dd7646b2007746b1ac800000000601cb4000018001dc00016300000003281
noncomputable def c315tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x3b96000100c0005d9191e00011ac6478077007762e000f58d62e400000653823b96000ee840038eec8b9000ec8d62e40004645382
noncomputable def c315t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1029908245) c315tl c315tr
noncomputable def c315S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x3bd635646b58c991946b1bb223bb00018000), (unpackWindows 4 3 5 0x1dc772c0038000), c315t⟩
theorem c315tl_closed : every (GhostNGram.checkLocal c315M c315S 2) c315tl.values = true := by
  decide +kernel
theorem c315tr_closed : every (GhostNGram.checkLocal c315M c315S 2) c315tr.values = true := by
  decide +kernel
theorem c315t_closed : every (GhostNGram.checkLocal c315M c315S 2) c315t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1029908245) c315tl c315tr (by decide +kernel) c315tl_closed c315tr_closed
noncomputable def c315 : VerifiedNonhalting4 := ⟨c315M,
  GhostNGram.check_neverHalts c315M c315S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c315t_closed)⟩
noncomputable def c316M : Machine 4 := unpackMachine4 91535497
noncomputable def c316tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x3cab5ac9000f5ad6b240788077ab1000f7acab24003d655ac90000000ca04003800371500000000601cb4000018001dc0001630ee58003ba1
noncomputable def c316tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x38ef59463b96000100c00056b591e01dc01dd8b80038eec8ba00017aca478000565591e00015948e080004ab238200015ac8e080004ab591e
noncomputable def c316t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 414594) c316tl c316tr
noncomputable def c316S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0xee3bd6b5acab5acab7ac80018000), (unpackWindows 4 3 5 0x1dc772c0038000), c316t⟩
theorem c316tl_closed : every (GhostNGram.checkLocal c316M c316S 2) c316tl.values = true := by
  decide +kernel
theorem c316tr_closed : every (GhostNGram.checkLocal c316M c316S 2) c316tr.values = true := by
  decide +kernel
theorem c316t_closed : every (GhostNGram.checkLocal c316M c316S 2) c316t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 414594) c316tl c316tr (by decide +kernel) c316tl_closed c316tr_closed
noncomputable def c316 : VerifiedNonhalting4 := ⟨c316M,
  GhostNGram.check_neverHalts c316M c316S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c316t_closed)⟩
noncomputable def c317M : Machine 4 := unpackMachine4 104335497
noncomputable def c317tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccd33c7cf133340f100c3030c0f30f1
noncomputable def c317tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x300cffefff83fecfc8ff2ffcb3fe
noncomputable def c317t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c317tl c317tr
noncomputable def c317S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c317t⟩
theorem c317tl_closed : every (GhostNGram.checkLocal c317M c317S 1) c317tl.values = true := by
  decide +kernel
theorem c317tr_closed : every (GhostNGram.checkLocal c317M c317S 1) c317tr.values = true := by
  decide +kernel
theorem c317t_closed : every (GhostNGram.checkLocal c317M c317S 1) c317t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c317tl c317tr (by decide +kernel) c317tl_closed c317tr_closed
noncomputable def c317 : VerifiedNonhalting4 := ⟨c317M,
  GhostNGram.check_neverHalts c317M c317S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c317t_closed)⟩
noncomputable def c318M : Machine 4 := unpackMachine4 107535497
noncomputable def c318tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ccdf0c8cf1f3c4ccdf0c40f100c3030c0f30f1
noncomputable def c318tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffe300c3fecff8ffef0f8cfecfc8ff2ffcbcfe
noncomputable def c318t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c318tl c318tr
noncomputable def c318S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c318t⟩
theorem c318tl_closed : every (GhostNGram.checkLocal c318M c318S 1) c318tl.values = true := by
  decide +kernel
theorem c318tr_closed : every (GhostNGram.checkLocal c318M c318S 1) c318tr.values = true := by
  decide +kernel
theorem c318t_closed : every (GhostNGram.checkLocal c318M c318S 1) c318t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c318tl c318tr (by decide +kernel) c318tl_closed c318tr_closed
noncomputable def c318 : VerifiedNonhalting4 := ⟨c318M,
  GhostNGram.check_neverHalts c318M c318S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c318t_closed)⟩
noncomputable def c319M : Machine 4 := unpackMachine4 136335497
noncomputable def c319tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3370cd33c7cf1f03703103c403c00c3030c0f30f1
noncomputable def c319tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xff38c030f3b3ce3f3b3f23fcbcf2f334cf20fcbff2
noncomputable def c319t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c319tl c319tr
noncomputable def c319S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c319t⟩
theorem c319tl_closed : every (GhostNGram.checkLocal c319M c319S 1) c319tl.values = true := by
  decide +kernel
theorem c319tr_closed : every (GhostNGram.checkLocal c319M c319S 1) c319tr.values = true := by
  decide +kernel
theorem c319t_closed : every (GhostNGram.checkLocal c319M c319S 1) c319t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c319tl c319tr (by decide +kernel) c319tl_closed c319tr_closed
noncomputable def c319 : VerifiedNonhalting4 := ⟨c319M,
  GhostNGram.check_neverHalts c319M c319S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c319t_closed)⟩
noncomputable def c320M : Machine 4 := unpackMachine4 139535497
noncomputable def c320tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ccd00cbc0d33c7cf13334c3103c703c00c3030c0c70f1
noncomputable def c320tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3fce300f3cec3383ce3f3bff2003b3f2f3c83f23fc80ce
noncomputable def c320t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c320tl c320tr
noncomputable def c320S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c320t⟩
theorem c320tl_closed : every (GhostNGram.checkLocal c320M c320S 1) c320tl.values = true := by
  decide +kernel
theorem c320tr_closed : every (GhostNGram.checkLocal c320M c320S 1) c320tr.values = true := by
  decide +kernel
theorem c320t_closed : every (GhostNGram.checkLocal c320M c320S 1) c320t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c320tl c320tr (by decide +kernel) c320tl_closed c320tr_closed
noncomputable def c320 : VerifiedNonhalting4 := ⟨c320M,
  GhostNGram.check_neverHalts c320M c320S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c320t_closed)⟩
noncomputable def c321M : Machine 4 := unpackMachine4 149135497
noncomputable def c321tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf00d3033700f1300c400f13c3c40f3cc3cf3003c000c3c030300f0cf3c
noncomputable def c321tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcf0f33c3ccf383003cc00f03f230fcb30f2cc33430f200fc833ce
noncomputable def c321t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12493) c321tl c321tr
noncomputable def c321S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0x3f30ccc00), c321t⟩
theorem c321tl_closed : every (GhostNGram.checkLocal c321M c321S 2) c321tl.values = true := by
  decide +kernel
theorem c321tr_closed : every (GhostNGram.checkLocal c321M c321S 2) c321tr.values = true := by
  decide +kernel
theorem c321t_closed : every (GhostNGram.checkLocal c321M c321S 2) c321t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12493) c321tl c321tr (by decide +kernel) c321tl_closed c321tr_closed
noncomputable def c321 : VerifiedNonhalting4 := ⟨c321M,
  GhostNGram.check_neverHalts c321M c321S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c321t_closed)⟩
noncomputable def c322M : Machine 4 := unpackMachine4 155535497
noncomputable def c322tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xf4bdef44003def7bd1000f1a5ef45cbc80038b9000f4bd2f44003de97bd1000e000dc54000000328172f20001c54077000058c00000000601797000018072d00000a040798e34bb1
noncomputable def c322tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0xee58071a663b96000100c003c68c9ba3b9600172880770e3462e000f1a5e9380005e97a1e00014bde8780005ef438200017a50e0800052f438200014bd28780005ef7a1e
noncomputable def c322t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 414594) c322tl c322tr
noncomputable def c322S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x5ef7a5ef7a5e34bd2f41c6801c40018000), (unpackWindows 5 3 5 0x397901dc772c0038000), c322t⟩
theorem c322tl_closed : every (GhostNGram.checkLocal c322M c322S 2) c322tl.values = true := by
  decide +kernel
theorem c322tr_closed : every (GhostNGram.checkLocal c322M c322S 2) c322tr.values = true := by
  decide +kernel
theorem c322t_closed : every (GhostNGram.checkLocal c322M c322S 2) c322t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 414594) c322tl c322tr (by decide +kernel) c322tl_closed c322tr_closed
noncomputable def c322 : VerifiedNonhalting4 := ⟨c322M,
  GhostNGram.check_neverHalts c322M c322S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c322t_closed)⟩
noncomputable def c323M : Machine 4 := unpackMachine4 168335497
noncomputable def c323tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccdf334cf1f3c7c0dc0c40f100c3030c0f30f1
noncomputable def c323tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x300f3fe3ffbffe3fcbff2f3c83f2cfc83fe
noncomputable def c323t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c323tl c323tr
noncomputable def c323S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c323t⟩
theorem c323tl_closed : every (GhostNGram.checkLocal c323M c323S 1) c323tl.values = true := by
  decide +kernel
theorem c323tr_closed : every (GhostNGram.checkLocal c323M c323S 1) c323tr.values = true := by
  decide +kernel
theorem c323t_closed : every (GhostNGram.checkLocal c323M c323S 1) c323t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c323tl c323tr (by decide +kernel) c323tl_closed c323tr_closed
noncomputable def c323 : VerifiedNonhalting4 := ⟨c323M,
  GhostNGram.check_neverHalts c323M c323S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c323t_closed)⟩
noncomputable def c324M : Machine 4 := unpackMachine4 171535497
noncomputable def c324tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ccdf0cbc0d33c7cf13337c3103c703c00c3030c0c70f1
noncomputable def c324tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ffe300f3fef3f83fe3ffbff2f0fb3f2f3c83f23fc8cfe
noncomputable def c324t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c324tl c324tr
noncomputable def c324S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c324t⟩
theorem c324tl_closed : every (GhostNGram.checkLocal c324M c324S 1) c324tl.values = true := by
  decide +kernel
theorem c324tr_closed : every (GhostNGram.checkLocal c324M c324S 1) c324tr.values = true := by
  decide +kernel
theorem c324t_closed : every (GhostNGram.checkLocal c324M c324S 1) c324t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c324tl c324tr (by decide +kernel) c324tl_closed c324tr_closed
noncomputable def c324 : VerifiedNonhalting4 := ⟨c324M,
  GhostNGram.check_neverHalts c324M c324S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c324t_closed)⟩
noncomputable def c325M : Machine 4 := unpackMachine4 197135497
noncomputable def c325t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x300c0cec338ff20fcb3f2ffcbccdc3c4ccd30c403000f303c03c7032
noncomputable def c325S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c325t⟩
theorem c325t_closed : every (GhostNGram.checkLocal c325M c325S 1) c325t.values = true := by
  decide +kernel
noncomputable def c325 : VerifiedNonhalting4 := ⟨c325M,
  GhostNGram.check_neverHalts c325M c325S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c325t_closed)⟩
noncomputable def c326M : Machine 4 := unpackMachine4 200335497
noncomputable def c326t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x300c0cec338ff20fcb3f2ffcbccd0034ccd03c4030c0f0c31c3c7032
noncomputable def c326S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c326t⟩
theorem c326t_closed : every (GhostNGram.checkLocal c326M c326S 1) c326t.values = true := by
  decide +kernel
noncomputable def c326 : VerifiedNonhalting4 := ⟨c326M,
  GhostNGram.check_neverHalts c326M c326S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c326t_closed)⟩
noncomputable def c327M : Machine 4 := unpackMachine4 203535497
noncomputable def c327tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc8ccdf3340f100c303c30c70f1
noncomputable def c327tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x300c0cec33bff20fcb3f23fc800e
noncomputable def c327t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c327tl c327tr
noncomputable def c327S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c327t⟩
theorem c327tl_closed : every (GhostNGram.checkLocal c327M c327S 1) c327tl.values = true := by
  decide +kernel
theorem c327tr_closed : every (GhostNGram.checkLocal c327M c327S 1) c327tr.values = true := by
  decide +kernel
theorem c327t_closed : every (GhostNGram.checkLocal c327M c327S 1) c327t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c327tl c327tr (by decide +kernel) c327tl_closed c327tr_closed
noncomputable def c327 : VerifiedNonhalting4 := ⟨c327M,
  GhostNGram.check_neverHalts c327M c327S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c327t_closed)⟩
noncomputable def c328M : Machine 4 := unpackMachine4 213135497
noncomputable def c328tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x300cdc03c400cdcc0c4033cc0cf000f1c00f33330000f33030000c030300ccc0c03c
noncomputable def c328tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcc00c30c330338c3f230038300300fc8cccd300c80ccd0c33730cdc333703f2
noncomputable def c328t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49357) c328tl c328tr
noncomputable def c328S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 5 3 2 0x330ccc00), c328t⟩
theorem c328tl_closed : every (GhostNGram.checkLocal c328M c328S 2) c328tl.values = true := by
  decide +kernel
theorem c328tr_closed : every (GhostNGram.checkLocal c328M c328S 2) c328tr.values = true := by
  decide +kernel
theorem c328t_closed : every (GhostNGram.checkLocal c328M c328S 2) c328t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49357) c328tl c328tr (by decide +kernel) c328tl_closed c328tr_closed
noncomputable def c328 : VerifiedNonhalting4 := ⟨c328M,
  GhostNGram.check_neverHalts c328M c328S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c328t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part194
