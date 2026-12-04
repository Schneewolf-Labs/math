import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part105
noncomputable def c462M : Machine 4 := unpackMachine4 11390664817
noncomputable def c462tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x303200ff40ffd0c3f4003d003f40cfd0030433f00ffc030f0000c0f0300f3c003c1
noncomputable def c462tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xfcf0333c03cf0033c3ffe033cc30cf0f3f8333e0c3f8f03e03cc8303e00cf833fe
noncomputable def c462t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 818) c462tl c462tr
noncomputable def c462S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3300), (unpackWindows 2 3 2 0xc0), c462t⟩
theorem c462tl_closed : every (GhostNGram.checkLocal c462M c462S 2) c462tl.values = true := by
  decide +kernel
theorem c462tr_closed : every (GhostNGram.checkLocal c462M c462S 2) c462tr.values = true := by
  decide +kernel
theorem c462t_closed : every (GhostNGram.checkLocal c462M c462S 2) c462t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 818) c462tl c462tr (by decide +kernel) c462tl_closed c462tr_closed
noncomputable def c462 : VerifiedNonhalting4 := ⟨c462M,
  GhostNGram.check_neverHalts c462M c462S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c462t_closed)⟩
noncomputable def c463M : Machine 4 := unpackMachine4 11710664817
noncomputable def c463t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30f0c33c30323c0f80c0300304003d000c0f03000c0430fd
noncomputable def c463S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 2 3 2 0xc0), c463t⟩
theorem c463t_closed : every (GhostNGram.checkLocal c463M c463S 2) c463t.values = true := by
  decide +kernel
noncomputable def c463 : VerifiedNonhalting4 := ⟨c463M,
  GhostNGram.check_neverHalts c463M c463S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c463t_closed)⟩
noncomputable def c464M : Machine 4 := unpackMachine4 11966664817
noncomputable def c464tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3cfc0f0f03f3c0f330000c0f0303f0c0ff30
noncomputable def c464tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc0c833fd0fff430fd00304003d030f43cfd
noncomputable def c464tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65520) c464tll c464tlr
noncomputable def c464trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3f3f8ff3e3c3f8fc3e0ccc83f323c0f8f33e
noncomputable def c464trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xff3c3ccf0cf3c0f0f3fff80c0300c3c30cf
noncomputable def c464tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62462) c464trl c464trr
noncomputable def c464t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15410) c464tl c464tr
noncomputable def c464S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c464t⟩
theorem c464tll_closed : every (GhostNGram.checkLocal c464M c464S 2) c464tll.values = true := by
  decide +kernel
theorem c464tlr_closed : every (GhostNGram.checkLocal c464M c464S 2) c464tlr.values = true := by
  decide +kernel
theorem c464tl_closed : every (GhostNGram.checkLocal c464M c464S 2) c464tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65520) c464tll c464tlr (by decide +kernel) c464tll_closed c464tlr_closed
theorem c464trl_closed : every (GhostNGram.checkLocal c464M c464S 2) c464trl.values = true := by
  decide +kernel
theorem c464trr_closed : every (GhostNGram.checkLocal c464M c464S 2) c464trr.values = true := by
  decide +kernel
theorem c464tr_closed : every (GhostNGram.checkLocal c464M c464S 2) c464tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62462) c464trl c464trr (by decide +kernel) c464trl_closed c464trr_closed
theorem c464t_closed : every (GhostNGram.checkLocal c464M c464S 2) c464t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15410) c464tl c464tr (by decide +kernel) c464tl_closed c464tr_closed
noncomputable def c464 : VerifiedNonhalting4 := ⟨c464M,
  GhostNGram.check_neverHalts c464M c464S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c464t_closed)⟩
noncomputable def c465M : Machine 4 := unpackMachine4 12030664817
noncomputable def c465tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x25b0002f10596c000bc412598b842ce6d8c0000aad0008b842ce59662e10b390112000e674000420e2010008000123715380001800000000060089380001800000000c80718a800399d
noncomputable def c465tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x25b0b841d8d96c2e10763c62a002e13c00201708270112002e13ed8c0170857c566000163b18a80003822266000163accb420e661b32c05c310404b420e66101120000e080002e10713
noncomputable def c465t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 20134169665) c465tl c465tr
noncomputable def c465S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x5c2005c00058000), (unpackWindows 11 3 5 0x16c6196c12d8b32c025b18ab2cc259802240020000), c465t⟩
theorem c465tl_closed : every (GhostNGram.checkLocal c465M c465S 2) c465tl.values = true := by
  decide +kernel
theorem c465tr_closed : every (GhostNGram.checkLocal c465M c465S 2) c465tr.values = true := by
  decide +kernel
theorem c465t_closed : every (GhostNGram.checkLocal c465M c465S 2) c465t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 20134169665) c465tl c465tr (by decide +kernel) c465tl_closed c465tr_closed
noncomputable def c465 : VerifiedNonhalting4 := ⟨c465M,
  GhostNGram.check_neverHalts c465M c465S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c465t_closed)⟩
noncomputable def c466M : Machine 4 := unpackMachine4 12350664817
noncomputable def c466tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x30320c3f730fd000f4c0c1f0307003d00304f301fcc043301000c0f030ccc0700c1
noncomputable def c466tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc33f30cf30c3c030fc0c3fc30f3f0cc3c33cf0cccc33030cf0c33f30cffc33
noncomputable def c466t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61502) c466tl c466tr
noncomputable def c466S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c466t⟩
theorem c466tl_closed : every (GhostNGram.checkLocal c466M c466S 2) c466tl.values = true := by
  decide +kernel
theorem c466tr_closed : every (GhostNGram.checkLocal c466M c466S 2) c466tr.values = true := by
  decide +kernel
theorem c466t_closed : every (GhostNGram.checkLocal c466M c466S 2) c466t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61502) c466tl c466tr (by decide +kernel) c466tl_closed c466tr_closed
noncomputable def c466 : VerifiedNonhalting4 := ⟨c466M,
  GhostNGram.check_neverHalts c466M c466S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c466t_closed)⟩
noncomputable def c467M : Machine 4 := unpackMachine4 12414664817
noncomputable def c467tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3ffd0c0c8003d0c3f433fd3cfc0fff0000c0f0303c3c000c1
noncomputable def c467tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33cf0ff3c030f03c3c30cf3cff8fffe0fcc8f03e3c3f80c33
noncomputable def c467t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13106) c467tl c467tr
noncomputable def c467S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcf0fc300), (unpackWindows 2 3 2 0xc0), c467t⟩
theorem c467tl_closed : every (GhostNGram.checkLocal c467M c467S 2) c467tl.values = true := by
  decide +kernel
theorem c467tr_closed : every (GhostNGram.checkLocal c467M c467S 2) c467tr.values = true := by
  decide +kernel
theorem c467t_closed : every (GhostNGram.checkLocal c467M c467S 2) c467t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13106) c467tl c467tr (by decide +kernel) c467tl_closed c467tr_closed
noncomputable def c467 : VerifiedNonhalting4 := ⟨c467M,
  GhostNGram.check_neverHalts c467M c467S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c467t_closed)⟩
noncomputable def c468M : Machine 4 := unpackMachine4 12606664817
noncomputable def c468tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf3f03ffc0f0f0033c0fcf03ccc0ff30000c0f0303f0c000f0
noncomputable def c468tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30320f0c83cfd0cff43ffd003f430fd00f04003d030f40cfd
noncomputable def c468tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 193) c468tll c468tlr
noncomputable def c468trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf0fe3f3f8f33e0fcf8ff3e0f0f8fc3e0fcc8303e3c0f8333e
noncomputable def c468trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33cf0ff3c30cf0333c3ccf00c3c0f0f3fff80c3300ccc00cf
noncomputable def c468tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62462) c468trl c468trr
noncomputable def c468t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13106) c468tl c468tr
noncomputable def c468S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c468t⟩
theorem c468tll_closed : every (GhostNGram.checkLocal c468M c468S 2) c468tll.values = true := by
  decide +kernel
theorem c468tlr_closed : every (GhostNGram.checkLocal c468M c468S 2) c468tlr.values = true := by
  decide +kernel
theorem c468tl_closed : every (GhostNGram.checkLocal c468M c468S 2) c468tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 193) c468tll c468tlr (by decide +kernel) c468tll_closed c468tlr_closed
theorem c468trl_closed : every (GhostNGram.checkLocal c468M c468S 2) c468trl.values = true := by
  decide +kernel
theorem c468trr_closed : every (GhostNGram.checkLocal c468M c468S 2) c468trr.values = true := by
  decide +kernel
theorem c468tr_closed : every (GhostNGram.checkLocal c468M c468S 2) c468tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62462) c468trl c468trr (by decide +kernel) c468trl_closed c468trr_closed
theorem c468t_closed : every (GhostNGram.checkLocal c468M c468S 2) c468t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13106) c468tl c468tr (by decide +kernel) c468tl_closed c468tr_closed
noncomputable def c468 : VerifiedNonhalting4 := ⟨c468M,
  GhostNGram.check_neverHalts c468M c468S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c468t_closed)⟩
noncomputable def c469M : Machine 4 := unpackMachine4 12670664817
noncomputable def c469tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3cfc0f0f03f3c0f330000c0f0303f0c0ff30
noncomputable def c469tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc0c833fd0fff430fd00304003d030f43cfd
noncomputable def c469tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65520) c469tll c469tlr
noncomputable def c469trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3f3f8ff3e3c3f8fc3e0ccc83f323c0f8f33e
noncomputable def c469trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xff3c3ccf0cf3c0f0f3fff80c3300c3c30cf
noncomputable def c469tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62462) c469trl c469trr
noncomputable def c469t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15410) c469tl c469tr
noncomputable def c469S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c469t⟩
theorem c469tll_closed : every (GhostNGram.checkLocal c469M c469S 2) c469tll.values = true := by
  decide +kernel
theorem c469tlr_closed : every (GhostNGram.checkLocal c469M c469S 2) c469tlr.values = true := by
  decide +kernel
theorem c469tl_closed : every (GhostNGram.checkLocal c469M c469S 2) c469tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65520) c469tll c469tlr (by decide +kernel) c469tll_closed c469tlr_closed
theorem c469trl_closed : every (GhostNGram.checkLocal c469M c469S 2) c469trl.values = true := by
  decide +kernel
theorem c469trr_closed : every (GhostNGram.checkLocal c469M c469S 2) c469trr.values = true := by
  decide +kernel
theorem c469tr_closed : every (GhostNGram.checkLocal c469M c469S 2) c469tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62462) c469trl c469trr (by decide +kernel) c469trl_closed c469trr_closed
theorem c469t_closed : every (GhostNGram.checkLocal c469M c469S 2) c469t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15410) c469tl c469tr (by decide +kernel) c469tl_closed c469tr_closed
noncomputable def c469 : VerifiedNonhalting4 := ⟨c469M,
  GhostNGram.check_neverHalts c469M c469S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c469t_closed)⟩
noncomputable def c470M : Machine 4 := unpackMachine4 19134664817
noncomputable def c470tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0fbcfd30c803d00c3c300304cfd
noncomputable def c470tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccfff3fbc33f0ffcff
noncomputable def c470t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c470tl c470tr
noncomputable def c470S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c470t⟩
theorem c470tl_closed : every (GhostNGram.checkLocal c470M c470S 1) c470tl.values = true := by
  decide +kernel
theorem c470tr_closed : every (GhostNGram.checkLocal c470M c470S 1) c470tr.values = true := by
  decide +kernel
theorem c470t_closed : every (GhostNGram.checkLocal c470M c470S 1) c470t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c470tl c470tr (by decide +kernel) c470tl_closed c470tr_closed
noncomputable def c470 : VerifiedNonhalting4 := ⟨c470M,
  GhostNGram.check_neverHalts c470M c470S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c470t_closed)⟩
noncomputable def c471M : Machine 4 := unpackMachine4 20542664897
noncomputable def c471tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfd0f0403d03f43cc00c3c300fc00c1
noncomputable def c471tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffc0ff33fccfe30c8c3ef0f8ffe
noncomputable def c471t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c471tl c471tr
noncomputable def c471S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c471t⟩
theorem c471tl_closed : every (GhostNGram.checkLocal c471M c471S 1) c471tl.values = true := by
  decide +kernel
theorem c471tr_closed : every (GhostNGram.checkLocal c471M c471S 1) c471tr.values = true := by
  decide +kernel
theorem c471t_closed : every (GhostNGram.checkLocal c471M c471S 1) c471t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c471tl c471tr (by decide +kernel) c471tl_closed c471tr_closed
noncomputable def c471 : VerifiedNonhalting4 := ⟨c471M,
  GhostNGram.check_neverHalts c471M c471S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c471t_closed)⟩
noncomputable def c472M : Machine 4 := unpackMachine4 20542664977
noncomputable def c472tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f40c10f0403d0fc0ff000c3c3033c03cc
noncomputable def c472tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffcffe03fccff30fbc3e0ff4c320cc8cfe
noncomputable def c472t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c472tl c472tr
noncomputable def c472S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c472t⟩
theorem c472tl_closed : every (GhostNGram.checkLocal c472M c472S 1) c472tl.values = true := by
  decide +kernel
theorem c472tr_closed : every (GhostNGram.checkLocal c472M c472S 1) c472tr.values = true := by
  decide +kernel
theorem c472t_closed : every (GhostNGram.checkLocal c472M c472S 1) c472t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c472tl c472tr (by decide +kernel) c472tl_closed c472tr_closed
noncomputable def c472 : VerifiedNonhalting4 := ⟨c472M,
  GhostNGram.check_neverHalts c472M c472S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c472t_closed)⟩
noncomputable def c473M : Machine 4 := unpackMachine4 20542665097
noncomputable def c473t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcff33f4c32f0f80c100c3c300ff003d
noncomputable def c473S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c473t⟩
theorem c473t_closed : every (GhostNGram.checkLocal c473M c473S 1) c473t.values = true := by
  decide +kernel
noncomputable def c473 : VerifiedNonhalting4 := ⟨c473M,
  GhostNGram.check_neverHalts c473M c473S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c473t_closed)⟩
noncomputable def c474M : Machine 4 := unpackMachine4 21822664817
noncomputable def c474t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffc0ff33fccfe30fbc3e3ff83fd03f4cfd0f04030f0c00c100f4c32
noncomputable def c474S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c474t⟩
theorem c474t_closed : every (GhostNGram.checkLocal c474M c474S 1) c474t.values = true := by
  decide +kernel
noncomputable def c474 : VerifiedNonhalting4 := ⟨c474M,
  GhostNGram.check_neverHalts c474M c474S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c474t_closed)⟩
noncomputable def c475M : Machine 4 := unpackMachine4 23294664817
noncomputable def c475t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c333ffc3e03f83fe00f4cfd00c3c300304c32
noncomputable def c475S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c475t⟩
theorem c475t_closed : every (GhostNGram.checkLocal c475M c475S 1) c475t.values = true := by
  decide +kernel
noncomputable def c475 : VerifiedNonhalting4 := ⟨c475M,
  GhostNGram.check_neverHalts c475M c475S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c475t_closed)⟩
noncomputable def c476M : Machine 4 := unpackMachine4 23678664817
noncomputable def c476tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc0c83c320f3f40c3d0c3f43ffd00304f3f03ffc0fc30000c0f0303fcc0003d
noncomputable def c476tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf3fc3fff03f0c0c0303c0c30ff3fff8f3fe03ff8ff3e3c0f8fc3e00ff80003
noncomputable def c476t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16178) c476tl c476tr
noncomputable def c476S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 2 3 2 0xc0), c476t⟩
theorem c476tl_closed : every (GhostNGram.checkLocal c476M c476S 2) c476tl.values = true := by
  decide +kernel
theorem c476tr_closed : every (GhostNGram.checkLocal c476M c476S 2) c476tr.values = true := by
  decide +kernel
theorem c476t_closed : every (GhostNGram.checkLocal c476M c476S 2) c476t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16178) c476tl c476tr (by decide +kernel) c476tl_closed c476tr_closed
noncomputable def c476 : VerifiedNonhalting4 := ⟨c476M,
  GhostNGram.check_neverHalts c476M c476S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c476t_closed)⟩
noncomputable def c477M : Machine 4 := unpackMachine4 23870664817
noncomputable def c477t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33fcffffffbcfe0ff83f330c8cfd3ff40c100c3c3000f7c3e
noncomputable def c477S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c477t⟩
theorem c477t_closed : every (GhostNGram.checkLocal c477M c477S 1) c477t.values = true := by
  decide +kernel
noncomputable def c477 : VerifiedNonhalting4 := ⟨c477M,
  GhostNGram.check_neverHalts c477M c477S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c477t_closed)⟩
noncomputable def c478M : Machine 4 := unpackMachine4 23998664817
noncomputable def c478t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcff3fffc3e0ff83f300f4cfd00c3c300304c32
noncomputable def c478S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c478t⟩
theorem c478t_closed : every (GhostNGram.checkLocal c478M c478S 1) c478t.values = true := by
  decide +kernel
noncomputable def c478 : VerifiedNonhalting4 := ⟨c478M,
  GhostNGram.check_neverHalts c478M c478S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c478t_closed)⟩
noncomputable def c479M : Machine 4 := unpackMachine4 24318664817
noncomputable def c479t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33ffc3e0ff83f300f4cfd00c3c300304c32
noncomputable def c479S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c479t⟩
theorem c479t_closed : every (GhostNGram.checkLocal c479M c479S 1) c479t.values = true := by
  decide +kernel
noncomputable def c479 : VerifiedNonhalting4 := ⟨c479M,
  GhostNGram.check_neverHalts c479M c479S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c479t_closed)⟩
noncomputable def c480M : Machine 4 := unpackMachine4 24510664817
noncomputable def c480t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffc0ff33fcffef0f8cfe0f0cc3233f43fd00f4030f0c00c103f4c3e
noncomputable def c480S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c480t⟩
theorem c480t_closed : every (GhostNGram.checkLocal c480M c480S 1) c480t.values = true := by
  decide +kernel
noncomputable def c480 : VerifiedNonhalting4 := ⟨c480M,
  GhostNGram.check_neverHalts c480M c480S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c480t_closed)⟩
noncomputable def c481M : Machine 4 := unpackMachine4 24830664817
noncomputable def c481tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fd00f40fd33f40c100c3c300c043c1
noncomputable def c481tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffc0ff33fcffe30fbc3e33f83c3
noncomputable def c481t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c481tl c481tr
noncomputable def c481S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c481t⟩
theorem c481tl_closed : every (GhostNGram.checkLocal c481M c481S 1) c481tl.values = true := by
  decide +kernel
theorem c481tr_closed : every (GhostNGram.checkLocal c481M c481S 1) c481tr.values = true := by
  decide +kernel
theorem c481t_closed : every (GhostNGram.checkLocal c481M c481S 1) c481t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c481tl c481tr (by decide +kernel) c481tl_closed c481tr_closed
noncomputable def c481 : VerifiedNonhalting4 := ⟨c481M,
  GhostNGram.check_neverHalts c481M c481S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c481t_closed)⟩
noncomputable def c482M : Machine 4 := unpackMachine4 25150664817
noncomputable def c482t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xffcfff0fcfcfefff8cff30c8cfd3ff40c100c3c3000f7c3e
noncomputable def c482S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c482t⟩
theorem c482t_closed : every (GhostNGram.checkLocal c482M c482S 1) c482t.values = true := by
  decide +kernel
noncomputable def c482 : VerifiedNonhalting4 := ⟨c482M,
  GhostNGram.check_neverHalts c482M c482S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c482t_closed)⟩
noncomputable def c483M : Machine 4 := unpackMachine4 25406664817
noncomputable def c483tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fd00f40fd33f40c100c3c300fc03c1
noncomputable def c483tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffc0ff33fcffe30fbc3e33f83f3
noncomputable def c483t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c483tl c483tr
noncomputable def c483S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c483t⟩
theorem c483tl_closed : every (GhostNGram.checkLocal c483M c483S 1) c483tl.values = true := by
  decide +kernel
theorem c483tr_closed : every (GhostNGram.checkLocal c483M c483S 1) c483tr.values = true := by
  decide +kernel
theorem c483t_closed : every (GhostNGram.checkLocal c483M c483S 1) c483t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c483tl c483tr (by decide +kernel) c483tl_closed c483tr_closed
noncomputable def c483 : VerifiedNonhalting4 := ⟨c483M,
  GhostNGram.check_neverHalts c483M c483S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c483t_closed)⟩
noncomputable def c484M : Machine 4 := unpackMachine4 25470664817
noncomputable def c484tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff40fd33f43c100c3c30030403d
noncomputable def c484tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffc0ff33fcffe30fbc3e33f83f3
noncomputable def c484t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c484tl c484tr
noncomputable def c484S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c484t⟩
theorem c484tl_closed : every (GhostNGram.checkLocal c484M c484S 1) c484tl.values = true := by
  decide +kernel
theorem c484tr_closed : every (GhostNGram.checkLocal c484M c484S 1) c484tr.values = true := by
  decide +kernel
theorem c484t_closed : every (GhostNGram.checkLocal c484M c484S 1) c484t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c484tl c484tr (by decide +kernel) c484tl_closed c484tr_closed
noncomputable def c484 : VerifiedNonhalting4 := ⟨c484M,
  GhostNGram.check_neverHalts c484M c484S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c484t_closed)⟩
noncomputable def c485M : Machine 4 := unpackMachine4 386344937
noncomputable def c485t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3c0300f4c32303003000300c1
noncomputable def c485S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c485t⟩
theorem c485t_closed : every (GhostNGram.checkLocal c485M c485S 1) c485t.values = true := by
  decide +kernel
noncomputable def c485 : VerifiedNonhalting4 := ⟨c485M,
  GhostNGram.check_neverHalts c485M c485S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c485t_closed)⟩
noncomputable def c486M : Machine 4 := unpackMachine4 415144977
noncomputable def c486t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf00c00e000c03d00c0c0c0304c32
noncomputable def c486S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c486t⟩
theorem c486t_closed : every (GhostNGram.checkLocal c486M c486S 1) c486t.values = true := by
  decide +kernel
noncomputable def c486 : VerifiedNonhalting4 := ⟨c486M,
  GhostNGram.check_neverHalts c486M c486S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c486t_closed)⟩
noncomputable def c487M : Machine 4 := unpackMachine4 437544977
noncomputable def c487tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xc0c800fd000c8003d0030403c1030f4330c0f030030c0c0300030003c0000c0303000cc
noncomputable def c487tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xf0c33cc0c30c33f00cf0030f00c33030f0f8303e030f833320f0c80332000f83003
noncomputable def c487t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3122) c487tl c487tr
noncomputable def c487S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xccc00), (unpackWindows 2 3 2 0xc0), c487t⟩
theorem c487tl_closed : every (GhostNGram.checkLocal c487M c487S 2) c487tl.values = true := by
  decide +kernel
theorem c487tr_closed : every (GhostNGram.checkLocal c487M c487S 2) c487tr.values = true := by
  decide +kernel
theorem c487t_closed : every (GhostNGram.checkLocal c487M c487S 2) c487t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3122) c487tl c487tr (by decide +kernel) c487tl_closed c487tr_closed
noncomputable def c487 : VerifiedNonhalting4 := ⟨c487M,
  GhostNGram.check_neverHalts c487M c487S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c487t_closed)⟩
noncomputable def c488M : Machine 4 := unpackMachine4 1666344997
noncomputable def c488t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xf30cbc030304030303003d
noncomputable def c488S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c488t⟩
theorem c488t_closed : every (GhostNGram.checkLocal c488M c488S 1) c488t.values = true := by
  decide +kernel
noncomputable def c488 : VerifiedNonhalting4 := ⟨c488M,
  GhostNGram.check_neverHalts c488M c488S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c488t_closed)⟩
noncomputable def c489M : Machine 4 := unpackMachine4 2946344997
noncomputable def c489t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cc32f00c0c100c0c0c000403d
noncomputable def c489S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c489t⟩
theorem c489t_closed : every (GhostNGram.checkLocal c489M c489S 1) c489t.values = true := by
  decide +kernel
noncomputable def c489 : VerifiedNonhalting4 := ⟨c489M,
  GhostNGram.check_neverHalts c489M c489S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c489t_closed)⟩
noncomputable def c490M : Machine 4 := unpackMachine4 4226344997
noncomputable def c490t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c03003cc32000cc03030403d00c000c3030032
noncomputable def c490S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c490t⟩
theorem c490t_closed : every (GhostNGram.checkLocal c490M c490S 1) c490t.values = true := by
  decide +kernel
noncomputable def c490 : VerifiedNonhalting4 := ⟨c490M,
  GhostNGram.check_neverHalts c490M c490S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c490t_closed)⟩
noncomputable def c491M : Machine 4 := unpackMachine4 5506344997
noncomputable def c491t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c003f00c03d00c0c0c0304c32
noncomputable def c491S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c491t⟩
theorem c491t_closed : every (GhostNGram.checkLocal c491M c491S 1) c491t.values = true := by
  decide +kernel
noncomputable def c491 : VerifiedNonhalting4 := ⟨c491M,
  GhostNGram.check_neverHalts c491M c491S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c491t_closed)⟩
noncomputable def c492M : Machine 4 := unpackMachine4 8066344997
noncomputable def c492t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xf30cbc030304030303003d
noncomputable def c492S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c492t⟩
theorem c492t_closed : every (GhostNGram.checkLocal c492M c492S 1) c492t.values = true := by
  decide +kernel
noncomputable def c492 : VerifiedNonhalting4 := ⟨c492M,
  GhostNGram.check_neverHalts c492M c492S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c492t_closed)⟩
noncomputable def c493M : Machine 4 := unpackMachine4 9346344997
noncomputable def c493t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cc32f00c0c100c0c0c000403d
noncomputable def c493S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c493t⟩
theorem c493t_closed : every (GhostNGram.checkLocal c493M c493S 1) c493t.values = true := by
  decide +kernel
noncomputable def c493 : VerifiedNonhalting4 := ⟨c493M,
  GhostNGram.check_neverHalts c493M c493S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c493t_closed)⟩
noncomputable def c494M : Machine 4 := unpackMachine4 10626344997
noncomputable def c494t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c03003cc32000cc03030403d00c000c3030032
noncomputable def c494S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c494t⟩
theorem c494t_closed : every (GhostNGram.checkLocal c494M c494S 1) c494t.values = true := by
  decide +kernel
noncomputable def c494 : VerifiedNonhalting4 := ⟨c494M,
  GhostNGram.check_neverHalts c494M c494S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c494t_closed)⟩
noncomputable def c495M : Machine 4 := unpackMachine4 11906344997
noncomputable def c495t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c003f00c03d00c0c0c0304c32
noncomputable def c495S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c495t⟩
theorem c495t_closed : every (GhostNGram.checkLocal c495M c495S 1) c495t.values = true := by
  decide +kernel
noncomputable def c495 : VerifiedNonhalting4 := ⟨c495M,
  GhostNGram.check_neverHalts c495M c495S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c495t_closed)⟩
noncomputable def c496M : Machine 4 := unpackMachine4 15746344997
noncomputable def c496t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xff03f00f4c32f00cc01030400100c0c0cc0070c1
noncomputable def c496S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c496t⟩
theorem c496t_closed : every (GhostNGram.checkLocal c496M c496S 1) c496t.values = true := by
  decide +kernel
noncomputable def c496 : VerifiedNonhalting4 := ⟨c496M,
  GhostNGram.check_neverHalts c496M c496S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c496t_closed)⟩
noncomputable def c497M : Machine 4 := unpackMachine4 17026344997
noncomputable def c497t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3f30cbc030304030303003d
noncomputable def c497S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c497t⟩
theorem c497t_closed : every (GhostNGram.checkLocal c497M c497S 1) c497t.values = true := by
  decide +kernel
noncomputable def c497 : VerifiedNonhalting4 := ⟨c497M,
  GhostNGram.check_neverHalts c497M c497S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c497t_closed)⟩
noncomputable def c498M : Machine 4 := unpackMachine4 18306344997
noncomputable def c498t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc003300fc03030403d00c000c3030c32
noncomputable def c498S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c498t⟩
theorem c498t_closed : every (GhostNGram.checkLocal c498M c498S 1) c498t.values = true := by
  decide +kernel
noncomputable def c498 : VerifiedNonhalting4 := ⟨c498M,
  GhostNGram.check_neverHalts c498M c498S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c498t_closed)⟩
noncomputable def c499M : Machine 4 := unpackMachine4 22146344997
noncomputable def c499t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3f30cbc030304030303003d
noncomputable def c499S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c499t⟩
theorem c499t_closed : every (GhostNGram.checkLocal c499M c499S 1) c499t.values = true := by
  decide +kernel
noncomputable def c499 : VerifiedNonhalting4 := ⟨c499M,
  GhostNGram.check_neverHalts c499M c499S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c499t_closed)⟩
noncomputable def c500M : Machine 4 := unpackMachine4 24706344997
noncomputable def c500tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fcbc0330c8f3233c80c100f4c0c00c03303c3033d
noncomputable def c500tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ffffff33ffcff0ffc03ff0fc3c3030fcc3ff0ff3f
noncomputable def c500t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16131) c500tl c500tr
noncomputable def c500S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c500t⟩
theorem c500tl_closed : every (GhostNGram.checkLocal c500M c500S 1) c500tl.values = true := by
  decide +kernel
theorem c500tr_closed : every (GhostNGram.checkLocal c500M c500S 1) c500tr.values = true := by
  decide +kernel
theorem c500t_closed : every (GhostNGram.checkLocal c500M c500S 1) c500t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16131) c500tl c500tr (by decide +kernel) c500tl_closed c500tr_closed
noncomputable def c500 : VerifiedNonhalting4 := ⟨c500M,
  GhostNGram.check_neverHalts c500M c500S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c500t_closed)⟩
noncomputable def c501M : Machine 4 := unpackMachine4 389545137
noncomputable def c501tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc304cc1cff00fcc3f00c1c0f33f03fc0cf000c30300fc0c3c
noncomputable def c501tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfcef00cc0ecff4c3233380fdc3f403dcf04fc1c0f43fd
noncomputable def c501t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c501tl c501tr
noncomputable def c501S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c501t⟩
theorem c501tl_closed : every (GhostNGram.checkLocal c501M c501S 1) c501tl.values = true := by
  decide +kernel
theorem c501tr_closed : every (GhostNGram.checkLocal c501M c501S 1) c501tr.values = true := by
  decide +kernel
theorem c501t_closed : every (GhostNGram.checkLocal c501M c501S 1) c501t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c501tl c501tr (by decide +kernel) c501tl_closed c501tr_closed
noncomputable def c501 : VerifiedNonhalting4 := ⟨c501M,
  GhostNGram.check_neverHalts c501M c501S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c501t_closed)⟩
noncomputable def c502M : Machine 4 := unpackMachine4 392745137
noncomputable def c502tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3043c100070010304c3c03f33f000c03f03fc30fc
noncomputable def c502tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f3bc0330c8c0e333b0fd0ff703d3f0403d03f73fd
noncomputable def c502t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13249) c502tl c502tr
noncomputable def c502S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c502t⟩
theorem c502tl_closed : every (GhostNGram.checkLocal c502M c502S 1) c502tl.values = true := by
  decide +kernel
theorem c502tr_closed : every (GhostNGram.checkLocal c502M c502S 1) c502tr.values = true := by
  decide +kernel
theorem c502t_closed : every (GhostNGram.checkLocal c502M c502S 1) c502t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13249) c502tl c502tr (by decide +kernel) c502tl_closed c502tr_closed
noncomputable def c502 : VerifiedNonhalting4 := ⟨c502M,
  GhostNGram.check_neverHalts c502M c502S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c502t_closed)⟩
noncomputable def c503M : Machine 4 := unpackMachine4 395945137
noncomputable def c503tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303ccfc0ff000f0cf000c00f0c3c03f0
noncomputable def c503tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf73c13f070c103f30fc03043c1
noncomputable def c503tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3132) c503tll c503tlr
noncomputable def c503trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc038c320038032c3f43fdcff7032
noncomputable def c503trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf00cfce300c3ce033b0ce333b3ce
noncomputable def c503tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c503trl c503trr
noncomputable def c503t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c503tl c503tr
noncomputable def c503S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c503t⟩
theorem c503tll_closed : every (GhostNGram.checkLocal c503M c503S 1) c503tll.values = true := by
  decide +kernel
theorem c503tlr_closed : every (GhostNGram.checkLocal c503M c503S 1) c503tlr.values = true := by
  decide +kernel
theorem c503tl_closed : every (GhostNGram.checkLocal c503M c503S 1) c503tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3132) c503tll c503tlr (by decide +kernel) c503tll_closed c503tlr_closed
theorem c503trl_closed : every (GhostNGram.checkLocal c503M c503S 1) c503trl.values = true := by
  decide +kernel
theorem c503trr_closed : every (GhostNGram.checkLocal c503M c503S 1) c503trr.values = true := by
  decide +kernel
theorem c503tr_closed : every (GhostNGram.checkLocal c503M c503S 1) c503tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c503trl c503trr (by decide +kernel) c503trl_closed c503trr_closed
theorem c503t_closed : every (GhostNGram.checkLocal c503M c503S 1) c503t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c503tl c503tr (by decide +kernel) c503tl_closed c503tr_closed
noncomputable def c503 : VerifiedNonhalting4 := ⟨c503M,
  GhostNGram.check_neverHalts c503M c503S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c503t_closed)⟩
noncomputable def c504M : Machine 4 := unpackMachine4 405545137
noncomputable def c504tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xf403c103f040cfc0ccf000fc003043c3c0c0f00c3c00fc00030003c00cf0000f0033c
noncomputable def c504tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3f30cf3033c30cf0030c3383cce3f00c3c0e0ccc8300e0c0c800fd033f403fd0f0c8330e
noncomputable def c504t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3133) c504tl c504tr
noncomputable def c504S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30ccc00), (unpackWindows 2 3 2 0xc0), c504t⟩
theorem c504tl_closed : every (GhostNGram.checkLocal c504M c504S 2) c504tl.values = true := by
  decide +kernel
theorem c504tr_closed : every (GhostNGram.checkLocal c504M c504S 2) c504tr.values = true := by
  decide +kernel
theorem c504t_closed : every (GhostNGram.checkLocal c504M c504S 2) c504t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3133) c504tl c504tr (by decide +kernel) c504tl_closed c504tr_closed
noncomputable def c504 : VerifiedNonhalting4 := ⟨c504M,
  GhostNGram.check_neverHalts c504M c504S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c504t_closed)⟩
noncomputable def c505M : Machine 4 := unpackMachine4 411945137
noncomputable def c505tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfc030f03c3c0ccf0003c000c000f000fc0303c
noncomputable def c505tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x32003f40cfd00ff4003d0030403c103f040c3d
noncomputable def c505tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3324) c505tll c505tlr
noncomputable def c505trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x330e030383c0e00c38000e030c83c320ccc8300e
noncomputable def c505trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfcc30cc0cf3033c30c3c030f33830033c00cfc03
noncomputable def c505tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12494) c505trl c505trr
noncomputable def c505t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12338) c505tl c505tr
noncomputable def c505S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30ccc00), (unpackWindows 2 3 2 0xc0), c505t⟩
theorem c505tll_closed : every (GhostNGram.checkLocal c505M c505S 2) c505tll.values = true := by
  decide +kernel
theorem c505tlr_closed : every (GhostNGram.checkLocal c505M c505S 2) c505tlr.values = true := by
  decide +kernel
theorem c505tl_closed : every (GhostNGram.checkLocal c505M c505S 2) c505tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3324) c505tll c505tlr (by decide +kernel) c505tll_closed c505tlr_closed
theorem c505trl_closed : every (GhostNGram.checkLocal c505M c505S 2) c505trl.values = true := by
  decide +kernel
theorem c505trr_closed : every (GhostNGram.checkLocal c505M c505S 2) c505trr.values = true := by
  decide +kernel
theorem c505tr_closed : every (GhostNGram.checkLocal c505M c505S 2) c505tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12494) c505trl c505trr (by decide +kernel) c505trl_closed c505trr_closed
theorem c505t_closed : every (GhostNGram.checkLocal c505M c505S 2) c505t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12338) c505tl c505tr (by decide +kernel) c505tl_closed c505tr_closed
noncomputable def c505 : VerifiedNonhalting4 := ⟨c505M,
  GhostNGram.check_neverHalts c505M c505S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c505t_closed)⟩
noncomputable def c506M : Machine 4 := unpackMachine4 421545137
noncomputable def c506tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfff00c1f3f03fc3ff3c3c03f03f000c3c3030f0cfc
noncomputable def c506tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffef00cc3ef0f8cfef3f43fd00f40fd33f4c32
noncomputable def c506t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c506tl c506tr
noncomputable def c506S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c506t⟩
theorem c506tl_closed : every (GhostNGram.checkLocal c506M c506S 1) c506tl.values = true := by
  decide +kernel
theorem c506tr_closed : every (GhostNGram.checkLocal c506M c506S 1) c506tr.values = true := by
  decide +kernel
theorem c506t_closed : every (GhostNGram.checkLocal c506M c506S 1) c506t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c506tl c506tr (by decide +kernel) c506tl_closed c506tr_closed
noncomputable def c506 : VerifiedNonhalting4 := ⟨c506M,
  GhostNGram.check_neverHalts c506M c506S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c506t_closed)⟩
noncomputable def c507M : Machine 4 := unpackMachine4 424745137
noncomputable def c507tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f3c3c03f30fc3fc3ff000c03f0cfc0c3c
noncomputable def c507tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf07c0103070c1fff00010ff33fc3ff3001
noncomputable def c507tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15612) c507tll c507tlr
noncomputable def c507trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ff7cfd0ff73fdf0f40fd3f07fc100f70fd
noncomputable def c507trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c03f3f8ffefffbc3e30cbc3230f8cfe
noncomputable def c507tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c507trl c507trr
noncomputable def c507t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13249) c507tl c507tr
noncomputable def c507S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c507t⟩
theorem c507tll_closed : every (GhostNGram.checkLocal c507M c507S 1) c507tll.values = true := by
  decide +kernel
theorem c507tlr_closed : every (GhostNGram.checkLocal c507M c507S 1) c507tlr.values = true := by
  decide +kernel
theorem c507tl_closed : every (GhostNGram.checkLocal c507M c507S 1) c507tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15612) c507tll c507tlr (by decide +kernel) c507tll_closed c507tlr_closed
theorem c507trl_closed : every (GhostNGram.checkLocal c507M c507S 1) c507trl.values = true := by
  decide +kernel
theorem c507trr_closed : every (GhostNGram.checkLocal c507M c507S 1) c507trr.values = true := by
  decide +kernel
theorem c507tr_closed : every (GhostNGram.checkLocal c507M c507S 1) c507tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c507trl c507trr (by decide +kernel) c507trl_closed c507trr_closed
theorem c507t_closed : every (GhostNGram.checkLocal c507M c507S 1) c507t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13249) c507tl c507tr (by decide +kernel) c507tl_closed c507tr_closed
noncomputable def c507 : VerifiedNonhalting4 := ⟨c507M,
  GhostNGram.check_neverHalts c507M c507S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c507t_closed)⟩
noncomputable def c508M : Machine 4 := unpackMachine4 427945137
noncomputable def c508tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3043c10ff0ffcfff00fc33f0c3c00c03f0f0f3cfc
noncomputable def c508tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffef00ccfef3f8ffef0c8c3e03f43fd30cbc3e
noncomputable def c508t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c508tl c508tr
noncomputable def c508S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c508t⟩
theorem c508tl_closed : every (GhostNGram.checkLocal c508M c508S 1) c508tl.values = true := by
  decide +kernel
theorem c508tr_closed : every (GhostNGram.checkLocal c508M c508S 1) c508tr.values = true := by
  decide +kernel
theorem c508t_closed : every (GhostNGram.checkLocal c508M c508S 1) c508t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c508tl c508tr (by decide +kernel) c508tl_closed c508tr_closed
noncomputable def c508 : VerifiedNonhalting4 := ⟨c508M,
  GhostNGram.check_neverHalts c508M c508S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c508t_closed)⟩
noncomputable def c509M : Machine 4 := unpackMachine4 437545137
noncomputable def c509t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c0333f8ffe30c80fd0ff4c3e0f043fc0304c3c00c03f003f003d
noncomputable def c509S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c509t⟩
theorem c509t_closed : every (GhostNGram.checkLocal c509M c509S 1) c509t.values = true := by
  decide +kernel
noncomputable def c509 : VerifiedNonhalting4 := ⟨c509M,
  GhostNGram.check_neverHalts c509M c509S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c509t_closed)⟩
noncomputable def c510M : Machine 4 := unpackMachine4 440745137
noncomputable def c510t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ffbc0330f83fd30c8cfe00f40c10f04c3c00c03f003f00fd
noncomputable def c510S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c510t⟩
theorem c510t_closed : every (GhostNGram.checkLocal c510M c510S 1) c510t.values = true := by
  decide +kernel
noncomputable def c510 : VerifiedNonhalting4 := ⟨c510M,
  GhostNGram.check_neverHalts c510M c510S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c510t_closed)⟩
noncomputable def c511M : Machine 4 := unpackMachine4 437545157
noncomputable def c511t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf00c0fd30c8c3e03043c100c0c3c03f003d
noncomputable def c511S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c511t⟩
theorem c511t_closed : every (GhostNGram.checkLocal c511M c511S 1) c511t.values = true := by
  decide +kernel
noncomputable def c511 : VerifiedNonhalting4 := ⟨c511M,
  GhostNGram.check_neverHalts c511M c511S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c511t_closed)⟩
noncomputable def c512M : Machine 4 := unpackMachine4 392745177
noncomputable def c512t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3c0330c80ce030403030f003d
noncomputable def c512S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c512t⟩
theorem c512t_closed : every (GhostNGram.checkLocal c512M c512S 1) c512t.values = true := by
  decide +kernel
noncomputable def c512 : VerifiedNonhalting4 := ⟨c512M,
  GhostNGram.check_neverHalts c512M c512S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c512t_closed)⟩
noncomputable def c513M : Machine 4 := unpackMachine4 408745177
noncomputable def c513t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf00cc3203380c100c0c3c0c0403d
noncomputable def c513S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c513t⟩
theorem c513t_closed : every (GhostNGram.checkLocal c513M c513S 1) c513t.values = true := by
  decide +kernel
noncomputable def c513 : VerifiedNonhalting4 := ⟨c513M,
  GhostNGram.check_neverHalts c513M c513S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c513t_closed)⟩
noncomputable def c514M : Machine 4 := unpackMachine4 415145177
noncomputable def c514tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x303200304003d030f43c3c000c00c300c0f0333c
noncomputable def c514tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfcc300c0cf3033c30cf0030ccc800ce03338fc03
noncomputable def c514t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15410) c514tl c514tr
noncomputable def c514S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 2 3 2 0xc0), c514t⟩
theorem c514tl_closed : every (GhostNGram.checkLocal c514M c514S 2) c514tl.values = true := by
  decide +kernel
theorem c514tr_closed : every (GhostNGram.checkLocal c514M c514S 2) c514tr.values = true := by
  decide +kernel
theorem c514t_closed : every (GhostNGram.checkLocal c514M c514S 2) c514t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15410) c514tl c514tr (by decide +kernel) c514tl_closed c514tr_closed
noncomputable def c514 : VerifiedNonhalting4 := ⟨c514M,
  GhostNGram.check_neverHalts c514M c514S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c514t_closed)⟩
noncomputable def c515M : Machine 4 := unpackMachine4 421545177
noncomputable def c515t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3c0330c80fe030403030f003d
noncomputable def c515S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c515t⟩
theorem c515t_closed : every (GhostNGram.checkLocal c515M c515S 1) c515t.values = true := by
  decide +kernel
noncomputable def c515 : VerifiedNonhalting4 := ⟨c515M,
  GhostNGram.check_neverHalts c515M c515S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c515t_closed)⟩
noncomputable def c516M : Machine 4 := unpackMachine4 424745177
noncomputable def c516t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cfef00c0fe30cbc3233f803d30f7c3c00c0c3c0307c3d
noncomputable def c516S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c516t⟩
theorem c516t_closed : every (GhostNGram.checkLocal c516M c516S 1) c516t.values = true := by
  decide +kernel
noncomputable def c516 : VerifiedNonhalting4 := ⟨c516M,
  GhostNGram.check_neverHalts c516M c516S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c516t_closed)⟩
noncomputable def c517M : Machine 4 := unpackMachine4 427945177
noncomputable def c517t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cfef00c0fe30fbc3e33f803d30cbc3c00c0c3c0307c32
noncomputable def c517S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c517t⟩
theorem c517t_closed : every (GhostNGram.checkLocal c517M c517S 1) c517t.values = true := by
  decide +kernel
noncomputable def c517 : VerifiedNonhalting4 := ⟨c517M,
  GhostNGram.check_neverHalts c517M c517S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c517t_closed)⟩
noncomputable def c518M : Machine 4 := unpackMachine4 440745177
noncomputable def c518t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf00cc3230f80fe0f0403d00c0c3c03040fd
noncomputable def c518S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c518t⟩
theorem c518t_closed : every (GhostNGram.checkLocal c518M c518S 1) c518t.values = true := by
  decide +kernel
noncomputable def c518 : VerifiedNonhalting4 := ⟨c518M,
  GhostNGram.check_neverHalts c518M c518S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c518t_closed)⟩
noncomputable def c519M : Machine 4 := unpackMachine4 2946345197
noncomputable def c519t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xcf30cbc03030403030f003d
noncomputable def c519S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c519t⟩
theorem c519t_closed : every (GhostNGram.checkLocal c519M c519S 1) c519t.values = true := by
  decide +kernel
noncomputable def c519 : VerifiedNonhalting4 := ⟨c519M,
  GhostNGram.check_neverHalts c519M c519S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c519t_closed)⟩
noncomputable def c520M : Machine 4 := unpackMachine4 5506345197
noncomputable def c520t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf000fc03003c03d00c0c3c0304c32
noncomputable def c520S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c520t⟩
theorem c520t_closed : every (GhostNGram.checkLocal c520M c520S 1) c520t.values = true := by
  decide +kernel
noncomputable def c520 : VerifiedNonhalting4 := ⟨c520M,
  GhostNGram.check_neverHalts c520M c520S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c520t_closed)⟩
noncomputable def c521M : Machine 4 := unpackMachine4 8066345197
noncomputable def c521t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x33fc0ffc3ff0333cbc03f30cc3200f433d3cf00300cc0c3c0304f32
noncomputable def c521S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c521t⟩
theorem c521t_closed : every (GhostNGram.checkLocal c521M c521S 1) c521t.values = true := by
  decide +kernel
noncomputable def c521 : VerifiedNonhalting4 := ⟨c521M,
  GhostNGram.check_neverHalts c521M c521S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c521t_closed)⟩
noncomputable def c522M : Machine 4 := unpackMachine4 9346345197
noncomputable def c522t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33cc32f00c0c100c0c3c0c0403d
noncomputable def c522S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c522t⟩
theorem c522t_closed : every (GhostNGram.checkLocal c522M c522S 1) c522t.values = true := by
  decide +kernel
noncomputable def c522 : VerifiedNonhalting4 := ⟨c522M,
  GhostNGram.check_neverHalts c522M c522S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c522t_closed)⟩
noncomputable def c523M : Machine 4 := unpackMachine4 11906345197
noncomputable def c523tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf20cf4c323cc80c100c0c3c3cf003d
noncomputable def c523tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf303fc0ffc3fcc3f00c303fc0c00f
noncomputable def c523t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3) c523tl c523tr
noncomputable def c523S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c523t⟩
theorem c523tl_closed : every (GhostNGram.checkLocal c523M c523S 1) c523tl.values = true := by
  decide +kernel
theorem c523tr_closed : every (GhostNGram.checkLocal c523M c523S 1) c523tr.values = true := by
  decide +kernel
theorem c523t_closed : every (GhostNGram.checkLocal c523M c523S 1) c523t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3) c523tl c523tr (by decide +kernel) c523tl_closed c523tr_closed
noncomputable def c523 : VerifiedNonhalting4 := ⟨c523M,
  GhostNGram.check_neverHalts c523M c523S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c523t_closed)⟩
noncomputable def c524M : Machine 4 := unpackMachine4 14466345197
noncomputable def c524t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xff30cbc03030403030f003d
noncomputable def c524S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c524t⟩
theorem c524t_closed : every (GhostNGram.checkLocal c524M c524S 1) c524t.values = true := by
  decide +kernel
noncomputable def c524 : VerifiedNonhalting4 := ⟨c524M,
  GhostNGram.check_neverHalts c524M c524S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c524t_closed)⟩
noncomputable def c525M : Machine 4 := unpackMachine4 15746345197
noncomputable def c525t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfff3ffc0330cbc3203fc03d30f7c3c00c0c3c0307c3d
noncomputable def c525S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c525t⟩
theorem c525t_closed : every (GhostNGram.checkLocal c525M c525S 1) c525t.values = true := by
  decide +kernel
noncomputable def c525 : VerifiedNonhalting4 := ⟨c525M,
  GhostNGram.check_neverHalts c525M c525S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c525t_closed)⟩
noncomputable def c526M : Machine 4 := unpackMachine4 18306345197
noncomputable def c526t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffc0330fc03d00c0c3c0304c32
noncomputable def c526S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c526t⟩
theorem c526t_closed : every (GhostNGram.checkLocal c526M c526S 1) c526t.values = true := by
  decide +kernel
noncomputable def c526 : VerifiedNonhalting4 := ⟨c526M,
  GhostNGram.check_neverHalts c526M c526S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c526t_closed)⟩
noncomputable def c527M : Machine 4 := unpackMachine4 24706345197
noncomputable def c527tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fcbc0330c8f3233c80c100f4c3c00c03303cf033d
noncomputable def c527tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffccfff3fc3fff0fff3ff30c3c3ff0c0ff
noncomputable def c527t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16131) c527tl c527tr
noncomputable def c527S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c527t⟩
theorem c527tl_closed : every (GhostNGram.checkLocal c527M c527S 1) c527tl.values = true := by
  decide +kernel
theorem c527tr_closed : every (GhostNGram.checkLocal c527M c527S 1) c527tr.values = true := by
  decide +kernel
theorem c527t_closed : every (GhostNGram.checkLocal c527M c527S 1) c527t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16131) c527tl c527tr (by decide +kernel) c527tl_closed c527tr_closed
noncomputable def c527 : VerifiedNonhalting4 := ⟨c527M,
  GhostNGram.check_neverHalts c527M c527S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c527t_closed)⟩
noncomputable def c528M : Machine 4 := unpackMachine4 533544997
noncomputable def c528t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc03f00c00e303800300f403200c000c0304c32
noncomputable def c528S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c528t⟩
theorem c528t_closed : every (GhostNGram.checkLocal c528M c528S 1) c528t.values = true := by
  decide +kernel
noncomputable def c528 : VerifiedNonhalting4 := ⟨c528M,
  GhostNGram.check_neverHalts c528M c528S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c528t_closed)⟩
noncomputable def c529M : Machine 4 := unpackMachine4 533545137
noncomputable def c529t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf00c0fd30c8c0e03043c100c00f000f003d
noncomputable def c529S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c529t⟩
theorem c529t_closed : every (GhostNGram.checkLocal c529M c529S 1) c529t.values = true := by
  decide +kernel
noncomputable def c529 : VerifiedNonhalting4 := ⟨c529M,
  GhostNGram.check_neverHalts c529M c529S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c529t_closed)⟩
noncomputable def c530M : Machine 4 := unpackMachine4 533545197
noncomputable def c530tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcc80c3d0c0c83c32030f000c1000c00c30000f0003d
noncomputable def c530tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c30cf3030030c30c30cc38f0030c0383c0e00c38fc03
noncomputable def c530t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13106) c530tl c530tr
noncomputable def c530S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xccc00), (unpackWindows 2 3 2 0xc0), c530t⟩
theorem c530tl_closed : every (GhostNGram.checkLocal c530M c530S 2) c530tl.values = true := by
  decide +kernel
theorem c530tr_closed : every (GhostNGram.checkLocal c530M c530S 2) c530tr.values = true := by
  decide +kernel
theorem c530t_closed : every (GhostNGram.checkLocal c530M c530S 2) c530t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13106) c530tl c530tr (by decide +kernel) c530tl_closed c530tr_closed
noncomputable def c530 : VerifiedNonhalting4 := ⟨c530M,
  GhostNGram.check_neverHalts c530M c530S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c530t_closed)⟩
noncomputable def c531M : Machine 4 := unpackMachine4 8223144817
noncomputable def c531t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xf303bc0300f40300304c32
noncomputable def c531S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c531t⟩
theorem c531t_closed : every (GhostNGram.checkLocal c531M c531S 1) c531t.values = true := by
  decide +kernel
noncomputable def c531 : VerifiedNonhalting4 := ⟨c531M,
  GhostNGram.check_neverHalts c531M c531S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c531t_closed)⟩
noncomputable def c532M : Machine 4 := unpackMachine4 21023144817
noncomputable def c532t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcc32303bc030f0403d00c00f003040fd
noncomputable def c532S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c532t⟩
theorem c532t_closed : every (GhostNGram.checkLocal c532M c532S 1) c532t.values = true := by
  decide +kernel
noncomputable def c532 : VerifiedNonhalting4 := ⟨c532M,
  GhostNGram.check_neverHalts c532M c532S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c532t_closed)⟩
noncomputable def c533M : Machine 4 := unpackMachine4 565544837
noncomputable def c533t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf00cc3230f80c100c000c033003d
noncomputable def c533S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c533t⟩
theorem c533t_closed : every (GhostNGram.checkLocal c533M c533S 1) c533t.values = true := by
  decide +kernel
noncomputable def c533 : VerifiedNonhalting4 := ⟨c533M,
  GhostNGram.check_neverHalts c533M c533S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c533t_closed)⟩
noncomputable def c534M : Machine 4 := unpackMachine4 565544857
noncomputable def c534t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3c0330c8c3e0304030033003d
noncomputable def c534S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c534t⟩
theorem c534t_closed : every (GhostNGram.checkLocal c534M c534S 1) c534t.values = true := by
  decide +kernel
noncomputable def c534 : VerifiedNonhalting4 := ⟨c534M,
  GhostNGram.check_neverHalts c534M c534S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c534t_closed)⟩
noncomputable def c535M : Machine 4 := unpackMachine4 565544877
noncomputable def c535t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3ef00c0fd30c803e03043c100c00f0033003d
noncomputable def c535S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c535t⟩
theorem c535t_closed : every (GhostNGram.checkLocal c535M c535S 1) c535t.values = true := by
  decide +kernel
noncomputable def c535 : VerifiedNonhalting4 := ⟨c535M,
  GhostNGram.check_neverHalts c535M c535S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c535t_closed)⟩
noncomputable def c536M : Machine 4 := unpackMachine4 565544957
noncomputable def c536t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf00cc3230f80c100c00cc0c0403d
noncomputable def c536S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c536t⟩
theorem c536t_closed : every (GhostNGram.checkLocal c536M c536S 1) c536t.values = true := by
  decide +kernel
noncomputable def c536 : VerifiedNonhalting4 := ⟨c536M,
  GhostNGram.check_neverHalts c536M c536S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c536t_closed)⟩
noncomputable def c537M : Machine 4 := unpackMachine4 565544977
noncomputable def c537tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3f403c1000f40ccc000c00cf00033000c1
noncomputable def c537tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf30cf0030c30c033e0c0c803320c0f8333e
noncomputable def c537t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3325) c537tl c537tr
noncomputable def c537S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 2 3 2 0xc0), c537t⟩
theorem c537tl_closed : every (GhostNGram.checkLocal c537M c537S 2) c537tl.values = true := by
  decide +kernel
theorem c537tr_closed : every (GhostNGram.checkLocal c537M c537S 2) c537tr.values = true := by
  decide +kernel
theorem c537t_closed : every (GhostNGram.checkLocal c537M c537S 2) c537t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3325) c537tl c537tr (by decide +kernel) c537tl_closed c537tr_closed
noncomputable def c537 : VerifiedNonhalting4 := ⟨c537M,
  GhostNGram.check_neverHalts c537M c537S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c537t_closed)⟩
noncomputable def c538M : Machine 4 := unpackMachine4 565544997
noncomputable def c538tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc0c80c32030f400fd033f400c100f0400cc000c000f003330003d
noncomputable def c538tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c30cfcc300c0c33033cc0c333e3c00c0c3e0ccc8303e0f0f8fc03
noncomputable def c538t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15410) c538tl c538tr
noncomputable def c538S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 2 3 2 0xc0), c538t⟩
theorem c538tl_closed : every (GhostNGram.checkLocal c538M c538S 2) c538tl.values = true := by
  decide +kernel
theorem c538tr_closed : every (GhostNGram.checkLocal c538M c538S 2) c538tr.values = true := by
  decide +kernel
theorem c538t_closed : every (GhostNGram.checkLocal c538M c538S 2) c538t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15410) c538tl c538tr (by decide +kernel) c538tl_closed c538tr_closed
noncomputable def c538 : VerifiedNonhalting4 := ⟨c538M,
  GhostNGram.check_neverHalts c538M c538S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c538t_closed)⟩
noncomputable def c539M : Machine 4 := unpackMachine4 565545037
noncomputable def c539t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c0330fbc3ef3f403d33f4c32f3f00fc33f0c3c00c3c30f0f00c1
noncomputable def c539S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c539t⟩
theorem c539t_closed : every (GhostNGram.checkLocal c539M c539S 1) c539t.values = true := by
  decide +kernel
noncomputable def c539 : VerifiedNonhalting4 := ⟨c539M,
  GhostNGram.check_neverHalts c539M c539S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c539t_closed)⟩
noncomputable def c540M : Machine 4 := unpackMachine4 565545057
noncomputable def c540t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c3ef00fc32f0f4c3230f80c100f4cfc00c00fcf3f0c3d
noncomputable def c540S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c540t⟩
theorem c540t_closed : every (GhostNGram.checkLocal c540M c540S 1) c540t.values = true := by
  decide +kernel
noncomputable def c540 : VerifiedNonhalting4 := ⟨c540M,
  GhostNGram.check_neverHalts c540M c540S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c540t_closed)⟩
noncomputable def c541M : Machine 4 := unpackMachine4 565545077
noncomputable def c541t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3c0330c8c3e030403003f003d
noncomputable def c541S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c541t⟩
theorem c541t_closed : every (GhostNGram.checkLocal c541M c541S 1) c541t.values = true := by
  decide +kernel
noncomputable def c541 : VerifiedNonhalting4 := ⟨c541M,
  GhostNGram.check_neverHalts c541M c541S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c541t_closed)⟩
noncomputable def c542M : Machine 4 := unpackMachine4 565545137
noncomputable def c542t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ffbc0330f83fd30c8cfe00f40c10f040fc00c03f00ff00fd
noncomputable def c542S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c542t⟩
theorem c542t_closed : every (GhostNGram.checkLocal c542M c542S 1) c542t.values = true := by
  decide +kernel
noncomputable def c542 : VerifiedNonhalting4 := ⟨c542M,
  GhostNGram.check_neverHalts c542M c542S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c542t_closed)⟩
noncomputable def c543M : Machine 4 := unpackMachine4 565545157
noncomputable def c543t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0303f4c3230f83c100c00fc030403d
noncomputable def c543S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c543t⟩
theorem c543t_closed : every (GhostNGram.checkLocal c543M c543S 1) c543t.values = true := by
  decide +kernel
noncomputable def c543 : VerifiedNonhalting4 := ⟨c543M,
  GhostNGram.check_neverHalts c543M c543S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c543t_closed)⟩
noncomputable def c544M : Machine 4 := unpackMachine4 565545197
noncomputable def c544tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3f403c1000f40cfc000c00cf0003f000c1
noncomputable def c544tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcf0cf00300f0c0f3e0c0c80f320c0f83f3e
noncomputable def c544t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3325) c544tl c544tr
noncomputable def c544S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xfcc3f00), (unpackWindows 2 3 2 0xc0), c544t⟩
theorem c544tl_closed : every (GhostNGram.checkLocal c544M c544S 2) c544tl.values = true := by
  decide +kernel
theorem c544tr_closed : every (GhostNGram.checkLocal c544M c544S 2) c544tr.values = true := by
  decide +kernel
theorem c544t_closed : every (GhostNGram.checkLocal c544M c544S 2) c544t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3325) c544tl c544tr (by decide +kernel) c544tl_closed c544tr_closed
noncomputable def c544 : VerifiedNonhalting4 := ⟨c544M,
  GhostNGram.check_neverHalts c544M c544S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c544t_closed)⟩
noncomputable def c545M : Machine 4 := unpackMachine4 21055144817
noncomputable def c545t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fc3ff3ff8c3e33fbc030ff403d03f40c100c03f00f04c32
noncomputable def c545S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c545t⟩
theorem c545t_closed : every (GhostNGram.checkLocal c545M c545S 1) c545t.values = true := by
  decide +kernel
noncomputable def c545 : VerifiedNonhalting4 := ⟨c545M,
  GhostNGram.check_neverHalts c545M c545S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c545t_closed)⟩
noncomputable def c546M : Machine 4 := unpackMachine4 8258344837
noncomputable def c546t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc0f30cbc030304030003003d
noncomputable def c546S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c546t⟩
theorem c546t_closed : every (GhostNGram.checkLocal c546M c546S 1) c546t.values = true := by
  decide +kernel
noncomputable def c546 : VerifiedNonhalting4 := ⟨c546M,
  GhostNGram.check_neverHalts c546M c546S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c546t_closed)⟩
noncomputable def c547M : Machine 4 := unpackMachine4 8258344857
noncomputable def c547t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303cc32f00c0c100c000c000403d
noncomputable def c547S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c547t⟩
theorem c547t_closed : every (GhostNGram.checkLocal c547M c547S 1) c547t.values = true := by
  decide +kernel
noncomputable def c547 : VerifiedNonhalting4 := ⟨c547M,
  GhostNGram.check_neverHalts c547M c547S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c547t_closed)⟩
noncomputable def c548M : Machine 4 := unpackMachine4 8258344877
noncomputable def c548t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303cc03f00c00f00f403200c000c0304c32
noncomputable def c548S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c548t⟩
theorem c548t_closed : every (GhostNGram.checkLocal c548M c548S 1) c548t.values = true := by
  decide +kernel
noncomputable def c548 : VerifiedNonhalting4 := ⟨c548M,
  GhostNGram.check_neverHalts c548M c548S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c548t_closed)⟩
noncomputable def c549M : Machine 4 := unpackMachine4 8258344897
noncomputable def c549t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303c003f00c03d00c000c0304c32
noncomputable def c549S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c549t⟩
theorem c549t_closed : every (GhostNGram.checkLocal c549M c549S 1) c549t.values = true := by
  decide +kernel
noncomputable def c549 : VerifiedNonhalting4 := ⟨c549M,
  GhostNGram.check_neverHalts c549M c549S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c549t_closed)⟩
noncomputable def c550M : Machine 4 := unpackMachine4 8258344937
noncomputable def c550t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc0f30cbc030304030003003d
noncomputable def c550S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c550t⟩
theorem c550t_closed : every (GhostNGram.checkLocal c550M c550S 1) c550t.values = true := by
  decide +kernel
noncomputable def c550 : VerifiedNonhalting4 := ⟨c550M,
  GhostNGram.check_neverHalts c550M c550S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c550t_closed)⟩
noncomputable def c551M : Machine 4 := unpackMachine4 8258344957
noncomputable def c551t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303cc32f00c0c100c000c000403d
noncomputable def c551S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c551t⟩
theorem c551t_closed : every (GhostNGram.checkLocal c551M c551S 1) c551t.values = true := by
  decide +kernel
noncomputable def c551 : VerifiedNonhalting4 := ⟨c551M,
  GhostNGram.check_neverHalts c551M c551S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c551t_closed)⟩
noncomputable def c552M : Machine 4 := unpackMachine4 8258344977
noncomputable def c552t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303cc03f00c00f00f403200c000c0304c32
noncomputable def c552S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c552t⟩
theorem c552t_closed : every (GhostNGram.checkLocal c552M c552S 1) c552t.values = true := by
  decide +kernel
noncomputable def c552 : VerifiedNonhalting4 := ⟨c552M,
  GhostNGram.check_neverHalts c552M c552S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c552t_closed)⟩
noncomputable def c553M : Machine 4 := unpackMachine4 8258344997
noncomputable def c553t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303c003f00c03d00c000c0304c32
noncomputable def c553S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c553t⟩
theorem c553t_closed : every (GhostNGram.checkLocal c553M c553S 1) c553t.values = true := by
  decide +kernel
noncomputable def c553 : VerifiedNonhalting4 := ⟨c553M,
  GhostNGram.check_neverHalts c553M c553S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c553t_closed)⟩
noncomputable def c554M : Machine 4 := unpackMachine4 8258345057
noncomputable def c554t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf00cc0fc30403d30cb001300703c00c003c00040c1
noncomputable def c554S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c554t⟩
theorem c554t_closed : every (GhostNGram.checkLocal c554M c554S 1) c554t.values = true := by
  decide +kernel
noncomputable def c554 : VerifiedNonhalting4 := ⟨c554M,
  GhostNGram.check_neverHalts c554M c554S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c554t_closed)⟩
noncomputable def c555M : Machine 4 := unpackMachine4 8258345077
noncomputable def c555t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc0f30cbc03030403000f003d
noncomputable def c555S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c555t⟩
theorem c555t_closed : every (GhostNGram.checkLocal c555M c555S 1) c555t.values = true := by
  decide +kernel
noncomputable def c555 : VerifiedNonhalting4 := ⟨c555M,
  GhostNGram.check_neverHalts c555M c555S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c555t_closed)⟩
noncomputable def c556M : Machine 4 := unpackMachine4 8258345097
noncomputable def c556t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0f300fc03003c03d00c003c0304c32
noncomputable def c556S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c556t⟩
theorem c556t_closed : every (GhostNGram.checkLocal c556M c556S 1) c556t.values = true := by
  decide +kernel
noncomputable def c556 : VerifiedNonhalting4 := ⟨c556M,
  GhostNGram.check_neverHalts c556M c556S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c556t_closed)⟩
noncomputable def c557M : Machine 4 := unpackMachine4 8258345157
noncomputable def c557t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc0f30cbc03030403000f003d
noncomputable def c557S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c557t⟩
theorem c557t_closed : every (GhostNGram.checkLocal c557M c557S 1) c557t.values = true := by
  decide +kernel
noncomputable def c557 : VerifiedNonhalting4 := ⟨c557M,
  GhostNGram.check_neverHalts c557M c557S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c557t_closed)⟩
noncomputable def c558M : Machine 4 := unpackMachine4 8258345177
noncomputable def c558t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303c0f2f00c03d00c003c0304c32
noncomputable def c558S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c558t⟩
theorem c558t_closed : every (GhostNGram.checkLocal c558M c558S 1) c558t.values = true := by
  decide +kernel
noncomputable def c558 : VerifiedNonhalting4 := ⟨c558M,
  GhostNGram.check_neverHalts c558M c558S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c558t_closed)⟩
noncomputable def c559M : Machine 4 := unpackMachine4 8258345197
noncomputable def c559tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c833d30c8f3230f00c100c033000f003d
noncomputable def c559tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33fc0f3c3ff0f030fcc3f00c303fc0cc0f
noncomputable def c559t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3) c559tl c559tr
noncomputable def c559S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c559t⟩
theorem c559tl_closed : every (GhostNGram.checkLocal c559M c559S 1) c559tl.values = true := by
  decide +kernel
theorem c559tr_closed : every (GhostNGram.checkLocal c559M c559S 1) c559tr.values = true := by
  decide +kernel
theorem c559t_closed : every (GhostNGram.checkLocal c559M c559S 1) c559t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3) c559tl c559tr (by decide +kernel) c559tl_closed c559tr_closed
noncomputable def c559 : VerifiedNonhalting4 := ⟨c559M,
  GhostNGram.check_neverHalts c559M c559S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c559t_closed)⟩
noncomputable def c560M : Machine 4 := unpackMachine4 10837544817
noncomputable def c560t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc0f003bc0300f40300304c32
noncomputable def c560S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c560t⟩
theorem c560t_closed : every (GhostNGram.checkLocal c560M c560S 1) c560t.values = true := by
  decide +kernel
noncomputable def c560 : VerifiedNonhalting4 := ⟨c560M,
  GhostNGram.check_neverHalts c560M c560S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c560t_closed)⟩
noncomputable def c561M : Machine 4 := unpackMachine4 21058344837
noncomputable def c561t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fcc32f00c0c100c000c033003d
noncomputable def c561S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c561t⟩
theorem c561t_closed : every (GhostNGram.checkLocal c561M c561S 1) c561t.values = true := by
  decide +kernel
noncomputable def c561 : VerifiedNonhalting4 := ⟨c561M,
  GhostNGram.check_neverHalts c561M c561S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c561t_closed)⟩
noncomputable def c562M : Machine 4 := unpackMachine4 21058344857
noncomputable def c562t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc3f30cbc030304030033003d
noncomputable def c562S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c562t⟩
theorem c562t_closed : every (GhostNGram.checkLocal c562M c562S 1) c562t.values = true := by
  decide +kernel
noncomputable def c562 : VerifiedNonhalting4 := ⟨c562M,
  GhostNGram.check_neverHalts c562M c562S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c562t_closed)⟩
noncomputable def c563M : Machine 4 := unpackMachine4 21058344937
noncomputable def c563tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc32030403d0cf40cc00c03300c30ccc
noncomputable def c563tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcffc3f3cffcc333cbc03fc0cc3f
noncomputable def c563t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c563tl c563tr
noncomputable def c563S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c563t⟩
theorem c563tl_closed : every (GhostNGram.checkLocal c563M c563S 1) c563tl.values = true := by
  decide +kernel
theorem c563tr_closed : every (GhostNGram.checkLocal c563M c563S 1) c563tr.values = true := by
  decide +kernel
theorem c563t_closed : every (GhostNGram.checkLocal c563M c563S 1) c563t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c563tl c563tr (by decide +kernel) c563tl_closed c563tr_closed
noncomputable def c563 : VerifiedNonhalting4 := ⟨c563M,
  GhostNGram.check_neverHalts c563M c563S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c563t_closed)⟩
noncomputable def c564M : Machine 4 := unpackMachine4 21058344957
noncomputable def c564t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fcc32f00c0c100c00cc0c0403d
noncomputable def c564S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c564t⟩
theorem c564t_closed : every (GhostNGram.checkLocal c564M c564S 1) c564t.values = true := by
  decide +kernel
noncomputable def c564 : VerifiedNonhalting4 := ⟨c564M,
  GhostNGram.check_neverHalts c564M c564S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c564t_closed)⟩
noncomputable def c565M : Machine 4 := unpackMachine4 21058344997
noncomputable def c565tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc30320f0c8333200304003d000c000cc033300c3d
noncomputable def c565tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x333f3f30c303f0f0fcf3030300cfc0300c0cf0c3
noncomputable def c565t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61443) c565tl c565tr
noncomputable def c565S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 2 3 2 0xc0), c565t⟩
theorem c565tl_closed : every (GhostNGram.checkLocal c565M c565S 2) c565tl.values = true := by
  decide +kernel
theorem c565tr_closed : every (GhostNGram.checkLocal c565M c565S 2) c565tr.values = true := by
  decide +kernel
theorem c565t_closed : every (GhostNGram.checkLocal c565M c565S 2) c565t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61443) c565tl c565tr (by decide +kernel) c565tl_closed c565tr_closed
noncomputable def c565 : VerifiedNonhalting4 := ⟨c565M,
  GhostNGram.check_neverHalts c565M c565S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c565t_closed)⟩
noncomputable def c566M : Machine 4 := unpackMachine4 21058345057
noncomputable def c566t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3ff0ffc32f0f4c32f00c0c100f4cfc00c00fcf3f0c3d
noncomputable def c566S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c566t⟩
theorem c566t_closed : every (GhostNGram.checkLocal c566M c566S 1) c566t.values = true := by
  decide +kernel
noncomputable def c566 : VerifiedNonhalting4 := ⟨c566M,
  GhostNGram.check_neverHalts c566M c566S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c566t_closed)⟩
noncomputable def c567M : Machine 4 := unpackMachine4 21058345097
noncomputable def c567t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc3f30cbc03030403003f003d
noncomputable def c567S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c567t⟩
theorem c567t_closed : every (GhostNGram.checkLocal c567M c567S 1) c567t.values = true := by
  decide +kernel
noncomputable def c567 : VerifiedNonhalting4 := ⟨c567M,
  GhostNGram.check_neverHalts c567M c567S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c567t_closed)⟩
noncomputable def c568M : Machine 4 := unpackMachine4 21058345177
noncomputable def c568t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcff3ffc3f2f00cc3f030403d00c00fc0ff0c32
noncomputable def c568S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c568t⟩
theorem c568t_closed : every (GhostNGram.checkLocal c568M c568S 1) c568t.values = true := by
  decide +kernel
noncomputable def c568 : VerifiedNonhalting4 := ⟨c568M,
  GhostNGram.check_neverHalts c568M c568S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c568t_closed)⟩
noncomputable def c569M : Machine 4 := unpackMachine4 21058345197
noncomputable def c569tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc30320f0c83f3200304003d000c000fc033f00c3d
noncomputable def c569tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f3f3cf0c303f0f0fcff030300cfc0303c0c03c3
noncomputable def c569t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61443) c569tl c569tr
noncomputable def c569S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30fcc00), (unpackWindows 2 3 2 0xc0), c569t⟩
theorem c569tl_closed : every (GhostNGram.checkLocal c569M c569S 2) c569tl.values = true := by
  decide +kernel
theorem c569tr_closed : every (GhostNGram.checkLocal c569M c569S 2) c569tr.values = true := by
  decide +kernel
theorem c569t_closed : every (GhostNGram.checkLocal c569M c569S 2) c569t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61443) c569tl c569tr (by decide +kernel) c569tl_closed c569tr_closed
noncomputable def c569 : VerifiedNonhalting4 := ⟨c569M,
  GhostNGram.check_neverHalts c569M c569S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c569t_closed)⟩
noncomputable def c570M : Machine 4 := unpackMachine4 725545137
noncomputable def c570tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3fcf0003c3f0f0033c3f330000c3f030ff0c3ff30
noncomputable def c570tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33c030f0fc3cff0f0f03c03fc3fff0000f3f03c
noncomputable def c570tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259056) c570tlll c570tllr
noncomputable def c570tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfcfc3c3f3f0fc0f3f3ff3cfccf00f3c3fcf030fc
noncomputable def c570tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc10fff0fffcffff3f3fc00ff033fc3cff00ffc
noncomputable def c570tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261372) c570tlrl c570tlrr
noncomputable def c570tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62268) c570tll c570tlr
noncomputable def c570trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf3fd033f4fcfd00ff400fd03f04003d030f4f0fd
noncomputable def c570trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3fc0e0c03bf00e0f03833323fff430320f0c83f32
noncomputable def c570trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4093) c570trll c570trlr
noncomputable def c570trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f3ce0f33bfcce0cf3830cefcc383f0effc3bf0ce
noncomputable def c570trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfff33c3ccfcf33cfccf333fff38f0333f0ccff33
noncomputable def c570trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16334) c570trrl c570trrr
noncomputable def c570tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13070) c570trl c570trr
noncomputable def c570t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 961) c570tl c570tr
noncomputable def c570S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c570t⟩
theorem c570tlll_closed : every (GhostNGram.checkLocal c570M c570S 2) c570tlll.values = true := by
  decide +kernel
theorem c570tllr_closed : every (GhostNGram.checkLocal c570M c570S 2) c570tllr.values = true := by
  decide +kernel
theorem c570tll_closed : every (GhostNGram.checkLocal c570M c570S 2) c570tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259056) c570tlll c570tllr (by decide +kernel) c570tlll_closed c570tllr_closed
theorem c570tlrl_closed : every (GhostNGram.checkLocal c570M c570S 2) c570tlrl.values = true := by
  decide +kernel
theorem c570tlrr_closed : every (GhostNGram.checkLocal c570M c570S 2) c570tlrr.values = true := by
  decide +kernel
theorem c570tlr_closed : every (GhostNGram.checkLocal c570M c570S 2) c570tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261372) c570tlrl c570tlrr (by decide +kernel) c570tlrl_closed c570tlrr_closed
theorem c570tl_closed : every (GhostNGram.checkLocal c570M c570S 2) c570tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62268) c570tll c570tlr (by decide +kernel) c570tll_closed c570tlr_closed
theorem c570trll_closed : every (GhostNGram.checkLocal c570M c570S 2) c570trll.values = true := by
  decide +kernel
theorem c570trlr_closed : every (GhostNGram.checkLocal c570M c570S 2) c570trlr.values = true := by
  decide +kernel
theorem c570trl_closed : every (GhostNGram.checkLocal c570M c570S 2) c570trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4093) c570trll c570trlr (by decide +kernel) c570trll_closed c570trlr_closed
theorem c570trrl_closed : every (GhostNGram.checkLocal c570M c570S 2) c570trrl.values = true := by
  decide +kernel
theorem c570trrr_closed : every (GhostNGram.checkLocal c570M c570S 2) c570trrr.values = true := by
  decide +kernel
theorem c570trr_closed : every (GhostNGram.checkLocal c570M c570S 2) c570trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16334) c570trrl c570trrr (by decide +kernel) c570trrl_closed c570trrr_closed
theorem c570tr_closed : every (GhostNGram.checkLocal c570M c570S 2) c570tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13070) c570trl c570trr (by decide +kernel) c570trl_closed c570trr_closed
theorem c570t_closed : every (GhostNGram.checkLocal c570M c570S 2) c570t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 961) c570tl c570tr (by decide +kernel) c570tl_closed c570tr_closed
noncomputable def c570 : VerifiedNonhalting4 := ⟨c570M,
  GhostNGram.check_neverHalts c570M c570S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c570t_closed)⟩
noncomputable def c571M : Machine 4 := unpackMachine4 757544877
noncomputable def c571tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcc0fc0ff0ffc0cf000c3c3003c3cf0
noncomputable def c571tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f43c100f7fccf3303cc3f300c1
noncomputable def c571tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3276) c571tll c571tlr
noncomputable def c571trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3e00fb03e30fbffdf3f43fd3ff4c32
noncomputable def c571trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0ccffefff83fec3f8cfef3fb3fe
noncomputable def c571tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c571trl c571trr
noncomputable def c571t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c571tl c571tr
noncomputable def c571S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c571t⟩
theorem c571tll_closed : every (GhostNGram.checkLocal c571M c571S 1) c571tll.values = true := by
  decide +kernel
theorem c571tlr_closed : every (GhostNGram.checkLocal c571M c571S 1) c571tlr.values = true := by
  decide +kernel
theorem c571tl_closed : every (GhostNGram.checkLocal c571M c571S 1) c571tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3276) c571tll c571tlr (by decide +kernel) c571tll_closed c571tlr_closed
theorem c571trl_closed : every (GhostNGram.checkLocal c571M c571S 1) c571trl.values = true := by
  decide +kernel
theorem c571trr_closed : every (GhostNGram.checkLocal c571M c571S 1) c571trr.values = true := by
  decide +kernel
theorem c571tr_closed : every (GhostNGram.checkLocal c571M c571S 1) c571tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c571trl c571trr (by decide +kernel) c571trl_closed c571trr_closed
theorem c571t_closed : every (GhostNGram.checkLocal c571M c571S 1) c571t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c571tl c571tr (by decide +kernel) c571tl_closed c571tr_closed
noncomputable def c571 : VerifiedNonhalting4 := ⟨c571M,
  GhostNGram.check_neverHalts c571M c571S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c571t_closed)⟩
noncomputable def c572M : Machine 4 := unpackMachine4 757544937
noncomputable def c572tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xfc0300c0c0c033fff000030f00cff3c3ff30fc3c3fc30000c3f030fccc3f3f0
noncomputable def c572tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3cf33f3cc3f330f0ccfc333fccc3fc33f30c0fc30330c3f033fc0c3cc33ff0c
noncomputable def c572tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15372) c572tll c572tlr
noncomputable def c572trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xfc0fbfc3e0ccc830320f0c83f323cff4f0fd3f3f4003dfff3000c1030f4fffd
noncomputable def c572trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf3f33ffccf0f33ccccff333f3cffffe3c0cffcfeffcfbf0fefcff8fc33
noncomputable def c572tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258878) c572trl c572trr
noncomputable def c572t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65484) c572tl c572tr
noncomputable def c572S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c572t⟩
theorem c572tll_closed : every (GhostNGram.checkLocal c572M c572S 2) c572tll.values = true := by
  decide +kernel
theorem c572tlr_closed : every (GhostNGram.checkLocal c572M c572S 2) c572tlr.values = true := by
  decide +kernel
theorem c572tl_closed : every (GhostNGram.checkLocal c572M c572S 2) c572tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15372) c572tll c572tlr (by decide +kernel) c572tll_closed c572tlr_closed
theorem c572trl_closed : every (GhostNGram.checkLocal c572M c572S 2) c572trl.values = true := by
  decide +kernel
theorem c572trr_closed : every (GhostNGram.checkLocal c572M c572S 2) c572trr.values = true := by
  decide +kernel
theorem c572tr_closed : every (GhostNGram.checkLocal c572M c572S 2) c572tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258878) c572trl c572trr (by decide +kernel) c572trl_closed c572trr_closed
theorem c572t_closed : every (GhostNGram.checkLocal c572M c572S 2) c572t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65484) c572tl c572tr (by decide +kernel) c572tl_closed c572tr_closed
noncomputable def c572 : VerifiedNonhalting4 := ⟨c572M,
  GhostNGram.check_neverHalts c572M c572S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c572t_closed)⟩
noncomputable def c573M : Machine 4 := unpackMachine4 757544977
noncomputable def c573tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f3f0fc3c00cf0ff3c3f330000c3f030ff0c3ff30
noncomputable def c573tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xffc33f30c3fc33fc0c3c033f00c3f030f30c
noncomputable def c573tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 262128) c573tlll c573tllr
noncomputable def c573tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3cf30fcccff3300ccc0c330f0ccfc3303ccc
noncomputable def c573tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c3f40c3d003f403c13ff33ffcc00304003d
noncomputable def c573tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259020) c573tlrl c573tlrr
noncomputable def c573tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 204) c573tll c573tlr
noncomputable def c573trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfcc803320ccc830323f3f4f3fd3fff43c32
noncomputable def c573trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3ccf8033e0ccf8fc3e3c0fbf03e0f0fbfc3e
noncomputable def c573trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12350) c573trll c573trlr
noncomputable def c573trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c0cff3feffffbf0fe0fcf8ff3effcfbfcfe
noncomputable def c573trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3ffccfcf33cfccf0f33ccccff330c3cc3cf3
noncomputable def c573trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64563) c573trrl c573trrr
noncomputable def c573tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258878) c573trl c573trr
noncomputable def c573t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3325) c573tl c573tr
noncomputable def c573S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c573t⟩
theorem c573tlll_closed : every (GhostNGram.checkLocal c573M c573S 2) c573tlll.values = true := by
  decide +kernel
theorem c573tllr_closed : every (GhostNGram.checkLocal c573M c573S 2) c573tllr.values = true := by
  decide +kernel
theorem c573tll_closed : every (GhostNGram.checkLocal c573M c573S 2) c573tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 262128) c573tlll c573tllr (by decide +kernel) c573tlll_closed c573tllr_closed
theorem c573tlrl_closed : every (GhostNGram.checkLocal c573M c573S 2) c573tlrl.values = true := by
  decide +kernel
theorem c573tlrr_closed : every (GhostNGram.checkLocal c573M c573S 2) c573tlrr.values = true := by
  decide +kernel
theorem c573tlr_closed : every (GhostNGram.checkLocal c573M c573S 2) c573tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259020) c573tlrl c573tlrr (by decide +kernel) c573tlrl_closed c573tlrr_closed
theorem c573tl_closed : every (GhostNGram.checkLocal c573M c573S 2) c573tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 204) c573tll c573tlr (by decide +kernel) c573tll_closed c573tlr_closed
theorem c573trll_closed : every (GhostNGram.checkLocal c573M c573S 2) c573trll.values = true := by
  decide +kernel
theorem c573trlr_closed : every (GhostNGram.checkLocal c573M c573S 2) c573trlr.values = true := by
  decide +kernel
theorem c573trl_closed : every (GhostNGram.checkLocal c573M c573S 2) c573trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12350) c573trll c573trlr (by decide +kernel) c573trll_closed c573trlr_closed
theorem c573trrl_closed : every (GhostNGram.checkLocal c573M c573S 2) c573trrl.values = true := by
  decide +kernel
theorem c573trrr_closed : every (GhostNGram.checkLocal c573M c573S 2) c573trrr.values = true := by
  decide +kernel
theorem c573trr_closed : every (GhostNGram.checkLocal c573M c573S 2) c573trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64563) c573trrl c573trrr (by decide +kernel) c573trrl_closed c573trrr_closed
theorem c573tr_closed : every (GhostNGram.checkLocal c573M c573S 2) c573tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258878) c573trl c573trr (by decide +kernel) c573trl_closed c573trr_closed
theorem c573t_closed : every (GhostNGram.checkLocal c573M c573S 2) c573t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3325) c573tl c573tr (by decide +kernel) c573tl_closed c573tr_closed
noncomputable def c573 : VerifiedNonhalting4 := ⟨c573M,
  GhostNGram.check_neverHalts c573M c573S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c573t_closed)⟩
noncomputable def c574M : Machine 4 := unpackMachine4 757545137
noncomputable def c574tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc10f043fc3ff3ffc03f0cfc00c3c300fc3cfc
noncomputable def c574tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0cfc3e33f8ffe0ff4c3203f4cfdf3f4c3e
noncomputable def c574t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c574tl c574tr
noncomputable def c574S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c574t⟩
theorem c574tl_closed : every (GhostNGram.checkLocal c574M c574S 1) c574tl.values = true := by
  decide +kernel
theorem c574tr_closed : every (GhostNGram.checkLocal c574M c574S 1) c574tr.values = true := by
  decide +kernel
theorem c574t_closed : every (GhostNGram.checkLocal c574M c574S 1) c574t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c574tl c574tr (by decide +kernel) c574tl_closed c574tr_closed
noncomputable def c574 : VerifiedNonhalting4 := ⟨c574M,
  GhostNGram.check_neverHalts c574M c574S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c574t_closed)⟩
noncomputable def c575M : Machine 4 := unpackMachine4 757545157
noncomputable def c575tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf40fdfff00c10f07cfc0ff00fc00c3c3033f0ffc
noncomputable def c575tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfffbc3333fbcfe3ff8c3230f8ffdf3f43fdfff7c3e
noncomputable def c575t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c575tl c575tr
noncomputable def c575S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c575t⟩
theorem c575tl_closed : every (GhostNGram.checkLocal c575M c575S 1) c575tl.values = true := by
  decide +kernel
theorem c575tr_closed : every (GhostNGram.checkLocal c575M c575S 1) c575tr.values = true := by
  decide +kernel
theorem c575t_closed : every (GhostNGram.checkLocal c575M c575S 1) c575t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c575tl c575tr (by decide +kernel) c575tl_closed c575tr_closed
noncomputable def c575 : VerifiedNonhalting4 := ⟨c575M,
  GhostNGram.check_neverHalts c575M c575S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c575t_closed)⟩
noncomputable def c576M : Machine 4 := unpackMachine4 3323944817
noncomputable def c576tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff2cfc8ff230cbcfdcff43f2c3f403dc0f40c100c3c30c304cfd
noncomputable def c576tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f3ffcf333fffef0cfccfcffbcfe0ffb0fef0f80fe33f8ffe
noncomputable def c576t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c576tl c576tr
noncomputable def c576S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c576t⟩
theorem c576tl_closed : every (GhostNGram.checkLocal c576M c576S 1) c576tl.values = true := by
  decide +kernel
theorem c576tr_closed : every (GhostNGram.checkLocal c576M c576S 1) c576tr.values = true := by
  decide +kernel
theorem c576t_closed : every (GhostNGram.checkLocal c576M c576S 1) c576t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c576tl c576tr (by decide +kernel) c576tl_closed c576tr_closed
noncomputable def c576 : VerifiedNonhalting4 := ⟨c576M,
  GhostNGram.check_neverHalts c576M c576S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c576t_closed)⟩
noncomputable def c577M : Machine 4 := unpackMachine4 4603944817
noncomputable def c577tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff2cfc8ff2f3c8c3233c83f2f3f403d33f40c100c3c30c307032
noncomputable def c577tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fcff33cfcff03cc33f0ccccf3ff83fecff8cfef0fb0fef3fbffe
noncomputable def c577t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12350) c577tl c577tr
noncomputable def c577S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c577t⟩
theorem c577tl_closed : every (GhostNGram.checkLocal c577M c577S 1) c577tl.values = true := by
  decide +kernel
theorem c577tr_closed : every (GhostNGram.checkLocal c577M c577S 1) c577tr.values = true := by
  decide +kernel
theorem c577t_closed : every (GhostNGram.checkLocal c577M c577S 1) c577t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12350) c577tl c577tr (by decide +kernel) c577tl_closed c577tr_closed
noncomputable def c577 : VerifiedNonhalting4 := ⟨c577M,
  GhostNGram.check_neverHalts c577M c577S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c577t_closed)⟩
noncomputable def c578M : Machine 4 := unpackMachine4 5883944817
noncomputable def c578tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfd00f40fdc3f40c100c0c30f0c30c1
noncomputable def c578tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f8c3ef0f8ff230c83f2cfcbff2
noncomputable def c578tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c578tll c578tlr
noncomputable def c578trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xffff8033f0cf3fe33fbcfe0ff8ffe
noncomputable def c578trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3f3cf3f3fccf033f0cf333c3cf
noncomputable def c578tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12303) c578trl c578trr
noncomputable def c578t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12542) c578tl c578tr
noncomputable def c578S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c578t⟩
theorem c578tll_closed : every (GhostNGram.checkLocal c578M c578S 1) c578tll.values = true := by
  decide +kernel
theorem c578tlr_closed : every (GhostNGram.checkLocal c578M c578S 1) c578tlr.values = true := by
  decide +kernel
theorem c578tl_closed : every (GhostNGram.checkLocal c578M c578S 1) c578tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c578tll c578tlr (by decide +kernel) c578tll_closed c578tlr_closed
theorem c578trl_closed : every (GhostNGram.checkLocal c578M c578S 1) c578trl.values = true := by
  decide +kernel
theorem c578trr_closed : every (GhostNGram.checkLocal c578M c578S 1) c578trr.values = true := by
  decide +kernel
theorem c578tr_closed : every (GhostNGram.checkLocal c578M c578S 1) c578tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12303) c578trl c578trr (by decide +kernel) c578trl_closed c578trr_closed
theorem c578t_closed : every (GhostNGram.checkLocal c578M c578S 1) c578t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12542) c578tl c578tr (by decide +kernel) c578tl_closed c578tr_closed
noncomputable def c578 : VerifiedNonhalting4 := ⟨c578M,
  GhostNGram.check_neverHalts c578M c578S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c578t_closed)⟩
noncomputable def c579M : Machine 4 := unpackMachine4 9723944817
noncomputable def c579tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cf2f0c8cf2f3f7f3d33f4c320cf4c3df0f40c100c3c3000f4f3d
noncomputable def c579tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f3ffcf333fc33f03fccf3ffbcfe0ffbc3e3fcbff233fbffe
noncomputable def c579t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c579tl c579tr
noncomputable def c579S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c579t⟩
theorem c579tl_closed : every (GhostNGram.checkLocal c579M c579S 1) c579tl.values = true := by
  decide +kernel
theorem c579tr_closed : every (GhostNGram.checkLocal c579M c579S 1) c579tr.values = true := by
  decide +kernel
theorem c579t_closed : every (GhostNGram.checkLocal c579M c579S 1) c579t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c579tl c579tr (by decide +kernel) c579tl_closed c579tr_closed
noncomputable def c579 : VerifiedNonhalting4 := ⟨c579M,
  GhostNGram.check_neverHalts c579M c579S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c579t_closed)⟩
noncomputable def c580M : Machine 4 := unpackMachine4 16123944817
noncomputable def c580tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0cbcfdfff4c3200f7c3d00c3c300304cfd
noncomputable def c580tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xffffffbc3333fc3fef0f8cfef3f8ffe
noncomputable def c580t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c580tl c580tr
noncomputable def c580S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c580t⟩
theorem c580tl_closed : every (GhostNGram.checkLocal c580M c580S 1) c580tl.values = true := by
  decide +kernel
theorem c580tr_closed : every (GhostNGram.checkLocal c580M c580S 1) c580tr.values = true := by
  decide +kernel
theorem c580t_closed : every (GhostNGram.checkLocal c580M c580S 1) c580t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c580tl c580tr (by decide +kernel) c580tl_closed c580tr_closed
noncomputable def c580 : VerifiedNonhalting4 := ⟨c580M,
  GhostNGram.check_neverHalts c580M c580S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c580t_closed)⟩
noncomputable def c581M : Machine 4 := unpackMachine4 17403944817
noncomputable def c581tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcbcfd30c803d00c3c300304cfd
noncomputable def c581tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fffc3333fcffe33fbcfe0ffbffe
noncomputable def c581t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c581tl c581tr
noncomputable def c581S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c581t⟩
theorem c581tl_closed : every (GhostNGram.checkLocal c581M c581S 1) c581tl.values = true := by
  decide +kernel
theorem c581tr_closed : every (GhostNGram.checkLocal c581M c581S 1) c581tr.values = true := by
  decide +kernel
theorem c581t_closed : every (GhostNGram.checkLocal c581M c581S 1) c581t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c581tl c581tr (by decide +kernel) c581tl_closed c581tr_closed
noncomputable def c581 : VerifiedNonhalting4 := ⟨c581M,
  GhostNGram.check_neverHalts c581M c581S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c581t_closed)⟩
noncomputable def c582M : Machine 4 := unpackMachine4 18683944817
noncomputable def c582tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f8c320fcbc3e00f4cfd00c3c300307cfd
noncomputable def c582tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff33ffcff3fffc330ff8ffefffbc3f
noncomputable def c582t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15614) c582tl c582tr
noncomputable def c582S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c582t⟩
theorem c582tl_closed : every (GhostNGram.checkLocal c582M c582S 1) c582tl.values = true := by
  decide +kernel
theorem c582tr_closed : every (GhostNGram.checkLocal c582M c582S 1) c582tr.values = true := by
  decide +kernel
theorem c582t_closed : every (GhostNGram.checkLocal c582M c582S 1) c582t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15614) c582tl c582tr (by decide +kernel) c582tl_closed c582tr_closed
noncomputable def c582 : VerifiedNonhalting4 := ⟨c582M,
  GhostNGram.check_neverHalts c582M c582S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c582t_closed)⟩
noncomputable def c583M : Machine 4 := unpackMachine4 9727144817
noncomputable def c583tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f433d3cf7f3d00f4c3d00c3c300307c3d
noncomputable def c583tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccff0cfc0f333fcf230cbc3233cbc3e
noncomputable def c583t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c583tl c583tr
noncomputable def c583S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c583t⟩
theorem c583tl_closed : every (GhostNGram.checkLocal c583M c583S 1) c583tl.values = true := by
  decide +kernel
theorem c583tr_closed : every (GhostNGram.checkLocal c583M c583S 1) c583tr.values = true := by
  decide +kernel
theorem c583t_closed : every (GhostNGram.checkLocal c583M c583S 1) c583t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c583tl c583tr (by decide +kernel) c583tl_closed c583tr_closed
noncomputable def c583 : VerifiedNonhalting4 := ⟨c583M,
  GhostNGram.check_neverHalts c583M c583S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c583t_closed)⟩
noncomputable def c584M : Machine 4 := unpackMachine4 22527144817
noncomputable def c584tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfff4c32f3f43fd3ff403d03f40c100c3c300f04cfd
noncomputable def c584tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ffffff33ffcff0fffffef0cfcfef0f8cfe3ff80ff
noncomputable def c584t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c584tl c584tr
noncomputable def c584S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c584t⟩
theorem c584tl_closed : every (GhostNGram.checkLocal c584M c584S 1) c584tl.values = true := by
  decide +kernel
theorem c584tr_closed : every (GhostNGram.checkLocal c584M c584S 1) c584tr.values = true := by
  decide +kernel
theorem c584t_closed : every (GhostNGram.checkLocal c584M c584S 1) c584t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c584tl c584tr (by decide +kernel) c584tl_closed c584tr_closed
noncomputable def c584 : VerifiedNonhalting4 := ⟨c584M,
  GhostNGram.check_neverHalts c584M c584S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c584t_closed)⟩
noncomputable def c585M : Machine 4 := unpackMachine4 1077544877
noncomputable def c585tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf43cc03043c10fc00cc00c00f033c0ccc
noncomputable def c585tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0cccfe0ff8ffec0f8c3e0ff4c3200f80fe
noncomputable def c585t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c585tl c585tr
noncomputable def c585S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c585t⟩
theorem c585tl_closed : every (GhostNGram.checkLocal c585M c585S 1) c585tl.values = true := by
  decide +kernel
theorem c585tr_closed : every (GhostNGram.checkLocal c585M c585S 1) c585tr.values = true := by
  decide +kernel
theorem c585t_closed : every (GhostNGram.checkLocal c585M c585S 1) c585t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c585tl c585tr (by decide +kernel) c585tl_closed c585tr_closed
noncomputable def c585 : VerifiedNonhalting4 := ⟨c585M,
  GhostNGram.check_neverHalts c585M c585S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c585t_closed)⟩
noncomputable def c586M : Machine 4 := unpackMachine4 1026344937
noncomputable def c586tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3d030f433cc0ff3000c103c3030cc000c00c3000c303ccc
noncomputable def c586tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf3f33ffccff333c3ccfcf33c0ccfc330f0c833320fcc8f333
noncomputable def c586t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12338) c586tl c586tr
noncomputable def c586S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c586t⟩
theorem c586tl_closed : every (GhostNGram.checkLocal c586M c586S 2) c586tl.values = true := by
  decide +kernel
theorem c586tr_closed : every (GhostNGram.checkLocal c586M c586S 2) c586tr.values = true := by
  decide +kernel
theorem c586t_closed : every (GhostNGram.checkLocal c586M c586S 2) c586t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12338) c586tl c586tr (by decide +kernel) c586tl_closed c586tr_closed
noncomputable def c586 : VerifiedNonhalting4 := ⟨c586M,
  GhostNGram.check_neverHalts c586M c586S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c586t_closed)⟩
noncomputable def c587M : Machine 4 := unpackMachine4 2306344957
noncomputable def c587tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3dc304cc1f307ccc00c303033300c1
noncomputable def c587tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0f33cbcf2f0cff3d0cf733d3cf4c32
noncomputable def c587t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12349) c587tl c587tr
noncomputable def c587S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c587t⟩
theorem c587tl_closed : every (GhostNGram.checkLocal c587M c587S 1) c587tl.values = true := by
  decide +kernel
theorem c587tr_closed : every (GhostNGram.checkLocal c587M c587S 1) c587tr.values = true := by
  decide +kernel
theorem c587t_closed : every (GhostNGram.checkLocal c587M c587S 1) c587t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12349) c587tl c587tr (by decide +kernel) c587tl_closed c587tr_closed
noncomputable def c587 : VerifiedNonhalting4 := ⟨c587M,
  GhostNGram.check_neverHalts c587M c587S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c587t_closed)⟩
noncomputable def c588M : Machine 4 := unpackMachine4 3586344957
noncomputable def c588tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf40c1c30400100c0cccf333001
noncomputable def c588tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03fcf2f0ccc32ccf4f3dfcf4cf2
noncomputable def c588t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c588tl c588tr
noncomputable def c588S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c588t⟩
theorem c588tl_closed : every (GhostNGram.checkLocal c588M c588S 1) c588tl.values = true := by
  decide +kernel
theorem c588tr_closed : every (GhostNGram.checkLocal c588M c588S 1) c588tr.values = true := by
  decide +kernel
theorem c588t_closed : every (GhostNGram.checkLocal c588M c588S 1) c588t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c588tl c588tr (by decide +kernel) c588tl_closed c588tr_closed
noncomputable def c588 : VerifiedNonhalting4 := ⟨c588M,
  GhostNGram.check_neverHalts c588M c588S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c588t_closed)⟩
noncomputable def c589M : Machine 4 := unpackMachine4 4866344957
noncomputable def c589tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc1c3073013c07f013333ccc00c00ccc330301
noncomputable def c589tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c33f03ccf2f3c8c33fcf70320cf733d3cf4c32
noncomputable def c589t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c589tl c589tr
noncomputable def c589S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c589t⟩
theorem c589tl_closed : every (GhostNGram.checkLocal c589M c589S 1) c589tl.values = true := by
  decide +kernel
theorem c589tr_closed : every (GhostNGram.checkLocal c589M c589S 1) c589tr.values = true := by
  decide +kernel
theorem c589t_closed : every (GhostNGram.checkLocal c589M c589S 1) c589t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c589tl c589tr (by decide +kernel) c589tl_closed c589tr_closed
noncomputable def c589 : VerifiedNonhalting4 := ⟨c589M,
  GhostNGram.check_neverHalts c589M c589S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c589t_closed)⟩
noncomputable def c590M : Machine 4 := unpackMachine4 8706344957
noncomputable def c590t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf03cc3233cbc33030403d00c0c0c333033d
noncomputable def c590S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c590t⟩
theorem c590t_closed : every (GhostNGram.checkLocal c590M c590S 1) c590t.values = true := by
  decide +kernel
noncomputable def c590 : VerifiedNonhalting4 := ⟨c590M,
  GhostNGram.check_neverHalts c590M c590S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c590t_closed)⟩
noncomputable def c591M : Machine 4 := unpackMachine4 9986344957
noncomputable def c591t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf03fcf2f0cfc32fcf4c3233c833d30f7c3d03040303333ccc00f4f3d
noncomputable def c591S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c591t⟩
theorem c591t_closed : every (GhostNGram.checkLocal c591M c591S 1) c591t.values = true := by
  decide +kernel
noncomputable def c591 : VerifiedNonhalting4 := ⟨c591M,
  GhostNGram.check_neverHalts c591M c591S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c591t_closed)⟩
noncomputable def c592M : Machine 4 := unpackMachine4 16386344957
noncomputable def c592tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3df0040c1c30400100c0cccf333001
noncomputable def c592tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0ffcf2f0ccc32ccf4f3dfcf4cf2
noncomputable def c592t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c592tl c592tr
noncomputable def c592S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c592t⟩
theorem c592tl_closed : every (GhostNGram.checkLocal c592M c592S 1) c592tl.values = true := by
  decide +kernel
theorem c592tr_closed : every (GhostNGram.checkLocal c592M c592S 1) c592tr.values = true := by
  decide +kernel
theorem c592t_closed : every (GhostNGram.checkLocal c592M c592S 1) c592t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c592tl c592tr (by decide +kernel) c592tl_closed c592tr_closed
noncomputable def c592 : VerifiedNonhalting4 := ⟨c592M,
  GhostNGram.check_neverHalts c592M c592S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c592t_closed)⟩
noncomputable def c593M : Machine 4 := unpackMachine4 17666344957
noncomputable def c593t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0cfc3f33c8c32f0cbcf23cf403d0cf7ccc00c0ccc0307f3d
noncomputable def c593S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c593t⟩
theorem c593t_closed : every (GhostNGram.checkLocal c593M c593S 1) c593t.values = true := by
  decide +kernel
noncomputable def c593 : VerifiedNonhalting4 := ⟨c593M,
  GhostNGram.check_neverHalts c593M c593S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c593t_closed)⟩
noncomputable def c594M : Machine 4 := unpackMachine4 18946344957
noncomputable def c594t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c33f0fccf2fcf4c32f3c803d0cf7ccc00c0ccc0304f3d
noncomputable def c594S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c594t⟩
theorem c594t_closed : every (GhostNGram.checkLocal c594M c594S 1) c594t.values = true := by
  decide +kernel
noncomputable def c594 : VerifiedNonhalting4 := ⟨c594M,
  GhostNGram.check_neverHalts c594M c594S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c594t_closed)⟩
noncomputable def c595M : Machine 4 := unpackMachine4 21506344957
noncomputable def c595t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3f30c8cf2f0cc03d00c0ccc030433d
noncomputable def c595S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c595t⟩
theorem c595t_closed : every (GhostNGram.checkLocal c595M c595S 1) c595t.values = true := by
  decide +kernel
noncomputable def c595 : VerifiedNonhalting4 := ⟨c595M,
  GhostNGram.check_neverHalts c595M c595S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c595t_closed)⟩
noncomputable def c596M : Machine 4 := unpackMachine4 1029544977
noncomputable def c596tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf070c13304ccc00c303003c00c1
noncomputable def c596tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cc30ecc38c3200f703d03f4c0e
noncomputable def c596t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13249) c596tl c596tr
noncomputable def c596S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c596t⟩
theorem c596tl_closed : every (GhostNGram.checkLocal c596M c596S 1) c596tl.values = true := by
  decide +kernel
theorem c596tr_closed : every (GhostNGram.checkLocal c596M c596S 1) c596tr.values = true := by
  decide +kernel
theorem c596t_closed : every (GhostNGram.checkLocal c596M c596S 1) c596t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13249) c596tl c596tr (by decide +kernel) c596tl_closed c596tr_closed
noncomputable def c596 : VerifiedNonhalting4 := ⟨c596M,
  GhostNGram.check_neverHalts c596M c596S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c596t_closed)⟩
noncomputable def c597M : Machine 4 := unpackMachine4 1032744977
noncomputable def c597t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3c3330c830e0304030333003d
noncomputable def c597S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c597t⟩
theorem c597t_closed : every (GhostNGram.checkLocal c597M c597S 1) c597t.values = true := by
  decide +kernel
noncomputable def c597 : VerifiedNonhalting4 := ⟨c597M,
  GhostNGram.check_neverHalts c597M c597S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c597t_closed)⟩
noncomputable def c598M : Machine 4 := unpackMachine4 1045544977
noncomputable def c598tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30320f0c800c1000f40c3d0f33033cc000c00c300c3303fcc
noncomputable def c598tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf3f33ffccff333c3ccfcf33c0ccfc330fcc8030e03c38f333
noncomputable def c598t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13106) c598tl c598tr
noncomputable def c598S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c598t⟩
theorem c598tl_closed : every (GhostNGram.checkLocal c598M c598S 2) c598tl.values = true := by
  decide +kernel
theorem c598tr_closed : every (GhostNGram.checkLocal c598M c598S 2) c598tr.values = true := by
  decide +kernel
theorem c598t_closed : every (GhostNGram.checkLocal c598M c598S 2) c598t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13106) c598tl c598tr (by decide +kernel) c598tl_closed c598tr_closed
noncomputable def c598 : VerifiedNonhalting4 := ⟨c598M,
  GhostNGram.check_neverHalts c598M c598S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c598t_closed)⟩
noncomputable def c599M : Machine 4 := unpackMachine4 1048744977
noncomputable def c599t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf033000f4303200c380301000c030cc0300400c1
noncomputable def c599S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 2 3 2 0xc0), c599t⟩
theorem c599t_closed : every (GhostNGram.checkLocal c599M c599S 2) c599t.values = true := by
  decide +kernel
noncomputable def c599 : VerifiedNonhalting4 := ⟨c599M,
  GhostNGram.check_neverHalts c599M c599S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c599t_closed)⟩
noncomputable def c600M : Machine 4 := unpackMachine4 1064744977
noncomputable def c600t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x333ef0cf03d30c833ec304cc100c0ccc030403d
noncomputable def c600S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c600t⟩
theorem c600t_closed : every (GhostNGram.checkLocal c600M c600S 1) c600t.values = true := by
  decide +kernel
noncomputable def c600 : VerifiedNonhalting4 := ⟨c600M,
  GhostNGram.check_neverHalts c600M c600S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c600t_closed)⟩
noncomputable def c601M : Machine 4 := unpackMachine4 1077544977
noncomputable def c601tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3d003f40fcc0030403c10c3300ccc000c00cf00033003cc
noncomputable def c601tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33f30ffccf0330c3cc3cf30c0f8033e0c0c8033203cc8333e
noncomputable def c601t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3325) c601tl c601tr
noncomputable def c601S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3300), (unpackWindows 2 3 2 0xc0), c601t⟩
theorem c601tl_closed : every (GhostNGram.checkLocal c601M c601S 2) c601tl.values = true := by
  decide +kernel
theorem c601tr_closed : every (GhostNGram.checkLocal c601M c601S 2) c601tr.values = true := by
  decide +kernel
theorem c601t_closed : every (GhostNGram.checkLocal c601M c601S 2) c601t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3325) c601tl c601tr (by decide +kernel) c601tl_closed c601tr_closed
noncomputable def c601 : VerifiedNonhalting4 := ⟨c601M,
  GhostNGram.check_neverHalts c601M c601S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c601t_closed)⟩
noncomputable def c602M : Machine 4 := unpackMachine4 3586344997
noncomputable def c602t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x30f30cbc330304030333003d
noncomputable def c602S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c602t⟩
theorem c602t_closed : every (GhostNGram.checkLocal c602M c602S 1) c602t.values = true := by
  decide +kernel
noncomputable def c602 : VerifiedNonhalting4 := ⟨c602M,
  GhostNGram.check_neverHalts c602M c602S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c602t_closed)⟩
noncomputable def c603M : Machine 4 := unpackMachine4 8706344997
noncomputable def c603tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3233c803d0cf4c323330fcc00c0c0c3c300c1
noncomputable def c603tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3c30ffc3fccfffcc00ff0cff33f3cfc0f
noncomputable def c603t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c603tl c603tr
noncomputable def c603S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c603t⟩
theorem c603tl_closed : every (GhostNGram.checkLocal c603M c603S 1) c603tl.values = true := by
  decide +kernel
theorem c603tr_closed : every (GhostNGram.checkLocal c603M c603S 1) c603tr.values = true := by
  decide +kernel
theorem c603t_closed : every (GhostNGram.checkLocal c603M c603S 1) c603t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c603tl c603tr (by decide +kernel) c603tl_closed c603tr_closed
noncomputable def c603 : VerifiedNonhalting4 := ⟨c603M,
  GhostNGram.check_neverHalts c603M c603S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c603t_closed)⟩
noncomputable def c604M : Machine 4 := unpackMachine4 9986344997
noncomputable def c604t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30f000f430323c0cc0301000c030cc0300400c1
noncomputable def c604S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 2 3 2 0xc0), c604t⟩
theorem c604t_closed : every (GhostNGram.checkLocal c604M c604S 2) c604t.values = true := by
  decide +kernel
noncomputable def c604 : VerifiedNonhalting4 := ⟨c604M,
  GhostNGram.check_neverHalts c604M c604S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c604t_closed)⟩
noncomputable def c605M : Machine 4 := unpackMachine4 16386344997
noncomputable def c605t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33fccff03d30cbc33c304cc100c0ccc030403d
noncomputable def c605S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c605t⟩
theorem c605t_closed : every (GhostNGram.checkLocal c605M c605S 1) c605t.values = true := by
  decide +kernel
noncomputable def c605 : VerifiedNonhalting4 := ⟨c605M,
  GhostNGram.check_neverHalts c605M c605S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c605t_closed)⟩
noncomputable def c606M : Machine 4 := unpackMachine4 17666344997
noncomputable def c606t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cfff3ff0ffcf2f0cc33ff0c803d30cbccc00c0ccc0304cf2
noncomputable def c606S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c606t⟩
theorem c606t_closed : every (GhostNGram.checkLocal c606M c606S 1) c606t.values = true := by
  decide +kernel
noncomputable def c606 : VerifiedNonhalting4 := ⟨c606M,
  GhostNGram.check_neverHalts c606M c606S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c606t_closed)⟩
noncomputable def c607M : Machine 4 := unpackMachine4 1029545137
noncomputable def c607tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc304cc1cff0cfc0ff00c1c0f33f03fc0cf000c30300fc30fc
noncomputable def c607tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfcef0ccc0ecff4c3233380fdc3f403dcf04fc1c0f43fd
noncomputable def c607t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c607tl c607tr
noncomputable def c607S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c607t⟩
theorem c607tl_closed : every (GhostNGram.checkLocal c607M c607S 1) c607tl.values = true := by
  decide +kernel
theorem c607tr_closed : every (GhostNGram.checkLocal c607M c607S 1) c607tr.values = true := by
  decide +kernel
theorem c607t_closed : every (GhostNGram.checkLocal c607M c607S 1) c607t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c607tl c607tr (by decide +kernel) c607tl_closed c607tr_closed
noncomputable def c607 : VerifiedNonhalting4 := ⟨c607M,
  GhostNGram.check_neverHalts c607M c607S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c607t_closed)⟩
noncomputable def c608M : Machine 4 := unpackMachine4 1032745137
noncomputable def c608tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3043c100070010304cfc0ff33f000c03f03fc33fc
noncomputable def c608tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f3bc3330c8c0e333b0fd0ff703d3f0403d03f73fd
noncomputable def c608t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13249) c608tl c608tr
noncomputable def c608S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c608t⟩
theorem c608tl_closed : every (GhostNGram.checkLocal c608M c608S 1) c608tl.values = true := by
  decide +kernel
theorem c608tr_closed : every (GhostNGram.checkLocal c608M c608S 1) c608tr.values = true := by
  decide +kernel
theorem c608t_closed : every (GhostNGram.checkLocal c608M c608S 1) c608t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13249) c608tl c608tr (by decide +kernel) c608tl_closed c608tr_closed
noncomputable def c608 : VerifiedNonhalting4 := ⟨c608M,
  GhostNGram.check_neverHalts c608M c608S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c608t_closed)⟩
noncomputable def c609M : Machine 4 := unpackMachine4 1035945137
noncomputable def c609tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3f4fc100f43c103070c1cf043fcc3f0cfc3fc00300fc33f003f33fc
noncomputable def c609tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0ccfce30cc3cec338ccecf38c0e003b00ec0c83fdcff403230c80ce
noncomputable def c609t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c609tl c609tr
noncomputable def c609S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c609t⟩
theorem c609tl_closed : every (GhostNGram.checkLocal c609M c609S 1) c609tl.values = true := by
  decide +kernel
theorem c609tr_closed : every (GhostNGram.checkLocal c609M c609S 1) c609tr.values = true := by
  decide +kernel
theorem c609t_closed : every (GhostNGram.checkLocal c609M c609S 1) c609t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c609tl c609tr (by decide +kernel) c609tl_closed c609tr_closed
noncomputable def c609 : VerifiedNonhalting4 := ⟨c609M,
  GhostNGram.check_neverHalts c609M c609S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c609t_closed)⟩
noncomputable def c610M : Machine 4 := unpackMachine4 1045545137
noncomputable def c610tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf3f0033c03cf030fc03fc0003c000c000f0033c00c3c
noncomputable def c610tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33f4003d030f400fd0030403c10cff00ffc0fff00fc1
noncomputable def c610tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1020) c610tll c610tlr
noncomputable def c610trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc3383c0e0cc383f0e0ccc83f3203ff430320f0c8300e
noncomputable def c610trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3ffccf0f33f3ccf3f33f0ccf3330cf383fce3c0ccff33
noncomputable def c610tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15566) c610trl c610trr
noncomputable def c610t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1021) c610tl c610tr
noncomputable def c610S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c610t⟩
theorem c610tll_closed : every (GhostNGram.checkLocal c610M c610S 2) c610tll.values = true := by
  decide +kernel
theorem c610tlr_closed : every (GhostNGram.checkLocal c610M c610S 2) c610tlr.values = true := by
  decide +kernel
theorem c610tl_closed : every (GhostNGram.checkLocal c610M c610S 2) c610tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1020) c610tll c610tlr (by decide +kernel) c610tll_closed c610tlr_closed
theorem c610trl_closed : every (GhostNGram.checkLocal c610M c610S 2) c610trl.values = true := by
  decide +kernel
theorem c610trr_closed : every (GhostNGram.checkLocal c610M c610S 2) c610trr.values = true := by
  decide +kernel
theorem c610tr_closed : every (GhostNGram.checkLocal c610M c610S 2) c610tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15566) c610trl c610trr (by decide +kernel) c610trl_closed c610trr_closed
theorem c610t_closed : every (GhostNGram.checkLocal c610M c610S 2) c610t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1021) c610tl c610tr (by decide +kernel) c610tl_closed c610tr_closed
noncomputable def c610 : VerifiedNonhalting4 := ⟨c610M,
  GhostNGram.check_neverHalts c610M c610S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c610t_closed)⟩
noncomputable def c611M : Machine 4 := unpackMachine4 1051945137
noncomputable def c611tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3fd03ff400c103f04003d0c3f00cfc000c003f003fc003fc
noncomputable def c611tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfccc3fce3c0cc33330c3383cce030c8030e03c3833ce
noncomputable def c611t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12338) c611tl c611tr
noncomputable def c611S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 2 3 2 0xc0), c611t⟩
theorem c611tl_closed : every (GhostNGram.checkLocal c611M c611S 2) c611tl.values = true := by
  decide +kernel
theorem c611tr_closed : every (GhostNGram.checkLocal c611M c611S 2) c611tr.values = true := by
  decide +kernel
theorem c611t_closed : every (GhostNGram.checkLocal c611M c611S 2) c611t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12338) c611tl c611tr (by decide +kernel) c611tl_closed c611tr_closed
noncomputable def c611 : VerifiedNonhalting4 := ⟨c611M,
  GhostNGram.check_neverHalts c611M c611S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c611t_closed)⟩
noncomputable def c612M : Machine 4 := unpackMachine4 1061545137
noncomputable def c612tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc10f043fc3ff3ffcf0f0cfc00c3c300fc3cfc
noncomputable def c612tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0cfc3e33f8ffe0ff4c3203f4cfdf3f4c3e
noncomputable def c612t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c612tl c612tr
noncomputable def c612S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c612t⟩
theorem c612tl_closed : every (GhostNGram.checkLocal c612M c612S 1) c612tl.values = true := by
  decide +kernel
theorem c612tr_closed : every (GhostNGram.checkLocal c612M c612S 1) c612tr.values = true := by
  decide +kernel
theorem c612t_closed : every (GhostNGram.checkLocal c612M c612S 1) c612t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c612tl c612tr (by decide +kernel) c612tl_closed c612tr_closed
noncomputable def c612 : VerifiedNonhalting4 := ⟨c612M,
  GhostNGram.check_neverHalts c612M c612S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c612t_closed)⟩
noncomputable def c613M : Machine 4 := unpackMachine4 1064745137
noncomputable def c613tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33fc33f3cfc0ff0ff000c03f0cfc3ff0
noncomputable def c613tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfc1c3043c1cf07c01fff0001c0040c1
noncomputable def c613tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4092) c613tll c613tlr
noncomputable def c613trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffd0ff73fd3ff70fd00f7c3d03f7cfd
noncomputable def c613trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0ccffefff8cfef0c8c3ef0fbcfe
noncomputable def c613tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c613trl c613trr
noncomputable def c613t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16321) c613tl c613tr
noncomputable def c613S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c613t⟩
theorem c613tll_closed : every (GhostNGram.checkLocal c613M c613S 1) c613tll.values = true := by
  decide +kernel
theorem c613tlr_closed : every (GhostNGram.checkLocal c613M c613S 1) c613tlr.values = true := by
  decide +kernel
theorem c613tl_closed : every (GhostNGram.checkLocal c613M c613S 1) c613tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4092) c613tll c613tlr (by decide +kernel) c613tll_closed c613tlr_closed
theorem c613trl_closed : every (GhostNGram.checkLocal c613M c613S 1) c613trl.values = true := by
  decide +kernel
theorem c613trr_closed : every (GhostNGram.checkLocal c613M c613S 1) c613trr.values = true := by
  decide +kernel
theorem c613tr_closed : every (GhostNGram.checkLocal c613M c613S 1) c613tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c613trl c613trr (by decide +kernel) c613trl_closed c613trr_closed
theorem c613t_closed : every (GhostNGram.checkLocal c613M c613S 1) c613t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16321) c613tl c613tr (by decide +kernel) c613tl_closed c613tr_closed
noncomputable def c613 : VerifiedNonhalting4 := ⟨c613M,
  GhostNGram.check_neverHalts c613M c613S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c613t_closed)⟩
noncomputable def c614M : Machine 4 := unpackMachine4 1067945137
noncomputable def c614tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf7ffc03043c1f3f03fc00c03f033f0ffc
noncomputable def c614tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0cfcfe3ffbffe30fbc3e0ff4c32f0c8cfe
noncomputable def c614t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c614tl c614tr
noncomputable def c614S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c614t⟩
theorem c614tl_closed : every (GhostNGram.checkLocal c614M c614S 1) c614tl.values = true := by
  decide +kernel
theorem c614tr_closed : every (GhostNGram.checkLocal c614M c614S 1) c614tr.values = true := by
  decide +kernel
theorem c614t_closed : every (GhostNGram.checkLocal c614M c614S 1) c614t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c614tl c614tr (by decide +kernel) c614tl_closed c614tr_closed
noncomputable def c614 : VerifiedNonhalting4 := ⟨c614M,
  GhostNGram.check_neverHalts c614M c614S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c614t_closed)⟩
noncomputable def c615M : Machine 4 := unpackMachine4 1077545137
noncomputable def c615t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c3333f8ffe30c80fd0ff4c3e0f043fc03040fc00c03f033f003d
noncomputable def c615S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c615t⟩
theorem c615t_closed : every (GhostNGram.checkLocal c615M c615S 1) c615t.values = true := by
  decide +kernel
noncomputable def c615 : VerifiedNonhalting4 := ⟨c615M,
  GhostNGram.check_neverHalts c615M c615S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c615t_closed)⟩
noncomputable def c616M : Machine 4 := unpackMachine4 1080745137
noncomputable def c616t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ffbc3330f83fd30c8cfe00f40c10f04cfc00c03f00ff00fd
noncomputable def c616S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c616t⟩
theorem c616t_closed : every (GhostNGram.checkLocal c616M c616S 1) c616t.values = true := by
  decide +kernel
noncomputable def c616 : VerifiedNonhalting4 := ⟨c616M,
  GhostNGram.check_neverHalts c616M c616S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c616t_closed)⟩
noncomputable def c617M : Machine 4 := unpackMachine4 1029545157
noncomputable def c617t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccef0cf3fdc0f43fd30cb0c13304cfc00c303c030403d
noncomputable def c617S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c617t⟩
theorem c617t_closed : every (GhostNGram.checkLocal c617M c617S 1) c617t.values = true := by
  decide +kernel
noncomputable def c617 : VerifiedNonhalting4 := ⟨c617M,
  GhostNGram.check_neverHalts c617M c617S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c617t_closed)⟩
noncomputable def c618M : Machine 4 := unpackMachine4 1032745157
noncomputable def c618t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccef0cc3fdcff4c32c30403d00c0cfc030703d
noncomputable def c618S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c618t⟩
theorem c618t_closed : every (GhostNGram.checkLocal c618M c618S 1) c618t.values = true := by
  decide +kernel
noncomputable def c618 : VerifiedNonhalting4 := ⟨c618M,
  GhostNGram.check_neverHalts c618M c618S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c618t_closed)⟩
noncomputable def c619M : Machine 4 := unpackMachine4 1035945157
noncomputable def c619tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3d03f43c1cf04fc133f00c100c00fcc3f30c1
noncomputable def c619tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0ccc0e3338c33c0c8c320ff73fd00cb00e
noncomputable def c619t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c619tl c619tr
noncomputable def c619S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c619t⟩
theorem c619tl_closed : every (GhostNGram.checkLocal c619M c619S 1) c619tl.values = true := by
  decide +kernel
theorem c619tr_closed : every (GhostNGram.checkLocal c619M c619S 1) c619tr.values = true := by
  decide +kernel
theorem c619t_closed : every (GhostNGram.checkLocal c619M c619S 1) c619t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c619tl c619tr (by decide +kernel) c619tl_closed c619tr_closed
noncomputable def c619 : VerifiedNonhalting4 := ⟨c619M,
  GhostNGram.check_neverHalts c619M c619S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c619t_closed)⟩
noncomputable def c620M : Machine 4 := unpackMachine4 1051945157
noncomputable def c620tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3d030f43ffc0030403c1033f03cfc000c000fc0c3f033fc
noncomputable def c620tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x383c320ccc83f32000c83032033f403fd03ff40c32
noncomputable def c620tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 253) c620tll c620tlr
noncomputable def c620trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3fce0c0cc30ce0f33833ce0cc380f0e030383c0e00c383f0e
noncomputable def c620trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3ffccf0f33f3ccf3f33cccc3f330f0ccfc330ccccff33
noncomputable def c620tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61491) c620trl c620trr
noncomputable def c620t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12302) c620tl c620tr
noncomputable def c620S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c620t⟩
theorem c620tll_closed : every (GhostNGram.checkLocal c620M c620S 2) c620tll.values = true := by
  decide +kernel
theorem c620tlr_closed : every (GhostNGram.checkLocal c620M c620S 2) c620tlr.values = true := by
  decide +kernel
theorem c620tl_closed : every (GhostNGram.checkLocal c620M c620S 2) c620tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 253) c620tll c620tlr (by decide +kernel) c620tll_closed c620tlr_closed
theorem c620trl_closed : every (GhostNGram.checkLocal c620M c620S 2) c620trl.values = true := by
  decide +kernel
theorem c620trr_closed : every (GhostNGram.checkLocal c620M c620S 2) c620trr.values = true := by
  decide +kernel
theorem c620tr_closed : every (GhostNGram.checkLocal c620M c620S 2) c620tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61491) c620trl c620trr (by decide +kernel) c620trl_closed c620trr_closed
theorem c620t_closed : every (GhostNGram.checkLocal c620M c620S 2) c620t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12302) c620tl c620tr (by decide +kernel) c620tl_closed c620tr_closed
noncomputable def c620 : VerifiedNonhalting4 := ⟨c620M,
  GhostNGram.check_neverHalts c620M c620S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c620t_closed)⟩
noncomputable def c621M : Machine 4 := unpackMachine4 1061545157
noncomputable def c621tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33f40c100f4cfc00c3c30f0f3cfc
noncomputable def c621tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cccfef3f8c320ff4ffdfff7c3e
noncomputable def c621t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c621tl c621tr
noncomputable def c621S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c621t⟩
theorem c621tl_closed : every (GhostNGram.checkLocal c621M c621S 1) c621tl.values = true := by
  decide +kernel
theorem c621tr_closed : every (GhostNGram.checkLocal c621M c621S 1) c621tr.values = true := by
  decide +kernel
theorem c621t_closed : every (GhostNGram.checkLocal c621M c621S 1) c621t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c621tl c621tr (by decide +kernel) c621tl_closed c621tr_closed
noncomputable def c621 : VerifiedNonhalting4 := ⟨c621M,
  GhostNGram.check_neverHalts c621M c621S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c621t_closed)⟩
noncomputable def c622M : Machine 4 := unpackMachine4 1064745157
noncomputable def c622t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3fbc33f0cbffd30c8cfe0ff403df0f7cfc00c0cfc0304ffd
noncomputable def c622S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c622t⟩
theorem c622t_closed : every (GhostNGram.checkLocal c622M c622S 1) c622t.values = true := by
  decide +kernel
noncomputable def c622 : VerifiedNonhalting4 := ⟨c622M,
  GhostNGram.check_neverHalts c622M c622S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c622t_closed)⟩
noncomputable def c623M : Machine 4 := unpackMachine4 1067945157
noncomputable def c623t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3fbc33f0f8c32f0c8cfe3ff403d0ff7cfc00c0cfc0307ffd
noncomputable def c623S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c623t⟩
theorem c623t_closed : every (GhostNGram.checkLocal c623M c623S 1) c623t.values = true := by
  decide +kernel
noncomputable def c623 : VerifiedNonhalting4 := ⟨c623M,
  GhostNGram.check_neverHalts c623M c623S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c623t_closed)⟩
noncomputable def c624M : Machine 4 := unpackMachine4 1077545157
noncomputable def c624t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ffbc3330f83fd30c8cfe00f40c10f04cfc00c00fc0ff00fd
noncomputable def c624S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c624t⟩
theorem c624t_closed : every (GhostNGram.checkLocal c624M c624S 1) c624t.values = true := by
  decide +kernel
noncomputable def c624 : VerifiedNonhalting4 := ⟨c624M,
  GhostNGram.check_neverHalts c624M c624S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c624t_closed)⟩
noncomputable def c625M : Machine 4 := unpackMachine4 1080745157
noncomputable def c625t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0ccc3233f803d00c0cfc03043fd
noncomputable def c625S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c625t⟩
theorem c625t_closed : every (GhostNGram.checkLocal c625M c625S 1) c625t.values = true := by
  decide +kernel
noncomputable def c625 : VerifiedNonhalting4 := ⟨c625M,
  GhostNGram.check_neverHalts c625M c625S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c625t_closed)⟩
noncomputable def c626M : Machine 4 := unpackMachine4 1032745177
noncomputable def c626t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33cef0ccc0e03f4c320f380c1c30400100c0cfcc00403d
noncomputable def c626S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c626t⟩
theorem c626t_closed : every (GhostNGram.checkLocal c626M c626S 1) c626t.values = true := by
  decide +kernel
noncomputable def c626 : VerifiedNonhalting4 := ⟨c626M,
  GhostNGram.check_neverHalts c626M c626S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c626t_closed)⟩
noncomputable def c627M : Machine 4 := unpackMachine4 1048745177
noncomputable def c627t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3ce3c0cc00fd0c0c8300e0030403c1000c030fc03c04003d
noncomputable def c627S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 2 3 2 0xc0), c627t⟩
theorem c627t_closed : every (GhostNGram.checkLocal c627M c627S 2) c627t.values = true := by
  decide +kernel
noncomputable def c627 : VerifiedNonhalting4 := ⟨c627M,
  GhostNGram.check_neverHalts c627M c627S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c627t_closed)⟩
noncomputable def c628M : Machine 4 := unpackMachine4 1061545177
noncomputable def c628t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3c3330c83fe030403033f003d
noncomputable def c628S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c628t⟩
theorem c628t_closed : every (GhostNGram.checkLocal c628M c628S 1) c628t.values = true := by
  decide +kernel
noncomputable def c628 : VerifiedNonhalting4 := ⟨c628M,
  GhostNGram.check_neverHalts c628M c628S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c628t_closed)⟩
noncomputable def c629M : Machine 4 := unpackMachine4 1064745177
noncomputable def c629tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3df0040c1c30400100c0cfcf3f3001
noncomputable def c629tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0ccffefff83fef3f4c32f0fb3fe
noncomputable def c629t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c629tl c629tr
noncomputable def c629S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c629t⟩
theorem c629tl_closed : every (GhostNGram.checkLocal c629M c629S 1) c629tl.values = true := by
  decide +kernel
theorem c629tr_closed : every (GhostNGram.checkLocal c629M c629S 1) c629tr.values = true := by
  decide +kernel
theorem c629t_closed : every (GhostNGram.checkLocal c629M c629S 1) c629t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c629tl c629tr (by decide +kernel) c629tl_closed c629tr_closed
noncomputable def c629 : VerifiedNonhalting4 := ⟨c629M,
  GhostNGram.check_neverHalts c629M c629S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c629t_closed)⟩
noncomputable def c630M : Machine 4 := unpackMachine4 1067945177
noncomputable def c630t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfffbc330ff8cfef3f8ffef0c803d30cbcfc00c0cfc0307c3e
noncomputable def c630S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c630t⟩
theorem c630t_closed : every (GhostNGram.checkLocal c630M c630S 1) c630t.values = true := by
  decide +kernel
noncomputable def c630 : VerifiedNonhalting4 := ⟨c630M,
  GhostNGram.check_neverHalts c630M c630S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c630t_closed)⟩
noncomputable def c631M : Machine 4 := unpackMachine4 1080745177
noncomputable def c631t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffef0cccfe30c8c3e0ff803d03f40c100c0cfc0f043fd
noncomputable def c631S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c631t⟩
theorem c631t_closed : every (GhostNGram.checkLocal c631M c631S 1) c631t.values = true := by
  decide +kernel
noncomputable def c631 : VerifiedNonhalting4 := ⟨c631M,
  GhostNGram.check_neverHalts c631M c631S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c631t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part105
