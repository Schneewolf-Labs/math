import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part062
noncomputable def c1016M : Machine 4 := unpackMachine4 10367365487
noncomputable def c1016tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x30f0ccc0000f0c03c30c00c0c000000c000330000cc0
noncomputable def c1016tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33cfc033f0ccfc0f3f030fc00cf0c33c003f330fc
noncomputable def c1016tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52284) c1016tlll c1016tllr
noncomputable def c1016tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33310f0c73c3100cc430310cff333fc000c73031
noncomputable def c1016tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30f20cccb33323ccc8fc320c0c8f0320f0c80332
noncomputable def c1016tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209713) c1016tlrl c1016tlrr
noncomputable def c1016tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1020) c1016tll c1016tlr
noncomputable def c1016trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33c3e030f8cc3e0f0f8303e0f3c8fcf2000fb303e
noncomputable def c1016trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc3cf00c3303ccc0f30030ccfb333e0c00c3c03
noncomputable def c1016trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 830) c1016trll c1016trlr
noncomputable def c1016trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x330f3c03c3c0f3f03f3cc3cc30c0cc30f30c300f
noncomputable def c1016trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfccf0333ccccf0f33c30cf3cc3c00cf3033cf0cf
noncomputable def c1016trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209679) c1016trrl c1016trrr
noncomputable def c1016tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12483) c1016trl c1016trr
noncomputable def c1016t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61682) c1016tl c1016tr
noncomputable def c1016S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 4 3 2 0xcc3300), c1016t⟩
theorem c1016tlll_closed : every (GhostNGram.checkLocal c1016M c1016S 2) c1016tlll.values = true := by
  decide +kernel
theorem c1016tllr_closed : every (GhostNGram.checkLocal c1016M c1016S 2) c1016tllr.values = true := by
  decide +kernel
theorem c1016tll_closed : every (GhostNGram.checkLocal c1016M c1016S 2) c1016tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52284) c1016tlll c1016tllr (by decide +kernel) c1016tlll_closed c1016tllr_closed
theorem c1016tlrl_closed : every (GhostNGram.checkLocal c1016M c1016S 2) c1016tlrl.values = true := by
  decide +kernel
theorem c1016tlrr_closed : every (GhostNGram.checkLocal c1016M c1016S 2) c1016tlrr.values = true := by
  decide +kernel
theorem c1016tlr_closed : every (GhostNGram.checkLocal c1016M c1016S 2) c1016tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209713) c1016tlrl c1016tlrr (by decide +kernel) c1016tlrl_closed c1016tlrr_closed
theorem c1016tl_closed : every (GhostNGram.checkLocal c1016M c1016S 2) c1016tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1020) c1016tll c1016tlr (by decide +kernel) c1016tll_closed c1016tlr_closed
theorem c1016trll_closed : every (GhostNGram.checkLocal c1016M c1016S 2) c1016trll.values = true := by
  decide +kernel
theorem c1016trlr_closed : every (GhostNGram.checkLocal c1016M c1016S 2) c1016trlr.values = true := by
  decide +kernel
theorem c1016trl_closed : every (GhostNGram.checkLocal c1016M c1016S 2) c1016trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 830) c1016trll c1016trlr (by decide +kernel) c1016trll_closed c1016trlr_closed
theorem c1016trrl_closed : every (GhostNGram.checkLocal c1016M c1016S 2) c1016trrl.values = true := by
  decide +kernel
theorem c1016trrr_closed : every (GhostNGram.checkLocal c1016M c1016S 2) c1016trrr.values = true := by
  decide +kernel
theorem c1016trr_closed : every (GhostNGram.checkLocal c1016M c1016S 2) c1016trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209679) c1016trrl c1016trrr (by decide +kernel) c1016trrl_closed c1016trrr_closed
theorem c1016tr_closed : every (GhostNGram.checkLocal c1016M c1016S 2) c1016tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12483) c1016trl c1016trr (by decide +kernel) c1016trl_closed c1016trr_closed
theorem c1016t_closed : every (GhostNGram.checkLocal c1016M c1016S 2) c1016t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61682) c1016tl c1016tr (by decide +kernel) c1016tl_closed c1016tr_closed
noncomputable def c1016 : VerifiedNonhalting4 := ⟨c1016M,
  GhostNGram.check_neverHalts c1016M c1016S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1016t_closed)⟩
noncomputable def c1017M : Machine 4 := unpackMachine4 12613765487
noncomputable def c1017t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x303fc0f00cfc32303800f03c403130c40fc000300033f0c32
noncomputable def c1017S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1017t⟩
theorem c1017t_closed : every (GhostNGram.checkLocal c1017M c1017S 1) c1017t.values = true := by
  decide +kernel
noncomputable def c1017 : VerifiedNonhalting4 := ⟨c1017M,
  GhostNGram.check_neverHalts c1017M c1017S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1017t_closed)⟩
noncomputable def c1018M : Machine 4 := unpackMachine4 12648965487
noncomputable def c1018t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x303fc0f00cfc3230f800f03c4031f0c4cfc00000fcf3f0c32
noncomputable def c1018S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c1018t⟩
theorem c1018t_closed : every (GhostNGram.checkLocal c1018M c1018S 1) c1018t.values = true := by
  decide +kernel
noncomputable def c1018 : VerifiedNonhalting4 := ⟨c1018M,
  GhostNGram.check_neverHalts c1018M c1018S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1018t_closed)⟩
noncomputable def c1019M : Machine 4 := unpackMachine4 12652165487
noncomputable def c1019t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x303fc0f30f8033003c0f130c8cfc00000fc00c7c32
noncomputable def c1019S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1019t⟩
theorem c1019t_closed : every (GhostNGram.checkLocal c1019M c1019S 1) c1019t.values = true := by
  decide +kernel
noncomputable def c1019 : VerifiedNonhalting4 := ⟨c1019M,
  GhostNGram.check_neverHalts c1019M c1019S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1019t_closed)⟩
noncomputable def c1020M : Machine 4 := unpackMachine4 14082589487
noncomputable def c1020tll : GhostNGram.LocalTree 4 := unpackTree4 2 5 4 12 0xbe67fd3802407e404e4ffd38be4ffd384e67fd38003f3494000ffa30bac00100000001004ac00100000074940027fa30
noncomputable def c1020tlr : GhostNGram.LocalTree 4 := unpackTree4 2 5 4 12 0x240282dcdc0282d003f4281000fc6250027c6254e7f3bfcbe7f3bfc4e407bfc027f3e40cdff3e40be407bfc00002281
noncomputable def c1020tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 5 3451944512) c1020tll c1020tlr
noncomputable def c1020trl : GhostNGram.LocalTree 4 := unpackTree4 2 5 4 12 0x4c0ff9eabc0ff9eabc00038a014ff9d20167f9d2cdffa8650140038abe67c75dbe4fc75d4e67c75d027fa8654c00038a
noncomputable def c1020trr : GhostNGram.LocalTree 4 := unpackTree4 2 5 4 11 0x267fccfcde7fccfcdc0059f024ffccfcdcffccf033f3ff2cbbf3ff2bc27f9ea03007ff2cb807ff20240059f
noncomputable def c1020tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 5 1277688298) c1020trl c1020trr
noncomputable def c1020t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 5 1313851229) c1020tl c1020tr
noncomputable def c1020S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 2 5 0x27f3fff301c00), (unpackWindows 5 2 5 0x2f94e73702400), c1020t⟩
theorem c1020tll_closed : every (GhostNGram.checkLocal c1020M c1020S 1) c1020tll.values = true := by
  decide +kernel
theorem c1020tlr_closed : every (GhostNGram.checkLocal c1020M c1020S 1) c1020tlr.values = true := by
  decide +kernel
theorem c1020tl_closed : every (GhostNGram.checkLocal c1020M c1020S 1) c1020tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 5 3451944512) c1020tll c1020tlr (by decide +kernel) c1020tll_closed c1020tlr_closed
theorem c1020trl_closed : every (GhostNGram.checkLocal c1020M c1020S 1) c1020trl.values = true := by
  decide +kernel
theorem c1020trr_closed : every (GhostNGram.checkLocal c1020M c1020S 1) c1020trr.values = true := by
  decide +kernel
theorem c1020tr_closed : every (GhostNGram.checkLocal c1020M c1020S 1) c1020tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 5 1277688298) c1020trl c1020trr (by decide +kernel) c1020trl_closed c1020trr_closed
theorem c1020t_closed : every (GhostNGram.checkLocal c1020M c1020S 1) c1020t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 5 1313851229) c1020tl c1020tr (by decide +kernel) c1020tl_closed c1020tr_closed
noncomputable def c1020 : VerifiedNonhalting4 := ⟨c1020M,
  GhostNGram.check_neverHalts c1020M c1020S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1020t_closed)⟩
noncomputable def c1021M : Machine 4 := unpackMachine4 14594597487
noncomputable def c1021t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fcc32c00c0310003c0003f0c0d
noncomputable def c1021S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1021t⟩
theorem c1021t_closed : every (GhostNGram.checkLocal c1021M c1021S 1) c1021t.values = true := by
  decide +kernel
noncomputable def c1021 : VerifiedNonhalting4 := ⟨c1021M,
  GhostNGram.check_neverHalts c1021M c1021S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1021t_closed)⟩
noncomputable def c1022M : Machine 4 := unpackMachine4 14274613487
noncomputable def c1022tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x313037fc000f00fc3303cc00003c00fc00fc0
noncomputable def c1022tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3f3cff3f2300cf03ccc8f323c3703230cb0f2
noncomputable def c1022t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 781) c1022tl c1022tr
noncomputable def c1022S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1022t⟩
theorem c1022tl_closed : every (GhostNGram.checkLocal c1022M c1022S 1) c1022tl.values = true := by
  decide +kernel
theorem c1022tr_closed : every (GhostNGram.checkLocal c1022M c1022S 1) c1022tr.values = true := by
  decide +kernel
theorem c1022t_closed : every (GhostNGram.checkLocal c1022M c1022S 1) c1022t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 781) c1022tl c1022tr (by decide +kernel) c1022tl_closed c1022tr_closed
noncomputable def c1022 : VerifiedNonhalting4 := ⟨c1022M,
  GhostNGram.check_neverHalts c1022M c1022S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1022t_closed)⟩
noncomputable def c1023M : Machine 4 := unpackMachine4 14085829487
noncomputable def c1023t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fcc3200380310003c0003f0c0d
noncomputable def c1023S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1023t⟩
theorem c1023t_closed : every (GhostNGram.checkLocal c1023M c1023S 1) c1023t.values = true := by
  decide +kernel
noncomputable def c1023 : VerifiedNonhalting4 := ⟨c1023M,
  GhostNGram.check_neverHalts c1023M c1023S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1023t_closed)⟩
noncomputable def c1024M : Machine 4 := unpackMachine4 14089029487
noncomputable def c1024t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fcc3200380310003c0003f0c0d
noncomputable def c1024S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1024t⟩
theorem c1024t_closed : every (GhostNGram.checkLocal c1024M c1024S 1) c1024t.values = true := by
  decide +kernel
noncomputable def c1024 : VerifiedNonhalting4 := ⟨c1024M,
  GhostNGram.check_neverHalts c1024M c1024S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1024t_closed)⟩
noncomputable def c1025M : Machine 4 := unpackMachine4 14101829487
noncomputable def c1025t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fcc3200380310003c0003f0c0d
noncomputable def c1025S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1025t⟩
theorem c1025t_closed : every (GhostNGram.checkLocal c1025M c1025S 1) c1025t.values = true := by
  decide +kernel
noncomputable def c1025 : VerifiedNonhalting4 := ⟨c1025M,
  GhostNGram.check_neverHalts c1025M c1025S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1025t_closed)⟩
noncomputable def c1026M : Machine 4 := unpackMachine4 14105029487
noncomputable def c1026t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fcc3200380310003c0003f0c0d
noncomputable def c1026S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1026t⟩
theorem c1026t_closed : every (GhostNGram.checkLocal c1026M c1026S 1) c1026t.values = true := by
  decide +kernel
noncomputable def c1026 : VerifiedNonhalting4 := ⟨c1026M,
  GhostNGram.check_neverHalts c1026M c1026S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1026t_closed)⟩
noncomputable def c1027M : Machine 4 := unpackMachine4 14121029487
noncomputable def c1027tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0c403130c4cfc0003c0003f3cfc
noncomputable def c1027tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0ffc3e30fc03ef034c32f0c8c3e
noncomputable def c1027t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c1027tl c1027tr
noncomputable def c1027S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c1027t⟩
theorem c1027tl_closed : every (GhostNGram.checkLocal c1027M c1027S 1) c1027tl.values = true := by
  decide +kernel
theorem c1027tr_closed : every (GhostNGram.checkLocal c1027M c1027S 1) c1027tr.values = true := by
  decide +kernel
theorem c1027t_closed : every (GhostNGram.checkLocal c1027M c1027S 1) c1027t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c1027tl c1027tr (by decide +kernel) c1027tl_closed c1027tr_closed
noncomputable def c1027 : VerifiedNonhalting4 := ⟨c1027M,
  GhostNGram.check_neverHalts c1027M c1027S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1027t_closed)⟩
noncomputable def c1028M : Machine 4 := unpackMachine4 14124229487
noncomputable def c1028t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fcc3200f80310003c0003f0c0d
noncomputable def c1028S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1028t⟩
theorem c1028t_closed : every (GhostNGram.checkLocal c1028M c1028S 1) c1028t.values = true := by
  decide +kernel
noncomputable def c1028 : VerifiedNonhalting4 := ⟨c1028M,
  GhostNGram.check_neverHalts c1028M c1028S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1028t_closed)⟩
noncomputable def c1029M : Machine 4 := unpackMachine4 14140229487
noncomputable def c1029tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x9c6e0009d800d98b0b89c0366ec2e2700d9af6b89c0001b59c4000000009694000000004000d980001000001859c4000002ce9694
noncomputable def c1029tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x271bbb0baecbd6ee739d8271b8b0baecbd6e2c2ebb2f5b89ce7609c6e0139d82f5b804e7609c6e2739d8271bb9ce760
noncomputable def c1029tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3254377260896) c1029tlll c1029tllr
noncomputable def c1029tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x1b3889cec5d6ce2013b17637a804ec5dadea013b1740002ce22819c6ebdaebb2f5baf6baec00000008a040068002c4d
noncomputable def c1029tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2ed6748a0000bdace08002800048a000b859d22ab7ab9cec5dadea273b175b38b9cec5d8deae73b1740000b0b382
noncomputable def c1029tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2438075313245) c1029tlrl c1029tlrr
noncomputable def c1029tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3254439164652) c1029tll c1029tlr
noncomputable def c1029trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xbd6e2761758006bb0bdce001abdaf73a71b89d85d60366e7617180d9e17b5c6000185ed6d80006d7b5b6036627617180d9ed7b5c6
noncomputable def c1029trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x1b38af6bdde6ce2ec2f77a37abb0bddeadeaec2f77a71bed7b5d6bd6ee76175a71be17b5d6bd6f85ed75af5bed7b5d6
noncomputable def c1029trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2687502222806) c1029trll c1029trlr
noncomputable def c1029trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x237a89d8baf8dea0162ebeb7a8058baf6ce22762ebc006ed679a7adeabdaf77800680009a7001b859e69db388058baf
noncomputable def c1029trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2b7aed7bbafadeb85eeebdb38ed7bbaf8debb5eeebdb38e17bbaf6ce2e762ebe37ab9d8bafadeae762ebe37ae17bbaf
noncomputable def c1029trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2987831167919) c1029trrl c1029trrr
noncomputable def c1029tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2438114754014) c1029trl c1029trr
noncomputable def c1029t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 361910) c1029tl c1029tr
noncomputable def c1029S : GhostNGram.Certificate 4 := ⟨(unpackWindows 15 3 5 0x1b5ef0bdb9d813b00161ce709ce009cbdadd858b0bdacf859c0010000), (unpackWindows 8 3 5 0xbd6f38deb7ac6f50366d9c40068000), c1029t⟩
theorem c1029tlll_closed : every (GhostNGram.checkLocal c1029M c1029S 2) c1029tlll.values = true := by
  decide +kernel
theorem c1029tllr_closed : every (GhostNGram.checkLocal c1029M c1029S 2) c1029tllr.values = true := by
  decide +kernel
theorem c1029tll_closed : every (GhostNGram.checkLocal c1029M c1029S 2) c1029tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3254377260896) c1029tlll c1029tllr (by decide +kernel) c1029tlll_closed c1029tllr_closed
theorem c1029tlrl_closed : every (GhostNGram.checkLocal c1029M c1029S 2) c1029tlrl.values = true := by
  decide +kernel
theorem c1029tlrr_closed : every (GhostNGram.checkLocal c1029M c1029S 2) c1029tlrr.values = true := by
  decide +kernel
theorem c1029tlr_closed : every (GhostNGram.checkLocal c1029M c1029S 2) c1029tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2438075313245) c1029tlrl c1029tlrr (by decide +kernel) c1029tlrl_closed c1029tlrr_closed
theorem c1029tl_closed : every (GhostNGram.checkLocal c1029M c1029S 2) c1029tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3254439164652) c1029tll c1029tlr (by decide +kernel) c1029tll_closed c1029tlr_closed
theorem c1029trll_closed : every (GhostNGram.checkLocal c1029M c1029S 2) c1029trll.values = true := by
  decide +kernel
theorem c1029trlr_closed : every (GhostNGram.checkLocal c1029M c1029S 2) c1029trlr.values = true := by
  decide +kernel
theorem c1029trl_closed : every (GhostNGram.checkLocal c1029M c1029S 2) c1029trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2687502222806) c1029trll c1029trlr (by decide +kernel) c1029trll_closed c1029trlr_closed
theorem c1029trrl_closed : every (GhostNGram.checkLocal c1029M c1029S 2) c1029trrl.values = true := by
  decide +kernel
theorem c1029trrr_closed : every (GhostNGram.checkLocal c1029M c1029S 2) c1029trrr.values = true := by
  decide +kernel
theorem c1029trr_closed : every (GhostNGram.checkLocal c1029M c1029S 2) c1029trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2987831167919) c1029trrl c1029trrr (by decide +kernel) c1029trrl_closed c1029trrr_closed
theorem c1029tr_closed : every (GhostNGram.checkLocal c1029M c1029S 2) c1029tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2438114754014) c1029trl c1029trr (by decide +kernel) c1029trl_closed c1029trr_closed
theorem c1029t_closed : every (GhostNGram.checkLocal c1029M c1029S 2) c1029t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 361910) c1029tl c1029tr (by decide +kernel) c1029tl_closed c1029tr_closed
noncomputable def c1029 : VerifiedNonhalting4 := ⟨c1029M,
  GhostNGram.check_neverHalts c1029M c1029S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1029t_closed)⟩
noncomputable def c1030M : Machine 4 := unpackMachine4 14274637487
noncomputable def c1030tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x47fa4ea4c239b8009d288e6e9d274a011f813a93000012aa62500000a55d180000000040011c8000100000000262500004a55d18
noncomputable def c1030tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x11ce93a65d0000014b8f40006a52e3d047204e997400000022810473a94af500078002970001e9d4a5c00004aba281
noncomputable def c1030tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 76370226132) c1030tll c1030tlr
noncomputable def c1030trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x36a52af2000a29553a8002ca554ea000c014abcb375013a4ca00229d4b9f4002800048acdd4000122b375693a4ca
noncomputable def c1030trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x8a74cfe70001a971f1e39b800254b8e6e9d4952c008ca55ca700012970c0c0088000ca70022295729c000005c7c7
noncomputable def c1030tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 10863363) c1030trl c1030trr
noncomputable def c1030t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2281713253) c1030tl c1030tr
noncomputable def c1030S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x1a4e809d4a5514aa9d4b52900524e9200240010000), (unpackWindows 4 3 5 0x4731cdc0088000), c1030t⟩
theorem c1030tll_closed : every (GhostNGram.checkLocal c1030M c1030S 2) c1030tll.values = true := by
  decide +kernel
theorem c1030tlr_closed : every (GhostNGram.checkLocal c1030M c1030S 2) c1030tlr.values = true := by
  decide +kernel
theorem c1030tl_closed : every (GhostNGram.checkLocal c1030M c1030S 2) c1030tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 76370226132) c1030tll c1030tlr (by decide +kernel) c1030tll_closed c1030tlr_closed
theorem c1030trl_closed : every (GhostNGram.checkLocal c1030M c1030S 2) c1030trl.values = true := by
  decide +kernel
theorem c1030trr_closed : every (GhostNGram.checkLocal c1030M c1030S 2) c1030trr.values = true := by
  decide +kernel
theorem c1030tr_closed : every (GhostNGram.checkLocal c1030M c1030S 2) c1030tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 10863363) c1030trl c1030trr (by decide +kernel) c1030trl_closed c1030trr_closed
theorem c1030t_closed : every (GhostNGram.checkLocal c1030M c1030S 2) c1030t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2281713253) c1030tl c1030tr (by decide +kernel) c1030tl_closed c1030tr_closed
noncomputable def c1030 : VerifiedNonhalting4 := ⟨c1030M,
  GhostNGram.check_neverHalts c1030M c1030S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1030t_closed)⟩
noncomputable def c1031M : Machine 4 := unpackMachine4 15234637487
noncomputable def c1031tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf3100034f0fc03ff00031fc00003c00000030003c00000fc
noncomputable def c1031tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f03f0cffc003f0c0fcf03f003c833f23c037f00d0c0c80033
noncomputable def c1031t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12301) c1031tl c1031tr
noncomputable def c1031S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c1031t⟩
theorem c1031tl_closed : every (GhostNGram.checkLocal c1031M c1031S 2) c1031tl.values = true := by
  decide +kernel
theorem c1031tr_closed : every (GhostNGram.checkLocal c1031M c1031S 2) c1031tr.values = true := by
  decide +kernel
theorem c1031t_closed : every (GhostNGram.checkLocal c1031M c1031S 2) c1031t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12301) c1031tl c1031tr (by decide +kernel) c1031tl_closed c1031tr_closed
noncomputable def c1031 : VerifiedNonhalting4 := ⟨c1031M,
  GhostNGram.check_neverHalts c1031M c1031S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1031t_closed)⟩
noncomputable def c1032M : Machine 4 := unpackMachine4 14082693487
noncomputable def c1032t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc3f30f4c3203f0000f000031
noncomputable def c1032S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1032t⟩
theorem c1032t_closed : every (GhostNGram.checkLocal c1032M c1032S 1) c1032t.values = true := by
  decide +kernel
noncomputable def c1032 : VerifiedNonhalting4 := ⟨c1032M,
  GhostNGram.check_neverHalts c1032M c1032S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1032t_closed)⟩
noncomputable def c1033M : Machine 4 := unpackMachine4 14089101487
noncomputable def c1033tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c3dc0f4c3d3fc43f1cfc7ff133c4031c0c40fc0003c00c3f3cf1
noncomputable def c1033tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xff38c3ff33bc0e3338fcefff73fd3ff7cfdc3f4cfd0ff4c32
noncomputable def c1033t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c1033tl c1033tr
noncomputable def c1033S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1033t⟩
theorem c1033tl_closed : every (GhostNGram.checkLocal c1033M c1033S 1) c1033tl.values = true := by
  decide +kernel
theorem c1033tr_closed : every (GhostNGram.checkLocal c1033M c1033S 1) c1033tr.values = true := by
  decide +kernel
theorem c1033t_closed : every (GhostNGram.checkLocal c1033M c1033S 1) c1033t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c1033tl c1033tr (by decide +kernel) c1033tl_closed c1033tr_closed
noncomputable def c1033 : VerifiedNonhalting4 := ⟨c1033M,
  GhostNGram.check_neverHalts c1033M c1033S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1033t_closed)⟩
noncomputable def c1034M : Machine 4 := unpackMachine4 14121101487
noncomputable def c1034tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f4c3df0f40310003c0003f03f1
noncomputable def c1034tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fccfe3ffbffdf3f43fd3ff4c32
noncomputable def c1034t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1034tl c1034tr
noncomputable def c1034S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1034t⟩
theorem c1034tl_closed : every (GhostNGram.checkLocal c1034M c1034S 1) c1034tl.values = true := by
  decide +kernel
theorem c1034tr_closed : every (GhostNGram.checkLocal c1034M c1034S 1) c1034tr.values = true := by
  decide +kernel
theorem c1034t_closed : every (GhostNGram.checkLocal c1034M c1034S 1) c1034t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1034tl c1034tr (by decide +kernel) c1034tl_closed c1034tr_closed
noncomputable def c1034 : VerifiedNonhalting4 := ⟨c1034M,
  GhostNGram.check_neverHalts c1034M c1034S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1034t_closed)⟩
noncomputable def c1035M : Machine 4 := unpackMachine4 14124301487
noncomputable def c1035tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33f7cfd30f7c3d03f7cfc00c40fc0003c0033f03f1
noncomputable def c1035tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3ff0ffcfe3ffbffef0cbc3e3ff7ffd30c8cfe
noncomputable def c1035t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c1035tl c1035tr
noncomputable def c1035S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1035t⟩
theorem c1035tl_closed : every (GhostNGram.checkLocal c1035M c1035S 1) c1035tl.values = true := by
  decide +kernel
theorem c1035tr_closed : every (GhostNGram.checkLocal c1035M c1035S 1) c1035tr.values = true := by
  decide +kernel
theorem c1035t_closed : every (GhostNGram.checkLocal c1035M c1035S 1) c1035t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c1035tl c1035tr (by decide +kernel) c1035tl_closed c1035tr_closed
noncomputable def c1035 : VerifiedNonhalting4 := ⟨c1035M,
  GhostNGram.check_neverHalts c1035M c1035S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1035t_closed)⟩
noncomputable def c1036M : Machine 4 := unpackMachine4 14140301487
noncomputable def c1036tll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 15 0x85016d97c00a17551b65f84d85d545d35e13614cd174d7008853347dd5c02214cd1f75784d8533400f6e1551647000000002cf140000111cb3c5000005511c200000000000080003db000002007dd5c0000202174d700000820
noncomputable def c1036tlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 14 0x7574c884d857597dd2213615d65f740008857535d30002215d7574c0008857535d32213615d5d35e1361353574d700884d4d7dd5c02213534000000284d3d00000284d140400003613450100002136134f5f75784d84d4d
noncomputable def c1036tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 1148224769) c1036tll c1036tlr
noncomputable def c1036trl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 14 0x285544580000361551160001400002c28f6d93613617d0000215511c0800055511cb0a6d97e136135d4000f3613616d6d97c022135d403db84d84d657574cd84d857597dd3613615d0003c000285b4f6d92213617d
noncomputable def c1036trr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 14 0x7574cd84d5e1d97dd3613578765f74884d5e1d35d3221357877574c884d5e1d35d3361357874d74c00085e1cf6d936155f4765f7400025e1c000f5511db2f00016136154d8000f00001b2f3db6428557d1dd5d300021787
noncomputable def c1036tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 21477479734) c1036trl c1036trr
noncomputable def c1036t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 340656238322013) c1036tl c1036tr
noncomputable def c1036S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 6 0x84d84022100284d8550a156155136134884d000215447000080000), (unpackWindows 10 3 6 0x6d97d97dd00f6cf6d97dd5d74d77574d35d30003c0000), c1036t⟩
theorem c1036tll_closed : every (GhostNGram.checkLocal c1036M c1036S 2) c1036tll.values = true := by
  decide +kernel
theorem c1036tlr_closed : every (GhostNGram.checkLocal c1036M c1036S 2) c1036tlr.values = true := by
  decide +kernel
theorem c1036tl_closed : every (GhostNGram.checkLocal c1036M c1036S 2) c1036tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 1148224769) c1036tll c1036tlr (by decide +kernel) c1036tll_closed c1036tlr_closed
theorem c1036trl_closed : every (GhostNGram.checkLocal c1036M c1036S 2) c1036trl.values = true := by
  decide +kernel
theorem c1036trr_closed : every (GhostNGram.checkLocal c1036M c1036S 2) c1036trr.values = true := by
  decide +kernel
theorem c1036tr_closed : every (GhostNGram.checkLocal c1036M c1036S 2) c1036tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 21477479734) c1036trl c1036trr (by decide +kernel) c1036trl_closed c1036trr_closed
theorem c1036t_closed : every (GhostNGram.checkLocal c1036M c1036S 2) c1036t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 340656238322013) c1036tl c1036tr (by decide +kernel) c1036tl_closed c1036tr_closed
noncomputable def c1036 : VerifiedNonhalting4 := ⟨c1036M,
  GhostNGram.check_neverHalts c1036M c1036S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1036t_closed)⟩
noncomputable def c1037M : Machine 4 := unpackMachine4 14101909487
noncomputable def c1037t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30fcf3f3cc8f3d30c80ce00c7cc003f03000003c00fc00c3d
noncomputable def c1037S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1037t⟩
theorem c1037t_closed : every (GhostNGram.checkLocal c1037M c1037S 1) c1037t.values = true := by
  decide +kernel
noncomputable def c1037 : VerifiedNonhalting4 := ⟨c1037M,
  GhostNGram.check_neverHalts c1037M c1037S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1037t_closed)⟩
noncomputable def c1038M : Machine 4 := unpackMachine4 14121109487
noncomputable def c1038t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fcc3203f80310003c0003f0c3d
noncomputable def c1038S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1038t⟩
theorem c1038t_closed : every (GhostNGram.checkLocal c1038M c1038S 1) c1038t.values = true := by
  decide +kernel
noncomputable def c1038 : VerifiedNonhalting4 := ⟨c1038M,
  GhostNGram.check_neverHalts c1038M c1038S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1038t_closed)⟩
noncomputable def c1039M : Machine 4 := unpackMachine4 14124309487
noncomputable def c1039tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0f403130f4cfc0003c0003f3cfc
noncomputable def c1039tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0ffcfe30fc0fef0c8c3ef0f8cfe
noncomputable def c1039t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c1039tl c1039tr
noncomputable def c1039S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c1039t⟩
theorem c1039tl_closed : every (GhostNGram.checkLocal c1039M c1039S 1) c1039tl.values = true := by
  decide +kernel
theorem c1039tr_closed : every (GhostNGram.checkLocal c1039M c1039S 1) c1039tr.values = true := by
  decide +kernel
theorem c1039t_closed : every (GhostNGram.checkLocal c1039M c1039S 1) c1039t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c1039tl c1039tr (by decide +kernel) c1039tl_closed c1039tr_closed
noncomputable def c1039 : VerifiedNonhalting4 := ⟨c1039M,
  GhostNGram.check_neverHalts c1039M c1039S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1039t_closed)⟩
noncomputable def c1040M : Machine 4 := unpackMachine4 14127509487
noncomputable def c1040t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fcc3203f80310003c0003f0c3d
noncomputable def c1040S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1040t⟩
theorem c1040t_closed : every (GhostNGram.checkLocal c1040M c1040S 1) c1040t.values = true := by
  decide +kernel
noncomputable def c1040 : VerifiedNonhalting4 := ⟨c1040M,
  GhostNGram.check_neverHalts c1040M c1040S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1040t_closed)⟩
noncomputable def c1041M : Machine 4 := unpackMachine4 14137109487
noncomputable def c1041tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xbd6601773b2f59f5bdcec9e660001082799811dcb49e67d6f72d0000000b794000113ade500006e27100000000004000fb80001009e6600010200fbf771a9c
noncomputable def c1041tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x7deadeb7b36b3cb7adecd7dea8eb7b36b3ca3adecdccf28eb7b3400037bb895acf20023b3400037ad28100011388a040000bad28100002eee25733c8008ecd
noncomputable def c1041tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 8833) c1041tll c1041tlr
noncomputable def c1041trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xbd660475b9a799811d6e600000175af800075bd6be03efd6f5b58002ee2758a000a01776d80007771382001e000bb74007b7adedd000a0001628002f5bddb6
noncomputable def c1041trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2b3cb7ad9f7ccf2deb67df33c80089f7acf28eb67df33ca3ad9f77dea2eee71df7ab7bb9c79e67d6f5b980078000baf001fb89eebeb3c80029f7
noncomputable def c1041tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3253963839206) c1041trl c1041trr
noncomputable def c1041t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3520992042701) c1041tl c1041tr
noncomputable def c1041S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0xeb7a047402eb7bb1777ddc5bd6a3ad0011b89c0010000), (unpackWindows 8 3 5 0xccf359e40fbbef59e677acc0078000), c1041t⟩
theorem c1041tll_closed : every (GhostNGram.checkLocal c1041M c1041S 2) c1041tll.values = true := by
  decide +kernel
theorem c1041tlr_closed : every (GhostNGram.checkLocal c1041M c1041S 2) c1041tlr.values = true := by
  decide +kernel
theorem c1041tl_closed : every (GhostNGram.checkLocal c1041M c1041S 2) c1041tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 8833) c1041tll c1041tlr (by decide +kernel) c1041tll_closed c1041tlr_closed
theorem c1041trl_closed : every (GhostNGram.checkLocal c1041M c1041S 2) c1041trl.values = true := by
  decide +kernel
theorem c1041trr_closed : every (GhostNGram.checkLocal c1041M c1041S 2) c1041trr.values = true := by
  decide +kernel
theorem c1041tr_closed : every (GhostNGram.checkLocal c1041M c1041S 2) c1041tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3253963839206) c1041trl c1041trr (by decide +kernel) c1041trl_closed c1041trr_closed
theorem c1041t_closed : every (GhostNGram.checkLocal c1041M c1041S 2) c1041t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3520992042701) c1041tl c1041tr (by decide +kernel) c1041tl_closed c1041tr_closed
noncomputable def c1041 : VerifiedNonhalting4 := ⟨c1041M,
  GhostNGram.check_neverHalts c1041M c1041S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1041t_closed)⟩
noncomputable def c1042M : Machine 4 := unpackMachine4 14914717487
noncomputable def c1042tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3d33f3cfc00c7c3c0003c0030f00fc
noncomputable def c1042tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3fc0ff33fcc3f30cbc32f0cfc3f
noncomputable def c1042t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c1042tl c1042tr
noncomputable def c1042S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c1042t⟩
theorem c1042tl_closed : every (GhostNGram.checkLocal c1042M c1042S 1) c1042tl.values = true := by
  decide +kernel
theorem c1042tr_closed : every (GhostNGram.checkLocal c1042M c1042S 1) c1042tr.values = true := by
  decide +kernel
theorem c1042t_closed : every (GhostNGram.checkLocal c1042M c1042S 1) c1042t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c1042tl c1042tr (by decide +kernel) c1042tl_closed c1042tr_closed
noncomputable def c1042 : VerifiedNonhalting4 := ⟨c1042M,
  GhostNGram.check_neverHalts c1042M c1042S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1042t_closed)⟩
noncomputable def c1043M : Machine 4 := unpackMachine4 15170717487
noncomputable def c1043tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3d33f7cfc00c4c3df0f00fc0003c0030f0cfc
noncomputable def c1043tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffcff0ffcffff0fc0ff30cbc3330fccff
noncomputable def c1043t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c1043tl c1043tr
noncomputable def c1043S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1043t⟩
theorem c1043tl_closed : every (GhostNGram.checkLocal c1043M c1043S 1) c1043tl.values = true := by
  decide +kernel
theorem c1043tr_closed : every (GhostNGram.checkLocal c1043M c1043S 1) c1043tr.values = true := by
  decide +kernel
theorem c1043t_closed : every (GhostNGram.checkLocal c1043M c1043S 1) c1043t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c1043tl c1043tr (by decide +kernel) c1043tl_closed c1043tr_closed
noncomputable def c1043 : VerifiedNonhalting4 := ⟨c1043M,
  GhostNGram.check_neverHalts c1043M c1043S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1043t_closed)⟩
noncomputable def c1044M : Machine 4 := unpackMachine4 18114573487
noncomputable def c1044tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc4f313ff3ffc00c7cc003f30c000000c033003fc
noncomputable def c1044tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ffcfff00cc3ff0fcc3233cbf0d0c34f0dc0cbcf2
noncomputable def c1044t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16177) c1044tl c1044tr
noncomputable def c1044S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1044t⟩
theorem c1044tl_closed : every (GhostNGram.checkLocal c1044M c1044S 1) c1044tl.values = true := by
  decide +kernel
theorem c1044tr_closed : every (GhostNGram.checkLocal c1044M c1044S 1) c1044tr.values = true := by
  decide +kernel
theorem c1044t_closed : every (GhostNGram.checkLocal c1044M c1044S 1) c1044t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16177) c1044tl c1044tr (by decide +kernel) c1044tl_closed c1044tr_closed
noncomputable def c1044 : VerifiedNonhalting4 := ⟨c1044M,
  GhostNGram.check_neverHalts c1044M c1044S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1044t_closed)⟩
noncomputable def c1045M : Machine 4 := unpackMachine4 18114589487
noncomputable def c1045tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfc370320c340310cc4f0d03f0fc0ff03cc00000cc00f003fc
noncomputable def c1045tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffffffccff30ffc3ff3ff3f23fc8cf203cb0f20fcbc03
noncomputable def c1045t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c1045tl c1045tr
noncomputable def c1045S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1045t⟩
theorem c1045tl_closed : every (GhostNGram.checkLocal c1045M c1045S 1) c1045tl.values = true := by
  decide +kernel
theorem c1045tr_closed : every (GhostNGram.checkLocal c1045M c1045S 1) c1045tr.values = true := by
  decide +kernel
theorem c1045t_closed : every (GhostNGram.checkLocal c1045M c1045S 1) c1045t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c1045tl c1045tr (by decide +kernel) c1045tl_closed c1045tr_closed
noncomputable def c1045 : VerifiedNonhalting4 := ⟨c1045M,
  GhostNGram.check_neverHalts c1045M c1045S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1045t_closed)⟩
noncomputable def c1046M : Machine 4 := unpackMachine4 18114613487
noncomputable def c1046tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc3c3cf003fc03ff00fcc0000000c003c30033c0
noncomputable def c1046tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf0c83032f30c83f0d000c4330d03c37c032
noncomputable def c1046tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 252) c1046tll c1046tlr
noncomputable def c1046trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33fc8c3f2f0fc8ccf2f3cc8c0f2f03cbccf2
noncomputable def c1046trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf0fcff030c0fcf3033c00cfc030cc0c3f03
noncomputable def c1046tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 249842) c1046trl c1046trr
noncomputable def c1046t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246578) c1046tl c1046tr
noncomputable def c1046S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c1046t⟩
theorem c1046tll_closed : every (GhostNGram.checkLocal c1046M c1046S 2) c1046tll.values = true := by
  decide +kernel
theorem c1046tlr_closed : every (GhostNGram.checkLocal c1046M c1046S 2) c1046tlr.values = true := by
  decide +kernel
theorem c1046tl_closed : every (GhostNGram.checkLocal c1046M c1046S 2) c1046tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 252) c1046tll c1046tlr (by decide +kernel) c1046tll_closed c1046tlr_closed
theorem c1046trl_closed : every (GhostNGram.checkLocal c1046M c1046S 2) c1046trl.values = true := by
  decide +kernel
theorem c1046trr_closed : every (GhostNGram.checkLocal c1046M c1046S 2) c1046trr.values = true := by
  decide +kernel
theorem c1046tr_closed : every (GhostNGram.checkLocal c1046M c1046S 2) c1046tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 249842) c1046trl c1046trr (by decide +kernel) c1046trl_closed c1046trr_closed
theorem c1046t_closed : every (GhostNGram.checkLocal c1046M c1046S 2) c1046t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246578) c1046tl c1046tr (by decide +kernel) c1046tl_closed c1046tr_closed
noncomputable def c1046 : VerifiedNonhalting4 := ⟨c1046M,
  GhostNGram.check_neverHalts c1046M c1046S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1046t_closed)⟩
noncomputable def c1047M : Machine 4 := unpackMachine4 18114621487
noncomputable def c1047tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3032f30c83f0d03034330df00c8ffc0003f0fcc000000f0c03cf000031
noncomputable def c1047tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc0fc3c3f3f00cf3033fc0fc3f2f3fcbc0f2f0ccbcf32f33c8f003
noncomputable def c1047t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15410) c1047tl c1047tr
noncomputable def c1047S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c1047t⟩
theorem c1047tl_closed : every (GhostNGram.checkLocal c1047M c1047S 2) c1047tl.values = true := by
  decide +kernel
theorem c1047tr_closed : every (GhostNGram.checkLocal c1047M c1047S 2) c1047tr.values = true := by
  decide +kernel
theorem c1047t_closed : every (GhostNGram.checkLocal c1047M c1047S 2) c1047t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15410) c1047tl c1047tr (by decide +kernel) c1047tl_closed c1047tr_closed
noncomputable def c1047 : VerifiedNonhalting4 := ⟨c1047M,
  GhostNGram.check_neverHalts c1047M c1047S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1047t_closed)⟩
noncomputable def c1048M : Machine 4 := unpackMachine4 18114653487
noncomputable def c1048t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf00cc3ffcf703230c80310cf7cc00000cc003f0f3d
noncomputable def c1048S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1048t⟩
theorem c1048t_closed : every (GhostNGram.checkLocal c1048M c1048S 1) c1048t.values = true := by
  decide +kernel
noncomputable def c1048 : VerifiedNonhalting4 := ⟨c1048M,
  GhostNGram.check_neverHalts c1048M c1048S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1048t_closed)⟩
noncomputable def c1049M : Machine 4 := unpackMachine4 18114669487
noncomputable def c1049tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cf7ffc00c433d03f03fc0000cc0f300ffc
noncomputable def c1049tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cff30ffc3f33ffcf2c0c8c3233cbc03
noncomputable def c1049t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16189) c1049tl c1049tr
noncomputable def c1049S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1049t⟩
theorem c1049tl_closed : every (GhostNGram.checkLocal c1049M c1049S 1) c1049tl.values = true := by
  decide +kernel
theorem c1049tr_closed : every (GhostNGram.checkLocal c1049M c1049S 1) c1049tr.values = true := by
  decide +kernel
theorem c1049t_closed : every (GhostNGram.checkLocal c1049M c1049S 1) c1049t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16189) c1049tl c1049tr (by decide +kernel) c1049tl_closed c1049tr_closed
noncomputable def c1049 : VerifiedNonhalting4 := ⟨c1049M,
  GhostNGram.check_neverHalts c1049M c1049S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1049t_closed)⟩
noncomputable def c1050M : Machine 4 := unpackMachine4 18447365487
noncomputable def c1050t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30ff003f00cc3200000fc00c4c0e
noncomputable def c1050S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1050t⟩
theorem c1050t_closed : every (GhostNGram.checkLocal c1050M c1050S 1) c1050t.values = true := by
  decide +kernel
noncomputable def c1050 : VerifiedNonhalting4 := ⟨c1050M,
  GhostNGram.check_neverHalts c1050M c1050S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1050t_closed)⟩
noncomputable def c1051M : Machine 4 := unpackMachine4 18453765487
noncomputable def c1051t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30fcc0e300fc0300c4c32000003c03f000e
noncomputable def c1051S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1051t⟩
theorem c1051t_closed : every (GhostNGram.checkLocal c1051M c1051S 1) c1051t.values = true := by
  decide +kernel
noncomputable def c1051 : VerifiedNonhalting4 := ⟨c1051M,
  GhostNGram.check_neverHalts c1051M c1051S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1051t_closed)⟩
noncomputable def c1052M : Machine 4 := unpackMachine4 18460165487
noncomputable def c1052t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x33fcc3ff0ffc0e0038c0ef00cc320cc40320ff000003000fc00c4cf2
noncomputable def c1052S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1052t⟩
theorem c1052t_closed : every (GhostNGram.checkLocal c1052M c1052S 1) c1052t.values = true := by
  decide +kernel
noncomputable def c1052 : VerifiedNonhalting4 := ⟨c1052M,
  GhostNGram.check_neverHalts c1052M c1052S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1052t_closed)⟩
noncomputable def c1053M : Machine 4 := unpackMachine4 18463365487
noncomputable def c1053tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf20cc403230c83fc00000c003f0031
noncomputable def c1053tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcff00fcc3ff0fcc03303bc0e000fc03
noncomputable def c1053t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 14) c1053tl c1053tr
noncomputable def c1053S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1053t⟩
theorem c1053tl_closed : every (GhostNGram.checkLocal c1053M c1053S 1) c1053tl.values = true := by
  decide +kernel
theorem c1053tr_closed : every (GhostNGram.checkLocal c1053M c1053S 1) c1053tr.values = true := by
  decide +kernel
theorem c1053t_closed : every (GhostNGram.checkLocal c1053M c1053S 1) c1053t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 14) c1053tl c1053tr (by decide +kernel) c1053tl_closed c1053tr_closed
noncomputable def c1053 : VerifiedNonhalting4 := ⟨c1053M,
  GhostNGram.check_neverHalts c1053M c1053S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1053t_closed)⟩
noncomputable def c1054M : Machine 4 := unpackMachine4 18485765487
noncomputable def c1054t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc3f30fbc0300c400003f0c32
noncomputable def c1054S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1054t⟩
theorem c1054t_closed : every (GhostNGram.checkLocal c1054M c1054S 1) c1054t.values = true := by
  decide +kernel
noncomputable def c1054 : VerifiedNonhalting4 := ⟨c1054M,
  GhostNGram.check_neverHalts c1054M c1054S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1054t_closed)⟩
noncomputable def c1055M : Machine 4 := unpackMachine4 18492165487
noncomputable def c1055tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30fbc3e33c83f23fc80310cc40fc00003c00ff0c32
noncomputable def c1055tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fffffff0fccfff3ffffef00c3fe33fbcfe3ff8c3f
noncomputable def c1055t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c1055tl c1055tr
noncomputable def c1055S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1055t⟩
theorem c1055tl_closed : every (GhostNGram.checkLocal c1055M c1055S 1) c1055tl.values = true := by
  decide +kernel
theorem c1055tr_closed : every (GhostNGram.checkLocal c1055M c1055S 1) c1055tr.values = true := by
  decide +kernel
theorem c1055t_closed : every (GhostNGram.checkLocal c1055M c1055S 1) c1055t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c1055tl c1055tr (by decide +kernel) c1055tl_closed c1055tr_closed
noncomputable def c1055 : VerifiedNonhalting4 := ⟨c1055M,
  GhostNGram.check_neverHalts c1055M c1055S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1055t_closed)⟩
noncomputable def c1056M : Machine 4 := unpackMachine4 18495365487
noncomputable def c1056t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffc0330fcc3200000fc00c4c3e
noncomputable def c1056S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1056t⟩
theorem c1056t_closed : every (GhostNGram.checkLocal c1056M c1056S 1) c1056t.values = true := by
  decide +kernel
noncomputable def c1056 : VerifiedNonhalting4 := ⟨c1056M,
  GhostNGram.check_neverHalts c1056M c1056S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1056t_closed)⟩
noncomputable def c1057M : Machine 4 := unpackMachine4 19010717487
noncomputable def c1057t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fffffff3ffc3f33fc3fff0cfcfd30c803100000fc33f4c3f
noncomputable def c1057S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1057t⟩
theorem c1057t_closed : every (GhostNGram.checkLocal c1057M c1057S 1) c1057t.values = true := by
  decide +kernel
noncomputable def c1057 : VerifiedNonhalting4 := ⟨c1057M,
  GhostNGram.check_neverHalts c1057M c1057S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1057t_closed)⟩
noncomputable def c1058M : Machine 4 := unpackMachine4 19084165487
noncomputable def c1058tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x331ccc40313ff3ffcc0c70fc0ff30c000000c003f33fc
noncomputable def c1058tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfff3fcc3ff33bc33f0ffcf2c038c32fcc403233c8cce
noncomputable def c1058t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3889) c1058tl c1058tr
noncomputable def c1058S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1058t⟩
theorem c1058tl_closed : every (GhostNGram.checkLocal c1058M c1058S 1) c1058tl.values = true := by
  decide +kernel
theorem c1058tr_closed : every (GhostNGram.checkLocal c1058M c1058S 1) c1058tr.values = true := by
  decide +kernel
theorem c1058t_closed : every (GhostNGram.checkLocal c1058M c1058S 1) c1058t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3889) c1058tl c1058tr (by decide +kernel) c1058tl_closed c1058tr_closed
noncomputable def c1058 : VerifiedNonhalting4 := ⟨c1058M,
  GhostNGram.check_neverHalts c1058M c1058S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1058t_closed)⟩
noncomputable def c1059M : Machine 4 := unpackMachine4 19093765487
noncomputable def c1059tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ce30c8f3233380fc00003000cf0031
noncomputable def c1059tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cffff330ffcf3f0cff3333ccff3
noncomputable def c1059t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4046) c1059tl c1059tr
noncomputable def c1059S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1059t⟩
theorem c1059tl_closed : every (GhostNGram.checkLocal c1059M c1059S 1) c1059tl.values = true := by
  decide +kernel
theorem c1059tr_closed : every (GhostNGram.checkLocal c1059M c1059S 1) c1059tr.values = true := by
  decide +kernel
theorem c1059t_closed : every (GhostNGram.checkLocal c1059M c1059S 1) c1059t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4046) c1059tl c1059tr (by decide +kernel) c1059tl_closed c1059tr_closed
noncomputable def c1059 : VerifiedNonhalting4 := ⟨c1059M,
  GhostNGram.check_neverHalts c1059M c1059S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1059t_closed)⟩
noncomputable def c1060M : Machine 4 := unpackMachine4 19100165487
noncomputable def c1060tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3c3bc0e0c3800e33c8ff23038c320cc40320ff000003000fc00c4f32
noncomputable def c1060tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffffcff3ffff3ff0fcf3f33ffff3fccfcf3ff38ccef338fcef0ccc3f
noncomputable def c1060t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16142) c1060tl c1060tr
noncomputable def c1060S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1060t⟩
theorem c1060tl_closed : every (GhostNGram.checkLocal c1060M c1060S 1) c1060tl.values = true := by
  decide +kernel
theorem c1060tr_closed : every (GhostNGram.checkLocal c1060M c1060S 1) c1060tr.values = true := by
  decide +kernel
theorem c1060t_closed : every (GhostNGram.checkLocal c1060M c1060S 1) c1060t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16142) c1060tl c1060tr (by decide +kernel) c1060tl_closed c1060tr_closed
noncomputable def c1060 : VerifiedNonhalting4 := ⟨c1060M,
  GhostNGram.check_neverHalts c1060M c1060S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1060t_closed)⟩
noncomputable def c1061M : Machine 4 := unpackMachine4 19103365487
noncomputable def c1061tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff383ce3f38cce33c8ff2f338f320cc4c320ff00000f000fc00c40f2
noncomputable def c1061tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ffff3fcffffcfc33f3cfccff30fcff3ffcccf30ccff33f3cfc3f
noncomputable def c1061t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15411) c1061tl c1061tr
noncomputable def c1061S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1061t⟩
theorem c1061tl_closed : every (GhostNGram.checkLocal c1061M c1061S 1) c1061tl.values = true := by
  decide +kernel
theorem c1061tr_closed : every (GhostNGram.checkLocal c1061M c1061S 1) c1061tr.values = true := by
  decide +kernel
theorem c1061t_closed : every (GhostNGram.checkLocal c1061M c1061S 1) c1061t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15411) c1061tl c1061tr (by decide +kernel) c1061tl_closed c1061tr_closed
noncomputable def c1061 : VerifiedNonhalting4 := ⟨c1061M,
  GhostNGram.check_neverHalts c1061M c1061S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1061t_closed)⟩
noncomputable def c1062M : Machine 4 := unpackMachine4 19125765487
noncomputable def c1062t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33ffcff30ffcfef0cfc3f30cbffc00c43fc00000fc3ff0cfe
noncomputable def c1062S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1062t⟩
theorem c1062t_closed : every (GhostNGram.checkLocal c1062M c1062S 1) c1062t.values = true := by
  decide +kernel
noncomputable def c1062 : VerifiedNonhalting4 := ⟨c1062M,
  GhostNGram.check_neverHalts c1062M c1062S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1062t_closed)⟩
noncomputable def c1063M : Machine 4 := unpackMachine4 19132165487
noncomputable def c1063tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff233f8c3233c83f20ff003100003c003f0331
noncomputable def c1063tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffccfff3fcffff0ccc3f0ff8ffefffbc3f
noncomputable def c1063t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15614) c1063tl c1063tr
noncomputable def c1063S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1063t⟩
theorem c1063tl_closed : every (GhostNGram.checkLocal c1063M c1063S 1) c1063tl.values = true := by
  decide +kernel
theorem c1063tr_closed : every (GhostNGram.checkLocal c1063M c1063S 1) c1063tr.values = true := by
  decide +kernel
theorem c1063t_closed : every (GhostNGram.checkLocal c1063M c1063S 1) c1063t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15614) c1063tl c1063tr (by decide +kernel) c1063tl_closed c1063tr_closed
noncomputable def c1063 : VerifiedNonhalting4 := ⟨c1063M,
  GhostNGram.check_neverHalts c1063M c1063S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1063t_closed)⟩
noncomputable def c1064M : Machine 4 := unpackMachine4 19135365487
noncomputable def c1064t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fffffff3ffc3f33fc3fff0cccfef3f803100000fc30c8c3f
noncomputable def c1064S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1064t⟩
theorem c1064t_closed : every (GhostNGram.checkLocal c1064M c1064S 1) c1064t.values = true := by
  decide +kernel
noncomputable def c1064 : VerifiedNonhalting4 := ⟨c1064M,
  GhostNGram.check_neverHalts c1064M c1064S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1064t_closed)⟩
noncomputable def c1065M : Machine 4 := unpackMachine4 21954573487
noncomputable def c1065tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc43fc00c403c00000c033000fc
noncomputable def c1065tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33fcc0330fcc3203343cdc0c8cf2
noncomputable def c1065t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 781) c1065tl c1065tr
noncomputable def c1065S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1065t⟩
theorem c1065tl_closed : every (GhostNGram.checkLocal c1065M c1065S 1) c1065tl.values = true := by
  decide +kernel
theorem c1065tr_closed : every (GhostNGram.checkLocal c1065M c1065S 1) c1065tr.values = true := by
  decide +kernel
theorem c1065t_closed : every (GhostNGram.checkLocal c1065M c1065S 1) c1065t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 781) c1065tl c1065tr (by decide +kernel) c1065tl_closed c1065tr_closed
noncomputable def c1065 : VerifiedNonhalting4 := ⟨c1065M,
  GhostNGram.check_neverHalts c1065M c1065S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1065t_closed)⟩
noncomputable def c1066M : Machine 4 := unpackMachine4 21954653487
noncomputable def c1066t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf00cc3fc0cbf3d03f4c320cf40fc00c7cc00000cc030f0f3d
noncomputable def c1066S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1066t⟩
theorem c1066t_closed : every (GhostNGram.checkLocal c1066M c1066S 1) c1066t.values = true := by
  decide +kernel
noncomputable def c1066 : VerifiedNonhalting4 := ⟨c1066M,
  GhostNGram.check_neverHalts c1066M c1066S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1066t_closed)⟩
noncomputable def c1067M : Machine 4 := unpackMachine4 22338653487
noncomputable def c1067t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fcc32f00c0310000c3c03f00fd
noncomputable def c1067S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1067t⟩
theorem c1067t_closed : every (GhostNGram.checkLocal c1067M c1067S 1) c1067t.values = true := by
  decide +kernel
noncomputable def c1067 : VerifiedNonhalting4 := ⟨c1067M,
  GhostNGram.check_neverHalts c1067M c1067S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1067t_closed)⟩
noncomputable def c1068M : Machine 4 := unpackMachine4 22978653487
noncomputable def c1068tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfdf3f003103f40fc0000c3cf0f0cfc
noncomputable def c1068tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cff30ffc3f33fcc320ff4ffdfff7c33
noncomputable def c1068t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c1068tl c1068tr
noncomputable def c1068S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1068t⟩
theorem c1068tl_closed : every (GhostNGram.checkLocal c1068M c1068S 1) c1068tl.values = true := by
  decide +kernel
theorem c1068tr_closed : every (GhostNGram.checkLocal c1068M c1068S 1) c1068tr.values = true := by
  decide +kernel
theorem c1068t_closed : every (GhostNGram.checkLocal c1068M c1068S 1) c1068t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c1068tl c1068tr (by decide +kernel) c1068tl_closed c1068tr_closed
noncomputable def c1068 : VerifiedNonhalting4 := ⟨c1068M,
  GhostNGram.check_neverHalts c1068M c1068S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1068t_closed)⟩
noncomputable def c1069M : Machine 4 := unpackMachine4 21807501487
noncomputable def c1069t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ffff0ffcff3ff8c3233f8c3f0ff40fd33f403100000fc0fc4ffd
noncomputable def c1069S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1069t⟩
theorem c1069t_closed : every (GhostNGram.checkLocal c1069M c1069S 1) c1069t.values = true := by
  decide +kernel
noncomputable def c1069 : VerifiedNonhalting4 := ⟨c1069M,
  GhostNGram.check_neverHalts c1069M c1069S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1069t_closed)⟩
noncomputable def c1070M : Machine 4 := unpackMachine4 21826717487
noncomputable def c1070t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc3f30c83c300c400003f00fd
noncomputable def c1070S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1070t⟩
theorem c1070t_closed : every (GhostNGram.checkLocal c1070M c1070S 1) c1070t.values = true := by
  decide +kernel
noncomputable def c1070 : VerifiedNonhalting4 := ⟨c1070M,
  GhostNGram.check_neverHalts c1070M c1070S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1070t_closed)⟩
noncomputable def c1071M : Machine 4 := unpackMachine4 23839365487
noncomputable def c1071t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3ff0380ce0ccccf100000fc00c4c32
noncomputable def c1071S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1071t⟩
theorem c1071t_closed : every (GhostNGram.checkLocal c1071M c1071S 1) c1071t.values = true := by
  decide +kernel
noncomputable def c1071 : VerifiedNonhalting4 := ⟨c1071M,
  GhostNGram.check_neverHalts c1071M c1071S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1071t_closed)⟩
noncomputable def c1072M : Machine 4 := unpackMachine4 23967365487
noncomputable def c1072tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xce3338cf23cc80f23fc80310cc40fc00003c00ff0c32
noncomputable def c1072tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffffffccff3cfff3ff3fcc3ff0fccf33f383333fcc33f
noncomputable def c1072t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 974) c1072tl c1072tr
noncomputable def c1072S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1072t⟩
theorem c1072tl_closed : every (GhostNGram.checkLocal c1072M c1072S 1) c1072tl.values = true := by
  decide +kernel
theorem c1072tr_closed : every (GhostNGram.checkLocal c1072M c1072S 1) c1072tr.values = true := by
  decide +kernel
theorem c1072t_closed : every (GhostNGram.checkLocal c1072M c1072S 1) c1072t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 974) c1072tl c1072tr (by decide +kernel) c1072tl_closed c1072tr_closed
noncomputable def c1072 : VerifiedNonhalting4 := ⟨c1072M,
  GhostNGram.check_neverHalts c1072M c1072S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1072t_closed)⟩
noncomputable def c1073M : Machine 4 := unpackMachine4 23653765487
noncomputable def c1073t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fc0fef00c0310000c3c03f0c32
noncomputable def c1073S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1073t⟩
theorem c1073t_closed : every (GhostNGram.checkLocal c1073M c1073S 1) c1073t.values = true := by
  decide +kernel
noncomputable def c1073 : VerifiedNonhalting4 := ⟨c1073M,
  GhostNGram.check_neverHalts c1073M c1073S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1073t_closed)⟩
noncomputable def c1074M : Machine 4 := unpackMachine4 24293765487
noncomputable def c1074tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfef3f003130c80fc0000c3cf0f0cfc
noncomputable def c1074tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cff30ffc3f33ffffef3f83fe3ffbc33
noncomputable def c1074t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c1074tl c1074tr
noncomputable def c1074S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1074t⟩
theorem c1074tl_closed : every (GhostNGram.checkLocal c1074M c1074S 1) c1074tl.values = true := by
  decide +kernel
theorem c1074tr_closed : every (GhostNGram.checkLocal c1074M c1074S 1) c1074tr.values = true := by
  decide +kernel
theorem c1074t_closed : every (GhostNGram.checkLocal c1074M c1074S 1) c1074t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c1074tl c1074tr (by decide +kernel) c1074tl_closed c1074tr_closed
noncomputable def c1074 : VerifiedNonhalting4 := ⟨c1074M,
  GhostNGram.check_neverHalts c1074M c1074S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1074t_closed)⟩
noncomputable def c1075M : Machine 4 := unpackMachine4 23096973487
noncomputable def c1075t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3f30c80fe33f83f100000fc00c43cd
noncomputable def c1075S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1075t⟩
theorem c1075t_closed : every (GhostNGram.checkLocal c1075M c1075S 1) c1075t.values = true := by
  decide +kernel
noncomputable def c1075 : VerifiedNonhalting4 := ⟨c1075M,
  GhostNGram.check_neverHalts c1075M c1075S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1075t_closed)⟩
noncomputable def c1076M : Machine 4 := unpackMachine4 23097053487
noncomputable def c1076t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3ff0fcc3203f8cfe00c43f100000fc33f03fd
noncomputable def c1076S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1076t⟩
theorem c1076t_closed : every (GhostNGram.checkLocal c1076M c1076S 1) c1076t.values = true := by
  decide +kernel
noncomputable def c1076 : VerifiedNonhalting4 := ⟨c1076M,
  GhostNGram.check_neverHalts c1076M c1076S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1076t_closed)⟩
noncomputable def c1077M : Machine 4 := unpackMachine4 23167365487
noncomputable def c1077t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc3f03f83c300c400003f0c32
noncomputable def c1077S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1077t⟩
theorem c1077t_closed : every (GhostNGram.checkLocal c1077M c1077S 1) c1077t.values = true := by
  decide +kernel
noncomputable def c1077 : VerifiedNonhalting4 := ⟨c1077M,
  GhostNGram.check_neverHalts c1077M c1077S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1077t_closed)⟩
noncomputable def c1078M : Machine 4 := unpackMachine4 23807365487
noncomputable def c1078tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfc8ff20cc4c3233c83fc3ff00fc00003c033f0031
noncomputable def c1078tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffccfff3fc3ff0fccc3f33f83fe3ffbc3f
noncomputable def c1078t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c1078tl c1078tr
noncomputable def c1078S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1078t⟩
theorem c1078tl_closed : every (GhostNGram.checkLocal c1078M c1078S 1) c1078tl.values = true := by
  decide +kernel
theorem c1078tr_closed : every (GhostNGram.checkLocal c1078M c1078S 1) c1078tr.values = true := by
  decide +kernel
theorem c1078t_closed : every (GhostNGram.checkLocal c1078M c1078S 1) c1078t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c1078tl c1078tr (by decide +kernel) c1078tl_closed c1078tr_closed
noncomputable def c1078 : VerifiedNonhalting4 := ⟨c1078M,
  GhostNGram.check_neverHalts c1078M c1078S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1078t_closed)⟩
noncomputable def c1079M : Machine 4 := unpackMachine4 24450573487
noncomputable def c1079t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3fcc3f03ff3c3300c3c33f0f0cdc0c40cdc3f000000f00fc00c4c32
noncomputable def c1079S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1079t⟩
theorem c1079t_closed : every (GhostNGram.checkLocal c1079M c1079S 1) c1079t.values = true := by
  decide +kernel
noncomputable def c1079 : VerifiedNonhalting4 := ⟨c1079M,
  GhostNGram.check_neverHalts c1079M c1079S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1079t_closed)⟩
noncomputable def c1080M : Machine 4 := unpackMachine4 24450581487
noncomputable def c1080t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff30c83c330fc00d00000fc00c40cd
noncomputable def c1080S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1080t⟩
theorem c1080t_closed : every (GhostNGram.checkLocal c1080M c1080S 1) c1080t.values = true := by
  decide +kernel
noncomputable def c1080 : VerifiedNonhalting4 := ⟨c1080M,
  GhostNGram.check_neverHalts c1080M c1080S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1080t_closed)⟩
noncomputable def c1081M : Machine 4 := unpackMachine4 24450597487
noncomputable def c1081t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30fc0ff030c3c300fc0cd30c803100000fc0034003
noncomputable def c1081S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1081t⟩
theorem c1081t_closed : every (GhostNGram.checkLocal c1081M c1081S 1) c1081t.values = true := by
  decide +kernel
noncomputable def c1081 : VerifiedNonhalting4 := ⟨c1081M,
  GhostNGram.check_neverHalts c1081M c1081S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1081t_closed)⟩
noncomputable def c1082M : Machine 4 := unpackMachine4 24450653487
noncomputable def c1082tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3f703103f70fc0000c3c03f0031
noncomputable def c1082tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3fcc3f03fcfc3f00c3c3cf0ffc3
noncomputable def c1082t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c1082tl c1082tr
noncomputable def c1082S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1082t⟩
theorem c1082tl_closed : every (GhostNGram.checkLocal c1082M c1082S 1) c1082tl.values = true := by
  decide +kernel
theorem c1082tr_closed : every (GhostNGram.checkLocal c1082M c1082S 1) c1082tr.values = true := by
  decide +kernel
theorem c1082t_closed : every (GhostNGram.checkLocal c1082M c1082S 1) c1082t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c1082tl c1082tr (by decide +kernel) c1082tl_closed c1082tr_closed
noncomputable def c1082 : VerifiedNonhalting4 := ⟨c1082M,
  GhostNGram.check_neverHalts c1082M c1082S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1082t_closed)⟩
noncomputable def c1083M : Machine 4 := unpackMachine4 24450661487
noncomputable def c1083tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3f43fdf0f40fd33f4031f0c4cfc00000fcf3f0c3d
noncomputable def c1083tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ffffff33ffcff0ffcc3ff0ffc32fff4c320f0c0ff
noncomputable def c1083t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c1083tl c1083tr
noncomputable def c1083S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1083t⟩
theorem c1083tl_closed : every (GhostNGram.checkLocal c1083M c1083S 1) c1083tl.values = true := by
  decide +kernel
theorem c1083tr_closed : every (GhostNGram.checkLocal c1083M c1083S 1) c1083tr.values = true := by
  decide +kernel
theorem c1083t_closed : every (GhostNGram.checkLocal c1083M c1083S 1) c1083t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c1083tl c1083tr (by decide +kernel) c1083tl_closed c1083tr_closed
noncomputable def c1083 : VerifiedNonhalting4 := ⟨c1083M,
  GhostNGram.check_neverHalts c1083M c1083S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1083t_closed)⟩
noncomputable def c1084M : Machine 4 := unpackMachine4 24450677487
noncomputable def c1084t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc3c330fc0fd00000fc00c4c32
noncomputable def c1084S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1084t⟩
theorem c1084t_closed : every (GhostNGram.checkLocal c1084M c1084S 1) c1084t.values = true := by
  decide +kernel
noncomputable def c1084 : VerifiedNonhalting4 := ⟨c1084M,
  GhostNGram.check_neverHalts c1084M c1084S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1084t_closed)⟩
noncomputable def c1085M : Machine 4 := unpackMachine4 24559365487
noncomputable def c1085t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc3c330fcc3200000fc00c40fe
noncomputable def c1085S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1085t⟩
theorem c1085t_closed : every (GhostNGram.checkLocal c1085M c1085S 1) c1085t.values = true := by
  decide +kernel
noncomputable def c1085 : VerifiedNonhalting4 := ⟨c1085M,
  GhostNGram.check_neverHalts c1085M c1085S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1085t_closed)⟩
noncomputable def c1086M : Machine 4 := unpackMachine4 25026565487
noncomputable def c1086t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fff0ffcfff33ffc3f03ffcff0fcc03130c8cfc00000fc3ff0c3f
noncomputable def c1086S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1086t⟩
theorem c1086t_closed : every (GhostNGram.checkLocal c1086M c1086S 1) c1086t.values = true := by
  decide +kernel
noncomputable def c1086 : VerifiedNonhalting4 := ⟨c1086M,
  GhostNGram.check_neverHalts c1086M c1086S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1086t_closed)⟩
noncomputable def c1087M : Machine 4 := unpackMachine4 25090573487
noncomputable def c1087tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc323f37fcd3337031f0c7ccdcff0cfcf3f00fc000303cc3f0031
noncomputable def c1087tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fffcffcffff3ff0ff33fc3fff0ffff330ff3f330cc3f33fcc0ff
noncomputable def c1087t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c1087tl c1087tr
noncomputable def c1087S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1087t⟩
theorem c1087tl_closed : every (GhostNGram.checkLocal c1087M c1087S 1) c1087tl.values = true := by
  decide +kernel
theorem c1087tr_closed : every (GhostNGram.checkLocal c1087M c1087S 1) c1087tr.values = true := by
  decide +kernel
theorem c1087t_closed : every (GhostNGram.checkLocal c1087M c1087S 1) c1087t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c1087tl c1087tr (by decide +kernel) c1087tl_closed c1087tr_closed
noncomputable def c1087 : VerifiedNonhalting4 := ⟨c1087M,
  GhostNGram.check_neverHalts c1087M c1087S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1087t_closed)⟩
noncomputable def c1088M : Machine 4 := unpackMachine4 25090581487
noncomputable def c1088t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3fcc3f03fcff30fcf3f3ffcfccdc034ccd00c400003f30fcc0c4c32
noncomputable def c1088S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1088t⟩
theorem c1088t_closed : every (GhostNGram.checkLocal c1088M c1088S 1) c1088t.values = true := by
  decide +kernel
noncomputable def c1088 : VerifiedNonhalting4 := ⟨c1088M,
  GhostNGram.check_neverHalts c1088M c1088S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1088t_closed)⟩
noncomputable def c1089M : Machine 4 := unpackMachine4 25090597487
noncomputable def c1089tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0ccc32f0c8fcd3337ccdff34c3100c703133f000003f30fcf3f3c0d
noncomputable def c1089tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffff3ff3fffcffc3fccff0fffc3fc0fcc3f3fcfcf30fcf3f3ffcc0ff
noncomputable def c1089t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3315) c1089tl c1089tr
noncomputable def c1089S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1089t⟩
theorem c1089tl_closed : every (GhostNGram.checkLocal c1089M c1089S 1) c1089tl.values = true := by
  decide +kernel
theorem c1089tr_closed : every (GhostNGram.checkLocal c1089M c1089S 1) c1089tr.values = true := by
  decide +kernel
theorem c1089t_closed : every (GhostNGram.checkLocal c1089M c1089S 1) c1089t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3315) c1089tl c1089tr (by decide +kernel) c1089tl_closed c1089tr_closed
noncomputable def c1089 : VerifiedNonhalting4 := ⟨c1089M,
  GhostNGram.check_neverHalts c1089M c1089S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1089t_closed)⟩
noncomputable def c1090M : Machine 4 := unpackMachine4 25090613487
noncomputable def c1090tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff37ccd3f37c0d00c7c313334cfcfcf00fc0cf000030f3c3c3cf3cfc
noncomputable def c1090tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fff0ffcfff33ffc3f03ffcffffcc3f33fcccf3f0cbc33f3ccc3f
noncomputable def c1090t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c1090tl c1090tr
noncomputable def c1090S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1090t⟩
theorem c1090tl_closed : every (GhostNGram.checkLocal c1090M c1090S 1) c1090tl.values = true := by
  decide +kernel
theorem c1090tr_closed : every (GhostNGram.checkLocal c1090M c1090S 1) c1090tr.values = true := by
  decide +kernel
theorem c1090t_closed : every (GhostNGram.checkLocal c1090M c1090S 1) c1090t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c1090tl c1090tr (by decide +kernel) c1090tl_closed c1090tr_closed
noncomputable def c1090 : VerifiedNonhalting4 := ⟨c1090M,
  GhostNGram.check_neverHalts c1090M c1090S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1090t_closed)⟩
noncomputable def c1091M : Machine 4 := unpackMachine4 25090653487
noncomputable def c1091tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffd30c8031f0c4cfd33f3cfc0003c3c03f3ffc
noncomputable def c1091tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffcff0ffcffff0fc0fff0cc3f330fccff
noncomputable def c1091t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c1091tl c1091tr
noncomputable def c1091S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1091t⟩
theorem c1091tl_closed : every (GhostNGram.checkLocal c1091M c1091S 1) c1091tl.values = true := by
  decide +kernel
theorem c1091tr_closed : every (GhostNGram.checkLocal c1091M c1091S 1) c1091tr.values = true := by
  decide +kernel
theorem c1091t_closed : every (GhostNGram.checkLocal c1091M c1091S 1) c1091t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c1091tl c1091tr (by decide +kernel) c1091tl_closed c1091tr_closed
noncomputable def c1091 : VerifiedNonhalting4 := ⟨c1091M,
  GhostNGram.check_neverHalts c1091M c1091S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1091t_closed)⟩
noncomputable def c1092M : Machine 4 := unpackMachine4 25090661487
noncomputable def c1092tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffdfff7c3d33f7cfdf3f003100000fc33f3c31
noncomputable def c1092tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffcff0ffcffff0fc0fff0c83f330fccff
noncomputable def c1092t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c1092tl c1092tr
noncomputable def c1092S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1092t⟩
theorem c1092tl_closed : every (GhostNGram.checkLocal c1092M c1092S 1) c1092tl.values = true := by
  decide +kernel
theorem c1092tr_closed : every (GhostNGram.checkLocal c1092M c1092S 1) c1092tr.values = true := by
  decide +kernel
theorem c1092t_closed : every (GhostNGram.checkLocal c1092M c1092S 1) c1092t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c1092tl c1092tr (by decide +kernel) c1092tl_closed c1092tr_closed
noncomputable def c1092 : VerifiedNonhalting4 := ⟨c1092M,
  GhostNGram.check_neverHalts c1092M c1092S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1092t_closed)⟩
noncomputable def c1093M : Machine 4 := unpackMachine4 25090677487
noncomputable def c1093t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fff0ffcfff33ffc3f03ffcff0fccffd30c803100000fc33f4c3f
noncomputable def c1093S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1093t⟩
theorem c1093t_closed : every (GhostNGram.checkLocal c1093M c1093S 1) c1093t.values = true := by
  decide +kernel
noncomputable def c1093 : VerifiedNonhalting4 := ⟨c1093M,
  GhostNGram.check_neverHalts c1093M c1093S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1093t_closed)⟩
noncomputable def c1094M : Machine 4 := unpackMachine4 25164165487
noncomputable def c1094tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x31c0c73fc3ff3ffc03f30fc00000c0c3003fc
noncomputable def c1094tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3bcf23fcbff200c8c32ccc4f31fcc4cf2
noncomputable def c1094tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c1094tll c1094tlr
noncomputable def c1094trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfccfceff383f3f3383ce033b0ce333b3ce
noncomputable def c1094trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffc3ffcffcfffc3fccffffccc3f03ffcff
noncomputable def c1094tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4083) c1094trl c1094trr
noncomputable def c1094t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12302) c1094tl c1094tr
noncomputable def c1094S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1094t⟩
theorem c1094tll_closed : every (GhostNGram.checkLocal c1094M c1094S 1) c1094tll.values = true := by
  decide +kernel
theorem c1094tlr_closed : every (GhostNGram.checkLocal c1094M c1094S 1) c1094tlr.values = true := by
  decide +kernel
theorem c1094tl_closed : every (GhostNGram.checkLocal c1094M c1094S 1) c1094tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c1094tll c1094tlr (by decide +kernel) c1094tll_closed c1094tlr_closed
theorem c1094trl_closed : every (GhostNGram.checkLocal c1094M c1094S 1) c1094trl.values = true := by
  decide +kernel
theorem c1094trr_closed : every (GhostNGram.checkLocal c1094M c1094S 1) c1094trr.values = true := by
  decide +kernel
theorem c1094tr_closed : every (GhostNGram.checkLocal c1094M c1094S 1) c1094tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4083) c1094trl c1094trr (by decide +kernel) c1094trl_closed c1094trr_closed
theorem c1094t_closed : every (GhostNGram.checkLocal c1094M c1094S 1) c1094t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12302) c1094tl c1094tr (by decide +kernel) c1094tl_closed c1094tr_closed
noncomputable def c1094 : VerifiedNonhalting4 := ⟨c1094M,
  GhostNGram.check_neverHalts c1094M c1094S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1094t_closed)⟩
noncomputable def c1095M : Machine 4 := unpackMachine4 25189765487
noncomputable def c1095tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f803130cbc3233f3cfc0003c3c03f3ffc
noncomputable def c1095tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffcff0ffcffff0fc0fff0cc3f330fccff
noncomputable def c1095t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4094) c1095tl c1095tr
noncomputable def c1095S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1095t⟩
theorem c1095tl_closed : every (GhostNGram.checkLocal c1095M c1095S 1) c1095tl.values = true := by
  decide +kernel
theorem c1095tr_closed : every (GhostNGram.checkLocal c1095M c1095S 1) c1095tr.values = true := by
  decide +kernel
theorem c1095t_closed : every (GhostNGram.checkLocal c1095M c1095S 1) c1095t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4094) c1095tl c1095tr (by decide +kernel) c1095tl_closed c1095tr_closed
noncomputable def c1095 : VerifiedNonhalting4 := ⟨c1095M,
  GhostNGram.check_neverHalts c1095M c1095S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1095t_closed)⟩
noncomputable def c1096M : Machine 4 := unpackMachine4 25445765487
noncomputable def c1096tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfcc0ff30c0c833fe0fff8fffc000c4f0fc0000000fc3cff00ff1
noncomputable def c1096tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xffffffffff3ff03ffc3ffffc3fc33fffc0fc00ff3c3fcf3ff
noncomputable def c1096t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12351) c1096tl c1096tr
noncomputable def c1096S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c1096t⟩
theorem c1096tl_closed : every (GhostNGram.checkLocal c1096M c1096S 2) c1096tl.values = true := by
  decide +kernel
theorem c1096tr_closed : every (GhostNGram.checkLocal c1096M c1096S 2) c1096tr.values = true := by
  decide +kernel
theorem c1096t_closed : every (GhostNGram.checkLocal c1096M c1096S 2) c1096t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12351) c1096tl c1096tr (by decide +kernel) c1096tl_closed c1096tr_closed
noncomputable def c1096 : VerifiedNonhalting4 := ⟨c1096M,
  GhostNGram.check_neverHalts c1096M c1096S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1096t_closed)⟩
noncomputable def c1097M : Machine 4 := unpackMachine4 25452165487
noncomputable def c1097tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfef3f8c32f0cbc3ef3f003100000fc33f03f1
noncomputable def c1097tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffcff0ffcffff0fc0fffff83f330fccff
noncomputable def c1097t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4094) c1097tl c1097tr
noncomputable def c1097S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1097t⟩
theorem c1097tl_closed : every (GhostNGram.checkLocal c1097M c1097S 1) c1097tl.values = true := by
  decide +kernel
theorem c1097tr_closed : every (GhostNGram.checkLocal c1097M c1097S 1) c1097tr.values = true := by
  decide +kernel
theorem c1097t_closed : every (GhostNGram.checkLocal c1097M c1097S 1) c1097t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4094) c1097tl c1097tr (by decide +kernel) c1097tl_closed c1097tr_closed
noncomputable def c1097 : VerifiedNonhalting4 := ⟨c1097M,
  GhostNGram.check_neverHalts c1097M c1097S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1097t_closed)⟩
noncomputable def c1098M : Machine 4 := unpackMachine4 25455365487
noncomputable def c1098t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfffc3ff3ffccfff0fc0fff3fc3f333f8ffe0fc400003f003130c8c3f
noncomputable def c1098S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1098t⟩
theorem c1098t_closed : every (GhostNGram.checkLocal c1098M c1098S 1) c1098t.values = true := by
  decide +kernel
noncomputable def c1098 : VerifiedNonhalting4 := ⟨c1098M,
  GhostNGram.check_neverHalts c1098M c1098S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1098t_closed)⟩
noncomputable def c1099M : Machine 4 := unpackMachine4 3845797547
noncomputable def c1099tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3c43f1f0c703130c4cf1f3f30fc33f303c000300003f0031
noncomputable def c1099tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33f0cf333800ef03bcce30c8fcdff343cd3fc7ff1cf37c32
noncomputable def c1099t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13297) c1099tl c1099tr
noncomputable def c1099S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1099t⟩
theorem c1099tl_closed : every (GhostNGram.checkLocal c1099M c1099S 1) c1099tl.values = true := by
  decide +kernel
theorem c1099tr_closed : every (GhostNGram.checkLocal c1099M c1099S 1) c1099tr.values = true := by
  decide +kernel
theorem c1099t_closed : every (GhostNGram.checkLocal c1099M c1099S 1) c1099t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13297) c1099tl c1099tr (by decide +kernel) c1099tl_closed c1099tr_closed
noncomputable def c1099 : VerifiedNonhalting4 := ⟨c1099M,
  GhostNGram.check_neverHalts c1099M c1099S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1099t_closed)⟩
noncomputable def c1100M : Machine 4 := unpackMachine4 10245797547
noncomputable def c1100tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33f3cfcccf00fcc3f30c0cf033000003000030303c
noncomputable def c1100tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf1f3c43313cc7f3100c4c31cff0ffcfff3c31
noncomputable def c1100tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1020) c1100tll c1100tlr
noncomputable def c1100trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33cbcf20cc8f32fccbfcd30c83cd3fc7ff13f37c32
noncomputable def c1100trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfcf3ffce033f0cf333bcceffcbc0efc38fce
noncomputable def c1100tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c1100trl c1100trr
noncomputable def c1100t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c1100tl c1100tr
noncomputable def c1100S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1100t⟩
theorem c1100tll_closed : every (GhostNGram.checkLocal c1100M c1100S 1) c1100tll.values = true := by
  decide +kernel
theorem c1100tlr_closed : every (GhostNGram.checkLocal c1100M c1100S 1) c1100tlr.values = true := by
  decide +kernel
theorem c1100tl_closed : every (GhostNGram.checkLocal c1100M c1100S 1) c1100tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1020) c1100tll c1100tlr (by decide +kernel) c1100tll_closed c1100tlr_closed
theorem c1100trl_closed : every (GhostNGram.checkLocal c1100M c1100S 1) c1100trl.values = true := by
  decide +kernel
theorem c1100trr_closed : every (GhostNGram.checkLocal c1100M c1100S 1) c1100trr.values = true := by
  decide +kernel
theorem c1100tr_closed : every (GhostNGram.checkLocal c1100M c1100S 1) c1100tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c1100trl c1100trr (by decide +kernel) c1100trl_closed c1100trr_closed
theorem c1100t_closed : every (GhostNGram.checkLocal c1100M c1100S 1) c1100t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c1100tl c1100tr (by decide +kernel) c1100tl_closed c1100tr_closed
noncomputable def c1100 : VerifiedNonhalting4 := ⟨c1100M,
  GhostNGram.check_neverHalts c1100M c1100S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1100t_closed)⟩
noncomputable def c1101M : Machine 4 := unpackMachine4 23045797547
noncomputable def c1101tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcc3f0cfcf3f303c00030000f000fc
noncomputable def c1101tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f10cc4cf1f3c4c313ff3ffc00c7c31
noncomputable def c1101tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13308) c1101tll c1101tlr
noncomputable def c1101trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff2f0c8cf20fcbfcdffc43cd3f34c32
noncomputable def c1101trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33ff03ff0ff0ffcfcef038ccef33bfce
noncomputable def c1101tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c1101trl c1101trr
noncomputable def c1101t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c1101tl c1101tr
noncomputable def c1101S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1101t⟩
theorem c1101tll_closed : every (GhostNGram.checkLocal c1101M c1101S 1) c1101tll.values = true := by
  decide +kernel
theorem c1101tlr_closed : every (GhostNGram.checkLocal c1101M c1101S 1) c1101tlr.values = true := by
  decide +kernel
theorem c1101tl_closed : every (GhostNGram.checkLocal c1101M c1101S 1) c1101tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13308) c1101tll c1101tlr (by decide +kernel) c1101tll_closed c1101tlr_closed
theorem c1101trl_closed : every (GhostNGram.checkLocal c1101M c1101S 1) c1101trl.values = true := by
  decide +kernel
theorem c1101trr_closed : every (GhostNGram.checkLocal c1101M c1101S 1) c1101trr.values = true := by
  decide +kernel
theorem c1101tr_closed : every (GhostNGram.checkLocal c1101M c1101S 1) c1101tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c1101trl c1101trr (by decide +kernel) c1101trl_closed c1101trr_closed
theorem c1101t_closed : every (GhostNGram.checkLocal c1101M c1101S 1) c1101t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c1101tl c1101tr (by decide +kernel) c1101tl_closed c1101tr_closed
noncomputable def c1101 : VerifiedNonhalting4 := ⟨c1101M,
  GhostNGram.check_neverHalts c1101M c1101S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1101t_closed)⟩
noncomputable def c1102M : Machine 4 := unpackMachine4 1285837547
noncomputable def c1102tlll : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 11 0x1f4801e95c00a1d7a9800017863440008e18d1154801e95c0000072450538000d1c00000008015480002007d20000802770000d1c
noncomputable def c1102tllr : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 10 0x7d25e1be3277218e5841708639611549786f8c7da863a98277075e5847da1d7a98002a18ea6055a863a9805c075e584
noncomputable def c1102tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 91946871392) c1102tlll c1102tllr
noncomputable def c1102tlrl : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 11 0x218c5010005ea44a457e3863b400000214040007245019d55e18ed057d7863b47d28e1be3275401d79c15f0075e727563863b4
noncomputable def c1102tlrr : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 10 0x567863615457e1be7495671d76155f9c75d8559d51e99d2457c7a674900500d7ce675400a74915f0029d267561be749
noncomputable def c1102tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 37392681) c1102tlrl c1102tlrr
noncomputable def c1102tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 91439525772) c1102tll c1102tlr
noncomputable def c1102trll : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 11 0x1f9e3955710051d761f559d7955717e75e555c559e39557115f8eab5a559c0355719d55eab5a457d7aad699d58eab5a5f9c035571
noncomputable def c1102trlr : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 10 0x58e1c23a75400123615f00048d801578708e5670001c29f9c00070a0055e57f04016395fc10050001c2801401ce26
noncomputable def c1102trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 370727037) c1102trll c1102trlr
noncomputable def c1102trrl : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 10 0x56d86386a95b475e1aa7ed1d786a804618e1aa5670077299f9c01dca615f1d74a5a75618d29615f8634a5804475e1aa
noncomputable def c1102trrr : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 10 0x15f8d86a7e755761a9f15f5d86a7e756361a9f7e78e172f8001760a175675e172f9f9d785cbe5678e172f8002360a17
noncomputable def c1102trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 136199070122) c1102trrl c1102trrr
noncomputable def c1102tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 168920732310) c1102trl c1102trr
noncomputable def c1102t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 135796414549) c1102tl c1102tr
noncomputable def c1102S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 2 6 0x8638e15e11d7007000), (unpackWindows 6 2 6 0x7e756715f9d5005000), c1102t⟩
theorem c1102tlll_closed : every (GhostNGram.checkLocal c1102M c1102S 1) c1102tlll.values = true := by
  decide +kernel
theorem c1102tllr_closed : every (GhostNGram.checkLocal c1102M c1102S 1) c1102tllr.values = true := by
  decide +kernel
theorem c1102tll_closed : every (GhostNGram.checkLocal c1102M c1102S 1) c1102tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 91946871392) c1102tlll c1102tllr (by decide +kernel) c1102tlll_closed c1102tllr_closed
theorem c1102tlrl_closed : every (GhostNGram.checkLocal c1102M c1102S 1) c1102tlrl.values = true := by
  decide +kernel
theorem c1102tlrr_closed : every (GhostNGram.checkLocal c1102M c1102S 1) c1102tlrr.values = true := by
  decide +kernel
theorem c1102tlr_closed : every (GhostNGram.checkLocal c1102M c1102S 1) c1102tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 37392681) c1102tlrl c1102tlrr (by decide +kernel) c1102tlrl_closed c1102tlrr_closed
theorem c1102tl_closed : every (GhostNGram.checkLocal c1102M c1102S 1) c1102tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 91439525772) c1102tll c1102tlr (by decide +kernel) c1102tll_closed c1102tlr_closed
theorem c1102trll_closed : every (GhostNGram.checkLocal c1102M c1102S 1) c1102trll.values = true := by
  decide +kernel
theorem c1102trlr_closed : every (GhostNGram.checkLocal c1102M c1102S 1) c1102trlr.values = true := by
  decide +kernel
theorem c1102trl_closed : every (GhostNGram.checkLocal c1102M c1102S 1) c1102trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 370727037) c1102trll c1102trlr (by decide +kernel) c1102trll_closed c1102trlr_closed
theorem c1102trrl_closed : every (GhostNGram.checkLocal c1102M c1102S 1) c1102trrl.values = true := by
  decide +kernel
theorem c1102trrr_closed : every (GhostNGram.checkLocal c1102M c1102S 1) c1102trrr.values = true := by
  decide +kernel
theorem c1102trr_closed : every (GhostNGram.checkLocal c1102M c1102S 1) c1102trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 136199070122) c1102trrl c1102trrr (by decide +kernel) c1102trrl_closed c1102trrr_closed
theorem c1102tr_closed : every (GhostNGram.checkLocal c1102M c1102S 1) c1102tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 168920732310) c1102trl c1102trr (by decide +kernel) c1102trl_closed c1102trr_closed
theorem c1102t_closed : every (GhostNGram.checkLocal c1102M c1102S 1) c1102t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 135796414549) c1102tl c1102tr (by decide +kernel) c1102tl_closed c1102tr_closed
noncomputable def c1102 : VerifiedNonhalting4 := ⟨c1102M,
  GhostNGram.check_neverHalts c1102M c1102S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1102t_closed)⟩
noncomputable def c1103M : Machine 4 := unpackMachine4 2565837547
noncomputable def c1103t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xf0f3c03830ce0c0c803f10cf37f0323c0c4f0fc000c4c03c00003c000003f030f1
noncomputable def c1103S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0xf0c0), c1103t⟩
theorem c1103t_closed : every (GhostNGram.checkLocal c1103M c1103S 2) c1103t.values = true := by
  decide +kernel
noncomputable def c1103 : VerifiedNonhalting4 := ⟨c1103M,
  GhostNGram.check_neverHalts c1103M c1103S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1103t_closed)⟩
noncomputable def c1104M : Machine 4 := unpackMachine4 7685837547
noncomputable def c1104tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcc3cf0f03cfc0300f3cc0000003c00003003cf00
noncomputable def c1104tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3fcc4f0313f0c4fffc003f0f0fc3f3f00031
noncomputable def c1104tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53052) c1104tll c1104tlr
noncomputable def c1104trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xff0cbf0320f0c83fcd0f3c403f10cf343032
noncomputable def c1104trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c3c30ce0f338fc0efcfcbfff23c038ff0e
noncomputable def c1104tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261938) c1104trl c1104trr
noncomputable def c1104t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12529) c1104tl c1104tr
noncomputable def c1104S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 3 3 2 0xf0c0), c1104t⟩
theorem c1104tll_closed : every (GhostNGram.checkLocal c1104M c1104S 2) c1104tll.values = true := by
  decide +kernel
theorem c1104tlr_closed : every (GhostNGram.checkLocal c1104M c1104S 2) c1104tlr.values = true := by
  decide +kernel
theorem c1104tl_closed : every (GhostNGram.checkLocal c1104M c1104S 2) c1104tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53052) c1104tll c1104tlr (by decide +kernel) c1104tll_closed c1104tlr_closed
theorem c1104trl_closed : every (GhostNGram.checkLocal c1104M c1104S 2) c1104trl.values = true := by
  decide +kernel
theorem c1104trr_closed : every (GhostNGram.checkLocal c1104M c1104S 2) c1104trr.values = true := by
  decide +kernel
theorem c1104tr_closed : every (GhostNGram.checkLocal c1104M c1104S 2) c1104tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261938) c1104trl c1104trr (by decide +kernel) c1104trl_closed c1104trr_closed
theorem c1104t_closed : every (GhostNGram.checkLocal c1104M c1104S 2) c1104t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12529) c1104tl c1104tr (by decide +kernel) c1104tl_closed c1104tr_closed
noncomputable def c1104 : VerifiedNonhalting4 := ⟨c1104M,
  GhostNGram.check_neverHalts c1104M c1104S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1104t_closed)⟩
noncomputable def c1105M : Machine 4 := unpackMachine4 8965837547
noncomputable def c1105tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x30c4ff31000c40cfc3fff0f031003f0c03c33cf3c3c000003c000f3f00f0fc
noncomputable def c1105tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf3380f0f3fc3bfff23c03830ce0fcc83032fc0c833cd0f3c403f10ff37f3f2
noncomputable def c1105t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12529) c1105tl c1105tr
noncomputable def c1105S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0xf0c0), c1105t⟩
theorem c1105tl_closed : every (GhostNGram.checkLocal c1105M c1105S 2) c1105tl.values = true := by
  decide +kernel
theorem c1105tr_closed : every (GhostNGram.checkLocal c1105M c1105S 2) c1105tr.values = true := by
  decide +kernel
theorem c1105t_closed : every (GhostNGram.checkLocal c1105M c1105S 2) c1105t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12529) c1105tl c1105tr (by decide +kernel) c1105tl_closed c1105tr_closed
noncomputable def c1105 : VerifiedNonhalting4 := ⟨c1105M,
  GhostNGram.check_neverHalts c1105M c1105S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1105t_closed)⟩
noncomputable def c1106M : Machine 4 := unpackMachine4 10245837547
noncomputable def c1106tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0xb95392da38ce5496bb520b95012da380154e91ee9005525aeba42e54d4b68e000048e96942e54d74ae700003a4710000000000400b95000010000000025a500550000ba4
noncomputable def c1106tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x17296d32a40028017ca9000074b4a04000392d2810172000b2a4000000228100012388a0400035c96e401720025b9005ca5a96e42e72d725b90000012d281
noncomputable def c1106tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2186997064) c1106tll c1106tlr
noncomputable def c1106trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x35d2816000a00254d8b9c800048a0000d748e08002800048a000ae91d228002812d765000ad4b5d94b9cb5daca9000ad75f2a405cba57ca90000d76b30405cb92d765
noncomputable def c1106trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x96ba45c002a5ae9672e72d74957800ca5ae4eace7296b93a805c800055e0172e91d578b9cb52d4d2000ad7254d8b9c812d4d22e72e4b534805ca5ae55e
noncomputable def c1106tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 747541814) c1106trl c1106trr
noncomputable def c1106t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 747601065) c1106tl c1106tr
noncomputable def c1106S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0xd7492d7392d6a5a04b5ae4a5a991d20025d238000), (unpackWindows 4 3 5 0x2e7202e40028000), c1106t⟩
theorem c1106tll_closed : every (GhostNGram.checkLocal c1106M c1106S 2) c1106tll.values = true := by
  decide +kernel
theorem c1106tlr_closed : every (GhostNGram.checkLocal c1106M c1106S 2) c1106tlr.values = true := by
  decide +kernel
theorem c1106tl_closed : every (GhostNGram.checkLocal c1106M c1106S 2) c1106tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2186997064) c1106tll c1106tlr (by decide +kernel) c1106tll_closed c1106tlr_closed
theorem c1106trl_closed : every (GhostNGram.checkLocal c1106M c1106S 2) c1106trl.values = true := by
  decide +kernel
theorem c1106trr_closed : every (GhostNGram.checkLocal c1106M c1106S 2) c1106trr.values = true := by
  decide +kernel
theorem c1106tr_closed : every (GhostNGram.checkLocal c1106M c1106S 2) c1106tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 747541814) c1106trl c1106trr (by decide +kernel) c1106trl_closed c1106trr_closed
theorem c1106t_closed : every (GhostNGram.checkLocal c1106M c1106S 2) c1106t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 747601065) c1106tl c1106tr (by decide +kernel) c1106tl_closed c1106tr_closed
noncomputable def c1106 : VerifiedNonhalting4 := ⟨c1106M,
  GhostNGram.check_neverHalts c1106M c1106S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1106t_closed)⟩
noncomputable def c1107M : Machine 4 := unpackMachine4 15365837547
noncomputable def c1107tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x33f1fc3c403f10c3c4f031fc0c4f0f1fc3f000fc3c3f0c03c00003c000f00f00031
noncomputable def c1107tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3ff3f0fcfcff3ffc33830ce3c3380f3f3c0383032fc0c8f3cdfcfc433cdfcf37f00e
noncomputable def c1107t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62449) c1107tl c1107tr
noncomputable def c1107S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c1107t⟩
theorem c1107tl_closed : every (GhostNGram.checkLocal c1107M c1107S 2) c1107tl.values = true := by
  decide +kernel
theorem c1107tr_closed : every (GhostNGram.checkLocal c1107M c1107S 2) c1107tr.values = true := by
  decide +kernel
theorem c1107t_closed : every (GhostNGram.checkLocal c1107M c1107S 2) c1107t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62449) c1107tl c1107tr (by decide +kernel) c1107tl_closed c1107tr_closed
noncomputable def c1107 : VerifiedNonhalting4 := ⟨c1107M,
  GhostNGram.check_neverHalts c1107M c1107S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1107t_closed)⟩
noncomputable def c1108M : Machine 4 := unpackMachine4 16645837547
noncomputable def c1108tlll : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 9 0x159801eb5ca5c00034700017b512c000bed44b000001c91400000008015480002007d20000800538000d1c
noncomputable def c1108tllr : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 9 0x592dbe1b415f0075e9059075e1b4a701d786d05cefb6f6ca555edbdb05cd7b6f6ca55bedbdb295401d7a4
noncomputable def c1108tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 221593594716) c1108tlll c1108tllr
noncomputable def c1108tlrl : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 9 0x295400a9490001c91404002d4450100500d7ce739afb63bc5665ed8ef33997b63bc566bed8ef0000008501
noncomputable def c1108tlrr : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 9 0x16f87391ce900d55c401475d87d0055e1ce473a6dbd8555691d761573a475d855569b6f61555a4035571
noncomputable def c1108tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 23555254601) c1108tlrl c1108tlrr
noncomputable def c1108tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 179362849204) c1108tll c1108tlr
noncomputable def c1108trll : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 9 0x1400070a569be157073a6f855c1005b6f63355a57855c1173b63a6669547ae9991731eba6673a57855c1
noncomputable def c1108trlr : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 9 0x336c75ed62005bed911802c75ed6255b1d7b58857c0012367e90001c2801401ce26a5500048d80157b6446
noncomputable def c1108trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 92945778442) c1108trll c1108trlr
noncomputable def c1108trrl : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 9 0x15a6fb708e173b6f9a195a57b708ece95edc2385cc75e68655bb6fb58b36edbed62a551d79a1a956dbe686
noncomputable def c1108trrr : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 8 0x173bd86e9c5cd761ba7a55bd86e9c002f60b1756900772bb3a401dcae0005d82c5e955761ba7
noncomputable def c1108trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 221844828302) c1108trrl c1108trrr
noncomputable def c1108tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 786165090) c1108trl c1108trr
noncomputable def c1108t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 177550715289) c1108tl c1108tr
noncomputable def c1108S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 2 6 0xb6fbed5ed1d7007000), (unpackWindows 7 2 6 0x173ce956915fa55005000), c1108t⟩
theorem c1108tlll_closed : every (GhostNGram.checkLocal c1108M c1108S 1) c1108tlll.values = true := by
  decide +kernel
theorem c1108tllr_closed : every (GhostNGram.checkLocal c1108M c1108S 1) c1108tllr.values = true := by
  decide +kernel
theorem c1108tll_closed : every (GhostNGram.checkLocal c1108M c1108S 1) c1108tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 221593594716) c1108tlll c1108tllr (by decide +kernel) c1108tlll_closed c1108tllr_closed
theorem c1108tlrl_closed : every (GhostNGram.checkLocal c1108M c1108S 1) c1108tlrl.values = true := by
  decide +kernel
theorem c1108tlrr_closed : every (GhostNGram.checkLocal c1108M c1108S 1) c1108tlrr.values = true := by
  decide +kernel
theorem c1108tlr_closed : every (GhostNGram.checkLocal c1108M c1108S 1) c1108tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 23555254601) c1108tlrl c1108tlrr (by decide +kernel) c1108tlrl_closed c1108tlrr_closed
theorem c1108tl_closed : every (GhostNGram.checkLocal c1108M c1108S 1) c1108tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 179362849204) c1108tll c1108tlr (by decide +kernel) c1108tll_closed c1108tlr_closed
theorem c1108trll_closed : every (GhostNGram.checkLocal c1108M c1108S 1) c1108trll.values = true := by
  decide +kernel
theorem c1108trlr_closed : every (GhostNGram.checkLocal c1108M c1108S 1) c1108trlr.values = true := by
  decide +kernel
theorem c1108trl_closed : every (GhostNGram.checkLocal c1108M c1108S 1) c1108trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 92945778442) c1108trll c1108trlr (by decide +kernel) c1108trll_closed c1108trlr_closed
theorem c1108trrl_closed : every (GhostNGram.checkLocal c1108M c1108S 1) c1108trrl.values = true := by
  decide +kernel
theorem c1108trrr_closed : every (GhostNGram.checkLocal c1108M c1108S 1) c1108trrr.values = true := by
  decide +kernel
theorem c1108trr_closed : every (GhostNGram.checkLocal c1108M c1108S 1) c1108trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 221844828302) c1108trrl c1108trrr (by decide +kernel) c1108trrl_closed c1108trrr_closed
theorem c1108tr_closed : every (GhostNGram.checkLocal c1108M c1108S 1) c1108tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 786165090) c1108trl c1108trr (by decide +kernel) c1108trl_closed c1108trr_closed
theorem c1108t_closed : every (GhostNGram.checkLocal c1108M c1108S 1) c1108t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 177550715289) c1108tl c1108tr (by decide +kernel) c1108tl_closed c1108tr_closed
noncomputable def c1108 : VerifiedNonhalting4 := ⟨c1108M,
  GhostNGram.check_neverHalts c1108M c1108S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1108t_closed)⟩
noncomputable def c1109M : Machine 4 := unpackMachine4 20485837547
noncomputable def c1109tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x2d50b3ae0c2b542ceb8300150b63e670b5400eb830ad5003ae0c000031e75940000b63d6500002d8f10000000000400b5400001000000001d650054000099c
noncomputable def c1109tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x5a8002aa1016a75c2a8400000eb2810000f3aca0400031eb2812d6a759d75000000022812d5075b2ef005a80075d4016a759d75000031e2281
noncomputable def c1109tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22579432380) c1109tll c1109tlr
noncomputable def c1109trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2ad8f38a000a001d0b805aaceb655000a0000e28b5a800038a016ab65ea8400280eb655000a004ea84002b1f3aa1000ab65ea84002aceb655
noncomputable def c1109trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x1d6c797000a75b1f5c05aad8f44e016a75b1178b5a9d6c45e2d6ab3acf0ab5aaceb3c2000ab63d0b8b5a80eb3c2ad6a03acf0805a800044e
noncomputable def c1109tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 723416110) c1109trl c1109trr
noncomputable def c1109t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 780238523041) c1109tl c1109tr
noncomputable def c1109S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0x5b1e75b167580eb63ce759c0038000), (unpackWindows 4 3 5 0x2d6a02d40028000), c1109t⟩
theorem c1109tll_closed : every (GhostNGram.checkLocal c1109M c1109S 2) c1109tll.values = true := by
  decide +kernel
theorem c1109tlr_closed : every (GhostNGram.checkLocal c1109M c1109S 2) c1109tlr.values = true := by
  decide +kernel
theorem c1109tl_closed : every (GhostNGram.checkLocal c1109M c1109S 2) c1109tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22579432380) c1109tll c1109tlr (by decide +kernel) c1109tll_closed c1109tlr_closed
theorem c1109trl_closed : every (GhostNGram.checkLocal c1109M c1109S 2) c1109trl.values = true := by
  decide +kernel
theorem c1109trr_closed : every (GhostNGram.checkLocal c1109M c1109S 2) c1109trr.values = true := by
  decide +kernel
theorem c1109tr_closed : every (GhostNGram.checkLocal c1109M c1109S 2) c1109tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 723416110) c1109trl c1109trr (by decide +kernel) c1109trl_closed c1109trr_closed
theorem c1109t_closed : every (GhostNGram.checkLocal c1109M c1109S 2) c1109t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 780238523041) c1109tl c1109tr (by decide +kernel) c1109tl_closed c1109tr_closed
noncomputable def c1109 : VerifiedNonhalting4 := ⟨c1109M,
  GhostNGram.check_neverHalts c1109M c1109S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1109t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part062
