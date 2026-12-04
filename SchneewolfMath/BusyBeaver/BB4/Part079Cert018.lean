import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part079
noncomputable def c916M : Machine 4 := unpackMachine4 6197583207
noncomputable def c916tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x310cf00cfc00ff0003c000000c0c00c300c3c0
noncomputable def c916tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc800f2033c8033d03cc43f31033c40f3d
noncomputable def c916tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13105) c916tll c916tlr
noncomputable def c916trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30ff3333cf03f330fccc0f3c00ccc033c03cf0cf3
noncomputable def c916trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf33c3f0f0c33c330f3003c300f30c3ccf0f
noncomputable def c916tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53235) c916trl c916trr
noncomputable def c916t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3326) c916tl c916tr
noncomputable def c916S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0x3300), c916t⟩
theorem c916tll_closed : every (GhostNGram.checkLocal c916M c916S 2) c916tll.values = true := by
  decide +kernel
theorem c916tlr_closed : every (GhostNGram.checkLocal c916M c916S 2) c916tlr.values = true := by
  decide +kernel
theorem c916tl_closed : every (GhostNGram.checkLocal c916M c916S 2) c916tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13105) c916tll c916tlr (by decide +kernel) c916tll_closed c916tlr_closed
theorem c916trl_closed : every (GhostNGram.checkLocal c916M c916S 2) c916trl.values = true := by
  decide +kernel
theorem c916trr_closed : every (GhostNGram.checkLocal c916M c916S 2) c916trr.values = true := by
  decide +kernel
theorem c916tr_closed : every (GhostNGram.checkLocal c916M c916S 2) c916tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53235) c916trl c916trr (by decide +kernel) c916trl_closed c916trr_closed
theorem c916t_closed : every (GhostNGram.checkLocal c916M c916S 2) c916t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3326) c916tl c916tr (by decide +kernel) c916tl_closed c916tr_closed
noncomputable def c916 : VerifiedNonhalting4 := ⟨c916M,
  GhostNGram.check_neverHalts c916M c916S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c916t_closed)⟩
noncomputable def c917M : Machine 4 := unpackMachine4 6207183207
noncomputable def c917tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3103f00cfc00ff00c3c000000c0c00c30033c0
noncomputable def c917tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcfe003c80cf200fc8033d03cc43f31033c40f3d
noncomputable def c917tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13105) c917tll c917tlr
noncomputable def c917trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30ff300fcf03f330fcf0cf3300cf00f3303ccccf3
noncomputable def c917trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf33c3f0f0c33c330f3003c300f30c3ccf0f
noncomputable def c917tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53235) c917trl c917trr
noncomputable def c917t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196659) c917tl c917tr
noncomputable def c917S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0x3300), c917t⟩
theorem c917tll_closed : every (GhostNGram.checkLocal c917M c917S 2) c917tll.values = true := by
  decide +kernel
theorem c917tlr_closed : every (GhostNGram.checkLocal c917M c917S 2) c917tlr.values = true := by
  decide +kernel
theorem c917tl_closed : every (GhostNGram.checkLocal c917M c917S 2) c917tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13105) c917tll c917tlr (by decide +kernel) c917tll_closed c917tlr_closed
theorem c917trl_closed : every (GhostNGram.checkLocal c917M c917S 2) c917trl.values = true := by
  decide +kernel
theorem c917trr_closed : every (GhostNGram.checkLocal c917M c917S 2) c917trr.values = true := by
  decide +kernel
theorem c917tr_closed : every (GhostNGram.checkLocal c917M c917S 2) c917tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53235) c917trl c917trr (by decide +kernel) c917trl_closed c917trr_closed
theorem c917t_closed : every (GhostNGram.checkLocal c917M c917S 2) c917t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196659) c917tl c917tr (by decide +kernel) c917tl_closed c917tr_closed
noncomputable def c917 : VerifiedNonhalting4 := ⟨c917M,
  GhostNGram.check_neverHalts c917M c917S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c917t_closed)⟩
noncomputable def c918M : Machine 4 := unpackMachine4 6146391207
noncomputable def c918t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x303cf0fcccf0f3cfcc33d03c8fc00000cc000c7033
noncomputable def c918S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c918t⟩
theorem c918t_closed : every (GhostNGram.checkLocal c918M c918S 1) c918t.values = true := by
  decide +kernel
noncomputable def c918 : VerifiedNonhalting4 := ⟨c918M,
  GhostNGram.check_neverHalts c918M c918S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c918t_closed)⟩
noncomputable def c919M : Machine 4 := unpackMachine4 6146399207
noncomputable def c919t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf0fcfccc0f03cf033cccf0f30cf40310cc43c00000cc03f000f2
noncomputable def c919S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c919t⟩
theorem c919t_closed : every (GhostNGram.checkLocal c919M c919S 1) c919t.values = true := by
  decide +kernel
noncomputable def c919 : VerifiedNonhalting4 := ⟨c919M,
  GhostNGram.check_neverHalts c919M c919S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c919t_closed)⟩
noncomputable def c920M : Machine 4 := unpackMachine4 6213447267
noncomputable def c920t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0f00383cec0cccf100000cc00c40f2
noncomputable def c920S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c920t⟩
theorem c920t_closed : every (GhostNGram.checkLocal c920M c920S 1) c920t.values = true := by
  decide +kernel
noncomputable def c920 : VerifiedNonhalting4 := ⟨c920M,
  GhostNGram.check_neverHalts c920M c920S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c920t_closed)⟩
noncomputable def c921M : Machine 4 := unpackMachine4 6213447327
noncomputable def c921t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf0fcfccc0fcccc3cec0cf0f33fc403133c40cc00003000f300f2
noncomputable def c921S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c921t⟩
theorem c921t_closed : every (GhostNGram.checkLocal c921M c921S 1) c921t.values = true := by
  decide +kernel
noncomputable def c921 : VerifiedNonhalting4 := ⟨c921M,
  GhostNGram.check_neverHalts c921M c921S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c921t_closed)⟩
noncomputable def c922M : Machine 4 := unpackMachine4 6213447387
noncomputable def c922tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x370b0009cd93ee000273661b80009cd9dee000273640002dd528100000000400009000b76400000008a04003800bcc1
noncomputable def c922tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x3adb9dc23ef604e770a1bd8139dc2def604e770807d8139dc200000114e080003aa5382000005e647b70d8139dc2
noncomputable def c922tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 32213753049) c922tll c922tlr
noncomputable def c922trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x37b80000b27000e000a05c003add581786e00002c9e16b000048386e004e776b7b80139ddadc2c000120c078000058b
noncomputable def c922trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x7d816d8673ef6002619e1bd8009867def6002619c078016eb573ee0002ecdcf0b000b6bb000005bab2f70d8009867
noncomputable def c922tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3782524013359) c922trl c922trr
noncomputable def c922t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1080185560538) c922tl c922tr
noncomputable def c922S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0xb7540b7016d001600240010000), (unpackWindows 12 3 5 0xdef70decfbdee1b01f7b85b7b843703ee003c00038000), c922t⟩
theorem c922tll_closed : every (GhostNGram.checkLocal c922M c922S 2) c922tll.values = true := by
  decide +kernel
theorem c922tlr_closed : every (GhostNGram.checkLocal c922M c922S 2) c922tlr.values = true := by
  decide +kernel
theorem c922tl_closed : every (GhostNGram.checkLocal c922M c922S 2) c922tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 32213753049) c922tll c922tlr (by decide +kernel) c922tll_closed c922tlr_closed
theorem c922trl_closed : every (GhostNGram.checkLocal c922M c922S 2) c922trl.values = true := by
  decide +kernel
theorem c922trr_closed : every (GhostNGram.checkLocal c922M c922S 2) c922trr.values = true := by
  decide +kernel
theorem c922tr_closed : every (GhostNGram.checkLocal c922M c922S 2) c922tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3782524013359) c922trl c922trr (by decide +kernel) c922trl_closed c922trr_closed
theorem c922t_closed : every (GhostNGram.checkLocal c922M c922S 2) c922t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1080185560538) c922tl c922tr (by decide +kernel) c922tl_closed c922tr_closed
noncomputable def c922 : VerifiedNonhalting4 := ⟨c922M,
  GhostNGram.check_neverHalts c922M c922S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c922t_closed)⟩
noncomputable def c923M : Machine 4 := unpackMachine4 6213447487
noncomputable def c923t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303c3cec0cccf100000fc00c40f2
noncomputable def c923S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c923t⟩
theorem c923t_closed : every (GhostNGram.checkLocal c923M c923S 1) c923t.values = true := by
  decide +kernel
noncomputable def c923 : VerifiedNonhalting4 := ⟨c923M,
  GhostNGram.check_neverHalts c923M c923S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c923t_closed)⟩
noncomputable def c924M : Machine 4 := unpackMachine4 6213447527
noncomputable def c924t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3c3f3f3303f3330f3b033c3ccff10cc4cf10ff00000f000fc00c40f2
noncomputable def c924S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c924t⟩
theorem c924t_closed : every (GhostNGram.checkLocal c924M c924S 1) c924t.values = true := by
  decide +kernel
noncomputable def c924 : VerifiedNonhalting4 := ⟨c924M,
  GhostNGram.check_neverHalts c924M c924S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c924t_closed)⟩
noncomputable def c925M : Machine 4 := unpackMachine4 6213447587
noncomputable def c925tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x85b604e770adbd8139dc2000005e647800000453820000fa94e08f0b0139db2b6e00027364003800bcc185980027364000000228100000000400009000b7e40000b7d4a077b80009cd9
noncomputable def c925tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xb6f6002619f7bd800986701e005bed5cf0b000b63f000005beb2e16d8009867dee00002c9c003adf5817b6e00002c9c078000058bb32c000120f70b0000483000e000a05e1660000b2f
noncomputable def c925t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3830441024962) c925tl c925tr
noncomputable def c925S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x16fa816f001600240010000), (unpackWindows 10 3 5 0x37bddb7b85b6785b7b85b7001e10b300038000), c925t⟩
theorem c925tl_closed : every (GhostNGram.checkLocal c925M c925S 2) c925tl.values = true := by
  decide +kernel
theorem c925tr_closed : every (GhostNGram.checkLocal c925M c925S 2) c925tr.values = true := by
  decide +kernel
theorem c925t_closed : every (GhostNGram.checkLocal c925M c925S 2) c925t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3830441024962) c925tl c925tr (by decide +kernel) c925tl_closed c925tr_closed
noncomputable def c925 : VerifiedNonhalting4 := ⟨c925M,
  GhostNGram.check_neverHalts c925M c925S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c925t_closed)⟩
noncomputable def c926M : Machine 4 := unpackMachine4 6216695207
noncomputable def c926t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf0fcfccc0fcccc3cec0cf0f30f34ff10334031000030033c40f2
noncomputable def c926S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c926t⟩
theorem c926t_closed : every (GhostNGram.checkLocal c926M c926S 1) c926t.values = true := by
  decide +kernel
noncomputable def c926 : VerifiedNonhalting4 := ⟨c926M,
  GhostNGram.check_neverHalts c926M c926S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c926t_closed)⟩
noncomputable def c927M : Machine 4 := unpackMachine4 6216775207
noncomputable def c927t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3c3f3f3303f3330f3b033c3cc3fd3fc40fd0cc40000f0003133c40f2
noncomputable def c927S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c927t⟩
theorem c927t_closed : every (GhostNGram.checkLocal c927M c927S 1) c927t.values = true := by
  decide +kernel
noncomputable def c927 : VerifiedNonhalting4 := ⟨c927M,
  GhostNGram.check_neverHalts c927M c927S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c927t_closed)⟩
noncomputable def c928M : Machine 4 := unpackMachine4 6219895207
noncomputable def c928tllll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc31c30c4003133c03cf00c00c7c30003c03030000000030030c030f00
noncomputable def c928tlllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf0f1fc3c430f1303c7c0f1cc3c7fc31003c73c31f30c43c313f0c700f1
noncomputable def c928tlll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52273) c928tllll c928tlllr
noncomputable def c928tllrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33f1ccfc4c3f100fc703f1f0fc73cf13f3c7ccf1c33c4ccf10f3c7fcf1
noncomputable def c928tllrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc0f340fcd033370ccd00f373ff100337cff1c3fc4cff10ffc700cd
noncomputable def c928tllr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4081) c928tllrl c928tllrr
noncomputable def c928tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3313) c928tlll c928tllr
noncomputable def c928tlrll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3c0f20c3cb00f2c3cc800f2303c80332c0cc80c32000cb0032c30c80f32
noncomputable def c928tlrlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xff2c3fc8f3f20cfcb33f2fcfcb03f230fc80cf23c3cbf0f200fcbc3f2
noncomputable def c928tlrl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209138) c928tlrll c928tlrlr
noncomputable def c928tlrrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xcc0ef30380c0e3003bc00ec303bfff20003b3ff2f3fc83ff23ffcb000e
noncomputable def c928tlrrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfc3380cce0c33b30ce3c33b00ce3033b0f0ec0c380f0e0033bc0ce
noncomputable def c928tlrr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 782) c928tlrrl c928tlrrr
noncomputable def c928tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53234) c928tlrl c928tlrr
noncomputable def c928tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 200653) c928tll c928tlr
noncomputable def c928trlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x30fce33f3bf3ceccf38f3ce03f38c3cef0f3803ce3333bcccec0f3833ce
noncomputable def c928trllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3033330ccc3c33330cfcc3300ccc3033030ccc033000cf0033f00cf0c33
noncomputable def c928trll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 249806) c928trlll c928trllr
noncomputable def c928trlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x30cf3333cc30f3c03ccc0f3033cfcf330fccf0f330cccc0f3333ccc00f3
noncomputable def c928trlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3003fc00f0ffcc000fc003c0ff3c3fccc3f300fcf03f30cfcccff3
noncomputable def c928trlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15603) c928trlrl c928trlrr
noncomputable def c928trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246579) c928trll c928trlr
noncomputable def c928trrll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x30fc0c3cfc0f0f03f3c0fff03f0c0f3303ff00fcc03cf00f0303fcc0f
noncomputable def c928trrlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf033c30cf0033f00cf3033ccf0ff3c3c0f0ff0c3c330fc3c3c3f0f
noncomputable def c928trrl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49935) c928trrll c928trrlr
noncomputable def c928trrrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x303cf30f3ffccfcf33cfccf00f3ccccff333c0ccf3c33ff0cfc333c3ccf
noncomputable def c928trrrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3ff3fffcff3f3c3fcfcff3c0fcfc3f3cf3cf0cf3f33cffcf3ccfcf
noncomputable def c928trrr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246735) c928trrrl c928trrrr
noncomputable def c928trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209103) c928trrl c928trrr
noncomputable def c928tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12303) c928trl c928trr
noncomputable def c928t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 199886) c928tl c928tr
noncomputable def c928S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c928t⟩
theorem c928tllll_closed : every (GhostNGram.checkLocal c928M c928S 2) c928tllll.values = true := by
  decide +kernel
theorem c928tlllr_closed : every (GhostNGram.checkLocal c928M c928S 2) c928tlllr.values = true := by
  decide +kernel
theorem c928tlll_closed : every (GhostNGram.checkLocal c928M c928S 2) c928tlll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52273) c928tllll c928tlllr (by decide +kernel) c928tllll_closed c928tlllr_closed
theorem c928tllrl_closed : every (GhostNGram.checkLocal c928M c928S 2) c928tllrl.values = true := by
  decide +kernel
theorem c928tllrr_closed : every (GhostNGram.checkLocal c928M c928S 2) c928tllrr.values = true := by
  decide +kernel
theorem c928tllr_closed : every (GhostNGram.checkLocal c928M c928S 2) c928tllr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4081) c928tllrl c928tllrr (by decide +kernel) c928tllrl_closed c928tllrr_closed
theorem c928tll_closed : every (GhostNGram.checkLocal c928M c928S 2) c928tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3313) c928tlll c928tllr (by decide +kernel) c928tlll_closed c928tllr_closed
theorem c928tlrll_closed : every (GhostNGram.checkLocal c928M c928S 2) c928tlrll.values = true := by
  decide +kernel
theorem c928tlrlr_closed : every (GhostNGram.checkLocal c928M c928S 2) c928tlrlr.values = true := by
  decide +kernel
theorem c928tlrl_closed : every (GhostNGram.checkLocal c928M c928S 2) c928tlrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209138) c928tlrll c928tlrlr (by decide +kernel) c928tlrll_closed c928tlrlr_closed
theorem c928tlrrl_closed : every (GhostNGram.checkLocal c928M c928S 2) c928tlrrl.values = true := by
  decide +kernel
theorem c928tlrrr_closed : every (GhostNGram.checkLocal c928M c928S 2) c928tlrrr.values = true := by
  decide +kernel
theorem c928tlrr_closed : every (GhostNGram.checkLocal c928M c928S 2) c928tlrr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 782) c928tlrrl c928tlrrr (by decide +kernel) c928tlrrl_closed c928tlrrr_closed
theorem c928tlr_closed : every (GhostNGram.checkLocal c928M c928S 2) c928tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53234) c928tlrl c928tlrr (by decide +kernel) c928tlrl_closed c928tlrr_closed
theorem c928tl_closed : every (GhostNGram.checkLocal c928M c928S 2) c928tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 200653) c928tll c928tlr (by decide +kernel) c928tll_closed c928tlr_closed
theorem c928trlll_closed : every (GhostNGram.checkLocal c928M c928S 2) c928trlll.values = true := by
  decide +kernel
theorem c928trllr_closed : every (GhostNGram.checkLocal c928M c928S 2) c928trllr.values = true := by
  decide +kernel
theorem c928trll_closed : every (GhostNGram.checkLocal c928M c928S 2) c928trll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 249806) c928trlll c928trllr (by decide +kernel) c928trlll_closed c928trllr_closed
theorem c928trlrl_closed : every (GhostNGram.checkLocal c928M c928S 2) c928trlrl.values = true := by
  decide +kernel
theorem c928trlrr_closed : every (GhostNGram.checkLocal c928M c928S 2) c928trlrr.values = true := by
  decide +kernel
theorem c928trlr_closed : every (GhostNGram.checkLocal c928M c928S 2) c928trlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15603) c928trlrl c928trlrr (by decide +kernel) c928trlrl_closed c928trlrr_closed
theorem c928trl_closed : every (GhostNGram.checkLocal c928M c928S 2) c928trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246579) c928trll c928trlr (by decide +kernel) c928trll_closed c928trlr_closed
theorem c928trrll_closed : every (GhostNGram.checkLocal c928M c928S 2) c928trrll.values = true := by
  decide +kernel
theorem c928trrlr_closed : every (GhostNGram.checkLocal c928M c928S 2) c928trrlr.values = true := by
  decide +kernel
theorem c928trrl_closed : every (GhostNGram.checkLocal c928M c928S 2) c928trrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49935) c928trrll c928trrlr (by decide +kernel) c928trrll_closed c928trrlr_closed
theorem c928trrrl_closed : every (GhostNGram.checkLocal c928M c928S 2) c928trrrl.values = true := by
  decide +kernel
theorem c928trrrr_closed : every (GhostNGram.checkLocal c928M c928S 2) c928trrrr.values = true := by
  decide +kernel
theorem c928trrr_closed : every (GhostNGram.checkLocal c928M c928S 2) c928trrr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246735) c928trrrl c928trrrr (by decide +kernel) c928trrrl_closed c928trrrr_closed
theorem c928trr_closed : every (GhostNGram.checkLocal c928M c928S 2) c928trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209103) c928trrl c928trrr (by decide +kernel) c928trrl_closed c928trrr_closed
theorem c928tr_closed : every (GhostNGram.checkLocal c928M c928S 2) c928tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12303) c928trl c928trr (by decide +kernel) c928trl_closed c928trr_closed
theorem c928t_closed : every (GhostNGram.checkLocal c928M c928S 2) c928t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 199886) c928tl c928tr (by decide +kernel) c928tl_closed c928tr_closed
noncomputable def c928 : VerifiedNonhalting4 := ⟨c928M,
  GhostNGram.check_neverHalts c928M c928S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c928t_closed)⟩
noncomputable def c929M : Machine 4 := unpackMachine4 6219975207
noncomputable def c929tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33c800fd000c800f203cc430f10000003c0000c43ff1
noncomputable def c929tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f0f30fcccff30c03cc0330033803ce03f383033
noncomputable def c929t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 14) c929tl c929tr
noncomputable def c929S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x3f3c3f00), (unpackWindows 2 3 2 0xc0), c929t⟩
theorem c929tl_closed : every (GhostNGram.checkLocal c929M c929S 2) c929tl.values = true := by
  decide +kernel
theorem c929tr_closed : every (GhostNGram.checkLocal c929M c929S 2) c929tr.values = true := by
  decide +kernel
theorem c929t_closed : every (GhostNGram.checkLocal c929M c929S 2) c929t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 14) c929tl c929tr (by decide +kernel) c929tl_closed c929tr_closed
noncomputable def c929 : VerifiedNonhalting4 := ⟨c929M,
  GhostNGram.check_neverHalts c929M c929S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c929t_closed)⟩
noncomputable def c930M : Machine 4 := unpackMachine4 6229447207
noncomputable def c930t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc0f3c3f0f3c0cf333cfccff103c8031000030033c43ce
noncomputable def c930S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c930t⟩
theorem c930t_closed : every (GhostNGram.checkLocal c930M c930S 1) c930t.values = true := by
  decide +kernel
noncomputable def c930 : VerifiedNonhalting4 := ⟨c930M,
  GhostNGram.check_neverHalts c930M c930S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c930t_closed)⟩
noncomputable def c931M : Machine 4 := unpackMachine4 6232647207
noncomputable def c931t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc0f3c3f0f3c0cf333cfccff103c8331000003133c43ce
noncomputable def c931S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c931t⟩
theorem c931t_closed : every (GhostNGram.checkLocal c931M c931S 1) c931t.values = true := by
  decide +kernel
noncomputable def c931 : VerifiedNonhalting4 := ⟨c931M,
  GhostNGram.check_neverHalts c931M c931S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c931t_closed)⟩
noncomputable def c932M : Machine 4 := unpackMachine4 6235895207
noncomputable def c932tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c83cd0cc8cf1000030000c4ff1
noncomputable def c932tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c3cff3303ccf3c0cf333c3cf3f3
noncomputable def c932t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 974) c932tl c932tr
noncomputable def c932S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c932t⟩
theorem c932tl_closed : every (GhostNGram.checkLocal c932M c932S 1) c932tl.values = true := by
  decide +kernel
theorem c932tr_closed : every (GhostNGram.checkLocal c932M c932S 1) c932tr.values = true := by
  decide +kernel
theorem c932t_closed : every (GhostNGram.checkLocal c932M c932S 1) c932t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 974) c932tl c932tr (by decide +kernel) c932tl_closed c932tr_closed
noncomputable def c932 : VerifiedNonhalting4 := ⟨c932M,
  GhostNGram.check_neverHalts c932M c932S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c932t_closed)⟩
noncomputable def c933M : Machine 4 := unpackMachine4 6235975207
noncomputable def c933tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf23fc43fd0cc833100003c000c4cf1
noncomputable def c933tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c3cff3303ccf3c0cf333c3cf3f3
noncomputable def c933t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 974) c933tl c933tr
noncomputable def c933S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c933t⟩
theorem c933tl_closed : every (GhostNGram.checkLocal c933M c933S 1) c933tl.values = true := by
  decide +kernel
theorem c933tr_closed : every (GhostNGram.checkLocal c933M c933S 1) c933tr.values = true := by
  decide +kernel
theorem c933t_closed : every (GhostNGram.checkLocal c933M c933S 1) c933t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 974) c933tl c933tr (by decide +kernel) c933tl_closed c933tr_closed
noncomputable def c933 : VerifiedNonhalting4 := ⟨c933M,
  GhostNGram.check_neverHalts c933M c933S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c933t_closed)⟩
noncomputable def c934M : Machine 4 := unpackMachine4 6239047207
noncomputable def c934tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x762eb1ac93dd80026b265760009ac9bdd80026b24003800bab100000000400000000228100015724a059260009ac9
noncomputable def c934tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xbdee04d6ec8f7b8135bb295ee04d6ec807b8135bb20000e494e08000017571ebb2404d6ec992b8135bb2
noncomputable def c934tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 283522) c934tll c934tlr
noncomputable def c934trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x762eae927000f572585e5760000927bdd8000249c076000058b9324000120eec900004830000bab920c0038002617
noncomputable def c934trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x1eebac595ef7b8009657bb24002d95cf7b80096573b2405d62ecf76017594764ae002595e57b8009657
noncomputable def c934tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1728187468079) c934trl c934trr
noncomputable def c934t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1029921714) c934tl c934tr
noncomputable def c934S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0x2eabac5757000bab9200240010000), (unpackWindows 13 3 5 0x5ef795ee7bdd92b80f7bb257bb25761eec649803b00038000), c934t⟩
theorem c934tll_closed : every (GhostNGram.checkLocal c934M c934S 2) c934tll.values = true := by
  decide +kernel
theorem c934tlr_closed : every (GhostNGram.checkLocal c934M c934S 2) c934tlr.values = true := by
  decide +kernel
theorem c934tl_closed : every (GhostNGram.checkLocal c934M c934S 2) c934tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 283522) c934tll c934tlr (by decide +kernel) c934tll_closed c934tlr_closed
theorem c934trl_closed : every (GhostNGram.checkLocal c934M c934S 2) c934trl.values = true := by
  decide +kernel
theorem c934trr_closed : every (GhostNGram.checkLocal c934M c934S 2) c934trr.values = true := by
  decide +kernel
theorem c934tr_closed : every (GhostNGram.checkLocal c934M c934S 2) c934tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1728187468079) c934trl c934trr (by decide +kernel) c934trl_closed c934trr_closed
theorem c934t_closed : every (GhostNGram.checkLocal c934M c934S 2) c934t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1029921714) c934tl c934tr (by decide +kernel) c934tl_closed c934tr_closed
noncomputable def c934 : VerifiedNonhalting4 := ⟨c934M,
  GhostNGram.check_neverHalts c934M c934S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c934t_closed)⟩
noncomputable def c935M : Machine 4 := unpackMachine4 6245447327
noncomputable def c935t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf0fcfccc0fcccc3fec0cf0f33fc403133c4ccc000030c3f300f2
noncomputable def c935S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c935t⟩
theorem c935t_closed : every (GhostNGram.checkLocal c935M c935S 1) c935t.values = true := by
  decide +kernel
noncomputable def c935 : VerifiedNonhalting4 := ⟨c935M,
  GhostNGram.check_neverHalts c935M c935S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c935t_closed)⟩
noncomputable def c936M : Machine 4 := unpackMachine4 6245447487
noncomputable def c936t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc0ff03fffe0ff8ffec0cccf1f3c7cfc0000cfc00c40f2
noncomputable def c936S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c936t⟩
theorem c936t_closed : every (GhostNGram.checkLocal c936M c936S 1) c936t.values = true := by
  decide +kernel
noncomputable def c936 : VerifiedNonhalting4 := ⟨c936M,
  GhostNGram.check_neverHalts c936M c936S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c936t_closed)⟩
noncomputable def c937M : Machine 4 := unpackMachine4 6245447527
noncomputable def c937tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c40310cc43fc00003c033f0ffc
noncomputable def c937tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c3f3f3303f33303c83fec0cf0f3
noncomputable def c937t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c937tl c937tr
noncomputable def c937S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c937t⟩
theorem c937tl_closed : every (GhostNGram.checkLocal c937M c937S 1) c937tl.values = true := by
  decide +kernel
theorem c937tr_closed : every (GhostNGram.checkLocal c937M c937S 1) c937tr.values = true := by
  decide +kernel
theorem c937t_closed : every (GhostNGram.checkLocal c937M c937S 1) c937t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c937tl c937tr (by decide +kernel) c937tl_closed c937tr_closed
noncomputable def c937 : VerifiedNonhalting4 := ⟨c937M,
  GhostNGram.check_neverHalts c937M c937S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c937t_closed)⟩
noncomputable def c938M : Machine 4 := unpackMachine4 6261447207
noncomputable def c938t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x303cf0fc3cf033cccf3f303c8cf13fc403100003c00cc43fe
noncomputable def c938S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c938t⟩
theorem c938t_closed : every (GhostNGram.checkLocal c938M c938S 1) c938t.values = true := by
  decide +kernel
noncomputable def c938 : VerifiedNonhalting4 := ⟨c938M,
  GhostNGram.check_neverHalts c938M c938S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c938t_closed)⟩
noncomputable def c939M : Machine 4 := unpackMachine4 6264647207
noncomputable def c939tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x190b8135bb285ee04d6ec8000017579e00000114e0800055e53823b2004d6ec99060009ac985d80026b240002eaf281000000004000000002281000e002eac6f760009ac9
noncomputable def c939tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x2f7b80096573b20002d95d90b8009657641800024bc076017583f85ee002595c003aeaf61785d8000249c076000058b8324000120eec90000483000e000985ef760000927
noncomputable def c939t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3262968454066) c939tl c939tr
noncomputable def c939S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0xbaaeaf001600240010000), (unpackWindows 10 3 5 0x2f7bc2f7642e7642f7642ec641803b00038000), c939t⟩
theorem c939tl_closed : every (GhostNGram.checkLocal c939M c939S 2) c939tl.values = true := by
  decide +kernel
theorem c939tr_closed : every (GhostNGram.checkLocal c939M c939S 2) c939tr.values = true := by
  decide +kernel
theorem c939t_closed : every (GhostNGram.checkLocal c939M c939S 2) c939t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3262968454066) c939tl c939tr (by decide +kernel) c939tl_closed c939tr_closed
noncomputable def c939 : VerifiedNonhalting4 := ⟨c939M,
  GhostNGram.check_neverHalts c939M c939S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c939t_closed)⟩
noncomputable def c940M : Machine 4 := unpackMachine4 6271047207
noncomputable def c940tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x85ee04d6ecaf7b8135bb264a004d6ec80003d25382000005d5e7a50b8135bb2bdd80026b265060009ac985d80026b2400055e9281000000004000000002281000e002eac40000045382
noncomputable def c940tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xbdee002595d928000b657942e002595e506000092f3b2405d60fe17b8009657bdd8000249c003d5e961785d8000249c076000058bbb24000120c0002eaf483000e000985c0762eaf927
noncomputable def c940t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2252978783363) c940tl c940tr
noncomputable def c940S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x5d5757800babd200240010000), (unpackWindows 11 3 5 0x17bde17bca173b24c942f7642ec941803b00038000), c940t⟩
theorem c940tl_closed : every (GhostNGram.checkLocal c940M c940S 2) c940tl.values = true := by
  decide +kernel
theorem c940tr_closed : every (GhostNGram.checkLocal c940M c940S 2) c940tr.values = true := by
  decide +kernel
theorem c940t_closed : every (GhostNGram.checkLocal c940M c940S 2) c940t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2252978783363) c940tl c940tr (by decide +kernel) c940tl_closed c940tr_closed
noncomputable def c940 : VerifiedNonhalting4 := ⟨c940M,
  GhostNGram.check_neverHalts c940M c940S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c940t_closed)⟩
noncomputable def c941M : Machine 4 := unpackMachine4 7759047267
noncomputable def c941t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf303c0f20338c0300c4c3100030000030032
noncomputable def c941S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c941t⟩
theorem c941t_closed : every (GhostNGram.checkLocal c941M c941S 1) c941t.values = true := by
  decide +kernel
noncomputable def c941 : VerifiedNonhalting4 := ⟨c941M,
  GhostNGram.check_neverHalts c941M c941S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c941t_closed)⟩
noncomputable def c942M : Machine 4 := unpackMachine4 7765447267
noncomputable def c942tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3031030c4ccc000030003100c00c30000000c00033000c0c0
noncomputable def c942tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x300f0f03c30030f00c3303003c800ce0ccc40032030c80cce
noncomputable def c942t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15409) c942tl c942tr
noncomputable def c942S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 2 3 2 0xc0), c942t⟩
theorem c942tl_closed : every (GhostNGram.checkLocal c942M c942S 2) c942tl.values = true := by
  decide +kernel
theorem c942tr_closed : every (GhostNGram.checkLocal c942M c942S 2) c942tr.values = true := by
  decide +kernel
theorem c942t_closed : every (GhostNGram.checkLocal c942M c942S 2) c942t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15409) c942tl c942tr (by decide +kernel) c942tl_closed c942tr_closed
noncomputable def c942 : VerifiedNonhalting4 := ⟨c942M,
  GhostNGram.check_neverHalts c942M c942S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c942t_closed)⟩
noncomputable def c943M : Machine 4 := unpackMachine4 7768647267
noncomputable def c943tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x32ccc4f3130c4031c0c4331303000cc0333000003000c30330c
noncomputable def c943tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3c3ff0f303cf03330fc0fc338cf203380f20ccb332c3c8c03
noncomputable def c943t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c943tl c943tr
noncomputable def c943S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c943t⟩
theorem c943tl_closed : every (GhostNGram.checkLocal c943M c943S 1) c943tl.values = true := by
  decide +kernel
theorem c943tr_closed : every (GhostNGram.checkLocal c943M c943S 1) c943tr.values = true := by
  decide +kernel
theorem c943t_closed : every (GhostNGram.checkLocal c943M c943S 1) c943t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c943tl c943tr (by decide +kernel) c943tl_closed c943tr_closed
noncomputable def c943 : VerifiedNonhalting4 := ⟨c943M,
  GhostNGram.check_neverHalts c943M c943S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c943t_closed)⟩
noncomputable def c944M : Machine 4 := unpackMachine4 7775047267
noncomputable def c944tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcb3313cc4c3100c70310cc4c0c003300c0300000c003300c30330c
noncomputable def c944tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfc3fc0f3c3ccc3cc0cf03303cc03033b0cec3c8332ccc80f233c8303
noncomputable def c944t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c944tl c944tr
noncomputable def c944S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c944t⟩
theorem c944tl_closed : every (GhostNGram.checkLocal c944M c944S 1) c944tl.values = true := by
  decide +kernel
theorem c944tr_closed : every (GhostNGram.checkLocal c944M c944S 1) c944tr.values = true := by
  decide +kernel
theorem c944t_closed : every (GhostNGram.checkLocal c944M c944S 1) c944t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c944tl c944tr (by decide +kernel) c944tl_closed c944tr_closed
noncomputable def c944 : VerifiedNonhalting4 := ⟨c944M,
  GhostNGram.check_neverHalts c944M c944S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c944t_closed)⟩
noncomputable def c945M : Machine 4 := unpackMachine4 7797447267
noncomputable def c945tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x432000ae8410c89aaba100000008a06194004d5508650d5355400005e6a2818650015e9300000af35400000abcd500000004e81c0000000040219400001000001353a0721943557a4c
noncomputable def c945tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x4322bcd0ac10caaf342b000e0009c5c00835579e60432000102c003de6a717ca28a6a9b7b28a00026deca2826a9b780080002cba00000114e080004d45382002179ab2e800800579e6
noncomputable def c945t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 72118610849) c945tl c945tr
noncomputable def c945S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0xd55c02baaf315e6d534026de6a535426a80010000), (unpackWindows 4 3 5 0x43200421940000), c945t⟩
theorem c945tl_closed : every (GhostNGram.checkLocal c945M c945S 2) c945tl.values = true := by
  decide +kernel
theorem c945tr_closed : every (GhostNGram.checkLocal c945M c945S 2) c945tr.values = true := by
  decide +kernel
theorem c945t_closed : every (GhostNGram.checkLocal c945M c945S 2) c945t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 72118610849) c945tl c945tr (by decide +kernel) c945tl_closed c945tr_closed
noncomputable def c945 : VerifiedNonhalting4 := ⟨c945M,
  GhostNGram.check_neverHalts c945M c945S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c945t_closed)⟩
noncomputable def c946M : Machine 4 := unpackMachine4 7800647267
noncomputable def c946t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfcf303cccf03f80f20fc8c030fc403130c400c00030000c30032
noncomputable def c946S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c946t⟩
theorem c946t_closed : every (GhostNGram.checkLocal c946M c946S 1) c946t.values = true := by
  decide +kernel
noncomputable def c946 : VerifiedNonhalting4 := ⟨c946M,
  GhostNGram.check_neverHalts c946M c946S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c946t_closed)⟩
noncomputable def c947M : Machine 4 := unpackMachine4 7807047267
noncomputable def c947t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0cc0f300c03e03f80c300c803130c400c000300003300f2
noncomputable def c947S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c947t⟩
theorem c947t_closed : every (GhostNGram.checkLocal c947M c947S 1) c947t.values = true := by
  decide +kernel
noncomputable def c947 : VerifiedNonhalting4 := ⟨c947M,
  GhostNGram.check_neverHalts c947M c947S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c947t_closed)⟩
noncomputable def c948M : Machine 4 := unpackMachine4 8386295267
noncomputable def c948t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0f00c80f230cc0310003c000030c0d
noncomputable def c948S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c948t⟩
theorem c948t_closed : every (GhostNGram.checkLocal c948M c948S 1) c948t.values = true := by
  decide +kernel
noncomputable def c948 : VerifiedNonhalting4 := ⟨c948M,
  GhostNGram.check_neverHalts c948M c948S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c948t_closed)⟩
noncomputable def c949M : Machine 4 := unpackMachine4 8386303267
noncomputable def c949t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303c03203c8c3300c400d0003c000030c0d
noncomputable def c949S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c949t⟩
theorem c949t_closed : every (GhostNGram.checkLocal c949M c949S 1) c949t.values = true := by
  decide +kernel
noncomputable def c949 : VerifiedNonhalting4 := ⟨c949M,
  GhostNGram.check_neverHalts c949M c949S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c949t_closed)⟩
noncomputable def c950M : Machine 4 := unpackMachine4 8386319267
noncomputable def c950t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303c0f230cc00f00c4c0d0003c000030032
noncomputable def c950S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c950t⟩
theorem c950t_closed : every (GhostNGram.checkLocal c950M c950S 1) c950t.values = true := by
  decide +kernel
noncomputable def c950 : VerifiedNonhalting4 := ⟨c950M,
  GhostNGram.check_neverHalts c950M c950S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c950t_closed)⟩
noncomputable def c951M : Machine 4 := unpackMachine4 8386383267
noncomputable def c951t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfcf303cccf0fc803203c8c3330f40310fc400c0003c000c300fd
noncomputable def c951S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c951t⟩
theorem c951t_closed : every (GhostNGram.checkLocal c951M c951S 1) c951t.values = true := by
  decide +kernel
noncomputable def c951 : VerifiedNonhalting4 := ⟨c951M,
  GhostNGram.check_neverHalts c951M c951S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c951t_closed)⟩
noncomputable def c952M : Machine 4 := unpackMachine4 8386399267
noncomputable def c952tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc310c0f4fcc000030003100c00f30000000f0003f000f0c0
noncomputable def c952tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xcf0333c33330c03c3c0f003c830330ccf40032030c83c33
noncomputable def c952t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15421) c952tl c952tr
noncomputable def c952S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 2 3 2 0xc0), c952t⟩
theorem c952tl_closed : every (GhostNGram.checkLocal c952M c952S 2) c952tl.values = true := by
  decide +kernel
theorem c952tr_closed : every (GhostNGram.checkLocal c952M c952S 2) c952tr.values = true := by
  decide +kernel
theorem c952t_closed : every (GhostNGram.checkLocal c952M c952S 2) c952t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15421) c952tl c952tr (by decide +kernel) c952tl_closed c952tr_closed
noncomputable def c952 : VerifiedNonhalting4 := ⟨c952M,
  GhostNGram.check_neverHalts c952M c952S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c952t_closed)⟩
noncomputable def c953M : Machine 4 := unpackMachine4 8469447267
noncomputable def c953t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303c0f23338c3300c7c31000000c0c30032
noncomputable def c953S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c953t⟩
theorem c953t_closed : every (GhostNGram.checkLocal c953M c953S 1) c953t.values = true := by
  decide +kernel
noncomputable def c953 : VerifiedNonhalting4 := ⟨c953M,
  GhostNGram.check_neverHalts c953M c953S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c953t_closed)⟩
noncomputable def c954M : Machine 4 := unpackMachine4 8475847267
noncomputable def c954tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc323cfc4fff1000c8f03100000000c000c4f0f1
noncomputable def c954tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x300f0c0cc33330fccc33ce00c380f0e0c3383fce
noncomputable def c954t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 242) c954tl c954tr
noncomputable def c954S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcf0fc300), (unpackWindows 2 3 2 0xc0), c954t⟩
theorem c954tl_closed : every (GhostNGram.checkLocal c954M c954S 2) c954tl.values = true := by
  decide +kernel
theorem c954tr_closed : every (GhostNGram.checkLocal c954M c954S 2) c954tr.values = true := by
  decide +kernel
theorem c954t_closed : every (GhostNGram.checkLocal c954M c954S 2) c954t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 242) c954tl c954tr (by decide +kernel) c954tl_closed c954tr_closed
noncomputable def c954 : VerifiedNonhalting4 := ⟨c954M,
  GhostNGram.check_neverHalts c954M c954S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c954t_closed)⟩
noncomputable def c955M : Machine 4 := unpackMachine4 8479047267
noncomputable def c955tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xfff1000c8fcf13fcc4f0f13cfc4f0313f0c4000c000000c00000c4f331
noncomputable def c955tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x30f03c3c300f0cccc3f330f03c3fce0c0cc3cce003c830ce0cf383c33
noncomputable def c955t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3122) c955tl c955tr
noncomputable def c955S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c955t⟩
theorem c955tl_closed : every (GhostNGram.checkLocal c955M c955S 2) c955tl.values = true := by
  decide +kernel
theorem c955tr_closed : every (GhostNGram.checkLocal c955M c955S 2) c955tr.values = true := by
  decide +kernel
theorem c955t_closed : every (GhostNGram.checkLocal c955M c955S 2) c955t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3122) c955tl c955tr (by decide +kernel) c955tl_closed c955tr_closed
noncomputable def c955 : VerifiedNonhalting4 := ⟨c955M,
  GhostNGram.check_neverHalts c955M c955S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c955t_closed)⟩
noncomputable def c956M : Machine 4 := unpackMachine4 8507847267
noncomputable def c956t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333cfcf30cccfe0ff8c0f03cbc3100c830c000000c00c43f2
noncomputable def c956S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c956t⟩
theorem c956t_closed : every (GhostNGram.checkLocal c956M c956S 1) c956t.values = true := by
  decide +kernel
noncomputable def c956 : VerifiedNonhalting4 := ⟨c956M,
  GhostNGram.check_neverHalts c956M c956S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c956t_closed)⟩
noncomputable def c957M : Machine 4 := unpackMachine4 8511047267
noncomputable def c957tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xfff1000c8fc313fcc4f3f1000c4f031000000f00000300c31
noncomputable def c957tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3cf03f3c3f330c03c3c0f0fff83033003c830fe0f3f83c33
noncomputable def c957t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3122) c957tl c957tr
noncomputable def c957S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 2 3 2 0xc0), c957t⟩
theorem c957tl_closed : every (GhostNGram.checkLocal c957M c957S 2) c957tl.values = true := by
  decide +kernel
theorem c957tr_closed : every (GhostNGram.checkLocal c957M c957S 2) c957tr.values = true := by
  decide +kernel
theorem c957t_closed : every (GhostNGram.checkLocal c957M c957S 2) c957t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3122) c957tl c957tr (by decide +kernel) c957tl_closed c957tr_closed
noncomputable def c957 : VerifiedNonhalting4 := ⟨c957M,
  GhostNGram.check_neverHalts c957M c957S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c957t_closed)⟩
noncomputable def c958M : Machine 4 := unpackMachine4 8386375287
noncomputable def c958t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf0f0cccc0f03c803d0cf403300c4cc00030f000000c000300331
noncomputable def c958S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c958t⟩
theorem c958t_closed : every (GhostNGram.checkLocal c958M c958S 1) c958t.values = true := by
  decide +kernel
noncomputable def c958 : VerifiedNonhalting4 := ⟨c958M,
  GhostNGram.check_neverHalts c958M c958S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c958t_closed)⟩
noncomputable def c959M : Machine 4 := unpackMachine4 8386399287
noncomputable def c959tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x303d03c8031c0c403dc030c0c0000c000033c0c
noncomputable def c959tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf03ccf3f3ccc0fc0cc0f333cbcf200cf0f3
noncomputable def c959t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c959tl c959tr
noncomputable def c959S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c959t⟩
theorem c959tl_closed : every (GhostNGram.checkLocal c959M c959S 1) c959tl.values = true := by
  decide +kernel
theorem c959tr_closed : every (GhostNGram.checkLocal c959M c959S 1) c959tr.values = true := by
  decide +kernel
theorem c959t_closed : every (GhostNGram.checkLocal c959M c959S 1) c959t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c959tl c959tr (by decide +kernel) c959tl_closed c959tr_closed
noncomputable def c959 : VerifiedNonhalting4 := ⟨c959M,
  GhostNGram.check_neverHalts c959M c959S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c959t_closed)⟩
noncomputable def c960M : Machine 4 := unpackMachine4 8469447287
noncomputable def c960t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf0f0cccc0f0f380f2033803333c4c313cc400c000030000c4ff1
noncomputable def c960S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c960t⟩
theorem c960t_closed : every (GhostNGram.checkLocal c960M c960S 1) c960t.values = true := by
  decide +kernel
noncomputable def c960 : VerifiedNonhalting4 := ⟨c960M,
  GhostNGram.check_neverHalts c960M c960S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c960t_closed)⟩
noncomputable def c961M : Machine 4 := unpackMachine4 8472647287
noncomputable def c961t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf0f0cccc0f0f380f2033803333c43313cc4031000000c30c4ff1
noncomputable def c961S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c961t⟩
theorem c961t_closed : every (GhostNGram.checkLocal c961M c961S 1) c961t.values = true := by
  decide +kernel
noncomputable def c961 : VerifiedNonhalting4 := ⟨c961M,
  GhostNGram.check_neverHalts c961M c961S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c961t_closed)⟩
noncomputable def c962M : Machine 4 := unpackMachine4 8501447287
noncomputable def c962t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3c3c333303c3fe03c80fe00cccf10cc4f3100c40000f0000c30c4ff1
noncomputable def c962S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c962t⟩
theorem c962t_closed : every (GhostNGram.checkLocal c962M c962S 1) c962t.values = true := by
  decide +kernel
noncomputable def c962 : VerifiedNonhalting4 := ⟨c962M,
  GhostNGram.check_neverHalts c962M c962S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c962t_closed)⟩
noncomputable def c963M : Machine 4 := unpackMachine4 7759047367
noncomputable def c963t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf303c0f20338c0300c4c3100030000030032
noncomputable def c963S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c963t⟩
theorem c963t_closed : every (GhostNGram.checkLocal c963M c963S 1) c963t.values = true := by
  decide +kernel
noncomputable def c963 : VerifiedNonhalting4 := ⟨c963M,
  GhostNGram.check_neverHalts c963M c963S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c963t_closed)⟩
noncomputable def c964M : Machine 4 := unpackMachine4 7765447367
noncomputable def c964t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3c3cf03303c0ce00c80f2300cc310030031cc00000c000300c300f31
noncomputable def c964S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c964t⟩
theorem c964t_closed : every (GhostNGram.checkLocal c964M c964S 1) c964t.values = true := by
  decide +kernel
noncomputable def c964 : VerifiedNonhalting4 := ⟨c964M,
  GhostNGram.check_neverHalts c964M c964S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c964t_closed)⟩
noncomputable def c965M : Machine 4 := unpackMachine4 7768647367
noncomputable def c965t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3c3cf03303c0ce00c80f2300c33100c4c31c300000c0033000030f31
noncomputable def c965S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c965t⟩
theorem c965t_closed : every (GhostNGram.checkLocal c965M c965S 1) c965t.values = true := by
  decide +kernel
noncomputable def c965 : VerifiedNonhalting4 := ⟨c965M,
  GhostNGram.check_neverHalts c965M c965S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c965t_closed)⟩
noncomputable def c966M : Machine 4 := unpackMachine4 7775047367
noncomputable def c966tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x331003003130c40c00003000cc030c0
noncomputable def c966tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c3cf03303cc0300c80f20338303
noncomputable def c966t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3889) c966tl c966tr
noncomputable def c966S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c966t⟩
theorem c966tl_closed : every (GhostNGram.checkLocal c966M c966S 1) c966tl.values = true := by
  decide +kernel
theorem c966tr_closed : every (GhostNGram.checkLocal c966M c966S 1) c966tr.values = true := by
  decide +kernel
theorem c966t_closed : every (GhostNGram.checkLocal c966M c966S 1) c966t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3889) c966tl c966tr (by decide +kernel) c966tl_closed c966tr_closed
noncomputable def c966 : VerifiedNonhalting4 := ⟨c966M,
  GhostNGram.check_neverHalts c966M c966S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c966t_closed)⟩
noncomputable def c967M : Machine 4 := unpackMachine4 7797447367
noncomputable def c967tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc31cf0000c00c70c00003000cc003c0
noncomputable def c967tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c3cf03303c0fe3cc403203c8c03
noncomputable def c967t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c967tl c967tr
noncomputable def c967S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c967t⟩
theorem c967tl_closed : every (GhostNGram.checkLocal c967M c967S 1) c967tl.values = true := by
  decide +kernel
theorem c967tr_closed : every (GhostNGram.checkLocal c967M c967S 1) c967tr.values = true := by
  decide +kernel
theorem c967t_closed : every (GhostNGram.checkLocal c967M c967S 1) c967t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c967tl c967tr (by decide +kernel) c967tl_closed c967tr_closed
noncomputable def c967 : VerifiedNonhalting4 := ⟨c967M,
  GhostNGram.check_neverHalts c967M c967S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c967t_closed)⟩
noncomputable def c968M : Machine 4 := unpackMachine4 7800647367
noncomputable def c968tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cc430c00c4c31c3033c00003000cc0000c
noncomputable def c968tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f3cc0f3c3cccf03f8c0300c80f20fc8f03
noncomputable def c968t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c968tl c968tr
noncomputable def c968S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c968t⟩
theorem c968tl_closed : every (GhostNGram.checkLocal c968M c968S 1) c968tl.values = true := by
  decide +kernel
theorem c968tr_closed : every (GhostNGram.checkLocal c968M c968S 1) c968tr.values = true := by
  decide +kernel
theorem c968t_closed : every (GhostNGram.checkLocal c968M c968S 1) c968t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c968tl c968tr (by decide +kernel) c968tl_closed c968tr_closed
noncomputable def c968 : VerifiedNonhalting4 := ⟨c968M,
  GhostNGram.check_neverHalts c968M c968S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c968t_closed)⟩
noncomputable def c969M : Machine 4 := unpackMachine4 7807047367
noncomputable def c969tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f0c033330cc03030c3c330c0cf003000003000cc0000c
noncomputable def c969tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc8f3200c8c32f0cbc313cc40310f333cc30c7f31
noncomputable def c969tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12492) c969tll c969tlr
noncomputable def c969trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfc0c0c3300fc033c0c0fe33f8c3e03c803ef0fbcfe
noncomputable def c969trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f3ffcf333fccf0f3cc0f3c3cfc3f30c3c3ff0c0cf
noncomputable def c969tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3267) c969trl c969trr
noncomputable def c969t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c969tl c969tr
noncomputable def c969S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c969t⟩
theorem c969tll_closed : every (GhostNGram.checkLocal c969M c969S 1) c969tll.values = true := by
  decide +kernel
theorem c969tlr_closed : every (GhostNGram.checkLocal c969M c969S 1) c969tlr.values = true := by
  decide +kernel
theorem c969tl_closed : every (GhostNGram.checkLocal c969M c969S 1) c969tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12492) c969tll c969tlr (by decide +kernel) c969tll_closed c969tlr_closed
theorem c969trl_closed : every (GhostNGram.checkLocal c969M c969S 1) c969trl.values = true := by
  decide +kernel
theorem c969trr_closed : every (GhostNGram.checkLocal c969M c969S 1) c969trr.values = true := by
  decide +kernel
theorem c969tr_closed : every (GhostNGram.checkLocal c969M c969S 1) c969tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3267) c969trl c969trr (by decide +kernel) c969trl_closed c969trr_closed
theorem c969t_closed : every (GhostNGram.checkLocal c969M c969S 1) c969t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c969tl c969tr (by decide +kernel) c969tl_closed c969tr_closed
noncomputable def c969 : VerifiedNonhalting4 := ⟨c969M,
  GhostNGram.check_neverHalts c969M c969S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c969t_closed)⟩
noncomputable def c970M : Machine 4 := unpackMachine4 7829447367
noncomputable def c970t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x303fc0f33c800e300f03100c8c0c000000c00c40f2
noncomputable def c970S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c970t⟩
theorem c970t_closed : every (GhostNGram.checkLocal c970M c970S 1) c970t.values = true := by
  decide +kernel
noncomputable def c970 : VerifiedNonhalting4 := ⟨c970M,
  GhostNGram.check_neverHalts c970M c970S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c970t_closed)⟩
noncomputable def c971M : Machine 4 := unpackMachine4 7832647367
noncomputable def c971t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x303fc0f33c800e300f03100c8c0c000000c00c40f2
noncomputable def c971S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c971t⟩
theorem c971t_closed : every (GhostNGram.checkLocal c971M c971S 1) c971t.values = true := by
  decide +kernel
noncomputable def c971 : VerifiedNonhalting4 := ⟨c971M,
  GhostNGram.check_neverHalts c971M c971S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c971t_closed)⟩
noncomputable def c972M : Machine 4 := unpackMachine4 7839047367
noncomputable def c972t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc0ff03c00333c800e300f03100c8c0c000000c00c40f2
noncomputable def c972S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c972t⟩
theorem c972t_closed : every (GhostNGram.checkLocal c972M c972S 1) c972t.values = true := by
  decide +kernel
noncomputable def c972 : VerifiedNonhalting4 := ⟨c972M,
  GhostNGram.check_neverHalts c972M c972S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c972t_closed)⟩
noncomputable def c973M : Machine 4 := unpackMachine4 7861447367
noncomputable def c973tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30f100cb0310cc73313030f0c00000c00030031
noncomputable def c973tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf33fc0f3c3ff0f300cf0333c8ff200f8c0f
noncomputable def c973t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c973tl c973tr
noncomputable def c973S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c973t⟩
theorem c973tl_closed : every (GhostNGram.checkLocal c973M c973S 1) c973tl.values = true := by
  decide +kernel
theorem c973tr_closed : every (GhostNGram.checkLocal c973M c973S 1) c973tr.values = true := by
  decide +kernel
theorem c973t_closed : every (GhostNGram.checkLocal c973M c973S 1) c973t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c973tl c973tr (by decide +kernel) c973tl_closed c973tr_closed
noncomputable def c973 : VerifiedNonhalting4 := ⟨c973M,
  GhostNGram.check_neverHalts c973M c973S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c973t_closed)⟩
noncomputable def c974M : Machine 4 := unpackMachine4 7864647367
noncomputable def c974tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc80f2ccc40f1c3c4f0c00c4c0c000000c0c33031
noncomputable def c974tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccff33fc0f3c3ff0f300cf030fc8ff200f8c0f
noncomputable def c974t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c974tl c974tr
noncomputable def c974S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c974t⟩
theorem c974tl_closed : every (GhostNGram.checkLocal c974M c974S 1) c974tl.values = true := by
  decide +kernel
theorem c974tr_closed : every (GhostNGram.checkLocal c974M c974S 1) c974tr.values = true := by
  decide +kernel
theorem c974t_closed : every (GhostNGram.checkLocal c974M c974S 1) c974t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c974tl c974tr (by decide +kernel) c974tl_closed c974tr_closed
noncomputable def c974 : VerifiedNonhalting4 := ⟨c974M,
  GhostNGram.check_neverHalts c974M c974S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c974t_closed)⟩
noncomputable def c975M : Machine 4 := unpackMachine4 7867847367
noncomputable def c975t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x303fc0f33c803e300f03100c8c0c000000c00c40f2
noncomputable def c975S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c975t⟩
theorem c975t_closed : every (GhostNGram.checkLocal c975M c975S 1) c975t.values = true := by
  decide +kernel
noncomputable def c975 : VerifiedNonhalting4 := ⟨c975M,
  GhostNGram.check_neverHalts c975M c975S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c975t_closed)⟩
noncomputable def c976M : Machine 4 := unpackMachine4 8386295367
noncomputable def c976t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0f00c80f230cc0310003c000030c0d
noncomputable def c976S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c976t⟩
theorem c976t_closed : every (GhostNGram.checkLocal c976M c976S 1) c976t.values = true := by
  decide +kernel
noncomputable def c976 : VerifiedNonhalting4 := ⟨c976M,
  GhostNGram.check_neverHalts c976M c976S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c976t_closed)⟩
noncomputable def c977M : Machine 4 := unpackMachine4 8386303367
noncomputable def c977t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303c03203c8c3300c400d0003c000030c0d
noncomputable def c977S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c977t⟩
theorem c977t_closed : every (GhostNGram.checkLocal c977M c977S 1) c977t.values = true := by
  decide +kernel
noncomputable def c977 : VerifiedNonhalting4 := ⟨c977M,
  GhostNGram.check_neverHalts c977M c977S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c977t_closed)⟩
noncomputable def c978M : Machine 4 := unpackMachine4 8386319367
noncomputable def c978t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303c0f230cc00f00c4c0d0003c000030032
noncomputable def c978S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c978t⟩
theorem c978t_closed : every (GhostNGram.checkLocal c978M c978S 1) c978t.values = true := by
  decide +kernel
noncomputable def c978 : VerifiedNonhalting4 := ⟨c978M,
  GhostNGram.check_neverHalts c978M c978S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c978t_closed)⟩
noncomputable def c979M : Machine 4 := unpackMachine4 8386383367
noncomputable def c979tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30f430c00c43f1f303fc00003c00fc0000c
noncomputable def c979tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f3cc0f3c3cccf0fc8c3303f403203c8f33
noncomputable def c979t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3901) c979tl c979tr
noncomputable def c979S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c979t⟩
theorem c979tl_closed : every (GhostNGram.checkLocal c979M c979S 1) c979tl.values = true := by
  decide +kernel
theorem c979tr_closed : every (GhostNGram.checkLocal c979M c979S 1) c979tr.values = true := by
  decide +kernel
theorem c979t_closed : every (GhostNGram.checkLocal c979M c979S 1) c979t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3901) c979tl c979tr (by decide +kernel) c979tl_closed c979tr_closed
noncomputable def c979 : VerifiedNonhalting4 := ⟨c979M,
  GhostNGram.check_neverHalts c979M c979S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c979t_closed)⟩
noncomputable def c980M : Machine 4 := unpackMachine4 8386399367
noncomputable def c980t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x33cc0f3c3cc3300c80f23cccc3d0030031fc00000f000300f300f3d
noncomputable def c980S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c980t⟩
theorem c980t_closed : every (GhostNGram.checkLocal c980M c980S 1) c980t.values = true := by
  decide +kernel
noncomputable def c980 : VerifiedNonhalting4 := ⟨c980M,
  GhostNGram.check_neverHalts c980M c980S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c980t_closed)⟩
noncomputable def c981M : Machine 4 := unpackMachine4 8469447367
noncomputable def c981t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3c3cf33303cfce03c8cce30cfff1fcc7cf100c4000003030cf0c4032
noncomputable def c981S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c981t⟩
theorem c981t_closed : every (GhostNGram.checkLocal c981M c981S 1) c981t.values = true := by
  decide +kernel
noncomputable def c981 : VerifiedNonhalting4 := ⟨c981M,
  GhostNGram.check_neverHalts c981M c981S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c981t_closed)⟩
noncomputable def c982M : Machine 4 := unpackMachine4 8475847367
noncomputable def c982t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3c3cf33303cfce0c38cce30cc032f3c7ff1f0c40000030031fcc40f2
noncomputable def c982S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c982t⟩
theorem c982t_closed : every (GhostNGram.checkLocal c982M c982S 1) c982t.values = true := by
  decide +kernel
noncomputable def c982 : VerifiedNonhalting4 := ⟨c982M,
  GhostNGram.check_neverHalts c982M c982S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c982t_closed)⟩
noncomputable def c983M : Machine 4 := unpackMachine4 8479047367
noncomputable def c983t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3c3cc0f0c3cc333338fce3ccc032f3c7ff1f0c40000030031fcc40f2
noncomputable def c983S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c983t⟩
theorem c983t_closed : every (GhostNGram.checkLocal c983M c983S 1) c983t.values = true := by
  decide +kernel
noncomputable def c983 : VerifiedNonhalting4 := ⟨c983M,
  GhostNGram.check_neverHalts c983M c983S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c983t_closed)⟩
noncomputable def c984M : Machine 4 := unpackMachine4 8507847367
noncomputable def c984tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cbcf1ffc403200c7c31000000c0c33f31
noncomputable def c984tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcf303cf0f333cc3333f83fe3ff8f33
noncomputable def c984t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c984tl c984tr
noncomputable def c984S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c984t⟩
theorem c984tl_closed : every (GhostNGram.checkLocal c984M c984S 1) c984tl.values = true := by
  decide +kernel
theorem c984tr_closed : every (GhostNGram.checkLocal c984M c984S 1) c984tr.values = true := by
  decide +kernel
theorem c984t_closed : every (GhostNGram.checkLocal c984M c984S 1) c984t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c984tl c984tr (by decide +kernel) c984tl_closed c984tr_closed
noncomputable def c984 : VerifiedNonhalting4 := ⟨c984M,
  GhostNGram.check_neverHalts c984M c984S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c984t_closed)⟩
noncomputable def c985M : Machine 4 := unpackMachine4 8511047367
noncomputable def c985tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffc7f31f3c403100003000033c31
noncomputable def c985tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3cc0f3c3cc3303c8cfe3ff8f33
noncomputable def c985t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c985tl c985tr
noncomputable def c985S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c985t⟩
theorem c985tl_closed : every (GhostNGram.checkLocal c985M c985S 1) c985tl.values = true := by
  decide +kernel
theorem c985tr_closed : every (GhostNGram.checkLocal c985M c985S 1) c985tr.values = true := by
  decide +kernel
theorem c985t_closed : every (GhostNGram.checkLocal c985M c985S 1) c985t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c985tl c985tr (by decide +kernel) c985tl_closed c985tr_closed
noncomputable def c985 : VerifiedNonhalting4 := ⟨c985M,
  GhostNGram.check_neverHalts c985M c985S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c985t_closed)⟩
noncomputable def c986M : Machine 4 := unpackMachine4 8258351427
noncomputable def c986t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0f30c80f2f00c0310000c0000f003d
noncomputable def c986S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c986t⟩
theorem c986t_closed : every (GhostNGram.checkLocal c986M c986S 1) c986t.values = true := by
  decide +kernel
noncomputable def c986 : VerifiedNonhalting4 := ⟨c986M,
  GhostNGram.check_neverHalts c986M c986S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c986t_closed)⟩
noncomputable def c987M : Machine 4 := unpackMachine4 8898351427
noncomputable def c987tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf4c3dfcf033c3cf003130f3cc000f3c000000c003303c3c
noncomputable def c987tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccff33cc0ff3cbc33f03fc3203cbf3d0cf4f3d30c8cf2
noncomputable def c987t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c987tl c987tr
noncomputable def c987S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c987t⟩
theorem c987tl_closed : every (GhostNGram.checkLocal c987M c987S 1) c987tl.values = true := by
  decide +kernel
theorem c987tr_closed : every (GhostNGram.checkLocal c987M c987S 1) c987tr.values = true := by
  decide +kernel
theorem c987t_closed : every (GhostNGram.checkLocal c987M c987S 1) c987t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c987tl c987tr (by decide +kernel) c987tl_closed c987tr_closed
noncomputable def c987 : VerifiedNonhalting4 := ⟨c987M,
  GhostNGram.check_neverHalts c987M c987S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c987t_closed)⟩
noncomputable def c988M : Machine 4 := unpackMachine4 8386399427
noncomputable def c988tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3cfc03cc000f03000000c00f000f00
noncomputable def c988tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf03ccc0f3c3cf3d00c403d30f40f2
noncomputable def c988t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3900) c988tl c988tr
noncomputable def c988S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c988t⟩
theorem c988tl_closed : every (GhostNGram.checkLocal c988M c988S 1) c988tl.values = true := by
  decide +kernel
theorem c988tr_closed : every (GhostNGram.checkLocal c988M c988S 1) c988tr.values = true := by
  decide +kernel
theorem c988t_closed : every (GhostNGram.checkLocal c988M c988S 1) c988t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3900) c988tl c988tr (by decide +kernel) c988tl_closed c988tr_closed
noncomputable def c988 : VerifiedNonhalting4 := ⟨c988M,
  GhostNGram.check_neverHalts c988M c988S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c988t_closed)⟩
noncomputable def c989M : Machine 4 := unpackMachine4 7771847447
noncomputable def c989tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33320c0c7303100ccbc03c00000003c300f00031
noncomputable def c989tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x300f0c30cf0c3fc30cc0cefccc800f20033bc0ce
noncomputable def c989t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62258) c989tl c989tr
noncomputable def c989S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 6 3 2 0xfcf0fc300), c989t⟩
theorem c989tl_closed : every (GhostNGram.checkLocal c989M c989S 2) c989tl.values = true := by
  decide +kernel
theorem c989tr_closed : every (GhostNGram.checkLocal c989M c989S 2) c989tr.values = true := by
  decide +kernel
theorem c989t_closed : every (GhostNGram.checkLocal c989M c989S 2) c989t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62258) c989tl c989tr (by decide +kernel) c989tl_closed c989tr_closed
noncomputable def c989 : VerifiedNonhalting4 := ⟨c989M,
  GhostNGram.check_neverHalts c989M c989S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c989t_closed)⟩
noncomputable def c990M : Machine 4 := unpackMachine4 7903047447
noncomputable def c990t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303c0ce0c0cc31000003c00c40f2
noncomputable def c990S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c990t⟩
theorem c990t_closed : every (GhostNGram.checkLocal c990M c990S 1) c990t.values = true := by
  decide +kernel
noncomputable def c990 : VerifiedNonhalting4 := ⟨c990M,
  GhostNGram.check_neverHalts c990M c990S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c990t_closed)⟩
noncomputable def c991M : Machine 4 := unpackMachine4 8543047447
noncomputable def c991tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf2f0c4f31fcc4031000003c30f0c31
noncomputable def c991tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc3c30f3c3cc0f0338cce0ccfc0f
noncomputable def c991t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c991tl c991tr
noncomputable def c991S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c991t⟩
theorem c991tl_closed : every (GhostNGram.checkLocal c991M c991S 1) c991tl.values = true := by
  decide +kernel
theorem c991tr_closed : every (GhostNGram.checkLocal c991M c991S 1) c991tr.values = true := by
  decide +kernel
theorem c991t_closed : every (GhostNGram.checkLocal c991M c991S 1) c991t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c991tl c991tr (by decide +kernel) c991tl_closed c991tr_closed
noncomputable def c991 : VerifiedNonhalting4 := ⟨c991M,
  GhostNGram.check_neverHalts c991M c991S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c991t_closed)⟩
noncomputable def c992M : Machine 4 := unpackMachine4 8607047447
noncomputable def c992tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf2f0c4f31fcc4031000003c30f0c31
noncomputable def c992tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc3c30f3c3cc0f333833333cfc0f
noncomputable def c992t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 206) c992tl c992tr
noncomputable def c992S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c992t⟩
theorem c992tl_closed : every (GhostNGram.checkLocal c992M c992S 1) c992tl.values = true := by
  decide +kernel
theorem c992tr_closed : every (GhostNGram.checkLocal c992M c992S 1) c992tr.values = true := by
  decide +kernel
theorem c992t_closed : every (GhostNGram.checkLocal c992M c992S 1) c992t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 206) c992tl c992tr (by decide +kernel) c992tl_closed c992tr_closed
noncomputable def c992 : VerifiedNonhalting4 := ⟨c992M,
  GhostNGram.check_neverHalts c992M c992S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c992t_closed)⟩
noncomputable def c993M : Machine 4 := unpackMachine4 8299847447
noncomputable def c993tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0c8c31f0c7c3c000003c30f0031
noncomputable def c993tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03fc03303ccfe30fbc3e03fbcfe
noncomputable def c993t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c993tl c993tr
noncomputable def c993S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c993t⟩
theorem c993tl_closed : every (GhostNGram.checkLocal c993M c993S 1) c993tl.values = true := by
  decide +kernel
theorem c993tr_closed : every (GhostNGram.checkLocal c993M c993S 1) c993tr.values = true := by
  decide +kernel
theorem c993t_closed : every (GhostNGram.checkLocal c993M c993S 1) c993t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c993tl c993tr (by decide +kernel) c993tl_closed c993tr_closed
noncomputable def c993 : VerifiedNonhalting4 := ⟨c993M,
  GhostNGram.check_neverHalts c993M c993S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c993t_closed)⟩
noncomputable def c994M : Machine 4 := unpackMachine4 8939847447
noncomputable def c994tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3203c8c3133c7cf13cf3f3c000003c0cf0031
noncomputable def c994tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccff33fffef0ccc0ff3f83fef0f80fe33f8ffe
noncomputable def c994t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c994tl c994tr
noncomputable def c994S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c994t⟩
theorem c994tl_closed : every (GhostNGram.checkLocal c994M c994S 1) c994tl.values = true := by
  decide +kernel
theorem c994tr_closed : every (GhostNGram.checkLocal c994M c994S 1) c994tr.values = true := by
  decide +kernel
theorem c994t_closed : every (GhostNGram.checkLocal c994M c994S 1) c994t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c994tl c994tr (by decide +kernel) c994tl_closed c994tr_closed
noncomputable def c994 : VerifiedNonhalting4 := ⟨c994M,
  GhostNGram.check_neverHalts c994M c994S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c994t_closed)⟩
noncomputable def c995M : Machine 4 := unpackMachine4 7765447467
noncomputable def c995tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xfc0c43032000c4f33cfccf0f03100cf0f03cfc0f0003c00003c0000c0f0333c
noncomputable def c995tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf00ffc03ff003fc338f0030c03ff0f20c33830f2fc0c800f23c3c8f0ce
noncomputable def c995t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61490) c995tl c995tr
noncomputable def c995S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0xfcf0c0), c995t⟩
theorem c995tl_closed : every (GhostNGram.checkLocal c995M c995S 2) c995tl.values = true := by
  decide +kernel
theorem c995tr_closed : every (GhostNGram.checkLocal c995M c995S 2) c995tr.values = true := by
  decide +kernel
theorem c995t_closed : every (GhostNGram.checkLocal c995M c995S 2) c995t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61490) c995tl c995tr (by decide +kernel) c995tl_closed c995tr_closed
noncomputable def c995 : VerifiedNonhalting4 := ⟨c995M,
  GhostNGram.check_neverHalts c995M c995S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c995t_closed)⟩
noncomputable def c996M : Machine 4 := unpackMachine4 7775047467
noncomputable def c996tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf0313f0c7ccc0000f00031f3003c30000003c00003003c0c0
noncomputable def c996tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3c0f00c3cfc033cc0c300f0c3383cce0c0c83c32003c8f003
noncomputable def c996t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62257) c996tl c996tr
noncomputable def c996S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 3 3 2 0xf0c0), c996t⟩
theorem c996tl_closed : every (GhostNGram.checkLocal c996M c996S 2) c996tl.values = true := by
  decide +kernel
theorem c996tr_closed : every (GhostNGram.checkLocal c996M c996S 2) c996tr.values = true := by
  decide +kernel
theorem c996t_closed : every (GhostNGram.checkLocal c996M c996S 2) c996t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62257) c996tl c996tr (by decide +kernel) c996tl_closed c996tr_closed
noncomputable def c996 : VerifiedNonhalting4 := ⟨c996M,
  GhostNGram.check_neverHalts c996M c996S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c996t_closed)⟩
noncomputable def c997M : Machine 4 := unpackMachine4 7797447467
noncomputable def c997t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf0030c03c3032003c830fe00ff0003100003c000000f0f031
noncomputable def c997S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0xf0c0), c997t⟩
theorem c997t_closed : every (GhostNGram.checkLocal c997M c997S 2) c997t.values = true := by
  decide +kernel
noncomputable def c997 : VerifiedNonhalting4 := ⟨c997M,
  GhostNGram.check_neverHalts c997M c997S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c997t_closed)⟩
noncomputable def c998M : Machine 4 := unpackMachine4 7807047467
noncomputable def c998tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc313f0c4003c000c4f03103c03cf0000003c000f3003c3c0
noncomputable def c998tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3c0f00f3cfc033fc0c300f0c3f83cfe0c0c83c32003c8f003
noncomputable def c998t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65329) c998tl c998tr
noncomputable def c998S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30fcc00), (unpackWindows 3 3 2 0xf0c0), c998t⟩
theorem c998tl_closed : every (GhostNGram.checkLocal c998M c998S 2) c998tl.values = true := by
  decide +kernel
theorem c998tr_closed : every (GhostNGram.checkLocal c998M c998S 2) c998tr.values = true := by
  decide +kernel
theorem c998t_closed : every (GhostNGram.checkLocal c998M c998S 2) c998t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65329) c998tl c998tr (by decide +kernel) c998tl_closed c998tr_closed
noncomputable def c998 : VerifiedNonhalting4 := ⟨c998M,
  GhostNGram.check_neverHalts c998M c998S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c998t_closed)⟩
noncomputable def c999M : Machine 4 := unpackMachine4 8130295467
noncomputable def c999t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303c0f2f00cc0d000003c00c4c32
noncomputable def c999S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c999t⟩
theorem c999t_closed : every (GhostNGram.checkLocal c999M c999S 1) c999t.values = true := by
  decide +kernel
noncomputable def c999 : VerifiedNonhalting4 := ⟨c999M,
  GhostNGram.check_neverHalts c999M c999S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c999t_closed)⟩
noncomputable def c1000M : Machine 4 := unpackMachine4 8130303467
noncomputable def c1000t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0f30c80f2f00c00d000003c00c4c0d
noncomputable def c1000S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1000t⟩
theorem c1000t_closed : every (GhostNGram.checkLocal c1000M c1000S 1) c1000t.values = true := by
  decide +kernel
noncomputable def c1000 : VerifiedNonhalting4 := ⟨c1000M,
  GhostNGram.check_neverHalts c1000M c1000S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1000t_closed)⟩
noncomputable def c1001M : Machine 4 := unpackMachine4 8130319467
noncomputable def c1001t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0f03cbc03003cc0d000003c00c4c32
noncomputable def c1001S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1001t⟩
theorem c1001t_closed : every (GhostNGram.checkLocal c1001M c1001S 1) c1001t.values = true := by
  decide +kernel
noncomputable def c1001 : VerifiedNonhalting4 := ⟨c1001M,
  GhostNGram.check_neverHalts c1001M c1001S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1001t_closed)⟩
noncomputable def c1002M : Machine 4 := unpackMachine4 8130383467
noncomputable def c1002tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ff7cfd0ff40fd30f7c3d33f40313cf3f3cf0f000000f0c3c0cf03f1
noncomputable def c1002tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fcff33cfcff03fc03303cccf3fcbcf20fc80f230cbc3233cbff2
noncomputable def c1002t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c1002tl c1002tr
noncomputable def c1002S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1002t⟩
theorem c1002tl_closed : every (GhostNGram.checkLocal c1002M c1002S 1) c1002tl.values = true := by
  decide +kernel
theorem c1002tr_closed : every (GhostNGram.checkLocal c1002M c1002S 1) c1002tr.values = true := by
  decide +kernel
theorem c1002t_closed : every (GhostNGram.checkLocal c1002M c1002S 1) c1002t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c1002tl c1002tr (by decide +kernel) c1002tl_closed c1002tr_closed
noncomputable def c1002 : VerifiedNonhalting4 := ⟨c1002M,
  GhostNGram.check_neverHalts c1002M c1002S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1002t_closed)⟩
noncomputable def c1003M : Machine 4 := unpackMachine4 8130399467
noncomputable def c1003t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcf303cf0ffc0c0f2f00fcc330c8c3d3cf403c000030000c4f32
noncomputable def c1003S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1003t⟩
theorem c1003t_closed : every (GhostNGram.checkLocal c1003M c1003S 1) c1003t.values = true := by
  decide +kernel
noncomputable def c1003 : VerifiedNonhalting4 := ⟨c1003M,
  GhostNGram.check_neverHalts c1003M c1003S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1003t_closed)⟩
noncomputable def c1004M : Machine 4 := unpackMachine4 8213447467
noncomputable def c1004t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303cc0ef00cc32000003c00c40f2
noncomputable def c1004S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1004t⟩
theorem c1004t_closed : every (GhostNGram.checkLocal c1004M c1004S 1) c1004t.values = true := by
  decide +kernel
noncomputable def c1004 : VerifiedNonhalting4 := ⟨c1004M,
  GhostNGram.check_neverHalts c1004M c1004S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1004t_closed)⟩
noncomputable def c1005M : Machine 4 := unpackMachine4 8223047467
noncomputable def c1005t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0f303bc03003cc32000003c00c40f2
noncomputable def c1005S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1005t⟩
theorem c1005t_closed : every (GhostNGram.checkLocal c1005M c1005S 1) c1005t.values = true := by
  decide +kernel
noncomputable def c1005 : VerifiedNonhalting4 := ⟨c1005M,
  GhostNGram.check_neverHalts c1005M c1005S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1005t_closed)⟩
noncomputable def c1006M : Machine 4 := unpackMachine4 8245447467
noncomputable def c1006t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0f03c8c3ef00c031000003c03f0c32
noncomputable def c1006S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1006t⟩
theorem c1006t_closed : every (GhostNGram.checkLocal c1006M c1006S 1) c1006t.values = true := by
  decide +kernel
noncomputable def c1006 : VerifiedNonhalting4 := ⟨c1006M,
  GhostNGram.check_neverHalts c1006M c1006S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1006t_closed)⟩
noncomputable def c1007M : Machine 4 := unpackMachine4 8255047467
noncomputable def c1007t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcf303cf0ffc0cf3ef00fcc303c8c323cc803c000030000c4c3e
noncomputable def c1007S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1007t⟩
theorem c1007t_closed : every (GhostNGram.checkLocal c1007M c1007S 1) c1007t.values = true := by
  decide +kernel
noncomputable def c1007 : VerifiedNonhalting4 := ⟨c1007M,
  GhostNGram.check_neverHalts c1007M c1007S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1007t_closed)⟩
noncomputable def c1008M : Machine 4 := unpackMachine4 8258247467
noncomputable def c1008t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc0f03cbc0300c400000f0c32
noncomputable def c1008S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1008t⟩
theorem c1008t_closed : every (GhostNGram.checkLocal c1008M c1008S 1) c1008t.values = true := by
  decide +kernel
noncomputable def c1008 : VerifiedNonhalting4 := ⟨c1008M,
  GhostNGram.check_neverHalts c1008M c1008S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1008t_closed)⟩
noncomputable def c1009M : Machine 4 := unpackMachine4 8386295467
noncomputable def c1009t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c33303fc32f034c3203cbc3c00c403c0003c0030f0c0d
noncomputable def c1009S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c1009t⟩
theorem c1009t_closed : every (GhostNGram.checkLocal c1009M c1009S 1) c1009t.values = true := by
  decide +kernel
noncomputable def c1009 : VerifiedNonhalting4 := ⟨c1009M,
  GhostNGram.check_neverHalts c1009M c1009S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1009t_closed)⟩
noncomputable def c1010M : Machine 4 := unpackMachine4 8386303467
noncomputable def c1010t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c33303fc0d30c80f200c400d0003c0000f0c0d
noncomputable def c1010S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c1010t⟩
theorem c1010t_closed : every (GhostNGram.checkLocal c1010M c1010S 1) c1010t.values = true := by
  decide +kernel
noncomputable def c1010 : VerifiedNonhalting4 := ⟨c1010M,
  GhostNGram.check_neverHalts c1010M c1010S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1010t_closed)⟩
noncomputable def c1011M : Machine 4 := unpackMachine4 8386319467
noncomputable def c1011t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c0f003cc0f03c8c32f0cbc333037c3c00c403c0003c0030f3c0d
noncomputable def c1011S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c1011t⟩
theorem c1011t_closed : every (GhostNGram.checkLocal c1011M c1011S 1) c1011t.values = true := by
  decide +kernel
noncomputable def c1011 : VerifiedNonhalting4 := ⟨c1011M,
  GhostNGram.check_neverHalts c1011M c1011S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1011t_closed)⟩
noncomputable def c1012M : Machine 4 := unpackMachine4 8386383467
noncomputable def c1012tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff4cfdf3f7c3d0fc4c3d03f7f3c0cf0f3c30f0000f00003cf0f0031
noncomputable def c1012tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff3fccf3f3fc0ff0ccc0f333cff2f3c83f203cbffd30cbc3233cbff2
noncomputable def c1012t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c1012tl c1012tr
noncomputable def c1012S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1012t⟩
theorem c1012tl_closed : every (GhostNGram.checkLocal c1012M c1012S 1) c1012tl.values = true := by
  decide +kernel
theorem c1012tr_closed : every (GhostNGram.checkLocal c1012M c1012S 1) c1012tr.values = true := by
  decide +kernel
theorem c1012t_closed : every (GhostNGram.checkLocal c1012M c1012S 1) c1012t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c1012tl c1012tr (by decide +kernel) c1012tl_closed c1012tr_closed
noncomputable def c1012 : VerifiedNonhalting4 := ⟨c1012M,
  GhostNGram.check_neverHalts c1012M c1012S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1012t_closed)⟩
noncomputable def c1013M : Machine 4 := unpackMachine4 8386399467
noncomputable def c1013tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcf7c3d3cf40313cf3f3c30f7c3c00f0c3cfc00000f000300f30033c
noncomputable def c1013tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf33c0cf333cf0f303fc0ffc3ff33f3cbc3303cbc323ccbf3233cbcf3
noncomputable def c1013t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c1013tl c1013tr
noncomputable def c1013S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c1013t⟩
theorem c1013tl_closed : every (GhostNGram.checkLocal c1013M c1013S 1) c1013tl.values = true := by
  decide +kernel
theorem c1013tr_closed : every (GhostNGram.checkLocal c1013M c1013S 1) c1013tr.values = true := by
  decide +kernel
theorem c1013t_closed : every (GhostNGram.checkLocal c1013M c1013S 1) c1013t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c1013tl c1013tr (by decide +kernel) c1013tl_closed c1013tr_closed
noncomputable def c1013 : VerifiedNonhalting4 := ⟨c1013M,
  GhostNGram.check_neverHalts c1013M c1013S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1013t_closed)⟩
noncomputable def c1014M : Machine 4 := unpackMachine4 8469447467
noncomputable def c1014tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c313cf3f3c00c7c3c000003c30f033c
noncomputable def c1014tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0ff33bc33303fcf2f0c80f233c8cce
noncomputable def c1014t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c1014tl c1014tr
noncomputable def c1014S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1014t⟩
theorem c1014tl_closed : every (GhostNGram.checkLocal c1014M c1014S 1) c1014tl.values = true := by
  decide +kernel
theorem c1014tr_closed : every (GhostNGram.checkLocal c1014M c1014S 1) c1014tr.values = true := by
  decide +kernel
theorem c1014t_closed : every (GhostNGram.checkLocal c1014M c1014S 1) c1014t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c1014tl c1014tr (by decide +kernel) c1014tl_closed c1014tr_closed
noncomputable def c1014 : VerifiedNonhalting4 := ⟨c1014M,
  GhostNGram.check_neverHalts c1014M c1014S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1014t_closed)⟩
noncomputable def c1015M : Machine 4 := unpackMachine4 8475847467
noncomputable def c1015tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xff31ffcc7fc313ccc7f3313c0c7f03100000003c000c4fc31
noncomputable def c1015tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc320f0cbfff1000c830323cfc7f3f1fc3c4fcf1ff3c4fff1
noncomputable def c1015tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61681) c1015tll c1015tlr
noncomputable def c1015trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33ce3cf38f0ce0f338fcce03c383f0e03038030e0cc3830ce
noncomputable def c1015trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x300f0f03cf3330fcccff330f0ccfc333ff3830333c0cc3333
noncomputable def c1015tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16334) c1015trl c1015trr
noncomputable def c1015t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 242) c1015tl c1015tr
noncomputable def c1015S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c1015t⟩
theorem c1015tll_closed : every (GhostNGram.checkLocal c1015M c1015S 2) c1015tll.values = true := by
  decide +kernel
theorem c1015tlr_closed : every (GhostNGram.checkLocal c1015M c1015S 2) c1015tlr.values = true := by
  decide +kernel
theorem c1015tl_closed : every (GhostNGram.checkLocal c1015M c1015S 2) c1015tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61681) c1015tll c1015tlr (by decide +kernel) c1015tll_closed c1015tlr_closed
theorem c1015trl_closed : every (GhostNGram.checkLocal c1015M c1015S 2) c1015trl.values = true := by
  decide +kernel
theorem c1015trr_closed : every (GhostNGram.checkLocal c1015M c1015S 2) c1015trr.values = true := by
  decide +kernel
theorem c1015tr_closed : every (GhostNGram.checkLocal c1015M c1015S 2) c1015tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16334) c1015trl c1015trr (by decide +kernel) c1015trl_closed c1015trr_closed
theorem c1015t_closed : every (GhostNGram.checkLocal c1015M c1015S 2) c1015t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 242) c1015tl c1015tr (by decide +kernel) c1015tl_closed c1015tr_closed
noncomputable def c1015 : VerifiedNonhalting4 := ⟨c1015M,
  GhostNGram.check_neverHalts c1015M c1015S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1015t_closed)⟩
noncomputable def c1016M : Machine 4 := unpackMachine4 8501447467
noncomputable def c1016t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c33303ccfe30c80f2f3fbffc00c43fc000003c3ff3c31
noncomputable def c1016S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1016t⟩
theorem c1016t_closed : every (GhostNGram.checkLocal c1016M c1016S 1) c1016t.values = true := by
  decide +kernel
noncomputable def c1016 : VerifiedNonhalting4 := ⟨c1016M,
  GhostNGram.check_neverHalts c1016M c1016S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1016t_closed)⟩
noncomputable def c1017M : Machine 4 := unpackMachine4 8507847467
noncomputable def c1017tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33cbcf2f0cbc3130c80f2fcf033c3cf0c3c000003cf0f0031
noncomputable def c1017tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f3ffcf333cc0ff03fccffff83fe3ff8cfe3fcbff2f3fbc33
noncomputable def c1017t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c1017tl c1017tr
noncomputable def c1017S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1017t⟩
theorem c1017tl_closed : every (GhostNGram.checkLocal c1017M c1017S 1) c1017tl.values = true := by
  decide +kernel
theorem c1017tr_closed : every (GhostNGram.checkLocal c1017M c1017S 1) c1017tr.values = true := by
  decide +kernel
theorem c1017t_closed : every (GhostNGram.checkLocal c1017M c1017S 1) c1017t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c1017tl c1017tr (by decide +kernel) c1017tl_closed c1017tr_closed
noncomputable def c1017 : VerifiedNonhalting4 := ⟨c1017M,
  GhostNGram.check_neverHalts c1017M c1017S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1017t_closed)⟩
noncomputable def c1018M : Machine 4 := unpackMachine4 8511047467
noncomputable def c1018tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3c83032fc0c800313fcf3ff3cfc0c40f3c3ccf3f33cfc0f00000000f0f03c0ccf03f3c
noncomputable def c1018tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3f3cf0cf3cf3cf3c33c300ffc03ff0cf3c0ccf0fefc3f8f3f2fc3c833f2fcfcbf033
noncomputable def c1018t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61682) c1018tl c1018tr
noncomputable def c1018S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c1018t⟩
theorem c1018tl_closed : every (GhostNGram.checkLocal c1018M c1018S 2) c1018tl.values = true := by
  decide +kernel
theorem c1018tr_closed : every (GhostNGram.checkLocal c1018M c1018S 2) c1018tr.values = true := by
  decide +kernel
theorem c1018t_closed : every (GhostNGram.checkLocal c1018M c1018S 2) c1018t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61682) c1018tl c1018tr (by decide +kernel) c1018tl_closed c1018tr_closed
noncomputable def c1018 : VerifiedNonhalting4 := ⟨c1018M,
  GhostNGram.check_neverHalts c1018M c1018S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1018t_closed)⟩
noncomputable def c1019M : Machine 4 := unpackMachine4 8735047467
noncomputable def c1019t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0f03cbc0ef0cc031000003c33f0c32
noncomputable def c1019S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1019t⟩
theorem c1019t_closed : every (GhostNGram.checkLocal c1019M c1019S 1) c1019t.values = true := by
  decide +kernel
noncomputable def c1019 : VerifiedNonhalting4 := ⟨c1019M,
  GhostNGram.check_neverHalts c1019M c1019S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1019t_closed)⟩
noncomputable def c1020M : Machine 4 := unpackMachine4 8767047467
noncomputable def c1020tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc7f3c33f3cfcf0f033c000003c30f0f3c
noncomputable def c1020tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf33cc0ff03cccff3cbc3ef0c80f233cbc33
noncomputable def c1020t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c1020tl c1020tr
noncomputable def c1020S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1020t⟩
theorem c1020tl_closed : every (GhostNGram.checkLocal c1020M c1020S 1) c1020tl.values = true := by
  decide +kernel
theorem c1020tr_closed : every (GhostNGram.checkLocal c1020M c1020S 1) c1020tr.values = true := by
  decide +kernel
theorem c1020t_closed : every (GhostNGram.checkLocal c1020M c1020S 1) c1020t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c1020tl c1020tr (by decide +kernel) c1020tl_closed c1020tr_closed
noncomputable def c1020 : VerifiedNonhalting4 := ⟨c1020M,
  GhostNGram.check_neverHalts c1020M c1020S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1020t_closed)⟩
noncomputable def c1021M : Machine 4 := unpackMachine4 8770295467
noncomputable def c1021tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccd3cf3f3c00c7c3c000003c30f033c
noncomputable def c1021tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03fc33303ccf230cbc3203cbcf2
noncomputable def c1021t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c1021tl c1021tr
noncomputable def c1021S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1021t⟩
theorem c1021tl_closed : every (GhostNGram.checkLocal c1021M c1021S 1) c1021tl.values = true := by
  decide +kernel
theorem c1021tr_closed : every (GhostNGram.checkLocal c1021M c1021S 1) c1021tr.values = true := by
  decide +kernel
theorem c1021t_closed : every (GhostNGram.checkLocal c1021M c1021S 1) c1021t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c1021tl c1021tr (by decide +kernel) c1021tl_closed c1021tr_closed
noncomputable def c1021 : VerifiedNonhalting4 := ⟨c1021M,
  GhostNGram.check_neverHalts c1021M c1021S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1021t_closed)⟩
noncomputable def c1022M : Machine 4 := unpackMachine4 8770303467
noncomputable def c1022t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf0fffccc0ffccc0f2f0cfcf330c8ccd3f34031000003c0c34f32
noncomputable def c1022S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1022t⟩
theorem c1022t_closed : every (GhostNGram.checkLocal c1022M c1022S 1) c1022t.values = true := by
  decide +kernel
noncomputable def c1022 : VerifiedNonhalting4 := ⟨c1022M,
  GhostNGram.check_neverHalts c1022M c1022S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1022t_closed)⟩
noncomputable def c1023M : Machine 4 := unpackMachine4 8770319467
noncomputable def c1023t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf0f303c30ff3cfc33fccfff33cc8fcd30c8031000003c33340f2
noncomputable def c1023S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1023t⟩
theorem c1023t_closed : every (GhostNGram.checkLocal c1023M c1023S 1) c1023t.values = true := by
  decide +kernel
noncomputable def c1023 : VerifiedNonhalting4 := ⟨c1023M,
  GhostNGram.check_neverHalts c1023M c1023S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1023t_closed)⟩
noncomputable def c1024M : Machine 4 := unpackMachine4 8770383467
noncomputable def c1024tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ff7ffdf3f43f133f43fdfcf033c3cf0c3c000003cf0f0031
noncomputable def c1024tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f3ffcf333cc0ff03fccfffc83f23fc8cf2f0c80f2f3cbc33
noncomputable def c1024t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c1024tl c1024tr
noncomputable def c1024S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1024t⟩
theorem c1024tl_closed : every (GhostNGram.checkLocal c1024M c1024S 1) c1024tl.values = true := by
  decide +kernel
theorem c1024tr_closed : every (GhostNGram.checkLocal c1024M c1024S 1) c1024tr.values = true := by
  decide +kernel
theorem c1024t_closed : every (GhostNGram.checkLocal c1024M c1024S 1) c1024t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c1024tl c1024tr (by decide +kernel) c1024tl_closed c1024tr_closed
noncomputable def c1024 : VerifiedNonhalting4 := ⟨c1024M,
  GhostNGram.check_neverHalts c1024M c1024S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1024t_closed)⟩
noncomputable def c1025M : Machine 4 := unpackMachine4 8770399467
noncomputable def c1025t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3cc0f3c3fcf3f0cff33ffccf323ff4c3200c40000c0003c33f40f2
noncomputable def c1025S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1025t⟩
theorem c1025t_closed : every (GhostNGram.checkLocal c1025M c1025S 1) c1025t.values = true := by
  decide +kernel
noncomputable def c1025 : VerifiedNonhalting4 := ⟨c1025M,
  GhostNGram.check_neverHalts c1025M c1025S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1025t_closed)⟩
noncomputable def c1026M : Machine 4 := unpackMachine4 8853447467
noncomputable def c1026tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc323cf3f3c00c7c3c000003c30f033c
noncomputable def c1026tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03fc33303ccce03c8cf2f3cbcce
noncomputable def c1026t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c1026tl c1026tr
noncomputable def c1026S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1026t⟩
theorem c1026tl_closed : every (GhostNGram.checkLocal c1026M c1026S 1) c1026tl.values = true := by
  decide +kernel
theorem c1026tr_closed : every (GhostNGram.checkLocal c1026M c1026S 1) c1026tr.values = true := by
  decide +kernel
theorem c1026t_closed : every (GhostNGram.checkLocal c1026M c1026S 1) c1026t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c1026tl c1026tr (by decide +kernel) c1026tl_closed c1026tr_closed
noncomputable def c1026 : VerifiedNonhalting4 := ⟨c1026M,
  GhostNGram.check_neverHalts c1026M c1026S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1026t_closed)⟩
noncomputable def c1027M : Machine 4 := unpackMachine4 8863047467
noncomputable def c1027t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf0f303c30ff3cfc33fccfff33338f3203c8031000003c30c8fce
noncomputable def c1027S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1027t⟩
theorem c1027t_closed : every (GhostNGram.checkLocal c1027M c1027S 1) c1027t.values = true := by
  decide +kernel
noncomputable def c1027 : VerifiedNonhalting4 := ⟨c1027M,
  GhostNGram.check_neverHalts c1027M c1027S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1027t_closed)⟩
noncomputable def c1028M : Machine 4 := unpackMachine4 8885447467
noncomputable def c1028t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0f03c8cfef0cc031000003c0ff0c32
noncomputable def c1028S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1028t⟩
theorem c1028t_closed : every (GhostNGram.checkLocal c1028M c1028S 1) c1028t.values = true := by
  decide +kernel
noncomputable def c1028 : VerifiedNonhalting4 := ⟨c1028M,
  GhostNGram.check_neverHalts c1028M c1028S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1028t_closed)⟩
noncomputable def c1029M : Machine 4 := unpackMachine4 8895047467
noncomputable def c1029t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3cc0f3c3fcf3f0cff33ffcccfe3cc80f200c40000c0003c30c8ffe
noncomputable def c1029S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1029t⟩
theorem c1029t_closed : every (GhostNGram.checkLocal c1029M c1029S 1) c1029t.values = true := by
  decide +kernel
noncomputable def c1029 : VerifiedNonhalting4 := ⟨c1029M,
  GhostNGram.check_neverHalts c1029M c1029S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1029t_closed)⟩
noncomputable def c1030M : Machine 4 := unpackMachine4 8898247467
noncomputable def c1030tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc323cf3f3c00c7c3c000003c30f033c
noncomputable def c1030tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33fc0f333fc3303c8cf2f3c8c0f
noncomputable def c1030t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c1030tl c1030tr
noncomputable def c1030S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1030t⟩
theorem c1030tl_closed : every (GhostNGram.checkLocal c1030M c1030S 1) c1030tl.values = true := by
  decide +kernel
theorem c1030tr_closed : every (GhostNGram.checkLocal c1030M c1030S 1) c1030tr.values = true := by
  decide +kernel
theorem c1030t_closed : every (GhostNGram.checkLocal c1030M c1030S 1) c1030t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c1030tl c1030tr (by decide +kernel) c1030tl_closed c1030tr_closed
noncomputable def c1030 : VerifiedNonhalting4 := ⟨c1030M,
  GhostNGram.check_neverHalts c1030M c1030S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1030t_closed)⟩
noncomputable def c1031M : Machine 4 := unpackMachine4 7759047487
noncomputable def c1031t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303c0ce300c00f00c4c31000300000f00f2
noncomputable def c1031S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1031t⟩
theorem c1031t_closed : every (GhostNGram.checkLocal c1031M c1031S 1) c1031t.values = true := by
  decide +kernel
noncomputable def c1031 : VerifiedNonhalting4 := ⟨c1031M,
  GhostNGram.check_neverHalts c1031M c1031S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1031t_closed)⟩
noncomputable def c1032M : Machine 4 := unpackMachine4 7765447487
noncomputable def c1032t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf0f3c0cc0f0338f3103c8c0300c70c000f03000003000cc00c31
noncomputable def c1032S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1032t⟩
theorem c1032t_closed : every (GhostNGram.checkLocal c1032M c1032S 1) c1032t.values = true := by
  decide +kernel
noncomputable def c1032 : VerifiedNonhalting4 := ⟨c1032M,
  GhostNGram.check_neverHalts c1032M c1032S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1032t_closed)⟩
noncomputable def c1033M : Machine 4 := unpackMachine4 7768647487
noncomputable def c1033t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf0f3c0cc0f0338f3103c8c0330c403c00c73000003000c300331
noncomputable def c1033S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1033t⟩
theorem c1033t_closed : every (GhostNGram.checkLocal c1033M c1033S 1) c1033t.values = true := by
  decide +kernel
noncomputable def c1033 : VerifiedNonhalting4 := ⟨c1033M,
  GhostNGram.check_neverHalts c1033M c1033S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1033t_closed)⟩
noncomputable def c1034M : Machine 4 := unpackMachine4 7775047487
noncomputable def c1034tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30c403c00c40c00003000cc030c0
noncomputable def c1034tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c3cf03303cc033cc40f20338303
noncomputable def c1034t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c1034tl c1034tr
noncomputable def c1034S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1034t⟩
theorem c1034tl_closed : every (GhostNGram.checkLocal c1034M c1034S 1) c1034tl.values = true := by
  decide +kernel
theorem c1034tr_closed : every (GhostNGram.checkLocal c1034M c1034S 1) c1034tr.values = true := by
  decide +kernel
theorem c1034t_closed : every (GhostNGram.checkLocal c1034M c1034S 1) c1034t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c1034tl c1034tr (by decide +kernel) c1034tl_closed c1034tr_closed
noncomputable def c1034 : VerifiedNonhalting4 := ⟨c1034M,
  GhostNGram.check_neverHalts c1034M c1034S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1034t_closed)⟩
noncomputable def c1035M : Machine 4 := unpackMachine4 7797447487
noncomputable def c1035tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc73c000f30c00003000cc003c0
noncomputable def c1035tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c3cf03303c0fe0cc4f3103c8c03
noncomputable def c1035t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3121) c1035tl c1035tr
noncomputable def c1035S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1035t⟩
theorem c1035tl_closed : every (GhostNGram.checkLocal c1035M c1035S 1) c1035tl.values = true := by
  decide +kernel
theorem c1035tr_closed : every (GhostNGram.checkLocal c1035M c1035S 1) c1035tr.values = true := by
  decide +kernel
theorem c1035t_closed : every (GhostNGram.checkLocal c1035M c1035S 1) c1035t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3121) c1035tl c1035tr (by decide +kernel) c1035tl_closed c1035tr_closed
noncomputable def c1035 : VerifiedNonhalting4 := ⟨c1035M,
  GhostNGram.check_neverHalts c1035M c1035S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1035t_closed)⟩
noncomputable def c1036M : Machine 4 := unpackMachine4 7800647487
noncomputable def c1036tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc3fc03cf0cf3c303f0c03c00000c000000f0c33c
noncomputable def c1036tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33ff1ccfc40ff10ffc403f1000c43031cc0c433f1
noncomputable def c1036tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53244) c1036tll c1036tlr
noncomputable def c1036trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33c30c00f3003cc30c0ffe03fc800fe303f8cffe
noncomputable def c1036trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33fcf0cf3f33cf0ff3f300f0ff0f3fc30c03f30cf
noncomputable def c1036tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209859) c1036trl c1036trr
noncomputable def c1036t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 242) c1036tl c1036tr
noncomputable def c1036S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0xcc3300), c1036t⟩
theorem c1036tll_closed : every (GhostNGram.checkLocal c1036M c1036S 2) c1036tll.values = true := by
  decide +kernel
theorem c1036tlr_closed : every (GhostNGram.checkLocal c1036M c1036S 2) c1036tlr.values = true := by
  decide +kernel
theorem c1036tl_closed : every (GhostNGram.checkLocal c1036M c1036S 2) c1036tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53244) c1036tll c1036tlr (by decide +kernel) c1036tll_closed c1036tlr_closed
theorem c1036trl_closed : every (GhostNGram.checkLocal c1036M c1036S 2) c1036trl.values = true := by
  decide +kernel
theorem c1036trr_closed : every (GhostNGram.checkLocal c1036M c1036S 2) c1036trr.values = true := by
  decide +kernel
theorem c1036tr_closed : every (GhostNGram.checkLocal c1036M c1036S 2) c1036tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209859) c1036trl c1036trr (by decide +kernel) c1036trl_closed c1036trr_closed
theorem c1036t_closed : every (GhostNGram.checkLocal c1036M c1036S 2) c1036t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 242) c1036tl c1036tr (by decide +kernel) c1036tl_closed c1036tr_closed
noncomputable def c1036 : VerifiedNonhalting4 := ⟨c1036M,
  GhostNGram.check_neverHalts c1036M c1036S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1036t_closed)⟩
noncomputable def c1037M : Machine 4 := unpackMachine4 7807047487
noncomputable def c1037t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3303c0f203f8c0303f0031000300000f0c31
noncomputable def c1037S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1037t⟩
theorem c1037t_closed : every (GhostNGram.checkLocal c1037M c1037S 1) c1037t.values = true := by
  decide +kernel
noncomputable def c1037 : VerifiedNonhalting4 := ⟨c1037M,
  GhostNGram.check_neverHalts c1037M c1037S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1037t_closed)⟩
noncomputable def c1038M : Machine 4 := unpackMachine4 8386295487
noncomputable def c1038t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303c0f230cc0310003c0000f0c0d
noncomputable def c1038S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1038t⟩
theorem c1038t_closed : every (GhostNGram.checkLocal c1038M c1038S 1) c1038t.values = true := by
  decide +kernel
noncomputable def c1038 : VerifiedNonhalting4 := ⟨c1038M,
  GhostNGram.check_neverHalts c1038M c1038S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1038t_closed)⟩
noncomputable def c1039M : Machine 4 := unpackMachine4 8386303487
noncomputable def c1039t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0f30340f230cc0310003c0000f000d
noncomputable def c1039S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1039t⟩
theorem c1039t_closed : every (GhostNGram.checkLocal c1039M c1039S 1) c1039t.values = true := by
  decide +kernel
noncomputable def c1039 : VerifiedNonhalting4 := ⟨c1039M,
  GhostNGram.check_neverHalts c1039M c1039S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1039t_closed)⟩
noncomputable def c1040M : Machine 4 := unpackMachine4 8386319487
noncomputable def c1040t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0f03c8c33003c0310003c0000f0c0d
noncomputable def c1040S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1040t⟩
theorem c1040t_closed : every (GhostNGram.checkLocal c1040M c1040S 1) c1040t.values = true := by
  decide +kernel
noncomputable def c1040 : VerifiedNonhalting4 := ⟨c1040M,
  GhostNGram.check_neverHalts c1040M c1040S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1040t_closed)⟩
noncomputable def c1041M : Machine 4 := unpackMachine4 8386375487
noncomputable def c1041t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0f30f40f230cc0fc0003c0000f0031
noncomputable def c1041S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1041t⟩
theorem c1041t_closed : every (GhostNGram.checkLocal c1041M c1041S 1) c1041t.values = true := by
  decide +kernel
noncomputable def c1041 : VerifiedNonhalting4 := ⟨c1041M,
  GhostNGram.check_neverHalts c1041M c1041S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1041t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part079
