import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part187
noncomputable def c1470M : Machine 4 := unpackMachine4 15213343217
noncomputable def c1470tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc3100cc4fcf03cfc0fff03ccc0ff30000c0f0303f0c0f0f0
noncomputable def c1470tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3f343ccd00f3433cd0033430cd003c4030d03c340ccd
noncomputable def c1470tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3889) c1470tll c1470tlr
noncomputable def c1470trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc0cc0f3e003f80cfe000f80c3e003080cc200f08033e
noncomputable def c1470trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfcfc303f0f0fc333f0f3cc33f30cccc3f330c3cc3ff3
noncomputable def c1470tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15411) c1470trl c1470trr
noncomputable def c1470t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16333) c1470tl c1470tr
noncomputable def c1470S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c1470t⟩
theorem c1470tll_closed : every (GhostNGram.checkLocal c1470M c1470S 2) c1470tll.values = true := by
  decide +kernel
theorem c1470tlr_closed : every (GhostNGram.checkLocal c1470M c1470S 2) c1470tlr.values = true := by
  decide +kernel
theorem c1470tl_closed : every (GhostNGram.checkLocal c1470M c1470S 2) c1470tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3889) c1470tll c1470tlr (by decide +kernel) c1470tll_closed c1470tlr_closed
theorem c1470trl_closed : every (GhostNGram.checkLocal c1470M c1470S 2) c1470trl.values = true := by
  decide +kernel
theorem c1470trr_closed : every (GhostNGram.checkLocal c1470M c1470S 2) c1470trr.values = true := by
  decide +kernel
theorem c1470tr_closed : every (GhostNGram.checkLocal c1470M c1470S 2) c1470tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15411) c1470trl c1470trr (by decide +kernel) c1470trl_closed c1470trr_closed
theorem c1470t_closed : every (GhostNGram.checkLocal c1470M c1470S 2) c1470t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16333) c1470tl c1470tr (by decide +kernel) c1470tl_closed c1470tr_closed
noncomputable def c1470 : VerifiedNonhalting4 := ⟨c1470M,
  GhostNGram.check_neverHalts c1470M c1470S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1470t_closed)⟩
noncomputable def c1471M : Machine 4 := unpackMachine4 15277343217
noncomputable def c1471tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3ccd03c3430cd003c4fff0030c4030d3f3c0ff303c3c0fc30000c0f0303ccc0f3f0
noncomputable def c1471tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3f3f0f0fc333f0fccc3c330cccc303f033f80c3e003f803c20ff3400c2000f83033
noncomputable def c1471t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13261) c1471tl c1471tr
noncomputable def c1471S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c1471t⟩
theorem c1471tl_closed : every (GhostNGram.checkLocal c1471M c1471S 2) c1471tl.values = true := by
  decide +kernel
theorem c1471tr_closed : every (GhostNGram.checkLocal c1471M c1471S 2) c1471tr.values = true := by
  decide +kernel
theorem c1471t_closed : every (GhostNGram.checkLocal c1471M c1471S 2) c1471t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13261) c1471tl c1471tr (by decide +kernel) c1471tl_closed c1471tr_closed
noncomputable def c1471 : VerifiedNonhalting4 := ⟨c1471M,
  GhostNGram.check_neverHalts c1471M c1471S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1471t_closed)⟩
noncomputable def c1472M : Machine 4 := unpackMachine4 14253351217
noncomputable def c1472tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc023334002c00b0f100c3c3003c700d
noncomputable def c1472tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30ff0fe330f33ecf08fc20cf80fe
noncomputable def c1472t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c1472tl c1472tr
noncomputable def c1472S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1472t⟩
theorem c1472tl_closed : every (GhostNGram.checkLocal c1472M c1472S 1) c1472tl.values = true := by
  decide +kernel
theorem c1472tr_closed : every (GhostNGram.checkLocal c1472M c1472S 1) c1472tr.values = true := by
  decide +kernel
theorem c1472t_closed : every (GhostNGram.checkLocal c1472M c1472S 1) c1472t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c1472tl c1472tr (by decide +kernel) c1472tl_closed c1472tr_closed
noncomputable def c1472 : VerifiedNonhalting4 := ⟨c1472M,
  GhostNGram.check_neverHalts c1472M c1472S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1472t_closed)⟩
noncomputable def c1473M : Machine 4 := unpackMachine4 14317351217
noncomputable def c1473tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33c2000b0020f0b0f100c3c3003c4ccd
noncomputable def c1473tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fcc03330c0fec0f833eccfb0fe
noncomputable def c1473t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4034) c1473tl c1473tr
noncomputable def c1473S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1473t⟩
theorem c1473tl_closed : every (GhostNGram.checkLocal c1473M c1473S 1) c1473tl.values = true := by
  decide +kernel
theorem c1473tr_closed : every (GhostNGram.checkLocal c1473M c1473S 1) c1473tr.values = true := by
  decide +kernel
theorem c1473t_closed : every (GhostNGram.checkLocal c1473M c1473S 1) c1473t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4034) c1473tl c1473tr (by decide +kernel) c1473tl_closed c1473tr_closed
noncomputable def c1473 : VerifiedNonhalting4 := ⟨c1473M,
  GhostNGram.check_neverHalts c1473M c1473S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1473t_closed)⟩
noncomputable def c1474M : Machine 4 := unpackMachine4 14381351217
noncomputable def c1474tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc2c30b30233343023c0b0f10337c3000c0c3003c70cd
noncomputable def c1474tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x303f30fcc03000f003330f33e03f803ecf08fc20cfb0fe
noncomputable def c1474t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c1474tl c1474tr
noncomputable def c1474S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1474t⟩
theorem c1474tl_closed : every (GhostNGram.checkLocal c1474M c1474S 1) c1474tl.values = true := by
  decide +kernel
theorem c1474tr_closed : every (GhostNGram.checkLocal c1474M c1474S 1) c1474tr.values = true := by
  decide +kernel
theorem c1474t_closed : every (GhostNGram.checkLocal c1474M c1474S 1) c1474t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c1474tl c1474tr (by decide +kernel) c1474tl_closed c1474tr_closed
noncomputable def c1474 : VerifiedNonhalting4 := ⟨c1474M,
  GhostNGram.check_neverHalts c1474M c1474S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1474t_closed)⟩
noncomputable def c1475M : Machine 4 := unpackMachine4 14573351217
noncomputable def c1475tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x300830cd00008000d000c0f030003c4030d
noncomputable def c1475tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc0fc30030c30c033e0030803c2000f800fe
noncomputable def c1475t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 770) c1475tl c1475tr
noncomputable def c1475S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 2 3 2 0xc0), c1475t⟩
theorem c1475tl_closed : every (GhostNGram.checkLocal c1475M c1475S 2) c1475tl.values = true := by
  decide +kernel
theorem c1475tr_closed : every (GhostNGram.checkLocal c1475M c1475S 2) c1475tr.values = true := by
  decide +kernel
theorem c1475t_closed : every (GhostNGram.checkLocal c1475M c1475S 2) c1475t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 770) c1475tl c1475tr (by decide +kernel) c1475tl_closed c1475tr_closed
noncomputable def c1475 : VerifiedNonhalting4 := ⟨c1475M,
  GhostNGram.check_neverHalts c1475M c1475S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1475t_closed)⟩
noncomputable def c1476M : Machine 4 := unpackMachine4 14637351217
noncomputable def c1476t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3f0cf80fe330cccd00c3c3003c43c2
noncomputable def c1476S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1476t⟩
theorem c1476t_closed : every (GhostNGram.checkLocal c1476M c1476S 1) c1476t.values = true := by
  decide +kernel
noncomputable def c1476 : VerifiedNonhalting4 := ⟨c1476M,
  GhostNGram.check_neverHalts c1476M c1476S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1476t_closed)⟩
noncomputable def c1477M : Machine 4 := unpackMachine4 14701351217
noncomputable def c1477t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x303f00cfc00fe00f08033e0c30c30cd00f3430f0000c0f030003c40f02
noncomputable def c1477S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 2 3 2 0xc0), c1477t⟩
theorem c1477t_closed : every (GhostNGram.checkLocal c1477M c1477S 2) c1477t.values = true := by
  decide +kernel
noncomputable def c1477 : VerifiedNonhalting4 := ⟨c1477M,
  GhostNGram.check_neverHalts c1477M c1477S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1477t_closed)⟩
noncomputable def c1478M : Machine 4 := unpackMachine4 14893351217
noncomputable def c1478tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0fbccd0f08c3e03c7c0d00c3c30f0c4ccd
noncomputable def c1478tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0fccf3f3ccc3f33fbcfe3cfbf3e03fbc33
noncomputable def c1478t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 830) c1478tl c1478tr
noncomputable def c1478S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1478t⟩
theorem c1478tl_closed : every (GhostNGram.checkLocal c1478M c1478S 1) c1478tl.values = true := by
  decide +kernel
theorem c1478tr_closed : every (GhostNGram.checkLocal c1478M c1478S 1) c1478tr.values = true := by
  decide +kernel
theorem c1478t_closed : every (GhostNGram.checkLocal c1478M c1478S 1) c1478t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 830) c1478tl c1478tr (by decide +kernel) c1478tl_closed c1478tr_closed
noncomputable def c1478 : VerifiedNonhalting4 := ⟨c1478M,
  GhostNGram.check_neverHalts c1478M c1478S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1478t_closed)⟩
noncomputable def c1479M : Machine 4 := unpackMachine4 14957351217
noncomputable def c1479tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcf08fc2c00bc020f08ccdf3340f100c3c30c3c4002
noncomputable def c1479tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cf330ff0fef0cccf33cfbf3ef0f833eccf80fe
noncomputable def c1479t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16322) c1479tl c1479tr
noncomputable def c1479S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1479t⟩
theorem c1479tl_closed : every (GhostNGram.checkLocal c1479M c1479S 1) c1479tl.values = true := by
  decide +kernel
theorem c1479tr_closed : every (GhostNGram.checkLocal c1479M c1479S 1) c1479tr.values = true := by
  decide +kernel
theorem c1479t_closed : every (GhostNGram.checkLocal c1479M c1479S 1) c1479t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16322) c1479tl c1479tr (by decide +kernel) c1479tl_closed c1479tr_closed
noncomputable def c1479 : VerifiedNonhalting4 := ⟨c1479M,
  GhostNGram.check_neverHalts c1479M c1479S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1479t_closed)⟩
noncomputable def c1480M : Machine 4 := unpackMachine4 15021351217
noncomputable def c1480t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30ffc3f33cff3e03fbcf30cfbccd0f080f100c3c303334f3e
noncomputable def c1480S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1480t⟩
theorem c1480t_closed : every (GhostNGram.checkLocal c1480M c1480S 1) c1480t.values = true := by
  decide +kernel
noncomputable def c1480 : VerifiedNonhalting4 := ⟨c1480M,
  GhostNGram.check_neverHalts c1480M c1480S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1480t_closed)⟩
noncomputable def c1481M : Machine 4 := unpackMachine4 15213351217
noncomputable def c1481t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30f30c0fc03c200cf800fe0c33403cd000c0f030003c40f02
noncomputable def c1481S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 2 3 2 0xc0), c1481t⟩
theorem c1481t_closed : every (GhostNGram.checkLocal c1481M c1481S 2) c1481t.values = true := by
  decide +kernel
noncomputable def c1481 : VerifiedNonhalting4 := ⟨c1481M,
  GhostNGram.check_neverHalts c1481M c1481S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1481t_closed)⟩
noncomputable def c1482M : Machine 4 := unpackMachine4 14317359217
noncomputable def c1482t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x303f00cfc03c2003f80f03003c430cd000c0f0300c3c003cd
noncomputable def c1482S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 2 3 2 0xc0), c1482t⟩
theorem c1482t_closed : every (GhostNGram.checkLocal c1482M c1482S 2) c1482t.values = true := by
  decide +kernel
noncomputable def c1482 : VerifiedNonhalting4 := ⟨c1482M,
  GhostNGram.check_neverHalts c1482M c1482S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1482t_closed)⟩
noncomputable def c1483M : Machine 4 := unpackMachine4 14509359217
noncomputable def c1483tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf10c3343ff00cfc0f3f03ffc0ff300c3c00c30000c0f0303f0c03cf0
noncomputable def c1483tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3cfc3f3f0c0fc3c3f00cfc00fe033f83fcd00f340fcd00f080f03
noncomputable def c1483t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15565) c1483tl c1483tr
noncomputable def c1483S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 2 3 2 0xc0), c1483t⟩
theorem c1483tl_closed : every (GhostNGram.checkLocal c1483M c1483S 2) c1483tl.values = true := by
  decide +kernel
theorem c1483tr_closed : every (GhostNGram.checkLocal c1483M c1483S 2) c1483tr.values = true := by
  decide +kernel
theorem c1483t_closed : every (GhostNGram.checkLocal c1483M c1483S 2) c1483t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15565) c1483tl c1483tr (by decide +kernel) c1483tl_closed c1483tr_closed
noncomputable def c1483 : VerifiedNonhalting4 := ⟨c1483M,
  GhostNGram.check_neverHalts c1483M c1483S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1483t_closed)⟩
noncomputable def c1484M : Machine 4 := unpackMachine4 14573359217
noncomputable def c1484tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3ff00f3c033f03cfc0ff30000c0f0303f0c030f0
noncomputable def c1484tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf3430cd0f334000d000c40c31003c40c0d
noncomputable def c1484tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65520) c1484tll c1484tlr
noncomputable def c1484trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc00fe033f8003e0ff3400c200f080c3e
noncomputable def c1484trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfcfc033f03cfc303f0f00c0f030fc0c3c3f
noncomputable def c1484tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12291) c1484trl c1484trr
noncomputable def c1484t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4045) c1484tl c1484tr
noncomputable def c1484S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 2 3 2 0xc0), c1484t⟩
theorem c1484tll_closed : every (GhostNGram.checkLocal c1484M c1484S 2) c1484tll.values = true := by
  decide +kernel
theorem c1484tlr_closed : every (GhostNGram.checkLocal c1484M c1484S 2) c1484tlr.values = true := by
  decide +kernel
theorem c1484tl_closed : every (GhostNGram.checkLocal c1484M c1484S 2) c1484tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65520) c1484tll c1484tlr (by decide +kernel) c1484tll_closed c1484tlr_closed
theorem c1484trl_closed : every (GhostNGram.checkLocal c1484M c1484S 2) c1484trl.values = true := by
  decide +kernel
theorem c1484trr_closed : every (GhostNGram.checkLocal c1484M c1484S 2) c1484trr.values = true := by
  decide +kernel
theorem c1484tr_closed : every (GhostNGram.checkLocal c1484M c1484S 2) c1484tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12291) c1484trl c1484trr (by decide +kernel) c1484trl_closed c1484trr_closed
theorem c1484t_closed : every (GhostNGram.checkLocal c1484M c1484S 2) c1484t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4045) c1484tl c1484tr (by decide +kernel) c1484tl_closed c1484tr_closed
noncomputable def c1484 : VerifiedNonhalting4 := ⟨c1484M,
  GhostNGram.check_neverHalts c1484M c1484S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1484t_closed)⟩
noncomputable def c1485M : Machine 4 := unpackMachine4 14637359217
noncomputable def c1485t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x303f00cfc00fe03c0803c203c0c30cd00f3430f0000c0f030003c40c02
noncomputable def c1485S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0x3c3f00), (unpackWindows 2 3 2 0xc0), c1485t⟩
theorem c1485t_closed : every (GhostNGram.checkLocal c1485M c1485S 2) c1485t.values = true := by
  decide +kernel
noncomputable def c1485 : VerifiedNonhalting4 := ⟨c1485M,
  GhostNGram.check_neverHalts c1485M c1485S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1485t_closed)⟩
noncomputable def c1486M : Machine 4 := unpackMachine4 14701359217
noncomputable def c1486tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x30cd0f334fff03cfc03ff0003c430f00f3c0fc30000c0f0303fcc033f0
noncomputable def c1486tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf3f0fcfc3c3f03c0c303f00cfc0cfe0000c03c203f343fcd003f80c03
noncomputable def c1486t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 973) c1486tl c1486tr
noncomputable def c1486S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 2 3 2 0xc0), c1486t⟩
theorem c1486tl_closed : every (GhostNGram.checkLocal c1486M c1486S 2) c1486tl.values = true := by
  decide +kernel
theorem c1486tr_closed : every (GhostNGram.checkLocal c1486M c1486S 2) c1486tr.values = true := by
  decide +kernel
theorem c1486t_closed : every (GhostNGram.checkLocal c1486M c1486S 2) c1486t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 973) c1486tl c1486tr (by decide +kernel) c1486tl_closed c1486tr_closed
noncomputable def c1486 : VerifiedNonhalting4 := ⟨c1486M,
  GhostNGram.check_neverHalts c1486M c1486S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1486t_closed)⟩
noncomputable def c1487M : Machine 4 := unpackMachine4 14829359217
noncomputable def c1487t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc0fc033f003f80fcd00f080f330c3343ff0003c430f0000c0f0300cfc003cd
noncomputable def c1487S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 2 3 2 0xc0), c1487t⟩
theorem c1487t_closed : every (GhostNGram.checkLocal c1487M c1487S 2) c1487t.values = true := by
  decide +kernel
noncomputable def c1487 : VerifiedNonhalting4 := ⟨c1487M,
  GhostNGram.check_neverHalts c1487M c1487S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1487t_closed)⟩
noncomputable def c1488M : Machine 4 := unpackMachine4 14957359217
noncomputable def c1488tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33c23cf0bc3cd00f34c3cd00f0800f10c33430f0000c0f030cc3c330cd
noncomputable def c1488tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc33ff0cff303fffccc303f00cfc3f33cfccfc0fe003f8c0fe03cccff33
noncomputable def c1488t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259010) c1488tl c1488tr
noncomputable def c1488S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0x3f3f30fc300), c1488t⟩
theorem c1488tl_closed : every (GhostNGram.checkLocal c1488M c1488S 2) c1488tl.values = true := by
  decide +kernel
theorem c1488tr_closed : every (GhostNGram.checkLocal c1488M c1488S 2) c1488tr.values = true := by
  decide +kernel
theorem c1488t_closed : every (GhostNGram.checkLocal c1488M c1488S 2) c1488t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259010) c1488tl c1488tr (by decide +kernel) c1488tl_closed c1488tr_closed
noncomputable def c1488 : VerifiedNonhalting4 := ⟨c1488M,
  GhostNGram.check_neverHalts c1488M c1488S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1488t_closed)⟩
noncomputable def c1489M : Machine 4 := unpackMachine4 15213359217
noncomputable def c1489tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xcf10c3343ff03ffc000f10f3c033f0000c0f0300c3c0f3f0
noncomputable def c1489tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfcfc303f00cfc0f3f003f80cfe03f343fcd00f080f33
noncomputable def c1489t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 973) c1489tl c1489tr
noncomputable def c1489S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 2 3 2 0xc0), c1489t⟩
theorem c1489tl_closed : every (GhostNGram.checkLocal c1489M c1489S 2) c1489tl.values = true := by
  decide +kernel
theorem c1489tr_closed : every (GhostNGram.checkLocal c1489M c1489S 2) c1489tr.values = true := by
  decide +kernel
theorem c1489t_closed : every (GhostNGram.checkLocal c1489M c1489S 2) c1489t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 973) c1489tl c1489tr (by decide +kernel) c1489tl_closed c1489tr_closed
noncomputable def c1489 : VerifiedNonhalting4 := ⟨c1489M,
  GhostNGram.check_neverHalts c1489M c1489S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1489t_closed)⟩
noncomputable def c1490M : Machine 4 := unpackMachine4 15341359217
noncomputable def c1490tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf340fcd3ffc000f10c33433f03cfc030f0000c0f0300f3c03ff0
noncomputable def c1490tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf3f0fcfc0ff30c0fc033f03ccc0cf300f0800fe033f803f3
noncomputable def c1490t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16333) c1490tl c1490tr
noncomputable def c1490S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 2 3 2 0xc0), c1490t⟩
theorem c1490tl_closed : every (GhostNGram.checkLocal c1490M c1490S 2) c1490tl.values = true := by
  decide +kernel
theorem c1490tr_closed : every (GhostNGram.checkLocal c1490M c1490S 2) c1490tr.values = true := by
  decide +kernel
theorem c1490t_closed : every (GhostNGram.checkLocal c1490M c1490S 2) c1490t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16333) c1490tl c1490tr (by decide +kernel) c1490tl_closed c1490tr_closed
noncomputable def c1490 : VerifiedNonhalting4 := ⟨c1490M,
  GhostNGram.check_neverHalts c1490M c1490S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1490t_closed)⟩
noncomputable def c1491M : Machine 4 := unpackMachine4 14125375237
noncomputable def c1491tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33f4cf1f3c7c0c00c3030f0c00f1
noncomputable def c1491tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3fcc3f33fcffe0f080fe0ffbffe
noncomputable def c1491t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c1491tl c1491tr
noncomputable def c1491S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1491t⟩
theorem c1491tl_closed : every (GhostNGram.checkLocal c1491M c1491S 1) c1491tl.values = true := by
  decide +kernel
theorem c1491tr_closed : every (GhostNGram.checkLocal c1491M c1491S 1) c1491tr.values = true := by
  decide +kernel
theorem c1491t_closed : every (GhostNGram.checkLocal c1491M c1491S 1) c1491t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c1491tl c1491tr (by decide +kernel) c1491tl_closed c1491tr_closed
noncomputable def c1491 : VerifiedNonhalting4 := ⟨c1491M,
  GhostNGram.check_neverHalts c1491M c1491S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1491t_closed)⟩
noncomputable def c1492M : Machine 4 := unpackMachine4 14125375277
noncomputable def c1492t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x30fc0fec3f8fc20f0b3c2ff0800233f7cfd03c4030f0c3c0cc3c7002
noncomputable def c1492S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1492t⟩
theorem c1492t_closed : every (GhostNGram.checkLocal c1492M c1492S 1) c1492t.values = true := by
  decide +kernel
noncomputable def c1492 : VerifiedNonhalting4 := ⟨c1492M,
  GhostNGram.check_neverHalts c1492M c1492S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1492t_closed)⟩
noncomputable def c1493M : Machine 4 := unpackMachine4 14125375337
noncomputable def c1493t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30fccfd0f080fe3033c0c00c3c3000300f1
noncomputable def c1493S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1493t⟩
theorem c1493t_closed : every (GhostNGram.checkLocal c1493M c1493S 1) c1493t.values = true := by
  decide +kernel
noncomputable def c1493 : VerifiedNonhalting4 := ⟨c1493M,
  GhostNGram.check_neverHalts c1493M c1493S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1493t_closed)⟩
noncomputable def c1494M : Machine 4 := unpackMachine4 14125375357
noncomputable def c1494t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3f33f43c203f80f100c3c30f030c3d
noncomputable def c1494S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1494t⟩
theorem c1494t_closed : every (GhostNGram.checkLocal c1494M c1494S 1) c1494t.values = true := by
  decide +kernel
noncomputable def c1494 : VerifiedNonhalting4 := ⟨c1494M,
  GhostNGram.check_neverHalts c1494M c1494S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1494t_closed)⟩
noncomputable def c1495M : Machine 4 := unpackMachine4 14125375397
noncomputable def c1495t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fc3c203f80f100c3c30f030cfd
noncomputable def c1495S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1495t⟩
theorem c1495t_closed : every (GhostNGram.checkLocal c1495M c1495S 1) c1495t.values = true := by
  decide +kernel
noncomputable def c1495 : VerifiedNonhalting4 := ⟨c1495M,
  GhostNGram.check_neverHalts c1495M c1495S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1495t_closed)⟩
noncomputable def c1496M : Machine 4 := unpackMachine4 14125375437
noncomputable def c1496t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3ff3f43c203f80f100c3c30f0f0cfd
noncomputable def c1496S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1496t⟩
theorem c1496t_closed : every (GhostNGram.checkLocal c1496M c1496S 1) c1496t.values = true := by
  decide +kernel
noncomputable def c1496 : VerifiedNonhalting4 := ⟨c1496M,
  GhostNGram.check_neverHalts c1496M c1496S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1496t_closed)⟩
noncomputable def c1497M : Machine 4 := unpackMachine4 14125375457
noncomputable def c1497t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3ff0fccfe0f080fef3f80f133f7c3c00c3c30f0c7cfd
noncomputable def c1497S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1497t⟩
theorem c1497t_closed : every (GhostNGram.checkLocal c1497M c1497S 1) c1497t.values = true := by
  decide +kernel
noncomputable def c1497 : VerifiedNonhalting4 := ⟨c1497M,
  GhostNGram.check_neverHalts c1497M c1497S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1497t_closed)⟩
noncomputable def c1498M : Machine 4 := unpackMachine4 14125375477
noncomputable def c1498tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x8cfdf3f40f100c3c30f0f30f1
noncomputable def c1498tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fc0fec3f8fc2f0083c2cf0bfc2
noncomputable def c1498t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12290) c1498tl c1498tr
noncomputable def c1498S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1498t⟩
theorem c1498tl_closed : every (GhostNGram.checkLocal c1498M c1498S 1) c1498tl.values = true := by
  decide +kernel
theorem c1498tr_closed : every (GhostNGram.checkLocal c1498M c1498S 1) c1498tr.values = true := by
  decide +kernel
theorem c1498t_closed : every (GhostNGram.checkLocal c1498M c1498S 1) c1498t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12290) c1498tl c1498tr (by decide +kernel) c1498tl_closed c1498tr_closed
noncomputable def c1498 : VerifiedNonhalting4 := ⟨c1498M,
  GhostNGram.check_neverHalts c1498M c1498S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1498t_closed)⟩
noncomputable def c1499M : Machine 4 := unpackMachine4 14125375537
noncomputable def c1499tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffcf3f03fc3ff3c3c00c3c300fc0cfc
noncomputable def c1499tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffcc3f33fc0fe0fc4cfd0f083fe
noncomputable def c1499t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c1499tl c1499tr
noncomputable def c1499S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1499t⟩
theorem c1499tl_closed : every (GhostNGram.checkLocal c1499M c1499S 1) c1499tl.values = true := by
  decide +kernel
theorem c1499tr_closed : every (GhostNGram.checkLocal c1499M c1499S 1) c1499tr.values = true := by
  decide +kernel
theorem c1499t_closed : every (GhostNGram.checkLocal c1499M c1499S 1) c1499t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c1499tl c1499tr (by decide +kernel) c1499tl_closed c1499tr_closed
noncomputable def c1499 : VerifiedNonhalting4 := ⟨c1499M,
  GhostNGram.check_neverHalts c1499M c1499S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1499t_closed)⟩
noncomputable def c1500M : Machine 4 := unpackMachine4 14125375557
noncomputable def c1500t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fc3c203f80f100c3c30f0f0cfd
noncomputable def c1500S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1500t⟩
theorem c1500t_closed : every (GhostNGram.checkLocal c1500M c1500S 1) c1500t.values = true := by
  decide +kernel
noncomputable def c1500 : VerifiedNonhalting4 := ⟨c1500M,
  GhostNGram.check_neverHalts c1500M c1500S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1500t_closed)⟩
noncomputable def c1501M : Machine 4 := unpackMachine4 14125375577
noncomputable def c1501t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30ffc3f03f8cfef3f8cfdf3f7c3c00c3c3003c43c2
noncomputable def c1501S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1501t⟩
theorem c1501t_closed : every (GhostNGram.checkLocal c1501M c1501S 1) c1501t.values = true := by
  decide +kernel
noncomputable def c1501 : VerifiedNonhalting4 := ⟨c1501M,
  GhostNGram.check_neverHalts c1501M c1501S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1501t_closed)⟩
noncomputable def c1502M : Machine 4 := unpackMachine4 14125375597
noncomputable def c1502t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcff0f080fe30fc0f100c3c30f0f0cfd
noncomputable def c1502S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1502t⟩
theorem c1502t_closed : every (GhostNGram.checkLocal c1502M c1502S 1) c1502t.values = true := by
  decide +kernel
noncomputable def c1502 : VerifiedNonhalting4 := ⟨c1502M,
  GhostNGram.check_neverHalts c1502M c1502S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1502t_closed)⟩
noncomputable def c1503M : Machine 4 := unpackMachine4 14125383217
noncomputable def c1503t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3ff0fccfe0f080fef3fbc3d33f7c3100c3c3003c7cfd
noncomputable def c1503S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1503t⟩
theorem c1503t_closed : every (GhostNGram.checkLocal c1503M c1503S 1) c1503t.values = true := by
  decide +kernel
noncomputable def c1503 : VerifiedNonhalting4 := ⟨c1503M,
  GhostNGram.check_neverHalts c1503M c1503S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1503t_closed)⟩
noncomputable def c1504M : Machine 4 := unpackMachine4 14253391217
noncomputable def c1504tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0bcfd330bcc203c70f100c3c30c0c4cfd
noncomputable def c1504tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3fc3f8c03f00fc3e3f0bfc2c0f80fe
noncomputable def c1504t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13250) c1504tl c1504tr
noncomputable def c1504S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1504t⟩
theorem c1504tl_closed : every (GhostNGram.checkLocal c1504M c1504S 1) c1504tl.values = true := by
  decide +kernel
theorem c1504tr_closed : every (GhostNGram.checkLocal c1504M c1504S 1) c1504tr.values = true := by
  decide +kernel
theorem c1504t_closed : every (GhostNGram.checkLocal c1504M c1504S 1) c1504t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13250) c1504tl c1504tr (by decide +kernel) c1504tl_closed c1504tr_closed
noncomputable def c1504 : VerifiedNonhalting4 := ⟨c1504M,
  GhostNGram.check_neverHalts c1504M c1504S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1504t_closed)⟩
noncomputable def c1505M : Machine 4 := unpackMachine4 14317391217
noncomputable def c1505tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc00bcfd000b0f100c3c3003c4cfd
noncomputable def c1505tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30ff0fef00fc3ecf08fc2ff080fe
noncomputable def c1505t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c1505tl c1505tr
noncomputable def c1505S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1505t⟩
theorem c1505tl_closed : every (GhostNGram.checkLocal c1505M c1505S 1) c1505tl.values = true := by
  decide +kernel
theorem c1505tr_closed : every (GhostNGram.checkLocal c1505M c1505S 1) c1505tr.values = true := by
  decide +kernel
theorem c1505t_closed : every (GhostNGram.checkLocal c1505M c1505S 1) c1505t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c1505tl c1505tr (by decide +kernel) c1505tl_closed c1505tr_closed
noncomputable def c1505 : VerifiedNonhalting4 := ⟨c1505M,
  GhostNGram.check_neverHalts c1505M c1505S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1505t_closed)⟩
noncomputable def c1506M : Machine 4 := unpackMachine4 14381391217
noncomputable def c1506tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf0bcfd0f0b0f100c3c3003c4cfd
noncomputable def c1506tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30ff003f00f0feff0bc3e03f8003
noncomputable def c1506t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4034) c1506tl c1506tr
noncomputable def c1506S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1506t⟩
theorem c1506tl_closed : every (GhostNGram.checkLocal c1506M c1506S 1) c1506tl.values = true := by
  decide +kernel
theorem c1506tr_closed : every (GhostNGram.checkLocal c1506M c1506S 1) c1506tr.values = true := by
  decide +kernel
theorem c1506t_closed : every (GhostNGram.checkLocal c1506M c1506S 1) c1506t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4034) c1506tl c1506tr (by decide +kernel) c1506tl_closed c1506tr_closed
noncomputable def c1506 : VerifiedNonhalting4 := ⟨c1506M,
  GhostNGram.check_neverHalts c1506M c1506S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1506t_closed)⟩
noncomputable def c1507M : Machine 4 := unpackMachine4 14573391217
noncomputable def c1507tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc008cfdf3f4002c3c4c3d00c3c3003c7c3d
noncomputable def c1507tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3f03fb0fef00ffc20f0b3c23f0bc3e
noncomputable def c1507t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c1507tl c1507tr
noncomputable def c1507S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1507t⟩
theorem c1507tl_closed : every (GhostNGram.checkLocal c1507M c1507S 1) c1507tl.values = true := by
  decide +kernel
theorem c1507tr_closed : every (GhostNGram.checkLocal c1507M c1507S 1) c1507tr.values = true := by
  decide +kernel
theorem c1507t_closed : every (GhostNGram.checkLocal c1507M c1507S 1) c1507t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c1507tl c1507tr (by decide +kernel) c1507tl_closed c1507tr_closed
noncomputable def c1507 : VerifiedNonhalting4 := ⟨c1507M,
  GhostNGram.check_neverHalts c1507M c1507S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1507t_closed)⟩
noncomputable def c1508M : Machine 4 := unpackMachine4 14637391217
noncomputable def c1508t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c0330fcc3ef0f80fe33f7cfd00c3c3003c43c2
noncomputable def c1508S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1508t⟩
theorem c1508t_closed : every (GhostNGram.checkLocal c1508M c1508S 1) c1508t.values = true := by
  decide +kernel
noncomputable def c1508 : VerifiedNonhalting4 := ⟨c1508M,
  GhostNGram.check_neverHalts c1508M c1508S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1508t_closed)⟩
noncomputable def c1509M : Machine 4 := unpackMachine4 14701391217
noncomputable def c1509t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3ff0ffc3e03fbc0333f7cfd00c3c3003c43c2
noncomputable def c1509S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1509t⟩
theorem c1509t_closed : every (GhostNGram.checkLocal c1509M c1509S 1) c1509t.values = true := by
  decide +kernel
noncomputable def c1509 : VerifiedNonhalting4 := ⟨c1509M,
  GhostNGram.check_neverHalts c1509M c1509S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1509t_closed)⟩
noncomputable def c1510M : Machine 4 := unpackMachine4 14829391217
noncomputable def c1510t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30ffc3e03fbc3333f7cfd00c3c3003c43c2
noncomputable def c1510S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1510t⟩
theorem c1510t_closed : every (GhostNGram.checkLocal c1510M c1510S 1) c1510t.values = true := by
  decide +kernel
noncomputable def c1510 : VerifiedNonhalting4 := ⟨c1510M,
  GhostNGram.check_neverHalts c1510M c1510S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1510t_closed)⟩
noncomputable def c1511M : Machine 4 := unpackMachine4 14893391217
noncomputable def c1511t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30ffc3ff3f80fe33fbc330f08cfdf3f7c3100c3c3003c7c3e
noncomputable def c1511S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1511t⟩
theorem c1511t_closed : every (GhostNGram.checkLocal c1511M c1511S 1) c1511t.values = true := by
  decide +kernel
noncomputable def c1511 : VerifiedNonhalting4 := ⟨c1511M,
  GhostNGram.check_neverHalts c1511M c1511S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1511t_closed)⟩
noncomputable def c1512M : Machine 4 := unpackMachine4 14957391217
noncomputable def c1512tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c02f3f4002c00b0f100c3c3003c4cfd
noncomputable def c1512tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30ff0fef0cfc3ecf08fc2ff080fe
noncomputable def c1512t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c1512tl c1512tr
noncomputable def c1512S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1512t⟩
theorem c1512tl_closed : every (GhostNGram.checkLocal c1512M c1512S 1) c1512tl.values = true := by
  decide +kernel
theorem c1512tr_closed : every (GhostNGram.checkLocal c1512M c1512S 1) c1512tr.values = true := by
  decide +kernel
theorem c1512t_closed : every (GhostNGram.checkLocal c1512M c1512S 1) c1512t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c1512tl c1512tr (by decide +kernel) c1512tl_closed c1512tr_closed
noncomputable def c1512 : VerifiedNonhalting4 := ⟨c1512M,
  GhostNGram.check_neverHalts c1512M c1512S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1512t_closed)⟩
noncomputable def c1513M : Machine 4 := unpackMachine4 15021391217
noncomputable def c1513t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30ffc3e03fbc3333f7cfd00c3c3003c43c2
noncomputable def c1513S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1513t⟩
theorem c1513t_closed : every (GhostNGram.checkLocal c1513M c1513S 1) c1513t.values = true := by
  decide +kernel
noncomputable def c1513 : VerifiedNonhalting4 := ⟨c1513M,
  GhostNGram.check_neverHalts c1513M c1513S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1513t_closed)⟩
noncomputable def c1514M : Machine 4 := unpackMachine4 15213391217
noncomputable def c1514t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30ffc3e03fbc3333f7cfd00c3c3003c43c2
noncomputable def c1514S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1514t⟩
theorem c1514t_closed : every (GhostNGram.checkLocal c1514M c1514S 1) c1514t.values = true := by
  decide +kernel
noncomputable def c1514 : VerifiedNonhalting4 := ⟨c1514M,
  GhostNGram.check_neverHalts c1514M c1514S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1514t_closed)⟩
noncomputable def c1515M : Machine 4 := unpackMachine4 15277391217
noncomputable def c1515t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3ff0ffcfe03f8cfef0cfcfd0f080f100c3c3033f7c3e
noncomputable def c1515S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1515t⟩
theorem c1515t_closed : every (GhostNGram.checkLocal c1515M c1515S 1) c1515t.values = true := by
  decide +kernel
noncomputable def c1515 : VerifiedNonhalting4 := ⟨c1515M,
  GhostNGram.check_neverHalts c1515M c1515S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1515t_closed)⟩
noncomputable def c1516M : Machine 4 := unpackMachine4 14125399217
noncomputable def c1516t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3f0f080fe30fccfd00c3c3003c7cfd
noncomputable def c1516S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1516t⟩
theorem c1516t_closed : every (GhostNGram.checkLocal c1516M c1516S 1) c1516t.values = true := by
  decide +kernel
noncomputable def c1516 : VerifiedNonhalting4 := ⟨c1516M,
  GhostNGram.check_neverHalts c1516M c1516S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1516t_closed)⟩
noncomputable def c1517M : Machine 4 := unpackMachine4 14125415237
noncomputable def c1517t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30fccfd0f080fe03303cc00c3c3000300f1
noncomputable def c1517S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1517t⟩
theorem c1517t_closed : every (GhostNGram.checkLocal c1517M c1517S 1) c1517t.values = true := by
  decide +kernel
noncomputable def c1517 : VerifiedNonhalting4 := ⟨c1517M,
  GhostNGram.check_neverHalts c1517M c1517S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1517t_closed)⟩
noncomputable def c1518M : Machine 4 := unpackMachine4 14125415257
noncomputable def c1518tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0xd9b6a65eb8000048d000039b6a6400325b36d833d694b613000300736d80000000ca04cf5800384c33d604a5b00cf5a5296c0000c96e6cf0000000018033d600006000030079b3c33d60025b00cf5812d84c
noncomputable def c1518tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x19e96cd6dc067800058f019e01cd6dc0030e6d7d6000136d4c080030003796000cd9b5f5806b252d9e501ac000e79406b012d9e57ae004a52d4067812dcad019e94b72b5eb800094b57ae094a52d40000065302
noncomputable def c1518t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 27783085229) c1518tl c1518tr
noncomputable def c1518S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x96cc039b66d1cda94b4096a529025200240018000), (unpackWindows 4 3 5 0x19e67ac0030000), c1518t⟩
theorem c1518tl_closed : every (GhostNGram.checkLocal c1518M c1518S 2) c1518tl.values = true := by
  decide +kernel
theorem c1518tr_closed : every (GhostNGram.checkLocal c1518M c1518S 2) c1518tr.values = true := by
  decide +kernel
theorem c1518t_closed : every (GhostNGram.checkLocal c1518M c1518S 2) c1518t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 27783085229) c1518tl c1518tr (by decide +kernel) c1518tl_closed c1518tr_closed
noncomputable def c1518 : VerifiedNonhalting4 := ⟨c1518M,
  GhostNGram.check_neverHalts c1518M c1518S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1518t_closed)⟩
noncomputable def c1519M : Machine 4 := unpackMachine4 14125415277
noncomputable def c1519t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fc3c203f80f100c3c300f30cfd
noncomputable def c1519S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1519t⟩
theorem c1519t_closed : every (GhostNGram.checkLocal c1519M c1519S 1) c1519t.values = true := by
  decide +kernel
noncomputable def c1519 : VerifiedNonhalting4 := ⟨c1519M,
  GhostNGram.check_neverHalts c1519M c1519S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1519t_closed)⟩
noncomputable def c1520M : Machine 4 := unpackMachine4 14125415337
noncomputable def c1520tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfc33ccc3033c0c3c33cf0ffc033000c3c30fcc000c
noncomputable def c1520tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcff3ffc3fe30fcf3f3ff43c2ff300f133f40fe
noncomputable def c1520t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 972) c1520tl c1520tr
noncomputable def c1520S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1520t⟩
theorem c1520tl_closed : every (GhostNGram.checkLocal c1520M c1520S 1) c1520tl.values = true := by
  decide +kernel
theorem c1520tr_closed : every (GhostNGram.checkLocal c1520M c1520S 1) c1520tr.values = true := by
  decide +kernel
theorem c1520t_closed : every (GhostNGram.checkLocal c1520M c1520S 1) c1520t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 972) c1520tl c1520tr (by decide +kernel) c1520tl_closed c1520tr_closed
noncomputable def c1520 : VerifiedNonhalting4 := ⟨c1520M,
  GhostNGram.check_neverHalts c1520M c1520S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1520t_closed)⟩
noncomputable def c1521M : Machine 4 := unpackMachine4 14125415377
noncomputable def c1521t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x303f03c0803c2003f800f1000c0f03000f3030fd
noncomputable def c1521S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 2 3 2 0xc0), c1521t⟩
theorem c1521t_closed : every (GhostNGram.checkLocal c1521M c1521S 2) c1521t.values = true := by
  decide +kernel
noncomputable def c1521 : VerifiedNonhalting4 := ⟨c1521M,
  GhostNGram.check_neverHalts c1521M c1521S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1521t_closed)⟩
noncomputable def c1522M : Machine 4 := unpackMachine4 14125415437
noncomputable def c1522t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f8c3ff3f40f133f43c23ff3cfc0ff3c3c00c3c3033f3ffc
noncomputable def c1522S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1522t⟩
theorem c1522t_closed : every (GhostNGram.checkLocal c1522M c1522S 1) c1522t.values = true := by
  decide +kernel
noncomputable def c1522 : VerifiedNonhalting4 := ⟨c1522M,
  GhostNGram.check_neverHalts c1522M c1522S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1522t_closed)⟩
noncomputable def c1523M : Machine 4 := unpackMachine4 14125415457
noncomputable def c1523t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fc3c203f80f100c3c300ff0cfd
noncomputable def c1523S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1523t⟩
theorem c1523t_closed : every (GhostNGram.checkLocal c1523M c1523S 1) c1523t.values = true := by
  decide +kernel
noncomputable def c1523 : VerifiedNonhalting4 := ⟨c1523M,
  GhostNGram.check_neverHalts c1523M c1523S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1523t_closed)⟩
noncomputable def c1524M : Machine 4 := unpackMachine4 14125415477
noncomputable def c1524t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30ffc3f33f83c203fbcfe33f7ffc03c43fc00c3c303ff3cfd
noncomputable def c1524S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1524t⟩
theorem c1524t_closed : every (GhostNGram.checkLocal c1524M c1524S 1) c1524t.values = true := by
  decide +kernel
noncomputable def c1524 : VerifiedNonhalting4 := ⟨c1524M,
  GhostNGram.check_neverHalts c1524M c1524S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1524t_closed)⟩
noncomputable def c1525M : Machine 4 := unpackMachine4 14125415537
noncomputable def c1525tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffcf3f03fc3ff3c3c00c3c300fc0cfc
noncomputable def c1525tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffcc3f33fc0fe0fc4cfd0f083fe
noncomputable def c1525t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c1525tl c1525tr
noncomputable def c1525S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1525t⟩
theorem c1525tl_closed : every (GhostNGram.checkLocal c1525M c1525S 1) c1525tl.values = true := by
  decide +kernel
theorem c1525tr_closed : every (GhostNGram.checkLocal c1525M c1525S 1) c1525tr.values = true := by
  decide +kernel
theorem c1525t_closed : every (GhostNGram.checkLocal c1525M c1525S 1) c1525t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c1525tl c1525tr (by decide +kernel) c1525tl_closed c1525tr_closed
noncomputable def c1525 : VerifiedNonhalting4 := ⟨c1525M,
  GhostNGram.check_neverHalts c1525M c1525S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1525t_closed)⟩
noncomputable def c1526M : Machine 4 := unpackMachine4 14125415557
noncomputable def c1526t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ffcc3f33fc0fe3ff43c20ff83f1fff00f1f3f0030f0c3c3c0ff0cfd
noncomputable def c1526S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1526t⟩
theorem c1526t_closed : every (GhostNGram.checkLocal c1526M c1526S 1) c1526t.values = true := by
  decide +kernel
noncomputable def c1526 : VerifiedNonhalting4 := ⟨c1526M,
  GhostNGram.check_neverHalts c1526M c1526S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1526t_closed)⟩
noncomputable def c1527M : Machine 4 := unpackMachine4 14125415577
noncomputable def c1527tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfd0f0bffc03c4cfdf3f03fc00c3c30f0f0ffc
noncomputable def c1527tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfffffffc3f33ffcff3ffbffe33fbcfe0ff8c3f
noncomputable def c1527t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c1527tl c1527tr
noncomputable def c1527S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1527t⟩
theorem c1527tl_closed : every (GhostNGram.checkLocal c1527M c1527S 1) c1527tl.values = true := by
  decide +kernel
theorem c1527tr_closed : every (GhostNGram.checkLocal c1527M c1527S 1) c1527tr.values = true := by
  decide +kernel
theorem c1527t_closed : every (GhostNGram.checkLocal c1527M c1527S 1) c1527t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c1527tl c1527tr (by decide +kernel) c1527tl_closed c1527tr_closed
noncomputable def c1527 : VerifiedNonhalting4 := ⟨c1527M,
  GhostNGram.check_neverHalts c1527M c1527S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1527t_closed)⟩
noncomputable def c1528M : Machine 4 := unpackMachine4 14125423237
noncomputable def c1528tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf300ccc333ccc003300c00c3030f0c3c0c
noncomputable def c1528tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff10fc73f13fc4cf1ff300f1c3c7cf1
noncomputable def c1528tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13260) c1528tll c1528tlr
noncomputable def c1528trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fb3c23f0bfc23ff7ffdf3f43fdcff43c2
noncomputable def c1528trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff33ffcff3fffffe0ffb3fe3ff8c3f
noncomputable def c1528tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12542) c1528trl c1528trr
noncomputable def c1528t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1528tl c1528tr
noncomputable def c1528S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1528t⟩
theorem c1528tll_closed : every (GhostNGram.checkLocal c1528M c1528S 1) c1528tll.values = true := by
  decide +kernel
theorem c1528tlr_closed : every (GhostNGram.checkLocal c1528M c1528S 1) c1528tlr.values = true := by
  decide +kernel
theorem c1528tl_closed : every (GhostNGram.checkLocal c1528M c1528S 1) c1528tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13260) c1528tll c1528tlr (by decide +kernel) c1528tll_closed c1528tlr_closed
theorem c1528trl_closed : every (GhostNGram.checkLocal c1528M c1528S 1) c1528trl.values = true := by
  decide +kernel
theorem c1528trr_closed : every (GhostNGram.checkLocal c1528M c1528S 1) c1528trr.values = true := by
  decide +kernel
theorem c1528tr_closed : every (GhostNGram.checkLocal c1528M c1528S 1) c1528tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12542) c1528trl c1528trr (by decide +kernel) c1528trl_closed c1528trr_closed
theorem c1528t_closed : every (GhostNGram.checkLocal c1528M c1528S 1) c1528t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1528tl c1528tr (by decide +kernel) c1528tl_closed c1528tr_closed
noncomputable def c1528 : VerifiedNonhalting4 := ⟨c1528M,
  GhostNGram.check_neverHalts c1528M c1528S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1528t_closed)⟩
noncomputable def c1529M : Machine 4 := unpackMachine4 14125423297
noncomputable def c1529tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x37b780795c1000c01e6ed5bb780795c1dbe0000f2940000f37a99019a000f295b380003ca53366000e191bb78003864dede000e191f04800018000000000600cd480001809c1200006000000003281
noncomputable def c1529tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x6680799df6ef601e5ebf7bd80797af6ce0000123c066800048fdbe0000123ccdd80797af019a3caf739bbd8f2bdbedef63caf6f8003000369600000194c0800066f530233763caf6f80030f376d6
noncomputable def c1529t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 883018929601) c1529tl c1529tr
noncomputable def c1529S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0xf23cdc0018000), (unpackWindows 11 3 5 0x1bdedbbd99bb3366d9c36f86f6f6ede03340030000), c1529t⟩
theorem c1529tl_closed : every (GhostNGram.checkLocal c1529M c1529S 2) c1529tl.values = true := by
  decide +kernel
theorem c1529tr_closed : every (GhostNGram.checkLocal c1529M c1529S 2) c1529tr.values = true := by
  decide +kernel
theorem c1529t_closed : every (GhostNGram.checkLocal c1529M c1529S 2) c1529t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 883018929601) c1529tl c1529tr (by decide +kernel) c1529tl_closed c1529tr_closed
noncomputable def c1529 : VerifiedNonhalting4 := ⟨c1529M,
  GhostNGram.check_neverHalts c1529M c1529S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1529t_closed)⟩
noncomputable def c1530M : Machine 4 := unpackMachine4 14125423337
noncomputable def c1530tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf333fccf030f0cfc33ff00033f3000c3c30f3c0c0c
noncomputable def c1530tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcff3ffc3fe30fcf3f3ff43c20fc4cfd0ff40fe
noncomputable def c1530t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c1530tl c1530tr
noncomputable def c1530S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1530t⟩
theorem c1530tl_closed : every (GhostNGram.checkLocal c1530M c1530S 1) c1530tl.values = true := by
  decide +kernel
theorem c1530tr_closed : every (GhostNGram.checkLocal c1530M c1530S 1) c1530tr.values = true := by
  decide +kernel
theorem c1530t_closed : every (GhostNGram.checkLocal c1530M c1530S 1) c1530t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c1530tl c1530tr (by decide +kernel) c1530tl_closed c1530tr_closed
noncomputable def c1530 : VerifiedNonhalting4 := ⟨c1530M,
  GhostNGram.check_neverHalts c1530M c1530S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1530t_closed)⟩
noncomputable def c1531M : Machine 4 := unpackMachine4 14125423357
noncomputable def c1531tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfc4c3df333fcc03c7ff0f033f3000c3c30f3c3f0c
noncomputable def c1531tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcff3ffc3fe30fcf3f3ff43c203f4cfd0ff40fe
noncomputable def c1531t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3901) c1531tl c1531tr
noncomputable def c1531S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1531t⟩
theorem c1531tl_closed : every (GhostNGram.checkLocal c1531M c1531S 1) c1531tl.values = true := by
  decide +kernel
theorem c1531tr_closed : every (GhostNGram.checkLocal c1531M c1531S 1) c1531tr.values = true := by
  decide +kernel
theorem c1531t_closed : every (GhostNGram.checkLocal c1531M c1531S 1) c1531t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3901) c1531tl c1531tr (by decide +kernel) c1531tl_closed c1531tr_closed
noncomputable def c1531 : VerifiedNonhalting4 := ⟨c1531M,
  GhostNGram.check_neverHalts c1531M c1531S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1531t_closed)⟩
noncomputable def c1532M : Machine 4 := unpackMachine4 14125423397
noncomputable def c1532tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f1f333fcc03c7ff000c3c30f3c3c0c
noncomputable def c1532tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfff30fcf3f33fc0fe0ff4ffd0f083fe
noncomputable def c1532t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1532tl c1532tr
noncomputable def c1532S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1532t⟩
theorem c1532tl_closed : every (GhostNGram.checkLocal c1532M c1532S 1) c1532tl.values = true := by
  decide +kernel
theorem c1532tr_closed : every (GhostNGram.checkLocal c1532M c1532S 1) c1532tr.values = true := by
  decide +kernel
theorem c1532t_closed : every (GhostNGram.checkLocal c1532M c1532S 1) c1532t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1532tl c1532tr (by decide +kernel) c1532tl_closed c1532tr_closed
noncomputable def c1532 : VerifiedNonhalting4 := ⟨c1532M,
  GhostNGram.check_neverHalts c1532M c1532S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1532t_closed)⟩
noncomputable def c1533M : Machine 4 := unpackMachine4 14125423437
noncomputable def c1533tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfd03c43f133f7cfc00c3c30f0f3ffc
noncomputable def c1533tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffcc3f33fc0fe3ff7ffd0f083fe
noncomputable def c1533t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c1533tl c1533tr
noncomputable def c1533S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1533t⟩
theorem c1533tl_closed : every (GhostNGram.checkLocal c1533M c1533S 1) c1533tl.values = true := by
  decide +kernel
theorem c1533tr_closed : every (GhostNGram.checkLocal c1533M c1533S 1) c1533tr.values = true := by
  decide +kernel
theorem c1533t_closed : every (GhostNGram.checkLocal c1533M c1533S 1) c1533t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c1533tl c1533tr (by decide +kernel) c1533tl_closed c1533tr_closed
noncomputable def c1533 : VerifiedNonhalting4 := ⟨c1533M,
  GhostNGram.check_neverHalts c1533M c1533S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1533t_closed)⟩
noncomputable def c1534M : Machine 4 := unpackMachine4 14125423457
noncomputable def c1534tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfdf3f40f10fc7c3df3f3ffc00c3c30f0f3c31
noncomputable def c1534tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcff3ffc3fe30ffc3f03f8cfe3ff7ffd0f0bcfe
noncomputable def c1534t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c1534tl c1534tr
noncomputable def c1534S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1534t⟩
theorem c1534tl_closed : every (GhostNGram.checkLocal c1534M c1534S 1) c1534tl.values = true := by
  decide +kernel
theorem c1534tr_closed : every (GhostNGram.checkLocal c1534M c1534S 1) c1534tr.values = true := by
  decide +kernel
theorem c1534t_closed : every (GhostNGram.checkLocal c1534M c1534S 1) c1534t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c1534tl c1534tr (by decide +kernel) c1534tl_closed c1534tr_closed
noncomputable def c1534 : VerifiedNonhalting4 := ⟨c1534M,
  GhostNGram.check_neverHalts c1534M c1534S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1534t_closed)⟩
noncomputable def c1535M : Machine 4 := unpackMachine4 14125423497
noncomputable def c1535tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xca062f88eeb7dc3362bbadf722f8aeeb7dc3362000df722f880037dc00000000600cd480001808bd20000600cd88eeb7dc
noncomputable def c1535tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xcd8dd775bd000d75dead4cd880775bd8be201dd6f5f178003ba50000bbd66640668003ba56c5e000ee940030077ab5
noncomputable def c1535tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 15686041) c1535tll c1535tlr
noncomputable def c1535trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xc3bd5b38000006530200017accc080030003696019abbaef15b17aeebbc5019a3baef15b178eebbc57c5e3baef15f17aeebbc5
noncomputable def c1535trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x66dd778d76c5f75de2bdf17dd778af019a01de35db1780778af019a000123db17800048f7c5e000123df1780778af
noncomputable def c1535tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 854546126) c1535trl c1535trr
noncomputable def c1535t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2403266426301) c1535tl c1535tr
noncomputable def c1535S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0xbaee01dd77a8ef55dd63bac0018000), (unpackWindows 7 3 5 0x117c4cd8be2f6c5e03340030000), c1535t⟩
theorem c1535tll_closed : every (GhostNGram.checkLocal c1535M c1535S 2) c1535tll.values = true := by
  decide +kernel
theorem c1535tlr_closed : every (GhostNGram.checkLocal c1535M c1535S 2) c1535tlr.values = true := by
  decide +kernel
theorem c1535tl_closed : every (GhostNGram.checkLocal c1535M c1535S 2) c1535tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 15686041) c1535tll c1535tlr (by decide +kernel) c1535tll_closed c1535tlr_closed
theorem c1535trl_closed : every (GhostNGram.checkLocal c1535M c1535S 2) c1535trl.values = true := by
  decide +kernel
theorem c1535trr_closed : every (GhostNGram.checkLocal c1535M c1535S 2) c1535trr.values = true := by
  decide +kernel
theorem c1535tr_closed : every (GhostNGram.checkLocal c1535M c1535S 2) c1535tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 854546126) c1535trl c1535trr (by decide +kernel) c1535trl_closed c1535trr_closed
theorem c1535t_closed : every (GhostNGram.checkLocal c1535M c1535S 2) c1535t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2403266426301) c1535tl c1535tr (by decide +kernel) c1535tl_closed c1535tr_closed
noncomputable def c1535 : VerifiedNonhalting4 := ⟨c1535M,
  GhostNGram.check_neverHalts c1535M c1535S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1535t_closed)⟩
noncomputable def c1536M : Machine 4 := unpackMachine4 14125423537
noncomputable def c1536tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffcf3f03fc3ff3c3c00c3c300fc0cfc
noncomputable def c1536tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfff0ff8c3f33fc3c20fc4cfd0ff40fe
noncomputable def c1536t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c1536tl c1536tr
noncomputable def c1536S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1536t⟩
theorem c1536tl_closed : every (GhostNGram.checkLocal c1536M c1536S 1) c1536tl.values = true := by
  decide +kernel
theorem c1536tr_closed : every (GhostNGram.checkLocal c1536M c1536S 1) c1536tr.values = true := by
  decide +kernel
theorem c1536t_closed : every (GhostNGram.checkLocal c1536M c1536S 1) c1536t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c1536tl c1536tr (by decide +kernel) c1536tl_closed c1536tr_closed
noncomputable def c1536 : VerifiedNonhalting4 := ⟨c1536M,
  GhostNGram.check_neverHalts c1536M c1536S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1536t_closed)⟩
noncomputable def c1537M : Machine 4 := unpackMachine4 14125423557
noncomputable def c1537t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ffcc3f33fc0fe3ff43c20ff8cfd03c43f1f3f0030f0c3c3cfff03fd
noncomputable def c1537S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1537t⟩
theorem c1537t_closed : every (GhostNGram.checkLocal c1537M c1537S 1) c1537t.values = true := by
  decide +kernel
noncomputable def c1537 : VerifiedNonhalting4 := ⟨c1537M,
  GhostNGram.check_neverHalts c1537M c1537S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1537t_closed)⟩
noncomputable def c1538M : Machine 4 := unpackMachine4 14125423577
noncomputable def c1538tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ff7ffd33f7cfd0ff7ffc03c7c3c00c3c30f3f03f1
noncomputable def c1538tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fffffff0fccfff3fcffefffbcfe03f8cfe0ff8c3f
noncomputable def c1538t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c1538tl c1538tr
noncomputable def c1538S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1538t⟩
theorem c1538tl_closed : every (GhostNGram.checkLocal c1538M c1538S 1) c1538tl.values = true := by
  decide +kernel
theorem c1538tr_closed : every (GhostNGram.checkLocal c1538M c1538S 1) c1538tr.values = true := by
  decide +kernel
theorem c1538t_closed : every (GhostNGram.checkLocal c1538M c1538S 1) c1538t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c1538tl c1538tr (by decide +kernel) c1538tl_closed c1538tr_closed
noncomputable def c1538 : VerifiedNonhalting4 := ⟨c1538M,
  GhostNGram.check_neverHalts c1538M c1538S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1538t_closed)⟩
noncomputable def c1539M : Machine 4 := unpackMachine4 14125423597
noncomputable def c1539t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfff30fccff03f83fd0f083fe0fc7ffc03c7c3c00c3c30f3f0cfd
noncomputable def c1539S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1539t⟩
theorem c1539t_closed : every (GhostNGram.checkLocal c1539M c1539S 1) c1539t.values = true := by
  decide +kernel
noncomputable def c1539 : VerifiedNonhalting4 := ⟨c1539M,
  GhostNGram.check_neverHalts c1539M c1539S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1539t_closed)⟩
noncomputable def c1540M : Machine 4 := unpackMachine4 14125431237
noncomputable def c1540tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33f4cf1f3c7c0c00c3030f0c00f1
noncomputable def c1540tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3fcc3f33fcffe0f080fe0ffbffe
noncomputable def c1540t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c1540tl c1540tr
noncomputable def c1540S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1540t⟩
theorem c1540tl_closed : every (GhostNGram.checkLocal c1540M c1540S 1) c1540tl.values = true := by
  decide +kernel
theorem c1540tr_closed : every (GhostNGram.checkLocal c1540M c1540S 1) c1540tr.values = true := by
  decide +kernel
theorem c1540t_closed : every (GhostNGram.checkLocal c1540M c1540S 1) c1540t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c1540tl c1540tr (by decide +kernel) c1540tl_closed c1540tr_closed
noncomputable def c1540 : VerifiedNonhalting4 := ⟨c1540M,
  GhostNGram.check_neverHalts c1540M c1540S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1540t_closed)⟩
noncomputable def c1541M : Machine 4 := unpackMachine4 14125431277
noncomputable def c1541tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c2cf0bcfd000b00203c70f100c3c30f030cfd
noncomputable def c1541tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3ffffe30fccff0ffb3feff080fec3f8ffe
noncomputable def c1541t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4034) c1541tl c1541tr
noncomputable def c1541S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1541t⟩
theorem c1541tl_closed : every (GhostNGram.checkLocal c1541M c1541S 1) c1541tl.values = true := by
  decide +kernel
theorem c1541tr_closed : every (GhostNGram.checkLocal c1541M c1541S 1) c1541tr.values = true := by
  decide +kernel
theorem c1541t_closed : every (GhostNGram.checkLocal c1541M c1541S 1) c1541t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4034) c1541tl c1541tr (by decide +kernel) c1541tl_closed c1541tr_closed
noncomputable def c1541 : VerifiedNonhalting4 := ⟨c1541M,
  GhostNGram.check_neverHalts c1541M c1541S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1541t_closed)⟩
noncomputable def c1542M : Machine 4 := unpackMachine4 14125431337
noncomputable def c1542t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30fccff0f080fe0ffbc0c03c400c00c3c303030cfd
noncomputable def c1542S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1542t⟩
theorem c1542t_closed : every (GhostNGram.checkLocal c1542M c1542S 1) c1542t.values = true := by
  decide +kernel
noncomputable def c1542 : VerifiedNonhalting4 := ⟨c1542M,
  GhostNGram.check_neverHalts c1542M c1542S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1542t_closed)⟩
noncomputable def c1543M : Machine 4 := unpackMachine4 14125431357
noncomputable def c1543t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3f33fc3c203f83fe03c4c3d00c3c30f030cfd
noncomputable def c1543S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1543t⟩
theorem c1543t_closed : every (GhostNGram.checkLocal c1543M c1543S 1) c1543t.values = true := by
  decide +kernel
noncomputable def c1543 : VerifiedNonhalting4 := ⟨c1543M,
  GhostNGram.check_neverHalts c1543M c1543S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1543t_closed)⟩
noncomputable def c1544M : Machine 4 := unpackMachine4 14125431397
noncomputable def c1544t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33fc0fe0ff8c3f03c4cfd00c3c30f0303c2
noncomputable def c1544S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1544t⟩
theorem c1544t_closed : every (GhostNGram.checkLocal c1544M c1544S 1) c1544t.values = true := by
  decide +kernel
noncomputable def c1544 : VerifiedNonhalting4 := ⟨c1544M,
  GhostNGram.check_neverHalts c1544M c1544S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1544t_closed)⟩
noncomputable def c1545M : Machine 4 := unpackMachine4 14125431437
noncomputable def c1545t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33ffcfffff83fe3ff8c3f0f08cfdf3f7c3c00c3c3003c40fe
noncomputable def c1545S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1545t⟩
theorem c1545t_closed : every (GhostNGram.checkLocal c1545M c1545S 1) c1545t.values = true := by
  decide +kernel
noncomputable def c1545 : VerifiedNonhalting4 := ⟨c1545M,
  GhostNGram.check_neverHalts c1545M c1545S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1545t_closed)⟩
noncomputable def c1546M : Machine 4 := unpackMachine4 14125431457
noncomputable def c1546tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfe33f7cfd0f0bc3100c3c30f0f00f1
noncomputable def c1546tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ffc3f33ffffef3f83fe3ff8c3f
noncomputable def c1546t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c1546tl c1546tr
noncomputable def c1546S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1546t⟩
theorem c1546tl_closed : every (GhostNGram.checkLocal c1546M c1546S 1) c1546tl.values = true := by
  decide +kernel
theorem c1546tr_closed : every (GhostNGram.checkLocal c1546M c1546S 1) c1546tr.values = true := by
  decide +kernel
theorem c1546t_closed : every (GhostNGram.checkLocal c1546M c1546S 1) c1546t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c1546tl c1546tr (by decide +kernel) c1546tl_closed c1546tr_closed
noncomputable def c1546 : VerifiedNonhalting4 := ⟨c1546M,
  GhostNGram.check_neverHalts c1546M c1546S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1546t_closed)⟩
noncomputable def c1547M : Machine 4 := unpackMachine4 14125431477
noncomputable def c1547tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c020f0bcfd000b00203c70f100c3c30f0f0cfd
noncomputable def c1547tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfff3fcffefff8c3fc3f83fe3f0bfc203fb3fe
noncomputable def c1547t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13250) c1547tl c1547tr
noncomputable def c1547S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1547t⟩
theorem c1547tl_closed : every (GhostNGram.checkLocal c1547M c1547S 1) c1547tl.values = true := by
  decide +kernel
theorem c1547tr_closed : every (GhostNGram.checkLocal c1547M c1547S 1) c1547tr.values = true := by
  decide +kernel
theorem c1547t_closed : every (GhostNGram.checkLocal c1547M c1547S 1) c1547t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13250) c1547tl c1547tr (by decide +kernel) c1547tl_closed c1547tr_closed
noncomputable def c1547 : VerifiedNonhalting4 := ⟨c1547M,
  GhostNGram.check_neverHalts c1547M c1547S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1547t_closed)⟩
noncomputable def c1548M : Machine 4 := unpackMachine4 14125431537
noncomputable def c1548tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffcf3f03fc3ff3c3c00c3c300fc0cfc
noncomputable def c1548tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffcc3f33fc0fe0fc4cfd0f083fe
noncomputable def c1548t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c1548tl c1548tr
noncomputable def c1548S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1548t⟩
theorem c1548tl_closed : every (GhostNGram.checkLocal c1548M c1548S 1) c1548tl.values = true := by
  decide +kernel
theorem c1548tr_closed : every (GhostNGram.checkLocal c1548M c1548S 1) c1548tr.values = true := by
  decide +kernel
theorem c1548t_closed : every (GhostNGram.checkLocal c1548M c1548S 1) c1548t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c1548tl c1548tr (by decide +kernel) c1548tl_closed c1548tr_closed
noncomputable def c1548 : VerifiedNonhalting4 := ⟨c1548M,
  GhostNGram.check_neverHalts c1548M c1548S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1548t_closed)⟩
noncomputable def c1549M : Machine 4 := unpackMachine4 14125431557
noncomputable def c1549t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33fc0fe0ff8c3f03c4cfd00c3c30f0f03c2
noncomputable def c1549S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1549t⟩
theorem c1549t_closed : every (GhostNGram.checkLocal c1549M c1549S 1) c1549t.values = true := by
  decide +kernel
noncomputable def c1549 : VerifiedNonhalting4 := ⟨c1549M,
  GhostNGram.check_neverHalts c1549M c1549S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1549t_closed)⟩
noncomputable def c1550M : Machine 4 := unpackMachine4 14125431577
noncomputable def c1550tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fbcfd0f080f100c3c30f0f0cfd
noncomputable def c1550tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ffc3f33ffffef3f83fe3ff8c3f
noncomputable def c1550t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c1550tl c1550tr
noncomputable def c1550S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1550t⟩
theorem c1550tl_closed : every (GhostNGram.checkLocal c1550M c1550S 1) c1550tl.values = true := by
  decide +kernel
theorem c1550tr_closed : every (GhostNGram.checkLocal c1550M c1550S 1) c1550tr.values = true := by
  decide +kernel
theorem c1550t_closed : every (GhostNGram.checkLocal c1550M c1550S 1) c1550t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c1550tl c1550tr (by decide +kernel) c1550tl_closed c1550tr_closed
noncomputable def c1550 : VerifiedNonhalting4 := ⟨c1550M,
  GhostNGram.check_neverHalts c1550M c1550S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1550t_closed)⟩
noncomputable def c1551M : Machine 4 := unpackMachine4 14125431597
noncomputable def c1551t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33fc0fe0ff8c3f03c4cfd00c3c30f0f03c2
noncomputable def c1551S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1551t⟩
theorem c1551t_closed : every (GhostNGram.checkLocal c1551M c1551S 1) c1551t.values = true := by
  decide +kernel
noncomputable def c1551 : VerifiedNonhalting4 := ⟨c1551M,
  GhostNGram.check_neverHalts c1551M c1551S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1551t_closed)⟩
noncomputable def c1552M : Machine 4 := unpackMachine4 14125439237
noncomputable def c1552t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33ff30fc3ff03fb3c23f0b0fe33f40f1c3c700c00c3c3033303c2
noncomputable def c1552S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1552t⟩
theorem c1552t_closed : every (GhostNGram.checkLocal c1552M c1552S 1) c1552t.values = true := by
  decide +kernel
noncomputable def c1552 : VerifiedNonhalting4 := ⟨c1552M,
  GhostNGram.check_neverHalts c1552M c1552S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1552t_closed)⟩
noncomputable def c1553M : Machine 4 := unpackMachine4 14125439337
noncomputable def c1553tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcccf330f0cf03030cfc33ff00033f3000c3c30f3c0c0c
noncomputable def c1553tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xffcfff30fcf3f33fc3c203f8cfdff300f13ff43fe
noncomputable def c1553t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4044) c1553tl c1553tr
noncomputable def c1553S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1553t⟩
theorem c1553tl_closed : every (GhostNGram.checkLocal c1553M c1553S 1) c1553tl.values = true := by
  decide +kernel
theorem c1553tr_closed : every (GhostNGram.checkLocal c1553M c1553S 1) c1553tr.values = true := by
  decide +kernel
theorem c1553t_closed : every (GhostNGram.checkLocal c1553M c1553S 1) c1553t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4044) c1553tl c1553tr (by decide +kernel) c1553tl_closed c1553tr_closed
noncomputable def c1553 : VerifiedNonhalting4 := ⟨c1553M,
  GhostNGram.check_neverHalts c1553M c1553S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1553t_closed)⟩
noncomputable def c1554M : Machine 4 := unpackMachine4 14125439437
noncomputable def c1554t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ffffff30fc3c203f83ff33f7cfc03c7c3c00c3c3033f3cfd
noncomputable def c1554S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1554t⟩
theorem c1554t_closed : every (GhostNGram.checkLocal c1554M c1554S 1) c1554t.values = true := by
  decide +kernel
noncomputable def c1554 : VerifiedNonhalting4 := ⟨c1554M,
  GhostNGram.check_neverHalts c1554M c1554S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1554t_closed)⟩
noncomputable def c1555M : Machine 4 := unpackMachine4 14125439457
noncomputable def c1555tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3f40f1f0f4cfd33f3cfc00c3c30f0f3c31
noncomputable def c1555tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffcff0ffcfff30ffc3f03f8cfef3f8cff
noncomputable def c1555t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c1555tl c1555tr
noncomputable def c1555S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1555t⟩
theorem c1555tl_closed : every (GhostNGram.checkLocal c1555M c1555S 1) c1555tl.values = true := by
  decide +kernel
theorem c1555tr_closed : every (GhostNGram.checkLocal c1555M c1555S 1) c1555tr.values = true := by
  decide +kernel
theorem c1555t_closed : every (GhostNGram.checkLocal c1555M c1555S 1) c1555t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c1555tl c1555tr (by decide +kernel) c1555tl_closed c1555tr_closed
noncomputable def c1555 : VerifiedNonhalting4 := ⟨c1555M,
  GhostNGram.check_neverHalts c1555M c1555S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1555t_closed)⟩
noncomputable def c1556M : Machine 4 := unpackMachine4 14125439497
noncomputable def c1556t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fffffff0fc0fe30fc3fff3f40f133f4cfc00c3c30f3f03c2
noncomputable def c1556S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1556t⟩
theorem c1556t_closed : every (GhostNGram.checkLocal c1556M c1556S 1) c1556t.values = true := by
  decide +kernel
noncomputable def c1556 : VerifiedNonhalting4 := ⟨c1556M,
  GhostNGram.check_neverHalts c1556M c1556S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1556t_closed)⟩
noncomputable def c1557M : Machine 4 := unpackMachine4 14125439537
noncomputable def c1557tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffcf3f03fc3ff3c3c00c3c300fc0cfc
noncomputable def c1557tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfff30fccff0ffc0fe0fc4cfd0f083fe
noncomputable def c1557t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c1557tl c1557tr
noncomputable def c1557S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1557t⟩
theorem c1557tl_closed : every (GhostNGram.checkLocal c1557M c1557S 1) c1557tl.values = true := by
  decide +kernel
theorem c1557tr_closed : every (GhostNGram.checkLocal c1557M c1557S 1) c1557tr.values = true := by
  decide +kernel
theorem c1557t_closed : every (GhostNGram.checkLocal c1557M c1557S 1) c1557t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c1557tl c1557tr (by decide +kernel) c1557tl_closed c1557tr_closed
noncomputable def c1557 : VerifiedNonhalting4 := ⟨c1557M,
  GhostNGram.check_neverHalts c1557M c1557S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1557t_closed)⟩
noncomputable def c1558M : Machine 4 := unpackMachine4 14125439577
noncomputable def c1558tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfe33f8cfdf3f43c233f3cfc00c3c30f0f00f1
noncomputable def c1558tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffcff0ffcfff30ffc3f0ff8ffefff8cff
noncomputable def c1558t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15614) c1558tl c1558tr
noncomputable def c1558S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1558t⟩
theorem c1558tl_closed : every (GhostNGram.checkLocal c1558M c1558S 1) c1558tl.values = true := by
  decide +kernel
theorem c1558tr_closed : every (GhostNGram.checkLocal c1558M c1558S 1) c1558tr.values = true := by
  decide +kernel
theorem c1558t_closed : every (GhostNGram.checkLocal c1558M c1558S 1) c1558t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15614) c1558tl c1558tr (by decide +kernel) c1558tl_closed c1558tr_closed
noncomputable def c1558 : VerifiedNonhalting4 := ⟨c1558M,
  GhostNGram.check_neverHalts c1558M c1558S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1558t_closed)⟩
noncomputable def c1559M : Machine 4 := unpackMachine4 14125439597
noncomputable def c1559t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff0f080fe30fc0f100c3c3033f0cfd
noncomputable def c1559S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1559t⟩
theorem c1559t_closed : every (GhostNGram.checkLocal c1559M c1559S 1) c1559t.values = true := by
  decide +kernel
noncomputable def c1559 : VerifiedNonhalting4 := ⟨c1559M,
  GhostNGram.check_neverHalts c1559M c1559S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1559t_closed)⟩
noncomputable def c1560M : Machine 4 := unpackMachine4 15405287217
noncomputable def c1560t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3f33fbcfe30fc3c200c3c3103c40fe
noncomputable def c1560S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1560t⟩
theorem c1560t_closed : every (GhostNGram.checkLocal c1560M c1560S 1) c1560t.values = true := by
  decide +kernel
noncomputable def c1560 : VerifiedNonhalting4 := ⟨c1560M,
  GhostNGram.check_neverHalts c1560M c1560S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1560t_closed)⟩
noncomputable def c1561M : Machine 4 := unpackMachine4 16685287217
noncomputable def c1561t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30fe30fffc2cf08fc203fb002f00b0f100c00f100083c2
noncomputable def c1561S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1561t⟩
theorem c1561t_closed : every (GhostNGram.checkLocal c1561M c1561S 1) c1561t.values = true := by
  decide +kernel
noncomputable def c1561 : VerifiedNonhalting4 := ⟨c1561M,
  GhostNGram.check_neverHalts c1561M c1561S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1561t_closed)⟩
noncomputable def c1562M : Machine 4 := unpackMachine4 18029287217
noncomputable def c1562t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cfff0fccfff00cffefff8c3f03fbcf10f080f100c303033c43fe
noncomputable def c1562S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1562t⟩
theorem c1562t_closed : every (GhostNGram.checkLocal c1562M c1562S 1) c1562t.values = true := by
  decide +kernel
noncomputable def c1562 : VerifiedNonhalting4 := ⟨c1562M,
  GhostNGram.check_neverHalts c1562M c1562S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1562t_closed)⟩
noncomputable def c1563M : Machine 4 := unpackMachine4 18093287217
noncomputable def c1563t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x30fcc03f00c0feff0b03ec3fb3c2f3083c2c3c4030c0c40f13308fc2
noncomputable def c1563S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1563t⟩
theorem c1563t_closed : every (GhostNGram.checkLocal c1563M c1563S 1) c1563t.values = true := by
  decide +kernel
noncomputable def c1563 : VerifiedNonhalting4 := ⟨c1563M,
  GhostNGram.check_neverHalts c1563M c1563S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1563t_closed)⟩
noncomputable def c1564M : Machine 4 := unpackMachine4 18349287337
noncomputable def c1564t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fc0fef00c0f100c000c30303c2
noncomputable def c1564S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1564t⟩
theorem c1564t_closed : every (GhostNGram.checkLocal c1564M c1564S 1) c1564t.values = true := by
  decide +kernel
noncomputable def c1564 : VerifiedNonhalting4 := ⟨c1564M,
  GhostNGram.check_neverHalts c1564M c1564S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1564t_closed)⟩
noncomputable def c1565M : Machine 4 := unpackMachine4 18349287397
noncomputable def c1565t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f30fc003300fc0303c43c200c000c30300fe
noncomputable def c1565S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1565t⟩
theorem c1565t_closed : every (GhostNGram.checkLocal c1565M c1565S 1) c1565t.values = true := by
  decide +kernel
noncomputable def c1565 : VerifiedNonhalting4 := ⟨c1565M,
  GhostNGram.check_neverHalts c1565M c1565S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1565t_closed)⟩
noncomputable def c1566M : Machine 4 := unpackMachine4 18349287537
noncomputable def c1566tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffc03c7cfc0ff0ffcf0f00fc00c03f030f0cfc
noncomputable def c1566tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffccfff3fcffff00cc3f0f080fe0ffbc3f
noncomputable def c1566t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c1566tl c1566tr
noncomputable def c1566S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1566t⟩
theorem c1566tl_closed : every (GhostNGram.checkLocal c1566M c1566S 1) c1566tl.values = true := by
  decide +kernel
theorem c1566tr_closed : every (GhostNGram.checkLocal c1566M c1566S 1) c1566tr.values = true := by
  decide +kernel
theorem c1566t_closed : every (GhostNGram.checkLocal c1566M c1566S 1) c1566t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c1566tl c1566tr (by decide +kernel) c1566tl_closed c1566tr_closed
noncomputable def c1566 : VerifiedNonhalting4 := ⟨c1566M,
  GhostNGram.check_neverHalts c1566M c1566S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1566t_closed)⟩
noncomputable def c1567M : Machine 4 := unpackMachine4 18349287597
noncomputable def c1567t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffc0330fc3c200c0c3c03c40fe
noncomputable def c1567S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1567t⟩
theorem c1567t_closed : every (GhostNGram.checkLocal c1567M c1567S 1) c1567t.values = true := by
  decide +kernel
noncomputable def c1567 : VerifiedNonhalting4 := ⟨c1567M,
  GhostNGram.check_neverHalts c1567M c1567S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1567t_closed)⟩
noncomputable def c1568M : Machine 4 := unpackMachine4 18669303217
noncomputable def c1568tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc308ccdf3340c203c70f100c3c3000c700d
noncomputable def c1568tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3fc3f8c33f0cc03ecf08fc2ff080fe
noncomputable def c1568t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c1568tl c1568tr
noncomputable def c1568S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1568t⟩
theorem c1568tl_closed : every (GhostNGram.checkLocal c1568M c1568S 1) c1568tl.values = true := by
  decide +kernel
theorem c1568tr_closed : every (GhostNGram.checkLocal c1568M c1568S 1) c1568tr.values = true := by
  decide +kernel
theorem c1568t_closed : every (GhostNGram.checkLocal c1568M c1568S 1) c1568t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c1568tl c1568tr (by decide +kernel) c1568tl_closed c1568tr_closed
noncomputable def c1568 : VerifiedNonhalting4 := ⟨c1568M,
  GhostNGram.check_neverHalts c1568M c1568S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1568t_closed)⟩
noncomputable def c1569M : Machine 4 := unpackMachine4 18669311217
noncomputable def c1569t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x30fcc33f0cc0feff0b03ec3fb3c2f3343c2c3c4030f0c00f13334fc2
noncomputable def c1569S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1569t⟩
theorem c1569t_closed : every (GhostNGram.checkLocal c1569M c1569S 1) c1569t.values = true := by
  decide +kernel
noncomputable def c1569 : VerifiedNonhalting4 := ⟨c1569M,
  GhostNGram.check_neverHalts c1569M c1569S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1569t_closed)⟩
noncomputable def c1570M : Machine 4 := unpackMachine4 18669319217
noncomputable def c1570t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x30ffc33c0ff0feff080fe30cf3c2f3343c2c3c4030f0c00f13334fc2
noncomputable def c1570S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1570t⟩
theorem c1570t_closed : every (GhostNGram.checkLocal c1570M c1570S 1) c1570t.values = true := by
  decide +kernel
noncomputable def c1570 : VerifiedNonhalting4 := ⟨c1570M,
  GhostNGram.check_neverHalts c1570M c1570S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1570t_closed)⟩
noncomputable def c1571M : Machine 4 := unpackMachine4 18669343217
noncomputable def c1571tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xd67da8d40030ed8a35019a01db0b40005b149993356000ec940033df6a350000000ca04cd88ecf7d8336201d9f80cd8bdef7d800000000601ab48000180336367bdf600003ed4999
noncomputable def c1571tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x66d9f68d3019a3b6234c066800058f000d6c51b38cd58000483019af7da34c0006293302000c000da580000065302019b67bed140668ecfb4500016a4cc080033ed46ce
noncomputable def c1571t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 27579579205) c1571tl c1571tr
noncomputable def c1571S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x3b62cfb3df600ed6c51f6a0ecfb3def7bc0018000), (unpackWindows 4 3 5 0x19a66ac0030000), c1571t⟩
theorem c1571tl_closed : every (GhostNGram.checkLocal c1571M c1571S 2) c1571tl.values = true := by
  decide +kernel
theorem c1571tr_closed : every (GhostNGram.checkLocal c1571M c1571S 2) c1571tr.values = true := by
  decide +kernel
theorem c1571t_closed : every (GhostNGram.checkLocal c1571M c1571S 2) c1571t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 27579579205) c1571tl c1571tr (by decide +kernel) c1571tl_closed c1571tr_closed
noncomputable def c1571 : VerifiedNonhalting4 := ⟨c1571M,
  GhostNGram.check_neverHalts c1571M c1571S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1571t_closed)⟩
noncomputable def c1572M : Machine 4 := unpackMachine4 18669383217
noncomputable def c1572t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30ffc3ff3f80fe33fbc33f3f7c3d33f7c3100c3c3003c43c2
noncomputable def c1572S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1572t⟩
theorem c1572t_closed : every (GhostNGram.checkLocal c1572M c1572S 1) c1572t.values = true := by
  decide +kernel
noncomputable def c1572 : VerifiedNonhalting4 := ⟨c1572M,
  GhostNGram.check_neverHalts c1572M c1572S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1572t_closed)⟩
noncomputable def c1573M : Machine 4 := unpackMachine4 18669391217
noncomputable def c1573t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30ffc3e03fbc3333f7cfd00c3c3003c43c2
noncomputable def c1573S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1573t⟩
theorem c1573t_closed : every (GhostNGram.checkLocal c1573M c1573S 1) c1573t.values = true := by
  decide +kernel
noncomputable def c1573 : VerifiedNonhalting4 := ⟨c1573M,
  GhostNGram.check_neverHalts c1573M c1573S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1573t_closed)⟩
noncomputable def c1574M : Machine 4 := unpackMachine4 18669399217
noncomputable def c1574t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0fc0fef0ccc3f33f7cfd00c3c3003c43c2
noncomputable def c1574S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1574t⟩
theorem c1574t_closed : every (GhostNGram.checkLocal c1574M c1574S 1) c1574t.values = true := by
  decide +kernel
noncomputable def c1574 : VerifiedNonhalting4 := ⟨c1574M,
  GhostNGram.check_neverHalts c1574M c1574S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1574t_closed)⟩
noncomputable def c1575M : Machine 4 := unpackMachine4 18669423217
noncomputable def c1575tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffdf3f43fd3ff43f100c3c3003c4cfd
noncomputable def c1575tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff33ffcff3ffcc3f03f83fef0cfc3f
noncomputable def c1575t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c1575tl c1575tr
noncomputable def c1575S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1575t⟩
theorem c1575tl_closed : every (GhostNGram.checkLocal c1575M c1575S 1) c1575tl.values = true := by
  decide +kernel
theorem c1575tr_closed : every (GhostNGram.checkLocal c1575M c1575S 1) c1575tr.values = true := by
  decide +kernel
theorem c1575t_closed : every (GhostNGram.checkLocal c1575M c1575S 1) c1575t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c1575tl c1575tr (by decide +kernel) c1575tl_closed c1575tr_closed
noncomputable def c1575 : VerifiedNonhalting4 := ⟨c1575M,
  GhostNGram.check_neverHalts c1575M c1575S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1575t_closed)⟩
noncomputable def c1576M : Machine 4 := unpackMachine4 18669431217
noncomputable def c1576t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cfff0fccfff0ccffefff8c3f03fbcfd0f080f100c3c3033f43fe
noncomputable def c1576S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1576t⟩
theorem c1576t_closed : every (GhostNGram.checkLocal c1576M c1576S 1) c1576t.values = true := by
  decide +kernel
noncomputable def c1576 : VerifiedNonhalting4 := ⟨c1576M,
  GhostNGram.check_neverHalts c1576M c1576S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1576t_closed)⟩
noncomputable def c1577M : Machine 4 := unpackMachine4 18669439217
noncomputable def c1577t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fff0ffcfff33fcc3ff0ffcff03fbcfd0f080f100c3c3033f7c33
noncomputable def c1577S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1577t⟩
theorem c1577t_closed : every (GhostNGram.checkLocal c1577M c1577S 1) c1577t.values = true := by
  decide +kernel
noncomputable def c1577 : VerifiedNonhalting4 := ⟨c1577M,
  GhostNGram.check_neverHalts c1577M c1577S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1577t_closed)⟩
noncomputable def c1578M : Machine 4 := unpackMachine4 18733287217
noncomputable def c1578t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0ffcfef0ccc3f0f080fe00c3c3103c4cfe
noncomputable def c1578S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1578t⟩
theorem c1578t_closed : every (GhostNGram.checkLocal c1578M c1578S 1) c1578t.values = true := by
  decide +kernel
noncomputable def c1578 : VerifiedNonhalting4 := ⟨c1578M,
  GhostNGram.check_neverHalts c1578M c1578S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1578t_closed)⟩
noncomputable def c1579M : Machine 4 := unpackMachine4 18989287337
noncomputable def c1579tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf10f08fcc3333cccff3030c3c30c0c00c000cf033f0c
noncomputable def c1579tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffffffccff3cfff3ff3ffff330fff330ffbc33f3cfc3f
noncomputable def c1579t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c1579tl c1579tr
noncomputable def c1579S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1579t⟩
theorem c1579tl_closed : every (GhostNGram.checkLocal c1579M c1579S 1) c1579tl.values = true := by
  decide +kernel
theorem c1579tr_closed : every (GhostNGram.checkLocal c1579M c1579S 1) c1579tr.values = true := by
  decide +kernel
theorem c1579t_closed : every (GhostNGram.checkLocal c1579M c1579S 1) c1579t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c1579tl c1579tr (by decide +kernel) c1579tl_closed c1579tr_closed
noncomputable def c1579 : VerifiedNonhalting4 := ⟨c1579M,
  GhostNGram.check_neverHalts c1579M c1579S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1579t_closed)⟩
noncomputable def c1580M : Machine 4 := unpackMachine4 18989287397
noncomputable def c1580tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0cc33303f83f10f083feff303cc3f30ccc00c00f0f3300f1
noncomputable def c1580tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffffffccff3cfff3ff3fcc3ff0fcff333cfcf3ffcc33f
noncomputable def c1580t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16179) c1580tl c1580tr
noncomputable def c1580S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1580t⟩
theorem c1580tl_closed : every (GhostNGram.checkLocal c1580M c1580S 1) c1580tl.values = true := by
  decide +kernel
theorem c1580tr_closed : every (GhostNGram.checkLocal c1580M c1580S 1) c1580tr.values = true := by
  decide +kernel
theorem c1580t_closed : every (GhostNGram.checkLocal c1580M c1580S 1) c1580t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16179) c1580tl c1580tr (by decide +kernel) c1580tl_closed c1580tr_closed
noncomputable def c1580 : VerifiedNonhalting4 := ⟨c1580M,
  GhostNGram.check_neverHalts c1580M c1580S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1580t_closed)⟩
noncomputable def c1581M : Machine 4 := unpackMachine4 18989287537
noncomputable def c1581tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f13ff3ffc03c7cfc00c03f033f03fc
noncomputable def c1581tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff33ffcff3ffcc3f03f83fef0cfc3f
noncomputable def c1581t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c1581tl c1581tr
noncomputable def c1581S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1581t⟩
theorem c1581tl_closed : every (GhostNGram.checkLocal c1581M c1581S 1) c1581tl.values = true := by
  decide +kernel
theorem c1581tr_closed : every (GhostNGram.checkLocal c1581M c1581S 1) c1581tr.values = true := by
  decide +kernel
theorem c1581t_closed : every (GhostNGram.checkLocal c1581M c1581S 1) c1581t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c1581tl c1581tr (by decide +kernel) c1581tl_closed c1581tr_closed
noncomputable def c1581 : VerifiedNonhalting4 := ⟨c1581M,
  GhostNGram.check_neverHalts c1581M c1581S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1581t_closed)⟩
noncomputable def c1582M : Machine 4 := unpackMachine4 18989287597
noncomputable def c1582t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fffffff3ffc3f33fc3fff0cc3c203fbcfc00c0cfc03c4c3f
noncomputable def c1582S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1582t⟩
theorem c1582t_closed : every (GhostNGram.checkLocal c1582M c1582S 1) c1582t.values = true := by
  decide +kernel
noncomputable def c1582 : VerifiedNonhalting4 := ⟨c1582M,
  GhostNGram.check_neverHalts c1582M c1582S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1582t_closed)⟩
noncomputable def c1583M : Machine 4 := unpackMachine4 20525287237
noncomputable def c1583t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc3f0f080fe033003000300f1
noncomputable def c1583S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1583t⟩
theorem c1583t_closed : every (GhostNGram.checkLocal c1583M c1583S 1) c1583t.values = true := by
  decide +kernel
noncomputable def c1583 : VerifiedNonhalting4 := ⟨c1583M,
  GhostNGram.check_neverHalts c1583M c1583S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1583t_closed)⟩
noncomputable def c1584M : Machine 4 := unpackMachine4 20525295257
noncomputable def c1584t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc3f0f080fe03c4030033000d
noncomputable def c1584S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1584t⟩
theorem c1584t_closed : every (GhostNGram.checkLocal c1584M c1584S 1) c1584t.values = true := by
  decide +kernel
noncomputable def c1584 : VerifiedNonhalting4 := ⟨c1584M,
  GhostNGram.check_neverHalts c1584M c1584S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1584t_closed)⟩
noncomputable def c1585M : Machine 4 := unpackMachine4 20525311257
noncomputable def c1585t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fc3c203f800d00c00cc03c4002
noncomputable def c1585S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1585t⟩
theorem c1585t_closed : every (GhostNGram.checkLocal c1585M c1585S 1) c1585t.values = true := by
  decide +kernel
noncomputable def c1585 : VerifiedNonhalting4 := ⟨c1585M,
  GhostNGram.check_neverHalts c1585M c1585S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1585t_closed)⟩
noncomputable def c1586M : Machine 4 := unpackMachine4 20525335257
noncomputable def c1586t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc3f0f080fe03c4030033000d
noncomputable def c1586S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1586t⟩
theorem c1586t_closed : every (GhostNGram.checkLocal c1586M c1586S 1) c1586t.values = true := by
  decide +kernel
noncomputable def c1586 : VerifiedNonhalting4 := ⟨c1586M,
  GhostNGram.check_neverHalts c1586M c1586S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1586t_closed)⟩
noncomputable def c1587M : Machine 4 := unpackMachine4 20525351257
noncomputable def c1587t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fc3c203f800d00c00cc03c4002
noncomputable def c1587S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1587t⟩
theorem c1587t_closed : every (GhostNGram.checkLocal c1587M c1587S 1) c1587t.values = true := by
  decide +kernel
noncomputable def c1587 : VerifiedNonhalting4 := ⟨c1587M,
  GhostNGram.check_neverHalts c1587M c1587S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1587t_closed)⟩
noncomputable def c1588M : Machine 4 := unpackMachine4 20525383257
noncomputable def c1588t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fc3c203f80f100c00cc30c403d
noncomputable def c1588S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1588t⟩
theorem c1588t_closed : every (GhostNGram.checkLocal c1588M c1588S 1) c1588t.values = true := by
  decide +kernel
noncomputable def c1588 : VerifiedNonhalting4 := ⟨c1588M,
  GhostNGram.check_neverHalts c1588M c1588S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1588t_closed)⟩
noncomputable def c1589M : Machine 4 := unpackMachine4 20525391257
noncomputable def c1589t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc3f03fb0fecf08c020f08fc2000b0f100f70cc00c00cc03c7002
noncomputable def c1589S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1589t⟩
theorem c1589t_closed : every (GhostNGram.checkLocal c1589M c1589S 1) c1589t.values = true := by
  decide +kernel
noncomputable def c1589 : VerifiedNonhalting4 := ⟨c1589M,
  GhostNGram.check_neverHalts c1589M c1589S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1589t_closed)⟩
noncomputable def c1590M : Machine 4 := unpackMachine4 20525415257
noncomputable def c1590t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ffcc3f33fc0fe0ff43c20ff803d03c43f1033003003c03f00f300fd
noncomputable def c1590S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c1590t⟩
theorem c1590t_closed : every (GhostNGram.checkLocal c1590M c1590S 1) c1590t.values = true := by
  decide +kernel
noncomputable def c1590 : VerifiedNonhalting4 := ⟨c1590M,
  GhostNGram.check_neverHalts c1590M c1590S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1590t_closed)⟩
noncomputable def c1591M : Machine 4 := unpackMachine4 20525423257
noncomputable def c1591t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc3f0f080fe03c4030033003d
noncomputable def c1591S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1591t⟩
theorem c1591t_closed : every (GhostNGram.checkLocal c1591M c1591S 1) c1591t.values = true := by
  decide +kernel
noncomputable def c1591 : VerifiedNonhalting4 := ⟨c1591M,
  GhostNGram.check_neverHalts c1591M c1591S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1591t_closed)⟩
noncomputable def c1592M : Machine 4 := unpackMachine4 20653287277
noncomputable def c1592t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x30ff0fe300f03e3f0803e03f83c2c3c4cc2c0c403003330cc03c73c2
noncomputable def c1592S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1592t⟩
theorem c1592t_closed : every (GhostNGram.checkLocal c1592M c1592S 1) c1592t.values = true := by
  decide +kernel
noncomputable def c1592 : VerifiedNonhalting4 := ⟨c1592M,
  GhostNGram.check_neverHalts c1592M c1592S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1592t_closed)⟩
noncomputable def c1593M : Machine 4 := unpackMachine4 20781287277
noncomputable def c1593t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc3fc00cc03c3f803e03f8003cf0b0f10f0b0cc00c00cc03c4fc2
noncomputable def c1593S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1593t⟩
theorem c1593t_closed : every (GhostNGram.checkLocal c1593M c1593S 1) c1593t.values = true := by
  decide +kernel
noncomputable def c1593 : VerifiedNonhalting4 := ⟨c1593M,
  GhostNGram.check_neverHalts c1593M c1593S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1593t_closed)⟩
noncomputable def c1594M : Machine 4 := unpackMachine4 21293287277
noncomputable def c1594tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33c203c70f10f08ccc00c00ccc333c31
noncomputable def c1594tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0fcc3330ff0fe00fb03e03f8cfe
noncomputable def c1594t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4034) c1594tl c1594tr
noncomputable def c1594S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1594t⟩
theorem c1594tl_closed : every (GhostNGram.checkLocal c1594M c1594S 1) c1594tl.values = true := by
  decide +kernel
theorem c1594tr_closed : every (GhostNGram.checkLocal c1594M c1594S 1) c1594tr.values = true := by
  decide +kernel
theorem c1594t_closed : every (GhostNGram.checkLocal c1594M c1594S 1) c1594t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4034) c1594tl c1594tr (by decide +kernel) c1594tl_closed c1594tr_closed
noncomputable def c1594 : VerifiedNonhalting4 := ⟨c1594M,
  GhostNGram.check_neverHalts c1594M c1594S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1594t_closed)⟩
noncomputable def c1595M : Machine 4 := unpackMachine4 20525287297
noncomputable def c1595t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ffccff0ffcc3f0ff803f03fc3c203c43f1033003003c03f00f300fe
noncomputable def c1595S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c1595t⟩
theorem c1595t_closed : every (GhostNGram.checkLocal c1595M c1595S 1) c1595t.values = true := by
  decide +kernel
noncomputable def c1595 : VerifiedNonhalting4 := ⟨c1595M,
  GhostNGram.check_neverHalts c1595M c1595S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1595t_closed)⟩
noncomputable def c1596M : Machine 4 := unpackMachine4 20525287337
noncomputable def c1596t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cfc0fe30fc0f100c033003303c2
noncomputable def c1596S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c1596t⟩
theorem c1596t_closed : every (GhostNGram.checkLocal c1596M c1596S 1) c1596t.values = true := by
  decide +kernel
noncomputable def c1596 : VerifiedNonhalting4 := ⟨c1596M,
  GhostNGram.check_neverHalts c1596M c1596S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1596t_closed)⟩
noncomputable def c1597M : Machine 4 := unpackMachine4 20589287357
noncomputable def c1597tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf10cc4f31cf330cc0f30c31cc333f0c03333000c3030c3c00cc
noncomputable def c1597tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfff3cfccff3f0cf03330cc3f0ff833e03f83c23fc40c200f8c03
noncomputable def c1597t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3313) c1597tl c1597tr
noncomputable def c1597S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1597t⟩
theorem c1597tl_closed : every (GhostNGram.checkLocal c1597M c1597S 1) c1597tl.values = true := by
  decide +kernel
theorem c1597tr_closed : every (GhostNGram.checkLocal c1597M c1597S 1) c1597tr.values = true := by
  decide +kernel
theorem c1597t_closed : every (GhostNGram.checkLocal c1597M c1597S 1) c1597t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3313) c1597tl c1597tr (by decide +kernel) c1597tl_closed c1597tr_closed
noncomputable def c1597 : VerifiedNonhalting4 := ⟨c1597M,
  GhostNGram.check_neverHalts c1597M c1597S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1597t_closed)⟩
noncomputable def c1598M : Machine 4 := unpackMachine4 20717287357
noncomputable def c1598tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30b0c20c08002c00b30203c73313cc70cc00c00cc0cc70f1
noncomputable def c1598tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30fcf3f3c0f0fe300ccc3ccfb03e0cf8fc20f0b3c200f80fe
noncomputable def c1598t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3266) c1598tl c1598tr
noncomputable def c1598S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c1598t⟩
theorem c1598tl_closed : every (GhostNGram.checkLocal c1598M c1598S 1) c1598tl.values = true := by
  decide +kernel
theorem c1598tr_closed : every (GhostNGram.checkLocal c1598M c1598S 1) c1598tr.values = true := by
  decide +kernel
theorem c1598t_closed : every (GhostNGram.checkLocal c1598M c1598S 1) c1598t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3266) c1598tl c1598tr (by decide +kernel) c1598tl_closed c1598tr_closed
noncomputable def c1598 : VerifiedNonhalting4 := ⟨c1598M,
  GhostNGram.check_neverHalts c1598M c1598S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1598t_closed)⟩
noncomputable def c1599M : Machine 4 := unpackMachine4 21357287357
noncomputable def c1599tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3ccc20330b0cc2f00080002c000bf002003c70331f0cc700cc000c000cc00cc700f1
noncomputable def c1599tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcc3cc303ffc0cc00fec03f830f3c0cf8f03e00cfb03c2ff30803c2f0f0bc33e
noncomputable def c1599t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64706) c1599tl c1599tr
noncomputable def c1599S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 7 3 2 0x3f3f30fcc00), c1599t⟩
theorem c1599tl_closed : every (GhostNGram.checkLocal c1599M c1599S 2) c1599tl.values = true := by
  decide +kernel
theorem c1599tr_closed : every (GhostNGram.checkLocal c1599M c1599S 2) c1599tr.values = true := by
  decide +kernel
theorem c1599t_closed : every (GhostNGram.checkLocal c1599M c1599S 2) c1599t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64706) c1599tl c1599tr (by decide +kernel) c1599tl_closed c1599tr_closed
noncomputable def c1599 : VerifiedNonhalting4 := ⟨c1599M,
  GhostNGram.check_neverHalts c1599M c1599S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1599t_closed)⟩
noncomputable def c1600M : Machine 4 := unpackMachine4 20653287377
noncomputable def c1600tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x308302cc08f02c0c40f100c00ccc3330f1
noncomputable def c1600tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30fc0fec3f8c033f0803e33083c2cf0b03e
noncomputable def c1600t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12482) c1600tl c1600tr
noncomputable def c1600S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1600t⟩
theorem c1600tl_closed : every (GhostNGram.checkLocal c1600M c1600S 1) c1600tl.values = true := by
  decide +kernel
theorem c1600tr_closed : every (GhostNGram.checkLocal c1600M c1600S 1) c1600tr.values = true := by
  decide +kernel
theorem c1600t_closed : every (GhostNGram.checkLocal c1600M c1600S 1) c1600t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12482) c1600tl c1600tr (by decide +kernel) c1600tl_closed c1600tr_closed
noncomputable def c1600 : VerifiedNonhalting4 := ⟨c1600M,
  GhostNGram.check_neverHalts c1600M c1600S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1600t_closed)⟩
noncomputable def c1601M : Machine 4 := unpackMachine4 20781287377
noncomputable def c1601tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc30b3023c080c203c70f100c00ccc330302
noncomputable def c1601tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3f000f003300c0fecf08fc200fb0fe
noncomputable def c1601t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c1601tl c1601tr
noncomputable def c1601S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1601t⟩
theorem c1601tl_closed : every (GhostNGram.checkLocal c1601M c1601S 1) c1601tl.values = true := by
  decide +kernel
theorem c1601tr_closed : every (GhostNGram.checkLocal c1601M c1601S 1) c1601tr.values = true := by
  decide +kernel
theorem c1601t_closed : every (GhostNGram.checkLocal c1601M c1601S 1) c1601t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c1601tl c1601tr (by decide +kernel) c1601tl_closed c1601tr_closed
noncomputable def c1601 : VerifiedNonhalting4 := ⟨c1601M,
  GhostNGram.check_neverHalts c1601M c1601S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1601t_closed)⟩
noncomputable def c1602M : Machine 4 := unpackMachine4 20589287397
noncomputable def c1602t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33fcfff0c0c0fe0ff8c3f0fc43cc03c43f000c00f003303c2
noncomputable def c1602S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c1602t⟩
theorem c1602t_closed : every (GhostNGram.checkLocal c1602M c1602S 1) c1602t.values = true := by
  decide +kernel
noncomputable def c1602 : VerifiedNonhalting4 := ⟨c1602M,
  GhostNGram.check_neverHalts c1602M c1602S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1602t_closed)⟩
noncomputable def c1603M : Machine 4 := unpackMachine4 20653287397
noncomputable def c1603t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc3f03f830303c403003303c2
noncomputable def c1603S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1603t⟩
theorem c1603t_closed : every (GhostNGram.checkLocal c1603M c1603S 1) c1603t.values = true := by
  decide +kernel
noncomputable def c1603 : VerifiedNonhalting4 := ⟨c1603M,
  GhostNGram.check_neverHalts c1603M c1603S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1603t_closed)⟩
noncomputable def c1604M : Machine 4 := unpackMachine4 20717287397
noncomputable def c1604tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0b002030b0c203c70f100c00ccc330002
noncomputable def c1604tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3f0c0f3033c0f0fe3f0803e03f8c03
noncomputable def c1604t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13250) c1604tl c1604tr
noncomputable def c1604S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1604t⟩
theorem c1604tl_closed : every (GhostNGram.checkLocal c1604M c1604S 1) c1604tl.values = true := by
  decide +kernel
theorem c1604tr_closed : every (GhostNGram.checkLocal c1604M c1604S 1) c1604tr.values = true := by
  decide +kernel
theorem c1604t_closed : every (GhostNGram.checkLocal c1604M c1604S 1) c1604t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13250) c1604tl c1604tr (by decide +kernel) c1604tl_closed c1604tr_closed
noncomputable def c1604 : VerifiedNonhalting4 := ⟨c1604M,
  GhostNGram.check_neverHalts c1604M c1604S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1604t_closed)⟩
noncomputable def c1605M : Machine 4 := unpackMachine4 20781287397
noncomputable def c1605tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfe03c43f10f080cc00c00f00fc03cc
noncomputable def c1605tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfff03fccff0ffc03f0c0c0c30f0cc3f
noncomputable def c1605t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1022) c1605tl c1605tr
noncomputable def c1605S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c1605t⟩
theorem c1605tl_closed : every (GhostNGram.checkLocal c1605M c1605S 1) c1605tl.values = true := by
  decide +kernel
theorem c1605tr_closed : every (GhostNGram.checkLocal c1605M c1605S 1) c1605tr.values = true := by
  decide +kernel
theorem c1605t_closed : every (GhostNGram.checkLocal c1605M c1605S 1) c1605t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1022) c1605tl c1605tr (by decide +kernel) c1605tl_closed c1605tr_closed
noncomputable def c1605 : VerifiedNonhalting4 := ⟨c1605M,
  GhostNGram.check_neverHalts c1605M c1605S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1605t_closed)⟩
noncomputable def c1606M : Machine 4 := unpackMachine4 21293287397
noncomputable def c1606t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcff3ffc33303f83fe30fccf13fc43cc00c00cc03c43c2
noncomputable def c1606S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c1606t⟩
theorem c1606t_closed : every (GhostNGram.checkLocal c1606M c1606S 1) c1606t.values = true := by
  decide +kernel
noncomputable def c1606 : VerifiedNonhalting4 := ⟨c1606M,
  GhostNGram.check_neverHalts c1606M c1606S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1606t_closed)⟩
noncomputable def c1607M : Machine 4 := unpackMachine4 21357287397
noncomputable def c1607tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cc20f0b002f008cc203c70f100c00ccc330002
noncomputable def c1607tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f3330fc333ccccf3303fb0fe3f0bfc2c0f8c33
noncomputable def c1607t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13250) c1607tl c1607tr
noncomputable def c1607S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1607t⟩
theorem c1607tl_closed : every (GhostNGram.checkLocal c1607M c1607S 1) c1607tl.values = true := by
  decide +kernel
theorem c1607tr_closed : every (GhostNGram.checkLocal c1607M c1607S 1) c1607tr.values = true := by
  decide +kernel
theorem c1607t_closed : every (GhostNGram.checkLocal c1607M c1607S 1) c1607t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13250) c1607tl c1607tr (by decide +kernel) c1607tl_closed c1607tr_closed
noncomputable def c1607 : VerifiedNonhalting4 := ⟨c1607M,
  GhostNGram.check_neverHalts c1607M c1607S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1607t_closed)⟩
noncomputable def c1608M : Machine 4 := unpackMachine4 21421287397
noncomputable def c1608tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfe0ff80f10fc43c233303cc00c00f00330fcc
noncomputable def c1608tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffff3f33ffcfff0fc33f33ccff330fcf3f
noncomputable def c1608t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 819) c1608tl c1608tr
noncomputable def c1608S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1608t⟩
theorem c1608tl_closed : every (GhostNGram.checkLocal c1608M c1608S 1) c1608tl.values = true := by
  decide +kernel
theorem c1608tr_closed : every (GhostNGram.checkLocal c1608M c1608S 1) c1608tr.values = true := by
  decide +kernel
theorem c1608t_closed : every (GhostNGram.checkLocal c1608M c1608S 1) c1608t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 819) c1608tl c1608tr (by decide +kernel) c1608tl_closed c1608tr_closed
noncomputable def c1608 : VerifiedNonhalting4 := ⟨c1608M,
  GhostNGram.check_neverHalts c1608M c1608S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1608t_closed)⟩
noncomputable def c1609M : Machine 4 := unpackMachine4 21613287397
noncomputable def c1609t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cfc33330fc3c200c00cc03c40fe
noncomputable def c1609S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c1609t⟩
theorem c1609t_closed : every (GhostNGram.checkLocal c1609M c1609S 1) c1609t.values = true := by
  decide +kernel
noncomputable def c1609 : VerifiedNonhalting4 := ⟨c1609M,
  GhostNGram.check_neverHalts c1609M c1609S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1609t_closed)⟩
noncomputable def c1610M : Machine 4 := unpackMachine4 20525295437
noncomputable def c1610tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf130f00fcc3f003c00c0c30f0c303c
noncomputable def c1610tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3f3f080fec3f83c203370cd33373c2
noncomputable def c1610t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c1610tl c1610tr
noncomputable def c1610S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1610t⟩
theorem c1610tl_closed : every (GhostNGram.checkLocal c1610M c1610S 1) c1610tl.values = true := by
  decide +kernel
theorem c1610tr_closed : every (GhostNGram.checkLocal c1610M c1610S 1) c1610tr.values = true := by
  decide +kernel
theorem c1610t_closed : every (GhostNGram.checkLocal c1610M c1610S 1) c1610t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c1610tl c1610tr (by decide +kernel) c1610tl_closed c1610tr_closed
noncomputable def c1610 : VerifiedNonhalting4 := ⟨c1610M,
  GhostNGram.check_neverHalts c1610M c1610S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1610t_closed)⟩
noncomputable def c1611M : Machine 4 := unpackMachine4 20525319437
noncomputable def c1611tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3c4ffcfff3cfc03f0cfc0ff0c3c3fc3ff0f3c0030f0c0cf00fc3c3c
noncomputable def c1611tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ffc3ffcfff0ff30fc0ff33fc3fe0f080fe3f34ccdf3343cdff3703f
noncomputable def c1611t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c1611tl c1611tr
noncomputable def c1611S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1611t⟩
theorem c1611tl_closed : every (GhostNGram.checkLocal c1611M c1611S 1) c1611tl.values = true := by
  decide +kernel
theorem c1611tr_closed : every (GhostNGram.checkLocal c1611M c1611S 1) c1611tr.values = true := by
  decide +kernel
theorem c1611t_closed : every (GhostNGram.checkLocal c1611M c1611S 1) c1611t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c1611tl c1611tr (by decide +kernel) c1611tl_closed c1611tr_closed
noncomputable def c1611 : VerifiedNonhalting4 := ⟨c1611M,
  GhostNGram.check_neverHalts c1611M c1611S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1611t_closed)⟩
noncomputable def c1612M : Machine 4 := unpackMachine4 20525335437
noncomputable def c1612tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3f00fc33f0f3cf0f033cfcf3ff0f3c0ff0fcc0030f0c033033c0c3c
noncomputable def c1612tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfff3cfccff0ff83c203f8c3f3f37ccd0f340f13ff3ffc3337fcd
noncomputable def c1612t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1020) c1612tl c1612tr
noncomputable def c1612S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1612t⟩
theorem c1612tl_closed : every (GhostNGram.checkLocal c1612M c1612S 1) c1612tl.values = true := by
  decide +kernel
theorem c1612tr_closed : every (GhostNGram.checkLocal c1612M c1612S 1) c1612tr.values = true := by
  decide +kernel
theorem c1612t_closed : every (GhostNGram.checkLocal c1612M c1612S 1) c1612t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1020) c1612tl c1612tr (by decide +kernel) c1612tl_closed c1612tr_closed
noncomputable def c1612 : VerifiedNonhalting4 := ⟨c1612M,
  GhostNGram.check_neverHalts c1612M c1612S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1612t_closed)⟩
noncomputable def c1613M : Machine 4 := unpackMachine4 20525359437
noncomputable def c1613tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xffcf3f03fc03f0f3cfcf0cfc30f3cf0ffc3f3000c3c3003c3c3c
noncomputable def c1613tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xffffcfccff0cfc3fe30fcf3f0f08fcdff34ccd03c43f1f3340fe
noncomputable def c1613t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c1613tl c1613tr
noncomputable def c1613S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1613t⟩
theorem c1613tl_closed : every (GhostNGram.checkLocal c1613M c1613S 1) c1613tl.values = true := by
  decide +kernel
theorem c1613tr_closed : every (GhostNGram.checkLocal c1613M c1613S 1) c1613tr.values = true := by
  decide +kernel
theorem c1613t_closed : every (GhostNGram.checkLocal c1613M c1613S 1) c1613t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c1613tl c1613tr (by decide +kernel) c1613tl_closed c1613tr_closed
noncomputable def c1613 : VerifiedNonhalting4 := ⟨c1613M,
  GhostNGram.check_neverHalts c1613M c1613S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1613t_closed)⟩
noncomputable def c1614M : Machine 4 := unpackMachine4 20525375437
noncomputable def c1614t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfe30fccfdf3f43c2f0f00fc00c3c3030f00f1
noncomputable def c1614S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1614t⟩
theorem c1614t_closed : every (GhostNGram.checkLocal c1614M c1614S 1) c1614t.values = true := by
  decide +kernel
noncomputable def c1614 : VerifiedNonhalting4 := ⟨c1614M,
  GhostNGram.check_neverHalts c1614M c1614S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1614t_closed)⟩
noncomputable def c1615M : Machine 4 := unpackMachine4 20525383437
noncomputable def c1615tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf133f3cfcf0c7c3c00c3c3030f00fc
noncomputable def c1615tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0ffcfe30fc0fe33f7cfd0f08cfe
noncomputable def c1615t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c1615tl c1615tr
noncomputable def c1615S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1615t⟩
theorem c1615tl_closed : every (GhostNGram.checkLocal c1615M c1615S 1) c1615tl.values = true := by
  decide +kernel
theorem c1615tr_closed : every (GhostNGram.checkLocal c1615M c1615S 1) c1615tr.values = true := by
  decide +kernel
theorem c1615t_closed : every (GhostNGram.checkLocal c1615M c1615S 1) c1615t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c1615tl c1615tr (by decide +kernel) c1615tl_closed c1615tr_closed
noncomputable def c1615 : VerifiedNonhalting4 := ⟨c1615M,
  GhostNGram.check_neverHalts c1615M c1615S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1615t_closed)⟩
noncomputable def c1616M : Machine 4 := unpackMachine4 20525399437
noncomputable def c1616t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30ffc3f0f08cfdf3f40fef3f00fc33f0c3c00c3c30f0f00f1
noncomputable def c1616S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1616t⟩
theorem c1616t_closed : every (GhostNGram.checkLocal c1616M c1616S 1) c1616t.values = true := by
  decide +kernel
noncomputable def c1616 : VerifiedNonhalting4 := ⟨c1616M,
  GhostNGram.check_neverHalts c1616M c1616S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1616t_closed)⟩
noncomputable def c1617M : Machine 4 := unpackMachine4 20525415437
noncomputable def c1617t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x30fc3c203f8cfdfff00f1f3f43fc33f3cfcf0f0030f0c0c3c03f0ffc
noncomputable def c1617S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1617t⟩
theorem c1617t_closed : every (GhostNGram.checkLocal c1617M c1617S 1) c1617t.values = true := by
  decide +kernel
noncomputable def c1617 : VerifiedNonhalting4 := ⟨c1617M,
  GhostNGram.check_neverHalts c1617M c1617S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1617t_closed)⟩
noncomputable def c1618M : Machine 4 := unpackMachine4 20525423437
noncomputable def c1618tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffc03c7cfc0ff0ffcf0f00fc00c3c3030f0cfc
noncomputable def c1618tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcff3ffc0fe0ff8c3f3ff7ffd33f7cfd0ff43c2
noncomputable def c1618t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c1618tl c1618tr
noncomputable def c1618S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1618t⟩
theorem c1618tl_closed : every (GhostNGram.checkLocal c1618M c1618S 1) c1618tl.values = true := by
  decide +kernel
theorem c1618tr_closed : every (GhostNGram.checkLocal c1618M c1618S 1) c1618tr.values = true := by
  decide +kernel
theorem c1618t_closed : every (GhostNGram.checkLocal c1618M c1618S 1) c1618t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c1618tl c1618tr (by decide +kernel) c1618tl_closed c1618tr_closed
noncomputable def c1618 : VerifiedNonhalting4 := ⟨c1618M,
  GhostNGram.check_neverHalts c1618M c1618S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1618t_closed)⟩
noncomputable def c1619M : Machine 4 := unpackMachine4 20525431437
noncomputable def c1619tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfff3cfc0ff0ffcf0f00fc00c3c3030f0cfc
noncomputable def c1619tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3ffffe30fccff03f83fe33f7cfd0f08ffe
noncomputable def c1619t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c1619tl c1619tr
noncomputable def c1619S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1619t⟩
theorem c1619tl_closed : every (GhostNGram.checkLocal c1619M c1619S 1) c1619tl.values = true := by
  decide +kernel
theorem c1619tr_closed : every (GhostNGram.checkLocal c1619M c1619S 1) c1619tr.values = true := by
  decide +kernel
theorem c1619t_closed : every (GhostNGram.checkLocal c1619M c1619S 1) c1619t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c1619tl c1619tr (by decide +kernel) c1619tl_closed c1619tr_closed
noncomputable def c1619 : VerifiedNonhalting4 := ⟨c1619M,
  GhostNGram.check_neverHalts c1619M c1619S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1619t_closed)⟩
noncomputable def c1620M : Machine 4 := unpackMachine4 20525439437
noncomputable def c1620tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffcfff0cfcf3f03fc30f3c3c00c3c300fc00fc
noncomputable def c1620tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffcc3f33fc3ff0f080fe0fc4cfdf3f43fe
noncomputable def c1620t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c1620tl c1620tr
noncomputable def c1620S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1620t⟩
theorem c1620tl_closed : every (GhostNGram.checkLocal c1620M c1620S 1) c1620tl.values = true := by
  decide +kernel
theorem c1620tr_closed : every (GhostNGram.checkLocal c1620M c1620S 1) c1620tr.values = true := by
  decide +kernel
theorem c1620t_closed : every (GhostNGram.checkLocal c1620M c1620S 1) c1620t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c1620tl c1620tr (by decide +kernel) c1620tl_closed c1620tr_closed
noncomputable def c1620 : VerifiedNonhalting4 := ⟨c1620M,
  GhostNGram.check_neverHalts c1620M c1620S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1620t_closed)⟩
noncomputable def c1621M : Machine 4 := unpackMachine4 20525295457
noncomputable def c1621tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30f133c73fc30c40f103f30fc00c3030c0f03fc
noncomputable def c1621tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33fc3fecff8c3f3f080fe33343c2cf0b0fe
noncomputable def c1621t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c1621tl c1621tr
noncomputable def c1621S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1621t⟩
theorem c1621tl_closed : every (GhostNGram.checkLocal c1621M c1621S 1) c1621tl.values = true := by
  decide +kernel
theorem c1621tr_closed : every (GhostNGram.checkLocal c1621M c1621S 1) c1621tr.values = true := by
  decide +kernel
theorem c1621t_closed : every (GhostNGram.checkLocal c1621M c1621S 1) c1621t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c1621tl c1621tr (by decide +kernel) c1621tl_closed c1621tr_closed
noncomputable def c1621 : VerifiedNonhalting4 := ⟨c1621M,
  GhostNGram.check_neverHalts c1621M c1621S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1621t_closed)⟩
noncomputable def c1622M : Machine 4 := unpackMachine4 20525311457
noncomputable def c1622t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc3f8c3f3f083c2cf080fe000b0f130370fc00c00fc03c7002
noncomputable def c1622S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1622t⟩
theorem c1622t_closed : every (GhostNGram.checkLocal c1622M c1622S 1) c1622t.values = true := by
  decide +kernel
noncomputable def c1622 : VerifiedNonhalting4 := ⟨c1622M,
  GhostNGram.check_neverHalts c1622M c1622S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1622t_closed)⟩
noncomputable def c1623M : Machine 4 := unpackMachine4 20525335457
noncomputable def c1623t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3f30343c203f8c3100c003c03f00f1
noncomputable def c1623S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1623t⟩
theorem c1623t_closed : every (GhostNGram.checkLocal c1623M c1623S 1) c1623t.values = true := by
  decide +kernel
noncomputable def c1623 : VerifiedNonhalting4 := ⟨c1623M,
  GhostNGram.check_neverHalts c1623M c1623S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1623t_closed)⟩
noncomputable def c1624M : Machine 4 := unpackMachine4 20525359457
noncomputable def c1624tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccd0fc4c0d3c343fc00c00f003f00f1
noncomputable def c1624tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfff0cfcf3f33fc03f0f080fe0ff8c3f
noncomputable def c1624t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c1624tl c1624tr
noncomputable def c1624S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c1624t⟩
theorem c1624tl_closed : every (GhostNGram.checkLocal c1624M c1624S 1) c1624tl.values = true := by
  decide +kernel
theorem c1624tr_closed : every (GhostNGram.checkLocal c1624M c1624S 1) c1624tr.values = true := by
  decide +kernel
theorem c1624t_closed : every (GhostNGram.checkLocal c1624M c1624S 1) c1624t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c1624tl c1624tr (by decide +kernel) c1624tl_closed c1624tr_closed
noncomputable def c1624 : VerifiedNonhalting4 := ⟨c1624M,
  GhostNGram.check_neverHalts c1624M c1624S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1624t_closed)⟩
noncomputable def c1625M : Machine 4 := unpackMachine4 20525375457
noncomputable def c1625tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3df3f3c3103c40fc00c3c30f0f0cfc
noncomputable def c1625tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0ffcfe30fc0fe33f7cfd0f08cfe
noncomputable def c1625t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c1625tl c1625tr
noncomputable def c1625S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1625t⟩
theorem c1625tl_closed : every (GhostNGram.checkLocal c1625M c1625S 1) c1625tl.values = true := by
  decide +kernel
theorem c1625tr_closed : every (GhostNGram.checkLocal c1625M c1625S 1) c1625tr.values = true := by
  decide +kernel
theorem c1625t_closed : every (GhostNGram.checkLocal c1625M c1625S 1) c1625t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c1625tl c1625tr (by decide +kernel) c1625tl_closed c1625tr_closed
noncomputable def c1625 : VerifiedNonhalting4 := ⟨c1625M,
  GhostNGram.check_neverHalts c1625M c1625S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1625t_closed)⟩
noncomputable def c1626M : Machine 4 := unpackMachine4 20525383457
noncomputable def c1626t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30ffc3f33f83c203fbcfe30f7c3103c4cfc00c00fcf3f3c3d
noncomputable def c1626S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1626t⟩
theorem c1626t_closed : every (GhostNGram.checkLocal c1626M c1626S 1) c1626t.values = true := by
  decide +kernel
noncomputable def c1626 : VerifiedNonhalting4 := ⟨c1626M,
  GhostNGram.check_neverHalts c1626M c1626S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1626t_closed)⟩
noncomputable def c1627M : Machine 4 := unpackMachine4 20525391457
noncomputable def c1627t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x30fc0fec3f8fc20f0b3c2ff0b00230f400203c403003f30fcc3c7c02
noncomputable def c1627S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1627t⟩
theorem c1627t_closed : every (GhostNGram.checkLocal c1627M c1627S 1) c1627t.values = true := by
  decide +kernel
noncomputable def c1627 : VerifiedNonhalting4 := ⟨c1627M,
  GhostNGram.check_neverHalts c1627M c1627S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1627t_closed)⟩
noncomputable def c1628M : Machine 4 := unpackMachine4 20525415457
noncomputable def c1628t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc3f0f080fe03c403003f0c3d
noncomputable def c1628S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1628t⟩
theorem c1628t_closed : every (GhostNGram.checkLocal c1628M c1628S 1) c1628t.values = true := by
  decide +kernel
noncomputable def c1628 : VerifiedNonhalting4 := ⟨c1628M,
  GhostNGram.check_neverHalts c1628M c1628S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1628t_closed)⟩
noncomputable def c1629M : Machine 4 := unpackMachine4 20525423457
noncomputable def c1629t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ffcc3f33fc0fe3ff43c20ff8cfd30f40fd03c403003f03fc0fc43fd
noncomputable def c1629S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c1629t⟩
theorem c1629t_closed : every (GhostNGram.checkLocal c1629M c1629S 1) c1629t.values = true := by
  decide +kernel
noncomputable def c1629 : VerifiedNonhalting4 := ⟨c1629M,
  GhostNGram.check_neverHalts c1629M c1629S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1629t_closed)⟩
noncomputable def c1630M : Machine 4 := unpackMachine4 20525431457
noncomputable def c1630t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc3f0f080fe03c403003f0c3d
noncomputable def c1630S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1630t⟩
theorem c1630t_closed : every (GhostNGram.checkLocal c1630M c1630S 1) c1630t.values = true := by
  decide +kernel
noncomputable def c1630 : VerifiedNonhalting4 := ⟨c1630M,
  GhostNGram.check_neverHalts c1630M c1630S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1630t_closed)⟩
noncomputable def c1631M : Machine 4 := unpackMachine4 20525439457
noncomputable def c1631tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33f43f130f43fc00c03f003f00f1
noncomputable def c1631tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffccff0ffcc3f0f080fe0ff80ff
noncomputable def c1631t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c1631tl c1631tr
noncomputable def c1631S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c1631t⟩
theorem c1631tl_closed : every (GhostNGram.checkLocal c1631M c1631S 1) c1631tl.values = true := by
  decide +kernel
theorem c1631tr_closed : every (GhostNGram.checkLocal c1631M c1631S 1) c1631tr.values = true := by
  decide +kernel
theorem c1631t_closed : every (GhostNGram.checkLocal c1631M c1631S 1) c1631t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c1631tl c1631tr (by decide +kernel) c1631tl_closed c1631tr_closed
noncomputable def c1631 : VerifiedNonhalting4 := ⟨c1631M,
  GhostNGram.check_neverHalts c1631M c1631S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1631t_closed)⟩
noncomputable def c1632M : Machine 4 := unpackMachine4 20653287477
noncomputable def c1632tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c2c3c4cc2f30b03100c00fcc3f00f1
noncomputable def c1632tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3fc3f8c03f00cc3e3f0bfc2c0f80fe
noncomputable def c1632t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13250) c1632tl c1632tr
noncomputable def c1632S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1632t⟩
theorem c1632tl_closed : every (GhostNGram.checkLocal c1632M c1632S 1) c1632tl.values = true := by
  decide +kernel
theorem c1632tr_closed : every (GhostNGram.checkLocal c1632M c1632S 1) c1632tr.values = true := by
  decide +kernel
theorem c1632t_closed : every (GhostNGram.checkLocal c1632M c1632S 1) c1632t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13250) c1632tl c1632tr (by decide +kernel) c1632tl_closed c1632tr_closed
noncomputable def c1632 : VerifiedNonhalting4 := ⟨c1632M,
  GhostNGram.check_neverHalts c1632M c1632S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1632t_closed)⟩
noncomputable def c1633M : Machine 4 := unpackMachine4 20781287477
noncomputable def c1633t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x30ff003f00f0fe30f80fe000cfc20f0b3c203c403003f30fcc3c7fc2
noncomputable def c1633S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1633t⟩
theorem c1633t_closed : every (GhostNGram.checkLocal c1633M c1633S 1) c1633t.values = true := by
  decide +kernel
noncomputable def c1633 : VerifiedNonhalting4 := ⟨c1633M,
  GhostNGram.check_neverHalts c1633M c1633S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1633t_closed)⟩
noncomputable def c1634M : Machine 4 := unpackMachine4 21101287477
noncomputable def c1634t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fc0fef00c3c200c00fc03c4c3e
noncomputable def c1634S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1634t⟩
theorem c1634t_closed : every (GhostNGram.checkLocal c1634M c1634S 1) c1634t.values = true := by
  decide +kernel
noncomputable def c1634 : VerifiedNonhalting4 := ⟨c1634M,
  GhostNGram.check_neverHalts c1634M c1634S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1634t_closed)⟩
noncomputable def c1635M : Machine 4 := unpackMachine4 21293287477
noncomputable def c1635t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c3ff0ccc3f33fbc3e03fbcfe0f0bc3103c4cfc00c00fcf3f0c3e
noncomputable def c1635S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1635t⟩
theorem c1635t_closed : every (GhostNGram.checkLocal c1635M c1635S 1) c1635t.values = true := by
  decide +kernel
noncomputable def c1635 : VerifiedNonhalting4 := ⟨c1635M,
  GhostNGram.check_neverHalts c1635M c1635S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1635t_closed)⟩
noncomputable def c1636M : Machine 4 := unpackMachine4 21741287477
noncomputable def c1636tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c23ff3ffc03c7cfc00c00fc33f03fc
noncomputable def c1636tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cff30ffc3f33ffcfef0f80fe33fbc33
noncomputable def c1636t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c1636tl c1636tr
noncomputable def c1636S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1636t⟩
theorem c1636tl_closed : every (GhostNGram.checkLocal c1636M c1636S 1) c1636tl.values = true := by
  decide +kernel
theorem c1636tr_closed : every (GhostNGram.checkLocal c1636M c1636S 1) c1636tr.values = true := by
  decide +kernel
theorem c1636t_closed : every (GhostNGram.checkLocal c1636M c1636S 1) c1636t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c1636tl c1636tr (by decide +kernel) c1636tl_closed c1636tr_closed
noncomputable def c1636 : VerifiedNonhalting4 := ⟨c1636M,
  GhostNGram.check_neverHalts c1636M c1636S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1636t_closed)⟩
noncomputable def c1637M : Machine 4 := unpackMachine4 20525287497
noncomputable def c1637t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 6 0x3f8c3f03c403003f03c2
noncomputable def c1637S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1637t⟩
theorem c1637t_closed : every (GhostNGram.checkLocal c1637M c1637S 1) c1637t.values = true := by
  decide +kernel
noncomputable def c1637 : VerifiedNonhalting4 := ⟨c1637M,
  GhostNGram.check_neverHalts c1637M c1637S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1637t_closed)⟩
noncomputable def c1638M : Machine 4 := unpackMachine4 20525287537
noncomputable def c1638t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33fcfff03f83fe30fc0f10fc40fc00c03f00ff03c2
noncomputable def c1638S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c1638t⟩
theorem c1638t_closed : every (GhostNGram.checkLocal c1638M c1638S 1) c1638t.values = true := by
  decide +kernel
noncomputable def c1638 : VerifiedNonhalting4 := ⟨c1638M,
  GhostNGram.check_neverHalts c1638M c1638S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1638t_closed)⟩
noncomputable def c1639M : Machine 4 := unpackMachine4 20525287557
noncomputable def c1639t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcff3ffc0fe0ff8c3f03c43f100c00fc0ff03c2
noncomputable def c1639S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c1639t⟩
theorem c1639t_closed : every (GhostNGram.checkLocal c1639M c1639S 1) c1639t.values = true := by
  decide +kernel
noncomputable def c1639 : VerifiedNonhalting4 := ⟨c1639M,
  GhostNGram.check_neverHalts c1639M c1639S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1639t_closed)⟩
noncomputable def c1640M : Machine 4 := unpackMachine4 20525287577
noncomputable def c1640t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 6 0x3f8c3f03c403003f03c2
noncomputable def c1640S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1640t⟩
theorem c1640t_closed : every (GhostNGram.checkLocal c1640M c1640S 1) c1640t.values = true := by
  decide +kernel
noncomputable def c1640 : VerifiedNonhalting4 := ⟨c1640M,
  GhostNGram.check_neverHalts c1640M c1640S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1640t_closed)⟩
noncomputable def c1641M : Machine 4 := unpackMachine4 20589287597
noncomputable def c1641t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc3f03f83c303c403003f03c2
noncomputable def c1641S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1641t⟩
theorem c1641t_closed : every (GhostNGram.checkLocal c1641M c1641S 1) c1641t.values = true := by
  decide +kernel
noncomputable def c1641 : VerifiedNonhalting4 := ⟨c1641M,
  GhostNGram.check_neverHalts c1641M c1641S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1641t_closed)⟩
noncomputable def c1642M : Machine 4 := unpackMachine4 20717287597
noncomputable def c1642t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc3f03f83c303c403003f03c2
noncomputable def c1642S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1642t⟩
theorem c1642t_closed : every (GhostNGram.checkLocal c1642M c1642S 1) c1642t.values = true := by
  decide +kernel
noncomputable def c1642 : VerifiedNonhalting4 := ⟨c1642M,
  GhostNGram.check_neverHalts c1642M c1642S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1642t_closed)⟩
noncomputable def c1643M : Machine 4 := unpackMachine4 20781287597
noncomputable def c1643t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfff33fc3ff30fc3fe0f0c0ff0f080f10fc40fc00c03f00ff00fe
noncomputable def c1643S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c1643t⟩
theorem c1643t_closed : every (GhostNGram.checkLocal c1643M c1643S 1) c1643t.values = true := by
  decide +kernel
noncomputable def c1643 : VerifiedNonhalting4 := ⟨c1643M,
  GhostNGram.check_neverHalts c1643M c1643S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1643t_closed)⟩
noncomputable def c1644M : Machine 4 := unpackMachine4 21229287597
noncomputable def c1644t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ffccff0ffc3f303f83fe30fc3f13ff00f133f00300fc00fc0ff03c2
noncomputable def c1644S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c1644t⟩
theorem c1644t_closed : every (GhostNGram.checkLocal c1644M c1644S 1) c1644t.values = true := by
  decide +kernel
noncomputable def c1644 : VerifiedNonhalting4 := ⟨c1644M,
  GhostNGram.check_neverHalts c1644M c1644S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1644t_closed)⟩
noncomputable def c1645M : Machine 4 := unpackMachine4 21357287597
noncomputable def c1645tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f80f10fc43c233f03fc00c03f003f0ffc
noncomputable def c1645tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffcff0ffcfff30ffc3f0ff8ffe0fcccff
noncomputable def c1645t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c1645tl c1645tr
noncomputable def c1645S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1645t⟩
theorem c1645tl_closed : every (GhostNGram.checkLocal c1645M c1645S 1) c1645tl.values = true := by
  decide +kernel
theorem c1645tr_closed : every (GhostNGram.checkLocal c1645M c1645S 1) c1645tr.values = true := by
  decide +kernel
theorem c1645t_closed : every (GhostNGram.checkLocal c1645M c1645S 1) c1645t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c1645tl c1645tr (by decide +kernel) c1645tl_closed c1645tr_closed
noncomputable def c1645 : VerifiedNonhalting4 := ⟨c1645M,
  GhostNGram.check_neverHalts c1645M c1645S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1645t_closed)⟩
noncomputable def c1646M : Machine 4 := unpackMachine4 21421287597
noncomputable def c1646t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcff3ffc3fe0fccc3f03c43c200c00fc0ff00fe
noncomputable def c1646S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c1646t⟩
theorem c1646t_closed : every (GhostNGram.checkLocal c1646M c1646S 1) c1646t.values = true := by
  decide +kernel
noncomputable def c1646 : VerifiedNonhalting4 := ⟨c1646M,
  GhostNGram.check_neverHalts c1646M c1646S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1646t_closed)⟩
noncomputable def c1647M : Machine 4 := unpackMachine4 21613287597
noncomputable def c1647t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33fcfff0ff83f330fc3f10f083fc00c00fc03c40fe
noncomputable def c1647S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c1647t⟩
theorem c1647t_closed : every (GhostNGram.checkLocal c1647M c1647S 1) c1647t.values = true := by
  decide +kernel
noncomputable def c1647 : VerifiedNonhalting4 := ⟨c1647M,
  GhostNGram.check_neverHalts c1647M c1647S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1647t_closed)⟩
noncomputable def c1648M : Machine 4 := unpackMachine4 21805295237
noncomputable def c1648t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc3f0f080fe03c403000300cd
noncomputable def c1648S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1648t⟩
theorem c1648t_closed : every (GhostNGram.checkLocal c1648M c1648S 1) c1648t.values = true := by
  decide +kernel
noncomputable def c1648 : VerifiedNonhalting4 := ⟨c1648M,
  GhostNGram.check_neverHalts c1648M c1648S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1648t_closed)⟩
noncomputable def c1649M : Machine 4 := unpackMachine4 21805295277
noncomputable def c1649t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fc3c203f80cd00c000c03c4002
noncomputable def c1649S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1649t⟩
theorem c1649t_closed : every (GhostNGram.checkLocal c1649M c1649S 1) c1649t.values = true := by
  decide +kernel
noncomputable def c1649 : VerifiedNonhalting4 := ⟨c1649M,
  GhostNGram.check_neverHalts c1649M c1649S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1649t_closed)⟩
noncomputable def c1650M : Machine 4 := unpackMachine4 21805295337
noncomputable def c1650t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc3f0f080fe03c403000300cd
noncomputable def c1650S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1650t⟩
theorem c1650t_closed : every (GhostNGram.checkLocal c1650M c1650S 1) c1650t.values = true := by
  decide +kernel
noncomputable def c1650 : VerifiedNonhalting4 := ⟨c1650M,
  GhostNGram.check_neverHalts c1650M c1650S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1650t_closed)⟩
noncomputable def c1651M : Machine 4 := unpackMachine4 21805295377
noncomputable def c1651t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fc3c203f80cd00c000c03c4002
noncomputable def c1651S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1651t⟩
theorem c1651t_closed : every (GhostNGram.checkLocal c1651M c1651S 1) c1651t.values = true := by
  decide +kernel
noncomputable def c1651 : VerifiedNonhalting4 := ⟨c1651M,
  GhostNGram.check_neverHalts c1651M c1651S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1651t_closed)⟩
noncomputable def c1652M : Machine 4 := unpackMachine4 21805295437
noncomputable def c1652t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fc3c203f80f100c0c3000f00cd
noncomputable def c1652S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1652t⟩
theorem c1652t_closed : every (GhostNGram.checkLocal c1652M c1652S 1) c1652t.values = true := by
  decide +kernel
noncomputable def c1652 : VerifiedNonhalting4 := ⟨c1652M,
  GhostNGram.check_neverHalts c1652M c1652S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1652t_closed)⟩
noncomputable def c1653M : Machine 4 := unpackMachine4 21805295457
noncomputable def c1653t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fc3c203f80f100c003c30c40cd
noncomputable def c1653S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1653t⟩
theorem c1653t_closed : every (GhostNGram.checkLocal c1653M c1653S 1) c1653t.values = true := by
  decide +kernel
noncomputable def c1653 : VerifiedNonhalting4 := ⟨c1653M,
  GhostNGram.check_neverHalts c1653M c1653S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1653t_closed)⟩
noncomputable def c1654M : Machine 4 := unpackMachine4 21805295477
noncomputable def c1654t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc3f03fb0fecf08c020f08fc200080cdc3340f100c003cc3c7002
noncomputable def c1654S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1654t⟩
theorem c1654t_closed : every (GhostNGram.checkLocal c1654M c1654S 1) c1654t.values = true := by
  decide +kernel
noncomputable def c1654 : VerifiedNonhalting4 := ⟨c1654M,
  GhostNGram.check_neverHalts c1654M c1654S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1654t_closed)⟩
noncomputable def c1655M : Machine 4 := unpackMachine4 21805295537
noncomputable def c1655t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ffcc3f33fc0fe0f343c20ff83f10ff00f100f003003c03f003f00cd
noncomputable def c1655S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c1655t⟩
theorem c1655t_closed : every (GhostNGram.checkLocal c1655M c1655S 1) c1655t.values = true := by
  decide +kernel
noncomputable def c1655 : VerifiedNonhalting4 := ⟨c1655M,
  GhostNGram.check_neverHalts c1655M c1655S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1655t_closed)⟩
noncomputable def c1656M : Machine 4 := unpackMachine4 21805295557
noncomputable def c1656t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc3f0f080fe03c403000f00cd
noncomputable def c1656S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1656t⟩
theorem c1656t_closed : every (GhostNGram.checkLocal c1656M c1656S 1) c1656t.values = true := by
  decide +kernel
noncomputable def c1656 : VerifiedNonhalting4 := ⟨c1656M,
  GhostNGram.check_neverHalts c1656M c1656S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1656t_closed)⟩
noncomputable def c1657M : Machine 4 := unpackMachine4 21869303217
noncomputable def c1657t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x33fcc0330fc0fe0f0803e0ff83cd00340cd03c4030c0c003133c40c2
noncomputable def c1657S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1657t⟩
theorem c1657t_closed : every (GhostNGram.checkLocal c1657M c1657S 1) c1657t.values = true := by
  decide +kernel
noncomputable def c1657 : VerifiedNonhalting4 := ⟨c1657M,
  GhostNGram.check_neverHalts c1657M c1657S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1657t_closed)⟩
noncomputable def c1658M : Machine 4 := unpackMachine4 22509303217
noncomputable def c1658tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x333700d03370cd03c70f100c3c3000c400d
noncomputable def c1658tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3f03fb0fe30ccfc2c3083c2cf0803e
noncomputable def c1658t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c1658tl c1658tr
noncomputable def c1658S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1658t⟩
theorem c1658tl_closed : every (GhostNGram.checkLocal c1658M c1658S 1) c1658tl.values = true := by
  decide +kernel
theorem c1658tr_closed : every (GhostNGram.checkLocal c1658M c1658S 1) c1658tr.values = true := by
  decide +kernel
theorem c1658t_closed : every (GhostNGram.checkLocal c1658M c1658S 1) c1658t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c1658tl c1658tr (by decide +kernel) c1658tl_closed c1658tr_closed
noncomputable def c1658 : VerifiedNonhalting4 := ⟨c1658M,
  GhostNGram.check_neverHalts c1658M c1658S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1658t_closed)⟩
noncomputable def c1659M : Machine 4 := unpackMachine4 21869311217
noncomputable def c1659t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3f33fc3fe00f80fe300c0cd0f340f100c303033c43c2
noncomputable def c1659S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1659t⟩
theorem c1659t_closed : every (GhostNGram.checkLocal c1659M c1659S 1) c1659t.values = true := by
  decide +kernel
noncomputable def c1659 : VerifiedNonhalting4 := ⟨c1659M,
  GhostNGram.check_neverHalts c1659M c1659S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1659t_closed)⟩
noncomputable def c1660M : Machine 4 := unpackMachine4 22509311217
noncomputable def c1660t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x30ff0fe30cf03e3f0803e03f83c2c334ccdc3c4030f0c00f103373c2
noncomputable def c1660S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1660t⟩
theorem c1660t_closed : every (GhostNGram.checkLocal c1660M c1660S 1) c1660t.values = true := by
  decide +kernel
noncomputable def c1660 : VerifiedNonhalting4 := ⟨c1660M,
  GhostNGram.check_neverHalts c1660M c1660S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1660t_closed)⟩
noncomputable def c1661M : Machine 4 := unpackMachine4 21805319217
noncomputable def c1661t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc3f03f803f033403003c43c2
noncomputable def c1661S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1661t⟩
theorem c1661t_closed : every (GhostNGram.checkLocal c1661M c1661S 1) c1661t.values = true := by
  decide +kernel
noncomputable def c1661 : VerifiedNonhalting4 := ⟨c1661M,
  GhostNGram.check_neverHalts c1661M c1661S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1661t_closed)⟩
noncomputable def c1662M : Machine 4 := unpackMachine4 21805335217
noncomputable def c1662t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cfc0fe30fc0cd00c033003c43c2
noncomputable def c1662S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c1662t⟩
theorem c1662t_closed : every (GhostNGram.checkLocal c1662M c1662S 1) c1662t.values = true := by
  decide +kernel
noncomputable def c1662 : VerifiedNonhalting4 := ⟨c1662M,
  GhostNGram.check_neverHalts c1662M c1662S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1662t_closed)⟩
noncomputable def c1663M : Machine 4 := unpackMachine4 21869351217
noncomputable def c1663t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ffcc3f33fc3fe00f80fe300c0c20f3430233c4030c0c00f103343c2
noncomputable def c1663S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1663t⟩
theorem c1663t_closed : every (GhostNGram.checkLocal c1663M c1663S 1) c1663t.values = true := by
  decide +kernel
noncomputable def c1663 : VerifiedNonhalting4 := ⟨c1663M,
  GhostNGram.check_neverHalts c1663M c1663S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1663t_closed)⟩
noncomputable def c1664M : Machine 4 := unpackMachine4 21869359217
noncomputable def c1664t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33fcfff0c0c0fe0ff8c3f0f343f103343f000c00f003c43c2
noncomputable def c1664S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c1664t⟩
theorem c1664t_closed : every (GhostNGram.checkLocal c1664M c1664S 1) c1664t.values = true := by
  decide +kernel
noncomputable def c1664 : VerifiedNonhalting4 := ⟨c1664M,
  GhostNGram.check_neverHalts c1664M c1664S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1664t_closed)⟩
noncomputable def c1665M : Machine 4 := unpackMachine4 22189359217
noncomputable def c1665t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cfc30330fc3c200c00f103340fe
noncomputable def c1665S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c1665t⟩
theorem c1665t_closed : every (GhostNGram.checkLocal c1665M c1665S 1) c1665t.values = true := by
  decide +kernel
noncomputable def c1665 : VerifiedNonhalting4 := ⟨c1665M,
  GhostNGram.check_neverHalts c1665M c1665S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1665t_closed)⟩
noncomputable def c1666M : Machine 4 := unpackMachine4 22509359217
noncomputable def c1666t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcff3ffc33303f83fe30fc0cd0f34ff000c0cf003c43c2
noncomputable def c1666S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c1666t⟩
theorem c1666t_closed : every (GhostNGram.checkLocal c1666M c1666S 1) c1666t.values = true := by
  decide +kernel
noncomputable def c1666 : VerifiedNonhalting4 := ⟨c1666M,
  GhostNGram.check_neverHalts c1666M c1666S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1666t_closed)⟩
noncomputable def c1667M : Machine 4 := unpackMachine4 22829359217
noncomputable def c1667t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33fcfff30fc3fe0cccf3f0f080cd0f340f100c00f00fc40fe
noncomputable def c1667S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c1667t⟩
theorem c1667t_closed : every (GhostNGram.checkLocal c1667M c1667S 1) c1667t.values = true := by
  decide +kernel
noncomputable def c1667 : VerifiedNonhalting4 := ⟨c1667M,
  GhostNGram.check_neverHalts c1667M c1667S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1667t_closed)⟩
noncomputable def c1668M : Machine 4 := unpackMachine4 21805375237
noncomputable def c1668tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3f70f133c40fd3030ccc00c3030c0300f1
noncomputable def c1668tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33fc3fecff8c3f3f080fecff43c2cf0b0fe
noncomputable def c1668t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c1668tl c1668tr
noncomputable def c1668S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1668t⟩
theorem c1668tl_closed : every (GhostNGram.checkLocal c1668M c1668S 1) c1668tl.values = true := by
  decide +kernel
theorem c1668tr_closed : every (GhostNGram.checkLocal c1668M c1668S 1) c1668tr.values = true := by
  decide +kernel
theorem c1668t_closed : every (GhostNGram.checkLocal c1668M c1668S 1) c1668t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c1668tl c1668tr (by decide +kernel) c1668tl_closed c1668tr_closed
noncomputable def c1668 : VerifiedNonhalting4 := ⟨c1668M,
  GhostNGram.check_neverHalts c1668M c1668S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1668t_closed)⟩
noncomputable def c1669M : Machine 4 := unpackMachine4 21805375277
noncomputable def c1669t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc3f8c3f3f083c2cf080fe00080fdc3f40f100c0c0cc3c7002
noncomputable def c1669S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1669t⟩
theorem c1669t_closed : every (GhostNGram.checkLocal c1669M c1669S 1) c1669t.values = true := by
  decide +kernel
noncomputable def c1669 : VerifiedNonhalting4 := ⟨c1669M,
  GhostNGram.check_neverHalts c1669M c1669S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1669t_closed)⟩
noncomputable def c1670M : Machine 4 := unpackMachine4 21805375337
noncomputable def c1670t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fc3c203f80f100c000c30300fd
noncomputable def c1670S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1670t⟩
theorem c1670t_closed : every (GhostNGram.checkLocal c1670M c1670S 1) c1670t.values = true := by
  decide +kernel
noncomputable def c1670 : VerifiedNonhalting4 := ⟨c1670M,
  GhostNGram.check_neverHalts c1670M c1670S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1670t_closed)⟩
noncomputable def c1671M : Machine 4 := unpackMachine4 21805375357
noncomputable def c1671t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3f03f43c203f80f100c0c30303003d
noncomputable def c1671S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1671t⟩
theorem c1671t_closed : every (GhostNGram.checkLocal c1671M c1671S 1) c1671t.values = true := by
  decide +kernel
noncomputable def c1671 : VerifiedNonhalting4 := ⟨c1671M,
  GhostNGram.check_neverHalts c1671M c1671S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1671t_closed)⟩
noncomputable def c1672M : Machine 4 := unpackMachine4 21805375397
noncomputable def c1672t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fc0fe00fc0fd00c0c0c03c43c2
noncomputable def c1672S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1672t⟩
theorem c1672t_closed : every (GhostNGram.checkLocal c1672M c1672S 1) c1672t.values = true := by
  decide +kernel
noncomputable def c1672 : VerifiedNonhalting4 := ⟨c1672M,
  GhostNGram.check_neverHalts c1672M c1672S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1672t_closed)⟩
noncomputable def c1673M : Machine 4 := unpackMachine4 21805375437
noncomputable def c1673t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfe30fccfdf3f43c2f0f00f100c3c3030f00fd
noncomputable def c1673S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1673t⟩
theorem c1673t_closed : every (GhostNGram.checkLocal c1673M c1673S 1) c1673t.values = true := by
  decide +kernel
noncomputable def c1673 : VerifiedNonhalting4 := ⟨c1673M,
  GhostNGram.check_neverHalts c1673M c1673S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1673t_closed)⟩
noncomputable def c1674M : Machine 4 := unpackMachine4 21805375457
noncomputable def c1674t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30ffc3f33f83c203fbcfe33f40f103f7c3c00c0c3cf0c7cfd
noncomputable def c1674S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1674t⟩
theorem c1674t_closed : every (GhostNGram.checkLocal c1674M c1674S 1) c1674t.values = true := by
  decide +kernel
noncomputable def c1674 : VerifiedNonhalting4 := ⟨c1674M,
  GhostNGram.check_neverHalts c1674M c1674S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1674t_closed)⟩
noncomputable def c1675M : Machine 4 := unpackMachine4 21805375477
noncomputable def c1675t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x30fc0fec3f8fc20f0b3c2ff0b002c3f4002c3c403030f00f103f7c02
noncomputable def c1675S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1675t⟩
theorem c1675t_closed : every (GhostNGram.checkLocal c1675M c1675S 1) c1675t.values = true := by
  decide +kernel
noncomputable def c1675 : VerifiedNonhalting4 := ⟨c1675M,
  GhostNGram.check_neverHalts c1675M c1675S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1675t_closed)⟩
noncomputable def c1676M : Machine 4 := unpackMachine4 21805375537
noncomputable def c1676tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c43fc3ff00fc00c03f030f0cfc
noncomputable def c1676tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffcc3f33fc0fe03f43fd0f083fe
noncomputable def c1676t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c1676tl c1676tr
noncomputable def c1676S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c1676t⟩
theorem c1676tl_closed : every (GhostNGram.checkLocal c1676M c1676S 1) c1676tl.values = true := by
  decide +kernel
theorem c1676tr_closed : every (GhostNGram.checkLocal c1676M c1676S 1) c1676tr.values = true := by
  decide +kernel
theorem c1676t_closed : every (GhostNGram.checkLocal c1676M c1676S 1) c1676t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c1676tl c1676tr (by decide +kernel) c1676tl_closed c1676tr_closed
noncomputable def c1676 : VerifiedNonhalting4 := ⟨c1676M,
  GhostNGram.check_neverHalts c1676M c1676S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1676t_closed)⟩
noncomputable def c1677M : Machine 4 := unpackMachine4 21805375557
noncomputable def c1677t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc3f0f080fe03c403030f00fd
noncomputable def c1677S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1677t⟩
theorem c1677t_closed : every (GhostNGram.checkLocal c1677M c1677S 1) c1677t.values = true := by
  decide +kernel
noncomputable def c1677 : VerifiedNonhalting4 := ⟨c1677M,
  GhostNGram.check_neverHalts c1677M c1677S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1677t_closed)⟩
noncomputable def c1678M : Machine 4 := unpackMachine4 21805375577
noncomputable def c1678t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc3f0f080fe03c403030f00fd
noncomputable def c1678S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1678t⟩
theorem c1678t_closed : every (GhostNGram.checkLocal c1678M c1678S 1) c1678t.values = true := by
  decide +kernel
noncomputable def c1678 : VerifiedNonhalting4 := ⟨c1678M,
  GhostNGram.check_neverHalts c1678M c1678S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1678t_closed)⟩
noncomputable def c1679M : Machine 4 := unpackMachine4 21805375597
noncomputable def c1679t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ffccff0ffcc3f03f83fe03fc3fd0fc40fd3ff003030f0cfc03c43c2
noncomputable def c1679S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c1679t⟩
theorem c1679t_closed : every (GhostNGram.checkLocal c1679M c1679S 1) c1679t.values = true := by
  decide +kernel
noncomputable def c1679 : VerifiedNonhalting4 := ⟨c1679M,
  GhostNGram.check_neverHalts c1679M c1679S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1679t_closed)⟩
noncomputable def c1680M : Machine 4 := unpackMachine4 21805383217
noncomputable def c1680t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30ffc3f33f83c203fbcfe33f7c3d03f40f100c3c3130f7cfd
noncomputable def c1680S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1680t⟩
theorem c1680t_closed : every (GhostNGram.checkLocal c1680M c1680S 1) c1680t.values = true := by
  decide +kernel
noncomputable def c1680 : VerifiedNonhalting4 := ⟨c1680M,
  GhostNGram.check_neverHalts c1680M c1680S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1680t_closed)⟩
noncomputable def c1681M : Machine 4 := unpackMachine4 21869391217
noncomputable def c1681tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfff43c2f3f43fd3ff7cf103f40f100c303033c4cfd
noncomputable def c1681tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ffcfff00cc3ff0fc3fe3ff8cfef0f80fef3fbffe
noncomputable def c1681t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c1681tl c1681tr
noncomputable def c1681S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1681t⟩
theorem c1681tl_closed : every (GhostNGram.checkLocal c1681M c1681S 1) c1681tl.values = true := by
  decide +kernel
theorem c1681tr_closed : every (GhostNGram.checkLocal c1681M c1681S 1) c1681tr.values = true := by
  decide +kernel
theorem c1681t_closed : every (GhostNGram.checkLocal c1681M c1681S 1) c1681t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c1681tl c1681tr (by decide +kernel) c1681tl_closed c1681tr_closed
noncomputable def c1681 : VerifiedNonhalting4 := ⟨c1681M,
  GhostNGram.check_neverHalts c1681M c1681S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1681t_closed)⟩
noncomputable def c1682M : Machine 4 := unpackMachine4 22509391217
noncomputable def c1682t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0ccc3f30fbc3e03f8cfdf3f40f100c3c3003f43c2
noncomputable def c1682S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1682t⟩
theorem c1682t_closed : every (GhostNGram.checkLocal c1682M c1682S 1) c1682t.values = true := by
  decide +kernel
noncomputable def c1682 : VerifiedNonhalting4 := ⟨c1682M,
  GhostNGram.check_neverHalts c1682M c1682S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1682t_closed)⟩
noncomputable def c1683M : Machine 4 := unpackMachine4 21805399217
noncomputable def c1683t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 6 0x3f8c3f03f403003c43c2
noncomputable def c1683S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1683t⟩
theorem c1683t_closed : every (GhostNGram.checkLocal c1683M c1683S 1) c1683t.values = true := by
  decide +kernel
noncomputable def c1683 : VerifiedNonhalting4 := ⟨c1683M,
  GhostNGram.check_neverHalts c1683M c1683S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1683t_closed)⟩
noncomputable def c1684M : Machine 4 := unpackMachine4 21805415217
noncomputable def c1684t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33fcfff03f83fe30fc0fd0ff40f100c03f00fc43c2
noncomputable def c1684S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c1684t⟩
theorem c1684t_closed : every (GhostNGram.checkLocal c1684M c1684S 1) c1684t.values = true := by
  decide +kernel
noncomputable def c1684 : VerifiedNonhalting4 := ⟨c1684M,
  GhostNGram.check_neverHalts c1684M c1684S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1684t_closed)⟩
noncomputable def c1685M : Machine 4 := unpackMachine4 21805423217
noncomputable def c1685t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcff3ffc0fe0ff8c3f03f43fd00c00f10fc43c2
noncomputable def c1685S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c1685t⟩
theorem c1685t_closed : every (GhostNGram.checkLocal c1685M c1685S 1) c1685t.values = true := by
  decide +kernel
noncomputable def c1685 : VerifiedNonhalting4 := ⟨c1685M,
  GhostNGram.check_neverHalts c1685M c1685S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1685t_closed)⟩
noncomputable def c1686M : Machine 4 := unpackMachine4 21805431217
noncomputable def c1686t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 6 0x3f8c3f03f403003c43c2
noncomputable def c1686S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1686t⟩
theorem c1686t_closed : every (GhostNGram.checkLocal c1686M c1686S 1) c1686t.values = true := by
  decide +kernel
noncomputable def c1686 : VerifiedNonhalting4 := ⟨c1686M,
  GhostNGram.check_neverHalts c1686M c1686S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1686t_closed)⟩
noncomputable def c1687M : Machine 4 := unpackMachine4 22189439217
noncomputable def c1687t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcff3ffcc3f0ff83c33cfc3fd0f080f100c033003f40fe
noncomputable def c1687S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c1687t⟩
theorem c1687t_closed : every (GhostNGram.checkLocal c1687M c1687S 1) c1687t.values = true := by
  decide +kernel
noncomputable def c1687 : VerifiedNonhalting4 := ⟨c1687M,
  GhostNGram.check_neverHalts c1687M c1687S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1687t_closed)⟩
noncomputable def c1688M : Machine 4 := unpackMachine4 22829439217
noncomputable def c1688t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcff3ffc3f303f83fe30fc0fd0ff40f100c03f00fc43c2
noncomputable def c1688S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c1688t⟩
theorem c1688t_closed : every (GhostNGram.checkLocal c1688M c1688S 1) c1688t.values = true := by
  decide +kernel
noncomputable def c1688 : VerifiedNonhalting4 := ⟨c1688M,
  GhostNGram.check_neverHalts c1688M c1688S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1688t_closed)⟩
noncomputable def c1689M : Machine 4 := unpackMachine4 23085287217
noncomputable def c1689t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 5 0xfe30fc03003c43c2
noncomputable def c1689S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1689t⟩
theorem c1689t_closed : every (GhostNGram.checkLocal c1689M c1689S 1) c1689t.values = true := by
  decide +kernel
noncomputable def c1689 : VerifiedNonhalting4 := ⟨c1689M,
  GhostNGram.check_neverHalts c1689M c1689S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1689t_closed)⟩
noncomputable def c1690M : Machine 4 := unpackMachine4 24429287337
noncomputable def c1690t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fc3c330fcf3f03c43c200c033003300fe
noncomputable def c1690S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c1690t⟩
theorem c1690t_closed : every (GhostNGram.checkLocal c1690M c1690S 1) c1690t.values = true := by
  decide +kernel
noncomputable def c1690 : VerifiedNonhalting4 := ⟨c1690M,
  GhostNGram.check_neverHalts c1690M c1690S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1690t_closed)⟩
noncomputable def c1691M : Machine 4 := unpackMachine4 24429287537
noncomputable def c1691t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfff33fc3ff30fc3fe0f0c0ff0f080f10fc40fc00c03f00ff00fe
noncomputable def c1691S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c1691t⟩
theorem c1691t_closed : every (GhostNGram.checkLocal c1691M c1691S 1) c1691t.values = true := by
  decide +kernel
noncomputable def c1691 : VerifiedNonhalting4 := ⟨c1691M,
  GhostNGram.check_neverHalts c1691M c1691S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1691t_closed)⟩
noncomputable def c1692M : Machine 4 := unpackMachine4 24493335217
noncomputable def c1692t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fc3c330fcf3f03343c200c033003c40fe
noncomputable def c1692S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c1692t⟩
theorem c1692t_closed : every (GhostNGram.checkLocal c1692M c1692S 1) c1692t.values = true := by
  decide +kernel
noncomputable def c1692 : VerifiedNonhalting4 := ⟨c1692M,
  GhostNGram.check_neverHalts c1692M c1692S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1692t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part187
