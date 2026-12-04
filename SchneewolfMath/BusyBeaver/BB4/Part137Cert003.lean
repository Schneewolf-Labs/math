import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part137
noncomputable def c105M : Machine 4 := unpackMachine4 453411397
noncomputable def c105tlll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 9 0x74cc2a144a441d3303451291074cc45144a441d3321451291074cc0000ca440000000000c0074cc0000030000000a799587074cc00344a44
noncomputable def c105tllr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 8 0x769145145c001da0d14517000069145145c0001a003451701d33112a1291074cc84a84a4400768000345c0001a0d145170
noncomputable def c105tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 128419734506052) c105tlll c105tllr
noncomputable def c105tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 9 0x233d48512a1788cf5000ca85e233d40d12a1788cf51144a85e138da44a851700076a145145c074da2a1451704e36832a145c138da84a85170
noncomputable def c105tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 8 0x4e33d12a17144000784a7994d4e33c32a1714400070ca7994d00000000310040000656204010074c000370c4000744a7994d
noncomputable def c105tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 619936285368696) c105tlrl c105tlrr
noncomputable def c105tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 113901850992) c105tll c105tlr
noncomputable def c105trll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 9 0x451707021d38ca85171a40000003107020000162041c08000745145c690001c00d171a400000d145c6900001145171a401d385145c69
noncomputable def c105trlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 8 0x74c3451311874e32a171a3e0074c00d13118000045171a1e0001c00034c4800076562131200000345c687801d37995a322
noncomputable def c105trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 2005749730318) c105trll c105trlr
noncomputable def c105trrl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 9 0x70d1453724e33c329e519938cf44a794664e33e129e5198000745171a4e0074e1451311801d32a144c460001c00dc693874e329e64f5a
noncomputable def c105trrr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 8 0x74ca84a78cc01d345129e330074e144a78cc01d300329e330001e14514dc801d385171a8e00001e656200c01d30d129e33
noncomputable def c105trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 31223731058) c105trrl c105trrr
noncomputable def c105tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 2006908685382) c105trl c105trr
noncomputable def c105t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 343938911722577) c105tl c105tr
noncomputable def c105S : GhostNGram.Certificate 4 := ⟨(unpackWindows 21 3 6 0x212a144a8432a184a79129e0ca78a79979958a8518514514510d14400d12a12a144a45128344a0032995880000c0000), (unpackWindows 5 3 6 0x74e30074d38cf0001c0000), c105t⟩
theorem c105tlll_closed : every (GhostNGram.checkLocal c105M c105S 2) c105tlll.values = true := by
  decide +kernel
theorem c105tllr_closed : every (GhostNGram.checkLocal c105M c105S 2) c105tllr.values = true := by
  decide +kernel
theorem c105tll_closed : every (GhostNGram.checkLocal c105M c105S 2) c105tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 128419734506052) c105tlll c105tllr (by decide +kernel) c105tlll_closed c105tllr_closed
theorem c105tlrl_closed : every (GhostNGram.checkLocal c105M c105S 2) c105tlrl.values = true := by
  decide +kernel
theorem c105tlrr_closed : every (GhostNGram.checkLocal c105M c105S 2) c105tlrr.values = true := by
  decide +kernel
theorem c105tlr_closed : every (GhostNGram.checkLocal c105M c105S 2) c105tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 619936285368696) c105tlrl c105tlrr (by decide +kernel) c105tlrl_closed c105tlrr_closed
theorem c105tl_closed : every (GhostNGram.checkLocal c105M c105S 2) c105tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 113901850992) c105tll c105tlr (by decide +kernel) c105tll_closed c105tlr_closed
theorem c105trll_closed : every (GhostNGram.checkLocal c105M c105S 2) c105trll.values = true := by
  decide +kernel
theorem c105trlr_closed : every (GhostNGram.checkLocal c105M c105S 2) c105trlr.values = true := by
  decide +kernel
theorem c105trl_closed : every (GhostNGram.checkLocal c105M c105S 2) c105trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 2005749730318) c105trll c105trlr (by decide +kernel) c105trll_closed c105trlr_closed
theorem c105trrl_closed : every (GhostNGram.checkLocal c105M c105S 2) c105trrl.values = true := by
  decide +kernel
theorem c105trrr_closed : every (GhostNGram.checkLocal c105M c105S 2) c105trrr.values = true := by
  decide +kernel
theorem c105trr_closed : every (GhostNGram.checkLocal c105M c105S 2) c105trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 31223731058) c105trrl c105trrr (by decide +kernel) c105trrl_closed c105trrr_closed
theorem c105tr_closed : every (GhostNGram.checkLocal c105M c105S 2) c105tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 2006908685382) c105trl c105trr (by decide +kernel) c105trl_closed c105trr_closed
theorem c105t_closed : every (GhostNGram.checkLocal c105M c105S 2) c105t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 343938911722577) c105tl c105tr (by decide +kernel) c105tl_closed c105tr_closed
noncomputable def c105 : VerifiedNonhalting4 := ⟨c105M,
  GhostNGram.check_neverHalts c105M c105S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c105t_closed)⟩
noncomputable def c106M : Machine 4 := unpackMachine4 8261283397
noncomputable def c106tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300c0fc33f000300f000c3030ccc30f0
noncomputable def c106tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf04cc1f3073ccf03330cc3300c1
noncomputable def c106tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3084) c106tll c106tlr
noncomputable def c106trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cce0c38f0efc38ff2ff0433233cbc0e
noncomputable def c106trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03c00f303cf03000cc03f00ff03
noncomputable def c106tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16334) c106trl c106trr
noncomputable def c106t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c106tl c106tr
noncomputable def c106S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c106t⟩
theorem c106tll_closed : every (GhostNGram.checkLocal c106M c106S 1) c106tll.values = true := by
  decide +kernel
theorem c106tlr_closed : every (GhostNGram.checkLocal c106M c106S 1) c106tlr.values = true := by
  decide +kernel
theorem c106tl_closed : every (GhostNGram.checkLocal c106M c106S 1) c106tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3084) c106tll c106tlr (by decide +kernel) c106tll_closed c106tlr_closed
theorem c106trl_closed : every (GhostNGram.checkLocal c106M c106S 1) c106trl.values = true := by
  decide +kernel
theorem c106trr_closed : every (GhostNGram.checkLocal c106M c106S 1) c106trr.values = true := by
  decide +kernel
theorem c106tr_closed : every (GhostNGram.checkLocal c106M c106S 1) c106tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16334) c106trl c106trr (by decide +kernel) c106trl_closed c106trr_closed
theorem c106t_closed : every (GhostNGram.checkLocal c106M c106S 1) c106t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c106tl c106tr (by decide +kernel) c106tl_closed c106tr_closed
noncomputable def c106 : VerifiedNonhalting4 := ⟨c106M,
  GhostNGram.check_neverHalts c106M c106S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c106t_closed)⟩
noncomputable def c107M : Machine 4 := unpackMachine4 21061283397
noncomputable def c107tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3333f0c03330c03c30f000c3030ccc03f0
noncomputable def c107tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fc1f3043c13f040c13333ccccf30cc1
noncomputable def c107tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12492) c107tll c107tlr
noncomputable def c107trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x300fcceff380030c38f0e33c8ff2f03bf0e
noncomputable def c107trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3ff0fc33f3cfc03f0c0cf03fc0cc3f
noncomputable def c107tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15363) c107trl c107trr
noncomputable def c107t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c107tl c107tr
noncomputable def c107S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c107t⟩
theorem c107tll_closed : every (GhostNGram.checkLocal c107M c107S 1) c107tll.values = true := by
  decide +kernel
theorem c107tlr_closed : every (GhostNGram.checkLocal c107M c107S 1) c107tlr.values = true := by
  decide +kernel
theorem c107tl_closed : every (GhostNGram.checkLocal c107M c107S 1) c107tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12492) c107tll c107tlr (by decide +kernel) c107tll_closed c107tlr_closed
theorem c107trl_closed : every (GhostNGram.checkLocal c107M c107S 1) c107trl.values = true := by
  decide +kernel
theorem c107trr_closed : every (GhostNGram.checkLocal c107M c107S 1) c107trr.values = true := by
  decide +kernel
theorem c107tr_closed : every (GhostNGram.checkLocal c107M c107S 1) c107tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15363) c107trl c107trr (by decide +kernel) c107trl_closed c107trr_closed
theorem c107t_closed : every (GhostNGram.checkLocal c107M c107S 1) c107t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c107tl c107tr (by decide +kernel) c107tl_closed c107tr_closed
noncomputable def c107 : VerifiedNonhalting4 := ⟨c107M,
  GhostNGram.check_neverHalts c107M c107S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c107t_closed)⟩
noncomputable def c108M : Machine 4 := unpackMachine4 3461283397
noncomputable def c108tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x26738000382dcce0000e080000e31b5101e6000eca40038071b5139ce0000e0800a00718d8cbd80000804f35000344400000000600f35000018001e8000e3600000003201
noncomputable def c108tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0xf3c80037a301e601a32ac0038e319da01e601c55180038076a4e9e5e000183c0038003992000038da878079800050e00000190e080004636382cbf6000264a7978004db2
noncomputable def c108t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2180098556802) c108tl c108tr
noncomputable def c108S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x1c6201c40018000), (unpackWindows 10 3 5 0x32fd9e797ee603ce797ee6799ce739c0038000), c108t⟩
theorem c108tl_closed : every (GhostNGram.checkLocal c108M c108S 2) c108tl.values = true := by
  decide +kernel
theorem c108tr_closed : every (GhostNGram.checkLocal c108M c108S 2) c108tr.values = true := by
  decide +kernel
theorem c108t_closed : every (GhostNGram.checkLocal c108M c108S 2) c108t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2180098556802) c108tl c108tr (by decide +kernel) c108tl_closed c108tr_closed
noncomputable def c108 : VerifiedNonhalting4 := ⟨c108M,
  GhostNGram.check_neverHalts c108M c108S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c108t_closed)⟩
noncomputable def c109M : Machine 4 := unpackMachine4 8581283397
noncomputable def c109tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0cf0333f0003300c03c30f000c3030ccc03f0
noncomputable def c109tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff07cc10f04fc1cf300c13c33f0cc330cc1
noncomputable def c109tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13068) c109tll c109tlr
noncomputable def c109trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30cfcceff380330c38f0e33c8ff2f03bf0e
noncomputable def c109trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3fc0ffc3fccfffcc00f3ccff33f3ccc0f
noncomputable def c109tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15411) c109trl c109trr
noncomputable def c109t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c109tl c109tr
noncomputable def c109S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c109t⟩
theorem c109tll_closed : every (GhostNGram.checkLocal c109M c109S 1) c109tll.values = true := by
  decide +kernel
theorem c109tlr_closed : every (GhostNGram.checkLocal c109M c109S 1) c109tlr.values = true := by
  decide +kernel
theorem c109tl_closed : every (GhostNGram.checkLocal c109M c109S 1) c109tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13068) c109tll c109tlr (by decide +kernel) c109tll_closed c109tlr_closed
theorem c109trl_closed : every (GhostNGram.checkLocal c109M c109S 1) c109trl.values = true := by
  decide +kernel
theorem c109trr_closed : every (GhostNGram.checkLocal c109M c109S 1) c109trr.values = true := by
  decide +kernel
theorem c109tr_closed : every (GhostNGram.checkLocal c109M c109S 1) c109tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15411) c109trl c109trr (by decide +kernel) c109trl_closed c109trr_closed
theorem c109t_closed : every (GhostNGram.checkLocal c109M c109S 1) c109t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c109tl c109tr (by decide +kernel) c109tl_closed c109tr_closed
noncomputable def c109 : VerifiedNonhalting4 := ⟨c109M,
  GhostNGram.check_neverHalts c109M c109S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c109t_closed)⟩
noncomputable def c110M : Machine 4 := unpackMachine4 21381283397
noncomputable def c110tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccc3333f0c03330c03c30f000c3030ccc03f0
noncomputable def c110tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fc10ccbcc10f04fc1ff300c1f3333cc3f30cc1
noncomputable def c110tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3276) c110tll c110tlr
noncomputable def c110trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3333ccffce30cfc333c3bf0e3fcbc0e0c3bcce
noncomputable def c110trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffcf3ffcffcffffcfc3f33cfcf33fcc33f
noncomputable def c110tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16179) c110trl c110trr
noncomputable def c110t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c110tl c110tr
noncomputable def c110S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c110t⟩
theorem c110tll_closed : every (GhostNGram.checkLocal c110M c110S 1) c110tll.values = true := by
  decide +kernel
theorem c110tlr_closed : every (GhostNGram.checkLocal c110M c110S 1) c110tlr.values = true := by
  decide +kernel
theorem c110tl_closed : every (GhostNGram.checkLocal c110M c110S 1) c110tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3276) c110tll c110tlr (by decide +kernel) c110tll_closed c110tlr_closed
theorem c110trl_closed : every (GhostNGram.checkLocal c110M c110S 1) c110trl.values = true := by
  decide +kernel
theorem c110trr_closed : every (GhostNGram.checkLocal c110M c110S 1) c110trr.values = true := by
  decide +kernel
theorem c110tr_closed : every (GhostNGram.checkLocal c110M c110S 1) c110tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16179) c110trl c110trr (by decide +kernel) c110trl_closed c110trr_closed
theorem c110t_closed : every (GhostNGram.checkLocal c110M c110S 1) c110t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c110tl c110tr (by decide +kernel) c110tl_closed c110tr_closed
noncomputable def c110 : VerifiedNonhalting4 := ⟨c110M,
  GhostNGram.check_neverHalts c110M c110S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c110t_closed)⟩
noncomputable def c111M : Machine 4 := unpackMachine4 2309283397
noncomputable def c111tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x330c0fc33f0c0300f000c3030ccc30f0
noncomputable def c111tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf04cc1f3073ccc330cccf3300c1
noncomputable def c111tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 204) c111tll c111tlr
noncomputable def c111trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cce0c38f0efc38ff2ff0433233cbc0e
noncomputable def c111trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc3c30f3c3cf3330cfc330ccff33
noncomputable def c111tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16334) c111trl c111trr
noncomputable def c111t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c111tl c111tr
noncomputable def c111S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c111t⟩
theorem c111tll_closed : every (GhostNGram.checkLocal c111M c111S 1) c111tll.values = true := by
  decide +kernel
theorem c111tlr_closed : every (GhostNGram.checkLocal c111M c111S 1) c111tlr.values = true := by
  decide +kernel
theorem c111tl_closed : every (GhostNGram.checkLocal c111M c111S 1) c111tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 204) c111tll c111tlr (by decide +kernel) c111tll_closed c111tlr_closed
theorem c111trl_closed : every (GhostNGram.checkLocal c111M c111S 1) c111trl.values = true := by
  decide +kernel
theorem c111trr_closed : every (GhostNGram.checkLocal c111M c111S 1) c111trr.values = true := by
  decide +kernel
theorem c111tr_closed : every (GhostNGram.checkLocal c111M c111S 1) c111tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16334) c111trl c111trr (by decide +kernel) c111trl_closed c111trr_closed
theorem c111t_closed : every (GhostNGram.checkLocal c111M c111S 1) c111t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c111tl c111tr (by decide +kernel) c111tl_closed c111tr_closed
noncomputable def c111 : VerifiedNonhalting4 := ⟨c111M,
  GhostNGram.check_neverHalts c111M c111S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c111t_closed)⟩
noncomputable def c112M : Machine 4 := unpackMachine4 3589283397
noncomputable def c112tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3333f0c03330c03c30f000c3030ccc03f0
noncomputable def c112tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f07cc10f073c103070c13333ccccf30cc1
noncomputable def c112tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12492) c112tll c112tlr
noncomputable def c112trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c3bff2f03830e33cbcf20cc8f32fcc8ff2
noncomputable def c112trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc3ff330c3cf0ff0cc333f33bfce30ccf33
noncomputable def c112tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16142) c112trl c112trr
noncomputable def c112t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16321) c112tl c112tr
noncomputable def c112S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c112t⟩
theorem c112tll_closed : every (GhostNGram.checkLocal c112M c112S 1) c112tll.values = true := by
  decide +kernel
theorem c112tlr_closed : every (GhostNGram.checkLocal c112M c112S 1) c112tlr.values = true := by
  decide +kernel
theorem c112tl_closed : every (GhostNGram.checkLocal c112M c112S 1) c112tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12492) c112tll c112tlr (by decide +kernel) c112tll_closed c112tlr_closed
theorem c112trl_closed : every (GhostNGram.checkLocal c112M c112S 1) c112trl.values = true := by
  decide +kernel
theorem c112trr_closed : every (GhostNGram.checkLocal c112M c112S 1) c112trr.values = true := by
  decide +kernel
theorem c112tr_closed : every (GhostNGram.checkLocal c112M c112S 1) c112tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16142) c112trl c112trr (by decide +kernel) c112trl_closed c112trr_closed
theorem c112t_closed : every (GhostNGram.checkLocal c112M c112S 1) c112t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16321) c112tl c112tr (by decide +kernel) c112tl_closed c112tr_closed
noncomputable def c112 : VerifiedNonhalting4 := ⟨c112M,
  GhostNGram.check_neverHalts c112M c112S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c112t_closed)⟩
noncomputable def c113M : Machine 4 := unpackMachine4 4869283397
noncomputable def c113tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33cc0c330f0cc0cc30000c0c030f00c3cc30
noncomputable def c113tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30fc3ccf000fc00cf0003c0c0f0f03c0ccf0
noncomputable def c113tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 249648) c113tlll c113tllr
noncomputable def c113tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3c30400c10c307c3ccf33303cccf3f33c0ccf0c33cf0cf00300ff033fc3cff0f303030cc
noncomputable def c113tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246768) c113tll c113tlr
noncomputable def c113trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcc83fc13ff04f3c13f30403c10cf040fc1
noncomputable def c113trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c0383ff20c0383cf2003c830f2033c833f2
noncomputable def c113trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3890) c113trll c113trlr
noncomputable def c113trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xc3cf3333fcccf0333cf38ffce3f0ccf0ce0fc38ff0e3cc38fc0e00c38330e03c38fcce
noncomputable def c113tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15374) c113trl c113trr
noncomputable def c113t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15553) c113tl c113tr
noncomputable def c113S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c113t⟩
theorem c113tlll_closed : every (GhostNGram.checkLocal c113M c113S 2) c113tlll.values = true := by
  decide +kernel
theorem c113tllr_closed : every (GhostNGram.checkLocal c113M c113S 2) c113tllr.values = true := by
  decide +kernel
theorem c113tll_closed : every (GhostNGram.checkLocal c113M c113S 2) c113tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 249648) c113tlll c113tllr (by decide +kernel) c113tlll_closed c113tllr_closed
theorem c113tlr_closed : every (GhostNGram.checkLocal c113M c113S 2) c113tlr.values = true := by
  decide +kernel
theorem c113tl_closed : every (GhostNGram.checkLocal c113M c113S 2) c113tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246768) c113tll c113tlr (by decide +kernel) c113tll_closed c113tlr_closed
theorem c113trll_closed : every (GhostNGram.checkLocal c113M c113S 2) c113trll.values = true := by
  decide +kernel
theorem c113trlr_closed : every (GhostNGram.checkLocal c113M c113S 2) c113trlr.values = true := by
  decide +kernel
theorem c113trl_closed : every (GhostNGram.checkLocal c113M c113S 2) c113trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3890) c113trll c113trlr (by decide +kernel) c113trll_closed c113trlr_closed
theorem c113trr_closed : every (GhostNGram.checkLocal c113M c113S 2) c113trr.values = true := by
  decide +kernel
theorem c113tr_closed : every (GhostNGram.checkLocal c113M c113S 2) c113tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15374) c113trl c113trr (by decide +kernel) c113trl_closed c113trr_closed
theorem c113t_closed : every (GhostNGram.checkLocal c113M c113S 2) c113t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15553) c113tl c113tr (by decide +kernel) c113tl_closed c113tr_closed
noncomputable def c113 : VerifiedNonhalting4 := ⟨c113M,
  GhostNGram.check_neverHalts c113M c113S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c113t_closed)⟩
noncomputable def c114M : Machine 4 := unpackMachine4 6149283397
noncomputable def c114tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3fc0cff030fc3ccf000fc3c3f0f03c3cf30303c3cc30000c3c030f0cc0ccf0
noncomputable def c114tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf0c13f307cfcc0f333c3cc00307c0cc0c333c30cf0033cc0cf3c33cccc
noncomputable def c114tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 249840) c114tll c114tlr
noncomputable def c114trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcc38f30e3c03833f20ffc8fc0e0c3c8033203cc83fc13cf040fc13ff043cf2
noncomputable def c114trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xcf300c3cff333f0ccf333003ccf3ce3ff38f0ce0fc38ff0e3f338f033
noncomputable def c114tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3854) c114trl c114trr
noncomputable def c114t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13249) c114tl c114tr
noncomputable def c114S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c114t⟩
theorem c114tll_closed : every (GhostNGram.checkLocal c114M c114S 2) c114tll.values = true := by
  decide +kernel
theorem c114tlr_closed : every (GhostNGram.checkLocal c114M c114S 2) c114tlr.values = true := by
  decide +kernel
theorem c114tl_closed : every (GhostNGram.checkLocal c114M c114S 2) c114tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 249840) c114tll c114tlr (by decide +kernel) c114tll_closed c114tlr_closed
theorem c114trl_closed : every (GhostNGram.checkLocal c114M c114S 2) c114trl.values = true := by
  decide +kernel
theorem c114trr_closed : every (GhostNGram.checkLocal c114M c114S 2) c114trr.values = true := by
  decide +kernel
theorem c114tr_closed : every (GhostNGram.checkLocal c114M c114S 2) c114tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3854) c114trl c114trr (by decide +kernel) c114trl_closed c114trr_closed
theorem c114t_closed : every (GhostNGram.checkLocal c114M c114S 2) c114t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13249) c114tl c114tr (by decide +kernel) c114tl_closed c114tr_closed
noncomputable def c114 : VerifiedNonhalting4 := ⟨c114M,
  GhostNGram.check_neverHalts c114M c114S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c114t_closed)⟩
noncomputable def c115M : Machine 4 := unpackMachine4 8709283397
noncomputable def c115tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0cf0333f0003300c03c30f000c3030ccc03f0
noncomputable def c115tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f04cc1f3043c1f3333cc03330cc33300c1
noncomputable def c115tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13068) c115tll c115tlr
noncomputable def c115trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcff0ef33bfcef03830e0cc8cf23fc8f0e
noncomputable def c115trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc3fc0f0c3cf0ffccc00ff0cc3333cccc0f
noncomputable def c115tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3123) c115trl c115trr
noncomputable def c115t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16321) c115tl c115tr
noncomputable def c115S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c115t⟩
theorem c115tll_closed : every (GhostNGram.checkLocal c115M c115S 1) c115tll.values = true := by
  decide +kernel
theorem c115tlr_closed : every (GhostNGram.checkLocal c115M c115S 1) c115tlr.values = true := by
  decide +kernel
theorem c115tl_closed : every (GhostNGram.checkLocal c115M c115S 1) c115tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13068) c115tll c115tlr (by decide +kernel) c115tll_closed c115tlr_closed
theorem c115trl_closed : every (GhostNGram.checkLocal c115M c115S 1) c115trl.values = true := by
  decide +kernel
theorem c115trr_closed : every (GhostNGram.checkLocal c115M c115S 1) c115trr.values = true := by
  decide +kernel
theorem c115tr_closed : every (GhostNGram.checkLocal c115M c115S 1) c115tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3123) c115trl c115trr (by decide +kernel) c115trl_closed c115trr_closed
theorem c115t_closed : every (GhostNGram.checkLocal c115M c115S 1) c115t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16321) c115tl c115tr (by decide +kernel) c115tl_closed c115tr_closed
noncomputable def c115 : VerifiedNonhalting4 := ⟨c115M,
  GhostNGram.check_neverHalts c115M c115S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c115t_closed)⟩
noncomputable def c116M : Machine 4 := unpackMachine4 9989283397
noncomputable def c116tlll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 14 0x84f78d351348213de44d44d2084f7800d1348213de35134d2084f79144d348213de0cd44d2084f79134d348213de0cd34d2084f78d34d348213de0000cd200000000000c0074ca0000030084f7800cd348213de0d134d20
noncomputable def c116tllr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 13 0x74ca0cd448441d328d351211074ca451348441d328344d211074ca351348441d32800d1211074ca0cd348441d328d34d211074ca0000c84484f78d451348213de45144d201d32800cd211074ca44d34844
noncomputable def c116tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 584794376523040) c116tlll c116tllr
noncomputable def c116tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 14 0x4e158d44d45a13856451351684e159134d45a138560cd351684e158d34d45a138560d13516800758000345a000073487544c0001d121d513074ca451448441d3283451211074ca351448440001c321d5131385600335168
noncomputable def c116tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 13 0x1d30000da290001c00d1696400000000c40100059145145a001d64514516800001d518100401d60d14516800058d45145a074d644d451681d358335145a074d634d4516800058345145a001d635145168
noncomputable def c116tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 94492709224) c116tlrl c116tlrr
noncomputable def c116tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 128412086978628) c116tll c116tlr
noncomputable def c116trll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 14 0x4e13d144d69e40000003107024e13c344d69e5384f34d35a794e13d134d69e5384f35135a794e13c00cd69e4000045145a590001d1451696400000d145a591d384d351696474e144d45a590074cd4516965384f0cd35a79
noncomputable def c116trlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 13 0x1d334d44a460074d1351291801d300344a461d384d35a58f874e144d6963e0074c3351291800000d16961e00001145a587800070000d31200001145a1c0801d300000a0e0001dd5184c4874e10cd6963e
noncomputable def c116trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 1367410434) c116trll c116trlr
noncomputable def c116trrl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 13 0x1384f00321e764e13c334879d800073514536a0074c8754858800070d14536a0001d14514da874e10c874f521d384d21d3d4800070036964e0074cd451291801d345144a460001d145a593874e144874f52
noncomputable def c116trrr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 13 0x1d335121d2b0074d144874ac01d344d21d2b0074c334874ac01d334d21d2b0074c344874ac01d335169686000008754607d384f35121e764e13d134879d9384f0d121e764e13d144879d801d300321d2b
noncomputable def c116trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 343387816468086) c116trrl c116trrr
noncomputable def c116tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 2005969160774) c116trl c116trr
noncomputable def c116t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 128509931706969) c116tl c116tr
noncomputable def c116S : GhostNGram.Certificate 4 := ⟨(unpackWindows 28 3 6 0x44874d21d0c875d51821d51145135144345144d44d3510cd4400d145134d44d0d135134d34d34334d00335144835120344844d20d3480cd2000c80000c0000), (unpackWindows 5 3 6 0x74e10074d384f0001c0000), c116t⟩
theorem c116tlll_closed : every (GhostNGram.checkLocal c116M c116S 2) c116tlll.values = true := by
  decide +kernel
theorem c116tllr_closed : every (GhostNGram.checkLocal c116M c116S 2) c116tllr.values = true := by
  decide +kernel
theorem c116tll_closed : every (GhostNGram.checkLocal c116M c116S 2) c116tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 584794376523040) c116tlll c116tllr (by decide +kernel) c116tlll_closed c116tllr_closed
theorem c116tlrl_closed : every (GhostNGram.checkLocal c116M c116S 2) c116tlrl.values = true := by
  decide +kernel
theorem c116tlrr_closed : every (GhostNGram.checkLocal c116M c116S 2) c116tlrr.values = true := by
  decide +kernel
theorem c116tlr_closed : every (GhostNGram.checkLocal c116M c116S 2) c116tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 94492709224) c116tlrl c116tlrr (by decide +kernel) c116tlrl_closed c116tlrr_closed
theorem c116tl_closed : every (GhostNGram.checkLocal c116M c116S 2) c116tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 128412086978628) c116tll c116tlr (by decide +kernel) c116tll_closed c116tlr_closed
theorem c116trll_closed : every (GhostNGram.checkLocal c116M c116S 2) c116trll.values = true := by
  decide +kernel
theorem c116trlr_closed : every (GhostNGram.checkLocal c116M c116S 2) c116trlr.values = true := by
  decide +kernel
theorem c116trl_closed : every (GhostNGram.checkLocal c116M c116S 2) c116trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 1367410434) c116trll c116trlr (by decide +kernel) c116trll_closed c116trlr_closed
theorem c116trrl_closed : every (GhostNGram.checkLocal c116M c116S 2) c116trrl.values = true := by
  decide +kernel
theorem c116trrr_closed : every (GhostNGram.checkLocal c116M c116S 2) c116trrr.values = true := by
  decide +kernel
theorem c116trr_closed : every (GhostNGram.checkLocal c116M c116S 2) c116trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 343387816468086) c116trrl c116trrr (by decide +kernel) c116trrl_closed c116trrr_closed
theorem c116tr_closed : every (GhostNGram.checkLocal c116M c116S 2) c116tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 2005969160774) c116trl c116trr (by decide +kernel) c116trl_closed c116trr_closed
theorem c116t_closed : every (GhostNGram.checkLocal c116M c116S 2) c116t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 128509931706969) c116tl c116tr (by decide +kernel) c116tl_closed c116tr_closed
noncomputable def c116 : VerifiedNonhalting4 := ⟨c116M,
  GhostNGram.check_neverHalts c116M c116S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c116t_closed)⟩
noncomputable def c117M : Machine 4 := unpackMachine4 11269283397
noncomputable def c117tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x330c03303f0cfc300cccc00f000c30300cc30f0
noncomputable def c117tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3230c83c13f07fc10304cc13333ccccf33cc1
noncomputable def c117tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12492) c117tll c117tlr
noncomputable def c117trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c0e0c3bff20038c0e33cbcf20cc8f32fcc8ff2
noncomputable def c117trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf0ffc3cf33fccc30f30cfc33fc3bcceff38333
noncomputable def c117tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3854) c117trl c117trr
noncomputable def c117t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c117tl c117tr
noncomputable def c117S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c117t⟩
theorem c117tll_closed : every (GhostNGram.checkLocal c117M c117S 1) c117tll.values = true := by
  decide +kernel
theorem c117tlr_closed : every (GhostNGram.checkLocal c117M c117S 1) c117tlr.values = true := by
  decide +kernel
theorem c117tl_closed : every (GhostNGram.checkLocal c117M c117S 1) c117tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12492) c117tll c117tlr (by decide +kernel) c117tll_closed c117tlr_closed
theorem c117trl_closed : every (GhostNGram.checkLocal c117M c117S 1) c117trl.values = true := by
  decide +kernel
theorem c117trr_closed : every (GhostNGram.checkLocal c117M c117S 1) c117trr.values = true := by
  decide +kernel
theorem c117tr_closed : every (GhostNGram.checkLocal c117M c117S 1) c117tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3854) c117trl c117trr (by decide +kernel) c117trl_closed c117trr_closed
theorem c117t_closed : every (GhostNGram.checkLocal c117M c117S 1) c117t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c117tl c117tr (by decide +kernel) c117tl_closed c117tr_closed
noncomputable def c117 : VerifiedNonhalting4 := ⟨c117M,
  GhostNGram.check_neverHalts c117M c117S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c117t_closed)⟩
noncomputable def c118M : Machine 4 := unpackMachine4 12549283397
noncomputable def c118tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3333f0c03330c03c30f000c3030ccc03f0
noncomputable def c118tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fc1f3043c13f040c13333ccccf30cc1
noncomputable def c118tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12492) c118tll c118tlr
noncomputable def c118trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30cfcceff380330c38f0e33c8ff2f03bf0e
noncomputable def c118trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f0ff03c30f3c3c00f0cccf33fcccc0f
noncomputable def c118tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15411) c118trl c118trr
noncomputable def c118t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c118tl c118tr
noncomputable def c118S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c118t⟩
theorem c118tll_closed : every (GhostNGram.checkLocal c118M c118S 1) c118tll.values = true := by
  decide +kernel
theorem c118tlr_closed : every (GhostNGram.checkLocal c118M c118S 1) c118tlr.values = true := by
  decide +kernel
theorem c118tl_closed : every (GhostNGram.checkLocal c118M c118S 1) c118tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12492) c118tll c118tlr (by decide +kernel) c118tll_closed c118tlr_closed
theorem c118trl_closed : every (GhostNGram.checkLocal c118M c118S 1) c118trl.values = true := by
  decide +kernel
theorem c118trr_closed : every (GhostNGram.checkLocal c118M c118S 1) c118trr.values = true := by
  decide +kernel
theorem c118tr_closed : every (GhostNGram.checkLocal c118M c118S 1) c118tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15411) c118trl c118trr (by decide +kernel) c118trl_closed c118trr_closed
theorem c118t_closed : every (GhostNGram.checkLocal c118M c118S 1) c118t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c118tl c118tr (by decide +kernel) c118tl_closed c118tr_closed
noncomputable def c118 : VerifiedNonhalting4 := ⟨c118M,
  GhostNGram.check_neverHalts c118M c118S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c118t_closed)⟩
noncomputable def c119M : Machine 4 := unpackMachine4 16389283397
noncomputable def c119tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x330c0fc33f0c0300f000c3030ccc30f0
noncomputable def c119tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf04cc1f3073ccc330cccf3300c1
noncomputable def c119tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 204) c119tll c119tlr
noncomputable def c119trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cce0c38f0efc38ff2ff0433233cbc0e
noncomputable def c119trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcfc33f3cfcf3330cfc330ccff33
noncomputable def c119tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16334) c119trl c119trr
noncomputable def c119t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c119tl c119tr
noncomputable def c119S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c119t⟩
theorem c119tll_closed : every (GhostNGram.checkLocal c119M c119S 1) c119tll.values = true := by
  decide +kernel
theorem c119tlr_closed : every (GhostNGram.checkLocal c119M c119S 1) c119tlr.values = true := by
  decide +kernel
theorem c119tl_closed : every (GhostNGram.checkLocal c119M c119S 1) c119tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 204) c119tll c119tlr (by decide +kernel) c119tll_closed c119tlr_closed
theorem c119trl_closed : every (GhostNGram.checkLocal c119M c119S 1) c119trl.values = true := by
  decide +kernel
theorem c119trr_closed : every (GhostNGram.checkLocal c119M c119S 1) c119trr.values = true := by
  decide +kernel
theorem c119tr_closed : every (GhostNGram.checkLocal c119M c119S 1) c119tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16334) c119trl c119trr (by decide +kernel) c119trl_closed c119trr_closed
theorem c119t_closed : every (GhostNGram.checkLocal c119M c119S 1) c119t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c119tl c119tr (by decide +kernel) c119tl_closed c119tr_closed
noncomputable def c119 : VerifiedNonhalting4 := ⟨c119M,
  GhostNGram.check_neverHalts c119M c119S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c119t_closed)⟩
noncomputable def c120M : Machine 4 := unpackMachine4 17669283397
noncomputable def c120tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x330c0fc33f0c0300f000c3030ccc30f0
noncomputable def c120tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfc13307cc10f073ccc330cccf3300c1
noncomputable def c120tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 204) c120tll c120tlr
noncomputable def c120trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f0ef03830e3c38ff20cc8cf2f3cbff2
noncomputable def c120trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3ffccc33f3cfc333ff38c33f0ccf33
noncomputable def c120tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15566) c120trl c120trr
noncomputable def c120t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16321) c120tl c120tr
noncomputable def c120S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c120t⟩
theorem c120tll_closed : every (GhostNGram.checkLocal c120M c120S 1) c120tll.values = true := by
  decide +kernel
theorem c120tlr_closed : every (GhostNGram.checkLocal c120M c120S 1) c120tlr.values = true := by
  decide +kernel
theorem c120tl_closed : every (GhostNGram.checkLocal c120M c120S 1) c120tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 204) c120tll c120tlr (by decide +kernel) c120tll_closed c120tlr_closed
theorem c120trl_closed : every (GhostNGram.checkLocal c120M c120S 1) c120trl.values = true := by
  decide +kernel
theorem c120trr_closed : every (GhostNGram.checkLocal c120M c120S 1) c120trr.values = true := by
  decide +kernel
theorem c120tr_closed : every (GhostNGram.checkLocal c120M c120S 1) c120tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15566) c120trl c120trr (by decide +kernel) c120trl_closed c120trr_closed
theorem c120t_closed : every (GhostNGram.checkLocal c120M c120S 1) c120t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16321) c120tl c120tr (by decide +kernel) c120tl_closed c120tr_closed
noncomputable def c120 : VerifiedNonhalting4 := ⟨c120M,
  GhostNGram.check_neverHalts c120M c120S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c120t_closed)⟩
noncomputable def c121M : Machine 4 := unpackMachine4 18949283397
noncomputable def c121tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccc3333f0c03330c03c30f000c3030ccc03f0
noncomputable def c121tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f04cc1f3043c13f33fccf3303cccf300c1
noncomputable def c121tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3276) c121tll c121tlr
noncomputable def c121trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30cff0ef33bfcef03830e0cc8cf23fc8f0e
noncomputable def c121trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcffff30cfcf3f33cfcf30cccf33fcccff3
noncomputable def c121tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15411) c121trl c121trr
noncomputable def c121t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16321) c121tl c121tr
noncomputable def c121S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c121t⟩
theorem c121tll_closed : every (GhostNGram.checkLocal c121M c121S 1) c121tll.values = true := by
  decide +kernel
theorem c121tlr_closed : every (GhostNGram.checkLocal c121M c121S 1) c121tlr.values = true := by
  decide +kernel
theorem c121tl_closed : every (GhostNGram.checkLocal c121M c121S 1) c121tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3276) c121tll c121tlr (by decide +kernel) c121tll_closed c121tlr_closed
theorem c121trl_closed : every (GhostNGram.checkLocal c121M c121S 1) c121trl.values = true := by
  decide +kernel
theorem c121trr_closed : every (GhostNGram.checkLocal c121M c121S 1) c121trr.values = true := by
  decide +kernel
theorem c121tr_closed : every (GhostNGram.checkLocal c121M c121S 1) c121tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15411) c121trl c121trr (by decide +kernel) c121trl_closed c121trr_closed
theorem c121t_closed : every (GhostNGram.checkLocal c121M c121S 1) c121t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16321) c121tl c121tr (by decide +kernel) c121tl_closed c121tr_closed
noncomputable def c121 : VerifiedNonhalting4 := ⟨c121M,
  GhostNGram.check_neverHalts c121M c121S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c121t_closed)⟩
noncomputable def c122M : Machine 4 := unpackMachine4 21509283397
noncomputable def c122tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x330c0fc33f0c0300f000c3030ccc30f0
noncomputable def c122tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf04cc1f3073ccc330cccf3300c1
noncomputable def c122tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 204) c122tll c122tlr
noncomputable def c122trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cce0c38f0efc38ff2ff0433233cbc0e
noncomputable def c122trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcfc33f3cfcf3330cfc330ccff33
noncomputable def c122tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16334) c122trl c122trr
noncomputable def c122t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c122tl c122tr
noncomputable def c122S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c122t⟩
theorem c122tll_closed : every (GhostNGram.checkLocal c122M c122S 1) c122tll.values = true := by
  decide +kernel
theorem c122tlr_closed : every (GhostNGram.checkLocal c122M c122S 1) c122tlr.values = true := by
  decide +kernel
theorem c122tl_closed : every (GhostNGram.checkLocal c122M c122S 1) c122tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 204) c122tll c122tlr (by decide +kernel) c122tll_closed c122tlr_closed
theorem c122trl_closed : every (GhostNGram.checkLocal c122M c122S 1) c122trl.values = true := by
  decide +kernel
theorem c122trr_closed : every (GhostNGram.checkLocal c122M c122S 1) c122trr.values = true := by
  decide +kernel
theorem c122tr_closed : every (GhostNGram.checkLocal c122M c122S 1) c122tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16334) c122trl c122trr (by decide +kernel) c122trl_closed c122trr_closed
theorem c122t_closed : every (GhostNGram.checkLocal c122M c122S 1) c122t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c122tl c122tr (by decide +kernel) c122tl_closed c122tr_closed
noncomputable def c122 : VerifiedNonhalting4 := ⟨c122M,
  GhostNGram.check_neverHalts c122M c122S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c122t_closed)⟩
noncomputable def c123M : Machine 4 := unpackMachine4 22789283397
noncomputable def c123tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3fc0cff030fc3ccf000fc3c3f0f03c3cf30303c3cc30000c3c030f0cc0ccf0
noncomputable def c123tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf0c103307cfcc0f333c3cc00307c0cc0c333c30cf0033cc0cf3c33cccc
noncomputable def c123tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 249840) c123tll c123tlr
noncomputable def c123trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf00e3f03833f20c3c83cf20ffc8ffc100cc80fc10cf04f3c10ff040f32
noncomputable def c123trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xff3300cfcfc333ff38f0333ccccf0ce3f3383f0e3cc380f0e3fc38f3ce
noncomputable def c123tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13070) c123trl c123trr
noncomputable def c123t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64705) c123tl c123tr
noncomputable def c123S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c123t⟩
theorem c123tll_closed : every (GhostNGram.checkLocal c123M c123S 2) c123tll.values = true := by
  decide +kernel
theorem c123tlr_closed : every (GhostNGram.checkLocal c123M c123S 2) c123tlr.values = true := by
  decide +kernel
theorem c123tl_closed : every (GhostNGram.checkLocal c123M c123S 2) c123tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 249840) c123tll c123tlr (by decide +kernel) c123tll_closed c123tlr_closed
theorem c123trl_closed : every (GhostNGram.checkLocal c123M c123S 2) c123trl.values = true := by
  decide +kernel
theorem c123trr_closed : every (GhostNGram.checkLocal c123M c123S 2) c123trr.values = true := by
  decide +kernel
theorem c123tr_closed : every (GhostNGram.checkLocal c123M c123S 2) c123tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13070) c123trl c123trr (by decide +kernel) c123trl_closed c123trr_closed
theorem c123t_closed : every (GhostNGram.checkLocal c123M c123S 2) c123t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64705) c123tl c123tr (by decide +kernel) c123tl_closed c123tr_closed
noncomputable def c123 : VerifiedNonhalting4 := ⟨c123M,
  GhostNGram.check_neverHalts c123M c123S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c123t_closed)⟩
noncomputable def c124M : Machine 4 := unpackMachine4 24069283397
noncomputable def c124tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30ccc333f0003300c03c30f000c3030ccc03f0
noncomputable def c124tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff07cc10f04fc1cf300c1c330cccf330cc1
noncomputable def c124tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 204) c124tll c124tlr
noncomputable def c124trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3338f0efc380ce303bc0e03c8cf23fc830e
noncomputable def c124trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcfff330cfcf3ff0cc333ff3803330ccf33
noncomputable def c124tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15566) c124trl c124trr
noncomputable def c124t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c124tl c124tr
noncomputable def c124S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c124t⟩
theorem c124tll_closed : every (GhostNGram.checkLocal c124M c124S 1) c124tll.values = true := by
  decide +kernel
theorem c124tlr_closed : every (GhostNGram.checkLocal c124M c124S 1) c124tlr.values = true := by
  decide +kernel
theorem c124tl_closed : every (GhostNGram.checkLocal c124M c124S 1) c124tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 204) c124tll c124tlr (by decide +kernel) c124tll_closed c124tlr_closed
theorem c124trl_closed : every (GhostNGram.checkLocal c124M c124S 1) c124trl.values = true := by
  decide +kernel
theorem c124trr_closed : every (GhostNGram.checkLocal c124M c124S 1) c124trr.values = true := by
  decide +kernel
theorem c124tr_closed : every (GhostNGram.checkLocal c124M c124S 1) c124tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15566) c124trl c124trr (by decide +kernel) c124trl_closed c124trr_closed
theorem c124t_closed : every (GhostNGram.checkLocal c124M c124S 1) c124t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c124tl c124tr (by decide +kernel) c124tl_closed c124tr_closed
noncomputable def c124 : VerifiedNonhalting4 := ⟨c124M,
  GhostNGram.check_neverHalts c124M c124S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c124t_closed)⟩
noncomputable def c125M : Machine 4 := unpackMachine4 25349283397
noncomputable def c125tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccc3333f0c03330c03c30f000c3030ccc03f0
noncomputable def c125tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c8fc1ff043323307cc1f3333cc03043c1
noncomputable def c125tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3276) c125tll c125tlr
noncomputable def c125trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf33fcccc33f0cc333fc3bccef03830e3c3bfce
noncomputable def c125trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffcff0ffcffffcfc0ff0fcc33f3cfccff
noncomputable def c125tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 243) c125trl c125trr
noncomputable def c125t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c125tl c125tr
noncomputable def c125S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c125t⟩
theorem c125tll_closed : every (GhostNGram.checkLocal c125M c125S 1) c125tll.values = true := by
  decide +kernel
theorem c125tlr_closed : every (GhostNGram.checkLocal c125M c125S 1) c125tlr.values = true := by
  decide +kernel
theorem c125tl_closed : every (GhostNGram.checkLocal c125M c125S 1) c125tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3276) c125tll c125tlr (by decide +kernel) c125tll_closed c125tlr_closed
theorem c125trl_closed : every (GhostNGram.checkLocal c125M c125S 1) c125trl.values = true := by
  decide +kernel
theorem c125trr_closed : every (GhostNGram.checkLocal c125M c125S 1) c125trr.values = true := by
  decide +kernel
theorem c125tr_closed : every (GhostNGram.checkLocal c125M c125S 1) c125tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 243) c125trl c125trr (by decide +kernel) c125trl_closed c125trr_closed
theorem c125t_closed : every (GhostNGram.checkLocal c125M c125S 1) c125t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c125tl c125tr (by decide +kernel) c125tl_closed c125tr_closed
noncomputable def c125 : VerifiedNonhalting4 := ⟨c125M,
  GhostNGram.check_neverHalts c125M c125S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c125t_closed)⟩
noncomputable def c126M : Machine 4 := unpackMachine4 1093331397
noncomputable def c126tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3fc0cff030fc3ccf000fc3c3f0f03c3cf30303c3cc30000c3c030f0cc0ccf0
noncomputable def c126tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xfcc10cf0400c1f0f33cfcc3c307cf0cf0330030cf0033cc0cf0c33cccc
noncomputable def c126tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 249840) c126tll c126tlr
noncomputable def c126trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf00e3f03833f20c3c83cf20ffc83ccd00cc8ffc103f043fc10c3340f32
noncomputable def c126trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf3333fccc0c333ff38f0333f0ccf0ce3f3383f0e3cc380f0e3fc38f3ce
noncomputable def c126tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13070) c126trl c126trr
noncomputable def c126t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62401) c126tl c126tr
noncomputable def c126S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c126t⟩
theorem c126tll_closed : every (GhostNGram.checkLocal c126M c126S 2) c126tll.values = true := by
  decide +kernel
theorem c126tlr_closed : every (GhostNGram.checkLocal c126M c126S 2) c126tlr.values = true := by
  decide +kernel
theorem c126tl_closed : every (GhostNGram.checkLocal c126M c126S 2) c126tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 249840) c126tll c126tlr (by decide +kernel) c126tll_closed c126tlr_closed
theorem c126trl_closed : every (GhostNGram.checkLocal c126M c126S 2) c126trl.values = true := by
  decide +kernel
theorem c126trr_closed : every (GhostNGram.checkLocal c126M c126S 2) c126trr.values = true := by
  decide +kernel
theorem c126tr_closed : every (GhostNGram.checkLocal c126M c126S 2) c126tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13070) c126trl c126trr (by decide +kernel) c126trl_closed c126trr_closed
theorem c126t_closed : every (GhostNGram.checkLocal c126M c126S 2) c126t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62401) c126tl c126tr (by decide +kernel) c126tl_closed c126tr_closed
noncomputable def c126 : VerifiedNonhalting4 := ⟨c126M,
  GhostNGram.check_neverHalts c126M c126S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c126t_closed)⟩
noncomputable def c127M : Machine 4 := unpackMachine4 1093411397
noncomputable def c127tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3fc0cff030fc3ccf000fc3c3f0f03c3cf30303c3cc30000c3c030f0cc0ccf0
noncomputable def c127tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xcc13f30400c1f0f33cfcc3c307c0ccf3333c30cf0033cc0cf3c3003cc
noncomputable def c127tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 249840) c127tll c127tlr
noncomputable def c127trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3c038fc0e0cfc830f20f3c83ff200cc830fd0f3f43fc13cf040fc13ff040f32
noncomputable def c127trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf333fcccfc333ff38f0333ccccf0ce3f3383f0e3cc380f0e3fc38f3ce
noncomputable def c127tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13070) c127trl c127trr
noncomputable def c127t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13249) c127tl c127tr
noncomputable def c127S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c127t⟩
theorem c127tll_closed : every (GhostNGram.checkLocal c127M c127S 2) c127tll.values = true := by
  decide +kernel
theorem c127tlr_closed : every (GhostNGram.checkLocal c127M c127S 2) c127tlr.values = true := by
  decide +kernel
theorem c127tl_closed : every (GhostNGram.checkLocal c127M c127S 2) c127tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 249840) c127tll c127tlr (by decide +kernel) c127tll_closed c127tlr_closed
theorem c127trl_closed : every (GhostNGram.checkLocal c127M c127S 2) c127trl.values = true := by
  decide +kernel
theorem c127trr_closed : every (GhostNGram.checkLocal c127M c127S 2) c127trr.values = true := by
  decide +kernel
theorem c127tr_closed : every (GhostNGram.checkLocal c127M c127S 2) c127tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13070) c127trl c127trr (by decide +kernel) c127trl_closed c127trr_closed
theorem c127t_closed : every (GhostNGram.checkLocal c127M c127S 2) c127t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13249) c127tl c127tr (by decide +kernel) c127tl_closed c127tr_closed
noncomputable def c127 : VerifiedNonhalting4 := ⟨c127M,
  GhostNGram.check_neverHalts c127M c127S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c127t_closed)⟩
noncomputable def c128M : Machine 4 := unpackMachine4 8901283397
noncomputable def c128tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x300c30303f0cfc000cccc00f000c30300cc30f0
noncomputable def c128tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c13f040c13307cc1fc330cc0c3330c3c333cc
noncomputable def c128tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15372) c128tll c128tlr
noncomputable def c128trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3330cff0ef33bfcef03830e0cc8cf23fc8f0e
noncomputable def c128trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf33fc0f033cccf0fcc00f3ccff3303ccc0f
noncomputable def c128tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15411) c128trl c128trr
noncomputable def c128t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16321) c128tl c128tr
noncomputable def c128S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c128t⟩
theorem c128tll_closed : every (GhostNGram.checkLocal c128M c128S 1) c128tll.values = true := by
  decide +kernel
theorem c128tlr_closed : every (GhostNGram.checkLocal c128M c128S 1) c128tlr.values = true := by
  decide +kernel
theorem c128tl_closed : every (GhostNGram.checkLocal c128M c128S 1) c128tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15372) c128tll c128tlr (by decide +kernel) c128tll_closed c128tlr_closed
theorem c128trl_closed : every (GhostNGram.checkLocal c128M c128S 1) c128trl.values = true := by
  decide +kernel
theorem c128trr_closed : every (GhostNGram.checkLocal c128M c128S 1) c128trr.values = true := by
  decide +kernel
theorem c128tr_closed : every (GhostNGram.checkLocal c128M c128S 1) c128tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15411) c128trl c128trr (by decide +kernel) c128trl_closed c128trr_closed
theorem c128t_closed : every (GhostNGram.checkLocal c128M c128S 1) c128t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16321) c128tl c128tr (by decide +kernel) c128tl_closed c128tr_closed
noncomputable def c128 : VerifiedNonhalting4 := ⟨c128M,
  GhostNGram.check_neverHalts c128M c128S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c128t_closed)⟩
noncomputable def c129M : Machine 4 := unpackMachine4 21701283397
noncomputable def c129tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccc3333f0c03330c03c30f000c3030ccc03f0
noncomputable def c129tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f04cc1f3043c13f33fccf3303cccf300c1
noncomputable def c129tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3276) c129tll c129tlr
noncomputable def c129trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc33f0cff0ef33bfcef03830e0cc8cf23fc8f0e
noncomputable def c129trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3fff3f03fccff0fcc33f3ccff3303ccf3f
noncomputable def c129tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 819) c129trl c129trr
noncomputable def c129t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16321) c129tl c129tr
noncomputable def c129S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c129t⟩
theorem c129tll_closed : every (GhostNGram.checkLocal c129M c129S 1) c129tll.values = true := by
  decide +kernel
theorem c129tlr_closed : every (GhostNGram.checkLocal c129M c129S 1) c129tlr.values = true := by
  decide +kernel
theorem c129tl_closed : every (GhostNGram.checkLocal c129M c129S 1) c129tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3276) c129tll c129tlr (by decide +kernel) c129tll_closed c129tlr_closed
theorem c129trl_closed : every (GhostNGram.checkLocal c129M c129S 1) c129trl.values = true := by
  decide +kernel
theorem c129trr_closed : every (GhostNGram.checkLocal c129M c129S 1) c129trr.values = true := by
  decide +kernel
theorem c129tr_closed : every (GhostNGram.checkLocal c129M c129S 1) c129tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 819) c129trl c129trr (by decide +kernel) c129trl_closed c129trr_closed
theorem c129t_closed : every (GhostNGram.checkLocal c129M c129S 1) c129t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16321) c129tl c129tr (by decide +kernel) c129tl_closed c129tr_closed
noncomputable def c129 : VerifiedNonhalting4 := ⟨c129M,
  GhostNGram.check_neverHalts c129M c129S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c129t_closed)⟩
noncomputable def c130M : Machine 4 := unpackMachine4 2565315437
noncomputable def c130tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0f30fccfc303c30f00f0c3c0c3000c3030f0c03f0
noncomputable def c130tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcf04fc13307cc10f040010304ffcf3f33fcfff30c1
noncomputable def c130tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3324) c130tll c130tlr
noncomputable def c130trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ccbf32f0c8332ccc8032c0c8ccd03370cdf334c32
noncomputable def c130trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f00ffc3bcceff3830ecc3bff2f3c8ff2f038f0e
noncomputable def c130tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c130trl c130trr
noncomputable def c130t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16321) c130tl c130tr
noncomputable def c130S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c130t⟩
theorem c130tll_closed : every (GhostNGram.checkLocal c130M c130S 1) c130tll.values = true := by
  decide +kernel
theorem c130tlr_closed : every (GhostNGram.checkLocal c130M c130S 1) c130tlr.values = true := by
  decide +kernel
theorem c130tl_closed : every (GhostNGram.checkLocal c130M c130S 1) c130tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3324) c130tll c130tlr (by decide +kernel) c130tll_closed c130tlr_closed
theorem c130trl_closed : every (GhostNGram.checkLocal c130M c130S 1) c130trl.values = true := by
  decide +kernel
theorem c130trr_closed : every (GhostNGram.checkLocal c130M c130S 1) c130trr.values = true := by
  decide +kernel
theorem c130tr_closed : every (GhostNGram.checkLocal c130M c130S 1) c130tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c130trl c130trr (by decide +kernel) c130trl_closed c130trr_closed
theorem c130t_closed : every (GhostNGram.checkLocal c130M c130S 1) c130t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16321) c130tl c130tr (by decide +kernel) c130tl_closed c130tr_closed
noncomputable def c130 : VerifiedNonhalting4 := ⟨c130M,
  GhostNGram.check_neverHalts c130M c130S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c130t_closed)⟩
noncomputable def c131M : Machine 4 := unpackMachine4 15365315437
noncomputable def c131tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0f30fccfc303c30f00f0c3c0c3000c3030f0c03f0
noncomputable def c131tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c1cf070c13307cc1fff0c01f3f33fc3ff00c1
noncomputable def c131tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3324) c131tll c131tlr
noncomputable def c131trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3c8ff23ccbf3233cbccd0ccb0cdff040cd3337332
noncomputable def c131trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fc0fff0ef33bfce0c3b30e003b00ef038f0e
noncomputable def c131tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c131trl c131trr
noncomputable def c131t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c131tl c131tr
noncomputable def c131S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c131t⟩
theorem c131tll_closed : every (GhostNGram.checkLocal c131M c131S 1) c131tll.values = true := by
  decide +kernel
theorem c131tlr_closed : every (GhostNGram.checkLocal c131M c131S 1) c131tlr.values = true := by
  decide +kernel
theorem c131tl_closed : every (GhostNGram.checkLocal c131M c131S 1) c131tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3324) c131tll c131tlr (by decide +kernel) c131tll_closed c131tlr_closed
theorem c131trl_closed : every (GhostNGram.checkLocal c131M c131S 1) c131trl.values = true := by
  decide +kernel
theorem c131trr_closed : every (GhostNGram.checkLocal c131M c131S 1) c131trr.values = true := by
  decide +kernel
theorem c131tr_closed : every (GhostNGram.checkLocal c131M c131S 1) c131tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c131trl c131trr (by decide +kernel) c131trl_closed c131trr_closed
theorem c131t_closed : every (GhostNGram.checkLocal c131M c131S 1) c131t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c131tl c131tr (by decide +kernel) c131tl_closed c131tr_closed
noncomputable def c131 : VerifiedNonhalting4 := ⟨c131M,
  GhostNGram.check_neverHalts c131M c131S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c131t_closed)⟩
noncomputable def c132M : Machine 4 := unpackMachine4 2565355437
noncomputable def c132tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x2c01c638373500034c401ec000e3815db00038e0ecd400006026a4800048c0000000060149480001803cd40000600f3500034c4
noncomputable def c132tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xdcd438c71666ae8071c59000038c7164f350e31c595766000f0a66a70003a310000000c8066a4800362501e6000f0a40038071c59
noncomputable def c132tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2657243044064) c132tll c132tlr
noncomputable def c132trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x1e601c551a7b9c638daa3cd401d3aeb7350074eba000e000e6480000e38b1e000118e0e08079800050e57660001438079c638daa
noncomputable def c132trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xdcd401b1c9cf350e38b76dcd438e2dd8f35006c727000e38c6788f3d8e319e2000e01e2d3a6ae8078b4e9aba000e74b73d8e319e2
noncomputable def c132tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2729854833990) c132trl c132trr
noncomputable def c132t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 410498) c132tl c132tr
noncomputable def c132S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x1c6201c40018000), (unpackWindows 11 3 5 0x1357773d9e7b57673dcc079ee6a3cd535240038000), c132t⟩
theorem c132tll_closed : every (GhostNGram.checkLocal c132M c132S 2) c132tll.values = true := by
  decide +kernel
theorem c132tlr_closed : every (GhostNGram.checkLocal c132M c132S 2) c132tlr.values = true := by
  decide +kernel
theorem c132tl_closed : every (GhostNGram.checkLocal c132M c132S 2) c132tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2657243044064) c132tll c132tlr (by decide +kernel) c132tll_closed c132tlr_closed
theorem c132trl_closed : every (GhostNGram.checkLocal c132M c132S 2) c132trl.values = true := by
  decide +kernel
theorem c132trr_closed : every (GhostNGram.checkLocal c132M c132S 2) c132trr.values = true := by
  decide +kernel
theorem c132tr_closed : every (GhostNGram.checkLocal c132M c132S 2) c132tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2729854833990) c132trl c132trr (by decide +kernel) c132trl_closed c132trr_closed
theorem c132t_closed : every (GhostNGram.checkLocal c132M c132S 2) c132t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 410498) c132tl c132tr (by decide +kernel) c132tl_closed c132tr_closed
noncomputable def c132 : VerifiedNonhalting4 := ⟨c132M,
  GhostNGram.check_neverHalts c132M c132S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c132t_closed)⟩
noncomputable def c133M : Machine 4 := unpackMachine4 7685355437
noncomputable def c133tll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 11 0xa24930e755581d328e75685a001d354c39d281d3280003251074ca7568494400001d59a0c0132890000090c0000000000c00a249000003001d32800000c0001d30cc39d28
noncomputable def c133tlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 10 0x74dd5a178a532890000cc254ca24e755309401d30000de294ca24e756261000000000c4010006000d145e000185a14517800761d5a145e0000059a0c401
noncomputable def c133tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 2027224617336) c133tll c133tlr
noncomputable def c133trl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 11 0x70000d3120001d66834c480000451787020074c0000283801d375668a0e0001d685179840000003107020001c00d1798400000d145e610000214517984000068310702
noncomputable def c133trr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 10 0x1d329d54c389c00078514537a00000e756687c74ca00330e270001c00de613800075a17984e00002145e607801d300344a460074d6851291800070d14537a
noncomputable def c133tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 219650078) c133trl c133trr
noncomputable def c133t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 30885238349) c133tl c133tr
noncomputable def c133S : GhostNGram.Certificate 4 := ⟨(unpackWindows 16 3 6 0x75684c39d75668e75639d55685185144345100345530e0cc39d54c0033166830000c0000), (unpackWindows 5 3 6 0x1d31d32932890001c0000), c133t⟩
theorem c133tll_closed : every (GhostNGram.checkLocal c133M c133S 2) c133tll.values = true := by
  decide +kernel
theorem c133tlr_closed : every (GhostNGram.checkLocal c133M c133S 2) c133tlr.values = true := by
  decide +kernel
theorem c133tl_closed : every (GhostNGram.checkLocal c133M c133S 2) c133tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 2027224617336) c133tll c133tlr (by decide +kernel) c133tll_closed c133tlr_closed
theorem c133trl_closed : every (GhostNGram.checkLocal c133M c133S 2) c133trl.values = true := by
  decide +kernel
theorem c133trr_closed : every (GhostNGram.checkLocal c133M c133S 2) c133trr.values = true := by
  decide +kernel
theorem c133tr_closed : every (GhostNGram.checkLocal c133M c133S 2) c133tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 219650078) c133trl c133trr (by decide +kernel) c133trl_closed c133trr_closed
theorem c133t_closed : every (GhostNGram.checkLocal c133M c133S 2) c133t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 30885238349) c133tl c133tr (by decide +kernel) c133tl_closed c133tr_closed
noncomputable def c133 : VerifiedNonhalting4 := ⟨c133M,
  GhostNGram.check_neverHalts c133M c133S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c133t_closed)⟩
noncomputable def c134M : Machine 4 := unpackMachine4 16645355437
noncomputable def c134tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x2c01c638373500034c401ec000e3814fb00038e07d5400006026a4800048c0000000060149480001803cd40000600f3500034c4
noncomputable def c134tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x37350e31c719a9e01c71640000e31c593cd438c71c54fa8003c290000000c8066a4800362501e6000f0a40038071c59
noncomputable def c134tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2658048350432) c134tll c134tlr
noncomputable def c134trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xf350e38e3e01e718e36aa7b9c638daa9a9e000eac80038003992000118e0e08079800050e53ea00014380000e38b1e
noncomputable def c134trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x3735006c7a73cf638c678b73d8e319e23cd401b1e9e6a78078b5601e601c551a7b98071546000e01e2d380038e319e2
noncomputable def c134tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3793813212734) c134trl c134trr
noncomputable def c134t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 410498) c134tl c134tr
noncomputable def c134S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x1c6201c40018000), (unpackWindows 11 3 5 0x1b9ecf3da9f59ee603ce6a7ee6a3cd535240038000), c134t⟩
theorem c134tll_closed : every (GhostNGram.checkLocal c134M c134S 2) c134tll.values = true := by
  decide +kernel
theorem c134tlr_closed : every (GhostNGram.checkLocal c134M c134S 2) c134tlr.values = true := by
  decide +kernel
theorem c134tl_closed : every (GhostNGram.checkLocal c134M c134S 2) c134tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2658048350432) c134tll c134tlr (by decide +kernel) c134tll_closed c134tlr_closed
theorem c134trl_closed : every (GhostNGram.checkLocal c134M c134S 2) c134trl.values = true := by
  decide +kernel
theorem c134trr_closed : every (GhostNGram.checkLocal c134M c134S 2) c134trr.values = true := by
  decide +kernel
theorem c134tr_closed : every (GhostNGram.checkLocal c134M c134S 2) c134tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3793813212734) c134trl c134trr (by decide +kernel) c134trl_closed c134trr_closed
theorem c134t_closed : every (GhostNGram.checkLocal c134M c134S 2) c134t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 410498) c134tl c134tr (by decide +kernel) c134tl_closed c134tr_closed
noncomputable def c134 : VerifiedNonhalting4 := ⟨c134M,
  GhostNGram.check_neverHalts c134M c134S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c134t_closed)⟩
noncomputable def c135M : Machine 4 := unpackMachine4 21765355437
noncomputable def c135tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x26a48eacdbc9a935ab36f149d8eb5ab052775ad6ac26a4806cdbc9a92000123149d8003ab00000000060149480001803cd4000060149d8075ab0
noncomputable def c135tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x798003c2901e6363f0a400b31f18e00000000c8066a4800362501ec363e38007b558f8e03cd4363d310f35558f4c401ec000e38000b00718e0
noncomputable def c135tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1045019243716) c135tll c135tlr
noncomputable def c135trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x79800050e000e000e64a6a4d6b566d00000190e0800046383820000f8c71666a4807566d000e01c7164003b1f1c59000038c71666a48eb566d
noncomputable def c135trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x3cd55ab1e9c003be319e23cd401b1e9cf350eac7a7000e01e2d38003b1f8b4e0000f8e2c78079807154601e6c7c55180038e319e2
noncomputable def c135tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 14912286) c135trl c135trr
noncomputable def c135t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 32704625705) c135tl c135tr
noncomputable def c135S : GhostNGram.Certificate 4 := ⟨(unpackWindows 14 3 5 0x2b5a8eb500eaf8c4718b1f100e3563c6c7d6ac1d5801b00018000), (unpackWindows 5 3 5 0xf33cd535240038000), c135t⟩
theorem c135tll_closed : every (GhostNGram.checkLocal c135M c135S 2) c135tll.values = true := by
  decide +kernel
theorem c135tlr_closed : every (GhostNGram.checkLocal c135M c135S 2) c135tlr.values = true := by
  decide +kernel
theorem c135tl_closed : every (GhostNGram.checkLocal c135M c135S 2) c135tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1045019243716) c135tll c135tlr (by decide +kernel) c135tll_closed c135tlr_closed
theorem c135trl_closed : every (GhostNGram.checkLocal c135M c135S 2) c135trl.values = true := by
  decide +kernel
theorem c135trr_closed : every (GhostNGram.checkLocal c135M c135S 2) c135trr.values = true := by
  decide +kernel
theorem c135tr_closed : every (GhostNGram.checkLocal c135M c135S 2) c135tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 14912286) c135trl c135trr (by decide +kernel) c135trl_closed c135trr_closed
theorem c135t_closed : every (GhostNGram.checkLocal c135M c135S 2) c135t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 32704625705) c135tl c135tr (by decide +kernel) c135tl_closed c135tr_closed
noncomputable def c135 : VerifiedNonhalting4 := ⟨c135M,
  GhostNGram.check_neverHalts c135M c135S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c135t_closed)⟩
noncomputable def c136M : Machine 4 := unpackMachine4 2565395437
noncomputable def c136tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0f30fccfc303c30f00f0c3c0c3000c3030f0c03f0
noncomputable def c136tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c1cf070c13307cc1fff3001f3f33fc3ff00c1
noncomputable def c136tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3324) c136tll c136tlr
noncomputable def c136trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfcc8cf20ccb3323ccbcfd30cb0fdff040fd33f7c32
noncomputable def c136trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0ff03ff0ef33bfce0c3b30e3fcbff2f038f0e
noncomputable def c136tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c136trl c136trr
noncomputable def c136t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c136tl c136tr
noncomputable def c136S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c136t⟩
theorem c136tll_closed : every (GhostNGram.checkLocal c136M c136S 1) c136tll.values = true := by
  decide +kernel
theorem c136tlr_closed : every (GhostNGram.checkLocal c136M c136S 1) c136tlr.values = true := by
  decide +kernel
theorem c136tl_closed : every (GhostNGram.checkLocal c136M c136S 1) c136tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3324) c136tll c136tlr (by decide +kernel) c136tll_closed c136tlr_closed
theorem c136trl_closed : every (GhostNGram.checkLocal c136M c136S 1) c136trl.values = true := by
  decide +kernel
theorem c136trr_closed : every (GhostNGram.checkLocal c136M c136S 1) c136trr.values = true := by
  decide +kernel
theorem c136tr_closed : every (GhostNGram.checkLocal c136M c136S 1) c136tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c136trl c136trr (by decide +kernel) c136trl_closed c136trr_closed
theorem c136t_closed : every (GhostNGram.checkLocal c136M c136S 1) c136t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c136tl c136tr (by decide +kernel) c136tl_closed c136tr_closed
noncomputable def c136 : VerifiedNonhalting4 := ⟨c136M,
  GhostNGram.check_neverHalts c136M c136S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c136t_closed)⟩
noncomputable def c137M : Machine 4 := unpackMachine4 15365395437
noncomputable def c137tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0f30fccfc303c30f00f0c3c0c3000c3030f0c03f0
noncomputable def c137tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c1cf070c13307cc1fff3c01f3f33fc3ff00c1
noncomputable def c137tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3324) c137tll c137tlr
noncomputable def c137trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf2f3cb3323ccbf3233f7cfdff040fdc3f4332
noncomputable def c137trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3ff0fff0ef33bfce0c3b30effc8c0ef038f0e
noncomputable def c137tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c137trl c137trr
noncomputable def c137t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c137tl c137tr
noncomputable def c137S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c137t⟩
theorem c137tll_closed : every (GhostNGram.checkLocal c137M c137S 1) c137tll.values = true := by
  decide +kernel
theorem c137tlr_closed : every (GhostNGram.checkLocal c137M c137S 1) c137tlr.values = true := by
  decide +kernel
theorem c137tl_closed : every (GhostNGram.checkLocal c137M c137S 1) c137tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3324) c137tll c137tlr (by decide +kernel) c137tll_closed c137tlr_closed
theorem c137trl_closed : every (GhostNGram.checkLocal c137M c137S 1) c137trl.values = true := by
  decide +kernel
theorem c137trr_closed : every (GhostNGram.checkLocal c137M c137S 1) c137trr.values = true := by
  decide +kernel
theorem c137tr_closed : every (GhostNGram.checkLocal c137M c137S 1) c137tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c137trl c137trr (by decide +kernel) c137trl_closed c137trr_closed
theorem c137t_closed : every (GhostNGram.checkLocal c137M c137S 1) c137t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c137tl c137tr (by decide +kernel) c137tl_closed c137tr_closed
noncomputable def c137 : VerifiedNonhalting4 := ⟨c137M,
  GhostNGram.check_neverHalts c137M c137S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c137t_closed)⟩
noncomputable def c138M : Machine 4 := unpackMachine4 1285435437
noncomputable def c138tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x53aa000da9400000032019a92000da9407b00038e0739c000ead0f3500034c4002c01c63826a70003ab453aa0001231cea800048c3cd40000600000000018052520000601d5480001809a9200012314e70003ab4
noncomputable def c138tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x1ce7006d7579a9c01b5d5d4e7006d757000e38c67880798071546000e01e2d38f35006d727000e000e648000463838201e600014380000e31c5901e6000f0a40038071c5900000190e080000e38b1e
noncomputable def c138t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1987093477029) c138tl c138tr
noncomputable def c138S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x1c6201c40018000), (unpackWindows 10 3 5 0x1ceaa9d501e6e7394e74d4e3cd535240038000), c138t⟩
theorem c138tl_closed : every (GhostNGram.checkLocal c138M c138S 2) c138tl.values = true := by
  decide +kernel
theorem c138tr_closed : every (GhostNGram.checkLocal c138M c138S 2) c138tr.values = true := by
  decide +kernel
theorem c138t_closed : every (GhostNGram.checkLocal c138M c138S 2) c138t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1987093477029) c138tl c138tr (by decide +kernel) c138tl_closed c138tr_closed
noncomputable def c138 : VerifiedNonhalting4 := ⟨c138M,
  GhostNGram.check_neverHalts c138M c138S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c138t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part137
