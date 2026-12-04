import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part134
noncomputable def c103M : Machine 4 := unpackMachine4 727851457
noncomputable def c103t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcc00e0c3800233040cd0c08f010004c0100f003030c0f300cf00c1
noncomputable def c103S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c103t⟩
theorem c103t_closed : every (GhostNGram.checkLocal c103M c103S 1) c103t.values = true := by
  decide +kernel
noncomputable def c103 : VerifiedNonhalting4 := ⟨c103M,
  GhostNGram.check_neverHalts c103M c103S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c103t_closed)⟩
noncomputable def c104M : Machine 4 := unpackMachine4 731051457
noncomputable def c104t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33003830e0008cc103343023c0433c3004f3000c0c3000f00c1
noncomputable def c104S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c104t⟩
theorem c104t_closed : every (GhostNGram.checkLocal c104M c104S 1) c104t.values = true := by
  decide +kernel
noncomputable def c104 : VerifiedNonhalting4 := ⟨c104M,
  GhostNGram.check_neverHalts c104M c104S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c104t_closed)⟩
noncomputable def c105M : Machine 4 := unpackMachine4 734251457
noncomputable def c105t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc380330c08cc1033400e3c0433c3004f3000c0c3000f00c1
noncomputable def c105S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c105t⟩
theorem c105t_closed : every (GhostNGram.checkLocal c105M c105S 1) c105t.values = true := by
  decide +kernel
noncomputable def c105 : VerifiedNonhalting4 := ⟨c105M,
  GhostNGram.check_neverHalts c105M c105S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c105t_closed)⟩
noncomputable def c106M : Machine 4 := unpackMachine4 740651457
noncomputable def c106t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcf80c3300f34300d03334030200304033c003f03330000c0c0300c3c030c1
noncomputable def c106S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 2 3 2 0xc0), c106t⟩
theorem c106t_closed : every (GhostNGram.checkLocal c106M c106S 2) c106t.values = true := by
  decide +kernel
noncomputable def c106 : VerifiedNonhalting4 := ⟨c106M,
  GhostNGram.check_neverHalts c106M c106S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c106t_closed)⟩
noncomputable def c107M : Machine 4 := unpackMachine4 743851457
noncomputable def c107t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcf80330c08cc1033403e3c0433c3004f3000c0c3000f00c1
noncomputable def c107S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c107t⟩
theorem c107t_closed : every (GhostNGram.checkLocal c107M c107S 1) c107t.values = true := by
  decide +kernel
noncomputable def c107 : VerifiedNonhalting4 := ⟨c107M,
  GhostNGram.check_neverHalts c107M c107S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c107t_closed)⟩
noncomputable def c108M : Machine 4 := unpackMachine4 750251457
noncomputable def c108tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x30c10c337f00100cf3300100304c03cf00f3f030000c0f0300ccc0f03c
noncomputable def c108tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc330c3cf3033fc0f8033efc0ccc03ef00f80ccd3c337f0cd00c08f03e
noncomputable def c108t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209101) c108tl c108tr
noncomputable def c108S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 7 3 2 0x3f3f30fc300), c108t⟩
theorem c108tl_closed : every (GhostNGram.checkLocal c108M c108S 2) c108tl.values = true := by
  decide +kernel
theorem c108tr_closed : every (GhostNGram.checkLocal c108M c108S 2) c108tr.values = true := by
  decide +kernel
theorem c108t_closed : every (GhostNGram.checkLocal c108M c108S 2) c108t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209101) c108tl c108tr (by decide +kernel) c108tl_closed c108tr_closed
noncomputable def c108 : VerifiedNonhalting4 := ⟨c108M,
  GhostNGram.check_neverHalts c108M c108S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c108t_closed)⟩
noncomputable def c109M : Machine 4 := unpackMachine4 756651457
noncomputable def c109tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c0433c30040f000c0c303cc003c
noncomputable def c109tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc03e0cf80cd33043c13f04302
noncomputable def c109t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c109tl c109tr
noncomputable def c109S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c109t⟩
theorem c109tl_closed : every (GhostNGram.checkLocal c109M c109S 1) c109tl.values = true := by
  decide +kernel
theorem c109tr_closed : every (GhostNGram.checkLocal c109M c109S 1) c109tr.values = true := by
  decide +kernel
theorem c109t_closed : every (GhostNGram.checkLocal c109M c109S 1) c109t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c109tl c109tr (by decide +kernel) c109tl_closed c109tr_closed
noncomputable def c109 : VerifiedNonhalting4 := ⟨c109M,
  GhostNGram.check_neverHalts c109M c109S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c109t_closed)⟩
noncomputable def c110M : Machine 4 := unpackMachine4 759851457
noncomputable def c110t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcf80330c08cc1033403e3c0433c3004f3000c0c3000f00c1
noncomputable def c110S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c110t⟩
theorem c110t_closed : every (GhostNGram.checkLocal c110M c110S 1) c110t.values = true := by
  decide +kernel
noncomputable def c110 : VerifiedNonhalting4 := ⟨c110M,
  GhostNGram.check_neverHalts c110M c110S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c110t_closed)⟩
noncomputable def c111M : Machine 4 := unpackMachine4 763051457
noncomputable def c111tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xc1003f00cfc00cf0c3f033fc00f3c333c0c0f00c3c03330000c0c0300fcc03cf0
noncomputable def c111tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x30cc033300cf80302033080f3e03334330d0fc343fc10f30433c10c03403cd
noncomputable def c111t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12481) c111tl c111tr
noncomputable def c111S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 2 3 2 0xc0), c111t⟩
theorem c111tl_closed : every (GhostNGram.checkLocal c111M c111S 2) c111tl.values = true := by
  decide +kernel
theorem c111tr_closed : every (GhostNGram.checkLocal c111M c111S 2) c111tr.values = true := by
  decide +kernel
theorem c111t_closed : every (GhostNGram.checkLocal c111M c111S 2) c111t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12481) c111tl c111tr (by decide +kernel) c111tl_closed c111tr_closed
noncomputable def c111 : VerifiedNonhalting4 := ⟨c111M,
  GhostNGram.check_neverHalts c111M c111S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c111t_closed)⟩
noncomputable def c112M : Machine 4 := unpackMachine4 1985451477
noncomputable def c112tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc10fc003c0cf0f3000c0c300cc00f0
noncomputable def c112tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f3f08033003cf020334c020c08cc2
noncomputable def c112t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c112tl c112tr
noncomputable def c112S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c112t⟩
theorem c112tl_closed : every (GhostNGram.checkLocal c112M c112S 1) c112tl.values = true := by
  decide +kernel
theorem c112tr_closed : every (GhostNGram.checkLocal c112M c112S 1) c112tr.values = true := by
  decide +kernel
theorem c112t_closed : every (GhostNGram.checkLocal c112M c112S 1) c112t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c112tl c112tr (by decide +kernel) c112tl_closed c112tr_closed
noncomputable def c112 : VerifiedNonhalting4 := ⟨c112M,
  GhostNGram.check_neverHalts c112M c112S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c112t_closed)⟩
noncomputable def c113M : Machine 4 := unpackMachine4 3265451477
noncomputable def c113tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3040010c0403c00c0c303cc033c
noncomputable def c113tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3c033003cf020008c020c08cc2
noncomputable def c113t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c113tl c113tr
noncomputable def c113S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c113t⟩
theorem c113tl_closed : every (GhostNGram.checkLocal c113M c113S 1) c113tl.values = true := by
  decide +kernel
theorem c113tr_closed : every (GhostNGram.checkLocal c113M c113S 1) c113tr.values = true := by
  decide +kernel
theorem c113t_closed : every (GhostNGram.checkLocal c113M c113S 1) c113t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c113tl c113tr (by decide +kernel) c113tl_closed c113tr_closed
noncomputable def c113 : VerifiedNonhalting4 := ⟨c113M,
  GhostNGram.check_neverHalts c113M c113S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c113t_closed)⟩
noncomputable def c114M : Machine 4 := unpackMachine4 5825451477
noncomputable def c114tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcf0003cc00f0303c0ccc33330000c03030cc0c0f330
noncomputable def c114tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf3340ccdc3334cccd0033700cd30cf000c1c0304c0cd
noncomputable def c114tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197436) c114tll c114tlr
noncomputable def c114trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc30cc0033300cc0c3330c0830c23c0080302c0c0b30c2
noncomputable def c114trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc30f0c03c030fc0c3c000f0f0cc00f3c03cf000f
noncomputable def c114tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52275) c114trl c114trr
noncomputable def c114t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12290) c114tl c114tr
noncomputable def c114S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xccc00), c114t⟩
theorem c114tll_closed : every (GhostNGram.checkLocal c114M c114S 2) c114tll.values = true := by
  decide +kernel
theorem c114tlr_closed : every (GhostNGram.checkLocal c114M c114S 2) c114tlr.values = true := by
  decide +kernel
theorem c114tl_closed : every (GhostNGram.checkLocal c114M c114S 2) c114tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197436) c114tll c114tlr (by decide +kernel) c114tll_closed c114tlr_closed
theorem c114trl_closed : every (GhostNGram.checkLocal c114M c114S 2) c114trl.values = true := by
  decide +kernel
theorem c114trr_closed : every (GhostNGram.checkLocal c114M c114S 2) c114trr.values = true := by
  decide +kernel
theorem c114tr_closed : every (GhostNGram.checkLocal c114M c114S 2) c114tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52275) c114trl c114trr (by decide +kernel) c114trl_closed c114trr_closed
theorem c114t_closed : every (GhostNGram.checkLocal c114M c114S 2) c114t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12290) c114tl c114tr (by decide +kernel) c114tl_closed c114tr_closed
noncomputable def c114 : VerifiedNonhalting4 := ⟨c114M,
  GhostNGram.check_neverHalts c114M c114S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c114t_closed)⟩
noncomputable def c115M : Machine 4 := unpackMachine4 8385451477
noncomputable def c115t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3c30f33083023c08033033433c0304f3000c0c3000f0c02
noncomputable def c115S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c115t⟩
theorem c115t_closed : every (GhostNGram.checkLocal c115M c115S 1) c115t.values = true := by
  decide +kernel
noncomputable def c115 : VerifiedNonhalting4 := ⟨c115M,
  GhostNGram.check_neverHalts c115M c115S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c115t_closed)⟩
noncomputable def c116M : Machine 4 := unpackMachine4 9665451477
noncomputable def c116t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3c033003cf02300830233080cd00040c100f003030c0f300cf0002
noncomputable def c116S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c116t⟩
theorem c116t_closed : every (GhostNGram.checkLocal c116M c116S 1) c116t.values = true := by
  decide +kernel
noncomputable def c116 : VerifiedNonhalting4 := ⟨c116M,
  GhostNGram.check_neverHalts c116M c116S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c116t_closed)⟩
noncomputable def c117M : Machine 4 := unpackMachine4 10945451477
noncomputable def c117t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30f00cc00f3c08c020c08cc2033433c0304f3000c0c3000f0002
noncomputable def c117S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c117t⟩
theorem c117t_closed : every (GhostNGram.checkLocal c117M c117S 1) c117t.values = true := by
  decide +kernel
noncomputable def c117 : VerifiedNonhalting4 := ⟨c117M,
  GhostNGram.check_neverHalts c117M c117S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c117t_closed)⟩
noncomputable def c118M : Machine 4 := unpackMachine4 12225451477
noncomputable def c118t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3c30f33083023c08033033433c0304f3000c0c3000f0c02
noncomputable def c118S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c118t⟩
theorem c118t_closed : every (GhostNGram.checkLocal c118M c118S 1) c118t.values = true := by
  decide +kernel
noncomputable def c118 : VerifiedNonhalting4 := ⟨c118M,
  GhostNGram.check_neverHalts c118M c118S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c118t_closed)⟩
noncomputable def c119M : Machine 4 := unpackMachine4 17345451477
noncomputable def c119t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfc33f33083023c08033033433c0304f3000c0c3000f0c02
noncomputable def c119S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c119t⟩
theorem c119t_closed : every (GhostNGram.checkLocal c119M c119S 1) c119t.values = true := by
  decide +kernel
noncomputable def c119 : VerifiedNonhalting4 := ⟨c119M,
  GhostNGram.check_neverHalts c119M c119S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c119t_closed)⟩
noncomputable def c120M : Machine 4 := unpackMachine4 18625451477
noncomputable def c120tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf0cdfc33430cd00cf000c1cc334c03cf00f3f030000c0f0300ccc0f03c
noncomputable def c120tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f03f00cffc03f0c3ccc03f3c0ff3033fc0cc0302cc00bf0020c3080c33
noncomputable def c120t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3277) c120tl c120tr
noncomputable def c120S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 7 3 2 0x3f3f30fc300), c120t⟩
theorem c120tl_closed : every (GhostNGram.checkLocal c120M c120S 2) c120tl.values = true := by
  decide +kernel
theorem c120tr_closed : every (GhostNGram.checkLocal c120M c120S 2) c120tr.values = true := by
  decide +kernel
theorem c120t_closed : every (GhostNGram.checkLocal c120M c120S 2) c120t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3277) c120tl c120tr (by decide +kernel) c120tl_closed c120tr_closed
noncomputable def c120 : VerifiedNonhalting4 := ⟨c120M,
  GhostNGram.check_neverHalts c120M c120S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c120t_closed)⟩
noncomputable def c121M : Machine 4 := unpackMachine4 21185451477
noncomputable def c121tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0433c03040f000c0c303cc003c
noncomputable def c121tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfc03300fccc230083023c08fc2
noncomputable def c121t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c121tl c121tr
noncomputable def c121S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c121t⟩
theorem c121tl_closed : every (GhostNGram.checkLocal c121M c121S 1) c121tl.values = true := by
  decide +kernel
theorem c121tr_closed : every (GhostNGram.checkLocal c121M c121S 1) c121tr.values = true := by
  decide +kernel
theorem c121t_closed : every (GhostNGram.checkLocal c121M c121S 1) c121t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c121tl c121tr (by decide +kernel) c121tl_closed c121tr_closed
noncomputable def c121 : VerifiedNonhalting4 := ⟨c121M,
  GhostNGram.check_neverHalts c121M c121S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c121t_closed)⟩
noncomputable def c122M : Machine 4 := unpackMachine4 22465451477
noncomputable def c122t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfc33f33083023c08033033433c0304f3000c0c3000f0c02
noncomputable def c122S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c122t⟩
theorem c122t_closed : every (GhostNGram.checkLocal c122M c122S 1) c122t.values = true := by
  decide +kernel
noncomputable def c122 : VerifiedNonhalting4 := ⟨c122M,
  GhostNGram.check_neverHalts c122M c122S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c122t_closed)⟩
noncomputable def c123M : Machine 4 := unpackMachine4 705451497
noncomputable def c123tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc1f00f0f03c00cf03330000c0f030fc0c0c03c
noncomputable def c123tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30f3cc0cff033030cc0ccdcc334f0cdfc3340302
noncomputable def c123t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12493) c123tl c123tr
noncomputable def c123S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 7 3 2 0x3f3f30fc300), c123t⟩
theorem c123tl_closed : every (GhostNGram.checkLocal c123M c123S 2) c123tl.values = true := by
  decide +kernel
theorem c123tr_closed : every (GhostNGram.checkLocal c123M c123S 2) c123tr.values = true := by
  decide +kernel
theorem c123t_closed : every (GhostNGram.checkLocal c123M c123S 2) c123t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12493) c123tl c123tr (by decide +kernel) c123tl_closed c123tr_closed
noncomputable def c123 : VerifiedNonhalting4 := ⟨c123M,
  GhostNGram.check_neverHalts c123M c123S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c123t_closed)⟩
noncomputable def c124M : Machine 4 := unpackMachine4 708667217
noncomputable def c124t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30e00cc3020f040cd00380f00fc033000c0c303cc00c1
noncomputable def c124S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c124t⟩
theorem c124t_closed : every (GhostNGram.checkLocal c124M c124S 1) c124t.values = true := by
  decide +kernel
noncomputable def c124 : VerifiedNonhalting4 := ⟨c124M,
  GhostNGram.check_neverHalts c124M c124S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c124t_closed)⟩
noncomputable def c125M : Machine 4 := unpackMachine4 718267237
noncomputable def c125t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc33003cc0ccd00c08030e0c03000c1000c0c0300ccc030c1
noncomputable def c125S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 2 3 2 0xc0), c125t⟩
theorem c125t_closed : every (GhostNGram.checkLocal c125M c125S 2) c125t.values = true := by
  decide +kernel
noncomputable def c125 : VerifiedNonhalting4 := ⟨c125M,
  GhostNGram.check_neverHalts c125M c125S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c125t_closed)⟩
noncomputable def c126M : Machine 4 := unpackMachine4 718267277
noncomputable def c126tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x304f3300c0303330000c030303c0c33330
noncomputable def c126tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30008cccd0f3340ccd0033700cd0c3370ccd
noncomputable def c126tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196801) c126tll c126tlr
noncomputable def c126tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xc03cc3c33003cf0c330c0cc0c33330cc0033c0c38c30e3003b030230c08000e00c3b0033
noncomputable def c126t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 770) c126tl c126tr
noncomputable def c126S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xccc00), c126t⟩
theorem c126tll_closed : every (GhostNGram.checkLocal c126M c126S 2) c126tll.values = true := by
  decide +kernel
theorem c126tlr_closed : every (GhostNGram.checkLocal c126M c126S 2) c126tlr.values = true := by
  decide +kernel
theorem c126tl_closed : every (GhostNGram.checkLocal c126M c126S 2) c126tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196801) c126tll c126tlr (by decide +kernel) c126tll_closed c126tlr_closed
theorem c126tr_closed : every (GhostNGram.checkLocal c126M c126S 2) c126tr.values = true := by
  decide +kernel
theorem c126t_closed : every (GhostNGram.checkLocal c126M c126S 2) c126t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 770) c126tl c126tr (by decide +kernel) c126tl_closed c126tr_closed
noncomputable def c126 : VerifiedNonhalting4 := ⟨c126M,
  GhostNGram.check_neverHalts c126M c126S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c126t_closed)⟩
noncomputable def c127M : Machine 4 := unpackMachine4 718267297
noncomputable def c127tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xf3370ccd33334c0cd0033700cd0333400c13ccc0300c0ccc000300c0c33030cccc300c1
noncomputable def c127tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x300f30f0cc00f3c30ccc033030cccc3330c38030ec0c38000ec0c08c302c00380033
noncomputable def c127t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 770) c127tl c127tr
noncomputable def c127S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xccc00), c127t⟩
theorem c127tl_closed : every (GhostNGram.checkLocal c127M c127S 2) c127tl.values = true := by
  decide +kernel
theorem c127tr_closed : every (GhostNGram.checkLocal c127M c127S 2) c127tr.values = true := by
  decide +kernel
theorem c127t_closed : every (GhostNGram.checkLocal c127M c127S 2) c127t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 770) c127tl c127tr (by decide +kernel) c127tl_closed c127tr_closed
noncomputable def c127 : VerifiedNonhalting4 := ⟨c127M,
  GhostNGram.check_neverHalts c127M c127S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c127t_closed)⟩
noncomputable def c128M : Machine 4 := unpackMachine4 718267337
noncomputable def c128t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3cc030200c380c330c03000c1000c03330000300ccd
noncomputable def c128S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 1 3 2 0x0), c128t⟩
theorem c128t_closed : every (GhostNGram.checkLocal c128M c128S 2) c128t.values = true := by
  decide +kernel
noncomputable def c128 : VerifiedNonhalting4 := ⟨c128M,
  GhostNGram.check_neverHalts c128M c128S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c128t_closed)⟩
noncomputable def c129M : Machine 4 := unpackMachine4 718267357
noncomputable def c129t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xf3000cc0c3300038000200c08030e0033400c1000343330000c030300c0300ccd
noncomputable def c129S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 1 3 2 0x0), c129t⟩
theorem c129t_closed : every (GhostNGram.checkLocal c129M c129S 2) c129t.values = true := by
  decide +kernel
noncomputable def c129 : VerifiedNonhalting4 := ⟨c129M,
  GhostNGram.check_neverHalts c129M c129S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c129t_closed)⟩
noncomputable def c130M : Machine 4 := unpackMachine4 718267377
noncomputable def c130t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc33003cc030e00c08000e000cc00c1003343330000c030300c0300ccd
noncomputable def c130S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 1 3 2 0x0), c130t⟩
theorem c130t_closed : every (GhostNGram.checkLocal c130M c130S 2) c130t.values = true := by
  decide +kernel
noncomputable def c130 : VerifiedNonhalting4 := ⟨c130M,
  GhostNGram.check_neverHalts c130M c130S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c130t_closed)⟩
noncomputable def c131M : Machine 4 := unpackMachine4 718267437
noncomputable def c131tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xf3370ccd3333430cd0033700cd0333400c13ccc0303c0ccc000300c0c0f030cccc300c1
noncomputable def c131tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x300f30f0cc00f3c30cf0033030cccc3330c38030ec0c38000ec0c08c302300380033
noncomputable def c131t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 770) c131tl c131tr
noncomputable def c131S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xccc00), c131t⟩
theorem c131tl_closed : every (GhostNGram.checkLocal c131M c131S 2) c131tl.values = true := by
  decide +kernel
theorem c131tr_closed : every (GhostNGram.checkLocal c131M c131S 2) c131tr.values = true := by
  decide +kernel
theorem c131t_closed : every (GhostNGram.checkLocal c131M c131S 2) c131t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 770) c131tl c131tr (by decide +kernel) c131tl_closed c131tr_closed
noncomputable def c131 : VerifiedNonhalting4 := ⟨c131M,
  GhostNGram.check_neverHalts c131M c131S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c131t_closed)⟩
noncomputable def c132M : Machine 4 := unpackMachine4 718267457
noncomputable def c132tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c004f3300c0f03330000c03030cc0c33330
noncomputable def c132tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf3370ccd33334c0cdc030400cdc03340ccd
noncomputable def c132tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 193) c132tll c132tlr
noncomputable def c132tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xc03cc3c33003cf0c33300cc0c33330ccc30e00c3b030ec003b030230c08000e0c0380033
noncomputable def c132t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 770) c132tl c132tr
noncomputable def c132S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xccc00), c132t⟩
theorem c132tll_closed : every (GhostNGram.checkLocal c132M c132S 2) c132tll.values = true := by
  decide +kernel
theorem c132tlr_closed : every (GhostNGram.checkLocal c132M c132S 2) c132tlr.values = true := by
  decide +kernel
theorem c132tl_closed : every (GhostNGram.checkLocal c132M c132S 2) c132tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 193) c132tll c132tlr (by decide +kernel) c132tll_closed c132tlr_closed
theorem c132tr_closed : every (GhostNGram.checkLocal c132M c132S 2) c132tr.values = true := by
  decide +kernel
theorem c132t_closed : every (GhostNGram.checkLocal c132M c132S 2) c132t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 770) c132tl c132tr (by decide +kernel) c132tl_closed c132tr_closed
noncomputable def c132 : VerifiedNonhalting4 := ⟨c132M,
  GhostNGram.check_neverHalts c132M c132S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c132t_closed)⟩
noncomputable def c133M : Machine 4 := unpackMachine4 718267497
noncomputable def c133tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3f3370ccdf3334f0cd0033700cd0333400c1fccc0303c0ccc000300c0c3f030cccc300c1
noncomputable def c133tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xc03ccfc33003cf0c333c0cc0c33f30cc0033c0c3bc30ef003b0302f0c08000e00c3b0033
noncomputable def c133t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 770) c133tl c133tr
noncomputable def c133S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 5 3 2 0xf0fcc00), c133t⟩
theorem c133tl_closed : every (GhostNGram.checkLocal c133M c133S 2) c133tl.values = true := by
  decide +kernel
theorem c133tr_closed : every (GhostNGram.checkLocal c133M c133S 2) c133tr.values = true := by
  decide +kernel
theorem c133t_closed : every (GhostNGram.checkLocal c133M c133S 2) c133t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 770) c133tl c133tr (by decide +kernel) c133tl_closed c133tr_closed
noncomputable def c133 : VerifiedNonhalting4 := ⟨c133M,
  GhostNGram.check_neverHalts c133M c133S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c133t_closed)⟩
noncomputable def c134M : Machine 4 := unpackMachine4 718267537
noncomputable def c134tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33fc03ff000fc0c3f003fc00fc00ff0000c033300fcc0303c
noncomputable def c134tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f303fcc0f0e030cc00f300c080f02003040fc103334030e
noncomputable def c134t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16380) c134tl c134tr
noncomputable def c134S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcf0fc300), (unpackWindows 1 3 2 0x0), c134t⟩
theorem c134tl_closed : every (GhostNGram.checkLocal c134M c134S 2) c134tl.values = true := by
  decide +kernel
theorem c134tr_closed : every (GhostNGram.checkLocal c134M c134S 2) c134tr.values = true := by
  decide +kernel
theorem c134t_closed : every (GhostNGram.checkLocal c134M c134S 2) c134t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16380) c134tl c134tr (by decide +kernel) c134tl_closed c134tr_closed
noncomputable def c134 : VerifiedNonhalting4 := ⟨c134M,
  GhostNGram.check_neverHalts c134M c134S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c134t_closed)⟩
noncomputable def c135M : Machine 4 := unpackMachine4 718267557
noncomputable def c135t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc33003cc030e00c08000e000cc00c1003343330000c030300c0f00ccd
noncomputable def c135S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 1 3 2 0x0), c135t⟩
theorem c135t_closed : every (GhostNGram.checkLocal c135M c135S 2) c135t.values = true := by
  decide +kernel
noncomputable def c135 : VerifiedNonhalting4 := ⟨c135M,
  GhostNGram.check_neverHalts c135M c135S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c135t_closed)⟩
noncomputable def c136M : Machine 4 := unpackMachine4 740667237
noncomputable def c136t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xfe030cc03020333403cd00cf8300c003043330000c0c0300c3c030c1
noncomputable def c136S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 2 3 2 0xc0), c136t⟩
theorem c136t_closed : every (GhostNGram.checkLocal c136M c136S 2) c136t.values = true := by
  decide +kernel
noncomputable def c136 : VerifiedNonhalting4 := ⟨c136M,
  GhostNGram.check_neverHalts c136M c136S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c136t_closed)⟩
noncomputable def c137M : Machine 4 := unpackMachine4 740667297
noncomputable def c137tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x300c3ccc030f0cc3c03330000c03030cc0c33330
noncomputable def c137tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf3370ccd33334c0cdc030400cdc03340ccd
noncomputable def c137tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 193) c137tll c137tlr
noncomputable def c137trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcf8003ec00fb0302c0f34c3cd00c08c302
noncomputable def c137trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf0cf0c33330ccc03330cf800fec03f80c33
noncomputable def c137tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197438) c137trl c137trr
noncomputable def c137t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 973) c137tl c137tr
noncomputable def c137S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xccc00), c137t⟩
theorem c137tll_closed : every (GhostNGram.checkLocal c137M c137S 2) c137tll.values = true := by
  decide +kernel
theorem c137tlr_closed : every (GhostNGram.checkLocal c137M c137S 2) c137tlr.values = true := by
  decide +kernel
theorem c137tl_closed : every (GhostNGram.checkLocal c137M c137S 2) c137tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 193) c137tll c137tlr (by decide +kernel) c137tll_closed c137tlr_closed
theorem c137trl_closed : every (GhostNGram.checkLocal c137M c137S 2) c137trl.values = true := by
  decide +kernel
theorem c137trr_closed : every (GhostNGram.checkLocal c137M c137S 2) c137trr.values = true := by
  decide +kernel
theorem c137tr_closed : every (GhostNGram.checkLocal c137M c137S 2) c137tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197438) c137trl c137trr (by decide +kernel) c137trl_closed c137trr_closed
theorem c137t_closed : every (GhostNGram.checkLocal c137M c137S 2) c137t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 973) c137tl c137tr (by decide +kernel) c137tl_closed c137tr_closed
noncomputable def c137 : VerifiedNonhalting4 := ⟨c137M,
  GhostNGram.check_neverHalts c137M c137S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c137t_closed)⟩
noncomputable def c138M : Machine 4 := unpackMachine4 740667497
noncomputable def c138tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x330f0cccc3f3300c3c3f030000c03030cc0c03330
noncomputable def c138tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3cccd3c3340ccdc333700cd0030700c100337c0cd
noncomputable def c138tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12348) c138tll c138tlr
noncomputable def c138trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c03ef0c08003ec00f8030200f3703cdf0f370302
noncomputable def c138trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfc33030cf0c33f30cf00fec0cfbc33e003f8f033
noncomputable def c138tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 830) c138trl c138trr
noncomputable def c138t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64717) c138tl c138tr
noncomputable def c138S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 5 3 2 0xf0fcc00), c138t⟩
theorem c138tll_closed : every (GhostNGram.checkLocal c138M c138S 2) c138tll.values = true := by
  decide +kernel
theorem c138tlr_closed : every (GhostNGram.checkLocal c138M c138S 2) c138tlr.values = true := by
  decide +kernel
theorem c138tl_closed : every (GhostNGram.checkLocal c138M c138S 2) c138tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12348) c138tll c138tlr (by decide +kernel) c138tll_closed c138tlr_closed
theorem c138trl_closed : every (GhostNGram.checkLocal c138M c138S 2) c138trl.values = true := by
  decide +kernel
theorem c138trr_closed : every (GhostNGram.checkLocal c138M c138S 2) c138trr.values = true := by
  decide +kernel
theorem c138tr_closed : every (GhostNGram.checkLocal c138M c138S 2) c138tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 830) c138trl c138trr (by decide +kernel) c138trl_closed c138trr_closed
theorem c138t_closed : every (GhostNGram.checkLocal c138M c138S 2) c138t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64717) c138tl c138tr (by decide +kernel) c138tl_closed c138tr_closed
noncomputable def c138 : VerifiedNonhalting4 := ⟨c138M,
  GhostNGram.check_neverHalts c138M c138S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c138t_closed)⟩
noncomputable def c139M : Machine 4 := unpackMachine4 8427067217
noncomputable def c139t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3c30f0cf8cc200f80330c080cd3008f3000c0c300304f02
noncomputable def c139S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c139t⟩
theorem c139t_closed : every (GhostNGram.checkLocal c139M c139S 1) c139t.values = true := by
  decide +kernel
noncomputable def c139 : VerifiedNonhalting4 := ⟨c139M,
  GhostNGram.check_neverHalts c139M c139S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c139t_closed)⟩
noncomputable def c140M : Machine 4 := unpackMachine4 21227067217
noncomputable def c140tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30083c103340f000c0c303cc00c1
noncomputable def c140tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfc03300fc03e3c08cc23f0833e
noncomputable def c140t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 770) c140tl c140tr
noncomputable def c140S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c140t⟩
theorem c140tl_closed : every (GhostNGram.checkLocal c140M c140S 1) c140tl.values = true := by
  decide +kernel
theorem c140tr_closed : every (GhostNGram.checkLocal c140M c140S 1) c140tr.values = true := by
  decide +kernel
theorem c140t_closed : every (GhostNGram.checkLocal c140M c140S 1) c140t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 770) c140tl c140tr (by decide +kernel) c140tl_closed c140tr_closed
noncomputable def c140 : VerifiedNonhalting4 := ⟨c140M,
  GhostNGram.check_neverHalts c140M c140S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c140t_closed)⟩
noncomputable def c141M : Machine 4 := unpackMachine4 750267237
noncomputable def c141tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xccd00304f0c1fc304f00c000c3c0300ccc3f00c
noncomputable def c141tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc3cc30f33c3cff33e00cf8333e3ccf80c33
noncomputable def c141t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 770) c141tl c141tr
noncomputable def c141S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xfcf0c0), c141t⟩
theorem c141tl_closed : every (GhostNGram.checkLocal c141M c141S 2) c141tl.values = true := by
  decide +kernel
theorem c141tr_closed : every (GhostNGram.checkLocal c141M c141S 2) c141tr.values = true := by
  decide +kernel
theorem c141t_closed : every (GhostNGram.checkLocal c141M c141S 2) c141t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 770) c141tl c141tr (by decide +kernel) c141tl_closed c141tr_closed
noncomputable def c141 : VerifiedNonhalting4 := ⟨c141M,
  GhostNGram.check_neverHalts c141M c141S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c141t_closed)⟩
noncomputable def c142M : Machine 4 := unpackMachine4 750267277
noncomputable def c142tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf0cd0030430cdcc3343330000c0f030fc0c0f00c
noncomputable def c142tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30f3cc0ccf033030cfc03ef00080302300f8033e
noncomputable def c142t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3277) c142tl c142tr
noncomputable def c142S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 6 3 2 0x3f30fc300), c142t⟩
theorem c142tl_closed : every (GhostNGram.checkLocal c142M c142S 2) c142tl.values = true := by
  decide +kernel
theorem c142tr_closed : every (GhostNGram.checkLocal c142M c142S 2) c142tr.values = true := by
  decide +kernel
theorem c142t_closed : every (GhostNGram.checkLocal c142M c142S 2) c142t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3277) c142tl c142tr (by decide +kernel) c142tl_closed c142tr_closed
noncomputable def c142 : VerifiedNonhalting4 := ⟨c142M,
  GhostNGram.check_neverHalts c142M c142S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c142t_closed)⟩
noncomputable def c143M : Machine 4 := unpackMachine4 750267297
noncomputable def c143tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc0307f3303c03000c10ccc33330000c330303c0c0f330
noncomputable def c143tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3f337cccd0f3373ccd033370ccdf033430cdcc334cccd
noncomputable def c143tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49357) c143tll c143tlr
noncomputable def c143trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf00cf033e30cfbc33ec00f8c03ec0c08c302f0c08033e
noncomputable def c143trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcc3cf3c333f0cc30f3330cfcc33cc0cc0c33c30cc3c33
noncomputable def c143tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12339) c143trl c143trr
noncomputable def c143t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 770) c143tl c143tr
noncomputable def c143S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 7 3 2 0xfcc3f0cc00), c143t⟩
theorem c143tll_closed : every (GhostNGram.checkLocal c143M c143S 2) c143tll.values = true := by
  decide +kernel
theorem c143tlr_closed : every (GhostNGram.checkLocal c143M c143S 2) c143tlr.values = true := by
  decide +kernel
theorem c143tl_closed : every (GhostNGram.checkLocal c143M c143S 2) c143tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49357) c143tll c143tlr (by decide +kernel) c143tll_closed c143tlr_closed
theorem c143trl_closed : every (GhostNGram.checkLocal c143M c143S 2) c143trl.values = true := by
  decide +kernel
theorem c143trr_closed : every (GhostNGram.checkLocal c143M c143S 2) c143trr.values = true := by
  decide +kernel
theorem c143tr_closed : every (GhostNGram.checkLocal c143M c143S 2) c143tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12339) c143trl c143trr (by decide +kernel) c143trl_closed c143trr_closed
theorem c143t_closed : every (GhostNGram.checkLocal c143M c143S 2) c143t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 770) c143tl c143tr (by decide +kernel) c143tl_closed c143tr_closed
noncomputable def c143 : VerifiedNonhalting4 := ⟨c143M,
  GhostNGram.check_neverHalts c143M c143S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c143t_closed)⟩
noncomputable def c144M : Machine 4 := unpackMachine4 750267337
noncomputable def c144t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc330c3cc0ccd00c08033e0c030f00c000c033300003000c1
noncomputable def c144S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 2 3 2 0xc0), c144t⟩
theorem c144t_closed : every (GhostNGram.checkLocal c144M c144S 2) c144t.values = true := by
  decide +kernel
noncomputable def c144 : VerifiedNonhalting4 := ⟨c144M,
  GhostNGram.check_neverHalts c144M c144S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c144t_closed)⟩
noncomputable def c145M : Machine 4 := unpackMachine4 750267357
noncomputable def c145tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x330cd0c037300d0c334f00c000c0f0300ccc000c1
noncomputable def c145tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc3cf3033030cc033e300080302300f83033
noncomputable def c145t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3277) c145tl c145tr
noncomputable def c145S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xcc3300), c145t⟩
theorem c145tl_closed : every (GhostNGram.checkLocal c145M c145S 2) c145tl.values = true := by
  decide +kernel
theorem c145tr_closed : every (GhostNGram.checkLocal c145M c145S 2) c145tr.values = true := by
  decide +kernel
theorem c145t_closed : every (GhostNGram.checkLocal c145M c145S 2) c145t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3277) c145tl c145tr (by decide +kernel) c145tl_closed c145tr_closed
noncomputable def c145 : VerifiedNonhalting4 := ⟨c145M,
  GhostNGram.check_neverHalts c145M c145S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c145t_closed)⟩
noncomputable def c146M : Machine 4 := unpackMachine4 750267377
noncomputable def c146tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x333430cdcc334f0cd0ccc0f00c000c0f030fc0c000c1
noncomputable def c146tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30f3cc0ccf033030cf303e300fbc03e0c0f8033e
noncomputable def c146t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 770) c146tl c146tr
noncomputable def c146S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 6 3 2 0x3f30fc300), c146t⟩
theorem c146tl_closed : every (GhostNGram.checkLocal c146M c146S 2) c146tl.values = true := by
  decide +kernel
theorem c146tr_closed : every (GhostNGram.checkLocal c146M c146S 2) c146tr.values = true := by
  decide +kernel
theorem c146t_closed : every (GhostNGram.checkLocal c146M c146S 2) c146t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 770) c146tl c146tr (by decide +kernel) c146tl_closed c146tr_closed
noncomputable def c146 : VerifiedNonhalting4 := ⟨c146M,
  GhostNGram.check_neverHalts c146M c146S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c146t_closed)⟩
noncomputable def c147M : Machine 4 := unpackMachine4 750267437
noncomputable def c147tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcc33400c10c3343330000c0f030fc0c0f03c
noncomputable def c147tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc3cf3033030cfc03e033340302300f8033e
noncomputable def c147t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61645) c147tl c147tr
noncomputable def c147S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 6 3 2 0x3f30fc300), c147t⟩
theorem c147tl_closed : every (GhostNGram.checkLocal c147M c147S 2) c147tl.values = true := by
  decide +kernel
theorem c147tr_closed : every (GhostNGram.checkLocal c147M c147S 2) c147tr.values = true := by
  decide +kernel
theorem c147t_closed : every (GhostNGram.checkLocal c147M c147S 2) c147t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61645) c147tl c147tr (by decide +kernel) c147tl_closed c147tr_closed
noncomputable def c147 : VerifiedNonhalting4 := ⟨c147M,
  GhostNGram.check_neverHalts c147M c147S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c147t_closed)⟩
noncomputable def c148M : Machine 4 := unpackMachine4 750267457
noncomputable def c148tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf0cdfc33400c10c33730cd0ccc0f03c000c0f030fc0c3f001
noncomputable def c148tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc3cf3033fc0cc0c333c0fbf03e00c08c03ef00f8033e
noncomputable def c148t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3277) c148tl c148tr
noncomputable def c148S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 7 3 2 0x3f3f30fc300), c148t⟩
theorem c148tl_closed : every (GhostNGram.checkLocal c148M c148S 2) c148tl.values = true := by
  decide +kernel
theorem c148tr_closed : every (GhostNGram.checkLocal c148M c148S 2) c148tr.values = true := by
  decide +kernel
theorem c148t_closed : every (GhostNGram.checkLocal c148M c148S 2) c148t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3277) c148tl c148tr (by decide +kernel) c148tl_closed c148tr_closed
noncomputable def c148 : VerifiedNonhalting4 := ⟨c148M,
  GhostNGram.check_neverHalts c148M c148S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c148t_closed)⟩
noncomputable def c149M : Machine 4 := unpackMachine4 750267497
noncomputable def c149tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf0cd0030430cdcc3343330000c0f030fc0c0f03c
noncomputable def c149tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30f3cc0cff033030cfc03e033340302300f8033e
noncomputable def c149t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258253) c149tl c149tr
noncomputable def c149S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 7 3 2 0x3f3f30fc300), c149t⟩
theorem c149tl_closed : every (GhostNGram.checkLocal c149M c149S 2) c149tl.values = true := by
  decide +kernel
theorem c149tr_closed : every (GhostNGram.checkLocal c149M c149S 2) c149tr.values = true := by
  decide +kernel
theorem c149t_closed : every (GhostNGram.checkLocal c149M c149S 2) c149t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258253) c149tl c149tr (by decide +kernel) c149tl_closed c149tr_closed
noncomputable def c149 : VerifiedNonhalting4 := ⟨c149M,
  GhostNGram.check_neverHalts c149M c149S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c149t_closed)⟩
noncomputable def c150M : Machine 4 := unpackMachine4 750267537
noncomputable def c150tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3ff03ffc00ff033fc3cff0f03c0c3f03f30000c0333003fc0f0fc
noncomputable def c150tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33f30ffcc0f3e030cc30f300c080f02003040fc103334033e
noncomputable def c150t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65532) c150tl c150tr
noncomputable def c150S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcf0fc300), (unpackWindows 2 3 2 0xc0), c150t⟩
theorem c150tl_closed : every (GhostNGram.checkLocal c150M c150S 2) c150tl.values = true := by
  decide +kernel
theorem c150tr_closed : every (GhostNGram.checkLocal c150M c150S 2) c150tr.values = true := by
  decide +kernel
theorem c150t_closed : every (GhostNGram.checkLocal c150M c150S 2) c150t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65532) c150tl c150tr (by decide +kernel) c150tl_closed c150tr_closed
noncomputable def c150 : VerifiedNonhalting4 := ⟨c150M,
  GhostNGram.check_neverHalts c150M c150S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c150t_closed)⟩
noncomputable def c151M : Machine 4 := unpackMachine4 750267557
noncomputable def c151t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x30cc30f300cf80302300fb3033cc33400c10c3343330000c0f0303c0f00ccd
noncomputable def c151S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xcc3300), c151t⟩
theorem c151t_closed : every (GhostNGram.checkLocal c151M c151S 2) c151t.values = true := by
  decide +kernel
noncomputable def c151 : VerifiedNonhalting4 := ⟨c151M,
  GhostNGram.check_neverHalts c151M c151S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c151t_closed)⟩
noncomputable def c152M : Machine 4 := unpackMachine4 766267237
noncomputable def c152tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf0cc3c33f0303333000c303030c0f30
noncomputable def c152tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cc33e00cc3023304fc1033403e
noncomputable def c152t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c152tl c152tr
noncomputable def c152S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c152t⟩
theorem c152tl_closed : every (GhostNGram.checkLocal c152M c152S 1) c152tl.values = true := by
  decide +kernel
theorem c152tr_closed : every (GhostNGram.checkLocal c152M c152S 1) c152tr.values = true := by
  decide +kernel
theorem c152t_closed : every (GhostNGram.checkLocal c152M c152S 1) c152t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c152tl c152tr (by decide +kernel) c152tl_closed c152tr_closed
noncomputable def c152 : VerifiedNonhalting4 := ⟨c152M,
  GhostNGram.check_neverHalts c152M c152S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c152t_closed)⟩
noncomputable def c153M : Machine 4 := unpackMachine4 766267297
noncomputable def c153t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xcf3030ccc0f300cf80302c00f8c03330334330c003043330000c33030cc0300ccd
noncomputable def c153S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xcc3300), c153t⟩
theorem c153t_closed : every (GhostNGram.checkLocal c153M c153S 2) c153t.values = true := by
  decide +kernel
noncomputable def c153 : VerifiedNonhalting4 := ⟨c153M,
  GhostNGram.check_neverHalts c153M c153S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c153t_closed)⟩
noncomputable def c154M : Machine 4 := unpackMachine4 766267497
noncomputable def c154tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc33400c13c337f03c000c3f0300ccc0333c
noncomputable def c154tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33ccf0f3fc3cff03300c0bc03e00cf80c33
noncomputable def c154t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3277) c154tl c154tr
noncomputable def c154S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xfcf0c0), c154t⟩
theorem c154tl_closed : every (GhostNGram.checkLocal c154M c154S 2) c154tl.values = true := by
  decide +kernel
theorem c154tr_closed : every (GhostNGram.checkLocal c154M c154S 2) c154tr.values = true := by
  decide +kernel
theorem c154t_closed : every (GhostNGram.checkLocal c154M c154S 2) c154t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3277) c154tl c154tr (by decide +kernel) c154tl_closed c154tr_closed
noncomputable def c154 : VerifiedNonhalting4 := ⟨c154M,
  GhostNGram.check_neverHalts c154M c154S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c154t_closed)⟩
noncomputable def c155M : Machine 4 := unpackMachine4 1985475217
noncomputable def c155t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf0c3c3020f040cd00cc0f00fc033000c0c303cc00c1
noncomputable def c155S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c155t⟩
theorem c155t_closed : every (GhostNGram.checkLocal c155M c155S 1) c155t.values = true := by
  decide +kernel
noncomputable def c155 : VerifiedNonhalting4 := ⟨c155M,
  GhostNGram.check_neverHalts c155M c155S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c155t_closed)⟩
noncomputable def c156M : Machine 4 := unpackMachine4 3265475217
noncomputable def c156t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c30f000830200cc3010304f3000c0c3000040cd
noncomputable def c156S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c156t⟩
theorem c156t_closed : every (GhostNGram.checkLocal c156M c156S 1) c156t.values = true := by
  decide +kernel
noncomputable def c156 : VerifiedNonhalting4 := ⟨c156M,
  GhostNGram.check_neverHalts c156M c156S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c156t_closed)⟩
noncomputable def c157M : Machine 4 := unpackMachine4 4548675217
noncomputable def c157t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x30f0033c0c3300308000e00ccc0ccd00f3430f0000c03330003040302
noncomputable def c157S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 1 3 2 0x0), c157t⟩
theorem c157t_closed : every (GhostNGram.checkLocal c157M c157S 2) c157t.values = true := by
  decide +kernel
noncomputable def c157 : VerifiedNonhalting4 := ⟨c157M,
  GhostNGram.check_neverHalts c157M c157S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c157t_closed)⟩
noncomputable def c158M : Machine 4 := unpackMachine4 4551875217
noncomputable def c158tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cd0c040c10334cf000c0c303cc0001
noncomputable def c158tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf0ccc00f0c3c30e0c080c20038033
noncomputable def c158t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 2) c158tl c158tr
noncomputable def c158S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c158t⟩
theorem c158tl_closed : every (GhostNGram.checkLocal c158M c158S 1) c158tl.values = true := by
  decide +kernel
theorem c158tr_closed : every (GhostNGram.checkLocal c158M c158S 1) c158tr.values = true := by
  decide +kernel
theorem c158t_closed : every (GhostNGram.checkLocal c158M c158S 1) c158t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 2) c158tl c158tr (by decide +kernel) c158tl_closed c158tr_closed
noncomputable def c158 : VerifiedNonhalting4 := ⟨c158M,
  GhostNGram.check_neverHalts c158M c158S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c158t_closed)⟩
noncomputable def c159M : Machine 4 := unpackMachine4 4558275217
noncomputable def c159tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x2003340ccd00f3430f0000c030300ccc000c1
noncomputable def c159tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33c000f00c3c0c3300308000e000cc0333
noncomputable def c159t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 770) c159tl c159tr
noncomputable def c159S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 1 3 2 0x0), c159t⟩
theorem c159tl_closed : every (GhostNGram.checkLocal c159M c159S 2) c159tl.values = true := by
  decide +kernel
theorem c159tr_closed : every (GhostNGram.checkLocal c159M c159S 2) c159tr.values = true := by
  decide +kernel
theorem c159t_closed : every (GhostNGram.checkLocal c159M c159S 2) c159t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 770) c159tl c159tr (by decide +kernel) c159tl_closed c159tr_closed
noncomputable def c159 : VerifiedNonhalting4 := ⟨c159M,
  GhostNGram.check_neverHalts c159M c159S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c159t_closed)⟩
noncomputable def c160M : Machine 4 := unpackMachine4 4580675217
noncomputable def c160tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x80cd0f34cf000c0c303cc00c1
noncomputable def c160tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c00f0c3c033030803e0cf8333
noncomputable def c160t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 770) c160tl c160tr
noncomputable def c160S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c160t⟩
theorem c160tl_closed : every (GhostNGram.checkLocal c160M c160S 1) c160tl.values = true := by
  decide +kernel
theorem c160tr_closed : every (GhostNGram.checkLocal c160M c160S 1) c160tr.values = true := by
  decide +kernel
theorem c160t_closed : every (GhostNGram.checkLocal c160M c160S 1) c160t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 770) c160tl c160tr (by decide +kernel) c160tl_closed c160tr_closed
noncomputable def c160 : VerifiedNonhalting4 := ⟨c160M,
  GhostNGram.check_neverHalts c160M c160S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c160t_closed)⟩
noncomputable def c161M : Machine 4 := unpackMachine4 4583875217
noncomputable def c161tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf340c133040cd33c0c0100c0c303cc0f01
noncomputable def c161tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf0ccc00f0c3c33e0c080c200f8033
noncomputable def c161t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 2) c161tl c161tr
noncomputable def c161S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c161t⟩
theorem c161tl_closed : every (GhostNGram.checkLocal c161M c161S 1) c161tl.values = true := by
  decide +kernel
theorem c161tr_closed : every (GhostNGram.checkLocal c161M c161S 1) c161tr.values = true := by
  decide +kernel
theorem c161t_closed : every (GhostNGram.checkLocal c161M c161S 1) c161t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 2) c161tl c161tr (by decide +kernel) c161tl_closed c161tr_closed
noncomputable def c161 : VerifiedNonhalting4 := ⟨c161M,
  GhostNGram.check_neverHalts c161M c161S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c161t_closed)⟩
noncomputable def c162M : Machine 4 := unpackMachine4 4590275217
noncomputable def c162tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc030400cd0c3c330f0003043330cccc33030000c030303c0c0f330
noncomputable def c162tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x2c000803cdc0f34c3cdc3334cccd3033430cd033343ccd
noncomputable def c162tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196813) c162tll c162tlr
noncomputable def c162trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc30cccc33300cc3033030cc003e000cc00c2c0c08c302c030b0033
noncomputable def c162trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xcfc033c030fc0c3cc30f0003f000f00ccf033330cccc00f
noncomputable def c162tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15411) c162trl c162trr
noncomputable def c162t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 770) c162tl c162tr
noncomputable def c162S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xccc00), c162t⟩
theorem c162tll_closed : every (GhostNGram.checkLocal c162M c162S 2) c162tll.values = true := by
  decide +kernel
theorem c162tlr_closed : every (GhostNGram.checkLocal c162M c162S 2) c162tlr.values = true := by
  decide +kernel
theorem c162tl_closed : every (GhostNGram.checkLocal c162M c162S 2) c162tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196813) c162tll c162tlr (by decide +kernel) c162tll_closed c162tlr_closed
theorem c162trl_closed : every (GhostNGram.checkLocal c162M c162S 2) c162trl.values = true := by
  decide +kernel
theorem c162trr_closed : every (GhostNGram.checkLocal c162M c162S 2) c162trr.values = true := by
  decide +kernel
theorem c162tr_closed : every (GhostNGram.checkLocal c162M c162S 2) c162tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15411) c162trl c162trr (by decide +kernel) c162trl_closed c162trr_closed
theorem c162t_closed : every (GhostNGram.checkLocal c162M c162S 2) c162t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 770) c162tl c162tr (by decide +kernel) c162tl_closed c162tr_closed
noncomputable def c162 : VerifiedNonhalting4 := ⟨c162M,
  GhostNGram.check_neverHalts c162M c162S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c162t_closed)⟩
noncomputable def c163M : Machine 4 := unpackMachine4 5825475277
noncomputable def c163tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3030cf0f3c0f3000c0c30f0c3f30
noncomputable def c163tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f343cdcf370cd03070c10334ccd
noncomputable def c163tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3852) c163tll c163tlr
noncomputable def c163tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc33f30f033f00f03cc00f0c3c333c0ccc33c308302cc08f0200ccf33
noncomputable def c163t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12290) c163tl c163tr
noncomputable def c163S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c163t⟩
theorem c163tll_closed : every (GhostNGram.checkLocal c163M c163S 1) c163tll.values = true := by
  decide +kernel
theorem c163tlr_closed : every (GhostNGram.checkLocal c163M c163S 1) c163tlr.values = true := by
  decide +kernel
theorem c163tl_closed : every (GhostNGram.checkLocal c163M c163S 1) c163tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3852) c163tll c163tlr (by decide +kernel) c163tll_closed c163tlr_closed
theorem c163tr_closed : every (GhostNGram.checkLocal c163M c163S 1) c163tr.values = true := by
  decide +kernel
theorem c163t_closed : every (GhostNGram.checkLocal c163M c163S 1) c163t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12290) c163tl c163tr (by decide +kernel) c163tl_closed c163tr_closed
noncomputable def c163 : VerifiedNonhalting4 := ⟨c163M,
  GhostNGram.check_neverHalts c163M c163S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c163t_closed)⟩
noncomputable def c164M : Machine 4 := unpackMachine4 5825475477
noncomputable def c164tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cf0cf030f0f3000c0c30f0c3f30
noncomputable def c164tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0b3cdf008ccdc3040cdc3343cd
noncomputable def c164tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c164tll c164tlr
noncomputable def c164trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xccccc330ccc0333c0bf02f30b033
noncomputable def c164trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33f30f3c3cc0fc3cc00fc03c30f
noncomputable def c164tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 243) c164trl c164trr
noncomputable def c164t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13058) c164tl c164tr
noncomputable def c164S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c164t⟩
theorem c164tll_closed : every (GhostNGram.checkLocal c164M c164S 1) c164tll.values = true := by
  decide +kernel
theorem c164tlr_closed : every (GhostNGram.checkLocal c164M c164S 1) c164tlr.values = true := by
  decide +kernel
theorem c164tl_closed : every (GhostNGram.checkLocal c164M c164S 1) c164tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c164tll c164tlr (by decide +kernel) c164tll_closed c164tlr_closed
theorem c164trl_closed : every (GhostNGram.checkLocal c164M c164S 1) c164trl.values = true := by
  decide +kernel
theorem c164trr_closed : every (GhostNGram.checkLocal c164M c164S 1) c164trr.values = true := by
  decide +kernel
theorem c164tr_closed : every (GhostNGram.checkLocal c164M c164S 1) c164tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 243) c164trl c164trr (by decide +kernel) c164trl_closed c164trr_closed
theorem c164t_closed : every (GhostNGram.checkLocal c164M c164S 1) c164t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13058) c164tl c164tr (by decide +kernel) c164tl_closed c164tr_closed
noncomputable def c164 : VerifiedNonhalting4 := ⟨c164M,
  GhostNGram.check_neverHalts c164M c164S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c164t_closed)⟩
noncomputable def c165M : Machine 4 := unpackMachine4 14785475277
noncomputable def c165tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcf34ccd0f340cd03070c1c334c0c33c3cf03cc003030c3c30fcc0f0c
noncomputable def c165tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30ffccfc0ffc0fcf3300fc33fc0cf0c200cf302c0083023c08c33
noncomputable def c165t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c165tl c165tr
noncomputable def c165S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c165t⟩
theorem c165tl_closed : every (GhostNGram.checkLocal c165M c165S 1) c165tl.values = true := by
  decide +kernel
theorem c165tr_closed : every (GhostNGram.checkLocal c165M c165S 1) c165tr.values = true := by
  decide +kernel
theorem c165t_closed : every (GhostNGram.checkLocal c165M c165S 1) c165t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c165tl c165tr (by decide +kernel) c165tl_closed c165tr_closed
noncomputable def c165 : VerifiedNonhalting4 := ⟨c165M,
  GhostNGram.check_neverHalts c165M c165S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c165t_closed)⟩
noncomputable def c166M : Machine 4 := unpackMachine4 14785475477
noncomputable def c166tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30f0cf0f3c0f3000c0c30f0c3f30
noncomputable def c166tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f343cdcf370cd03070c10334ccd
noncomputable def c166tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3900) c166tll c166tlr
noncomputable def c166tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3fcf3f03fc33fc0fcc3fccfcc3300cf033fc08302cc08f02f30803f
noncomputable def c166t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c166tl c166tr
noncomputable def c166S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c166t⟩
theorem c166tll_closed : every (GhostNGram.checkLocal c166M c166S 1) c166tll.values = true := by
  decide +kernel
theorem c166tlr_closed : every (GhostNGram.checkLocal c166M c166S 1) c166tlr.values = true := by
  decide +kernel
theorem c166tl_closed : every (GhostNGram.checkLocal c166M c166S 1) c166tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3900) c166tll c166tlr (by decide +kernel) c166tll_closed c166tlr_closed
theorem c166tr_closed : every (GhostNGram.checkLocal c166M c166S 1) c166tr.values = true := by
  decide +kernel
theorem c166t_closed : every (GhostNGram.checkLocal c166M c166S 1) c166t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c166tl c166tr (by decide +kernel) c166tl_closed c166tr_closed
noncomputable def c166 : VerifiedNonhalting4 := ⟨c166M,
  GhostNGram.check_neverHalts c166M c166S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c166t_closed)⟩
noncomputable def c167M : Machine 4 := unpackMachine4 16068675217
noncomputable def c167tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc10fc0c013c04f3000c0c300cc00f0
noncomputable def c167tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f0c3803300fc3020f04fc1033400e
noncomputable def c167t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3265) c167tl c167tr
noncomputable def c167S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c167t⟩
theorem c167tl_closed : every (GhostNGram.checkLocal c167M c167S 1) c167tl.values = true := by
  decide +kernel
theorem c167tr_closed : every (GhostNGram.checkLocal c167M c167S 1) c167tr.values = true := by
  decide +kernel
theorem c167t_closed : every (GhostNGram.checkLocal c167M c167S 1) c167t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3265) c167tl c167tr (by decide +kernel) c167tl_closed c167tr_closed
noncomputable def c167 : VerifiedNonhalting4 := ⟨c167M,
  GhostNGram.check_neverHalts c167M c167S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c167t_closed)⟩
noncomputable def c168M : Machine 4 := unpackMachine4 16071875217
noncomputable def c168tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3043013c0400100c0c303cc0c01
noncomputable def c168tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfc03300fc00e03340020c0830e
noncomputable def c168t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3265) c168tl c168tr
noncomputable def c168S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c168t⟩
theorem c168tl_closed : every (GhostNGram.checkLocal c168M c168S 1) c168tl.values = true := by
  decide +kernel
theorem c168tr_closed : every (GhostNGram.checkLocal c168M c168S 1) c168tr.values = true := by
  decide +kernel
theorem c168t_closed : every (GhostNGram.checkLocal c168M c168S 1) c168t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3265) c168tl c168tr (by decide +kernel) c168tl_closed c168tr_closed
noncomputable def c168 : VerifiedNonhalting4 := ⟨c168M,
  GhostNGram.check_neverHalts c168M c168S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c168t_closed)⟩
noncomputable def c169M : Machine 4 := unpackMachine4 16075075217
noncomputable def c169tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x30c1cc30400c1cc3c03001c030733303ccc33030000c030300ccc030f0
noncomputable def c169tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x8030200f3703cd30f370ccd33334c0cd0033700cd033343ccd
noncomputable def c169tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12301) c169tll c169tlr
noncomputable def c169trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x300cc0c3330c380033c00cf000e00c3b00c230c0800c20003b030e
noncomputable def c169trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3ff00ff00cff033f30cfcc333000fc0333330cc3c33c0ccf003f
noncomputable def c169tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 199731) c169trl c169trr
noncomputable def c169t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197378) c169tl c169tr
noncomputable def c169S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xccc00), c169t⟩
theorem c169tll_closed : every (GhostNGram.checkLocal c169M c169S 2) c169tll.values = true := by
  decide +kernel
theorem c169tlr_closed : every (GhostNGram.checkLocal c169M c169S 2) c169tlr.values = true := by
  decide +kernel
theorem c169tl_closed : every (GhostNGram.checkLocal c169M c169S 2) c169tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12301) c169tll c169tlr (by decide +kernel) c169tll_closed c169tlr_closed
theorem c169trl_closed : every (GhostNGram.checkLocal c169M c169S 2) c169trl.values = true := by
  decide +kernel
theorem c169trr_closed : every (GhostNGram.checkLocal c169M c169S 2) c169trr.values = true := by
  decide +kernel
theorem c169tr_closed : every (GhostNGram.checkLocal c169M c169S 2) c169tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 199731) c169trl c169trr (by decide +kernel) c169trl_closed c169trr_closed
theorem c169t_closed : every (GhostNGram.checkLocal c169M c169S 2) c169t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197378) c169tl c169tr (by decide +kernel) c169tl_closed c169tr_closed
noncomputable def c169 : VerifiedNonhalting4 := ⟨c169M,
  GhostNGram.check_neverHalts c169M c169S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c169t_closed)⟩
noncomputable def c170M : Machine 4 := unpackMachine4 16084675217
noncomputable def c170t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfc33f0c3830200380333304f010304f3000c0c3030040cd
noncomputable def c170S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c170t⟩
theorem c170t_closed : every (GhostNGram.checkLocal c170M c170S 1) c170t.values = true := by
  decide +kernel
noncomputable def c170 : VerifiedNonhalting4 := ⟨c170M,
  GhostNGram.check_neverHalts c170M c170S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c170t_closed)⟩
noncomputable def c171M : Machine 4 := unpackMachine4 16087875217
noncomputable def c171t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcfc03300fc00e00083020c38cc13c040c1000403030c0f3030040cd
noncomputable def c171S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c171t⟩
theorem c171t_closed : every (GhostNGram.checkLocal c171M c171S 1) c171t.values = true := by
  decide +kernel
noncomputable def c171 : VerifiedNonhalting4 := ⟨c171M,
  GhostNGram.check_neverHalts c171M c171S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c171t_closed)⟩
noncomputable def c172M : Machine 4 := unpackMachine4 16091075217
noncomputable def c172t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33f00cc03f00380020c0830e3304f010304f3000c0c3030040cd
noncomputable def c172S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c172t⟩
theorem c172t_closed : every (GhostNGram.checkLocal c172M c172S 1) c172t.values = true := by
  decide +kernel
noncomputable def c172 : VerifiedNonhalting4 := ⟨c172M,
  GhostNGram.check_neverHalts c172M c172S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c172t_closed)⟩
noncomputable def c173M : Machine 4 := unpackMachine4 16094275217
noncomputable def c173t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfc33f0c3830200380333304f010304f3000c0c3030040cd
noncomputable def c173S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c173t⟩
theorem c173t_closed : every (GhostNGram.checkLocal c173M c173S 1) c173t.values = true := by
  decide +kernel
noncomputable def c173 : VerifiedNonhalting4 := ⟨c173M,
  GhostNGram.check_neverHalts c173M c173S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c173t_closed)⟩
noncomputable def c174M : Machine 4 := unpackMachine4 16100675217
noncomputable def c174tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc1c030430f0cc3c030010ccc33330000c03030cc0c0f330
noncomputable def c174tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf370ccd333343ccdc0334c0cdcc304300d003340ccd
noncomputable def c174tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12481) c174tll c174tlr
noncomputable def c174trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x300cc033ec0cf8c33e30c08003e30f340302c0c0b003e
noncomputable def c174trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc03ff033f30cfc00ff000ff003fc30cccc330f0cc033f
noncomputable def c174tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3123) c174trl c174trr
noncomputable def c174t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197581) c174tl c174tr
noncomputable def c174S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xccc00), c174t⟩
theorem c174tll_closed : every (GhostNGram.checkLocal c174M c174S 2) c174tll.values = true := by
  decide +kernel
theorem c174tlr_closed : every (GhostNGram.checkLocal c174M c174S 2) c174tlr.values = true := by
  decide +kernel
theorem c174tl_closed : every (GhostNGram.checkLocal c174M c174S 2) c174tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12481) c174tll c174tlr (by decide +kernel) c174tll_closed c174tlr_closed
theorem c174trl_closed : every (GhostNGram.checkLocal c174M c174S 2) c174trl.values = true := by
  decide +kernel
theorem c174trr_closed : every (GhostNGram.checkLocal c174M c174S 2) c174trr.values = true := by
  decide +kernel
theorem c174tr_closed : every (GhostNGram.checkLocal c174M c174S 2) c174tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3123) c174trl c174trr (by decide +kernel) c174trl_closed c174trr_closed
theorem c174t_closed : every (GhostNGram.checkLocal c174M c174S 2) c174t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197581) c174tl c174tr (by decide +kernel) c174tl_closed c174tr_closed
noncomputable def c174 : VerifiedNonhalting4 := ⟨c174M,
  GhostNGram.check_neverHalts c174M c174S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c174t_closed)⟩
noncomputable def c175M : Machine 4 := unpackMachine4 16103875217
noncomputable def c175t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfc33f0cf830200f80333304f010304f3000c0c3030040cd
noncomputable def c175S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c175t⟩
theorem c175t_closed : every (GhostNGram.checkLocal c175M c175S 1) c175t.values = true := by
  decide +kernel
noncomputable def c175 : VerifiedNonhalting4 := ⟨c175M,
  GhostNGram.check_neverHalts c175M c175S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c175t_closed)⟩
noncomputable def c176M : Machine 4 := unpackMachine4 16107075217
noncomputable def c176tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3340c13304c0100c0c303cc0f01
noncomputable def c176tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfc03300fc03e0c08f02330833e
noncomputable def c176t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c176tl c176tr
noncomputable def c176S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c176t⟩
theorem c176tl_closed : every (GhostNGram.checkLocal c176M c176S 1) c176tl.values = true := by
  decide +kernel
theorem c176tr_closed : every (GhostNGram.checkLocal c176M c176S 1) c176tr.values = true := by
  decide +kernel
theorem c176t_closed : every (GhostNGram.checkLocal c176M c176S 1) c176t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c176tl c176tr (by decide +kernel) c176tl_closed c176tr_closed
noncomputable def c176 : VerifiedNonhalting4 := ⟨c176M,
  GhostNGram.check_neverHalts c176M c176S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c176t_closed)⟩
noncomputable def c177M : Machine 4 := unpackMachine4 16116675217
noncomputable def c177tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3304f0103040f000c0c303cc0c01
noncomputable def c177tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfc03300fc03e3f040cd0c0833e
noncomputable def c177t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c177tl c177tr
noncomputable def c177S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c177t⟩
theorem c177tl_closed : every (GhostNGram.checkLocal c177M c177S 1) c177tl.values = true := by
  decide +kernel
theorem c177tr_closed : every (GhostNGram.checkLocal c177M c177S 1) c177tr.values = true := by
  decide +kernel
theorem c177t_closed : every (GhostNGram.checkLocal c177M c177S 1) c177t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c177tl c177tr (by decide +kernel) c177tl_closed c177tr_closed
noncomputable def c177 : VerifiedNonhalting4 := ⟨c177M,
  GhostNGram.check_neverHalts c177M c177S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c177t_closed)⟩
noncomputable def c178M : Machine 4 := unpackMachine4 16119875217
noncomputable def c178t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfc33f0cf830200f80333304f010304f3000c0c3030040cd
noncomputable def c178S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c178t⟩
theorem c178t_closed : every (GhostNGram.checkLocal c178M c178S 1) c178t.values = true := by
  decide +kernel
noncomputable def c178 : VerifiedNonhalting4 := ⟨c178M,
  GhostNGram.check_neverHalts c178M c178S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c178t_closed)⟩
noncomputable def c179M : Machine 4 := unpackMachine4 17345475217
noncomputable def c179t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfc33f3c08cc200cc0cd3008f3000c0c300304302
noncomputable def c179S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c179t⟩
theorem c179t_closed : every (GhostNGram.checkLocal c179M c179S 1) c179t.values = true := by
  decide +kernel
noncomputable def c179 : VerifiedNonhalting4 := ⟨c179M,
  GhostNGram.check_neverHalts c179M c179S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c179t_closed)⟩
noncomputable def c180M : Machine 4 := unpackMachine4 18625475277
noncomputable def c180tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc1f3c3c0cfc30f3000c0c30f0c3f30
noncomputable def c180tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3302ff370020c0bccd03370cd3334fcd
noncomputable def c180tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12481) c180tll c180tlr
noncomputable def c180trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf3f0ccf33fccf033fc0b0c200ccc33
noncomputable def c180trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3ff33f3cffc3f00ff03f30fc33f
noncomputable def c180tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15603) c180trl c180trr
noncomputable def c180t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3842) c180tl c180tr
noncomputable def c180S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c180t⟩
theorem c180tll_closed : every (GhostNGram.checkLocal c180M c180S 1) c180tll.values = true := by
  decide +kernel
theorem c180tlr_closed : every (GhostNGram.checkLocal c180M c180S 1) c180tlr.values = true := by
  decide +kernel
theorem c180tl_closed : every (GhostNGram.checkLocal c180M c180S 1) c180tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12481) c180tll c180tlr (by decide +kernel) c180tll_closed c180tlr_closed
theorem c180trl_closed : every (GhostNGram.checkLocal c180M c180S 1) c180trl.values = true := by
  decide +kernel
theorem c180trr_closed : every (GhostNGram.checkLocal c180M c180S 1) c180trr.values = true := by
  decide +kernel
theorem c180tr_closed : every (GhostNGram.checkLocal c180M c180S 1) c180tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15603) c180trl c180trr (by decide +kernel) c180trl_closed c180trr_closed
theorem c180t_closed : every (GhostNGram.checkLocal c180M c180S 1) c180t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3842) c180tl c180tr (by decide +kernel) c180tl_closed c180tr_closed
noncomputable def c180 : VerifiedNonhalting4 := ⟨c180M,
  GhostNGram.check_neverHalts c180M c180S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c180t_closed)⟩
noncomputable def c181M : Machine 4 := unpackMachine4 18625475337
noncomputable def c181t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30f300cfc0ccd00c080c330c030f00c000c033300003000c1
noncomputable def c181S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 2 3 2 0xc0), c181t⟩
theorem c181t_closed : every (GhostNGram.checkLocal c181M c181S 2) c181t.values = true := by
  decide +kernel
noncomputable def c181 : VerifiedNonhalting4 := ⟨c181M,
  GhostNGram.check_neverHalts c181M c181S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c181t_closed)⟩
noncomputable def c182M : Machine 4 := unpackMachine4 18625475477
noncomputable def c182tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc1f3c3c3cfcf0f3000c0c30f0c3f30
noncomputable def c182tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3302ff37c020c0bccd03370cd3334fcd
noncomputable def c182tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12481) c182tll c182tlr
noncomputable def c182trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf3f0ccf33fccf033fc0bcc200ccc33
noncomputable def c182trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30ffccfcf3ffcffc3f00ff03f30fc33f
noncomputable def c182tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15603) c182trl c182trr
noncomputable def c182t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3842) c182tl c182tr
noncomputable def c182S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c182t⟩
theorem c182tll_closed : every (GhostNGram.checkLocal c182M c182S 1) c182tll.values = true := by
  decide +kernel
theorem c182tlr_closed : every (GhostNGram.checkLocal c182M c182S 1) c182tlr.values = true := by
  decide +kernel
theorem c182tl_closed : every (GhostNGram.checkLocal c182M c182S 1) c182tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12481) c182tll c182tlr (by decide +kernel) c182tll_closed c182tlr_closed
theorem c182trl_closed : every (GhostNGram.checkLocal c182M c182S 1) c182trl.values = true := by
  decide +kernel
theorem c182trr_closed : every (GhostNGram.checkLocal c182M c182S 1) c182trr.values = true := by
  decide +kernel
theorem c182tr_closed : every (GhostNGram.checkLocal c182M c182S 1) c182tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15603) c182trl c182trr (by decide +kernel) c182trl_closed c182trr_closed
theorem c182t_closed : every (GhostNGram.checkLocal c182M c182S 1) c182t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3842) c182tl c182tr (by decide +kernel) c182tl_closed c182tr_closed
noncomputable def c182 : VerifiedNonhalting4 := ⟨c182M,
  GhostNGram.check_neverHalts c182M c182S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c182t_closed)⟩
noncomputable def c183M : Machine 4 := unpackMachine4 18625475537
noncomputable def c183tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3ff03ffc00ff033fc3cff0f03c0c3f03f30000c0333003fc0f0fc
noncomputable def c183tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33f03cfc30f30cfcc3ff300c080f02003040fc1033340c33
noncomputable def c183t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65532) c183tl c183tr
noncomputable def c183S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcf0fc300), (unpackWindows 2 3 2 0xc0), c183t⟩
theorem c183tl_closed : every (GhostNGram.checkLocal c183M c183S 2) c183tl.values = true := by
  decide +kernel
theorem c183tr_closed : every (GhostNGram.checkLocal c183M c183S 2) c183tr.values = true := by
  decide +kernel
theorem c183t_closed : every (GhostNGram.checkLocal c183M c183S 2) c183t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65532) c183tl c183tr (by decide +kernel) c183tl_closed c183tr_closed
noncomputable def c183 : VerifiedNonhalting4 := ⟨c183M,
  GhostNGram.check_neverHalts c183M c183S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c183t_closed)⟩
noncomputable def c184M : Machine 4 := unpackMachine4 708731237
noncomputable def c184tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f003c30f00fc333000c303030c0f30
noncomputable def c184tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3303f43020c383c13c300c13304fc1
noncomputable def c184t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3084) c184tl c184tr
noncomputable def c184S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c184t⟩
theorem c184tl_closed : every (GhostNGram.checkLocal c184M c184S 1) c184tl.values = true := by
  decide +kernel
theorem c184tr_closed : every (GhostNGram.checkLocal c184M c184S 1) c184tr.values = true := by
  decide +kernel
theorem c184t_closed : every (GhostNGram.checkLocal c184M c184S 1) c184t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3084) c184tl c184tr (by decide +kernel) c184tl_closed c184tr_closed
noncomputable def c184 : VerifiedNonhalting4 := ⟨c184M,
  GhostNGram.check_neverHalts c184M c184S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c184t_closed)⟩
noncomputable def c185M : Machine 4 := unpackMachine4 711931237
noncomputable def c185tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30330f0cfc333000c303030c0f30
noncomputable def c185tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc3020c38fc10304cc10f040fd
noncomputable def c185t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3852) c185tl c185tr
noncomputable def c185S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c185t⟩
theorem c185tl_closed : every (GhostNGram.checkLocal c185M c185S 1) c185tl.values = true := by
  decide +kernel
theorem c185tr_closed : every (GhostNGram.checkLocal c185M c185S 1) c185tr.values = true := by
  decide +kernel
theorem c185t_closed : every (GhostNGram.checkLocal c185M c185S 1) c185t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3852) c185tl c185tr (by decide +kernel) c185tl_closed c185tr_closed
noncomputable def c185 : VerifiedNonhalting4 := ⟨c185M,
  GhostNGram.check_neverHalts c185M c185S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c185t_closed)⟩
noncomputable def c186M : Machine 4 := unpackMachine4 715131237
noncomputable def c186tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x333f0303c3c0f00cfc0f330000c03330cccc3f330
noncomputable def c186tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33ccfcc30c0ccf0333330cfcfc3000c0cc30f30c
noncomputable def c186tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62448) c186tlll c186tllr
noncomputable def c186tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcfdccf04f3c1fcf0700c13cf33f3cc0030433c1
noncomputable def c186tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc3ff7fcfd03ff73cfd333f7ccfd0f3f4fcfd
noncomputable def c186tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 199933) c186tlrl c186tlrr
noncomputable def c186tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209868) c186tll c186tlr
noncomputable def c186trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c30200c0b030230c08fffdf3ff43ffdcfff7fffd
noncomputable def c186trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc38cf0ef3c380f0ec0f08c3c2f0f0b0f0e
noncomputable def c186trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 962) c186trll c186trlr
noncomputable def c186trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfc33f30cc3c33cf0cf0c333fc3bff0e030cccc33
noncomputable def c186trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xffccf3f333fccfcf3303ccf0f3333ccc3f33
noncomputable def c186trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261171) c186trrl c186trrr
noncomputable def c186tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212750) c186trl c186trr
noncomputable def c186t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53245) c186tl c186tr
noncomputable def c186S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0x3c3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c186t⟩
theorem c186tlll_closed : every (GhostNGram.checkLocal c186M c186S 2) c186tlll.values = true := by
  decide +kernel
theorem c186tllr_closed : every (GhostNGram.checkLocal c186M c186S 2) c186tllr.values = true := by
  decide +kernel
theorem c186tll_closed : every (GhostNGram.checkLocal c186M c186S 2) c186tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62448) c186tlll c186tllr (by decide +kernel) c186tlll_closed c186tllr_closed
theorem c186tlrl_closed : every (GhostNGram.checkLocal c186M c186S 2) c186tlrl.values = true := by
  decide +kernel
theorem c186tlrr_closed : every (GhostNGram.checkLocal c186M c186S 2) c186tlrr.values = true := by
  decide +kernel
theorem c186tlr_closed : every (GhostNGram.checkLocal c186M c186S 2) c186tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 199933) c186tlrl c186tlrr (by decide +kernel) c186tlrl_closed c186tlrr_closed
theorem c186tl_closed : every (GhostNGram.checkLocal c186M c186S 2) c186tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209868) c186tll c186tlr (by decide +kernel) c186tll_closed c186tlr_closed
theorem c186trll_closed : every (GhostNGram.checkLocal c186M c186S 2) c186trll.values = true := by
  decide +kernel
theorem c186trlr_closed : every (GhostNGram.checkLocal c186M c186S 2) c186trlr.values = true := by
  decide +kernel
theorem c186trl_closed : every (GhostNGram.checkLocal c186M c186S 2) c186trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 962) c186trll c186trlr (by decide +kernel) c186trll_closed c186trlr_closed
theorem c186trrl_closed : every (GhostNGram.checkLocal c186M c186S 2) c186trrl.values = true := by
  decide +kernel
theorem c186trrr_closed : every (GhostNGram.checkLocal c186M c186S 2) c186trrr.values = true := by
  decide +kernel
theorem c186trr_closed : every (GhostNGram.checkLocal c186M c186S 2) c186trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261171) c186trrl c186trrr (by decide +kernel) c186trrl_closed c186trrr_closed
theorem c186tr_closed : every (GhostNGram.checkLocal c186M c186S 2) c186tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212750) c186trl c186trr (by decide +kernel) c186trl_closed c186trr_closed
theorem c186t_closed : every (GhostNGram.checkLocal c186M c186S 2) c186t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53245) c186tl c186tr (by decide +kernel) c186tl_closed c186tr_closed
noncomputable def c186 : VerifiedNonhalting4 := ⟨c186M,
  GhostNGram.check_neverHalts c186M c186S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c186t_closed)⟩
noncomputable def c187M : Machine 4 := unpackMachine4 724731237
noncomputable def c187t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcc3020c38fc10304cc103f4c0cc3c33f0ccc0030c0c0c303cc0f0c
noncomputable def c187S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c187t⟩
theorem c187t_closed : every (GhostNGram.checkLocal c187M c187S 1) c187t.values = true := by
  decide +kernel
noncomputable def c187 : VerifiedNonhalting4 := ⟨c187M,
  GhostNGram.check_neverHalts c187M c187S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c187t_closed)⟩
noncomputable def c188M : Machine 4 := unpackMachine4 727931237
noncomputable def c188tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf0cc3c33f0303333000c303030c0f30
noncomputable def c188tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc3020c380fd0304cc13f04002
noncomputable def c188t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1) c188tl c188tr
noncomputable def c188S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c188t⟩
theorem c188tl_closed : every (GhostNGram.checkLocal c188M c188S 1) c188tl.values = true := by
  decide +kernel
theorem c188tr_closed : every (GhostNGram.checkLocal c188M c188S 1) c188tr.values = true := by
  decide +kernel
theorem c188t_closed : every (GhostNGram.checkLocal c188M c188S 1) c188t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1) c188tl c188tr (by decide +kernel) c188tl_closed c188tr_closed
noncomputable def c188 : VerifiedNonhalting4 := ⟨c188M,
  GhostNGram.check_neverHalts c188M c188S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c188t_closed)⟩
noncomputable def c189M : Machine 4 := unpackMachine4 731131237
noncomputable def c189tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30330f0cfc333000c303030c0f30
noncomputable def c189tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc3020c380fd0304cc13f04002
noncomputable def c189t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3852) c189tl c189tr
noncomputable def c189S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c189t⟩
theorem c189tl_closed : every (GhostNGram.checkLocal c189M c189S 1) c189tl.values = true := by
  decide +kernel
theorem c189tr_closed : every (GhostNGram.checkLocal c189M c189S 1) c189tr.values = true := by
  decide +kernel
theorem c189t_closed : every (GhostNGram.checkLocal c189M c189S 1) c189t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3852) c189tl c189tr (by decide +kernel) c189tl_closed c189tr_closed
noncomputable def c189 : VerifiedNonhalting4 := ⟨c189M,
  GhostNGram.check_neverHalts c189M c189S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c189t_closed)⟩
noncomputable def c190M : Machine 4 := unpackMachine4 734331237
noncomputable def c190t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcc3020c38fc10304cc103f4c0cc3c33f0ccc0030c0c0c303cc0f0c
noncomputable def c190S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c190t⟩
theorem c190t_closed : every (GhostNGram.checkLocal c190M c190S 1) c190t.values = true := by
  decide +kernel
noncomputable def c190 : VerifiedNonhalting4 := ⟨c190M,
  GhostNGram.check_neverHalts c190M c190S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c190t_closed)⟩
noncomputable def c191M : Machine 4 := unpackMachine4 740731237
noncomputable def c191tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfcc33330c3cc33000c3cfc3f3f00cc3033f0303c3c0f03ccc000300ccc33330fccc333f0
noncomputable def c191tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3ccfdc33f4ccfdfcf0733c13cf040cfdc0307f3cc0030733ccf033033cc3cf3033c1
noncomputable def c191tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49356) c191tll c191tlr
noncomputable def c191trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3c302c0c08c302ffff73ffd3fff40302f3ff70ffd33ff7fcfdcf3f4fcfd03ff43ffd
noncomputable def c191trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3fc33cf0ccfc33f30cf0c33330cc3c33ffcfb3f3e3fcfbcf3ec3cf8cf3e0fcf80c33
noncomputable def c191tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3902) c191trl c191trr
noncomputable def c191t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15613) c191tl c191tr
noncomputable def c191S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0x3c3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c191t⟩
theorem c191tll_closed : every (GhostNGram.checkLocal c191M c191S 2) c191tll.values = true := by
  decide +kernel
theorem c191tlr_closed : every (GhostNGram.checkLocal c191M c191S 2) c191tlr.values = true := by
  decide +kernel
theorem c191tl_closed : every (GhostNGram.checkLocal c191M c191S 2) c191tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49356) c191tll c191tlr (by decide +kernel) c191tll_closed c191tlr_closed
theorem c191trl_closed : every (GhostNGram.checkLocal c191M c191S 2) c191trl.values = true := by
  decide +kernel
theorem c191trr_closed : every (GhostNGram.checkLocal c191M c191S 2) c191trr.values = true := by
  decide +kernel
theorem c191tr_closed : every (GhostNGram.checkLocal c191M c191S 2) c191tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3902) c191trl c191trr (by decide +kernel) c191trl_closed c191trr_closed
theorem c191t_closed : every (GhostNGram.checkLocal c191M c191S 2) c191t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15613) c191tl c191tr (by decide +kernel) c191tl_closed c191tr_closed
noncomputable def c191 : VerifiedNonhalting4 := ⟨c191M,
  GhostNGram.check_neverHalts c191M c191S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c191t_closed)⟩
noncomputable def c192M : Machine 4 := unpackMachine4 743931237
noncomputable def c192t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcc3020cf8fc10304cc103f4c0cc3c33f0ccc0030c0c0c303cc0f0c
noncomputable def c192S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c192t⟩
theorem c192t_closed : every (GhostNGram.checkLocal c192M c192S 1) c192t.values = true := by
  decide +kernel
noncomputable def c192 : VerifiedNonhalting4 := ⟨c192M,
  GhostNGram.check_neverHalts c192M c192S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c192t_closed)⟩
noncomputable def c193M : Machine 4 := unpackMachine4 756731237
noncomputable def c193tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0c03c30f0cfc333000c303030c0f30
noncomputable def c193tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc3020cf8fc10304cc10f040fd
noncomputable def c193t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3852) c193tl c193tr
noncomputable def c193S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c193t⟩
theorem c193tl_closed : every (GhostNGram.checkLocal c193M c193S 1) c193tl.values = true := by
  decide +kernel
theorem c193tr_closed : every (GhostNGram.checkLocal c193M c193S 1) c193tr.values = true := by
  decide +kernel
theorem c193t_closed : every (GhostNGram.checkLocal c193M c193S 1) c193t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3852) c193tl c193tr (by decide +kernel) c193tl_closed c193tr_closed
noncomputable def c193 : VerifiedNonhalting4 := ⟨c193M,
  GhostNGram.check_neverHalts c193M c193S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c193t_closed)⟩
noncomputable def c194M : Machine 4 := unpackMachine4 759931237
noncomputable def c194t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcc3020cf8fc10304cc103f4c0cc3c33f0ccc0030c0c0c303cc0f0c
noncomputable def c194S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c194t⟩
theorem c194t_closed : every (GhostNGram.checkLocal c194M c194S 1) c194t.values = true := by
  decide +kernel
noncomputable def c194 : VerifiedNonhalting4 := ⟨c194M,
  GhostNGram.check_neverHalts c194M c194S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c194t_closed)⟩
noncomputable def c195M : Machine 4 := unpackMachine4 766331237
noncomputable def c195tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30330f0cfc333000c303030c0f30
noncomputable def c195tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cc33e00cc0fd0304cc13f04302
noncomputable def c195t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3852) c195tl c195tr
noncomputable def c195S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c195t⟩
theorem c195tl_closed : every (GhostNGram.checkLocal c195M c195S 1) c195tl.values = true := by
  decide +kernel
theorem c195tr_closed : every (GhostNGram.checkLocal c195M c195S 1) c195tr.values = true := by
  decide +kernel
theorem c195t_closed : every (GhostNGram.checkLocal c195M c195S 1) c195t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3852) c195tl c195tr (by decide +kernel) c195tl_closed c195tr_closed
noncomputable def c195 : VerifiedNonhalting4 := ⟨c195M,
  GhostNGram.check_neverHalts c195M c195S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c195t_closed)⟩
noncomputable def c196M : Machine 4 := unpackMachine4 1985531257
noncomputable def c196t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3cf0200ccc02c3040fd0c0b3013c330013cc003030c033030300c1
noncomputable def c196S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c196t⟩
theorem c196t_closed : every (GhostNGram.checkLocal c196M c196S 1) c196t.values = true := by
  decide +kernel
noncomputable def c196 : VerifiedNonhalting4 := ⟨c196M,
  GhostNGram.check_neverHalts c196M c196S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c196t_closed)⟩
noncomputable def c197M : Machine 4 := unpackMachine4 8385531257
noncomputable def c197t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf3c08033300b0c103f4302cc04f0cc004f3000c0c3030300c1
noncomputable def c197S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c197t⟩
theorem c197t_closed : every (GhostNGram.checkLocal c197M c197S 1) c197t.values = true := by
  decide +kernel
noncomputable def c197 : VerifiedNonhalting4 := ⟨c197M,
  GhostNGram.check_neverHalts c197M c197S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c197t_closed)⟩
noncomputable def c198M : Machine 4 := unpackMachine4 9665531257
noncomputable def c198tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc04001c004c0c00c0c303cc0f0c
noncomputable def c198tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cf0200ccc02c3040fd0008302
noncomputable def c198t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c198tl c198tr
noncomputable def c198S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c198t⟩
theorem c198tl_closed : every (GhostNGram.checkLocal c198M c198S 1) c198tl.values = true := by
  decide +kernel
theorem c198tr_closed : every (GhostNGram.checkLocal c198M c198S 1) c198tr.values = true := by
  decide +kernel
theorem c198t_closed : every (GhostNGram.checkLocal c198M c198S 1) c198t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c198tl c198tr (by decide +kernel) c198tl_closed c198tr_closed
noncomputable def c198 : VerifiedNonhalting4 := ⟨c198M,
  GhostNGram.check_neverHalts c198M c198S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c198t_closed)⟩
noncomputable def c199M : Machine 4 := unpackMachine4 10945531257
noncomputable def c199t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3cf0200ccc0203f40020c080c1c007301303003030c0f303c330c1
noncomputable def c199S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c199t⟩
theorem c199t_closed : every (GhostNGram.checkLocal c199M c199S 1) c199t.values = true := by
  decide +kernel
noncomputable def c199 : VerifiedNonhalting4 := ⟨c199M,
  GhostNGram.check_neverHalts c199M c199S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c199t_closed)⟩
noncomputable def c200M : Machine 4 := unpackMachine4 21185531257
noncomputable def c200tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc13c33001cc040f000c0c303cc0c0c
noncomputable def c200tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcf0200ccc020f073c103f4302
noncomputable def c200t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12481) c200tl c200tr
noncomputable def c200S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c200t⟩
theorem c200tl_closed : every (GhostNGram.checkLocal c200M c200S 1) c200tl.values = true := by
  decide +kernel
theorem c200tr_closed : every (GhostNGram.checkLocal c200M c200S 1) c200tr.values = true := by
  decide +kernel
theorem c200t_closed : every (GhostNGram.checkLocal c200M c200S 1) c200t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12481) c200tl c200tr (by decide +kernel) c200tl_closed c200tr_closed
noncomputable def c200 : VerifiedNonhalting4 := ⟨c200M,
  GhostNGram.check_neverHalts c200M c200S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c200t_closed)⟩
noncomputable def c201M : Machine 4 := unpackMachine4 22465531257
noncomputable def c201t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f3c08033300b0c103f4302cc04f0cc004f3000c0c3030300c1
noncomputable def c201S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c201t⟩
theorem c201t_closed : every (GhostNGram.checkLocal c201M c201S 1) c201t.values = true := by
  decide +kernel
noncomputable def c201 : VerifiedNonhalting4 := ⟨c201M,
  GhostNGram.check_neverHalts c201M c201S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c201t_closed)⟩
noncomputable def c202M : Machine 4 := unpackMachine4 23745531257
noncomputable def c202tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x330cccc33300c0f3c33cf0cf03333300c3c33c30000c330300ccc330f0
noncomputable def c202tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x330f4c33d30304ccc1300f4cc0130c073ccccc3303ccc3000400c1
noncomputable def c202tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12492) c202tll c202tlr
noncomputable def c202trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xccc0800c2cf00803020cc083002cc00803fd033f4ccfd30ff43c02
noncomputable def c202trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcfcc33f300fc0c3f330fc0c3300ccc3cc2cc3080cc2cf308003f
noncomputable def c202tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12482) c202trl c202trr
noncomputable def c202t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49405) c202tl c202tr
noncomputable def c202S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 4 3 2 0xcc3300), c202t⟩
theorem c202tll_closed : every (GhostNGram.checkLocal c202M c202S 2) c202tll.values = true := by
  decide +kernel
theorem c202tlr_closed : every (GhostNGram.checkLocal c202M c202S 2) c202tlr.values = true := by
  decide +kernel
theorem c202tl_closed : every (GhostNGram.checkLocal c202M c202S 2) c202tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12492) c202tll c202tlr (by decide +kernel) c202tll_closed c202tlr_closed
theorem c202trl_closed : every (GhostNGram.checkLocal c202M c202S 2) c202trl.values = true := by
  decide +kernel
theorem c202trr_closed : every (GhostNGram.checkLocal c202M c202S 2) c202trr.values = true := by
  decide +kernel
theorem c202tr_closed : every (GhostNGram.checkLocal c202M c202S 2) c202tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12482) c202trl c202trr (by decide +kernel) c202trl_closed c202trr_closed
theorem c202t_closed : every (GhostNGram.checkLocal c202M c202S 2) c202t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49405) c202tl c202tr (by decide +kernel) c202tl_closed c202tr_closed
noncomputable def c202 : VerifiedNonhalting4 := ⟨c202M,
  GhostNGram.check_neverHalts c202M c202S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c202t_closed)⟩
noncomputable def c203M : Machine 4 := unpackMachine4 711931277
noncomputable def c203tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c3f4f0ccc000400c13c3c3f00c000c3f0300ccc0330c
noncomputable def c203tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xccccf033fc0cc0c3300c08c0c2033f433fdf000bc00e
noncomputable def c203t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258301) c203tl c203tr
noncomputable def c203S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 5 3 2 0x3f3c3f00), c203t⟩
theorem c203tl_closed : every (GhostNGram.checkLocal c203M c203S 2) c203tl.values = true := by
  decide +kernel
theorem c203tr_closed : every (GhostNGram.checkLocal c203M c203S 2) c203tr.values = true := by
  decide +kernel
theorem c203t_closed : every (GhostNGram.checkLocal c203M c203S 2) c203t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258301) c203tl c203tr (by decide +kernel) c203tl_closed c203tr_closed
noncomputable def c203 : VerifiedNonhalting4 := ⟨c203M,
  GhostNGram.check_neverHalts c203M c203S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c203t_closed)⟩
noncomputable def c204M : Machine 4 := unpackMachine4 718331277
noncomputable def c204tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcc33330c3c033f0f00c033f00cfccc03330cccc0f030000c03030fc0c0f0f0
noncomputable def c204tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x30cfdf33f7f0fdcc3f4f0fd033f400fdc03f400c13c333f0ccc030430fd
noncomputable def c204tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258828) c204tll c204tlr
noncomputable def c204trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3c0c2f003bc30200c0b03023030bf3fd3000b33fdff3f433fd3cff7c002
noncomputable def c204trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf333fcccc33333f0cffc33ccccc0c33c30ccf0330c0cf3033fc0cfcc33
noncomputable def c204tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196659) c204trl c204trr
noncomputable def c204t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64765) c204tl c204tr
noncomputable def c204S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 7 3 2 0x3f3f30fcc00), c204t⟩
theorem c204tll_closed : every (GhostNGram.checkLocal c204M c204S 2) c204tll.values = true := by
  decide +kernel
theorem c204tlr_closed : every (GhostNGram.checkLocal c204M c204S 2) c204tlr.values = true := by
  decide +kernel
theorem c204tl_closed : every (GhostNGram.checkLocal c204M c204S 2) c204tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258828) c204tll c204tlr (by decide +kernel) c204tll_closed c204tlr_closed
theorem c204trl_closed : every (GhostNGram.checkLocal c204M c204S 2) c204trl.values = true := by
  decide +kernel
theorem c204trr_closed : every (GhostNGram.checkLocal c204M c204S 2) c204trr.values = true := by
  decide +kernel
theorem c204tr_closed : every (GhostNGram.checkLocal c204M c204S 2) c204tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196659) c204trl c204trr (by decide +kernel) c204trl_closed c204trr_closed
theorem c204t_closed : every (GhostNGram.checkLocal c204M c204S 2) c204t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64765) c204tl c204tr (by decide +kernel) c204tl_closed c204tr_closed
noncomputable def c204 : VerifiedNonhalting4 := ⟨c204M,
  GhostNGram.check_neverHalts c204M c204S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c204t_closed)⟩
noncomputable def c205M : Machine 4 := unpackMachine4 724731277
noncomputable def c205tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f4cfdf330f0cfc300c13033f30f3c3c3000c0c303cc3c0c
noncomputable def c205tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf33fcccc33cc38033f0cf302c30b0023ff7ffd0c0b00e
noncomputable def c205t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c205tl c205tr
noncomputable def c205S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c205t⟩
theorem c205tl_closed : every (GhostNGram.checkLocal c205M c205S 1) c205tl.values = true := by
  decide +kernel
theorem c205tr_closed : every (GhostNGram.checkLocal c205M c205S 1) c205tr.values = true := by
  decide +kernel
theorem c205t_closed : every (GhostNGram.checkLocal c205M c205S 1) c205t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c205tl c205tr (by decide +kernel) c205tl_closed c205tr_closed
noncomputable def c205 : VerifiedNonhalting4 := ⟨c205M,
  GhostNGram.check_neverHalts c205M c205S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c205t_closed)⟩
noncomputable def c206M : Machine 4 := unpackMachine4 727931277
noncomputable def c206tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf0cf3c0c0cf030f3000c0c30f0c3f30
noncomputable def c206tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfd00f4c3df0f7c01f33000130040c1
noncomputable def c206tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16140) c206tll c206tlr
noncomputable def c206trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xe0c0b302c308002f3f4ffdfff7002
noncomputable def c206trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfccfc333ccc033303bc0ecc38c33
noncomputable def c206tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12302) c206trl c206trr
noncomputable def c206t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c206tl c206tr
noncomputable def c206S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c206t⟩
theorem c206tll_closed : every (GhostNGram.checkLocal c206M c206S 1) c206tll.values = true := by
  decide +kernel
theorem c206tlr_closed : every (GhostNGram.checkLocal c206M c206S 1) c206tlr.values = true := by
  decide +kernel
theorem c206tl_closed : every (GhostNGram.checkLocal c206M c206S 1) c206tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16140) c206tll c206tlr (by decide +kernel) c206tll_closed c206tlr_closed
theorem c206trl_closed : every (GhostNGram.checkLocal c206M c206S 1) c206trl.values = true := by
  decide +kernel
theorem c206trr_closed : every (GhostNGram.checkLocal c206M c206S 1) c206trr.values = true := by
  decide +kernel
theorem c206tr_closed : every (GhostNGram.checkLocal c206M c206S 1) c206tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12302) c206trl c206trr (by decide +kernel) c206trl_closed c206trr_closed
theorem c206t_closed : every (GhostNGram.checkLocal c206M c206S 1) c206t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c206tl c206tr (by decide +kernel) c206tl_closed c206tr_closed
noncomputable def c206 : VerifiedNonhalting4 := ⟨c206M,
  GhostNGram.check_neverHalts c206M c206S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c206t_closed)⟩
noncomputable def c207M : Machine 4 := unpackMachine4 750331277
noncomputable def c207tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x330fd3c3f400c10cc30f0cc0c3f4f0f03c033f030000c0f0300ccc3f00c
noncomputable def c207tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3333ccccff033cc0ccf033030cc03023030b33fd033f433fdf000bc03e
noncomputable def c207t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258301) c207tl c207tr
noncomputable def c207S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 6 3 2 0xfcfcc3f00), c207t⟩
theorem c207tl_closed : every (GhostNGram.checkLocal c207M c207S 2) c207tl.values = true := by
  decide +kernel
theorem c207tr_closed : every (GhostNGram.checkLocal c207M c207S 2) c207tr.values = true := by
  decide +kernel
theorem c207t_closed : every (GhostNGram.checkLocal c207M c207S 2) c207t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258301) c207tl c207tr (by decide +kernel) c207tl_closed c207tr_closed
noncomputable def c207 : VerifiedNonhalting4 := ⟨c207M,
  GhostNGram.check_neverHalts c207M c207S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c207t_closed)⟩
noncomputable def c208M : Machine 4 := unpackMachine4 756731277
noncomputable def c208tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfdf3300c1fc33c0c3c30cccf3c3f3033c3c3000c0c303cc0c0c
noncomputable def c208tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f33f0ccf3300cf03eccf8c33cc0b0020c08ffdf3f43fdfff70c2
noncomputable def c208t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c208tl c208tr
noncomputable def c208S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c208t⟩
theorem c208tl_closed : every (GhostNGram.checkLocal c208M c208S 1) c208tl.values = true := by
  decide +kernel
theorem c208tr_closed : every (GhostNGram.checkLocal c208M c208S 1) c208tr.values = true := by
  decide +kernel
theorem c208t_closed : every (GhostNGram.checkLocal c208M c208S 1) c208t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c208tl c208tr (by decide +kernel) c208tl_closed c208tr_closed
noncomputable def c208 : VerifiedNonhalting4 := ⟨c208M,
  GhostNGram.check_neverHalts c208M c208S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c208t_closed)⟩
noncomputable def c209M : Machine 4 := unpackMachine4 759931277
noncomputable def c209tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x33f7cc103f40c1fc33ccc3307c0cf3c0c0c3cc003030c3c30fcc0f0c
noncomputable def c209tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfccfc333ccc0333cfbf3e30cc33ec30b03e0c08ffdfff7002cc0b33e
noncomputable def c209t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c209tl c209tr
noncomputable def c209S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c209t⟩
theorem c209tl_closed : every (GhostNGram.checkLocal c209M c209S 1) c209tl.values = true := by
  decide +kernel
theorem c209tr_closed : every (GhostNGram.checkLocal c209M c209S 1) c209tr.values = true := by
  decide +kernel
theorem c209t_closed : every (GhostNGram.checkLocal c209M c209S 1) c209t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c209tl c209tr (by decide +kernel) c209tl_closed c209tr_closed
noncomputable def c209 : VerifiedNonhalting4 := ⟨c209M,
  GhostNGram.check_neverHalts c209M c209S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c209t_closed)⟩
noncomputable def c210M : Machine 4 := unpackMachine4 705531297
noncomputable def c210t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x30ccc0f3033f40302300cc330c003043330000c33030cc030c0fd
noncomputable def c210S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xcc3300), c210t⟩
theorem c210t_closed : every (GhostNGram.checkLocal c210M c210S 2) c210t.values = true := by
  decide +kernel
noncomputable def c210 : VerifiedNonhalting4 := ⟨c210M,
  GhostNGram.check_neverHalts c210M c210S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c210t_closed)⟩
noncomputable def c211M : Machine 4 := unpackMachine4 708731457
noncomputable def c211tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cf3c010fc33f030f0f3003c0c3000c3030ccc30f0
noncomputable def c211tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c380330c08c0e0c38fc1ff07cc10304cc10f040fd
noncomputable def c211t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16129) c211tl c211tr
noncomputable def c211S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c211t⟩
theorem c211tl_closed : every (GhostNGram.checkLocal c211M c211S 1) c211tl.values = true := by
  decide +kernel
theorem c211tr_closed : every (GhostNGram.checkLocal c211M c211S 1) c211tr.values = true := by
  decide +kernel
theorem c211t_closed : every (GhostNGram.checkLocal c211M c211S 1) c211t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16129) c211tl c211tr (by decide +kernel) c211tl_closed c211tr_closed
noncomputable def c211 : VerifiedNonhalting4 := ⟨c211M,
  GhostNGram.check_neverHalts c211M c211S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c211t_closed)⟩
noncomputable def c212M : Machine 4 := unpackMachine4 724731457
noncomputable def c212tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf013cf0c01f00403c00c0c303cc0c3c
noncomputable def c212tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xccc0e3c383020307cc103f400e
noncomputable def c212t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16129) c212tl c212tr
noncomputable def c212S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c212t⟩
theorem c212tl_closed : every (GhostNGram.checkLocal c212M c212S 1) c212tl.values = true := by
  decide +kernel
theorem c212tr_closed : every (GhostNGram.checkLocal c212M c212S 1) c212tr.values = true := by
  decide +kernel
theorem c212t_closed : every (GhostNGram.checkLocal c212M c212S 1) c212t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16129) c212tl c212tr (by decide +kernel) c212tl_closed c212tr_closed
noncomputable def c212 : VerifiedNonhalting4 := ⟨c212M,
  GhostNGram.check_neverHalts c212M c212S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c212t_closed)⟩
noncomputable def c213M : Machine 4 := unpackMachine4 727931457
noncomputable def c213t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x333038f0e03f7cc100f4302fc04f3cf004f3000c0c3030f00c1
noncomputable def c213S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c213t⟩
theorem c213t_closed : every (GhostNGram.checkLocal c213M c213S 1) c213t.values = true := by
  decide +kernel
noncomputable def c213 : VerifiedNonhalting4 := ⟨c213M,
  GhostNGram.check_neverHalts c213M c213S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c213t_closed)⟩
noncomputable def c214M : Machine 4 := unpackMachine4 731131457
noncomputable def c214t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xccc0e3c3830203f400200380c1f007f0130f003030c0f303cf3cc1
noncomputable def c214S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c214t⟩
theorem c214t_closed : every (GhostNGram.checkLocal c214M c214S 1) c214t.values = true := by
  decide +kernel
noncomputable def c214 : VerifiedNonhalting4 := ⟨c214M,
  GhostNGram.check_neverHalts c214M c214S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c214t_closed)⟩
noncomputable def c215M : Machine 4 := unpackMachine4 756731457
noncomputable def c215tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x307c01fc04cfcfcf00fcf3f3c3cf3c0c3c3cc003030c3c30fcc0f3c
noncomputable def c215tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x333cfbf3e30fbffd0c0bc3ef3f40fd33f4f3d30f7c3dfcf4ffd
noncomputable def c215t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15553) c215tl c215tr
noncomputable def c215S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c215t⟩
theorem c215tl_closed : every (GhostNGram.checkLocal c215M c215S 1) c215tl.values = true := by
  decide +kernel
theorem c215tr_closed : every (GhostNGram.checkLocal c215M c215S 1) c215tr.values = true := by
  decide +kernel
theorem c215t_closed : every (GhostNGram.checkLocal c215M c215S 1) c215t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15553) c215tl c215tr (by decide +kernel) c215tl_closed c215tr_closed
noncomputable def c215 : VerifiedNonhalting4 := ⟨c215M,
  GhostNGram.check_neverHalts c215M c215S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c215t_closed)⟩
noncomputable def c216M : Machine 4 := unpackMachine4 759931457
noncomputable def c216t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cf80330c0bcc103f4c3efc04f3cf004f3000c0c3030f00c1
noncomputable def c216S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c216t⟩
theorem c216t_closed : every (GhostNGram.checkLocal c216M c216S 1) c216t.values = true := by
  decide +kernel
noncomputable def c216 : VerifiedNonhalting4 := ⟨c216M,
  GhostNGram.check_neverHalts c216M c216S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c216t_closed)⟩
noncomputable def c217M : Machine 4 := unpackMachine4 763131457
noncomputable def c217tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3cf0f3cf03fc3ff03cc3f3000c0c30f0c0cf0
noncomputable def c217tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff07f010307cc13ff3ffcfcf0cfcf3f3c01
noncomputable def c217tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3900) c217tll c217tlr
noncomputable def c217trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30fbffd0c083c2f3f43fdfcf40fd33f4ffd
noncomputable def c217trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcccffefff803333fbcfe3cfbf3e03f83fe
noncomputable def c217tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c217trl c217trr
noncomputable def c217t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c217tl c217tr
noncomputable def c217S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c217t⟩
theorem c217tll_closed : every (GhostNGram.checkLocal c217M c217S 1) c217tll.values = true := by
  decide +kernel
theorem c217tlr_closed : every (GhostNGram.checkLocal c217M c217S 1) c217tlr.values = true := by
  decide +kernel
theorem c217tl_closed : every (GhostNGram.checkLocal c217M c217S 1) c217tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3900) c217tll c217tlr (by decide +kernel) c217tll_closed c217tlr_closed
theorem c217trl_closed : every (GhostNGram.checkLocal c217M c217S 1) c217trl.values = true := by
  decide +kernel
theorem c217trr_closed : every (GhostNGram.checkLocal c217M c217S 1) c217trr.values = true := by
  decide +kernel
theorem c217tr_closed : every (GhostNGram.checkLocal c217M c217S 1) c217tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c217trl c217trr (by decide +kernel) c217trl_closed c217trr_closed
theorem c217t_closed : every (GhostNGram.checkLocal c217M c217S 1) c217t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c217tl c217tr (by decide +kernel) c217tl_closed c217tr_closed
noncomputable def c217 : VerifiedNonhalting4 := ⟨c217M,
  GhostNGram.check_neverHalts c217M c217S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c217t_closed)⟩
noncomputable def c218M : Machine 4 := unpackMachine4 3265531477
noncomputable def c218tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc1c3070010c0730130f0f3c00c0c303cc0001
noncomputable def c218tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0f3c3fcc200cc00f0c08f020008c02f00bf02
noncomputable def c218t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c218tl c218tr
noncomputable def c218S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c218t⟩
theorem c218tl_closed : every (GhostNGram.checkLocal c218M c218S 1) c218tl.values = true := by
  decide +kernel
theorem c218tr_closed : every (GhostNGram.checkLocal c218M c218S 1) c218tr.values = true := by
  decide +kernel
theorem c218t_closed : every (GhostNGram.checkLocal c218M c218S 1) c218t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c218tl c218tr (by decide +kernel) c218tl_closed c218tr_closed
noncomputable def c218 : VerifiedNonhalting4 := ⟨c218M,
  GhostNGram.check_neverHalts c218M c218S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c218t_closed)⟩
noncomputable def c219M : Machine 4 := unpackMachine4 5825531477
noncomputable def c219tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf00200304c0fd033f7303c000c330300ccc0333c
noncomputable def c219tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xccc3f300f0cc3cc0f33c308c033030cc300f
noncomputable def c219t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 770) c219tl c219tr
noncomputable def c219S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xcc3300), c219t⟩
theorem c219tl_closed : every (GhostNGram.checkLocal c219M c219S 2) c219tl.values = true := by
  decide +kernel
theorem c219tr_closed : every (GhostNGram.checkLocal c219M c219S 2) c219tr.values = true := by
  decide +kernel
theorem c219t_closed : every (GhostNGram.checkLocal c219M c219S 2) c219t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 770) c219tl c219tr (by decide +kernel) c219tl_closed c219tr_closed
noncomputable def c219 : VerifiedNonhalting4 := ⟨c219M,
  GhostNGram.check_neverHalts c219M c219S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c219t_closed)⟩
noncomputable def c220M : Machine 4 := unpackMachine4 8385531477
noncomputable def c220tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc023cf00c103f403c00c0c303cc0c3c
noncomputable def c220tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c3c00f303fcc20c08f02fc08033
noncomputable def c220t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c220tl c220tr
noncomputable def c220S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c220t⟩
theorem c220tl_closed : every (GhostNGram.checkLocal c220M c220S 1) c220tl.values = true := by
  decide +kernel
theorem c220tr_closed : every (GhostNGram.checkLocal c220M c220S 1) c220tr.values = true := by
  decide +kernel
theorem c220t_closed : every (GhostNGram.checkLocal c220M c220S 1) c220t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c220tl c220tr (by decide +kernel) c220tl_closed c220tr_closed
noncomputable def c220 : VerifiedNonhalting4 := ⟨c220M,
  GhostNGram.check_neverHalts c220M c220S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c220t_closed)⟩
noncomputable def c221M : Machine 4 := unpackMachine4 9665531477
noncomputable def c221t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf0f00ccc0ffc0bc020c0bcc200f4f3c0304f3000c0c3030f00fd
noncomputable def c221S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c221t⟩
theorem c221t_closed : every (GhostNGram.checkLocal c221M c221S 1) c221t.values = true := by
  decide +kernel
noncomputable def c221 : VerifiedNonhalting4 := ⟨c221M,
  GhostNGram.check_neverHalts c221M c221S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c221t_closed)⟩
noncomputable def c222M : Machine 4 := unpackMachine4 12225531477
noncomputable def c222t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf0f003cc0ff308302fc0803303f4f3c0304f3000c0c3030f3c02
noncomputable def c222S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c222t⟩
theorem c222t_closed : every (GhostNGram.checkLocal c222M c222S 1) c222t.values = true := by
  decide +kernel
noncomputable def c222 : VerifiedNonhalting4 := ⟨c222M,
  GhostNGram.check_neverHalts c222M c222S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c222t_closed)⟩
noncomputable def c223M : Machine 4 := unpackMachine4 17345531477
noncomputable def c223t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30fcf3ff308302fc0803303f4f3c0304f3000c0c3030f3c02
noncomputable def c223S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c223t⟩
theorem c223t_closed : every (GhostNGram.checkLocal c223M c223S 1) c223t.values = true := by
  decide +kernel
noncomputable def c223 : VerifiedNonhalting4 := ⟨c223M,
  GhostNGram.check_neverHalts c223M c223S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c223t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part134
