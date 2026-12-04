import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part135
noncomputable def c2593M : Machine 4 := unpackMachine4 14273875297
noncomputable def c2593tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cfd0ff70fdc3040fd33f7cf0f033c3000c0c3033c00c1
noncomputable def c2593tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ffcffc00cc3ff0ff3323cc80323ff7ffd0ccbf32
noncomputable def c2593t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c2593tl c2593tr
noncomputable def c2593S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2593t⟩
theorem c2593tl_closed : every (GhostNGram.checkLocal c2593M c2593S 1) c2593tl.values = true := by
  decide +kernel
theorem c2593tr_closed : every (GhostNGram.checkLocal c2593M c2593S 1) c2593tr.values = true := by
  decide +kernel
theorem c2593t_closed : every (GhostNGram.checkLocal c2593M c2593S 1) c2593t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c2593tl c2593tr (by decide +kernel) c2593tl_closed c2593tr_closed
noncomputable def c2593 : VerifiedNonhalting4 := ⟨c2593M,
  GhostNGram.check_neverHalts c2593M c2593S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2593t_closed)⟩
noncomputable def c2594M : Machine 4 := unpackMachine4 14465875297
noncomputable def c2594t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcff30ffc3f0ccbcfd0ff700303f7c0c0307c3000c0c3033c0cfd
noncomputable def c2594S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2594t⟩
theorem c2594t_closed : every (GhostNGram.checkLocal c2594M c2594S 1) c2594t.values = true := by
  decide +kernel
noncomputable def c2594 : VerifiedNonhalting4 := ⟨c2594M,
  GhostNGram.check_neverHalts c2594M c2594S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2594t_closed)⟩
noncomputable def c2595M : Machine 4 := unpackMachine4 14913875297
noncomputable def c2595tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fdcff70c133f7cfdf3c3c0c00c3c3033c00c1
noncomputable def c2595tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3ff033f0fccffccc8f32fff4c320ccbf32
noncomputable def c2595t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c2595tl c2595tr
noncomputable def c2595S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2595t⟩
theorem c2595tl_closed : every (GhostNGram.checkLocal c2595M c2595S 1) c2595tl.values = true := by
  decide +kernel
theorem c2595tr_closed : every (GhostNGram.checkLocal c2595M c2595S 1) c2595tr.values = true := by
  decide +kernel
theorem c2595t_closed : every (GhostNGram.checkLocal c2595M c2595S 1) c2595t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c2595tl c2595tr (by decide +kernel) c2595tl_closed c2595tr_closed
noncomputable def c2595 : VerifiedNonhalting4 := ⟨c2595M,
  GhostNGram.check_neverHalts c2595M c2595S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2595t_closed)⟩
noncomputable def c2596M : Machine 4 := unpackMachine4 15105875297
noncomputable def c2596t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ffcfffff4332c0cc0c10ff7cf000c0cf0f030ffd
noncomputable def c2596S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2596t⟩
theorem c2596t_closed : every (GhostNGram.checkLocal c2596M c2596S 1) c2596t.values = true := by
  decide +kernel
noncomputable def c2596 : VerifiedNonhalting4 := ⟨c2596M,
  GhostNGram.check_neverHalts c2596M c2596S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2596t_closed)⟩
noncomputable def c2597M : Machine 4 := unpackMachine4 14081875337
noncomputable def c2597t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcff03043fd0cc8c0c00c0cf00033c0c
noncomputable def c2597S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2597t⟩
theorem c2597t_closed : every (GhostNGram.checkLocal c2597M c2597S 1) c2597t.values = true := by
  decide +kernel
noncomputable def c2597 : VerifiedNonhalting4 := ⟨c2597M,
  GhostNGram.check_neverHalts c2597M c2597S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2597t_closed)⟩
noncomputable def c2598M : Machine 4 := unpackMachine4 14273875357
noncomputable def c2598tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33f7cfd03f4c3df0f70fd0307cf0f033c3000c0c3033c30c1
noncomputable def c2598tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfff3fcc3ffccbc03f0fc332cccbffdcff4ffdc0c8f32
noncomputable def c2598t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c2598tl c2598tr
noncomputable def c2598S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2598t⟩
theorem c2598tl_closed : every (GhostNGram.checkLocal c2598M c2598S 1) c2598tl.values = true := by
  decide +kernel
theorem c2598tr_closed : every (GhostNGram.checkLocal c2598M c2598S 1) c2598tr.values = true := by
  decide +kernel
theorem c2598t_closed : every (GhostNGram.checkLocal c2598M c2598S 1) c2598t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c2598tl c2598tr (by decide +kernel) c2598tl_closed c2598tr_closed
noncomputable def c2598 : VerifiedNonhalting4 := ⟨c2598M,
  GhostNGram.check_neverHalts c2598M c2598S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2598t_closed)⟩
noncomputable def c2599M : Machine 4 := unpackMachine4 14465875357
noncomputable def c2599tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3d30f7c0c00040c133c000c00c0c30f0c0c0c
noncomputable def c2599tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3f33fcc03f00cc3f0ff403203f4cfdf3f4332
noncomputable def c2599t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c2599tl c2599tr
noncomputable def c2599S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2599t⟩
theorem c2599tl_closed : every (GhostNGram.checkLocal c2599M c2599S 1) c2599tl.values = true := by
  decide +kernel
theorem c2599tr_closed : every (GhostNGram.checkLocal c2599M c2599S 1) c2599tr.values = true := by
  decide +kernel
theorem c2599t_closed : every (GhostNGram.checkLocal c2599M c2599S 1) c2599t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c2599tl c2599tr (by decide +kernel) c2599tl_closed c2599tr_closed
noncomputable def c2599 : VerifiedNonhalting4 := ⟨c2599M,
  GhostNGram.check_neverHalts c2599M c2599S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2599t_closed)⟩
noncomputable def c2600M : Machine 4 := unpackMachine4 14913875357
noncomputable def c2600t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcfff0cfc3ff0cbcfd0ff4332f0f40c130f4cf000c3c30f030cfd
noncomputable def c2600S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2600t⟩
theorem c2600t_closed : every (GhostNGram.checkLocal c2600M c2600S 1) c2600t.values = true := by
  decide +kernel
noncomputable def c2600 : VerifiedNonhalting4 := ⟨c2600M,
  GhostNGram.check_neverHalts c2600M c2600S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2600t_closed)⟩
noncomputable def c2601M : Machine 4 := unpackMachine4 15105875357
noncomputable def c2601tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c0cfc33cf03fc3ff03cc3f3000c0c30f0c0cf0
noncomputable def c2601tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cf4c3df0f433dff30301f3303cc3f300c1
noncomputable def c2601tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3276) c2601tll c2601tlr
noncomputable def c2601trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f3333cc0320ccbc330ff4ffd03f4cfdf3f7ffd
noncomputable def c2601trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffccfff3fcffff0fcf3f3fcfff330fff3f
noncomputable def c2601tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15603) c2601trl c2601trr
noncomputable def c2601t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16189) c2601tl c2601tr
noncomputable def c2601S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2601t⟩
theorem c2601tll_closed : every (GhostNGram.checkLocal c2601M c2601S 1) c2601tll.values = true := by
  decide +kernel
theorem c2601tlr_closed : every (GhostNGram.checkLocal c2601M c2601S 1) c2601tlr.values = true := by
  decide +kernel
theorem c2601tl_closed : every (GhostNGram.checkLocal c2601M c2601S 1) c2601tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3276) c2601tll c2601tlr (by decide +kernel) c2601tll_closed c2601tlr_closed
theorem c2601trl_closed : every (GhostNGram.checkLocal c2601M c2601S 1) c2601trl.values = true := by
  decide +kernel
theorem c2601trr_closed : every (GhostNGram.checkLocal c2601M c2601S 1) c2601trr.values = true := by
  decide +kernel
theorem c2601tr_closed : every (GhostNGram.checkLocal c2601M c2601S 1) c2601tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15603) c2601trl c2601trr (by decide +kernel) c2601trl_closed c2601trr_closed
theorem c2601t_closed : every (GhostNGram.checkLocal c2601M c2601S 1) c2601t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16189) c2601tl c2601tr (by decide +kernel) c2601tl_closed c2601tr_closed
noncomputable def c2601 : VerifiedNonhalting4 := ⟨c2601M,
  GhostNGram.check_neverHalts c2601M c2601S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2601t_closed)⟩
noncomputable def c2602M : Machine 4 := unpackMachine4 14110675377
noncomputable def c2602tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33f40c103f4cf000c0c30f0c3c0c
noncomputable def c2602tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33fcc3ff0ffc0e0ff4332303803f
noncomputable def c2602t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c2602tl c2602tr
noncomputable def c2602S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2602t⟩
theorem c2602tl_closed : every (GhostNGram.checkLocal c2602M c2602S 1) c2602tl.values = true := by
  decide +kernel
theorem c2602tr_closed : every (GhostNGram.checkLocal c2602M c2602S 1) c2602tr.values = true := by
  decide +kernel
theorem c2602t_closed : every (GhostNGram.checkLocal c2602M c2602S 1) c2602t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c2602tl c2602tr (by decide +kernel) c2602tl_closed c2602tr_closed
noncomputable def c2602 : VerifiedNonhalting4 := ⟨c2602M,
  GhostNGram.check_neverHalts c2602M c2602S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2602t_closed)⟩
noncomputable def c2603M : Machine 4 := unpackMachine4 14085075457
noncomputable def c2603tll : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 9 0x2ad002314c4002ad0000048c055ae0000089000007000038905e72d0000018000000000001806a56d000001804af2d00000180ce72d00000180
noncomputable def c2603tlr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 8 0x6a57900003cb5000008c631a9dab52b00003cb5000000000320100012002318d800007046318d8055a9000002010000000071a9d
noncomputable def c2603tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 2997887244504) c2603tll c2603tlr
noncomputable def c2603trl : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 9 0x2ad000047260001500231b690000000064382000008c636382055a9000115c55e73900003cb5ce73900003cb5002ad00011b390000004631b49
noncomputable def c2603trr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 8 0x15046316c7ab52b000006c700015000036c75e7390000068f00000046369566a5790000068f4af390000068fce7390000068f
noncomputable def c2603tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 90196634934) c2603trl c2603trr
noncomputable def c2603t : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 1318559254854837) c2603tl c2603tr
noncomputable def c2603S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 4 5 0x463100231000110000300000), (unpackWindows 9 4 5 0xce7395e7394af396a57900015002adab52b055a900000), c2603t⟩
theorem c2603tll_closed : every (GhostNGram.checkLocal c2603M c2603S 3) c2603tll.values = true := by
  decide +kernel
theorem c2603tlr_closed : every (GhostNGram.checkLocal c2603M c2603S 3) c2603tlr.values = true := by
  decide +kernel
theorem c2603tl_closed : every (GhostNGram.checkLocal c2603M c2603S 3) c2603tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 2997887244504) c2603tll c2603tlr (by decide +kernel) c2603tll_closed c2603tlr_closed
theorem c2603trl_closed : every (GhostNGram.checkLocal c2603M c2603S 3) c2603trl.values = true := by
  decide +kernel
theorem c2603trr_closed : every (GhostNGram.checkLocal c2603M c2603S 3) c2603trr.values = true := by
  decide +kernel
theorem c2603tr_closed : every (GhostNGram.checkLocal c2603M c2603S 3) c2603tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 90196634934) c2603trl c2603trr (by decide +kernel) c2603trl_closed c2603trr_closed
theorem c2603t_closed : every (GhostNGram.checkLocal c2603M c2603S 3) c2603t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 1318559254854837) c2603tl c2603tr (by decide +kernel) c2603tl_closed c2603tr_closed
noncomputable def c2603 : VerifiedNonhalting4 := ⟨c2603M,
  GhostNGram.check_neverHalts c2603M c2603S 3
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2603t_closed)⟩
noncomputable def c2604M : Machine 4 := unpackMachine4 14088275457
noncomputable def c2604tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33f7c010307c3c00c3c3033c3001
noncomputable def c2604tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33ffc0ef0fc3320ff4c32f0c8c0e
noncomputable def c2604t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c2604tl c2604tr
noncomputable def c2604S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2604t⟩
theorem c2604tl_closed : every (GhostNGram.checkLocal c2604M c2604S 1) c2604tl.values = true := by
  decide +kernel
theorem c2604tr_closed : every (GhostNGram.checkLocal c2604M c2604S 1) c2604tr.values = true := by
  decide +kernel
theorem c2604t_closed : every (GhostNGram.checkLocal c2604M c2604S 1) c2604t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c2604tl c2604tr (by decide +kernel) c2604tl_closed c2604tr_closed
noncomputable def c2604 : VerifiedNonhalting4 := ⟨c2604M,
  GhostNGram.check_neverHalts c2604M c2604S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2604t_closed)⟩
noncomputable def c2605M : Machine 4 := unpackMachine4 14091475457
noncomputable def c2605tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3f43fdc3f70c103f4cfdf007cf0f0f3c3000c0c3033c00c1
noncomputable def c2605tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfff3fcc3f303bc0ef0ff3323ccb0323ff7ffd0ccbf32
noncomputable def c2605t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c2605tl c2605tr
noncomputable def c2605S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2605t⟩
theorem c2605tl_closed : every (GhostNGram.checkLocal c2605M c2605S 1) c2605tl.values = true := by
  decide +kernel
theorem c2605tr_closed : every (GhostNGram.checkLocal c2605M c2605S 1) c2605tr.values = true := by
  decide +kernel
theorem c2605t_closed : every (GhostNGram.checkLocal c2605M c2605S 1) c2605t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c2605tl c2605tr (by decide +kernel) c2605tl_closed c2605tr_closed
noncomputable def c2605 : VerifiedNonhalting4 := ⟨c2605M,
  GhostNGram.check_neverHalts c2605M c2605S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2605t_closed)⟩
noncomputable def c2606M : Machine 4 := unpackMachine4 14101075457
noncomputable def c2606t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf038cff00383fd0cc8c0ef007c3c300403c00c0cf030f00c1
noncomputable def c2606S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2606t⟩
theorem c2606t_closed : every (GhostNGram.checkLocal c2606M c2606S 1) c2606t.values = true := by
  decide +kernel
noncomputable def c2606 : VerifiedNonhalting4 := ⟨c2606M,
  GhostNGram.check_neverHalts c2606M c2606S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2606t_closed)⟩
noncomputable def c2607M : Machine 4 := unpackMachine4 14107475457
noncomputable def c2607tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfdf0040c103f4cf000c0c30f0c3c3c
noncomputable def c2607tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfff038c3ff0fc00e0ff40320cc8c0e
noncomputable def c2607t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c2607tl c2607tr
noncomputable def c2607S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2607t⟩
theorem c2607tl_closed : every (GhostNGram.checkLocal c2607M c2607S 1) c2607tl.values = true := by
  decide +kernel
theorem c2607tr_closed : every (GhostNGram.checkLocal c2607M c2607S 1) c2607tr.values = true := by
  decide +kernel
theorem c2607t_closed : every (GhostNGram.checkLocal c2607M c2607S 1) c2607t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c2607tl c2607tr (by decide +kernel) c2607tl_closed c2607tr_closed
noncomputable def c2607 : VerifiedNonhalting4 := ⟨c2607M,
  GhostNGram.check_neverHalts c2607M c2607S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2607t_closed)⟩
noncomputable def c2608M : Machine 4 := unpackMachine4 14110675457
noncomputable def c2608tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfdf0040c103f4cf000c0c30f0c3c3c
noncomputable def c2608tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33fcc3ff0ffc0e0ff4332303803f
noncomputable def c2608t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c2608tl c2608tr
noncomputable def c2608S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2608t⟩
theorem c2608tl_closed : every (GhostNGram.checkLocal c2608M c2608S 1) c2608tl.values = true := by
  decide +kernel
theorem c2608tr_closed : every (GhostNGram.checkLocal c2608M c2608S 1) c2608tr.values = true := by
  decide +kernel
theorem c2608t_closed : every (GhostNGram.checkLocal c2608M c2608S 1) c2608t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c2608tl c2608tr (by decide +kernel) c2608tl_closed c2608tr_closed
noncomputable def c2608 : VerifiedNonhalting4 := ⟨c2608M,
  GhostNGram.check_neverHalts c2608M c2608S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2608t_closed)⟩
noncomputable def c2609M : Machine 4 := unpackMachine4 14117075457
noncomputable def c2609t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0fccff30f83fd0ccbc3e33f7c010304cf000c3c30f0f3cfd
noncomputable def c2609S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2609t⟩
theorem c2609t_closed : every (GhostNGram.checkLocal c2609M c2609S 1) c2609t.values = true := by
  decide +kernel
noncomputable def c2609 : VerifiedNonhalting4 := ⟨c2609M,
  GhostNGram.check_neverHalts c2609M c2609S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2609t_closed)⟩
noncomputable def c2610M : Machine 4 := unpackMachine4 14120275457
noncomputable def c2610t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33fc33230fbc3ef0040c100c0cf0f0f03fd
noncomputable def c2610S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2610t⟩
theorem c2610t_closed : every (GhostNGram.checkLocal c2610M c2610S 1) c2610t.values = true := by
  decide +kernel
noncomputable def c2610 : VerifiedNonhalting4 := ⟨c2610M,
  GhostNGram.check_neverHalts c2610M c2610S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2610t_closed)⟩
noncomputable def c2611M : Machine 4 := unpackMachine4 14123475457
noncomputable def c2611t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcfff0fbc3f0cc83fdf0c8c3e33f7c010304cf000c3c30f0f3cfd
noncomputable def c2611S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2611t⟩
theorem c2611t_closed : every (GhostNGram.checkLocal c2611M c2611S 1) c2611t.values = true := by
  decide +kernel
noncomputable def c2611 : VerifiedNonhalting4 := ⟨c2611M,
  GhostNGram.check_neverHalts c2611M c2611S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2611t_closed)⟩
noncomputable def c2612M : Machine 4 := unpackMachine4 14136275457
noncomputable def c2612t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x33fcc3ff0fcc3e0ff4332f0f8cfd03040fdf0f0030f0c0cf0f007cfd
noncomputable def c2612S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2612t⟩
theorem c2612t_closed : every (GhostNGram.checkLocal c2612M c2612S 1) c2612t.values = true := by
  decide +kernel
noncomputable def c2612 : VerifiedNonhalting4 := ⟨c2612M,
  GhostNGram.check_neverHalts c2612M c2612S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2612t_closed)⟩
noncomputable def c2613M : Machine 4 := unpackMachine4 14139475457
noncomputable def c2613tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xadf6000f6b6fbd8003dad9ad200008040000003201000001be676b7c8000790000e000de437b5800018000000000602fb5800018004d6000123000391bdac4
noncomputable def c2613tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xadf600016fc00980035bfbef6000163f7bd800058f3d6e00132dc13580046a600260237ab800000643823d6e003f79407a808dbf50000dec4e0800011bd8ce
noncomputable def c2613t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3830439755181) c2613tl c2613tr
noncomputable def c2613S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x11bd011a00100018000), (unpackWindows 9 3 5 0x6f7bbef75becf5b80f5002609ac0038000), c2613t⟩
theorem c2613tl_closed : every (GhostNGram.checkLocal c2613M c2613S 2) c2613tl.values = true := by
  decide +kernel
theorem c2613tr_closed : every (GhostNGram.checkLocal c2613M c2613S 2) c2613tr.values = true := by
  decide +kernel
theorem c2613t_closed : every (GhostNGram.checkLocal c2613M c2613S 2) c2613t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3830439755181) c2613tl c2613tr (by decide +kernel) c2613tl_closed c2613tr_closed
noncomputable def c2613 : VerifiedNonhalting4 := ⟨c2613M,
  GhostNGram.check_neverHalts c2613M c2613S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2613t_closed)⟩
noncomputable def c2614M : Machine 4 := unpackMachine4 14142675457
noncomputable def c2614t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfff3ffc3e0cc8c3e03ffc010304c3c00c0cf0f0f03fd
noncomputable def c2614S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2614t⟩
theorem c2614t_closed : every (GhostNGram.checkLocal c2614M c2614S 1) c2614t.values = true := by
  decide +kernel
noncomputable def c2614 : VerifiedNonhalting4 := ⟨c2614M,
  GhostNGram.check_neverHalts c2614M c2614S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2614t_closed)⟩
noncomputable def c2615M : Machine 4 := unpackMachine4 14081875477
noncomputable def c2615t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0fccff0ff7c320cc80c133f4cf000c3c30f0f3cfd
noncomputable def c2615S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2615t⟩
theorem c2615t_closed : every (GhostNGram.checkLocal c2615M c2615S 1) c2615t.values = true := by
  decide +kernel
noncomputable def c2615 : VerifiedNonhalting4 := ⟨c2615M,
  GhostNGram.check_neverHalts c2615M c2615S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2615t_closed)⟩
noncomputable def c2616M : Machine 4 := unpackMachine4 14273875497
noncomputable def c2616tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cfd0ff70fdc3040fd33f7cf0f0f3c3000c0c3033c00c1
noncomputable def c2616tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ffcfff00cc3ff0ff3323ccb0323ff7ffd0ccbf32
noncomputable def c2616t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c2616tl c2616tr
noncomputable def c2616S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2616t⟩
theorem c2616tl_closed : every (GhostNGram.checkLocal c2616M c2616S 1) c2616tl.values = true := by
  decide +kernel
theorem c2616tr_closed : every (GhostNGram.checkLocal c2616M c2616S 1) c2616tr.values = true := by
  decide +kernel
theorem c2616t_closed : every (GhostNGram.checkLocal c2616M c2616S 1) c2616t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c2616tl c2616tr (by decide +kernel) c2616tl_closed c2616tr_closed
noncomputable def c2616 : VerifiedNonhalting4 := ⟨c2616M,
  GhostNGram.check_neverHalts c2616M c2616S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2616t_closed)⟩
noncomputable def c2617M : Machine 4 := unpackMachine4 14913875497
noncomputable def c2617t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c3f33fc3320ff7c32f0cc0c133f4cf000c3c30f0f3cfd
noncomputable def c2617S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2617t⟩
theorem c2617t_closed : every (GhostNGram.checkLocal c2617M c2617S 1) c2617t.values = true := by
  decide +kernel
noncomputable def c2617 : VerifiedNonhalting4 := ⟨c2617M,
  GhostNGram.check_neverHalts c2617M c2617S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2617t_closed)⟩
noncomputable def c2618M : Machine 4 := unpackMachine4 14081875537
noncomputable def c2618t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ffc33233fc3c1fff00c10ff43fc33f3cfc3fc003033c03f0f0f0ffc
noncomputable def c2618S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2618t⟩
theorem c2618t_closed : every (GhostNGram.checkLocal c2618M c2618S 1) c2618t.values = true := by
  decide +kernel
noncomputable def c2618 : VerifiedNonhalting4 := ⟨c2618M,
  GhostNGram.check_neverHalts c2618M c2618S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2618t_closed)⟩
noncomputable def c2619M : Machine 4 := unpackMachine4 14110675577
noncomputable def c2619t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcff0cc8cce0cfc0c100c0cf0f0f03fd
noncomputable def c2619S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2619t⟩
theorem c2619t_closed : every (GhostNGram.checkLocal c2619M c2619S 1) c2619t.values = true := by
  decide +kernel
noncomputable def c2619 : VerifiedNonhalting4 := ⟨c2619M,
  GhostNGram.check_neverHalts c2619M c2619S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2619t_closed)⟩
noncomputable def c2620M : Machine 4 := unpackMachine4 15429075217
noncomputable def c2620tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fc10f04fc13307c010307cc1cfc0cf00fc00f000c3030c3c0ff0
noncomputable def c2620tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ffff3fcffff0fff0ef00ccff0c38c0ef03bffdf3f43fd0cc8f0e
noncomputable def c2620t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c2620tl c2620tr
noncomputable def c2620S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2620t⟩
theorem c2620tl_closed : every (GhostNGram.checkLocal c2620M c2620S 1) c2620tl.values = true := by
  decide +kernel
theorem c2620tr_closed : every (GhostNGram.checkLocal c2620M c2620S 1) c2620tr.values = true := by
  decide +kernel
theorem c2620t_closed : every (GhostNGram.checkLocal c2620M c2620S 1) c2620t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c2620tl c2620tr (by decide +kernel) c2620tl_closed c2620tr_closed
noncomputable def c2620 : VerifiedNonhalting4 := ⟨c2620M,
  GhostNGram.check_neverHalts c2620M c2620S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2620t_closed)⟩
noncomputable def c2621M : Machine 4 := unpackMachine4 15432275217
noncomputable def c2621tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff4cc1f307c3df3c00c100c303033c30c1
noncomputable def c2621tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3fff0ef00ccfffcc830efff43323cc8f0e
noncomputable def c2621t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c2621tl c2621tr
noncomputable def c2621S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2621t⟩
theorem c2621tl_closed : every (GhostNGram.checkLocal c2621M c2621S 1) c2621tl.values = true := by
  decide +kernel
theorem c2621tr_closed : every (GhostNGram.checkLocal c2621M c2621S 1) c2621tr.values = true := by
  decide +kernel
theorem c2621t_closed : every (GhostNGram.checkLocal c2621M c2621S 1) c2621t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c2621tl c2621tr (by decide +kernel) c2621tl_closed c2621tr_closed
noncomputable def c2621 : VerifiedNonhalting4 := ⟨c2621M,
  GhostNGram.check_neverHalts c2621M c2621S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2621t_closed)⟩
noncomputable def c2622M : Machine 4 := unpackMachine4 15448275217
noncomputable def c2622tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x11c0def7e80470f7bdfa011c69fa7d8af70000dfa011c006f7e8000efd49e4011c0dfa7d800000000601ab40000180000e000de4011c3dfa7d8
noncomputable def c2622tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x55af7ead26ad58003d21002a3d4bad41568dfab49055a0001634000006fa9d0470fd3dfa000000032010000fd488040006a4fa9d
noncomputable def c2622tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 76346750952) c2622tll c2622tlr
noncomputable def c2622trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x156807a92e002afd5bcd8008bf4fd6100000190e080006a44382002237bf584008bdefd610000fd4a3540006ade8d5057a01bf584008e9efd61
noncomputable def c2622trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x22fd5b1ec0088dfac4b0022f7eb12c008e9fac4b002a000dafc00abf526bf0001a7ea51800a8dfa976ab56000100c15e807ac4b
noncomputable def c2622tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 64989510) c2622trl c2622trr
noncomputable def c2622t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 92050271049) c2622tl c2622tr
noncomputable def c2622S : GhostNGram.Certificate 4 := ⟨(unpackWindows 13 3 5 0x69fa7bf437e803d3f567ea4fd3f4f7bdef1bde01bc0018000), (unpackWindows 6 3 5 0x15e801500220ab6ad58000), c2622t⟩
theorem c2622tll_closed : every (GhostNGram.checkLocal c2622M c2622S 2) c2622tll.values = true := by
  decide +kernel
theorem c2622tlr_closed : every (GhostNGram.checkLocal c2622M c2622S 2) c2622tlr.values = true := by
  decide +kernel
theorem c2622tl_closed : every (GhostNGram.checkLocal c2622M c2622S 2) c2622tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 76346750952) c2622tll c2622tlr (by decide +kernel) c2622tll_closed c2622tlr_closed
theorem c2622trl_closed : every (GhostNGram.checkLocal c2622M c2622S 2) c2622trl.values = true := by
  decide +kernel
theorem c2622trr_closed : every (GhostNGram.checkLocal c2622M c2622S 2) c2622trr.values = true := by
  decide +kernel
theorem c2622tr_closed : every (GhostNGram.checkLocal c2622M c2622S 2) c2622tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 64989510) c2622trl c2622trr (by decide +kernel) c2622trl_closed c2622trr_closed
theorem c2622t_closed : every (GhostNGram.checkLocal c2622M c2622S 2) c2622t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 92050271049) c2622tl c2622tr (by decide +kernel) c2622tl_closed c2622tr_closed
noncomputable def c2622 : VerifiedNonhalting4 := ⟨c2622M,
  GhostNGram.check_neverHalts c2622M c2622S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2622t_closed)⟩
noncomputable def c2623M : Machine 4 := unpackMachine4 15451475217
noncomputable def c2623tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x4db6b5ada4136e216b6904db0b5ada66d58003c2100010d566740005b5599d04da3c42da4136800058d000f6b6ab000000003201000f886ab0000000001806ad000006000038003790000f0b6ab00000006f99d
noncomputable def c2623tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x9dada6d700278869b5c009c2da6d79b56000100c00042da84e00016b6a13800980036bf00276b5b4d8009e216d3600270b5b4d8136807882e00010d40e080005b5038200263c434d8000621a84e
noncomputable def c2623t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 410498) c2623tl c2623tr
noncomputable def c2623S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x2d6d42dac43401e2d6b42d6c42c3c400018000), (unpackWindows 4 3 5 0x2609b66d58000), c2623t⟩
theorem c2623tl_closed : every (GhostNGram.checkLocal c2623M c2623S 2) c2623tl.values = true := by
  decide +kernel
theorem c2623tr_closed : every (GhostNGram.checkLocal c2623M c2623S 2) c2623tr.values = true := by
  decide +kernel
theorem c2623t_closed : every (GhostNGram.checkLocal c2623M c2623S 2) c2623t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 410498) c2623tl c2623tr (by decide +kernel) c2623tl_closed c2623tr_closed
noncomputable def c2623 : VerifiedNonhalting4 := ⟨c2623M,
  GhostNGram.check_neverHalts c2623M c2623S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2623t_closed)⟩
noncomputable def c2624M : Machine 4 := unpackMachine4 15454675217
noncomputable def c2624tll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 9 0x5cd00000b0d0001da6993dc0000871a699780000000031004d2d000370f680000000000c00d2c8000003000001c00033c40d2d070f70f68
noncomputable def c2624tlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 8 0x1735c69a2d9405e100371a4901785c3dc6925734b0dc3dc4100001a64f5c75734b0000dc2100001a6997085734b3dc3dc41
noncomputable def c2624tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 3397405) c2624tll c2624tlr
noncomputable def c2624trl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 8 0x5cf71a7a18000071a69e560005c371a7a1805cd0037122e00054f71a69e400000031070200001a65c1c0805cd70f7122e
noncomputable def c2624trr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 8 0x5cd2cf71a41ac000071a7955f5cd2c371a41ac00170000cd3f00001a69e200c00170dc4a1370005cf71284dc001769a64d3f
noncomputable def c2624tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 408240936454147) c2624trl c2624trr
noncomputable def c2624t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 90425432697) c2624tl c2624tr
noncomputable def c2624S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 6 0x70f7000dc3dc68371a71a69a6993dc3c370f0000c0000), (unpackWindows 4 3 6 0x5c05cd5cd2c0000), c2624t⟩
theorem c2624tll_closed : every (GhostNGram.checkLocal c2624M c2624S 2) c2624tll.values = true := by
  decide +kernel
theorem c2624tlr_closed : every (GhostNGram.checkLocal c2624M c2624S 2) c2624tlr.values = true := by
  decide +kernel
theorem c2624tl_closed : every (GhostNGram.checkLocal c2624M c2624S 2) c2624tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 3397405) c2624tll c2624tlr (by decide +kernel) c2624tll_closed c2624tlr_closed
theorem c2624trl_closed : every (GhostNGram.checkLocal c2624M c2624S 2) c2624trl.values = true := by
  decide +kernel
theorem c2624trr_closed : every (GhostNGram.checkLocal c2624M c2624S 2) c2624trr.values = true := by
  decide +kernel
theorem c2624tr_closed : every (GhostNGram.checkLocal c2624M c2624S 2) c2624tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 408240936454147) c2624trl c2624trr (by decide +kernel) c2624trl_closed c2624trr_closed
theorem c2624t_closed : every (GhostNGram.checkLocal c2624M c2624S 2) c2624t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 90425432697) c2624tl c2624tr (by decide +kernel) c2624tl_closed c2624tr_closed
noncomputable def c2624 : VerifiedNonhalting4 := ⟨c2624M,
  GhostNGram.check_neverHalts c2624M c2624S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2624t_closed)⟩
noncomputable def c2625M : Machine 4 := unpackMachine4 15461075217
noncomputable def c2625tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fd3307cc1f0f7cf000c303033c00c1
noncomputable def c2625tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ffc0333fcf3efff43320cfbf3e
noncomputable def c2625t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c2625tl c2625tr
noncomputable def c2625S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2625t⟩
theorem c2625tl_closed : every (GhostNGram.checkLocal c2625M c2625S 1) c2625tl.values = true := by
  decide +kernel
theorem c2625tr_closed : every (GhostNGram.checkLocal c2625M c2625S 1) c2625tr.values = true := by
  decide +kernel
theorem c2625t_closed : every (GhostNGram.checkLocal c2625M c2625S 1) c2625t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c2625tl c2625tr (by decide +kernel) c2625tl_closed c2625tr_closed
noncomputable def c2625 : VerifiedNonhalting4 := ⟨c2625M,
  GhostNGram.check_neverHalts c2625M c2625S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2625t_closed)⟩
noncomputable def c2626M : Machine 4 := unpackMachine4 15464275217
noncomputable def c2626t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf00ccff3cf83320cfbf3ef0f4cc1f304cf000c303003043fd
noncomputable def c2626S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2626t⟩
theorem c2626t_closed : every (GhostNGram.checkLocal c2626M c2626S 1) c2626t.values = true := by
  decide +kernel
noncomputable def c2626 : VerifiedNonhalting4 := ⟨c2626M,
  GhostNGram.check_neverHalts c2626M c2626S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2626t_closed)⟩
noncomputable def c2627M : Machine 4 := unpackMachine4 15480275217
noncomputable def c2627tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3f3f4f03d033f43cfd00304f0c1000c3c0300c3c3f0c1
noncomputable def c2627tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc3fc333f3ccfff33f3ccfbf33e00ff403320ccfbf003
noncomputable def c2627t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261373) c2627tl c2627tr
noncomputable def c2627S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xfcf0c0), c2627t⟩
theorem c2627tl_closed : every (GhostNGram.checkLocal c2627M c2627S 2) c2627tl.values = true := by
  decide +kernel
theorem c2627tr_closed : every (GhostNGram.checkLocal c2627M c2627S 2) c2627tr.values = true := by
  decide +kernel
theorem c2627t_closed : every (GhostNGram.checkLocal c2627M c2627S 2) c2627t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261373) c2627tl c2627tr (by decide +kernel) c2627tl_closed c2627tr_closed
noncomputable def c2627 : VerifiedNonhalting4 := ⟨c2627M,
  GhostNGram.check_neverHalts c2627M c2627S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2627t_closed)⟩
noncomputable def c2628M : Machine 4 := unpackMachine4 15499475217
noncomputable def c2628tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcff7cfd0ff70fdf0f40fd33f40c1c007c0133c003030c3c30f3c30c1
noncomputable def c2628tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cfff0fccfff00cc0ef038c3f3cc8332ccc8c32fff7032f0cbf32
noncomputable def c2628t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c2628tl c2628tr
noncomputable def c2628S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2628t⟩
theorem c2628tl_closed : every (GhostNGram.checkLocal c2628M c2628S 1) c2628tl.values = true := by
  decide +kernel
theorem c2628tr_closed : every (GhostNGram.checkLocal c2628M c2628S 1) c2628tr.values = true := by
  decide +kernel
theorem c2628t_closed : every (GhostNGram.checkLocal c2628M c2628S 1) c2628t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c2628tl c2628tr (by decide +kernel) c2628tl_closed c2628tr_closed
noncomputable def c2628 : VerifiedNonhalting4 := ⟨c2628M,
  GhostNGram.check_neverHalts c2628M c2628S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2628t_closed)⟩
noncomputable def c2629M : Machine 4 := unpackMachine4 15531475217
noncomputable def c2629tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfd0307c3d33f700100c3c3033c3c01
noncomputable def c2629tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33ffc03f0fcc3e30cbc320ccbc3e
noncomputable def c2629t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c2629tl c2629tr
noncomputable def c2629S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2629t⟩
theorem c2629tl_closed : every (GhostNGram.checkLocal c2629M c2629S 1) c2629tl.values = true := by
  decide +kernel
theorem c2629tr_closed : every (GhostNGram.checkLocal c2629M c2629S 1) c2629tr.values = true := by
  decide +kernel
theorem c2629t_closed : every (GhostNGram.checkLocal c2629M c2629S 1) c2629t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c2629tl c2629tr (by decide +kernel) c2629tl_closed c2629tr_closed
noncomputable def c2629 : VerifiedNonhalting4 := ⟨c2629M,
  GhostNGram.check_neverHalts c2629M c2629S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2629t_closed)⟩
noncomputable def c2630M : Machine 4 := unpackMachine4 15557075217
noncomputable def c2630tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff0ffc3cf00fc33f003c30f000c303030c0cf0
noncomputable def c2630tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfdc3f4fc1ff07c3df3043c103070c133073c1
noncomputable def c2630tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15361) c2630tll c2630tlr
noncomputable def c2630trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0ef03b3323ccbf32fff70320ff73fd3ff4332
noncomputable def c2630trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffccfff3fcffff00cc3fcc38f0efc3bc3f
noncomputable def c2630tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 782) c2630trl c2630trr
noncomputable def c2630t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c2630tl c2630tr
noncomputable def c2630S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2630t⟩
theorem c2630tll_closed : every (GhostNGram.checkLocal c2630M c2630S 1) c2630tll.values = true := by
  decide +kernel
theorem c2630tlr_closed : every (GhostNGram.checkLocal c2630M c2630S 1) c2630tlr.values = true := by
  decide +kernel
theorem c2630tl_closed : every (GhostNGram.checkLocal c2630M c2630S 1) c2630tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15361) c2630tll c2630tlr (by decide +kernel) c2630tll_closed c2630tlr_closed
theorem c2630trl_closed : every (GhostNGram.checkLocal c2630M c2630S 1) c2630trl.values = true := by
  decide +kernel
theorem c2630trr_closed : every (GhostNGram.checkLocal c2630M c2630S 1) c2630trr.values = true := by
  decide +kernel
theorem c2630tr_closed : every (GhostNGram.checkLocal c2630M c2630S 1) c2630tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 782) c2630trl c2630trr (by decide +kernel) c2630trl_closed c2630trr_closed
theorem c2630t_closed : every (GhostNGram.checkLocal c2630M c2630S 1) c2630t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c2630tl c2630tr (by decide +kernel) c2630tl_closed c2630tr_closed
noncomputable def c2630 : VerifiedNonhalting4 := ⟨c2630M,
  GhostNGram.check_neverHalts c2630M c2630S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2630t_closed)⟩
noncomputable def c2631M : Machine 4 := unpackMachine4 15560275217
noncomputable def c2631tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcff7cfd0ff70fdf0f40fd33f40c1c007c0133c003030c3c30f3c30c1
noncomputable def c2631tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cfff0fccfff00cc0ef038c3f3cc8332ccc8c32fff7032f0cbf32
noncomputable def c2631t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c2631tl c2631tr
noncomputable def c2631S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2631t⟩
theorem c2631tl_closed : every (GhostNGram.checkLocal c2631M c2631S 1) c2631tl.values = true := by
  decide +kernel
theorem c2631tr_closed : every (GhostNGram.checkLocal c2631M c2631S 1) c2631tr.values = true := by
  decide +kernel
theorem c2631t_closed : every (GhostNGram.checkLocal c2631M c2631S 1) c2631t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c2631tl c2631tr (by decide +kernel) c2631tl_closed c2631tr_closed
noncomputable def c2631 : VerifiedNonhalting4 := ⟨c2631M,
  GhostNGram.check_neverHalts c2631M c2631S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2631t_closed)⟩
noncomputable def c2632M : Machine 4 := unpackMachine4 15563475217
noncomputable def c2632tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xff73fdf0f40fdc3f7c010304cf000c0c30f3c30c1
noncomputable def c2632tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ffcfff03bc0330fcf32fcc8332fff7032ccc8c0e
noncomputable def c2632t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c2632tl c2632tr
noncomputable def c2632S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2632t⟩
theorem c2632tl_closed : every (GhostNGram.checkLocal c2632M c2632S 1) c2632tl.values = true := by
  decide +kernel
theorem c2632tr_closed : every (GhostNGram.checkLocal c2632M c2632S 1) c2632tr.values = true := by
  decide +kernel
theorem c2632t_closed : every (GhostNGram.checkLocal c2632M c2632S 1) c2632t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c2632tl c2632tr (by decide +kernel) c2632tl_closed c2632tr_closed
noncomputable def c2632 : VerifiedNonhalting4 := ⟨c2632M,
  GhostNGram.check_neverHalts c2632M c2632S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2632t_closed)⟩
noncomputable def c2633M : Machine 4 := unpackMachine4 15566675217
noncomputable def c2633tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33fd3ff70fdf0f40fd0ff7c010304cf000c0c30f3c30c1
noncomputable def c2633tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfff3ffc03f03b00330fcf32fcc833200cb032ccc8c0e
noncomputable def c2633t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c2633tl c2633tr
noncomputable def c2633S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2633t⟩
theorem c2633tl_closed : every (GhostNGram.checkLocal c2633M c2633S 1) c2633tl.values = true := by
  decide +kernel
theorem c2633tr_closed : every (GhostNGram.checkLocal c2633M c2633S 1) c2633tr.values = true := by
  decide +kernel
theorem c2633t_closed : every (GhostNGram.checkLocal c2633M c2633S 1) c2633t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c2633tl c2633tr (by decide +kernel) c2633tl_closed c2633tr_closed
noncomputable def c2633 : VerifiedNonhalting4 := ⟨c2633M,
  GhostNGram.check_neverHalts c2633M c2633S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2633t_closed)⟩
noncomputable def c2634M : Machine 4 := unpackMachine4 15576275217
noncomputable def c2634tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc3f43fdf0f703d30f40fdc307c010304cf000c0c30f3c003d
noncomputable def c2634tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33ffcfff00fc0e300cc3ffccb3323ccb0323ff7ffd0cc8c0e
noncomputable def c2634t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c2634tl c2634tr
noncomputable def c2634S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2634t⟩
theorem c2634tl_closed : every (GhostNGram.checkLocal c2634M c2634S 1) c2634tl.values = true := by
  decide +kernel
theorem c2634tr_closed : every (GhostNGram.checkLocal c2634M c2634S 1) c2634tr.values = true := by
  decide +kernel
theorem c2634t_closed : every (GhostNGram.checkLocal c2634M c2634S 1) c2634t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c2634tl c2634tr (by decide +kernel) c2634tl_closed c2634tr_closed
noncomputable def c2634 : VerifiedNonhalting4 := ⟨c2634M,
  GhostNGram.check_neverHalts c2634M c2634S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2634t_closed)⟩
noncomputable def c2635M : Machine 4 := unpackMachine4 15579475217
noncomputable def c2635tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc307c010304cf000c0c30f0c3cf0
noncomputable def c2635tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfff73fd3ff7cfd03f70fd33f43fd
noncomputable def c2635tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c2635tll c2635tlr
noncomputable def c2635tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3ffc3f33ffc03303bc0e30fc00e3ccbf320ccb03230cbc32cccb00e
noncomputable def c2635t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c2635tl c2635tr
noncomputable def c2635S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2635t⟩
theorem c2635tll_closed : every (GhostNGram.checkLocal c2635M c2635S 1) c2635tll.values = true := by
  decide +kernel
theorem c2635tlr_closed : every (GhostNGram.checkLocal c2635M c2635S 1) c2635tlr.values = true := by
  decide +kernel
theorem c2635tl_closed : every (GhostNGram.checkLocal c2635M c2635S 1) c2635tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c2635tll c2635tlr (by decide +kernel) c2635tll_closed c2635tlr_closed
theorem c2635tr_closed : every (GhostNGram.checkLocal c2635M c2635S 1) c2635tr.values = true := by
  decide +kernel
theorem c2635t_closed : every (GhostNGram.checkLocal c2635M c2635S 1) c2635t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c2635tl c2635tr (by decide +kernel) c2635tl_closed c2635tr_closed
noncomputable def c2635 : VerifiedNonhalting4 := ⟨c2635M,
  GhostNGram.check_neverHalts c2635M c2635S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2635t_closed)⟩
noncomputable def c2636M : Machine 4 := unpackMachine4 15582675217
noncomputable def c2636tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc307c010307cf000c0c3033c0c01
noncomputable def c2636tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0cbffd00cb3fd03f70fd0ff4ffd
noncomputable def c2636tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c2636tll c2636tlr
noncomputable def c2636trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc0ef03800eccc8f32fccb00e
noncomputable def c2636trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ffc3f33ff03f300fc0300fcc3f
noncomputable def c2636tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12291) c2636trl c2636trr
noncomputable def c2636t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c2636tl c2636tr
noncomputable def c2636S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2636t⟩
theorem c2636tll_closed : every (GhostNGram.checkLocal c2636M c2636S 1) c2636tll.values = true := by
  decide +kernel
theorem c2636tlr_closed : every (GhostNGram.checkLocal c2636M c2636S 1) c2636tlr.values = true := by
  decide +kernel
theorem c2636tl_closed : every (GhostNGram.checkLocal c2636M c2636S 1) c2636tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c2636tll c2636tlr (by decide +kernel) c2636tll_closed c2636tlr_closed
theorem c2636trl_closed : every (GhostNGram.checkLocal c2636M c2636S 1) c2636trl.values = true := by
  decide +kernel
theorem c2636trr_closed : every (GhostNGram.checkLocal c2636M c2636S 1) c2636trr.values = true := by
  decide +kernel
theorem c2636tr_closed : every (GhostNGram.checkLocal c2636M c2636S 1) c2636tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12291) c2636trl c2636trr (by decide +kernel) c2636trl_closed c2636trr_closed
theorem c2636t_closed : every (GhostNGram.checkLocal c2636M c2636S 1) c2636t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c2636tl c2636tr (by decide +kernel) c2636tl_closed c2636tr_closed
noncomputable def c2636 : VerifiedNonhalting4 := ⟨c2636M,
  GhostNGram.check_neverHalts c2636M c2636S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2636t_closed)⟩
noncomputable def c2637M : Machine 4 := unpackMachine4 15589075217
noncomputable def c2637tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3f43fdc3f7c3d03f4cfd0307cf0f007c3000c0c3033c30c1
noncomputable def c2637tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33ffcff30ffc3ef00fc3ffccb3323ccb0323ff7ffd0cc8c3e
noncomputable def c2637t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c2637tl c2637tr
noncomputable def c2637S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2637t⟩
theorem c2637tl_closed : every (GhostNGram.checkLocal c2637M c2637S 1) c2637tl.values = true := by
  decide +kernel
theorem c2637tr_closed : every (GhostNGram.checkLocal c2637M c2637S 1) c2637tr.values = true := by
  decide +kernel
theorem c2637t_closed : every (GhostNGram.checkLocal c2637M c2637S 1) c2637t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c2637tl c2637tr (by decide +kernel) c2637tl_closed c2637tr_closed
noncomputable def c2637 : VerifiedNonhalting4 := ⟨c2637M,
  GhostNGram.check_neverHalts c2637M c2637S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2637t_closed)⟩
noncomputable def c2638M : Machine 4 := unpackMachine4 15592275217
noncomputable def c2638tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xff73fdf0f40fdc3f7c010304cf000c0c30f3c30c1
noncomputable def c2638tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ffcfff0fbc0330fcf32fcc8332fff7032ccc8c3e
noncomputable def c2638t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c2638tl c2638tr
noncomputable def c2638S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2638t⟩
theorem c2638tl_closed : every (GhostNGram.checkLocal c2638M c2638S 1) c2638tl.values = true := by
  decide +kernel
theorem c2638tr_closed : every (GhostNGram.checkLocal c2638M c2638S 1) c2638tr.values = true := by
  decide +kernel
theorem c2638t_closed : every (GhostNGram.checkLocal c2638M c2638S 1) c2638t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c2638tl c2638tr (by decide +kernel) c2638tl_closed c2638tr_closed
noncomputable def c2638 : VerifiedNonhalting4 := ⟨c2638M,
  GhostNGram.check_neverHalts c2638M c2638S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2638t_closed)⟩
noncomputable def c2639M : Machine 4 := unpackMachine4 15595475217
noncomputable def c2639tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33fdf3f43fdc3f7c3d03f4cfd0307cf0f007c3000c0c3033c30c1
noncomputable def c2639tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33ffcff30ffc3ef00fc3ffccb3323ccbc32fff70320cc8c3e
noncomputable def c2639t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c2639tl c2639tr
noncomputable def c2639S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2639t⟩
theorem c2639tl_closed : every (GhostNGram.checkLocal c2639M c2639S 1) c2639tl.values = true := by
  decide +kernel
theorem c2639tr_closed : every (GhostNGram.checkLocal c2639M c2639S 1) c2639tr.values = true := by
  decide +kernel
theorem c2639t_closed : every (GhostNGram.checkLocal c2639M c2639S 1) c2639t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c2639tl c2639tr (by decide +kernel) c2639tl_closed c2639tr_closed
noncomputable def c2639 : VerifiedNonhalting4 := ⟨c2639M,
  GhostNGram.check_neverHalts c2639M c2639S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2639t_closed)⟩
noncomputable def c2640M : Machine 4 := unpackMachine4 15598675217
noncomputable def c2640tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xff73fdf0f40fdc3f7c010304cf000c0c30f3c30c1
noncomputable def c2640tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ffcfff0fbc0330fcf32fcc8332fff7032ccc8c3e
noncomputable def c2640t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c2640tl c2640tr
noncomputable def c2640S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2640t⟩
theorem c2640tl_closed : every (GhostNGram.checkLocal c2640M c2640S 1) c2640tl.values = true := by
  decide +kernel
theorem c2640tr_closed : every (GhostNGram.checkLocal c2640M c2640S 1) c2640tr.values = true := by
  decide +kernel
theorem c2640t_closed : every (GhostNGram.checkLocal c2640M c2640S 1) c2640t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c2640tl c2640tr (by decide +kernel) c2640tl_closed c2640tr_closed
noncomputable def c2640 : VerifiedNonhalting4 := ⟨c2640M,
  GhostNGram.check_neverHalts c2640M c2640S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2640t_closed)⟩
noncomputable def c2641M : Machine 4 := unpackMachine4 15608275217
noncomputable def c2641tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xff73fd33f40fdc3f7cfdc307c010304cf000c0c30f3c3c3d
noncomputable def c2641tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfff3fcc3ff0fbc03f0fcf32fcc8332fff7032ccc8c3e
noncomputable def c2641t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c2641tl c2641tr
noncomputable def c2641S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2641t⟩
theorem c2641tl_closed : every (GhostNGram.checkLocal c2641M c2641S 1) c2641tl.values = true := by
  decide +kernel
theorem c2641tr_closed : every (GhostNGram.checkLocal c2641M c2641S 1) c2641tr.values = true := by
  decide +kernel
theorem c2641t_closed : every (GhostNGram.checkLocal c2641M c2641S 1) c2641t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c2641tl c2641tr (by decide +kernel) c2641tl_closed c2641tr_closed
noncomputable def c2641 : VerifiedNonhalting4 := ⟨c2641M,
  GhostNGram.check_neverHalts c2641M c2641S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2641t_closed)⟩
noncomputable def c2642M : Machine 4 := unpackMachine4 15614675217
noncomputable def c2642tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcff4ffdc3f7c3d03f43fdc307c010304cf000c0c30f3c0c3d
noncomputable def c2642tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfff3fc0fff00cc3fc3fff3230fb332c0c83323ccbc3e
noncomputable def c2642t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c2642tl c2642tr
noncomputable def c2642S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2642t⟩
theorem c2642tl_closed : every (GhostNGram.checkLocal c2642M c2642S 1) c2642tl.values = true := by
  decide +kernel
theorem c2642tr_closed : every (GhostNGram.checkLocal c2642M c2642S 1) c2642tr.values = true := by
  decide +kernel
theorem c2642t_closed : every (GhostNGram.checkLocal c2642M c2642S 1) c2642t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c2642tl c2642tr (by decide +kernel) c2642tl_closed c2642tr_closed
noncomputable def c2642 : VerifiedNonhalting4 := ⟨c2642M,
  GhostNGram.check_neverHalts c2642M c2642S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2642t_closed)⟩
noncomputable def c2643M : Machine 4 := unpackMachine4 15617875217
noncomputable def c2643tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xffdf0f43fdcff40c100c0cf0f3c30c1
noncomputable def c2643tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cffc00fc0333fff320ccb3323cc8003
noncomputable def c2643t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c2643tl c2643tr
noncomputable def c2643S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2643t⟩
theorem c2643tl_closed : every (GhostNGram.checkLocal c2643M c2643S 1) c2643tl.values = true := by
  decide +kernel
theorem c2643tr_closed : every (GhostNGram.checkLocal c2643M c2643S 1) c2643tr.values = true := by
  decide +kernel
theorem c2643t_closed : every (GhostNGram.checkLocal c2643M c2643S 1) c2643t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c2643tl c2643tr (by decide +kernel) c2643tl_closed c2643tr_closed
noncomputable def c2643 : VerifiedNonhalting4 := ⟨c2643M,
  GhostNGram.check_neverHalts c2643M c2643S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2643t_closed)⟩
noncomputable def c2644M : Machine 4 := unpackMachine4 15745875337
noncomputable def c2644t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c0333ffc3d0ff43323033c0c00c0cf000300c1
noncomputable def c2644S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2644t⟩
theorem c2644t_closed : every (GhostNGram.checkLocal c2644M c2644S 1) c2644t.values = true := by
  decide +kernel
noncomputable def c2644 : VerifiedNonhalting4 := ⟨c2644M,
  GhostNGram.check_neverHalts c2644M c2644S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2644t_closed)⟩
noncomputable def c2645M : Machine 4 := unpackMachine4 15745875497
noncomputable def c2645t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33fc3fd0ccbc03f0f00c100c0cf030f3c3d
noncomputable def c2645S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2645t⟩
theorem c2645t_closed : every (GhostNGram.checkLocal c2645M c2645S 1) c2645t.values = true := by
  decide +kernel
noncomputable def c2645 : VerifiedNonhalting4 := ⟨c2645M,
  GhostNGram.check_neverHalts c2645M c2645S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2645t_closed)⟩
noncomputable def c2646M : Machine 4 := unpackMachine4 15745875597
noncomputable def c2646t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfff3ffc030ff433203fc0c130f4c3c00c0cf0f0f3c3d
noncomputable def c2646S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2646t⟩
theorem c2646t_closed : every (GhostNGram.checkLocal c2646M c2646S 1) c2646t.values = true := by
  decide +kernel
noncomputable def c2646 : VerifiedNonhalting4 := ⟨c2646M,
  GhostNGram.check_neverHalts c2646M c2646S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2646t_closed)⟩
noncomputable def c2647M : Machine 4 := unpackMachine4 15809875217
noncomputable def c2647t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcff0ff4332f00cc3d00c0cf00307c3d
noncomputable def c2647S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2647t⟩
theorem c2647t_closed : every (GhostNGram.checkLocal c2647M c2647S 1) c2647t.values = true := by
  decide +kernel
noncomputable def c2647 : VerifiedNonhalting4 := ⟨c2647M,
  GhostNGram.check_neverHalts c2647M c2647S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2647t_closed)⟩
noncomputable def c2648M : Machine 4 := unpackMachine4 15883475217
noncomputable def c2648tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xff73fdf0f40fdc3f7c010304cf000c0c30f3c30c1
noncomputable def c2648tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ffcfff03bc0330fcf32fcc8332fff7032ccc8c0e
noncomputable def c2648t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c2648tl c2648tr
noncomputable def c2648S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2648t⟩
theorem c2648tl_closed : every (GhostNGram.checkLocal c2648M c2648S 1) c2648tl.values = true := by
  decide +kernel
theorem c2648tr_closed : every (GhostNGram.checkLocal c2648M c2648S 1) c2648tr.values = true := by
  decide +kernel
theorem c2648t_closed : every (GhostNGram.checkLocal c2648M c2648S 1) c2648t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c2648tl c2648tr (by decide +kernel) c2648tl_closed c2648tr_closed
noncomputable def c2648 : VerifiedNonhalting4 := ⟨c2648M,
  GhostNGram.check_neverHalts c2648M c2648S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2648t_closed)⟩
noncomputable def c2649M : Machine 4 := unpackMachine4 15915475217
noncomputable def c2649t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x33ffc03f0fcc3ef0c8332f0fbcfdf0f4cfdf004030f0c0cf003043fd
noncomputable def c2649S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2649t⟩
theorem c2649t_closed : every (GhostNGram.checkLocal c2649M c2649S 1) c2649t.values = true := by
  decide +kernel
noncomputable def c2649 : VerifiedNonhalting4 := ⟨c2649M,
  GhostNGram.check_neverHalts c2649M c2649S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2649t_closed)⟩
noncomputable def c2650M : Machine 4 := unpackMachine4 15947475217
noncomputable def c2650tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33fd3ff70fdf0f40fd0ff7c010304cf000c0c30f3c30c1
noncomputable def c2650tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ffcfff00cc3ff0fff32303b332c0c83323ccbc0e
noncomputable def c2650t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c2650tl c2650tr
noncomputable def c2650S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2650t⟩
theorem c2650tl_closed : every (GhostNGram.checkLocal c2650M c2650S 1) c2650tl.values = true := by
  decide +kernel
theorem c2650tr_closed : every (GhostNGram.checkLocal c2650M c2650S 1) c2650tr.values = true := by
  decide +kernel
theorem c2650t_closed : every (GhostNGram.checkLocal c2650M c2650S 1) c2650t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c2650tl c2650tr (by decide +kernel) c2650tl_closed c2650tr_closed
noncomputable def c2650 : VerifiedNonhalting4 := ⟨c2650M,
  GhostNGram.check_neverHalts c2650M c2650S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2650t_closed)⟩
noncomputable def c2651M : Machine 4 := unpackMachine4 15979475217
noncomputable def c2651tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3f7c3d33f7c0100c3c3033c00c1
noncomputable def c2651tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33fcc3ff0ffc3ef0c833230fbc03
noncomputable def c2651t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c2651tl c2651tr
noncomputable def c2651S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2651t⟩
theorem c2651tl_closed : every (GhostNGram.checkLocal c2651M c2651S 1) c2651tl.values = true := by
  decide +kernel
theorem c2651tr_closed : every (GhostNGram.checkLocal c2651M c2651S 1) c2651tr.values = true := by
  decide +kernel
theorem c2651t_closed : every (GhostNGram.checkLocal c2651M c2651S 1) c2651t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c2651tl c2651tr (by decide +kernel) c2651tl_closed c2651tr_closed
noncomputable def c2651 : VerifiedNonhalting4 := ⟨c2651M,
  GhostNGram.check_neverHalts c2651M c2651S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2651t_closed)⟩
noncomputable def c2652M : Machine 4 := unpackMachine4 16069075217
noncomputable def c2652tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff043c13f04cc1f0040c1f3073f033c03f003c0030c0c3c30c3c0ff0
noncomputable def c2652tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffffcff3fffc3ffc3bc3333fc30e303bc0efff4cfdf3f43fd0cc8f0e
noncomputable def c2652t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c2652tl c2652tr
noncomputable def c2652S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2652t⟩
theorem c2652tl_closed : every (GhostNGram.checkLocal c2652M c2652S 1) c2652tl.values = true := by
  decide +kernel
theorem c2652tr_closed : every (GhostNGram.checkLocal c2652M c2652S 1) c2652tr.values = true := by
  decide +kernel
theorem c2652t_closed : every (GhostNGram.checkLocal c2652M c2652S 1) c2652t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c2652tl c2652tr (by decide +kernel) c2652tl_closed c2652tr_closed
noncomputable def c2652 : VerifiedNonhalting4 := ⟨c2652M,
  GhostNGram.check_neverHalts c2652M c2652S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2652t_closed)⟩
noncomputable def c2653M : Machine 4 := unpackMachine4 16072275217
noncomputable def c2653tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfd0307c3d33f700100c3c3033c3c01
noncomputable def c2653tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33ffc33f0fcc0e30cbc320ccbc0e
noncomputable def c2653t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c2653tl c2653tr
noncomputable def c2653S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2653t⟩
theorem c2653tl_closed : every (GhostNGram.checkLocal c2653M c2653S 1) c2653tl.values = true := by
  decide +kernel
theorem c2653tr_closed : every (GhostNGram.checkLocal c2653M c2653S 1) c2653tr.values = true := by
  decide +kernel
theorem c2653t_closed : every (GhostNGram.checkLocal c2653M c2653S 1) c2653t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c2653tl c2653tr (by decide +kernel) c2653tl_closed c2653tr_closed
noncomputable def c2653 : VerifiedNonhalting4 := ⟨c2653M,
  GhostNGram.check_neverHalts c2653M c2653S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2653t_closed)⟩
noncomputable def c2654M : Machine 4 := unpackMachine4 16075475217
noncomputable def c2654tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3f43fdc3f7c3d03f4cfd0307cf0f007c3000c0c3033c30c1
noncomputable def c2654tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33ffcff30ffc0ef0cfc3ffccb3323ccb0323ff7ffd0cc8c0e
noncomputable def c2654t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c2654tl c2654tr
noncomputable def c2654S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2654t⟩
theorem c2654tl_closed : every (GhostNGram.checkLocal c2654M c2654S 1) c2654tl.values = true := by
  decide +kernel
theorem c2654tr_closed : every (GhostNGram.checkLocal c2654M c2654S 1) c2654tr.values = true := by
  decide +kernel
theorem c2654t_closed : every (GhostNGram.checkLocal c2654M c2654S 1) c2654t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c2654tl c2654tr (by decide +kernel) c2654tl_closed c2654tr_closed
noncomputable def c2654 : VerifiedNonhalting4 := ⟨c2654M,
  GhostNGram.check_neverHalts c2654M c2654S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2654t_closed)⟩
noncomputable def c2655M : Machine 4 := unpackMachine4 16078675217
noncomputable def c2655tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3f43fdc3f7c3d03f4cfd0307cf0f007c3000c0c3033c30c1
noncomputable def c2655tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33ffcff30ff033f0cfc3f3038f32fcc83323ff7ffdcccbc0e
noncomputable def c2655t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c2655tl c2655tr
noncomputable def c2655S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2655t⟩
theorem c2655tl_closed : every (GhostNGram.checkLocal c2655M c2655S 1) c2655tl.values = true := by
  decide +kernel
theorem c2655tr_closed : every (GhostNGram.checkLocal c2655M c2655S 1) c2655tr.values = true := by
  decide +kernel
theorem c2655t_closed : every (GhostNGram.checkLocal c2655M c2655S 1) c2655t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c2655tl c2655tr (by decide +kernel) c2655tl_closed c2655tr_closed
noncomputable def c2655 : VerifiedNonhalting4 := ⟨c2655M,
  GhostNGram.check_neverHalts c2655M c2655S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2655t_closed)⟩
noncomputable def c2656M : Machine 4 := unpackMachine4 16088275217
noncomputable def c2656tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfd00f4c3df0f7c0100c3c3033c00c1
noncomputable def c2656tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33ffc33f0ffc0e0ff43323038c33
noncomputable def c2656t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c2656tl c2656tr
noncomputable def c2656S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2656t⟩
theorem c2656tl_closed : every (GhostNGram.checkLocal c2656M c2656S 1) c2656tl.values = true := by
  decide +kernel
theorem c2656tr_closed : every (GhostNGram.checkLocal c2656M c2656S 1) c2656tr.values = true := by
  decide +kernel
theorem c2656t_closed : every (GhostNGram.checkLocal c2656M c2656S 1) c2656t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c2656tl c2656tr (by decide +kernel) c2656tl_closed c2656tr_closed
noncomputable def c2656 : VerifiedNonhalting4 := ⟨c2656M,
  GhostNGram.check_neverHalts c2656M c2656S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2656t_closed)⟩
noncomputable def c2657M : Machine 4 := unpackMachine4 16091475217
noncomputable def c2657tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3f7c3d03f4cfd33c3c0100c0c30f0c00c1
noncomputable def c2657tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfff0ccc3ff0fcc0e00c8332003bc0e
noncomputable def c2657t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c2657tl c2657tr
noncomputable def c2657S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2657t⟩
theorem c2657tl_closed : every (GhostNGram.checkLocal c2657M c2657S 1) c2657tl.values = true := by
  decide +kernel
theorem c2657tr_closed : every (GhostNGram.checkLocal c2657M c2657S 1) c2657tr.values = true := by
  decide +kernel
theorem c2657t_closed : every (GhostNGram.checkLocal c2657M c2657S 1) c2657t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c2657tl c2657tr (by decide +kernel) c2657tl_closed c2657tr_closed
noncomputable def c2657 : VerifiedNonhalting4 := ⟨c2657M,
  GhostNGram.check_neverHalts c2657M c2657S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2657t_closed)⟩
noncomputable def c2658M : Machine 4 := unpackMachine4 16094675217
noncomputable def c2658tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfdf3f40c1f0f40fd33c0c0100c0c30f0c3c01
noncomputable def c2658tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33fc03f30ffc3ff0380330cc800e303bc33
noncomputable def c2658t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c2658tl c2658tr
noncomputable def c2658S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2658t⟩
theorem c2658tl_closed : every (GhostNGram.checkLocal c2658M c2658S 1) c2658tl.values = true := by
  decide +kernel
theorem c2658tr_closed : every (GhostNGram.checkLocal c2658M c2658S 1) c2658tr.values = true := by
  decide +kernel
theorem c2658t_closed : every (GhostNGram.checkLocal c2658M c2658S 1) c2658t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c2658tl c2658tr (by decide +kernel) c2658tl_closed c2658tr_closed
noncomputable def c2658 : VerifiedNonhalting4 := ⟨c2658M,
  GhostNGram.check_neverHalts c2658M c2658S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2658t_closed)⟩
noncomputable def c2659M : Machine 4 := unpackMachine4 16101075217
noncomputable def c2659t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcfff0cfc3f30f83fd0ccbc3e33f40c1f0f4cf000c3c30f007cfd
noncomputable def c2659S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2659t⟩
theorem c2659t_closed : every (GhostNGram.checkLocal c2659M c2659S 1) c2659t.values = true := by
  decide +kernel
noncomputable def c2659 : VerifiedNonhalting4 := ⟨c2659M,
  GhostNGram.check_neverHalts c2659M c2659S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2659t_closed)⟩
noncomputable def c2660M : Machine 4 := unpackMachine4 16104275217
noncomputable def c2660t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcfff0cfc3f30f83fd0ccbc3e33f40c1f0f4cf000c3c30f007cfd
noncomputable def c2660S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2660t⟩
theorem c2660t_closed : every (GhostNGram.checkLocal c2660M c2660S 1) c2660t.values = true := by
  decide +kernel
noncomputable def c2660 : VerifiedNonhalting4 := ⟨c2660M,
  GhostNGram.check_neverHalts c2660M c2660S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2660t_closed)⟩
noncomputable def c2661M : Machine 4 := unpackMachine4 16107475217
noncomputable def c2661t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x33ffc33f0fcc3ef0c8332f0fbcfdf0f4cfdf004030f0c0cf003043fd
noncomputable def c2661S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2661t⟩
theorem c2661t_closed : every (GhostNGram.checkLocal c2661M c2661S 1) c2661t.values = true := by
  decide +kernel
noncomputable def c2661 : VerifiedNonhalting4 := ⟨c2661M,
  GhostNGram.check_neverHalts c2661M c2661S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2661t_closed)⟩
noncomputable def c2662M : Machine 4 := unpackMachine4 16110675217
noncomputable def c2662t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcfff0cfc3f30f83fd0ccbc3e33f40c1f0f4cf000c3c30f007cfd
noncomputable def c2662S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2662t⟩
theorem c2662t_closed : every (GhostNGram.checkLocal c2662M c2662S 1) c2662t.values = true := by
  decide +kernel
noncomputable def c2662 : VerifiedNonhalting4 := ⟨c2662M,
  GhostNGram.check_neverHalts c2662M c2662S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2662t_closed)⟩
noncomputable def c2663M : Machine 4 := unpackMachine4 16120275217
noncomputable def c2663tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33f7c3d03f7c0100c3c3033c00c1
noncomputable def c2663tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33fcc3ff0ffc3e0ff433230fbc33
noncomputable def c2663t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c2663tl c2663tr
noncomputable def c2663S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2663t⟩
theorem c2663tl_closed : every (GhostNGram.checkLocal c2663M c2663S 1) c2663tl.values = true := by
  decide +kernel
theorem c2663tr_closed : every (GhostNGram.checkLocal c2663M c2663S 1) c2663tr.values = true := by
  decide +kernel
theorem c2663t_closed : every (GhostNGram.checkLocal c2663M c2663S 1) c2663t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c2663tl c2663tr (by decide +kernel) c2663tl_closed c2663tr_closed
noncomputable def c2663 : VerifiedNonhalting4 := ⟨c2663M,
  GhostNGram.check_neverHalts c2663M c2663S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2663t_closed)⟩
noncomputable def c2664M : Machine 4 := unpackMachine4 16126675217
noncomputable def c2664tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfd30f7c3d33f7c0100c3c3033c00c1
noncomputable def c2664tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3fc0ff33ffc330cc8c3ef0fbc3f
noncomputable def c2664t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c2664tl c2664tr
noncomputable def c2664S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2664t⟩
theorem c2664tl_closed : every (GhostNGram.checkLocal c2664M c2664S 1) c2664tl.values = true := by
  decide +kernel
theorem c2664tr_closed : every (GhostNGram.checkLocal c2664M c2664S 1) c2664tr.values = true := by
  decide +kernel
theorem c2664t_closed : every (GhostNGram.checkLocal c2664M c2664S 1) c2664t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c2664tl c2664tr (by decide +kernel) c2664tl_closed c2664tr_closed
noncomputable def c2664 : VerifiedNonhalting4 := ⟨c2664M,
  GhostNGram.check_neverHalts c2664M c2664S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2664t_closed)⟩
noncomputable def c2665M : Machine 4 := unpackMachine4 16139475217
noncomputable def c2665tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xff73fdf0f40fdc3f7c010304cf000c0c30f3c30c1
noncomputable def c2665tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ffcfff03bc3330fcf32fcc8332fff7032ccc8c0e
noncomputable def c2665t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c2665tl c2665tr
noncomputable def c2665S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2665t⟩
theorem c2665tl_closed : every (GhostNGram.checkLocal c2665M c2665S 1) c2665tl.values = true := by
  decide +kernel
theorem c2665tr_closed : every (GhostNGram.checkLocal c2665M c2665S 1) c2665tr.values = true := by
  decide +kernel
theorem c2665t_closed : every (GhostNGram.checkLocal c2665M c2665S 1) c2665t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c2665tl c2665tr (by decide +kernel) c2665tl_closed c2665tr_closed
noncomputable def c2665 : VerifiedNonhalting4 := ⟨c2665M,
  GhostNGram.check_neverHalts c2665M c2665S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2665t_closed)⟩
noncomputable def c2666M : Machine 4 := unpackMachine4 16171475217
noncomputable def c2666t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x33ffc33f0fcc3ef0c8332f0fbcfdf0f4cfdf004030f0c0cf003043fd
noncomputable def c2666S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2666t⟩
theorem c2666t_closed : every (GhostNGram.checkLocal c2666M c2666S 1) c2666t.values = true := by
  decide +kernel
noncomputable def c2666 : VerifiedNonhalting4 := ⟨c2666M,
  GhostNGram.check_neverHalts c2666M c2666S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2666t_closed)⟩
noncomputable def c2667M : Machine 4 := unpackMachine4 16197075217
noncomputable def c2667tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfc0cf00fc00f000c3030f0c30f0
noncomputable def c2667tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0f4fc1ff07cc1f0040c133043c1
noncomputable def c2667tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4080) c2667tll c2667tlr
noncomputable def c2667tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffffcff3fffc3ffc3bc3333fc30e303bc0ef0cbcfd0ff7ffd0cc8f0e
noncomputable def c2667t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c2667tl c2667tr
noncomputable def c2667S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2667t⟩
theorem c2667tll_closed : every (GhostNGram.checkLocal c2667M c2667S 1) c2667tll.values = true := by
  decide +kernel
theorem c2667tlr_closed : every (GhostNGram.checkLocal c2667M c2667S 1) c2667tlr.values = true := by
  decide +kernel
theorem c2667tl_closed : every (GhostNGram.checkLocal c2667M c2667S 1) c2667tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4080) c2667tll c2667tlr (by decide +kernel) c2667tll_closed c2667tlr_closed
theorem c2667tr_closed : every (GhostNGram.checkLocal c2667M c2667S 1) c2667tr.values = true := by
  decide +kernel
theorem c2667t_closed : every (GhostNGram.checkLocal c2667M c2667S 1) c2667t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c2667tl c2667tr (by decide +kernel) c2667tl_closed c2667tr_closed
noncomputable def c2667 : VerifiedNonhalting4 := ⟨c2667M,
  GhostNGram.check_neverHalts c2667M c2667S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2667t_closed)⟩
noncomputable def c2668M : Machine 4 := unpackMachine4 16200275217
noncomputable def c2668tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfd0307c3d33f700100c3c3033c3c01
noncomputable def c2668tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33ffc33f0fcc0e30cbc320ccbc0e
noncomputable def c2668t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c2668tl c2668tr
noncomputable def c2668S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2668t⟩
theorem c2668tl_closed : every (GhostNGram.checkLocal c2668M c2668S 1) c2668tl.values = true := by
  decide +kernel
theorem c2668tr_closed : every (GhostNGram.checkLocal c2668M c2668S 1) c2668tr.values = true := by
  decide +kernel
theorem c2668t_closed : every (GhostNGram.checkLocal c2668M c2668S 1) c2668t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c2668tl c2668tr (by decide +kernel) c2668tl_closed c2668tr_closed
noncomputable def c2668 : VerifiedNonhalting4 := ⟨c2668M,
  GhostNGram.check_neverHalts c2668M c2668S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2668t_closed)⟩
noncomputable def c2669M : Machine 4 := unpackMachine4 16203475217
noncomputable def c2669tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33fdf3f43fdc3f7c3d03f4cfd0307cf0f007c3000c0c3033c30c1
noncomputable def c2669tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33ffcff30ffc0ef0cfc3ffccb3323ccbc32fff70320cc8c0e
noncomputable def c2669t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c2669tl c2669tr
noncomputable def c2669S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2669t⟩
theorem c2669tl_closed : every (GhostNGram.checkLocal c2669M c2669S 1) c2669tl.values = true := by
  decide +kernel
theorem c2669tr_closed : every (GhostNGram.checkLocal c2669M c2669S 1) c2669tr.values = true := by
  decide +kernel
theorem c2669t_closed : every (GhostNGram.checkLocal c2669M c2669S 1) c2669t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c2669tl c2669tr (by decide +kernel) c2669tl_closed c2669tr_closed
noncomputable def c2669 : VerifiedNonhalting4 := ⟨c2669M,
  GhostNGram.check_neverHalts c2669M c2669S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2669t_closed)⟩
noncomputable def c2670M : Machine 4 := unpackMachine4 16206675217
noncomputable def c2670tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33fd3ff7cfdf0f4cfd0ff7c010304cf000c3c30f3c30c1
noncomputable def c2670tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfff3ffc33f03b033f0fcf32fcc833230cbc32ccc8c0e
noncomputable def c2670t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c2670tl c2670tr
noncomputable def c2670S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2670t⟩
theorem c2670tl_closed : every (GhostNGram.checkLocal c2670M c2670S 1) c2670tl.values = true := by
  decide +kernel
theorem c2670tr_closed : every (GhostNGram.checkLocal c2670M c2670S 1) c2670tr.values = true := by
  decide +kernel
theorem c2670t_closed : every (GhostNGram.checkLocal c2670M c2670S 1) c2670t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c2670tl c2670tr (by decide +kernel) c2670tl_closed c2670tr_closed
noncomputable def c2670 : VerifiedNonhalting4 := ⟨c2670M,
  GhostNGram.check_neverHalts c2670M c2670S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2670t_closed)⟩
noncomputable def c2671M : Machine 4 := unpackMachine4 16216275217
noncomputable def c2671tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfd00f4c3df0f7c0100c3c3033c00c1
noncomputable def c2671tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcff30cfc33f0fcc0e0ff7c320ccbc0e
noncomputable def c2671t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c2671tl c2671tr
noncomputable def c2671S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2671t⟩
theorem c2671tl_closed : every (GhostNGram.checkLocal c2671M c2671S 1) c2671tl.values = true := by
  decide +kernel
theorem c2671tr_closed : every (GhostNGram.checkLocal c2671M c2671S 1) c2671tr.values = true := by
  decide +kernel
theorem c2671t_closed : every (GhostNGram.checkLocal c2671M c2671S 1) c2671t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c2671tl c2671tr (by decide +kernel) c2671tl_closed c2671tr_closed
noncomputable def c2671 : VerifiedNonhalting4 := ⟨c2671M,
  GhostNGram.check_neverHalts c2671M c2671S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2671t_closed)⟩
noncomputable def c2672M : Machine 4 := unpackMachine4 16219475217
noncomputable def c2672tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3f7c3d03f4cfd33c3c0100c0c30f0c00c1
noncomputable def c2672tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33ffc3330ffc3f0038c0e00cbc320ccbc0e
noncomputable def c2672t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c2672tl c2672tr
noncomputable def c2672S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2672t⟩
theorem c2672tl_closed : every (GhostNGram.checkLocal c2672M c2672S 1) c2672tl.values = true := by
  decide +kernel
theorem c2672tr_closed : every (GhostNGram.checkLocal c2672M c2672S 1) c2672tr.values = true := by
  decide +kernel
theorem c2672t_closed : every (GhostNGram.checkLocal c2672M c2672S 1) c2672t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c2672tl c2672tr (by decide +kernel) c2672tl_closed c2672tr_closed
noncomputable def c2672 : VerifiedNonhalting4 := ⟨c2672M,
  GhostNGram.check_neverHalts c2672M c2672S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2672t_closed)⟩
noncomputable def c2673M : Machine 4 := unpackMachine4 16222675217
noncomputable def c2673tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fd30cbc3d33f7cfd3007c0100c3c3033c00c1
noncomputable def c2673tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33fc03f30ffc3ff0380330cc800e303bc33
noncomputable def c2673t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c2673tl c2673tr
noncomputable def c2673S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2673t⟩
theorem c2673tl_closed : every (GhostNGram.checkLocal c2673M c2673S 1) c2673tl.values = true := by
  decide +kernel
theorem c2673tr_closed : every (GhostNGram.checkLocal c2673M c2673S 1) c2673tr.values = true := by
  decide +kernel
theorem c2673t_closed : every (GhostNGram.checkLocal c2673M c2673S 1) c2673t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c2673tl c2673tr (by decide +kernel) c2673tl_closed c2673tr_closed
noncomputable def c2673 : VerifiedNonhalting4 := ⟨c2673M,
  GhostNGram.check_neverHalts c2673M c2673S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2673t_closed)⟩
noncomputable def c2674M : Machine 4 := unpackMachine4 16229075217
noncomputable def c2674t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x33ffc33f0fcc3ef0c8332f0fbcfdf0f4cfdf004030f0c0cf003043fd
noncomputable def c2674S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2674t⟩
theorem c2674t_closed : every (GhostNGram.checkLocal c2674M c2674S 1) c2674t.values = true := by
  decide +kernel
noncomputable def c2674 : VerifiedNonhalting4 := ⟨c2674M,
  GhostNGram.check_neverHalts c2674M c2674S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2674t_closed)⟩
noncomputable def c2675M : Machine 4 := unpackMachine4 16232275217
noncomputable def c2675t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x33ffc33f0fcc3ef0c8332f0fbcfdf0f4cfdf004030f0c0cf003043fd
noncomputable def c2675S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2675t⟩
theorem c2675t_closed : every (GhostNGram.checkLocal c2675M c2675S 1) c2675t.values = true := by
  decide +kernel
noncomputable def c2675 : VerifiedNonhalting4 := ⟨c2675M,
  GhostNGram.check_neverHalts c2675M c2675S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2675t_closed)⟩
noncomputable def c2676M : Machine 4 := unpackMachine4 16235475217
noncomputable def c2676t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x33ffc33f0fcc3ef0c8332f0fbcfdf0f4cfdf004030f0c0cf003043fd
noncomputable def c2676S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2676t⟩
theorem c2676t_closed : every (GhostNGram.checkLocal c2676M c2676S 1) c2676t.values = true := by
  decide +kernel
noncomputable def c2676 : VerifiedNonhalting4 := ⟨c2676M,
  GhostNGram.check_neverHalts c2676M c2676S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2676t_closed)⟩
noncomputable def c2677M : Machine 4 := unpackMachine4 16238675217
noncomputable def c2677t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x33ffc33f0fcc3ef0c8332f0fbcfdf0f4cfdf004030f0c0cf003043fd
noncomputable def c2677S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2677t⟩
theorem c2677t_closed : every (GhostNGram.checkLocal c2677M c2677S 1) c2677t.values = true := by
  decide +kernel
noncomputable def c2677 : VerifiedNonhalting4 := ⟨c2677M,
  GhostNGram.check_neverHalts c2677M c2677S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2677t_closed)⟩
noncomputable def c2678M : Machine 4 := unpackMachine4 16248275217
noncomputable def c2678tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfdf0f40fd33f7c0100c3c3033c00c1
noncomputable def c2678tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33fcc3ff0ffc3ef0c833230fbc33
noncomputable def c2678t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c2678tl c2678tr
noncomputable def c2678S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2678t⟩
theorem c2678tl_closed : every (GhostNGram.checkLocal c2678M c2678S 1) c2678tl.values = true := by
  decide +kernel
theorem c2678tr_closed : every (GhostNGram.checkLocal c2678M c2678S 1) c2678tr.values = true := by
  decide +kernel
theorem c2678t_closed : every (GhostNGram.checkLocal c2678M c2678S 1) c2678t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c2678tl c2678tr (by decide +kernel) c2678tl_closed c2678tr_closed
noncomputable def c2678 : VerifiedNonhalting4 := ⟨c2678M,
  GhostNGram.check_neverHalts c2678M c2678S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2678t_closed)⟩
noncomputable def c2679M : Machine 4 := unpackMachine4 16254675217
noncomputable def c2679tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfd30f7c3d33f7c0100c3c3033c00c1
noncomputable def c2679tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfff0fc0ff33ffc3ef0c833230fbc33
noncomputable def c2679t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c2679tl c2679tr
noncomputable def c2679S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2679t⟩
theorem c2679tl_closed : every (GhostNGram.checkLocal c2679M c2679S 1) c2679tl.values = true := by
  decide +kernel
theorem c2679tr_closed : every (GhostNGram.checkLocal c2679M c2679S 1) c2679tr.values = true := by
  decide +kernel
theorem c2679t_closed : every (GhostNGram.checkLocal c2679M c2679S 1) c2679t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c2679tl c2679tr (by decide +kernel) c2679tl_closed c2679tr_closed
noncomputable def c2679 : VerifiedNonhalting4 := ⟨c2679M,
  GhostNGram.check_neverHalts c2679M c2679S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2679t_closed)⟩
noncomputable def c2680M : Machine 4 := unpackMachine4 16257875217
noncomputable def c2680t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33fc332f0cfc3d00c0cf003043fd
noncomputable def c2680S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2680t⟩
theorem c2680t_closed : every (GhostNGram.checkLocal c2680M c2680S 1) c2680t.values = true := by
  decide +kernel
noncomputable def c2680 : VerifiedNonhalting4 := ⟨c2680M,
  GhostNGram.check_neverHalts c2680M c2680S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2680t_closed)⟩
noncomputable def c2681M : Machine 4 := unpackMachine4 16385875237
noncomputable def c2681tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff40c1c307c3dc030ccc00c0cf0f3c3ccc
noncomputable def c2681tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfffccbc3333ff3323ff7ffd0cc8f32
noncomputable def c2681t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c2681tl c2681tr
noncomputable def c2681S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2681t⟩
theorem c2681tl_closed : every (GhostNGram.checkLocal c2681M c2681S 1) c2681tl.values = true := by
  decide +kernel
theorem c2681tr_closed : every (GhostNGram.checkLocal c2681M c2681S 1) c2681tr.values = true := by
  decide +kernel
theorem c2681t_closed : every (GhostNGram.checkLocal c2681M c2681S 1) c2681t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c2681tl c2681tr (by decide +kernel) c2681tl_closed c2681tr_closed
noncomputable def c2681 : VerifiedNonhalting4 := ⟨c2681M,
  GhostNGram.check_neverHalts c2681M c2681S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2681t_closed)⟩
noncomputable def c2682M : Machine 4 := unpackMachine4 16385875257
noncomputable def c2682tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0f7c3d03070c100f70cc3333cf000c0cf00333ccc
noncomputable def c2682tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfff3fff3230cfc330ccb332cff4ffdfff4f32
noncomputable def c2682t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c2682tl c2682tr
noncomputable def c2682S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2682t⟩
theorem c2682tl_closed : every (GhostNGram.checkLocal c2682M c2682S 1) c2682tl.values = true := by
  decide +kernel
theorem c2682tr_closed : every (GhostNGram.checkLocal c2682M c2682S 1) c2682tr.values = true := by
  decide +kernel
theorem c2682t_closed : every (GhostNGram.checkLocal c2682M c2682S 1) c2682t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c2682tl c2682tr (by decide +kernel) c2682tl_closed c2682tr_closed
noncomputable def c2682 : VerifiedNonhalting4 := ⟨c2682M,
  GhostNGram.check_neverHalts c2682M c2682S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2682t_closed)⟩
noncomputable def c2683M : Machine 4 := unpackMachine4 16385875337
noncomputable def c2683tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf03d3f0f4ffcc3f330f3cc00304330c0fc303cf0000c030f003030f0cc
noncomputable def c2683tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x30ff0f3fff3f3fc3cffcf3fffcffc33fcccc03323fcf403fdfc0cfff33
noncomputable def c2683t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62269) c2683tl c2683tr
noncomputable def c2683S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c2683t⟩
theorem c2683tl_closed : every (GhostNGram.checkLocal c2683M c2683S 2) c2683tl.values = true := by
  decide +kernel
theorem c2683tr_closed : every (GhostNGram.checkLocal c2683M c2683S 2) c2683tr.values = true := by
  decide +kernel
theorem c2683t_closed : every (GhostNGram.checkLocal c2683M c2683S 2) c2683t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62269) c2683tl c2683tr (by decide +kernel) c2683tl_closed c2683tr_closed
noncomputable def c2683 : VerifiedNonhalting4 := ⟨c2683M,
  GhostNGram.check_neverHalts c2683M c2683S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2683t_closed)⟩
noncomputable def c2684M : Machine 4 := unpackMachine4 16385875457
noncomputable def c2684t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33fc3fd0ccbc33f3f00c100c0cf033f3c3d
noncomputable def c2684S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2684t⟩
theorem c2684t_closed : every (GhostNGram.checkLocal c2684M c2684S 1) c2684t.values = true := by
  decide +kernel
noncomputable def c2684 : VerifiedNonhalting4 := ⟨c2684M,
  GhostNGram.check_neverHalts c2684M c2684S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2684t_closed)⟩
noncomputable def c2685M : Machine 4 := unpackMachine4 16385875537
noncomputable def c2685tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x22f8a6bbabc6ae3baeeaf000b8135db4002f5dd76d1ab8a6bbabc000fba8e6401768009aac000000006000005775180000e000e640176eebbaac
noncomputable def c2685tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x1ba8c8040006ebbadc8be20026b9000000032015c5f5dd7711f17d775dc45c5e04d7711f178135dc4bb575dd771000026bbadc
noncomputable def c2685tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2403284531900) c2685tll c2685tlr
noncomputable def c2685trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x5464382bb56000120dab8d7757ed8be35dd5fb400000643828be20003295ab881357ed05db5dd56340000073b9d000151cee762f881357ed
noncomputable def c2685trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x7c5fbaee35df17a6bb8d7bb57baee35d717eebb8d77c5e002635eed5a6bb8d7002e000db3c00beea36cf5c5e002635d717a6bb8d7
noncomputable def c2685tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2137954190467) c2685trl c2685trr
noncomputable def c2685t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 100529079693) c2685tl c2685tr
noncomputable def c2685S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0xdd769aeebba81350013ba8c0018000), (unpackWindows 8 3 5 0x2f17c5ab8be2f5c5e0bb6ed58000), c2685t⟩
theorem c2685tll_closed : every (GhostNGram.checkLocal c2685M c2685S 2) c2685tll.values = true := by
  decide +kernel
theorem c2685tlr_closed : every (GhostNGram.checkLocal c2685M c2685S 2) c2685tlr.values = true := by
  decide +kernel
theorem c2685tl_closed : every (GhostNGram.checkLocal c2685M c2685S 2) c2685tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2403284531900) c2685tll c2685tlr (by decide +kernel) c2685tll_closed c2685tlr_closed
theorem c2685trl_closed : every (GhostNGram.checkLocal c2685M c2685S 2) c2685trl.values = true := by
  decide +kernel
theorem c2685trr_closed : every (GhostNGram.checkLocal c2685M c2685S 2) c2685trr.values = true := by
  decide +kernel
theorem c2685tr_closed : every (GhostNGram.checkLocal c2685M c2685S 2) c2685tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2137954190467) c2685trl c2685trr (by decide +kernel) c2685trl_closed c2685trr_closed
theorem c2685t_closed : every (GhostNGram.checkLocal c2685M c2685S 2) c2685t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 100529079693) c2685tl c2685tr (by decide +kernel) c2685tl_closed c2685tr_closed
noncomputable def c2685 : VerifiedNonhalting4 := ⟨c2685M,
  GhostNGram.check_neverHalts c2685M c2685S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2685t_closed)⟩
noncomputable def c2686M : Machine 4 := unpackMachine4 16385875557
noncomputable def c2686t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfff3fc3323ff7ffdf0cc0c1f0f4cfc00c0cf0f3f03fd
noncomputable def c2686S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2686t⟩
theorem c2686t_closed : every (GhostNGram.checkLocal c2686M c2686S 1) c2686t.values = true := by
  decide +kernel
noncomputable def c2686 : VerifiedNonhalting4 := ⟨c2686M,
  GhostNGram.check_neverHalts c2686M c2686S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2686t_closed)⟩
noncomputable def c2687M : Machine 4 := unpackMachine4 16459475217
noncomputable def c2687tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xff73fd33f40fdc3f7cfdc307c010304cf000c0c30f3c3c3d
noncomputable def c2687tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfff3fcc3ff03bc33f0fcf32fcc8332fff7032ccc8c0e
noncomputable def c2687t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c2687tl c2687tr
noncomputable def c2687S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2687t⟩
theorem c2687tl_closed : every (GhostNGram.checkLocal c2687M c2687S 1) c2687tl.values = true := by
  decide +kernel
theorem c2687tr_closed : every (GhostNGram.checkLocal c2687M c2687S 1) c2687tr.values = true := by
  decide +kernel
theorem c2687t_closed : every (GhostNGram.checkLocal c2687M c2687S 1) c2687t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c2687tl c2687tr (by decide +kernel) c2687tl_closed c2687tr_closed
noncomputable def c2687 : VerifiedNonhalting4 := ⟨c2687M,
  GhostNGram.check_neverHalts c2687M c2687S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2687t_closed)⟩
noncomputable def c2688M : Machine 4 := unpackMachine4 16491475217
noncomputable def c2688t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x33ffc33f0fcc3ef0c8332f0fbcfdf0f4cfdf004030f0c0cf003043fd
noncomputable def c2688S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2688t⟩
theorem c2688t_closed : every (GhostNGram.checkLocal c2688M c2688S 1) c2688t.values = true := by
  decide +kernel
noncomputable def c2688 : VerifiedNonhalting4 := ⟨c2688M,
  GhostNGram.check_neverHalts c2688M c2688S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2688t_closed)⟩
noncomputable def c2689M : Machine 4 := unpackMachine4 16523475217
noncomputable def c2689tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ff7ffd0ff40fdc3f73fdc307c010304cf000c0c30f3c3c3d
noncomputable def c2689tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33ffcfff0ccccef338c3f303bf32c03b332c0c83323ccbc0e
noncomputable def c2689t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c2689tl c2689tr
noncomputable def c2689S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2689t⟩
theorem c2689tl_closed : every (GhostNGram.checkLocal c2689M c2689S 1) c2689tl.values = true := by
  decide +kernel
theorem c2689tr_closed : every (GhostNGram.checkLocal c2689M c2689S 1) c2689tr.values = true := by
  decide +kernel
theorem c2689t_closed : every (GhostNGram.checkLocal c2689M c2689S 1) c2689t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c2689tl c2689tr (by decide +kernel) c2689tl_closed c2689tr_closed
noncomputable def c2689 : VerifiedNonhalting4 := ⟨c2689M,
  GhostNGram.check_neverHalts c2689M c2689S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2689t_closed)⟩
noncomputable def c2690M : Machine 4 := unpackMachine4 16555475217
noncomputable def c2690tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fdf0f4cfdf3f7c0100c3c3033c00c1
noncomputable def c2690tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33ffc33f0fccfe0cc8c3ef0fbcfe
noncomputable def c2690t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c2690tl c2690tr
noncomputable def c2690S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2690t⟩
theorem c2690tl_closed : every (GhostNGram.checkLocal c2690M c2690S 1) c2690tl.values = true := by
  decide +kernel
theorem c2690tr_closed : every (GhostNGram.checkLocal c2690M c2690S 1) c2690tr.values = true := by
  decide +kernel
theorem c2690t_closed : every (GhostNGram.checkLocal c2690M c2690S 1) c2690t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c2690tl c2690tr (by decide +kernel) c2690tl_closed c2690tr_closed
noncomputable def c2690 : VerifiedNonhalting4 := ⟨c2690M,
  GhostNGram.check_neverHalts c2690M c2690S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2690t_closed)⟩
noncomputable def c2691M : Machine 4 := unpackMachine4 16574675217
noncomputable def c2691tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33230f8cfdf3f43fd0304c3d00c0cf0f007c3d
noncomputable def c2691tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffcff0ffcffff0fc0ff33fbcfef0cccff
noncomputable def c2691t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c2691tl c2691tr
noncomputable def c2691S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2691t⟩
theorem c2691tl_closed : every (GhostNGram.checkLocal c2691M c2691S 1) c2691tl.values = true := by
  decide +kernel
theorem c2691tr_closed : every (GhostNGram.checkLocal c2691M c2691S 1) c2691tr.values = true := by
  decide +kernel
theorem c2691t_closed : every (GhostNGram.checkLocal c2691M c2691S 1) c2691t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c2691tl c2691tr (by decide +kernel) c2691tl_closed c2691tr_closed
noncomputable def c2691 : VerifiedNonhalting4 := ⟨c2691M,
  GhostNGram.check_neverHalts c2691M c2691S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2691t_closed)⟩
noncomputable def c2692M : Machine 4 := unpackMachine4 16577875217
noncomputable def c2692t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cff0ccbc3333ffc3d00c0cf003043fd
noncomputable def c2692S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2692t⟩
theorem c2692t_closed : every (GhostNGram.checkLocal c2692M c2692S 1) c2692t.values = true := by
  decide +kernel
noncomputable def c2692 : VerifiedNonhalting4 := ⟨c2692M,
  GhostNGram.check_neverHalts c2692M c2692S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2692t_closed)⟩
noncomputable def c2693M : Machine 4 := unpackMachine4 16645075297
noncomputable def c2693tl : GhostNGram.LocalTree 4 := unpackTree4 4 5 5 16 0x26d00003a29000000006f99d000001bdef99d4366d0000399d00000000032016a90d0000399d9b66d0000399d000100006f7d004daa0000343c00276000037d004daa000001800000000000180521a7000001806cda70000018000007000037900000700def7d0
noncomputable def c2693tr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 15 0x1300def6bf6cdb30000068f00013000036bf9b5480000068f0026d0006f53e0000000df484e521b30000068f0026d0000050e0000000064382000001bdf43824366d00000382000130006fa596a90d000003829b66d000003820001300074b36
noncomputable def c2693t : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 14613057) c2693tl c2693tr
noncomputable def c2693S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 4 5 0xdef0006f0000300000), (unpackWindows 10 4 5 0x6cdb3521b3000139b66d4366d0026d6a90d04daa9b54800000), c2693t⟩
theorem c2693tl_closed : every (GhostNGram.checkLocal c2693M c2693S 3) c2693tl.values = true := by
  decide +kernel
theorem c2693tr_closed : every (GhostNGram.checkLocal c2693M c2693S 3) c2693tr.values = true := by
  decide +kernel
theorem c2693t_closed : every (GhostNGram.checkLocal c2693M c2693S 3) c2693t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 14613057) c2693tl c2693tr (by decide +kernel) c2693tl_closed c2693tr_closed
noncomputable def c2693 : VerifiedNonhalting4 := ⟨c2693M,
  GhostNGram.check_neverHalts c2693M c2693S 3
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2693t_closed)⟩
noncomputable def c2694M : Machine 4 := unpackMachine4 16645075357
noncomputable def c2694tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f0c3c0cf00fc333000c30300cc00f0
noncomputable def c2694tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc07c013c073ccc03330cc330c01
noncomputable def c2694tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4080) c2694tll c2694tlr
noncomputable def c2694trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x383fd0cc8fc13307cc10f07fc1
noncomputable def c2694trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffffce33fff0ef03830e3c3bcce
noncomputable def c2694tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c2694trl c2694trr
noncomputable def c2694t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c2694tl c2694tr
noncomputable def c2694S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2694t⟩
theorem c2694tll_closed : every (GhostNGram.checkLocal c2694M c2694S 1) c2694tll.values = true := by
  decide +kernel
theorem c2694tlr_closed : every (GhostNGram.checkLocal c2694M c2694S 1) c2694tlr.values = true := by
  decide +kernel
theorem c2694tl_closed : every (GhostNGram.checkLocal c2694M c2694S 1) c2694tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4080) c2694tll c2694tlr (by decide +kernel) c2694tll_closed c2694tlr_closed
theorem c2694trl_closed : every (GhostNGram.checkLocal c2694M c2694S 1) c2694trl.values = true := by
  decide +kernel
theorem c2694trr_closed : every (GhostNGram.checkLocal c2694M c2694S 1) c2694trr.values = true := by
  decide +kernel
theorem c2694tr_closed : every (GhostNGram.checkLocal c2694M c2694S 1) c2694tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c2694trl c2694trr (by decide +kernel) c2694trl_closed c2694trr_closed
theorem c2694t_closed : every (GhostNGram.checkLocal c2694M c2694S 1) c2694t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c2694tl c2694tr (by decide +kernel) c2694tl_closed c2694tr_closed
noncomputable def c2694 : VerifiedNonhalting4 := ⟨c2694M,
  GhostNGram.check_neverHalts c2694M c2694S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2694t_closed)⟩
noncomputable def c2695M : Machine 4 := unpackMachine4 16645075497
noncomputable def c2695tl : GhostNGram.LocalTree 4 := unpackTree4 4 5 5 16 0x26d00003a29000000006f99d000001bdef99d4b66d0000399d00000000032016a92d0000399d9b66d0000399d000100006f7d004daa000034bc00276000037d004daa000001800000000000180525a7000001806cda70000018000007000037900000700def7d0
noncomputable def c2695tr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 15 0x1300def6bf6cdb30000068f00013000036bf9b5490000068f0026d0006f53e0000000df484e525b30000068f0026d0000050e0000000064382000001bdf43824b66d00000382000130006fa596a92d000003829b66d000003820001300074b36
noncomputable def c2695t : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 14613057) c2695tl c2695tr
noncomputable def c2695S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 4 5 0xdef0006f0000300000), (unpackWindows 10 4 5 0x6cdb3525b3000139b66d4b66d0026d6a92d04daa9b54900000), c2695t⟩
theorem c2695tl_closed : every (GhostNGram.checkLocal c2695M c2695S 3) c2695tl.values = true := by
  decide +kernel
theorem c2695tr_closed : every (GhostNGram.checkLocal c2695M c2695S 3) c2695tr.values = true := by
  decide +kernel
theorem c2695t_closed : every (GhostNGram.checkLocal c2695M c2695S 3) c2695t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 14613057) c2695tl c2695tr (by decide +kernel) c2695tl_closed c2695tr_closed
noncomputable def c2695 : VerifiedNonhalting4 := ⟨c2695M,
  GhostNGram.check_neverHalts c2695M c2695S 3
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2695t_closed)⟩
noncomputable def c2696M : Machine 4 := unpackMachine4 16648275217
noncomputable def c2696t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0fccff0cc8c32f0cbc0ef3f40c133f4cf000c3c30c0043fd
noncomputable def c2696S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2696t⟩
theorem c2696t_closed : every (GhostNGram.checkLocal c2696M c2696S 1) c2696t.values = true := by
  decide +kernel
noncomputable def c2696 : VerifiedNonhalting4 := ⟨c2696M,
  GhostNGram.check_neverHalts c2696M c2696S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2696t_closed)⟩
noncomputable def c2697M : Machine 4 := unpackMachine4 16651475217
noncomputable def c2697tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3fdcff4cfd03f70fdf3f7cf00307c3000c0c3033c30c1
noncomputable def c2697tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ffcfff038c3ff0ff3323ccbc32fff70320ccbf32
noncomputable def c2697t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c2697tl c2697tr
noncomputable def c2697S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2697t⟩
theorem c2697tl_closed : every (GhostNGram.checkLocal c2697M c2697S 1) c2697tl.values = true := by
  decide +kernel
theorem c2697tr_closed : every (GhostNGram.checkLocal c2697M c2697S 1) c2697tr.values = true := by
  decide +kernel
theorem c2697t_closed : every (GhostNGram.checkLocal c2697M c2697S 1) c2697t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c2697tl c2697tr (by decide +kernel) c2697tl_closed c2697tr_closed
noncomputable def c2697 : VerifiedNonhalting4 := ⟨c2697M,
  GhostNGram.check_neverHalts c2697M c2697S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2697t_closed)⟩
noncomputable def c2698M : Machine 4 := unpackMachine4 16718675217
noncomputable def c2698tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ff43fdcff40c100c0cf0f3c30c1
noncomputable def c2698tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ff00333fff320ccb3323ccbc0e
noncomputable def c2698t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c2698tl c2698tr
noncomputable def c2698S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2698t⟩
theorem c2698tl_closed : every (GhostNGram.checkLocal c2698M c2698S 1) c2698tl.values = true := by
  decide +kernel
theorem c2698tr_closed : every (GhostNGram.checkLocal c2698M c2698S 1) c2698tr.values = true := by
  decide +kernel
theorem c2698t_closed : every (GhostNGram.checkLocal c2698M c2698S 1) c2698t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c2698tl c2698tr (by decide +kernel) c2698tl_closed c2698tr_closed
noncomputable def c2698 : VerifiedNonhalting4 := ⟨c2698M,
  GhostNGram.check_neverHalts c2698M c2698S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2698t_closed)⟩
noncomputable def c2699M : Machine 4 := unpackMachine4 16782675217
noncomputable def c2699tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xff73fd33f40fdc3f7cfd0307cf00007c3000c0c3033c30c1
noncomputable def c2699tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33ffcff30ffc0ec00fc3f3cc8332cccb032fff4032f0cbf32
noncomputable def c2699t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c2699tl c2699tr
noncomputable def c2699S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2699t⟩
theorem c2699tl_closed : every (GhostNGram.checkLocal c2699M c2699S 1) c2699tl.values = true := by
  decide +kernel
theorem c2699tr_closed : every (GhostNGram.checkLocal c2699M c2699S 1) c2699tr.values = true := by
  decide +kernel
theorem c2699t_closed : every (GhostNGram.checkLocal c2699M c2699S 1) c2699t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c2699tl c2699tr (by decide +kernel) c2699tl_closed c2699tr_closed
noncomputable def c2699 : VerifiedNonhalting4 := ⟨c2699M,
  GhostNGram.check_neverHalts c2699M c2699S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2699t_closed)⟩
noncomputable def c2700M : Machine 4 := unpackMachine4 16846675217
noncomputable def c2700tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3fdcff4cfd03f70fdf3f7cf00307c3000c0c3033c30c1
noncomputable def c2700tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfff3fcc3ff03b003f0ff3323ccbc32fff40320ccbf32
noncomputable def c2700t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c2700tl c2700tr
noncomputable def c2700S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2700t⟩
theorem c2700tl_closed : every (GhostNGram.checkLocal c2700M c2700S 1) c2700tl.values = true := by
  decide +kernel
theorem c2700tr_closed : every (GhostNGram.checkLocal c2700M c2700S 1) c2700tr.values = true := by
  decide +kernel
theorem c2700t_closed : every (GhostNGram.checkLocal c2700M c2700S 1) c2700t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c2700tl c2700tr (by decide +kernel) c2700tl_closed c2700tr_closed
noncomputable def c2700 : VerifiedNonhalting4 := ⟨c2700M,
  GhostNGram.check_neverHalts c2700M c2700S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2700t_closed)⟩
noncomputable def c2701M : Machine 4 := unpackMachine4 16910675217
noncomputable def c2701tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffd0ff73fd3ff40c100c0cf0f3c30c1
noncomputable def c2701tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ff00333ffc0eccc8f32fcc8003
noncomputable def c2701t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c2701tl c2701tr
noncomputable def c2701S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2701t⟩
theorem c2701tl_closed : every (GhostNGram.checkLocal c2701M c2701S 1) c2701tl.values = true := by
  decide +kernel
theorem c2701tr_closed : every (GhostNGram.checkLocal c2701M c2701S 1) c2701tr.values = true := by
  decide +kernel
theorem c2701t_closed : every (GhostNGram.checkLocal c2701M c2701S 1) c2701t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c2701tl c2701tr (by decide +kernel) c2701tl_closed c2701tr_closed
noncomputable def c2701 : VerifiedNonhalting4 := ⟨c2701M,
  GhostNGram.check_neverHalts c2701M c2701S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2701t_closed)⟩
noncomputable def c2702M : Machine 4 := unpackMachine4 17038675217
noncomputable def c2702t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x33fcc3ff0ffc0ef0c8332c00fcfd03f4cfd33c003030c3c3003043fd
noncomputable def c2702S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2702t⟩
theorem c2702t_closed : every (GhostNGram.checkLocal c2702M c2702S 1) c2702t.values = true := by
  decide +kernel
noncomputable def c2702 : VerifiedNonhalting4 := ⟨c2702M,
  GhostNGram.check_neverHalts c2702M c2702S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2702t_closed)⟩
noncomputable def c2703M : Machine 4 := unpackMachine4 17102675217
noncomputable def c2703tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfdf3f7c0103040fd33c000100c0c30f0c0c01
noncomputable def c2703tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3f33fc003c00cc3f0038c0e00cbc320ccbc0e
noncomputable def c2703t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c2703tl c2703tr
noncomputable def c2703S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2703t⟩
theorem c2703tl_closed : every (GhostNGram.checkLocal c2703M c2703S 1) c2703tl.values = true := by
  decide +kernel
theorem c2703tr_closed : every (GhostNGram.checkLocal c2703M c2703S 1) c2703tr.values = true := by
  decide +kernel
theorem c2703t_closed : every (GhostNGram.checkLocal c2703M c2703S 1) c2703t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c2703tl c2703tr (by decide +kernel) c2703tl_closed c2703tr_closed
noncomputable def c2703 : VerifiedNonhalting4 := ⟨c2703M,
  GhostNGram.check_neverHalts c2703M c2703S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2703t_closed)⟩
noncomputable def c2704M : Machine 4 := unpackMachine4 17166675217
noncomputable def c2704t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0fccfff03bc320ccb0030ff4cfdf3f4cf000c3c300304c32
noncomputable def c2704S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2704t⟩
theorem c2704t_closed : every (GhostNGram.checkLocal c2704M c2704S 1) c2704t.values = true := by
  decide +kernel
noncomputable def c2704 : VerifiedNonhalting4 := ⟨c2704M,
  GhostNGram.check_neverHalts c2704M c2704S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2704t_closed)⟩
noncomputable def c2705M : Machine 4 := unpackMachine4 17230675217
noncomputable def c2705tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c32f3f43fd30c80c100c3c3033c0cfd
noncomputable def c2705tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33fcc3ff0ffc03f03b003300c03f
noncomputable def c2705t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c2705tl c2705tr
noncomputable def c2705S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2705t⟩
theorem c2705tl_closed : every (GhostNGram.checkLocal c2705M c2705S 1) c2705tl.values = true := by
  decide +kernel
theorem c2705tr_closed : every (GhostNGram.checkLocal c2705M c2705S 1) c2705tr.values = true := by
  decide +kernel
theorem c2705t_closed : every (GhostNGram.checkLocal c2705M c2705S 1) c2705t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c2705tl c2705tr (by decide +kernel) c2705tl_closed c2705tr_closed
noncomputable def c2705 : VerifiedNonhalting4 := ⟨c2705M,
  GhostNGram.check_neverHalts c2705M c2705S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2705t_closed)⟩
noncomputable def c2706M : Machine 4 := unpackMachine4 17358675217
noncomputable def c2706tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3fdcff4cfd03f70fdf3f7cf00307c3000c0c3033c30c1
noncomputable def c2706tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ffcffc0ccc3ff0fcf32fcc8332fff7c32cccbc0e
noncomputable def c2706t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c2706tl c2706tr
noncomputable def c2706S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2706t⟩
theorem c2706tl_closed : every (GhostNGram.checkLocal c2706M c2706S 1) c2706tl.values = true := by
  decide +kernel
theorem c2706tr_closed : every (GhostNGram.checkLocal c2706M c2706S 1) c2706tr.values = true := by
  decide +kernel
theorem c2706t_closed : every (GhostNGram.checkLocal c2706M c2706S 1) c2706t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c2706tl c2706tr (by decide +kernel) c2706tl_closed c2706tr_closed
noncomputable def c2706 : VerifiedNonhalting4 := ⟨c2706M,
  GhostNGram.check_neverHalts c2706M c2706S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2706t_closed)⟩
noncomputable def c2707M : Machine 4 := unpackMachine4 17422675217
noncomputable def c2707tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfff43fdcff4ffd30040c100c0cf0f3c30c1
noncomputable def c2707tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3fc033c0cccff003b00eccc8f32fccbc0e
noncomputable def c2707t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c2707tl c2707tr
noncomputable def c2707S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2707t⟩
theorem c2707tl_closed : every (GhostNGram.checkLocal c2707M c2707S 1) c2707tl.values = true := by
  decide +kernel
theorem c2707tr_closed : every (GhostNGram.checkLocal c2707M c2707S 1) c2707tr.values = true := by
  decide +kernel
theorem c2707t_closed : every (GhostNGram.checkLocal c2707M c2707S 1) c2707t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c2707tl c2707tr (by decide +kernel) c2707tl_closed c2707tr_closed
noncomputable def c2707 : VerifiedNonhalting4 := ⟨c2707M,
  GhostNGram.check_neverHalts c2707M c2707S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2707t_closed)⟩
noncomputable def c2708M : Machine 4 := unpackMachine4 17486675217
noncomputable def c2708tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33fd3ff4cfdf3f43fdf3c00c100c3c3033c30c1
noncomputable def c2708tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfff3ffc0ec0cfc3fccc8f3230cbc320ccbf32
noncomputable def c2708t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c2708tl c2708tr
noncomputable def c2708S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2708t⟩
theorem c2708tl_closed : every (GhostNGram.checkLocal c2708M c2708S 1) c2708tl.values = true := by
  decide +kernel
theorem c2708tr_closed : every (GhostNGram.checkLocal c2708M c2708S 1) c2708tr.values = true := by
  decide +kernel
theorem c2708t_closed : every (GhostNGram.checkLocal c2708M c2708S 1) c2708t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c2708tl c2708tr (by decide +kernel) c2708tl_closed c2708tr_closed
noncomputable def c2708 : VerifiedNonhalting4 := ⟨c2708M,
  GhostNGram.check_neverHalts c2708M c2708S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2708t_closed)⟩
noncomputable def c2709M : Machine 4 := unpackMachine4 17550675217
noncomputable def c2709tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffd0ff73fd3ff40c100c0cf0f3c30c1
noncomputable def c2709tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cff30cfc3333ffc0eccc8f32fccb033
noncomputable def c2709t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c2709tl c2709tr
noncomputable def c2709S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2709t⟩
theorem c2709tl_closed : every (GhostNGram.checkLocal c2709M c2709S 1) c2709tl.values = true := by
  decide +kernel
theorem c2709tr_closed : every (GhostNGram.checkLocal c2709M c2709S 1) c2709tr.values = true := by
  decide +kernel
theorem c2709t_closed : every (GhostNGram.checkLocal c2709M c2709S 1) c2709t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c2709tl c2709tr (by decide +kernel) c2709tl_closed c2709tr_closed
noncomputable def c2709 : VerifiedNonhalting4 := ⟨c2709M,
  GhostNGram.check_neverHalts c2709M c2709S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2709t_closed)⟩
noncomputable def c2710M : Machine 4 := unpackMachine4 17678675217
noncomputable def c2710t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ffcff0ccbc0ec0cc3fd3ff7cf000c0cf00307ffd
noncomputable def c2710S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2710t⟩
theorem c2710t_closed : every (GhostNGram.checkLocal c2710M c2710S 1) c2710t.values = true := by
  decide +kernel
noncomputable def c2710 : VerifiedNonhalting4 := ⟨c2710M,
  GhostNGram.check_neverHalts c2710M c2710S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2710t_closed)⟩
noncomputable def c2711M : Machine 4 := unpackMachine4 17742675217
noncomputable def c2711tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf073c1c304cc1f304ff0ffc0cf000c3c30f3c00c1
noncomputable def c2711tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x332cccbffd30cbc320ff73fdff04cfdf3f4ffd
noncomputable def c2711tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c2711tll c2711tlr
noncomputable def c2711trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xff3b033333bcce3f3b30e3c3bc0efcc8c0e0c3bf0e
noncomputable def c2711trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffccfff3ff3ffc0ffc3fc3cc3f3cfcf0ff
noncomputable def c2711tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 243) c2711trl c2711trr
noncomputable def c2711t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c2711tl c2711tr
noncomputable def c2711S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2711t⟩
theorem c2711tll_closed : every (GhostNGram.checkLocal c2711M c2711S 1) c2711tll.values = true := by
  decide +kernel
theorem c2711tlr_closed : every (GhostNGram.checkLocal c2711M c2711S 1) c2711tlr.values = true := by
  decide +kernel
theorem c2711tl_closed : every (GhostNGram.checkLocal c2711M c2711S 1) c2711tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c2711tll c2711tlr (by decide +kernel) c2711tll_closed c2711tlr_closed
theorem c2711trl_closed : every (GhostNGram.checkLocal c2711M c2711S 1) c2711trl.values = true := by
  decide +kernel
theorem c2711trr_closed : every (GhostNGram.checkLocal c2711M c2711S 1) c2711trr.values = true := by
  decide +kernel
theorem c2711tr_closed : every (GhostNGram.checkLocal c2711M c2711S 1) c2711tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 243) c2711trl c2711trr (by decide +kernel) c2711trl_closed c2711trr_closed
theorem c2711t_closed : every (GhostNGram.checkLocal c2711M c2711S 1) c2711t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c2711tl c2711tr (by decide +kernel) c2711tl_closed c2711tr_closed
noncomputable def c2711 : VerifiedNonhalting4 := ⟨c2711M,
  GhostNGram.check_neverHalts c2711M c2711S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2711t_closed)⟩
noncomputable def c2712M : Machine 4 := unpackMachine4 17870675217
noncomputable def c2712tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcccbc320ccbffdcff4ffd30cbcfdc304cfdf3c0030f0c0cf003043fd
noncomputable def c2712tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fffcffcffff3ffc3f33fc3fff3cf03333ccccefccbc0ef33b03f
noncomputable def c2712t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c2712tl c2712tr
noncomputable def c2712S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2712t⟩
theorem c2712tl_closed : every (GhostNGram.checkLocal c2712M c2712S 1) c2712tl.values = true := by
  decide +kernel
theorem c2712tr_closed : every (GhostNGram.checkLocal c2712M c2712S 1) c2712tr.values = true := by
  decide +kernel
theorem c2712t_closed : every (GhostNGram.checkLocal c2712M c2712S 1) c2712t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c2712tl c2712tr (by decide +kernel) c2712tl_closed c2712tr_closed
noncomputable def c2712 : VerifiedNonhalting4 := ⟨c2712M,
  GhostNGram.check_neverHalts c2712M c2712S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2712t_closed)⟩
noncomputable def c2713M : Machine 4 := unpackMachine4 16661075257
noncomputable def c2713t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x33ffc0ef0ffc320ff4c320cc8cfdc0040c13030030f0c0cf0f033cfd
noncomputable def c2713S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2713t⟩
theorem c2713t_closed : every (GhostNGram.checkLocal c2713M c2713S 1) c2713t.values = true := by
  decide +kernel
noncomputable def c2713 : VerifiedNonhalting4 := ⟨c2713M,
  GhostNGram.check_neverHalts c2713M c2713S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2713t_closed)⟩
noncomputable def c2714M : Machine 4 := unpackMachine4 16661075397
noncomputable def c2714tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3f40c133f4c0c00c3c3033c3c0c
noncomputable def c2714tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33fcc3ff0ffc0e30cbc320cc803f
noncomputable def c2714t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c2714tl c2714tr
noncomputable def c2714S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2714t⟩
theorem c2714tl_closed : every (GhostNGram.checkLocal c2714M c2714S 1) c2714tl.values = true := by
  decide +kernel
theorem c2714tr_closed : every (GhostNGram.checkLocal c2714M c2714S 1) c2714tr.values = true := by
  decide +kernel
theorem c2714t_closed : every (GhostNGram.checkLocal c2714M c2714S 1) c2714t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c2714tl c2714tr (by decide +kernel) c2714tl_closed c2714tr_closed
noncomputable def c2714 : VerifiedNonhalting4 := ⟨c2714M,
  GhostNGram.check_neverHalts c2714M c2714S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2714t_closed)⟩
noncomputable def c2715M : Machine 4 := unpackMachine4 16661075457
noncomputable def c2715t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c0e33fc00e0ff43323038c01f00403c00c0cf030f00c1
noncomputable def c2715S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2715t⟩
theorem c2715t_closed : every (GhostNGram.checkLocal c2715M c2715S 1) c2715t.values = true := by
  decide +kernel
noncomputable def c2715 : VerifiedNonhalting4 := ⟨c2715M,
  GhostNGram.check_neverHalts c2715M c2715S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2715t_closed)⟩
noncomputable def c2716M : Machine 4 := unpackMachine4 16792275217
noncomputable def c2716tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33f4c3df0f700100c3c3033c00c1
noncomputable def c2716tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33ffc03f0fc3320ff4c32f0cbc0e
noncomputable def c2716t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c2716tl c2716tr
noncomputable def c2716S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2716t⟩
theorem c2716tl_closed : every (GhostNGram.checkLocal c2716M c2716S 1) c2716tl.values = true := by
  decide +kernel
theorem c2716tr_closed : every (GhostNGram.checkLocal c2716M c2716S 1) c2716tr.values = true := by
  decide +kernel
theorem c2716t_closed : every (GhostNGram.checkLocal c2716M c2716S 1) c2716t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c2716tl c2716tr (by decide +kernel) c2716tl_closed c2716tr_closed
noncomputable def c2716 : VerifiedNonhalting4 := ⟨c2716M,
  GhostNGram.check_neverHalts c2716M c2716S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2716t_closed)⟩
noncomputable def c2717M : Machine 4 := unpackMachine4 16856275217
noncomputable def c2717tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3f43fdc3f7c3d03f4cfdc307cf00307c3000c0c3033c0c3d
noncomputable def c2717tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33ffcff30ffc0ef00fc3f3cc8332cccb0323ff7ffdf0cbf32
noncomputable def c2717t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c2717tl c2717tr
noncomputable def c2717S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2717t⟩
theorem c2717tl_closed : every (GhostNGram.checkLocal c2717M c2717S 1) c2717tl.values = true := by
  decide +kernel
theorem c2717tr_closed : every (GhostNGram.checkLocal c2717M c2717S 1) c2717tr.values = true := by
  decide +kernel
theorem c2717t_closed : every (GhostNGram.checkLocal c2717M c2717S 1) c2717t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c2717tl c2717tr (by decide +kernel) c2717tl_closed c2717tr_closed
noncomputable def c2717 : VerifiedNonhalting4 := ⟨c2717M,
  GhostNGram.check_neverHalts c2717M c2717S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2717t_closed)⟩
noncomputable def c2718M : Machine 4 := unpackMachine4 16920275217
noncomputable def c2718tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ff7c3d0ff73fd03070c100c0cf0f3c0c3d
noncomputable def c2718tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3ff003f00ccfffccbc0e0ccb3323cc8003
noncomputable def c2718t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c2718tl c2718tr
noncomputable def c2718S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2718t⟩
theorem c2718tl_closed : every (GhostNGram.checkLocal c2718M c2718S 1) c2718tl.values = true := by
  decide +kernel
theorem c2718tr_closed : every (GhostNGram.checkLocal c2718M c2718S 1) c2718tr.values = true := by
  decide +kernel
theorem c2718t_closed : every (GhostNGram.checkLocal c2718M c2718S 1) c2718t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c2718tl c2718tr (by decide +kernel) c2718tl_closed c2718tr_closed
noncomputable def c2718 : VerifiedNonhalting4 := ⟨c2718M,
  GhostNGram.check_neverHalts c2718M c2718S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2718t_closed)⟩
noncomputable def c2719M : Machine 4 := unpackMachine4 17112275217
noncomputable def c2719t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcff0ccbc0ef00cc3d00c0cf003043fd
noncomputable def c2719S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2719t⟩
theorem c2719t_closed : every (GhostNGram.checkLocal c2719M c2719S 1) c2719t.values = true := by
  decide +kernel
noncomputable def c2719 : VerifiedNonhalting4 := ⟨c2719M,
  GhostNGram.check_neverHalts c2719M c2719S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2719t_closed)⟩
noncomputable def c2720M : Machine 4 := unpackMachine4 17176275217
noncomputable def c2720tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33f7cfd30f7c3d03f40010307c3000c0c3033c003d
noncomputable def c2720tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3f33fcc03f00cc3f0038c0e00cbc320ccbc0e
noncomputable def c2720t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c2720tl c2720tr
noncomputable def c2720S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2720t⟩
theorem c2720tl_closed : every (GhostNGram.checkLocal c2720M c2720S 1) c2720tl.values = true := by
  decide +kernel
theorem c2720tr_closed : every (GhostNGram.checkLocal c2720M c2720S 1) c2720tr.values = true := by
  decide +kernel
theorem c2720t_closed : every (GhostNGram.checkLocal c2720M c2720S 1) c2720t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c2720tl c2720tr (by decide +kernel) c2720tl_closed c2720tr_closed
noncomputable def c2720 : VerifiedNonhalting4 := ⟨c2720M,
  GhostNGram.check_neverHalts c2720M c2720S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2720t_closed)⟩
noncomputable def c2721M : Machine 4 := unpackMachine4 17240275217
noncomputable def c2721t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x33fcc3ff0ffc0ef0c8332f00fcfdf0f4cfd0304030f0c0cf030f43fd
noncomputable def c2721S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2721t⟩
theorem c2721t_closed : every (GhostNGram.checkLocal c2721M c2721S 1) c2721t.values = true := by
  decide +kernel
noncomputable def c2721 : VerifiedNonhalting4 := ⟨c2721M,
  GhostNGram.check_neverHalts c2721M c2721S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2721t_closed)⟩
noncomputable def c2722M : Machine 4 := unpackMachine4 17368275217
noncomputable def c2722t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcfff0cfc3f0cc83fdf0cbc0e33f4c3df0f4cf000c3c300307cfd
noncomputable def c2722S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2722t⟩
theorem c2722t_closed : every (GhostNGram.checkLocal c2722M c2722S 1) c2722t.values = true := by
  decide +kernel
noncomputable def c2722 : VerifiedNonhalting4 := ⟨c2722M,
  GhostNGram.check_neverHalts c2722M c2722S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2722t_closed)⟩
noncomputable def c2723M : Machine 4 := unpackMachine4 17432275217
noncomputable def c2723t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0cccfff0383323038c33f0f403d30f7c0100c0cf003043fd
noncomputable def c2723S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2723t⟩
theorem c2723t_closed : every (GhostNGram.checkLocal c2723M c2723S 1) c2723t.values = true := by
  decide +kernel
noncomputable def c2723 : VerifiedNonhalting4 := ⟨c2723M,
  GhostNGram.check_neverHalts c2723M c2723S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2723t_closed)⟩
noncomputable def c2724M : Machine 4 := unpackMachine4 17496275217
noncomputable def c2724t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcfff0cfc3f0cc83fdf0cbc0e33f4c3df0f4cf000c3c300307cfd
noncomputable def c2724S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2724t⟩
theorem c2724t_closed : every (GhostNGram.checkLocal c2724M c2724S 1) c2724t.values = true := by
  decide +kernel
noncomputable def c2724 : VerifiedNonhalting4 := ⟨c2724M,
  GhostNGram.check_neverHalts c2724M c2724S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2724t_closed)⟩
noncomputable def c2725M : Machine 4 := unpackMachine4 17560275217
noncomputable def c2725t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33fc332f03bc3330f7c3d00c0cf003043fd
noncomputable def c2725S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2725t⟩
theorem c2725t_closed : every (GhostNGram.checkLocal c2725M c2725S 1) c2725t.values = true := by
  decide +kernel
noncomputable def c2725 : VerifiedNonhalting4 := ⟨c2725M,
  GhostNGram.check_neverHalts c2725M c2725S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2725t_closed)⟩
noncomputable def c2726M : Machine 4 := unpackMachine4 17752275217
noncomputable def c2726t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcfff0cfc3f0cc83fdf0cbc0e33f4c3df0f4cf000c3c300307cfd
noncomputable def c2726S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2726t⟩
theorem c2726t_closed : every (GhostNGram.checkLocal c2726M c2726S 1) c2726t.values = true := by
  decide +kernel
noncomputable def c2726 : VerifiedNonhalting4 := ⟨c2726M,
  GhostNGram.check_neverHalts c2726M c2726S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2726t_closed)⟩
noncomputable def c2727M : Machine 4 := unpackMachine4 17880275217
noncomputable def c2727t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcff0ccbc0ef0ccc3d00c0cf003043fd
noncomputable def c2727S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2727t⟩
theorem c2727t_closed : every (GhostNGram.checkLocal c2727M c2727S 1) c2727t.values = true := by
  decide +kernel
noncomputable def c2727 : VerifiedNonhalting4 := ⟨c2727M,
  GhostNGram.check_neverHalts c2727M c2727S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2727t_closed)⟩
noncomputable def c2728M : Machine 4 := unpackMachine4 16667475217
noncomputable def c2728tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fd03f4cfdf3f4cf000c0c30f0c00c1
noncomputable def c2728tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33fcc3ff0fcc0ef0c8332003bc0e
noncomputable def c2728t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c2728tl c2728tr
noncomputable def c2728S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2728t⟩
theorem c2728tl_closed : every (GhostNGram.checkLocal c2728M c2728S 1) c2728tl.values = true := by
  decide +kernel
theorem c2728tr_closed : every (GhostNGram.checkLocal c2728M c2728S 1) c2728tr.values = true := by
  decide +kernel
theorem c2728t_closed : every (GhostNGram.checkLocal c2728M c2728S 1) c2728t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c2728tl c2728tr (by decide +kernel) c2728tl_closed c2728tr_closed
noncomputable def c2728 : VerifiedNonhalting4 := ⟨c2728M,
  GhostNGram.check_neverHalts c2728M c2728S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2728t_closed)⟩
noncomputable def c2729M : Machine 4 := unpackMachine4 16670675217
noncomputable def c2729t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c3f33ffc0ef0c833230fccfdf3f4cf000c3c3003043fd
noncomputable def c2729S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2729t⟩
theorem c2729t_closed : every (GhostNGram.checkLocal c2729M c2729S 1) c2729t.values = true := by
  decide +kernel
noncomputable def c2729 : VerifiedNonhalting4 := ⟨c2729M,
  GhostNGram.check_neverHalts c2729M c2729S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2729t_closed)⟩
noncomputable def c2730M : Machine 4 := unpackMachine4 16677075217
noncomputable def c2730t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0fccfff0c8332f0f8cfdf3f4cf000c3c3003043fd
noncomputable def c2730S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2730t⟩
theorem c2730t_closed : every (GhostNGram.checkLocal c2730M c2730S 1) c2730t.values = true := by
  decide +kernel
noncomputable def c2730 : VerifiedNonhalting4 := ⟨c2730M,
  GhostNGram.check_neverHalts c2730M c2730S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2730t_closed)⟩
noncomputable def c2731M : Machine 4 := unpackMachine4 16680275217
noncomputable def c2731t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcff0cc8c3ef0f80c100c0cf0f0043fd
noncomputable def c2731S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2731t⟩
theorem c2731t_closed : every (GhostNGram.checkLocal c2731M c2731S 1) c2731t.values = true := by
  decide +kernel
noncomputable def c2731 : VerifiedNonhalting4 := ⟨c2731M,
  GhostNGram.check_neverHalts c2731M c2731S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2731t_closed)⟩
noncomputable def c2732M : Machine 4 := unpackMachine4 16683475217
noncomputable def c2732t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0fccfff0c8332f0f8cfdf3f4cf000c3c3003043fd
noncomputable def c2732S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2732t⟩
theorem c2732t_closed : every (GhostNGram.checkLocal c2732M c2732S 1) c2732t.values = true := by
  decide +kernel
noncomputable def c2732 : VerifiedNonhalting4 := ⟨c2732M,
  GhostNGram.check_neverHalts c2732M c2732S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2732t_closed)⟩
noncomputable def c2733M : Machine 4 := unpackMachine4 16814675217
noncomputable def c2733t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcfff00fc3f0cc8c32f0cbc3ef3f40c133f4cf000c3c30c0043fd
noncomputable def c2733S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2733t⟩
theorem c2733t_closed : every (GhostNGram.checkLocal c2733M c2733S 1) c2733t.values = true := by
  decide +kernel
noncomputable def c2733 : VerifiedNonhalting4 := ⟨c2733M,
  GhostNGram.check_neverHalts c2733M c2733S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2733t_closed)⟩
noncomputable def c2734M : Machine 4 := unpackMachine4 16878675217
noncomputable def c2734tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3fdcff4cfd03f70fdf3f7cf00307c3000c0c3033c30c1
noncomputable def c2734tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfff3fcc3ff0fbc03f0ff3323ccbc32fff70320ccbf32
noncomputable def c2734t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c2734tl c2734tr
noncomputable def c2734S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2734t⟩
theorem c2734tl_closed : every (GhostNGram.checkLocal c2734M c2734S 1) c2734tl.values = true := by
  decide +kernel
theorem c2734tr_closed : every (GhostNGram.checkLocal c2734M c2734S 1) c2734tr.values = true := by
  decide +kernel
theorem c2734t_closed : every (GhostNGram.checkLocal c2734M c2734S 1) c2734t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c2734tl c2734tr (by decide +kernel) c2734tl_closed c2734tr_closed
noncomputable def c2734 : VerifiedNonhalting4 := ⟨c2734M,
  GhostNGram.check_neverHalts c2734M c2734S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2734t_closed)⟩
noncomputable def c2735M : Machine 4 := unpackMachine4 16942675217
noncomputable def c2735tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffd0ff73fd3ff40c100c0cf0f3c30c1
noncomputable def c2735tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cffc00fc0333ffc3eccc8f32fcc8003
noncomputable def c2735t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c2735tl c2735tr
noncomputable def c2735S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2735t⟩
theorem c2735tl_closed : every (GhostNGram.checkLocal c2735M c2735S 1) c2735tl.values = true := by
  decide +kernel
theorem c2735tr_closed : every (GhostNGram.checkLocal c2735M c2735S 1) c2735tr.values = true := by
  decide +kernel
theorem c2735t_closed : every (GhostNGram.checkLocal c2735M c2735S 1) c2735t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c2735tl c2735tr (by decide +kernel) c2735tl_closed c2735tr_closed
noncomputable def c2735 : VerifiedNonhalting4 := ⟨c2735M,
  GhostNGram.check_neverHalts c2735M c2735S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2735t_closed)⟩
noncomputable def c2736M : Machine 4 := unpackMachine4 17134675217
noncomputable def c2736t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33fc332f0fbc0330f7c3d00c0cf003043fd
noncomputable def c2736S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2736t⟩
theorem c2736t_closed : every (GhostNGram.checkLocal c2736M c2736S 1) c2736t.values = true := by
  decide +kernel
noncomputable def c2736 : VerifiedNonhalting4 := ⟨c2736M,
  GhostNGram.check_neverHalts c2736M c2736S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2736t_closed)⟩
noncomputable def c2737M : Machine 4 := unpackMachine4 17198675217
noncomputable def c2737t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcff30fbc3ef00c3fd00c0cf00304332
noncomputable def c2737S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2737t⟩
theorem c2737t_closed : every (GhostNGram.checkLocal c2737M c2737S 1) c2737t.values = true := by
  decide +kernel
noncomputable def c2737 : VerifiedNonhalting4 := ⟨c2737M,
  GhostNGram.check_neverHalts c2737M c2737S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2737t_closed)⟩
noncomputable def c2738M : Machine 4 := unpackMachine4 17262675217
noncomputable def c2738t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0fccfff00c332f0f8c3f0ff4cfdf3f4cf000c3c300307c32
noncomputable def c2738S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2738t⟩
theorem c2738t_closed : every (GhostNGram.checkLocal c2738M c2738S 1) c2738t.values = true := by
  decide +kernel
noncomputable def c2738 : VerifiedNonhalting4 := ⟨c2738M,
  GhostNGram.check_neverHalts c2738M c2738S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2738t_closed)⟩
noncomputable def c2739M : Machine 4 := unpackMachine4 17390675217
noncomputable def c2739t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c3f33ffc3ef0c8332f0cccfdf3f4cf000c3c3003043fd
noncomputable def c2739S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2739t⟩
theorem c2739t_closed : every (GhostNGram.checkLocal c2739M c2739S 1) c2739t.values = true := by
  decide +kernel
noncomputable def c2739 : VerifiedNonhalting4 := ⟨c2739M,
  GhostNGram.check_neverHalts c2739M c2739S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2739t_closed)⟩
noncomputable def c2740M : Machine 4 := unpackMachine4 17454675217
noncomputable def c2740t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33fcc3ef0fbc3303043fd00c0cf0f004332
noncomputable def c2740S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2740t⟩
theorem c2740t_closed : every (GhostNGram.checkLocal c2740M c2740S 1) c2740t.values = true := by
  decide +kernel
noncomputable def c2740 : VerifiedNonhalting4 := ⟨c2740M,
  GhostNGram.check_neverHalts c2740M c2740S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2740t_closed)⟩
noncomputable def c2741M : Machine 4 := unpackMachine4 17518675217
noncomputable def c2741t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c3f33ffc3ef0c8332f0cccfdf3f4cf000c3c3003043fd
noncomputable def c2741S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2741t⟩
theorem c2741t_closed : every (GhostNGram.checkLocal c2741M c2741S 1) c2741t.values = true := by
  decide +kernel
noncomputable def c2741 : VerifiedNonhalting4 := ⟨c2741M,
  GhostNGram.check_neverHalts c2741M c2741S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2741t_closed)⟩
noncomputable def c2742M : Machine 4 := unpackMachine4 17582675217
noncomputable def c2742t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33ffc3ef0cc3fd00c0cf00304332
noncomputable def c2742S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2742t⟩
theorem c2742t_closed : every (GhostNGram.checkLocal c2742M c2742S 1) c2742t.values = true := by
  decide +kernel
noncomputable def c2742 : VerifiedNonhalting4 := ⟨c2742M,
  GhostNGram.check_neverHalts c2742M c2742S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2742t_closed)⟩
noncomputable def c2743M : Machine 4 := unpackMachine4 17774675217
noncomputable def c2743t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c3f33ffc3ef0c8332f0cccfdf3f4cf000c3c3003043fd
noncomputable def c2743S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2743t⟩
theorem c2743t_closed : every (GhostNGram.checkLocal c2743M c2743S 1) c2743t.values = true := by
  decide +kernel
noncomputable def c2743 : VerifiedNonhalting4 := ⟨c2743M,
  GhostNGram.check_neverHalts c2743M c2743S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2743t_closed)⟩
noncomputable def c2744M : Machine 4 := unpackMachine4 17838675217
noncomputable def c2744t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcfff0cfc3f33f8332f0fbcfe0ff4cfdf3f4cf000c3c300307c32
noncomputable def c2744S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2744t⟩
theorem c2744t_closed : every (GhostNGram.checkLocal c2744M c2744S 1) c2744t.values = true := by
  decide +kernel
noncomputable def c2744 : VerifiedNonhalting4 := ⟨c2744M,
  GhostNGram.check_neverHalts c2744M c2744S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2744t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part135
