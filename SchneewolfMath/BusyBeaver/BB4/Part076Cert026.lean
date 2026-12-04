import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part076
noncomputable def c2485M : Machine 4 := unpackMachine4 213063487
noncomputable def c2485tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x39b88174f20000eba0a2500005174b9c66e205d3c8000049741000000000040228380001008b0e00004000038002894
noncomputable def c2485tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x22cbae92f703c5945d2fb371e5174bec002eba4bdc00788174f308f3600022b22cdae928ac8f36ba4a2b0078c974f30
noncomputable def c2485tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2391625697452) c2485tlll c2485tllr
noncomputable def c2485tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x3ae9e7c58b3200016277140002c9d3c58000b2740002e8228166e325d3dc39b8c974f7000000008a0628c8000589
noncomputable def c2485tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x1de05d17e62c7ae925f98f1eba497e771e525e7dd8f36ba79f14000525e7dd3c594979f74007ae925f9
noncomputable def c2485tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2391674578885) c2485tlrl c2485tlrr
noncomputable def c2485tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2459857137520) c2485tll c2485tlr
noncomputable def c2485trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x17e017492e3c580000e08000004538200014114e0b9b7c9745f9e6de05d17e4077c9745f966df25d17e77140000382
noncomputable def c2485trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x22cdae8ba3e3c59492e8fb71e524ba3e000eba2e8fb97e497492ee5f805d24b817e497492e65f925d24b8000524ba3e
noncomputable def c2485trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1751811311918) c2485trll c2485trlr
noncomputable def c2485trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x78800060b3c58002e9999b88000403e6e2000100f71e524bdd23c58002f74b71e000bdd23c59492f74b714000ba66
noncomputable def c2485trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x8f2eba2f94c00bae8be538b2eba2f94d9b8c974e4b01e325d182d9b88174e4be6e205d392f9b8c974e4b
noncomputable def c2485trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 32347997707) c2485trrl c2485trrr
noncomputable def c2485tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2460393978430) c2485trl c2485trr
noncomputable def c2485t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1767246349817) c2485tl c2485tr
noncomputable def c2485S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x497402e8ba49745d24b0016ba080010000), (unpackWindows 13 3 5 0x6e3c8f37166e3cbc597002fcdc59b880f13c59b8a00038000), c2485t⟩
theorem c2485tlll_closed : every (GhostNGram.checkLocal c2485M c2485S 2) c2485tlll.values = true := by
  decide +kernel
theorem c2485tllr_closed : every (GhostNGram.checkLocal c2485M c2485S 2) c2485tllr.values = true := by
  decide +kernel
theorem c2485tll_closed : every (GhostNGram.checkLocal c2485M c2485S 2) c2485tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2391625697452) c2485tlll c2485tllr (by decide +kernel) c2485tlll_closed c2485tllr_closed
theorem c2485tlrl_closed : every (GhostNGram.checkLocal c2485M c2485S 2) c2485tlrl.values = true := by
  decide +kernel
theorem c2485tlrr_closed : every (GhostNGram.checkLocal c2485M c2485S 2) c2485tlrr.values = true := by
  decide +kernel
theorem c2485tlr_closed : every (GhostNGram.checkLocal c2485M c2485S 2) c2485tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2391674578885) c2485tlrl c2485tlrr (by decide +kernel) c2485tlrl_closed c2485tlrr_closed
theorem c2485tl_closed : every (GhostNGram.checkLocal c2485M c2485S 2) c2485tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2459857137520) c2485tll c2485tlr (by decide +kernel) c2485tll_closed c2485tlr_closed
theorem c2485trll_closed : every (GhostNGram.checkLocal c2485M c2485S 2) c2485trll.values = true := by
  decide +kernel
theorem c2485trlr_closed : every (GhostNGram.checkLocal c2485M c2485S 2) c2485trlr.values = true := by
  decide +kernel
theorem c2485trl_closed : every (GhostNGram.checkLocal c2485M c2485S 2) c2485trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1751811311918) c2485trll c2485trlr (by decide +kernel) c2485trll_closed c2485trlr_closed
theorem c2485trrl_closed : every (GhostNGram.checkLocal c2485M c2485S 2) c2485trrl.values = true := by
  decide +kernel
theorem c2485trrr_closed : every (GhostNGram.checkLocal c2485M c2485S 2) c2485trrr.values = true := by
  decide +kernel
theorem c2485trr_closed : every (GhostNGram.checkLocal c2485M c2485S 2) c2485trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 32347997707) c2485trrl c2485trrr (by decide +kernel) c2485trrl_closed c2485trrr_closed
theorem c2485tr_closed : every (GhostNGram.checkLocal c2485M c2485S 2) c2485tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2460393978430) c2485trl c2485trr (by decide +kernel) c2485trl_closed c2485trr_closed
theorem c2485t_closed : every (GhostNGram.checkLocal c2485M c2485S 2) c2485t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1767246349817) c2485tl c2485tr (by decide +kernel) c2485tl_closed c2485tr_closed
noncomputable def c2485 : VerifiedNonhalting4 := ⟨c2485M,
  GhostNGram.check_neverHalts c2485M c2485S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2485t_closed)⟩
noncomputable def c2486M : Machine 4 := unpackMachine4 216263487
noncomputable def c2486tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x2a996eec4077c370de101de04cb6a4000436ca9d00012db2a7400aee1bbb17aaa000122400000022810001bbc8a04003800279400000000401ea38000100000fbbc9e50ef50002a9d
noncomputable def c2486tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x77c377c4b01df2ddf12cefc265b85e00012dde558efc6e1b85e01de000142c003a65b63e3bd400265580005e453823bd40000e080000045382000fb86d8f80004377956
noncomputable def c2486t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 32157142497) c2486tl c2486tr
noncomputable def c2486S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x996f70dcb7786efbbc80994b7086e000240010000), (unpackWindows 4 3 5 0x1de77a80038000), c2486t⟩
theorem c2486tl_closed : every (GhostNGram.checkLocal c2486M c2486S 2) c2486tl.values = true := by
  decide +kernel
theorem c2486tr_closed : every (GhostNGram.checkLocal c2486M c2486S 2) c2486tr.values = true := by
  decide +kernel
theorem c2486t_closed : every (GhostNGram.checkLocal c2486M c2486S 2) c2486t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 32157142497) c2486tl c2486tr (by decide +kernel) c2486tl_closed c2486tr_closed
noncomputable def c2486 : VerifiedNonhalting4 := ⟨c2486M,
  GhostNGram.check_neverHalts c2486M c2486S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2486t_closed)⟩
noncomputable def c2487M : Machine 4 := unpackMachine4 222663487
noncomputable def c2487tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0c8c3100f703df0f00310000c0030f3031
noncomputable def c2487tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc0c303cc0cf03033b0cec3c8cf2f3cbc03
noncomputable def c2487t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c2487tl c2487tr
noncomputable def c2487S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2487t⟩
theorem c2487tl_closed : every (GhostNGram.checkLocal c2487M c2487S 1) c2487tl.values = true := by
  decide +kernel
theorem c2487tr_closed : every (GhostNGram.checkLocal c2487M c2487S 1) c2487tr.values = true := by
  decide +kernel
theorem c2487t_closed : every (GhostNGram.checkLocal c2487M c2487S 1) c2487t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c2487tl c2487tr (by decide +kernel) c2487tl_closed c2487tr_closed
noncomputable def c2487 : VerifiedNonhalting4 := ⟨c2487M,
  GhostNGram.check_neverHalts c2487M c2487S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2487t_closed)⟩
noncomputable def c2488M : Machine 4 := unpackMachine4 248263487
noncomputable def c2488tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcff4f3fd3c3f7c03dfc0f7f0fd3cfc73031fc0c4303c000033000000c7f3f1
noncomputable def c2488tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3fffe3c00c3ffe3c3fbf0fe3fffbc032003c8fffd03ff43ffdffff7c0fe
noncomputable def c2488t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259069) c2488tl c2488tr
noncomputable def c2488S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 5 3 2 0x3f3c3f00), c2488t⟩
theorem c2488tl_closed : every (GhostNGram.checkLocal c2488M c2488S 2) c2488tl.values = true := by
  decide +kernel
theorem c2488tr_closed : every (GhostNGram.checkLocal c2488M c2488S 2) c2488tr.values = true := by
  decide +kernel
theorem c2488t_closed : every (GhostNGram.checkLocal c2488M c2488S 2) c2488t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259069) c2488tl c2488tr (by decide +kernel) c2488tl_closed c2488tr_closed
noncomputable def c2488 : VerifiedNonhalting4 := ⟨c2488M,
  GhostNGram.check_neverHalts c2488M c2488S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2488t_closed)⟩
noncomputable def c2489M : Machine 4 := unpackMachine4 254663487
noncomputable def c2489tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0c8c3100f703df0f00310000c0030f3031
noncomputable def c2489tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff0c3c3cf0cfc303fb0fec3c8cf2f3cbc03
noncomputable def c2489t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c2489tl c2489tr
noncomputable def c2489S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2489t⟩
theorem c2489tl_closed : every (GhostNGram.checkLocal c2489M c2489S 1) c2489tl.values = true := by
  decide +kernel
theorem c2489tr_closed : every (GhostNGram.checkLocal c2489M c2489S 1) c2489tr.values = true := by
  decide +kernel
theorem c2489t_closed : every (GhostNGram.checkLocal c2489M c2489S 1) c2489t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c2489tl c2489tr (by decide +kernel) c2489tl_closed c2489tr_closed
noncomputable def c2489 : VerifiedNonhalting4 := ⟨c2489M,
  GhostNGram.check_neverHalts c2489M c2489S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2489t_closed)⟩
noncomputable def c2490M : Machine 4 := unpackMachine4 2753895487
noncomputable def c2490tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xf03c7c031303c7fcfc0f3f0fcfc000c7f0fcfc0f0f0fcfc3000000cc000f0c00c0f00cfc
noncomputable def c2490tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfcc3c330f3cc3ff003fcfc8f003fc03c33f23c3cbf0f2f00c8333d3ccf7f33d003c8f3f2
noncomputable def c2490t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245821) c2490tl c2490tr
noncomputable def c2490S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 5 3 2 0x3f3c3f00), c2490t⟩
theorem c2490tl_closed : every (GhostNGram.checkLocal c2490M c2490S 2) c2490tl.values = true := by
  decide +kernel
theorem c2490tr_closed : every (GhostNGram.checkLocal c2490M c2490S 2) c2490tr.values = true := by
  decide +kernel
theorem c2490t_closed : every (GhostNGram.checkLocal c2490M c2490S 2) c2490t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245821) c2490tl c2490tr (by decide +kernel) c2490tl_closed c2490tr_closed
noncomputable def c2490 : VerifiedNonhalting4 := ⟨c2490M,
  GhostNGram.check_neverHalts c2490M c2490S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2490t_closed)⟩
noncomputable def c2491M : Machine 4 := unpackMachine4 4033895487
noncomputable def c2491tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x8a04ef50002b9d01de015f0a24988057c28ac92000a3700005f0da9c05657c36a922a3800010000000000401ea38000100000e0009e525595f0daa4
noncomputable def c2491tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xa8af8937acaa2be24de55900574e201de000142e498800050b4c540000e080000045382000e2be1af6b248af86c53bd40000e0815900574e2
noncomputable def c2491t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1311307213725) c2491tl c2491tr
noncomputable def c2491S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x15f0015c0010000), (unpackWindows 11 3 5 0x1595400acab2056524c4077a62a3bd559240038000), c2491t⟩
theorem c2491tl_closed : every (GhostNGram.checkLocal c2491M c2491S 2) c2491tl.values = true := by
  decide +kernel
theorem c2491tr_closed : every (GhostNGram.checkLocal c2491M c2491S 2) c2491tr.values = true := by
  decide +kernel
theorem c2491t_closed : every (GhostNGram.checkLocal c2491M c2491S 2) c2491t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1311307213725) c2491tl c2491tr (by decide +kernel) c2491tl_closed c2491tr_closed
noncomputable def c2491 : VerifiedNonhalting4 := ⟨c2491M,
  GhostNGram.check_neverHalts c2491M c2491S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2491t_closed)⟩
noncomputable def c2492M : Machine 4 := unpackMachine4 7873895487
noncomputable def c2492tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x6f12000a790000000228103799d51b738998059d2800019d51b738de67546dce3799d3ee90000674fb9c03799d3ee926a38000100000000004022a38000100000e000a2500788059d28
noncomputable def c2492tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x1a2ceb94dbc68b3ae53002e2cea8fc078800050be266000142dbcb8b3aa3f037801653a9335000038200000114e09bc48b3a7cd4cd4000b2740038b3a7c53c540000e0b8de00594ea
noncomputable def c2492t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1036429307037) c2492tl c2492tr
noncomputable def c2492S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x167401640010000), (unpackWindows 11 3 5 0x1c6f00de713301e2de34006a66a3c54de240038000), c2492t⟩
theorem c2492tl_closed : every (GhostNGram.checkLocal c2492M c2492S 2) c2492tl.values = true := by
  decide +kernel
theorem c2492tr_closed : every (GhostNGram.checkLocal c2492M c2492S 2) c2492tr.values = true := by
  decide +kernel
theorem c2492t_closed : every (GhostNGram.checkLocal c2492M c2492S 2) c2492t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1036429307037) c2492tl c2492tr (by decide +kernel) c2492tl_closed c2492tr_closed
noncomputable def c2492 : VerifiedNonhalting4 := ⟨c2492M,
  GhostNGram.check_neverHalts c2492M c2492S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2492t_closed)⟩
noncomputable def c2493M : Machine 4 := unpackMachine4 14273895487
noncomputable def c2493t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c00c333f0ccf7c032003c80cfc000c4f0c00000330000c0f3c03d
noncomputable def c2493S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0x3c3f00), c2493t⟩
theorem c2493t_closed : every (GhostNGram.checkLocal c2493M c2493S 2) c2493t.values = true := by
  decide +kernel
noncomputable def c2493 : VerifiedNonhalting4 := ⟨c2493M,
  GhostNGram.check_neverHalts c2493M c2493S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2493t_closed)⟩
noncomputable def c2494M : Machine 4 := unpackMachine4 16833895487
noncomputable def c2494tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc7c03d0f3f0fcfcff3f0303cfc0f0f0c0000033000fc3000cfc
noncomputable def c2494tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf33ffccfcf003fc00c333f003c8f0f23ccf7f33df00cbf0f2
noncomputable def c2494t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13117) c2494tl c2494tr
noncomputable def c2494S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 5 3 2 0x3f3c3f00), c2494t⟩
theorem c2494tl_closed : every (GhostNGram.checkLocal c2494M c2494S 2) c2494tl.values = true := by
  decide +kernel
theorem c2494tr_closed : every (GhostNGram.checkLocal c2494M c2494S 2) c2494tr.values = true := by
  decide +kernel
theorem c2494t_closed : every (GhostNGram.checkLocal c2494M c2494S 2) c2494t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13117) c2494tl c2494tr (by decide +kernel) c2494tl_closed c2494tr_closed
noncomputable def c2494 : VerifiedNonhalting4 := ⟨c2494M,
  GhostNGram.check_neverHalts c2494M c2494S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2494t_closed)⟩
noncomputable def c2495M : Machine 4 := unpackMachine4 20673895487
noncomputable def c2495t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c00c333f0ccf7c032003c80cfc000c4f0c00000330000c0f3c03d
noncomputable def c2495S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0x3c3f00), c2495t⟩
theorem c2495t_closed : every (GhostNGram.checkLocal c2495M c2495S 2) c2495t.values = true := by
  decide +kernel
noncomputable def c2495 : VerifiedNonhalting4 := ⟨c2495M,
  GhostNGram.check_neverHalts c2495M c2495S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2495t_closed)⟩
noncomputable def c2496M : Machine 4 := unpackMachine4 193911487
noncomputable def c2496t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3cbc03c3cb03203c8cf200f4031c0c4c3c0000c00f0f303d
noncomputable def c2496S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c2496t⟩
theorem c2496t_closed : every (GhostNGram.checkLocal c2496M c2496S 1) c2496t.values = true := by
  decide +kernel
noncomputable def c2496 : VerifiedNonhalting4 := ⟨c2496M,
  GhostNGram.check_neverHalts c2496M c2496S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2496t_closed)⟩
noncomputable def c2497M : Machine 4 := unpackMachine4 197119487
noncomputable def c2497tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c803dc0f7032f0f00310000c0030f3031
noncomputable def c2497tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cc3030f0c3330f00e33cbcf2003bc03
noncomputable def c2497t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c2497tl c2497tr
noncomputable def c2497S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c2497t⟩
theorem c2497tl_closed : every (GhostNGram.checkLocal c2497M c2497S 1) c2497tl.values = true := by
  decide +kernel
theorem c2497tr_closed : every (GhostNGram.checkLocal c2497M c2497S 1) c2497tr.values = true := by
  decide +kernel
theorem c2497t_closed : every (GhostNGram.checkLocal c2497M c2497S 1) c2497t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c2497tl c2497tr (by decide +kernel) c2497tl_closed c2497tr_closed
noncomputable def c2497 : VerifiedNonhalting4 := ⟨c2497M,
  GhostNGram.check_neverHalts c2497M c2497S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2497t_closed)⟩
noncomputable def c2498M : Machine 4 := unpackMachine4 200319487
noncomputable def c2498tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c803dc0f7032f0f00310000c0030f3031
noncomputable def c2498tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cc3030f0c3330f00e33cbcf2003bc03
noncomputable def c2498t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c2498tl c2498tr
noncomputable def c2498S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c2498t⟩
theorem c2498tl_closed : every (GhostNGram.checkLocal c2498M c2498S 1) c2498tl.values = true := by
  decide +kernel
theorem c2498tr_closed : every (GhostNGram.checkLocal c2498M c2498S 1) c2498tr.values = true := by
  decide +kernel
theorem c2498t_closed : every (GhostNGram.checkLocal c2498M c2498S 1) c2498t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c2498tl c2498tr (by decide +kernel) c2498tl_closed c2498tr_closed
noncomputable def c2498 : VerifiedNonhalting4 := ⟨c2498M,
  GhostNGram.check_neverHalts c2498M c2498S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2498t_closed)⟩
noncomputable def c2499M : Machine 4 := unpackMachine4 203519487
noncomputable def c2499tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0c803dc0f4032f0f00310000c0030f3031
noncomputable def c2499tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf30c0c3c30ccc3003b00ec3c8cf2f3cbc03
noncomputable def c2499t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c2499tl c2499tr
noncomputable def c2499S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c2499t⟩
theorem c2499tl_closed : every (GhostNGram.checkLocal c2499M c2499S 1) c2499tl.values = true := by
  decide +kernel
theorem c2499tr_closed : every (GhostNGram.checkLocal c2499M c2499S 1) c2499tr.values = true := by
  decide +kernel
theorem c2499t_closed : every (GhostNGram.checkLocal c2499M c2499S 1) c2499t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c2499tl c2499tr (by decide +kernel) c2499tl_closed c2499tr_closed
noncomputable def c2499 : VerifiedNonhalting4 := ⟨c2499M,
  GhostNGram.check_neverHalts c2499M c2499S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2499t_closed)⟩
noncomputable def c2500M : Machine 4 := unpackMachine4 206719487
noncomputable def c2500tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x303203c803dc0f4032f0f00310000c0030f3031
noncomputable def c2500tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf30c0c3c30ccc3c03800333cbcf2003bc03
noncomputable def c2500t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c2500tl c2500tr
noncomputable def c2500S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c2500t⟩
theorem c2500tl_closed : every (GhostNGram.checkLocal c2500M c2500S 1) c2500tl.values = true := by
  decide +kernel
theorem c2500tr_closed : every (GhostNGram.checkLocal c2500M c2500S 1) c2500tr.values = true := by
  decide +kernel
theorem c2500t_closed : every (GhostNGram.checkLocal c2500M c2500S 1) c2500t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c2500tl c2500tr (by decide +kernel) c2500tl_closed c2500tr_closed
noncomputable def c2500 : VerifiedNonhalting4 := ⟨c2500M,
  GhostNGram.check_neverHalts c2500M c2500S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2500t_closed)⟩
noncomputable def c2501M : Machine 4 := unpackMachine4 216319487
noncomputable def c2501tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf0f0303ccc0f33300000033000cf00330c0
noncomputable def c2501tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf0cf7cc3d00cf4fc31000c4f031030c7c03d
noncomputable def c2501tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212028) c2501tll c2501tlr
noncomputable def c2501tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3f30cf0c30330cfc03cc338f0033cc0fc30ef3038030ef03cbcc32f0cc800f2f003830ce
noncomputable def c2501t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245810) c2501tl c2501tr
noncomputable def c2501S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xccc00), (unpackWindows 5 3 2 0xfcc3f00), c2501t⟩
theorem c2501tll_closed : every (GhostNGram.checkLocal c2501M c2501S 2) c2501tll.values = true := by
  decide +kernel
theorem c2501tlr_closed : every (GhostNGram.checkLocal c2501M c2501S 2) c2501tlr.values = true := by
  decide +kernel
theorem c2501tl_closed : every (GhostNGram.checkLocal c2501M c2501S 2) c2501tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212028) c2501tll c2501tlr (by decide +kernel) c2501tll_closed c2501tlr_closed
theorem c2501tr_closed : every (GhostNGram.checkLocal c2501M c2501S 2) c2501tr.values = true := by
  decide +kernel
theorem c2501t_closed : every (GhostNGram.checkLocal c2501M c2501S 2) c2501t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245810) c2501tl c2501tr (by decide +kernel) c2501tl_closed c2501tr_closed
noncomputable def c2501 : VerifiedNonhalting4 := ⟨c2501M,
  GhostNGram.check_neverHalts c2501M c2501S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2501t_closed)⟩
noncomputable def c2502M : Machine 4 := unpackMachine4 222719487
noncomputable def c2502tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cb0f2c0f4032c0c8031c0c4c3c0000c00f0f003d
noncomputable def c2502tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcc3f30fc03030f0c3000f003f3c800ec038c03
noncomputable def c2502t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c2502tl c2502tr
noncomputable def c2502S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c2502t⟩
theorem c2502tl_closed : every (GhostNGram.checkLocal c2502M c2502S 1) c2502tl.values = true := by
  decide +kernel
theorem c2502tr_closed : every (GhostNGram.checkLocal c2502M c2502S 1) c2502tr.values = true := by
  decide +kernel
theorem c2502t_closed : every (GhostNGram.checkLocal c2502M c2502S 1) c2502t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c2502tl c2502tr (by decide +kernel) c2502tl_closed c2502tr_closed
noncomputable def c2502 : VerifiedNonhalting4 := ⟨c2502M,
  GhostNGram.check_neverHalts c2502M c2502S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2502t_closed)⟩
noncomputable def c2503M : Machine 4 := unpackMachine4 229119487
noncomputable def c2503tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c803dc0f7032f0f00310000c0030f3031
noncomputable def c2503tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cc3030f0c3330f03e33cbcf200fbc03
noncomputable def c2503t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c2503tl c2503tr
noncomputable def c2503S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c2503t⟩
theorem c2503tl_closed : every (GhostNGram.checkLocal c2503M c2503S 1) c2503tl.values = true := by
  decide +kernel
theorem c2503tr_closed : every (GhostNGram.checkLocal c2503M c2503S 1) c2503tr.values = true := by
  decide +kernel
theorem c2503t_closed : every (GhostNGram.checkLocal c2503M c2503S 1) c2503t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c2503tl c2503tr (by decide +kernel) c2503tl_closed c2503tr_closed
noncomputable def c2503 : VerifiedNonhalting4 := ⟨c2503M,
  GhostNGram.check_neverHalts c2503M c2503S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2503t_closed)⟩
noncomputable def c2504M : Machine 4 := unpackMachine4 238719487
noncomputable def c2504tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c803dc0f7032f0f00310000c0030f3031
noncomputable def c2504tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf30c0c3c30ccc3c0f8c0333cbcf200fbc03
noncomputable def c2504t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c2504tl c2504tr
noncomputable def c2504S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c2504t⟩
theorem c2504tl_closed : every (GhostNGram.checkLocal c2504M c2504S 1) c2504tl.values = true := by
  decide +kernel
theorem c2504tr_closed : every (GhostNGram.checkLocal c2504M c2504S 1) c2504tr.values = true := by
  decide +kernel
theorem c2504t_closed : every (GhostNGram.checkLocal c2504M c2504S 1) c2504t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c2504tl c2504tr (by decide +kernel) c2504tl_closed c2504tr_closed
noncomputable def c2504 : VerifiedNonhalting4 := ⟨c2504M,
  GhostNGram.check_neverHalts c2504M c2504S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2504t_closed)⟩
noncomputable def c2505M : Machine 4 := unpackMachine4 251519487
noncomputable def c2505tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c803dc0f7032f0f00310000c0030f3031
noncomputable def c2505tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cc3030f0c3330f03e33cbcf200fbc03
noncomputable def c2505t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c2505tl c2505tr
noncomputable def c2505S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c2505t⟩
theorem c2505tl_closed : every (GhostNGram.checkLocal c2505M c2505S 1) c2505tl.values = true := by
  decide +kernel
theorem c2505tr_closed : every (GhostNGram.checkLocal c2505M c2505S 1) c2505tr.values = true := by
  decide +kernel
theorem c2505t_closed : every (GhostNGram.checkLocal c2505M c2505S 1) c2505t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c2505tl c2505tr (by decide +kernel) c2505tl_closed c2505tr_closed
noncomputable def c2505 : VerifiedNonhalting4 := ⟨c2505M,
  GhostNGram.check_neverHalts c2505M c2505S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2505t_closed)⟩
noncomputable def c2506M : Machine 4 := unpackMachine4 254719487
noncomputable def c2506tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c803dc0f7032f0f00310000c0030f3031
noncomputable def c2506tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cc3030f0c3330f03e33cbcf200fbc03
noncomputable def c2506t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c2506tl c2506tr
noncomputable def c2506S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c2506t⟩
theorem c2506tl_closed : every (GhostNGram.checkLocal c2506M c2506S 1) c2506tl.values = true := by
  decide +kernel
theorem c2506tr_closed : every (GhostNGram.checkLocal c2506M c2506S 1) c2506tr.values = true := by
  decide +kernel
theorem c2506t_closed : every (GhostNGram.checkLocal c2506M c2506S 1) c2506t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c2506tl c2506tr (by decide +kernel) c2506tl_closed c2506tr_closed
noncomputable def c2506 : VerifiedNonhalting4 := ⟨c2506M,
  GhostNGram.check_neverHalts c2506M c2506S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2506t_closed)⟩
noncomputable def c2507M : Machine 4 := unpackMachine4 468975487
noncomputable def c2507tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc4c3c3cf330000030000c030c0
noncomputable def c2507tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf30fc03fc0c0f23cc4c0d3c340ce
noncomputable def c2507t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3121) c2507tl c2507tr
noncomputable def c2507S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2507t⟩
theorem c2507tl_closed : every (GhostNGram.checkLocal c2507M c2507S 1) c2507tl.values = true := by
  decide +kernel
theorem c2507tr_closed : every (GhostNGram.checkLocal c2507M c2507S 1) c2507tr.values = true := by
  decide +kernel
theorem c2507t_closed : every (GhostNGram.checkLocal c2507M c2507S 1) c2507t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3121) c2507tl c2507tr (by decide +kernel) c2507tl_closed c2507tr_closed
noncomputable def c2507 : VerifiedNonhalting4 := ⟨c2507M,
  GhostNGram.check_neverHalts c2507M c2507S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2507t_closed)⟩
noncomputable def c2508M : Machine 4 := unpackMachine4 472175487
noncomputable def c2508tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30c4f3c00c70c00003000cc00c3c
noncomputable def c2508tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf30fc03fc0c0f23cc4c0d3c340ce
noncomputable def c2508t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c2508tl c2508tr
noncomputable def c2508S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2508t⟩
theorem c2508tl_closed : every (GhostNGram.checkLocal c2508M c2508S 1) c2508tl.values = true := by
  decide +kernel
theorem c2508tr_closed : every (GhostNGram.checkLocal c2508M c2508S 1) c2508tr.values = true := by
  decide +kernel
theorem c2508t_closed : every (GhostNGram.checkLocal c2508M c2508S 1) c2508t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c2508tl c2508tr (by decide +kernel) c2508tl_closed c2508tr_closed
noncomputable def c2508 : VerifiedNonhalting4 := ⟨c2508M,
  GhostNGram.check_neverHalts c2508M c2508S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2508t_closed)⟩
noncomputable def c2509M : Machine 4 := unpackMachine4 475375487
noncomputable def c2509tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30c4c3c3cf003103030c00003000cc00cc0
noncomputable def c2509tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf30c0cef00ff033c343323cc4c0d0c340f2
noncomputable def c2509t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c2509tl c2509tr
noncomputable def c2509S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2509t⟩
theorem c2509tl_closed : every (GhostNGram.checkLocal c2509M c2509S 1) c2509tl.values = true := by
  decide +kernel
theorem c2509tr_closed : every (GhostNGram.checkLocal c2509M c2509S 1) c2509tr.values = true := by
  decide +kernel
theorem c2509t_closed : every (GhostNGram.checkLocal c2509M c2509S 1) c2509t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c2509tl c2509tr (by decide +kernel) c2509tl_closed c2509tr_closed
noncomputable def c2509 : VerifiedNonhalting4 := ⟨c2509M,
  GhostNGram.check_neverHalts c2509M c2509S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2509t_closed)⟩
noncomputable def c2510M : Machine 4 := unpackMachine4 478575487
noncomputable def c2510tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30c4f3c00c70c00003000cc00c3c
noncomputable def c2510tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf30c303fc0c0ce3034f0d03cbc03
noncomputable def c2510t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3889) c2510tl c2510tr
noncomputable def c2510S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2510t⟩
theorem c2510tl_closed : every (GhostNGram.checkLocal c2510M c2510S 1) c2510tl.values = true := by
  decide +kernel
theorem c2510tr_closed : every (GhostNGram.checkLocal c2510M c2510S 1) c2510tr.values = true := by
  decide +kernel
theorem c2510t_closed : every (GhostNGram.checkLocal c2510M c2510S 1) c2510t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3889) c2510tl c2510tr (by decide +kernel) c2510tl_closed c2510tr_closed
noncomputable def c2510 : VerifiedNonhalting4 := ⟨c2510M,
  GhostNGram.check_neverHalts c2510M c2510S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2510t_closed)⟩
noncomputable def c2511M : Machine 4 := unpackMachine4 500975487
noncomputable def c2511tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30c4c3c3cf0031c3003c00003000cc033c0
noncomputable def c2511tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fc3f00ff03f30c0f23cc4c0d3c340fe
noncomputable def c2511t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c2511tl c2511tr
noncomputable def c2511S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2511t⟩
theorem c2511tl_closed : every (GhostNGram.checkLocal c2511M c2511S 1) c2511tl.values = true := by
  decide +kernel
theorem c2511tr_closed : every (GhostNGram.checkLocal c2511M c2511S 1) c2511tr.values = true := by
  decide +kernel
theorem c2511t_closed : every (GhostNGram.checkLocal c2511M c2511S 1) c2511t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c2511tl c2511tr (by decide +kernel) c2511tl_closed c2511tr_closed
noncomputable def c2511 : VerifiedNonhalting4 := ⟨c2511M,
  GhostNGram.check_neverHalts c2511M c2511S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2511t_closed)⟩
noncomputable def c2512M : Machine 4 := unpackMachine4 510575487
noncomputable def c2512tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc4f3c00c4c31c3033c00003000cc00c3c
noncomputable def c2512tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fc3fc0fcc30f0c0fe3034f0d03cbc03
noncomputable def c2512t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3889) c2512tl c2512tr
noncomputable def c2512S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2512t⟩
theorem c2512tl_closed : every (GhostNGram.checkLocal c2512M c2512S 1) c2512tl.values = true := by
  decide +kernel
theorem c2512tr_closed : every (GhostNGram.checkLocal c2512M c2512S 1) c2512tr.values = true := by
  decide +kernel
theorem c2512t_closed : every (GhostNGram.checkLocal c2512M c2512S 1) c2512t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3889) c2512tl c2512tr (by decide +kernel) c2512tl_closed c2512tr_closed
noncomputable def c2512 : VerifiedNonhalting4 := ⟨c2512M,
  GhostNGram.check_neverHalts c2512M c2512S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2512t_closed)⟩
noncomputable def c2513M : Machine 4 := unpackMachine4 468999487
noncomputable def c2513tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3034c313cc4f3c000030030f0031
noncomputable def c2513tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf30ff03c30fc0303c80cec00f303
noncomputable def c2513t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3853) c2513tl c2513tr
noncomputable def c2513S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2513t⟩
theorem c2513tl_closed : every (GhostNGram.checkLocal c2513M c2513S 1) c2513tl.values = true := by
  decide +kernel
theorem c2513tr_closed : every (GhostNGram.checkLocal c2513M c2513S 1) c2513tr.values = true := by
  decide +kernel
theorem c2513t_closed : every (GhostNGram.checkLocal c2513M c2513S 1) c2513t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3853) c2513tl c2513tr (by decide +kernel) c2513tl_closed c2513tr_closed
noncomputable def c2513 : VerifiedNonhalting4 := ⟨c2513M,
  GhostNGram.check_neverHalts c2513M c2513S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2513t_closed)⟩
noncomputable def c2514M : Machine 4 := unpackMachine4 472199487
noncomputable def c2514tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30343313cc40310000c3c3cf0c31
noncomputable def c2514tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf30ff03c30fc0303c80cec00f303
noncomputable def c2514t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3853) c2514tl c2514tr
noncomputable def c2514S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2514t⟩
theorem c2514tl_closed : every (GhostNGram.checkLocal c2514M c2514S 1) c2514tl.values = true := by
  decide +kernel
theorem c2514tr_closed : every (GhostNGram.checkLocal c2514M c2514S 1) c2514tr.values = true := by
  decide +kernel
theorem c2514t_closed : every (GhostNGram.checkLocal c2514M c2514S 1) c2514t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3853) c2514tl c2514tr (by decide +kernel) c2514tl_closed c2514tr_closed
noncomputable def c2514 : VerifiedNonhalting4 := ⟨c2514M,
  GhostNGram.check_neverHalts c2514M c2514S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2514t_closed)⟩
noncomputable def c2515M : Machine 4 := unpackMachine4 475399487
noncomputable def c2515tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc343313cc4c0d3cf00310000cc030f0c31
noncomputable def c2515tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf30ff03030f0c3c00fc030cc80f2033b303
noncomputable def c2515t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3853) c2515tl c2515tr
noncomputable def c2515S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2515t⟩
theorem c2515tl_closed : every (GhostNGram.checkLocal c2515M c2515S 1) c2515tl.values = true := by
  decide +kernel
theorem c2515tr_closed : every (GhostNGram.checkLocal c2515M c2515S 1) c2515tr.values = true := by
  decide +kernel
theorem c2515t_closed : every (GhostNGram.checkLocal c2515M c2515S 1) c2515t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3853) c2515tl c2515tr (by decide +kernel) c2515tl_closed c2515tr_closed
noncomputable def c2515 : VerifiedNonhalting4 := ⟨c2515M,
  GhostNGram.check_neverHalts c2515M c2515S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2515t_closed)⟩
noncomputable def c2516M : Machine 4 := unpackMachine4 478599487
noncomputable def c2516tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c34f3130340310000c3c3cf0c31
noncomputable def c2516tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf30ff03c30c303033b003f00f303
noncomputable def c2516t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c2516tl c2516tr
noncomputable def c2516S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2516t⟩
theorem c2516tl_closed : every (GhostNGram.checkLocal c2516M c2516S 1) c2516tl.values = true := by
  decide +kernel
theorem c2516tr_closed : every (GhostNGram.checkLocal c2516M c2516S 1) c2516tr.values = true := by
  decide +kernel
theorem c2516t_closed : every (GhostNGram.checkLocal c2516M c2516S 1) c2516t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c2516tl c2516tr (by decide +kernel) c2516tl_closed c2516tr_closed
noncomputable def c2516 : VerifiedNonhalting4 := ⟨c2516M,
  GhostNGram.check_neverHalts c2516M c2516S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2516t_closed)⟩
noncomputable def c2517M : Machine 4 := unpackMachine4 500999487
noncomputable def c2517tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c343313cc4c0d3cf003100003c030f0c31
noncomputable def c2517tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fc3c30fcc3cf0f30303fb003f00ff03
noncomputable def c2517t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c2517tl c2517tr
noncomputable def c2517S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2517t⟩
theorem c2517tl_closed : every (GhostNGram.checkLocal c2517M c2517S 1) c2517tl.values = true := by
  decide +kernel
theorem c2517tr_closed : every (GhostNGram.checkLocal c2517M c2517S 1) c2517tr.values = true := by
  decide +kernel
theorem c2517t_closed : every (GhostNGram.checkLocal c2517M c2517S 1) c2517t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c2517tl c2517tr (by decide +kernel) c2517tl_closed c2517tr_closed
noncomputable def c2517 : VerifiedNonhalting4 := ⟨c2517M,
  GhostNGram.check_neverHalts c2517M c2517S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2517t_closed)⟩
noncomputable def c2518M : Machine 4 := unpackMachine4 510599487
noncomputable def c2518tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c8f313034f0d00c4c310000c3c3cf0331
noncomputable def c2518tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fc3f30c3c3cf0ff03c00fc03cc0f0c3
noncomputable def c2518t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c2518tl c2518tr
noncomputable def c2518S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2518t⟩
theorem c2518tl_closed : every (GhostNGram.checkLocal c2518M c2518S 1) c2518tl.values = true := by
  decide +kernel
theorem c2518tr_closed : every (GhostNGram.checkLocal c2518M c2518S 1) c2518tr.values = true := by
  decide +kernel
theorem c2518t_closed : every (GhostNGram.checkLocal c2518M c2518S 1) c2518t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c2518tl c2518tr (by decide +kernel) c2518tl_closed c2518tr_closed
noncomputable def c2518 : VerifiedNonhalting4 := ⟨c2518M,
  GhostNGram.check_neverHalts c2518M c2518S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2518t_closed)⟩
noncomputable def c2519M : Machine 4 := unpackMachine4 449815487
noncomputable def c2519t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0330340f2300c031000003c30f000d
noncomputable def c2519S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c2519t⟩
theorem c2519t_closed : every (GhostNGram.checkLocal c2519M c2519S 1) c2519t.values = true := by
  decide +kernel
noncomputable def c2519 : VerifiedNonhalting4 := ⟨c2519M,
  GhostNGram.check_neverHalts c2519M c2519S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2519t_closed)⟩
noncomputable def c2520M : Machine 4 := unpackMachine4 449823487
noncomputable def c2520t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3c0330340f200c400030f000d
noncomputable def c2520S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c2520t⟩
theorem c2520t_closed : every (GhostNGram.checkLocal c2520M c2520S 1) c2520t.values = true := by
  decide +kernel
noncomputable def c2520 : VerifiedNonhalting4 := ⟨c2520M,
  GhostNGram.check_neverHalts c2520M c2520S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2520t_closed)⟩
noncomputable def c2521M : Machine 4 := unpackMachine4 462631487
noncomputable def c2521t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf00c00e000cc0d0000c3c00c40f2
noncomputable def c2521S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c2521t⟩
theorem c2521t_closed : every (GhostNGram.checkLocal c2521M c2521S 1) c2521t.values = true := by
  decide +kernel
noncomputable def c2521 : VerifiedNonhalting4 := ⟨c2521M,
  GhostNGram.check_neverHalts c2521M c2521S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2521t_closed)⟩
noncomputable def c2522M : Machine 4 := unpackMachine4 469031487
noncomputable def c2522t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3c0303c800e00c400030f0c0d
noncomputable def c2522S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c2522t⟩
theorem c2522t_closed : every (GhostNGram.checkLocal c2522M c2522S 1) c2522t.values = true := by
  decide +kernel
noncomputable def c2522 : VerifiedNonhalting4 := ⟨c2522M,
  GhostNGram.check_neverHalts c2522M c2522S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2522t_closed)⟩
noncomputable def c2523M : Machine 4 := unpackMachine4 472231487
noncomputable def c2523t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3c0303c800e00c400030f0c0d
noncomputable def c2523S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c2523t⟩
theorem c2523t_closed : every (GhostNGram.checkLocal c2523M c2523S 1) c2523t.values = true := by
  decide +kernel
noncomputable def c2523 : VerifiedNonhalting4 := ⟨c2523M,
  GhostNGram.check_neverHalts c2523M c2523S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2523t_closed)⟩
noncomputable def c2524M : Machine 4 := unpackMachine4 478631487
noncomputable def c2524t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf00c00e000cc0d0000c3c00c40f2
noncomputable def c2524S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c2524t⟩
theorem c2524t_closed : every (GhostNGram.checkLocal c2524M c2524S 1) c2524t.values = true := by
  decide +kernel
noncomputable def c2524 : VerifiedNonhalting4 := ⟨c2524M,
  GhostNGram.check_neverHalts c2524M c2524S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2524t_closed)⟩
noncomputable def c2525M : Machine 4 := unpackMachine4 501031487
noncomputable def c2525t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f03f30c03e3c340f2f00c0310cc4c3c00000c03cf0c0d
noncomputable def c2525S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2525t⟩
theorem c2525t_closed : every (GhostNGram.checkLocal c2525M c2525S 1) c2525t.values = true := by
  decide +kernel
noncomputable def c2525 : VerifiedNonhalting4 := ⟨c2525M,
  GhostNGram.check_neverHalts c2525M c2525S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2525t_closed)⟩
noncomputable def c2526M : Machine 4 := unpackMachine4 507431487
noncomputable def c2526t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3c0303c803e00c400030f0c0d
noncomputable def c2526S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c2526t⟩
theorem c2526t_closed : every (GhostNGram.checkLocal c2526M c2526S 1) c2526t.values = true := by
  decide +kernel
noncomputable def c2526 : VerifiedNonhalting4 := ⟨c2526M,
  GhostNGram.check_neverHalts c2526M c2526S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2526t_closed)⟩
noncomputable def c2527M : Machine 4 := unpackMachine4 510631487
noncomputable def c2527t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3f30fc0303c803efc0c3313034f3c0000c3c00c4f0d
noncomputable def c2527S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2527t⟩
theorem c2527t_closed : every (GhostNGram.checkLocal c2527M c2527S 1) c2527t.values = true := by
  decide +kernel
noncomputable def c2527 : VerifiedNonhalting4 := ⟨c2527M,
  GhostNGram.check_neverHalts c2527M c2527S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2527t_closed)⟩
noncomputable def c2528M : Machine 4 := unpackMachine4 1729839487
noncomputable def c2528t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xf03cbc0300c400030f0c0d
noncomputable def c2528S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c2528t⟩
theorem c2528t_closed : every (GhostNGram.checkLocal c2528M c2528S 1) c2528t.values = true := by
  decide +kernel
noncomputable def c2528 : VerifiedNonhalting4 := ⟨c2528M,
  GhostNGram.check_neverHalts c2528M c2528S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2528t_closed)⟩
noncomputable def c2529M : Machine 4 := unpackMachine4 3009839487
noncomputable def c2529t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xf03cbc0300c400030f0c0d
noncomputable def c2529S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c2529t⟩
theorem c2529t_closed : every (GhostNGram.checkLocal c2529M c2529S 1) c2529t.values = true := by
  decide +kernel
noncomputable def c2529 : VerifiedNonhalting4 := ⟨c2529M,
  GhostNGram.check_neverHalts c2529M c2529S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2529t_closed)⟩
noncomputable def c2530M : Machine 4 := unpackMachine4 4289839487
noncomputable def c2530t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c03003c03203c800300c400d0000c0030f0c0d
noncomputable def c2530S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c2530t⟩
theorem c2530t_closed : every (GhostNGram.checkLocal c2530M c2530S 1) c2530t.values = true := by
  decide +kernel
noncomputable def c2530 : VerifiedNonhalting4 := ⟨c2530M,
  GhostNGram.check_neverHalts c2530M c2530S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2530t_closed)⟩
noncomputable def c2531M : Machine 4 := unpackMachine4 5569839487
noncomputable def c2531t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c003f00cc0d0000c3c00c40f2
noncomputable def c2531S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c2531t⟩
theorem c2531t_closed : every (GhostNGram.checkLocal c2531M c2531S 1) c2531t.values = true := by
  decide +kernel
noncomputable def c2531 : VerifiedNonhalting4 := ⟨c2531M,
  GhostNGram.check_neverHalts c2531M c2531S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2531t_closed)⟩
noncomputable def c2532M : Machine 4 := unpackMachine4 8129839487
noncomputable def c2532t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xf03cbc0300c400030f0c0d
noncomputable def c2532S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c2532t⟩
theorem c2532t_closed : every (GhostNGram.checkLocal c2532M c2532S 1) c2532t.values = true := by
  decide +kernel
noncomputable def c2532 : VerifiedNonhalting4 := ⟨c2532M,
  GhostNGram.check_neverHalts c2532M c2532S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2532t_closed)⟩
noncomputable def c2533M : Machine 4 := unpackMachine4 9409839487
noncomputable def c2533t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xf03cbc0300c400030f0c0d
noncomputable def c2533S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c2533t⟩
theorem c2533t_closed : every (GhostNGram.checkLocal c2533M c2533S 1) c2533t.values = true := by
  decide +kernel
noncomputable def c2533 : VerifiedNonhalting4 := ⟨c2533M,
  GhostNGram.check_neverHalts c2533M c2533S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2533t_closed)⟩
noncomputable def c2534M : Machine 4 := unpackMachine4 10689839487
noncomputable def c2534t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c03003c03203c800300c400d0000c0030f0c0d
noncomputable def c2534S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c2534t⟩
theorem c2534t_closed : every (GhostNGram.checkLocal c2534M c2534S 1) c2534t.values = true := by
  decide +kernel
noncomputable def c2534 : VerifiedNonhalting4 := ⟨c2534M,
  GhostNGram.check_neverHalts c2534M c2534S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2534t_closed)⟩
noncomputable def c2535M : Machine 4 := unpackMachine4 11969839487
noncomputable def c2535t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c003f00cc0d0000c3c00c40f2
noncomputable def c2535S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c2535t⟩
theorem c2535t_closed : every (GhostNGram.checkLocal c2535M c2535S 1) c2535t.values = true := by
  decide +kernel
noncomputable def c2535 : VerifiedNonhalting4 := ⟨c2535M,
  GhostNGram.check_neverHalts c2535M c2535S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2535t_closed)⟩
noncomputable def c2536M : Machine 4 := unpackMachine4 14529839487
noncomputable def c2536t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc0f2000fc0300c400d0000c0030f0c0d
noncomputable def c2536S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c2536t⟩
theorem c2536t_closed : every (GhostNGram.checkLocal c2536M c2536S 1) c2536t.values = true := by
  decide +kernel
noncomputable def c2536 : VerifiedNonhalting4 := ⟨c2536M,
  GhostNGram.check_neverHalts c2536M c2536S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2536t_closed)⟩
noncomputable def c2537M : Machine 4 := unpackMachine4 17089839487
noncomputable def c2537t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f30c80f2f00c0310003c0030f0c0d
noncomputable def c2537S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c2537t⟩
theorem c2537t_closed : every (GhostNGram.checkLocal c2537M c2537S 1) c2537t.values = true := by
  decide +kernel
noncomputable def c2537 : VerifiedNonhalting4 := ⟨c2537M,
  GhostNGram.check_neverHalts c2537M c2537S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2537t_closed)⟩
noncomputable def c2538M : Machine 4 := unpackMachine4 18369839487
noncomputable def c2538t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc003300fc030034c0d0000c3c00c40f2
noncomputable def c2538S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c2538t⟩
theorem c2538t_closed : every (GhostNGram.checkLocal c2538M c2538S 1) c2538t.values = true := by
  decide +kernel
noncomputable def c2538 : VerifiedNonhalting4 := ⟨c2538M,
  GhostNGram.check_neverHalts c2538M c2538S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2538t_closed)⟩
noncomputable def c2539M : Machine 4 := unpackMachine4 20929839487
noncomputable def c2539t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cc300ffc033c340f2fc0c0310cc4c3c00000c03cf0c0d
noncomputable def c2539S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2539t⟩
theorem c2539t_closed : every (GhostNGram.checkLocal c2539M c2539S 1) c2539t.values = true := by
  decide +kernel
noncomputable def c2539 : VerifiedNonhalting4 := ⟨c2539M,
  GhostNGram.check_neverHalts c2539M c2539S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2539t_closed)⟩
noncomputable def c2540M : Machine 4 := unpackMachine4 22209839487
noncomputable def c2540tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccd03c4c0d3c34cfc0000c3c3cf0031
noncomputable def c2540tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcffc3f0cffcc30fcbc03fc0c03f
noncomputable def c2540t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c2540tl c2540tr
noncomputable def c2540S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2540t⟩
theorem c2540tl_closed : every (GhostNGram.checkLocal c2540M c2540S 1) c2540tl.values = true := by
  decide +kernel
theorem c2540tr_closed : every (GhostNGram.checkLocal c2540M c2540S 1) c2540tr.values = true := by
  decide +kernel
theorem c2540t_closed : every (GhostNGram.checkLocal c2540M c2540S 1) c2540t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c2540tl c2540tr (by decide +kernel) c2540tl_closed c2540tr_closed
noncomputable def c2540 : VerifiedNonhalting4 := ⟨c2540M,
  GhostNGram.check_neverHalts c2540M c2540S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2540t_closed)⟩
noncomputable def c2541M : Machine 4 := unpackMachine4 23489839487
noncomputable def c2541t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3f03cbc0300c400030f0c0d
noncomputable def c2541S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c2541t⟩
theorem c2541t_closed : every (GhostNGram.checkLocal c2541M c2541S 1) c2541t.values = true := by
  decide +kernel
noncomputable def c2541 : VerifiedNonhalting4 := ⟨c2541M,
  GhostNGram.check_neverHalts c2541M c2541S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2541t_closed)⟩
noncomputable def c2542M : Machine 4 := unpackMachine4 24769839487
noncomputable def c2542t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cc300fff0303cbc03030c3313034f3c0000c3c00c4f0d
noncomputable def c2542S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2542t⟩
theorem c2542t_closed : every (GhostNGram.checkLocal c2542M c2542S 1) c2542t.values = true := by
  decide +kernel
noncomputable def c2542 : VerifiedNonhalting4 := ⟨c2542M,
  GhostNGram.check_neverHalts c2542M c2542S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2542t_closed)⟩
noncomputable def c2543M : Machine 4 := unpackMachine4 469063487
noncomputable def c2543tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fc7ff1fcc4cf1f3c4f3c00c4c3c00003000cf3c31
noncomputable def c2543tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f0ffc3fc0ccc3f30c3ce3f380f20cf4f3d333bc03
noncomputable def c2543t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c2543tl c2543tr
noncomputable def c2543S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2543t⟩
theorem c2543tl_closed : every (GhostNGram.checkLocal c2543M c2543S 1) c2543tl.values = true := by
  decide +kernel
theorem c2543tr_closed : every (GhostNGram.checkLocal c2543M c2543S 1) c2543tr.values = true := by
  decide +kernel
theorem c2543t_closed : every (GhostNGram.checkLocal c2543M c2543S 1) c2543t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c2543tl c2543tr (by decide +kernel) c2543tl_closed c2543tr_closed
noncomputable def c2543 : VerifiedNonhalting4 := ⟨c2543M,
  GhostNGram.check_neverHalts c2543M c2543S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2543t_closed)⟩
noncomputable def c2544M : Machine 4 := unpackMachine4 472263487
noncomputable def c2544tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff1ffc7f3133c7cf100c7c310000c3c3cf0331
noncomputable def c2544tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff0fc03fc0fcc333383ce0cf4f3d03c8fce
noncomputable def c2544t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c2544tl c2544tr
noncomputable def c2544S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2544t⟩
theorem c2544tl_closed : every (GhostNGram.checkLocal c2544M c2544S 1) c2544tl.values = true := by
  decide +kernel
theorem c2544tr_closed : every (GhostNGram.checkLocal c2544M c2544S 1) c2544tr.values = true := by
  decide +kernel
theorem c2544t_closed : every (GhostNGram.checkLocal c2544M c2544S 1) c2544t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c2544tl c2544tr (by decide +kernel) c2544tl_closed c2544tr_closed
noncomputable def c2544 : VerifiedNonhalting4 := ⟨c2544M,
  GhostNGram.check_neverHalts c2544M c2544S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2544t_closed)⟩
noncomputable def c2545M : Machine 4 := unpackMachine4 504263487
noncomputable def c2545t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c0333fbcfefff43fd3ff40f233f4c3df0f40310000c3cf0c7cfd
noncomputable def c2545S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2545t⟩
theorem c2545t_closed : every (GhostNGram.checkLocal c2545M c2545S 1) c2545t.values = true := by
  decide +kernel
noncomputable def c2545 : VerifiedNonhalting4 := ⟨c2545M,
  GhostNGram.check_neverHalts c2545M c2545S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2545t_closed)⟩
noncomputable def c2546M : Machine 4 := unpackMachine4 3009895487
noncomputable def c2546t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf03fc03303ccf2f0f40f2f3cb031f3f003103f000030f3c3c33f0c3d
noncomputable def c2546S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2546t⟩
theorem c2546t_closed : every (GhostNGram.checkLocal c2546M c2546S 1) c2546t.values = true := by
  decide +kernel
noncomputable def c2546 : VerifiedNonhalting4 := ⟨c2546M,
  GhostNGram.check_neverHalts c2546M c2546S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2546t_closed)⟩
noncomputable def c2547M : Machine 4 := unpackMachine4 4289895487
noncomputable def c2547tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3303c0f3033cc00c0f330c00000330000c3000cc0
noncomputable def c2547tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x300f4003100cc40cfccccf000fc303f0ccfc
noncomputable def c2547tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13116) c2547tll c2547tlr
noncomputable def c2547trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x303c8c032003c8333dcc0f4033d30cf7333d
noncomputable def c2547trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xccc3f300f0cc3cfcc3333c8f0033c30c300f
noncomputable def c2547tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3314) c2547trl c2547trr
noncomputable def c2547t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12349) c2547tl c2547tr
noncomputable def c2547S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c2547t⟩
theorem c2547tll_closed : every (GhostNGram.checkLocal c2547M c2547S 2) c2547tll.values = true := by
  decide +kernel
theorem c2547tlr_closed : every (GhostNGram.checkLocal c2547M c2547S 2) c2547tlr.values = true := by
  decide +kernel
theorem c2547tl_closed : every (GhostNGram.checkLocal c2547M c2547S 2) c2547tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13116) c2547tll c2547tlr (by decide +kernel) c2547tll_closed c2547tlr_closed
theorem c2547trl_closed : every (GhostNGram.checkLocal c2547M c2547S 2) c2547trl.values = true := by
  decide +kernel
theorem c2547trr_closed : every (GhostNGram.checkLocal c2547M c2547S 2) c2547trr.values = true := by
  decide +kernel
theorem c2547tr_closed : every (GhostNGram.checkLocal c2547M c2547S 2) c2547tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3314) c2547trl c2547trr (by decide +kernel) c2547trl_closed c2547trr_closed
theorem c2547t_closed : every (GhostNGram.checkLocal c2547M c2547S 2) c2547t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12349) c2547tl c2547tr (by decide +kernel) c2547tl_closed c2547tr_closed
noncomputable def c2547 : VerifiedNonhalting4 := ⟨c2547M,
  GhostNGram.check_neverHalts c2547M c2547S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2547t_closed)⟩
noncomputable def c2548M : Machine 4 := unpackMachine4 8129895487
noncomputable def c2548tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3d03f00310cc4c3c00000c000f0f3c
noncomputable def c2548tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf0ffc0fcc3303fc033cf40f2300cf03
noncomputable def c2548t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c2548tl c2548tr
noncomputable def c2548S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2548t⟩
theorem c2548tl_closed : every (GhostNGram.checkLocal c2548M c2548S 1) c2548tl.values = true := by
  decide +kernel
theorem c2548tr_closed : every (GhostNGram.checkLocal c2548M c2548S 1) c2548tr.values = true := by
  decide +kernel
theorem c2548t_closed : every (GhostNGram.checkLocal c2548M c2548S 1) c2548t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c2548tl c2548tr (by decide +kernel) c2548tl_closed c2548tr_closed
noncomputable def c2548 : VerifiedNonhalting4 := ⟨c2548M,
  GhostNGram.check_neverHalts c2548M c2548S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2548t_closed)⟩
noncomputable def c2549M : Machine 4 := unpackMachine4 9409895487
noncomputable def c2549t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3c3fcc3303fc033cf40f2fc0c03d00c43313cf00000300c3c03f0c3d
noncomputable def c2549S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2549t⟩
theorem c2549t_closed : every (GhostNGram.checkLocal c2549M c2549S 1) c2549t.values = true := by
  decide +kernel
noncomputable def c2549 : VerifiedNonhalting4 := ⟨c2549M,
  GhostNGram.check_neverHalts c2549M c2549S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2549t_closed)⟩
noncomputable def c2550M : Machine 4 := unpackMachine4 11969895487
noncomputable def c2550t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303c003f00c00f00c4c3d0000c3c03f00f2
noncomputable def c2550S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c2550t⟩
theorem c2550t_closed : every (GhostNGram.checkLocal c2550M c2550S 1) c2550t.values = true := by
  decide +kernel
noncomputable def c2550 : VerifiedNonhalting4 := ⟨c2550M,
  GhostNGram.check_neverHalts c2550M c2550S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2550t_closed)⟩
noncomputable def c2551M : Machine 4 := unpackMachine4 14529895487
noncomputable def c2551t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3f30f40f2f00c0fc0003c0030f0031
noncomputable def c2551S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c2551t⟩
theorem c2551t_closed : every (GhostNGram.checkLocal c2551M c2551S 1) c2551t.values = true := by
  decide +kernel
noncomputable def c2551 : VerifiedNonhalting4 := ⟨c2551M,
  GhostNGram.check_neverHalts c2551M c2551S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2551t_closed)⟩
noncomputable def c2552M : Machine 4 := unpackMachine4 17089895487
noncomputable def c2552t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30ffc3f03cbc3df0cbc0300c4cfcf3f0c3c0003c0003f0c3d
noncomputable def c2552S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2552t⟩
theorem c2552t_closed : every (GhostNGram.checkLocal c2552M c2552S 1) c2552t.values = true := by
  decide +kernel
noncomputable def c2552 : VerifiedNonhalting4 := ⟨c2552M,
  GhostNGram.check_neverHalts c2552M c2552S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2552t_closed)⟩
noncomputable def c2553M : Machine 4 := unpackMachine4 18369895487
noncomputable def c2553t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fc0f2f00c0310000c3c03f0c3d
noncomputable def c2553S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c2553t⟩
theorem c2553t_closed : every (GhostNGram.checkLocal c2553M c2553S 1) c2553t.values = true := by
  decide +kernel
noncomputable def c2553 : VerifiedNonhalting4 := ⟨c2553M,
  GhostNGram.check_neverHalts c2553M c2553S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2553t_closed)⟩
noncomputable def c2554M : Machine 4 := unpackMachine4 20929895487
noncomputable def c2554t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fc0f2f00c0310000c3c03f0c3d
noncomputable def c2554S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c2554t⟩
theorem c2554t_closed : every (GhostNGram.checkLocal c2554M c2554S 1) c2554t.values = true := by
  decide +kernel
noncomputable def c2554 : VerifiedNonhalting4 := ⟨c2554M,
  GhostNGram.check_neverHalts c2554M c2554S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2554t_closed)⟩
noncomputable def c2555M : Machine 4 := unpackMachine4 22209895487
noncomputable def c2555tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30f40310cc4f3c00003c030f00fc
noncomputable def c2555tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cfffc330fff0303f40f2f00fcc3
noncomputable def c2555t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3901) c2555tl c2555tr
noncomputable def c2555S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2555t⟩
theorem c2555tl_closed : every (GhostNGram.checkLocal c2555M c2555S 1) c2555tl.values = true := by
  decide +kernel
theorem c2555tr_closed : every (GhostNGram.checkLocal c2555M c2555S 1) c2555tr.values = true := by
  decide +kernel
theorem c2555t_closed : every (GhostNGram.checkLocal c2555M c2555S 1) c2555t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3901) c2555tl c2555tr (by decide +kernel) c2555tl_closed c2555tr_closed
noncomputable def c2555 : VerifiedNonhalting4 := ⟨c2555M,
  GhostNGram.check_neverHalts c2555M c2555S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2555t_closed)⟩
noncomputable def c2556M : Machine 4 := unpackMachine4 24769895487
noncomputable def c2556tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cf433130f40fc0000c3c3cf0031
noncomputable def c2556tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcc3f3cfc3c3f00ff03f30ffc3
noncomputable def c2556t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c2556tl c2556tr
noncomputable def c2556S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2556t⟩
theorem c2556tl_closed : every (GhostNGram.checkLocal c2556M c2556S 1) c2556tl.values = true := by
  decide +kernel
theorem c2556tr_closed : every (GhostNGram.checkLocal c2556M c2556S 1) c2556tr.values = true := by
  decide +kernel
theorem c2556t_closed : every (GhostNGram.checkLocal c2556M c2556S 1) c2556t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c2556tl c2556tr (by decide +kernel) c2556tl_closed c2556tr_closed
noncomputable def c2556 : VerifiedNonhalting4 := ⟨c2556M,
  GhostNGram.check_neverHalts c2556M c2556S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2556t_closed)⟩
noncomputable def c2557M : Machine 4 := unpackMachine4 5569903487
noncomputable def c2557tlll : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 9 0x1b7c081b5c61f8dd6d71b7e375b5c61f0206d70b7c039b5c000000080001c008b1400744d2c50b7e375b5c
noncomputable def c2557tllr : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 9 0x1b923757612d200e5d84b4a3757616248dd5d8401c02112d00044d1404000844d1d000751347401e37512d
noncomputable def c2557tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 34049) c2557tlll c2557tllr
noncomputable def c2557tlrl : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 9 0x187c08236d61f8dd8db5b7e37636d2df0208db5b7c05236d6e40205d84b7c05236d61f0148db4b7e37636d
noncomputable def c2557tlrr : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 8 0x7db76375f5261d8dd7d91876375f5f6d48dd7d1cb52375f526148dd7d91852375f472dd8dd7d
noncomputable def c2557tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 118045025133) c2557tlrl c2557tlrr
noncomputable def c2557tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 105495664481) c2557tll c2557tlr
noncomputable def c2557trll : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 9 0x2461d5df921cb3977d2872dd5df4a4987577e4800021470249882375f646208dd7d7db82375f4000d14702
noncomputable def c2557trlr : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 9 0xb480218471cb21148dc72dd452377db00050ec72c00080b4988177e4a46205df927db8177e49260000e23
noncomputable def c2557trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 134986719122) c2557trll c2557trlr
noncomputable def c2557trrl : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 9 0x246208e47791876391ddf6dd8e47749882391ddf6d48e477918000814d26148e47791852391dd261d8e477
noncomputable def c2557trrr : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 8 0x6e4020623db9237588f624020623db9005188f918000820df6c002083624014623d89237588f
noncomputable def c2557trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 134990062711) c2557trrl c2557trrr
noncomputable def c2557tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 48489781319) c2557trl c2557trr
noncomputable def c2557t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 30837103997) c2557tl c2557tr
noncomputable def c2557S : GhostNGram.Certificate 4 := ⟨(unpackWindows 13 2 6 0x8237635230208dd01475121100e44d008002000), (unpackWindows 12 2 6 0x6e46246df61f2df7db9184982d21cb007000), c2557t⟩
theorem c2557tlll_closed : every (GhostNGram.checkLocal c2557M c2557S 1) c2557tlll.values = true := by
  decide +kernel
theorem c2557tllr_closed : every (GhostNGram.checkLocal c2557M c2557S 1) c2557tllr.values = true := by
  decide +kernel
theorem c2557tll_closed : every (GhostNGram.checkLocal c2557M c2557S 1) c2557tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 34049) c2557tlll c2557tllr (by decide +kernel) c2557tlll_closed c2557tllr_closed
theorem c2557tlrl_closed : every (GhostNGram.checkLocal c2557M c2557S 1) c2557tlrl.values = true := by
  decide +kernel
theorem c2557tlrr_closed : every (GhostNGram.checkLocal c2557M c2557S 1) c2557tlrr.values = true := by
  decide +kernel
theorem c2557tlr_closed : every (GhostNGram.checkLocal c2557M c2557S 1) c2557tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 118045025133) c2557tlrl c2557tlrr (by decide +kernel) c2557tlrl_closed c2557tlrr_closed
theorem c2557tl_closed : every (GhostNGram.checkLocal c2557M c2557S 1) c2557tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 105495664481) c2557tll c2557tlr (by decide +kernel) c2557tll_closed c2557tlr_closed
theorem c2557trll_closed : every (GhostNGram.checkLocal c2557M c2557S 1) c2557trll.values = true := by
  decide +kernel
theorem c2557trlr_closed : every (GhostNGram.checkLocal c2557M c2557S 1) c2557trlr.values = true := by
  decide +kernel
theorem c2557trl_closed : every (GhostNGram.checkLocal c2557M c2557S 1) c2557trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 134986719122) c2557trll c2557trlr (by decide +kernel) c2557trll_closed c2557trlr_closed
theorem c2557trrl_closed : every (GhostNGram.checkLocal c2557M c2557S 1) c2557trrl.values = true := by
  decide +kernel
theorem c2557trrr_closed : every (GhostNGram.checkLocal c2557M c2557S 1) c2557trrr.values = true := by
  decide +kernel
theorem c2557trr_closed : every (GhostNGram.checkLocal c2557M c2557S 1) c2557trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 134990062711) c2557trrl c2557trrr (by decide +kernel) c2557trrl_closed c2557trrr_closed
theorem c2557tr_closed : every (GhostNGram.checkLocal c2557M c2557S 1) c2557tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 48489781319) c2557trl c2557trr (by decide +kernel) c2557trl_closed c2557trr_closed
theorem c2557t_closed : every (GhostNGram.checkLocal c2557M c2557S 1) c2557t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 30837103997) c2557tl c2557tr (by decide +kernel) c2557tl_closed c2557tr_closed
noncomputable def c2557 : VerifiedNonhalting4 := ⟨c2557M,
  GhostNGram.check_neverHalts c2557M c2557S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2557t_closed)⟩
noncomputable def c2558M : Machine 4 := unpackMachine4 8129903487
noncomputable def c2558tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f43f130f4f3d33f0ffc0000c3c3cf0031
noncomputable def c2558tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcff03ff0ff33fcc30fcbc03fc0ffc3
noncomputable def c2558t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c2558tl c2558tr
noncomputable def c2558S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2558t⟩
theorem c2558tl_closed : every (GhostNGram.checkLocal c2558M c2558S 1) c2558tl.values = true := by
  decide +kernel
theorem c2558tr_closed : every (GhostNGram.checkLocal c2558M c2558S 1) c2558tr.values = true := by
  decide +kernel
theorem c2558t_closed : every (GhostNGram.checkLocal c2558M c2558S 1) c2558t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c2558tl c2558tr (by decide +kernel) c2558tl_closed c2558tr_closed
noncomputable def c2558 : VerifiedNonhalting4 := ⟨c2558M,
  GhostNGram.check_neverHalts c2558M c2558S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2558t_closed)⟩
noncomputable def c2559M : Machine 4 := unpackMachine4 9409903487
noncomputable def c2559tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f43f130f4f3d33f0ffc0000c3c3cf0031
noncomputable def c2559tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcff03ff0ff33fcc30fcbc03fc0ffc3
noncomputable def c2559t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c2559tl c2559tr
noncomputable def c2559S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2559t⟩
theorem c2559tl_closed : every (GhostNGram.checkLocal c2559M c2559S 1) c2559tl.values = true := by
  decide +kernel
theorem c2559tr_closed : every (GhostNGram.checkLocal c2559M c2559S 1) c2559tr.values = true := by
  decide +kernel
theorem c2559t_closed : every (GhostNGram.checkLocal c2559M c2559S 1) c2559t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c2559tl c2559tr (by decide +kernel) c2559tl_closed c2559tr_closed
noncomputable def c2559 : VerifiedNonhalting4 := ⟨c2559M,
  GhostNGram.check_neverHalts c2559M c2559S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2559t_closed)⟩
noncomputable def c2560M : Machine 4 := unpackMachine4 11969903487
noncomputable def c2560tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c83f230f4f3d03f4ffc00c4f3c0000c3c33f03f1
noncomputable def c2560tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ccfff3fc0f3c3ff0fff0c00ff00ff03f30cc0f
noncomputable def c2560t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3) c2560tl c2560tr
noncomputable def c2560S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2560t⟩
theorem c2560tl_closed : every (GhostNGram.checkLocal c2560M c2560S 1) c2560tl.values = true := by
  decide +kernel
theorem c2560tr_closed : every (GhostNGram.checkLocal c2560M c2560S 1) c2560tr.values = true := by
  decide +kernel
theorem c2560t_closed : every (GhostNGram.checkLocal c2560M c2560S 1) c2560t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3) c2560tl c2560tr (by decide +kernel) c2560tl_closed c2560tr_closed
noncomputable def c2560 : VerifiedNonhalting4 := ⟨c2560M,
  GhostNGram.check_neverHalts c2560M c2560S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2560t_closed)⟩
noncomputable def c2561M : Machine 4 := unpackMachine4 14529903487
noncomputable def c2561tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30f7c3dfff00310fc4cfcf3f0c3c0003c00f0f0ffc
noncomputable def c2561tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfffffc3f2f00fc3f3ff7ffd33f7cfd0ff40f2
noncomputable def c2561t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c2561tl c2561tr
noncomputable def c2561S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2561t⟩
theorem c2561tl_closed : every (GhostNGram.checkLocal c2561M c2561S 1) c2561tl.values = true := by
  decide +kernel
theorem c2561tr_closed : every (GhostNGram.checkLocal c2561M c2561S 1) c2561tr.values = true := by
  decide +kernel
theorem c2561t_closed : every (GhostNGram.checkLocal c2561M c2561S 1) c2561t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c2561tl c2561tr (by decide +kernel) c2561tl_closed c2561tr_closed
noncomputable def c2561 : VerifiedNonhalting4 := ⟨c2561M,
  GhostNGram.check_neverHalts c2561M c2561S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2561t_closed)⟩
noncomputable def c2562M : Machine 4 := unpackMachine4 15809903487
noncomputable def c2562tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c3f7f0fd0c0f7f03d003f4003100fc433fc00000303c0fff00ff1
noncomputable def c2562tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3cffcffff03fc8f0033c3fcfffdffff40ffd3cff7f3fd0fff400f2
noncomputable def c2562t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13309) c2562tl c2562tr
noncomputable def c2562S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c2562t⟩
theorem c2562tl_closed : every (GhostNGram.checkLocal c2562M c2562S 2) c2562tl.values = true := by
  decide +kernel
theorem c2562tr_closed : every (GhostNGram.checkLocal c2562M c2562S 2) c2562tr.values = true := by
  decide +kernel
theorem c2562t_closed : every (GhostNGram.checkLocal c2562M c2562S 2) c2562t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13309) c2562tl c2562tr (by decide +kernel) c2562tl_closed c2562tr_closed
noncomputable def c2562 : VerifiedNonhalting4 := ⟨c2562M,
  GhostNGram.check_neverHalts c2562M c2562S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2562t_closed)⟩
noncomputable def c2563M : Machine 4 := unpackMachine4 18369903487
noncomputable def c2563tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f4c3df0f40fd3ff00310000c3c33f03f1
noncomputable def c2563tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff00fc3ff3fc0f20ff4ffdfff43f2
noncomputable def c2563t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c2563tl c2563tr
noncomputable def c2563S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2563t⟩
theorem c2563tl_closed : every (GhostNGram.checkLocal c2563M c2563S 1) c2563tl.values = true := by
  decide +kernel
theorem c2563tr_closed : every (GhostNGram.checkLocal c2563M c2563S 1) c2563tr.values = true := by
  decide +kernel
theorem c2563t_closed : every (GhostNGram.checkLocal c2563M c2563S 1) c2563t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c2563tl c2563tr (by decide +kernel) c2563tl_closed c2563tr_closed
noncomputable def c2563 : VerifiedNonhalting4 := ⟨c2563M,
  GhostNGram.check_neverHalts c2563M c2563S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2563t_closed)⟩
noncomputable def c2564M : Machine 4 := unpackMachine4 20929903487
noncomputable def c2564t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3ffffff00c0f20fcbc3f30f40310fc4cfc0000c3c3ff00fd
noncomputable def c2564S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2564t⟩
theorem c2564t_closed : every (GhostNGram.checkLocal c2564M c2564S 1) c2564t.values = true := by
  decide +kernel
noncomputable def c2564 : VerifiedNonhalting4 := ⟨c2564M,
  GhostNGram.check_neverHalts c2564M c2564S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2564t_closed)⟩
noncomputable def c2565M : Machine 4 := unpackMachine4 22209903487
noncomputable def c2565tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f43f130f4ffc0000c3c33f0031
noncomputable def c2565tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffffc3ff3fc3f20ff4ffd03cbc03
noncomputable def c2565t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c2565tl c2565tr
noncomputable def c2565S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2565t⟩
theorem c2565tl_closed : every (GhostNGram.checkLocal c2565M c2565S 1) c2565tl.values = true := by
  decide +kernel
theorem c2565tr_closed : every (GhostNGram.checkLocal c2565M c2565S 1) c2565tr.values = true := by
  decide +kernel
theorem c2565t_closed : every (GhostNGram.checkLocal c2565M c2565S 1) c2565t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c2565tl c2565tr (by decide +kernel) c2565tl_closed c2565tr_closed
noncomputable def c2565 : VerifiedNonhalting4 := ⟨c2565M,
  GhostNGram.check_neverHalts c2565M c2565S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2565t_closed)⟩
noncomputable def c2566M : Machine 4 := unpackMachine4 24769903487
noncomputable def c2566tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f40f20fc4c3d3cf4ffc00c4f3c0000c3c33f0331
noncomputable def c2566tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ffffff33ffcff0ffffc3f0ffcc3f00ff030f0ff3f
noncomputable def c2566t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c2566tl c2566tr
noncomputable def c2566S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2566t⟩
theorem c2566tl_closed : every (GhostNGram.checkLocal c2566M c2566S 1) c2566tl.values = true := by
  decide +kernel
theorem c2566tr_closed : every (GhostNGram.checkLocal c2566M c2566S 1) c2566tr.values = true := by
  decide +kernel
theorem c2566t_closed : every (GhostNGram.checkLocal c2566M c2566S 1) c2566t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c2566tl c2566tr (by decide +kernel) c2566tl_closed c2566tr_closed
noncomputable def c2566 : VerifiedNonhalting4 := ⟨c2566M,
  GhostNGram.check_neverHalts c2566M c2566S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2566t_closed)⟩
noncomputable def c2567M : Machine 4 := unpackMachine4 469111487
noncomputable def c2567t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfc0fcc303c80cef00c03130f4c3c00003003cf0f3d
noncomputable def c2567S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2567t⟩
theorem c2567t_closed : every (GhostNGram.checkLocal c2567M c2567S 1) c2567t.values = true := by
  decide +kernel
noncomputable def c2567 : VerifiedNonhalting4 := ⟨c2567M,
  GhostNGram.check_neverHalts c2567M c2567S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2567t_closed)⟩
noncomputable def c2568M : Machine 4 := unpackMachine4 472311487
noncomputable def c2568t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfc0fcc303c80cef00c33130f4f3c0000c3c00c4f3d
noncomputable def c2568S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2568t⟩
theorem c2568t_closed : every (GhostNGram.checkLocal c2568M c2568S 1) c2568t.values = true := by
  decide +kernel
noncomputable def c2568 : VerifiedNonhalting4 := ⟨c2568M,
  GhostNGram.check_neverHalts c2568M c2568S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2568t_closed)⟩
noncomputable def c2569M : Machine 4 := unpackMachine4 475511487
noncomputable def c2569t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfc0fcc3033833203cbc030cf403130f4c3c0000cc03cf0f3d
noncomputable def c2569S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2569t⟩
theorem c2569t_closed : every (GhostNGram.checkLocal c2569M c2569S 1) c2569t.values = true := by
  decide +kernel
noncomputable def c2569 : VerifiedNonhalting4 := ⟨c2569M,
  GhostNGram.check_neverHalts c2569M c2569S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2569t_closed)⟩
noncomputable def c2570M : Machine 4 := unpackMachine4 478711487
noncomputable def c2570t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfc0fcc3033bc030c0cc3d3cf4f3c0000c3c00c40f2
noncomputable def c2570S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2570t⟩
theorem c2570t_closed : every (GhostNGram.checkLocal c2570M c2570S 1) c2570t.values = true := by
  decide +kernel
noncomputable def c2570 : VerifiedNonhalting4 := ⟨c2570M,
  GhostNGram.check_neverHalts c2570M c2570S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2570t_closed)⟩
noncomputable def c2571M : Machine 4 := unpackMachine4 501111487
noncomputable def c2571t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf30ffc3f00c0f203fbf0330f40310cc4c3c00003c03cf0f3d
noncomputable def c2571S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2571t⟩
theorem c2571t_closed : every (GhostNGram.checkLocal c2571M c2571S 1) c2571t.values = true := by
  decide +kernel
noncomputable def c2571 : VerifiedNonhalting4 := ⟨c2571M,
  GhostNGram.check_neverHalts c2571M c2571S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2571t_closed)⟩
noncomputable def c2572M : Machine 4 := unpackMachine4 510711487
noncomputable def c2572t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0ffc3fc0c0fef00fcc33cf433130f4f3c0000c3c00c40f2
noncomputable def c2572S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2572t⟩
theorem c2572t_closed : every (GhostNGram.checkLocal c2572M c2572S 1) c2572t.values = true := by
  decide +kernel
noncomputable def c2572 : VerifiedNonhalting4 := ⟨c2572M,
  GhostNGram.check_neverHalts c2572M c2572S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2572t_closed)⟩
noncomputable def c2573M : Machine 4 := unpackMachine4 1729919487
noncomputable def c2573tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf433100f4c3d0cf0f3c000003c30f0031
noncomputable def c2573tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf030ccc3f30cf0303c8c03f00ff03
noncomputable def c2573t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3901) c2573tl c2573tr
noncomputable def c2573S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2573t⟩
theorem c2573tl_closed : every (GhostNGram.checkLocal c2573M c2573S 1) c2573tl.values = true := by
  decide +kernel
theorem c2573tr_closed : every (GhostNGram.checkLocal c2573M c2573S 1) c2573tr.values = true := by
  decide +kernel
theorem c2573t_closed : every (GhostNGram.checkLocal c2573M c2573S 1) c2573t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3901) c2573tl c2573tr (by decide +kernel) c2573tl_closed c2573tr_closed
noncomputable def c2573 : VerifiedNonhalting4 := ⟨c2573M,
  GhostNGram.check_neverHalts c2573M c2573S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2573t_closed)⟩
noncomputable def c2574M : Machine 4 := unpackMachine4 3009919487
noncomputable def c2574t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcf030fcc3f00cf3d03cbf0330f433100f4f3c0000c3c00c433d
noncomputable def c2574S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2574t⟩
theorem c2574t_closed : every (GhostNGram.checkLocal c2574M c2574S 1) c2574t.values = true := by
  decide +kernel
noncomputable def c2574 : VerifiedNonhalting4 := ⟨c2574M,
  GhostNGram.check_neverHalts c2574M c2574S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2574t_closed)⟩
noncomputable def c2575M : Machine 4 := unpackMachine4 5569919487
noncomputable def c2575t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf000fc03003cc3d0000c3c00c40f2
noncomputable def c2575S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c2575t⟩
theorem c2575t_closed : every (GhostNGram.checkLocal c2575M c2575S 1) c2575t.values = true := by
  decide +kernel
noncomputable def c2575 : VerifiedNonhalting4 := ⟨c2575M,
  GhostNGram.check_neverHalts c2575M c2575S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2575t_closed)⟩
noncomputable def c2576M : Machine 4 := unpackMachine4 8129919487
noncomputable def c2576t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf30c0cf03cbc03fc0c03130f4c3c00003003cf0f3d
noncomputable def c2576S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2576t⟩
theorem c2576t_closed : every (GhostNGram.checkLocal c2576M c2576S 1) c2576t.values = true := by
  decide +kernel
noncomputable def c2576 : VerifiedNonhalting4 := ⟨c2576M,
  GhostNGram.check_neverHalts c2576M c2576S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2576t_closed)⟩
noncomputable def c2577M : Machine 4 := unpackMachine4 9409919487
noncomputable def c2577t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf30c0cf03cbc03fc0c33130f4f3c0000c3c00c4f3d
noncomputable def c2577S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2577t⟩
theorem c2577t_closed : every (GhostNGram.checkLocal c2577M c2577S 1) c2577t.values = true := by
  decide +kernel
noncomputable def c2577 : VerifiedNonhalting4 := ⟨c2577M,
  GhostNGram.check_neverHalts c2577M c2577S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2577t_closed)⟩
noncomputable def c2578M : Machine 4 := unpackMachine4 10689919487
noncomputable def c2578t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x33c0c3f30fc030cc80f2fc0c33d0cc4c3d3cf00003300c3c00c4f3d
noncomputable def c2578S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2578t⟩
theorem c2578t_closed : every (GhostNGram.checkLocal c2578M c2578S 1) c2578t.values = true := by
  decide +kernel
noncomputable def c2578 : VerifiedNonhalting4 := ⟨c2578M,
  GhostNGram.check_neverHalts c2578M c2578S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2578t_closed)⟩
noncomputable def c2579M : Machine 4 := unpackMachine4 11969919487
noncomputable def c2579t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf30c0cff00c303fc0cc3d3cf4f3c0000c3c00c40f2
noncomputable def c2579S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2579t⟩
theorem c2579t_closed : every (GhostNGram.checkLocal c2579M c2579S 1) c2579t.values = true := by
  decide +kernel
noncomputable def c2579 : VerifiedNonhalting4 := ⟨c2579M,
  GhostNGram.check_neverHalts c2579M c2579S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2579t_closed)⟩
noncomputable def c2580M : Machine 4 := unpackMachine4 14529919487
noncomputable def c2580t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xff03cbc0300c400030f0c3d
noncomputable def c2580S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c2580t⟩
theorem c2580t_closed : every (GhostNGram.checkLocal c2580M c2580S 1) c2580t.values = true := by
  decide +kernel
noncomputable def c2580 : VerifiedNonhalting4 := ⟨c2580M,
  GhostNGram.check_neverHalts c2580M c2580S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2580t_closed)⟩
noncomputable def c2581M : Machine 4 := unpackMachine4 15809919487
noncomputable def c2581t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xff03cbc0300c400030f0c3d
noncomputable def c2581S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c2581t⟩
theorem c2581t_closed : every (GhostNGram.checkLocal c2581M c2581S 1) c2581t.values = true := by
  decide +kernel
noncomputable def c2581 : VerifiedNonhalting4 := ⟨c2581M,
  GhostNGram.check_neverHalts c2581M c2581S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2581t_closed)⟩
noncomputable def c2582M : Machine 4 := unpackMachine4 18369919487
noncomputable def c2582t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffc0330fcc3d0000c3c00c40f2
noncomputable def c2582S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c2582t⟩
theorem c2582t_closed : every (GhostNGram.checkLocal c2582M c2582S 1) c2582t.values = true := by
  decide +kernel
noncomputable def c2582 : VerifiedNonhalting4 := ⟨c2582M,
  GhostNGram.check_neverHalts c2582M c2582S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2582t_closed)⟩
noncomputable def c2583M : Machine 4 := unpackMachine4 20929919487
noncomputable def c2583t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xff0c0fffc0c0f2f00fcc330f40310cc4c3c00003c03cf0f3d
noncomputable def c2583S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2583t⟩
theorem c2583t_closed : every (GhostNGram.checkLocal c2583M c2583S 1) c2583t.values = true := by
  decide +kernel
noncomputable def c2583 : VerifiedNonhalting4 := ⟨c2583M,
  GhostNGram.check_neverHalts c2583M c2583S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2583t_closed)⟩
noncomputable def c2584M : Machine 4 := unpackMachine4 22209919487
noncomputable def c2584tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33f43f130f4ffc0000c3c33f0031
noncomputable def c2584tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffffcff0fffc3f03c83f2f00c0ff
noncomputable def c2584t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c2584tl c2584tr
noncomputable def c2584S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2584t⟩
theorem c2584tl_closed : every (GhostNGram.checkLocal c2584M c2584S 1) c2584tl.values = true := by
  decide +kernel
theorem c2584tr_closed : every (GhostNGram.checkLocal c2584M c2584S 1) c2584tr.values = true := by
  decide +kernel
theorem c2584t_closed : every (GhostNGram.checkLocal c2584M c2584S 1) c2584t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c2584tl c2584tr (by decide +kernel) c2584tl_closed c2584tr_closed
noncomputable def c2584 : VerifiedNonhalting4 := ⟨c2584M,
  GhostNGram.check_neverHalts c2584M c2584S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2584t_closed)⟩
noncomputable def c2585M : Machine 4 := unpackMachine4 24769919487
noncomputable def c2585t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xff0c0fff30fc03fc0c3c33cf433130f4f3c0000c3c00c40f2
noncomputable def c2585S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2585t⟩
theorem c2585t_closed : every (GhostNGram.checkLocal c2585M c2585S 1) c2585t.values = true := by
  decide +kernel
noncomputable def c2585 : VerifiedNonhalting4 := ⟨c2585M,
  GhostNGram.check_neverHalts c2585M c2585S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2585t_closed)⟩
noncomputable def c2586M : Machine 4 := unpackMachine4 523439487
noncomputable def c2586t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xf0030000c300300038c032003c8300e3003400310003730000000030000c0f00032
noncomputable def c2586S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c2586t⟩
theorem c2586t_closed : every (GhostNGram.checkLocal c2586M c2586S 2) c2586t.values = true := by
  decide +kernel
noncomputable def c2586 : VerifiedNonhalting4 := ⟨c2586M,
  GhostNGram.check_neverHalts c2586M c2586S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2586t_closed)⟩
noncomputable def c2587M : Machine 4 := unpackMachine4 523495487
noncomputable def c2587tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcc4c03dcccf3303c0ccf00031cf3000cc00f30030c0000033000cc300303c
noncomputable def c2587tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf0c33f30f330ecc038330e3c00c0cf2333c800f230cf4c032303c8300e
noncomputable def c2587t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 829) c2587tl c2587tr
noncomputable def c2587S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c2587t⟩
theorem c2587tl_closed : every (GhostNGram.checkLocal c2587M c2587S 2) c2587tl.values = true := by
  decide +kernel
theorem c2587tr_closed : every (GhostNGram.checkLocal c2587M c2587S 2) c2587tr.values = true := by
  decide +kernel
theorem c2587t_closed : every (GhostNGram.checkLocal c2587M c2587S 2) c2587t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 829) c2587tl c2587tr (by decide +kernel) c2587tl_closed c2587tr_closed
noncomputable def c2587 : VerifiedNonhalting4 := ⟨c2587M,
  GhostNGram.check_neverHalts c2587M c2587S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2587t_closed)⟩
noncomputable def c2588M : Machine 4 := unpackMachine4 523519487
noncomputable def c2588t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf0030c30c00f20c038030e000c4c03d0000330000c0f0c032
noncomputable def c2588S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0x3300), c2588t⟩
theorem c2588t_closed : every (GhostNGram.checkLocal c2588M c2588S 2) c2588t.values = true := by
  decide +kernel
noncomputable def c2588 : VerifiedNonhalting4 := ⟨c2588M,
  GhostNGram.check_neverHalts c2588M c2588S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2588t_closed)⟩
noncomputable def c2589M : Machine 4 := unpackMachine4 526615487
noncomputable def c2589tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3034031003403c0000c00f000c3c
noncomputable def c2589tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf00f003300cc0e30c80f20038003
noncomputable def c2589t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c2589tl c2589tr
noncomputable def c2589S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c2589t⟩
theorem c2589tl_closed : every (GhostNGram.checkLocal c2589M c2589S 1) c2589tl.values = true := by
  decide +kernel
theorem c2589tr_closed : every (GhostNGram.checkLocal c2589M c2589S 1) c2589tr.values = true := by
  decide +kernel
theorem c2589t_closed : every (GhostNGram.checkLocal c2589M c2589S 1) c2589t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c2589tl c2589tr (by decide +kernel) c2589tl_closed c2589tr_closed
noncomputable def c2589 : VerifiedNonhalting4 := ⟨c2589M,
  GhostNGram.check_neverHalts c2589M c2589S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2589t_closed)⟩
noncomputable def c2590M : Machine 4 := unpackMachine4 526623487
noncomputable def c2590t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3003f00cc3203c8c0e00c400d0003c0030f0c0d
noncomputable def c2590S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c2590t⟩
theorem c2590t_closed : every (GhostNGram.checkLocal c2590M c2590S 1) c2590t.values = true := by
  decide +kernel
noncomputable def c2590 : VerifiedNonhalting4 := ⟨c2590M,
  GhostNGram.check_neverHalts c2590M c2590S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2590t_closed)⟩
noncomputable def c2591M : Machine 4 := unpackMachine4 532967487
noncomputable def c2591t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c030038c0e300c031000003c30f00f2
noncomputable def c2591S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c2591t⟩
theorem c2591t_closed : every (GhostNGram.checkLocal c2591M c2591S 1) c2591t.values = true := by
  decide +kernel
noncomputable def c2591 : VerifiedNonhalting4 := ⟨c2591M,
  GhostNGram.check_neverHalts c2591M c2591S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2591t_closed)⟩
noncomputable def c2592M : Machine 4 := unpackMachine4 536175487
noncomputable def c2592t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3c0303c8c0e00c400030f000d
noncomputable def c2592S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c2592t⟩
theorem c2592t_closed : every (GhostNGram.checkLocal c2592M c2592S 1) c2592t.values = true := by
  decide +kernel
noncomputable def c2592 : VerifiedNonhalting4 := ⟨c2592M,
  GhostNGram.check_neverHalts c2592M c2592S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2592t_closed)⟩
noncomputable def c2593M : Machine 4 := unpackMachine4 536183487
noncomputable def c2593t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3c0303c8c0e00c400030f000d
noncomputable def c2593S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c2593t⟩
theorem c2593t_closed : every (GhostNGram.checkLocal c2593M c2593S 1) c2593t.values = true := by
  decide +kernel
noncomputable def c2593 : VerifiedNonhalting4 := ⟨c2593M,
  GhostNGram.check_neverHalts c2593M c2593S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2593t_closed)⟩
noncomputable def c2594M : Machine 4 := unpackMachine4 536191487
noncomputable def c2594t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0300c80f230380310000c0030f000d
noncomputable def c2594S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c2594t⟩
theorem c2594t_closed : every (GhostNGram.checkLocal c2594M c2594S 1) c2594t.values = true := by
  decide +kernel
noncomputable def c2594 : VerifiedNonhalting4 := ⟨c2594M,
  GhostNGram.check_neverHalts c2594M c2594S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2594t_closed)⟩
noncomputable def c2595M : Machine 4 := unpackMachine4 536199487
noncomputable def c2595t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf00c0f2303800300c400d0000c0030f0032
noncomputable def c2595S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c2595t⟩
theorem c2595t_closed : every (GhostNGram.checkLocal c2595M c2595S 1) c2595t.values = true := by
  decide +kernel
noncomputable def c2595 : VerifiedNonhalting4 := ⟨c2595M,
  GhostNGram.check_neverHalts c2595M c2595S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2595t_closed)⟩
noncomputable def c2596M : Machine 4 := unpackMachine4 536215487
noncomputable def c2596t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3c0303c8c0e00c400030f000d
noncomputable def c2596S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c2596t⟩
theorem c2596t_closed : every (GhostNGram.checkLocal c2596M c2596S 1) c2596t.values = true := by
  decide +kernel
noncomputable def c2596 : VerifiedNonhalting4 := ⟨c2596M,
  GhostNGram.check_neverHalts c2596M c2596S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2596t_closed)⟩
noncomputable def c2597M : Machine 4 := unpackMachine4 536223487
noncomputable def c2597t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3c0303c8c0e00c400030f000d
noncomputable def c2597S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c2597t⟩
theorem c2597t_closed : every (GhostNGram.checkLocal c2597M c2597S 1) c2597t.values = true := by
  decide +kernel
noncomputable def c2597 : VerifiedNonhalting4 := ⟨c2597M,
  GhostNGram.check_neverHalts c2597M c2597S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2597t_closed)⟩
noncomputable def c2598M : Machine 4 := unpackMachine4 536231487
noncomputable def c2598t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0300c80f230380310000c0030f000d
noncomputable def c2598S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c2598t⟩
theorem c2598t_closed : every (GhostNGram.checkLocal c2598M c2598S 1) c2598t.values = true := by
  decide +kernel
noncomputable def c2598 : VerifiedNonhalting4 := ⟨c2598M,
  GhostNGram.check_neverHalts c2598M c2598S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2598t_closed)⟩
noncomputable def c2599M : Machine 4 := unpackMachine4 536239487
noncomputable def c2599t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf00c0f2303800300c400d0000c0030f0032
noncomputable def c2599S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c2599t⟩
theorem c2599t_closed : every (GhostNGram.checkLocal c2599M c2599S 1) c2599t.values = true := by
  decide +kernel
noncomputable def c2599 : VerifiedNonhalting4 := ⟨c2599M,
  GhostNGram.check_neverHalts c2599M c2599S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2599t_closed)⟩
noncomputable def c2600M : Machine 4 := unpackMachine4 536255487
noncomputable def c2600t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf00c0f230380310000c0030f003d
noncomputable def c2600S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c2600t⟩
theorem c2600t_closed : every (GhostNGram.checkLocal c2600M c2600S 1) c2600t.values = true := by
  decide +kernel
noncomputable def c2600 : VerifiedNonhalting4 := ⟨c2600M,
  GhostNGram.check_neverHalts c2600M c2600S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2600t_closed)⟩
noncomputable def c2601M : Machine 4 := unpackMachine4 536263487
noncomputable def c2601t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cc3f00ff033c380f230380ce3cc4c310cc4f3c0000c3c00c403d
noncomputable def c2601S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2601t⟩
theorem c2601t_closed : every (GhostNGram.checkLocal c2601M c2601S 1) c2601t.values = true := by
  decide +kernel
noncomputable def c2601 : VerifiedNonhalting4 := ⟨c2601M,
  GhostNGram.check_neverHalts c2601M c2601S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2601t_closed)⟩
noncomputable def c2602M : Machine 4 := unpackMachine4 536271487
noncomputable def c2602t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c0ef00c0f230cbc32303803d30f4c3c0003c0000c7c3d
noncomputable def c2602S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2602t⟩
theorem c2602t_closed : every (GhostNGram.checkLocal c2602M c2602S 1) c2602t.values = true := by
  decide +kernel
noncomputable def c2602 : VerifiedNonhalting4 := ⟨c2602M,
  GhostNGram.check_neverHalts c2602M c2602S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2602t_closed)⟩
noncomputable def c2603M : Machine 4 := unpackMachine4 536279487
noncomputable def c2603t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c030038c0e300c03d0000c3c00c40f2
noncomputable def c2603S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c2603t⟩
theorem c2603t_closed : every (GhostNGram.checkLocal c2603M c2603S 1) c2603t.values = true := by
  decide +kernel
noncomputable def c2603 : VerifiedNonhalting4 := ⟨c2603M,
  GhostNGram.check_neverHalts c2603M c2603S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2603t_closed)⟩
noncomputable def c2604M : Machine 4 := unpackMachine4 536295487
noncomputable def c2604t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f03f30cf0e03c8c0ef00c0310cc4c3c00000c03cf003d
noncomputable def c2604S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2604t⟩
theorem c2604t_closed : every (GhostNGram.checkLocal c2604M c2604S 1) c2604t.values = true := by
  decide +kernel
noncomputable def c2604 : VerifiedNonhalting4 := ⟨c2604M,
  GhostNGram.check_neverHalts c2604M c2604S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2604t_closed)⟩
noncomputable def c2605M : Machine 4 := unpackMachine4 536311487
noncomputable def c2605t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3c0303c8c0e00c400030f003d
noncomputable def c2605S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c2605t⟩
theorem c2605t_closed : every (GhostNGram.checkLocal c2605M c2605S 1) c2605t.values = true := by
  decide +kernel
noncomputable def c2605 : VerifiedNonhalting4 := ⟨c2605M,
  GhostNGram.check_neverHalts c2605M c2605S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2605t_closed)⟩
noncomputable def c2606M : Machine 4 := unpackMachine4 536319487
noncomputable def c2606t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cc3fc0c0c33c380f2303bc030cf403100f4c3c0000cc03cf0332
noncomputable def c2606S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2606t⟩
theorem c2606t_closed : every (GhostNGram.checkLocal c2606M c2606S 1) c2606t.values = true := by
  decide +kernel
noncomputable def c2606 : VerifiedNonhalting4 := ⟨c2606M,
  GhostNGram.check_neverHalts c2606M c2606S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2606t_closed)⟩
noncomputable def c2607M : Machine 4 := unpackMachine4 539375487
noncomputable def c2607t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf00c0f20038c0e00c400d0000c0030f0032
noncomputable def c2607S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c2607t⟩
theorem c2607t_closed : every (GhostNGram.checkLocal c2607M c2607S 1) c2607t.values = true := by
  decide +kernel
noncomputable def c2607 : VerifiedNonhalting4 := ⟨c2607M,
  GhostNGram.check_neverHalts c2607M c2607S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2607t_closed)⟩
noncomputable def c2608M : Machine 4 := unpackMachine4 539415487
noncomputable def c2608t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf00c0f20038c0e00c400d0000c0030f0032
noncomputable def c2608S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c2608t⟩
theorem c2608t_closed : every (GhostNGram.checkLocal c2608M c2608S 1) c2608t.values = true := by
  decide +kernel
noncomputable def c2608 : VerifiedNonhalting4 := ⟨c2608M,
  GhostNGram.check_neverHalts c2608M c2608S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2608t_closed)⟩
noncomputable def c2609M : Machine 4 := unpackMachine4 539423487
noncomputable def c2609t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf00c0f20038c0e00c400d0000c0030f0032
noncomputable def c2609S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c2609t⟩
theorem c2609t_closed : every (GhostNGram.checkLocal c2609M c2609S 1) c2609t.values = true := by
  decide +kernel
noncomputable def c2609 : VerifiedNonhalting4 := ⟨c2609M,
  GhostNGram.check_neverHalts c2609M c2609S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2609t_closed)⟩
noncomputable def c2610M : Machine 4 := unpackMachine4 539439487
noncomputable def c2610t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f00c0f20038c0e00c400d0000c0030f0032
noncomputable def c2610S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c2610t⟩
theorem c2610t_closed : every (GhostNGram.checkLocal c2610M c2610S 1) c2610t.values = true := by
  decide +kernel
noncomputable def c2610 : VerifiedNonhalting4 := ⟨c2610M,
  GhostNGram.check_neverHalts c2610M c2610S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2610t_closed)⟩
noncomputable def c2611M : Machine 4 := unpackMachine4 539495487
noncomputable def c2611tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc4f3c00c40c00000c003c00c3c
noncomputable def c2611tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf30fc03fc0cc0e00c80f20038f0e
noncomputable def c2611t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c2611tl c2611tr
noncomputable def c2611S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2611t⟩
theorem c2611tl_closed : every (GhostNGram.checkLocal c2611M c2611S 1) c2611tl.values = true := by
  decide +kernel
theorem c2611tr_closed : every (GhostNGram.checkLocal c2611M c2611S 1) c2611tr.values = true := by
  decide +kernel
theorem c2611t_closed : every (GhostNGram.checkLocal c2611M c2611S 1) c2611t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c2611tl c2611tr (by decide +kernel) c2611tl_closed c2611tr_closed
noncomputable def c2611 : VerifiedNonhalting4 := ⟨c2611M,
  GhostNGram.check_neverHalts c2611M c2611S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2611t_closed)⟩
noncomputable def c2612M : Machine 4 := unpackMachine4 539511487
noncomputable def c2612t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf00c0f20038c0e00c403d0000c0030f0032
noncomputable def c2612S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c2612t⟩
theorem c2612t_closed : every (GhostNGram.checkLocal c2612M c2612S 1) c2612t.values = true := by
  decide +kernel
noncomputable def c2612 : VerifiedNonhalting4 := ⟨c2612M,
  GhostNGram.check_neverHalts c2612M c2612S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2612t_closed)⟩
noncomputable def c2613M : Machine 4 := unpackMachine4 539519487
noncomputable def c2613tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33d3cf003100f4cc00000c003c00c3c
noncomputable def c2613tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cc3f00ff03030cc0e0cc80f20038f0e
noncomputable def c2613t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c2613tl c2613tr
noncomputable def c2613S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2613t⟩
theorem c2613tl_closed : every (GhostNGram.checkLocal c2613M c2613S 1) c2613tl.values = true := by
  decide +kernel
theorem c2613tr_closed : every (GhostNGram.checkLocal c2613M c2613S 1) c2613tr.values = true := by
  decide +kernel
theorem c2613t_closed : every (GhostNGram.checkLocal c2613M c2613S 1) c2613t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c2613tl c2613tr (by decide +kernel) c2613tl_closed c2613tr_closed
noncomputable def c2613 : VerifiedNonhalting4 := ⟨c2613M,
  GhostNGram.check_neverHalts c2613M c2613S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2613t_closed)⟩
noncomputable def c2614M : Machine 4 := unpackMachine4 1822567487
noncomputable def c2614t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xf303bc0300c400030f00f2
noncomputable def c2614S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c2614t⟩
theorem c2614t_closed : every (GhostNGram.checkLocal c2614M c2614S 1) c2614t.values = true := by
  decide +kernel
noncomputable def c2614 : VerifiedNonhalting4 := ⟨c2614M,
  GhostNGram.check_neverHalts c2614M c2614S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2614t_closed)⟩
noncomputable def c2615M : Machine 4 := unpackMachine4 3102567487
noncomputable def c2615t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xf303bc0300c400030f00f2
noncomputable def c2615S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c2615t⟩
theorem c2615t_closed : every (GhostNGram.checkLocal c2615M c2615S 1) c2615t.values = true := by
  decide +kernel
noncomputable def c2615 : VerifiedNonhalting4 := ⟨c2615M,
  GhostNGram.check_neverHalts c2615M c2615S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2615t_closed)⟩
noncomputable def c2616M : Machine 4 := unpackMachine4 8222567487
noncomputable def c2616t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xf303bc0300c400030f00f2
noncomputable def c2616S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c2616t⟩
theorem c2616t_closed : every (GhostNGram.checkLocal c2616M c2616S 1) c2616t.values = true := by
  decide +kernel
noncomputable def c2616 : VerifiedNonhalting4 := ⟨c2616M,
  GhostNGram.check_neverHalts c2616M c2616S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2616t_closed)⟩
noncomputable def c2617M : Machine 4 := unpackMachine4 9502567487
noncomputable def c2617t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xf303bc0300c400030f00f2
noncomputable def c2617S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c2617t⟩
theorem c2617t_closed : every (GhostNGram.checkLocal c2617M c2617S 1) c2617t.values = true := by
  decide +kernel
noncomputable def c2617 : VerifiedNonhalting4 := ⟨c2617M,
  GhostNGram.check_neverHalts c2617M c2617S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2617t_closed)⟩
noncomputable def c2618M : Machine 4 := unpackMachine4 21022567487
noncomputable def c2618t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cc300ffc033038f0efc0c0310cc4c3c00000c03cf00f2
noncomputable def c2618S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2618t⟩
theorem c2618t_closed : every (GhostNGram.checkLocal c2618M c2618S 1) c2618t.values = true := by
  decide +kernel
noncomputable def c2618 : VerifiedNonhalting4 := ⟨c2618M,
  GhostNGram.check_neverHalts c2618M c2618S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2618t_closed)⟩
noncomputable def c2619M : Machine 4 := unpackMachine4 23582567487
noncomputable def c2619t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3f303bc0300c400030f00f2
noncomputable def c2619S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c2619t⟩
theorem c2619t_closed : every (GhostNGram.checkLocal c2619M c2619S 1) c2619t.values = true := by
  decide +kernel
noncomputable def c2619 : VerifiedNonhalting4 := ⟨c2619M,
  GhostNGram.check_neverHalts c2619M c2619S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2619t_closed)⟩
noncomputable def c2620M : Machine 4 := unpackMachine4 1844967487
noncomputable def c2620tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3130c4c3c3cf00fcc3003c00003000cc033c0
noncomputable def c2620tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0f3c3ff03f30ffc33cf80fe3cc40f230fbc03
noncomputable def c2620t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c2620tl c2620tr
noncomputable def c2620S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2620t⟩
theorem c2620tl_closed : every (GhostNGram.checkLocal c2620M c2620S 1) c2620tl.values = true := by
  decide +kernel
theorem c2620tr_closed : every (GhostNGram.checkLocal c2620M c2620S 1) c2620tr.values = true := by
  decide +kernel
theorem c2620t_closed : every (GhostNGram.checkLocal c2620M c2620S 1) c2620t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c2620tl c2620tr (by decide +kernel) c2620tl_closed c2620tr_closed
noncomputable def c2620 : VerifiedNonhalting4 := ⟨c2620M,
  GhostNGram.check_neverHalts c2620M c2620S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2620t_closed)⟩
noncomputable def c2621M : Machine 4 := unpackMachine4 3124967487
noncomputable def c2621t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf03fc03303cc3e33cbcf2f0fb031f3f003103f000030f3c3c33f00f2
noncomputable def c2621S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2621t⟩
theorem c2621t_closed : every (GhostNGram.checkLocal c2621M c2621S 1) c2621t.values = true := by
  decide +kernel
noncomputable def c2621 : VerifiedNonhalting4 := ⟨c2621M,
  GhostNGram.check_neverHalts c2621M c2621S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2621t_closed)⟩
noncomputable def c2622M : Machine 4 := unpackMachine4 8244967487
noncomputable def c2622tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf203f00310cc4c3c00000c000f0f3c
noncomputable def c2622tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf0ffc0fcc3303fc0330f8f3e300cf03
noncomputable def c2622t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c2622tl c2622tr
noncomputable def c2622S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2622t⟩
theorem c2622tl_closed : every (GhostNGram.checkLocal c2622M c2622S 1) c2622tl.values = true := by
  decide +kernel
theorem c2622tr_closed : every (GhostNGram.checkLocal c2622M c2622S 1) c2622tr.values = true := by
  decide +kernel
theorem c2622t_closed : every (GhostNGram.checkLocal c2622M c2622S 1) c2622t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c2622tl c2622tr (by decide +kernel) c2622tl_closed c2622tr_closed
noncomputable def c2622 : VerifiedNonhalting4 := ⟨c2622M,
  GhostNGram.check_neverHalts c2622M c2622S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2622t_closed)⟩
noncomputable def c2623M : Machine 4 := unpackMachine4 10804967487
noncomputable def c2623t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3c3fcc3303fc0330f8f3efc0c0f200c43313cf00000300c3c03f003e
noncomputable def c2623S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2623t⟩
theorem c2623t_closed : every (GhostNGram.checkLocal c2623M c2623S 1) c2623t.values = true := by
  decide +kernel
noncomputable def c2623 : VerifiedNonhalting4 := ⟨c2623M,
  GhostNGram.check_neverHalts c2623M c2623S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2623t_closed)⟩
noncomputable def c2624M : Machine 4 := unpackMachine4 18484967487
noncomputable def c2624t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fcc3ef00c0310000c3c03f00f2
noncomputable def c2624S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c2624t⟩
theorem c2624t_closed : every (GhostNGram.checkLocal c2624M c2624S 1) c2624t.values = true := by
  decide +kernel
noncomputable def c2624 : VerifiedNonhalting4 := ⟨c2624M,
  GhostNGram.check_neverHalts c2624M c2624S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2624t_closed)⟩
noncomputable def c2625M : Machine 4 := unpackMachine4 21044967487
noncomputable def c2625t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fcc3ef00c0310000c3c03f00f2
noncomputable def c2625S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c2625t⟩
theorem c2625t_closed : every (GhostNGram.checkLocal c2625M c2625S 1) c2625t.values = true := by
  decide +kernel
noncomputable def c2625 : VerifiedNonhalting4 := ⟨c2625M,
  GhostNGram.check_neverHalts c2625M c2625S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2625t_closed)⟩
noncomputable def c2626M : Machine 4 := unpackMachine4 23604967487
noncomputable def c2626tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c80310cc4f3c00003c030f00fc
noncomputable def c2626tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cfffc330fff033cf80fef00fcc3
noncomputable def c2626t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c2626tl c2626tr
noncomputable def c2626S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2626t⟩
theorem c2626tl_closed : every (GhostNGram.checkLocal c2626M c2626S 1) c2626tl.values = true := by
  decide +kernel
theorem c2626tr_closed : every (GhostNGram.checkLocal c2626M c2626S 1) c2626tr.values = true := by
  decide +kernel
theorem c2626t_closed : every (GhostNGram.checkLocal c2626M c2626S 1) c2626t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c2626tl c2626tr (by decide +kernel) c2626tl_closed c2626tr_closed
noncomputable def c2626 : VerifiedNonhalting4 := ⟨c2626M,
  GhostNGram.check_neverHalts c2626M c2626S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2626t_closed)⟩
noncomputable def c2627M : Machine 4 := unpackMachine4 568183487
noncomputable def c2627t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf00c0f230f800d0000c3c00c40cd
noncomputable def c2627S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c2627t⟩
theorem c2627t_closed : every (GhostNGram.checkLocal c2627M c2627S 1) c2627t.values = true := by
  decide +kernel
noncomputable def c2627 : VerifiedNonhalting4 := ⟨c2627M,
  GhostNGram.check_neverHalts c2627M c2627S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2627t_closed)⟩
noncomputable def c2628M : Machine 4 := unpackMachine4 568215487
noncomputable def c2628t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfc0fcc330f8f3ef00c0310334c3c00003003cf00f2
noncomputable def c2628S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2628t⟩
theorem c2628t_closed : every (GhostNGram.checkLocal c2628M c2628S 1) c2628t.values = true := by
  decide +kernel
noncomputable def c2628 : VerifiedNonhalting4 := ⟨c2628M,
  GhostNGram.check_neverHalts c2628M c2628S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2628t_closed)⟩
noncomputable def c2629M : Machine 4 := unpackMachine4 568223487
noncomputable def c2629t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfc0fcc330f8f3ef00c3310334f3c0000c3c00c40f2
noncomputable def c2629S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2629t⟩
theorem c2629t_closed : every (GhostNGram.checkLocal c2629M c2629S 1) c2629t.values = true := by
  decide +kernel
noncomputable def c2629 : VerifiedNonhalting4 := ⟨c2629M,
  GhostNGram.check_neverHalts c2629M c2629S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2629t_closed)⟩
noncomputable def c2630M : Machine 4 := unpackMachine4 568231487
noncomputable def c2630tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30d3cf00310034cc00000c003c00c3c
noncomputable def c2630tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf30fc03fc0cc3e00c833203c8f3e
noncomputable def c2630t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c2630tl c2630tr
noncomputable def c2630S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2630t⟩
theorem c2630tl_closed : every (GhostNGram.checkLocal c2630M c2630S 1) c2630tl.values = true := by
  decide +kernel
theorem c2630tr_closed : every (GhostNGram.checkLocal c2630M c2630S 1) c2630tr.values = true := by
  decide +kernel
theorem c2630t_closed : every (GhostNGram.checkLocal c2630M c2630S 1) c2630t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c2630tl c2630tr (by decide +kernel) c2630tl_closed c2630tr_closed
noncomputable def c2630 : VerifiedNonhalting4 := ⟨c2630M,
  GhostNGram.check_neverHalts c2630M c2630S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2630t_closed)⟩
noncomputable def c2631M : Machine 4 := unpackMachine4 568239487
noncomputable def c2631tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3340310034c3c0000c003c00f3c
noncomputable def c2631tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf30c303fc0c00303c8c3e3cfbc03
noncomputable def c2631t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c2631tl c2631tr
noncomputable def c2631S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2631t⟩
theorem c2631tl_closed : every (GhostNGram.checkLocal c2631M c2631S 1) c2631tl.values = true := by
  decide +kernel
theorem c2631tr_closed : every (GhostNGram.checkLocal c2631M c2631S 1) c2631tr.values = true := by
  decide +kernel
theorem c2631t_closed : every (GhostNGram.checkLocal c2631M c2631S 1) c2631t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c2631tl c2631tr (by decide +kernel) c2631tl_closed c2631tr_closed
noncomputable def c2631 : VerifiedNonhalting4 := ⟨c2631M,
  GhostNGram.check_neverHalts c2631M c2631S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2631t_closed)⟩
noncomputable def c2632M : Machine 4 := unpackMachine4 568255487
noncomputable def c2632t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3c0303c8c3e00c400030f00fd
noncomputable def c2632S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c2632t⟩
theorem c2632t_closed : every (GhostNGram.checkLocal c2632M c2632S 1) c2632t.values = true := by
  decide +kernel
noncomputable def c2632 : VerifiedNonhalting4 := ⟨c2632M,
  GhostNGram.check_neverHalts c2632M c2632S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2632t_closed)⟩
noncomputable def c2633M : Machine 4 := unpackMachine4 568263487
noncomputable def c2633tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfdf0f40fd33f7c310000c3c00c4c3d
noncomputable def c2633tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf00ccfef3f8c3e3ff7ffd03cbc3e
noncomputable def c2633t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c2633tl c2633tr
noncomputable def c2633S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2633t⟩
theorem c2633tl_closed : every (GhostNGram.checkLocal c2633M c2633S 1) c2633tl.values = true := by
  decide +kernel
theorem c2633tr_closed : every (GhostNGram.checkLocal c2633M c2633S 1) c2633tr.values = true := by
  decide +kernel
theorem c2633t_closed : every (GhostNGram.checkLocal c2633M c2633S 1) c2633t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c2633tl c2633tr (by decide +kernel) c2633tl_closed c2633tr_closed
noncomputable def c2633 : VerifiedNonhalting4 := ⟨c2633M,
  GhostNGram.check_neverHalts c2633M c2633S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2633t_closed)⟩
noncomputable def c2634M : Machine 4 := unpackMachine4 568271487
noncomputable def c2634t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3c0303c8c3e00c400030f00fd
noncomputable def c2634S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c2634t⟩
theorem c2634t_closed : every (GhostNGram.checkLocal c2634M c2634S 1) c2634t.values = true := by
  decide +kernel
noncomputable def c2634 : VerifiedNonhalting4 := ⟨c2634M,
  GhostNGram.check_neverHalts c2634M c2634S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2634t_closed)⟩
noncomputable def c2635M : Machine 4 := unpackMachine4 568295487
noncomputable def c2635t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf30ffc3f00cc3e3cfbf0303f40310cc4c3c00003c03cf00f2
noncomputable def c2635S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2635t⟩
theorem c2635t_closed : every (GhostNGram.checkLocal c2635M c2635S 1) c2635t.values = true := by
  decide +kernel
noncomputable def c2635 : VerifiedNonhalting4 := ⟨c2635M,
  GhostNGram.check_neverHalts c2635M c2635S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2635t_closed)⟩
noncomputable def c2636M : Machine 4 := unpackMachine4 568319487
noncomputable def c2636tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33200c433d03f4c3c0000cc03f00f3c
noncomputable def c2636tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff0fcc30f0ff0330f8f3ef00c0c3
noncomputable def c2636t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c2636tl c2636tr
noncomputable def c2636S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2636t⟩
theorem c2636tl_closed : every (GhostNGram.checkLocal c2636M c2636S 1) c2636tl.values = true := by
  decide +kernel
theorem c2636tr_closed : every (GhostNGram.checkLocal c2636M c2636S 1) c2636tr.values = true := by
  decide +kernel
theorem c2636t_closed : every (GhostNGram.checkLocal c2636M c2636S 1) c2636t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c2636tl c2636tr (by decide +kernel) c2636tl_closed c2636tr_closed
noncomputable def c2636 : VerifiedNonhalting4 := ⟨c2636M,
  GhostNGram.check_neverHalts c2636M c2636S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2636t_closed)⟩
noncomputable def c2637M : Machine 4 := unpackMachine4 8254567487
noncomputable def c2637t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf30c0cf3cfbc03fc0c03103c8c3c00003003cf0c3e
noncomputable def c2637S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2637t⟩
theorem c2637t_closed : every (GhostNGram.checkLocal c2637M c2637S 1) c2637t.values = true := by
  decide +kernel
noncomputable def c2637 : VerifiedNonhalting4 := ⟨c2637M,
  GhostNGram.check_neverHalts c2637M c2637S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2637t_closed)⟩
noncomputable def c2638M : Machine 4 := unpackMachine4 9534567487
noncomputable def c2638t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf30c0cf3cfbc03fc0c33103c8f3c0000c3c00c4c3e
noncomputable def c2638S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2638t⟩
theorem c2638t_closed : every (GhostNGram.checkLocal c2638M c2638S 1) c2638t.values = true := by
  decide +kernel
noncomputable def c2638 : VerifiedNonhalting4 := ⟨c2638M,
  GhostNGram.check_neverHalts c2638M c2638S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2638t_closed)⟩
noncomputable def c2639M : Machine 4 := unpackMachine4 14654567487
noncomputable def c2639t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xff30fbc0300c400030f00f2
noncomputable def c2639S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c2639t⟩
theorem c2639t_closed : every (GhostNGram.checkLocal c2639M c2639S 1) c2639t.values = true := by
  decide +kernel
noncomputable def c2639 : VerifiedNonhalting4 := ⟨c2639M,
  GhostNGram.check_neverHalts c2639M c2639S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2639t_closed)⟩
noncomputable def c2640M : Machine 4 := unpackMachine4 17214567487
noncomputable def c2640t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xff30fbc0300c400030f00f2
noncomputable def c2640S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c2640t⟩
theorem c2640t_closed : every (GhostNGram.checkLocal c2640M c2640S 1) c2640t.values = true := by
  decide +kernel
noncomputable def c2640 : VerifiedNonhalting4 := ⟨c2640M,
  GhostNGram.check_neverHalts c2640M c2640S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2640t_closed)⟩
noncomputable def c2641M : Machine 4 := unpackMachine4 18494567487
noncomputable def c2641t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffc0330fc0f20000c3c00c4c3e
noncomputable def c2641S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c2641t⟩
theorem c2641t_closed : every (GhostNGram.checkLocal c2641M c2641S 1) c2641t.values = true := by
  decide +kernel
noncomputable def c2641 : VerifiedNonhalting4 := ⟨c2641M,
  GhostNGram.check_neverHalts c2641M c2641S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2641t_closed)⟩
noncomputable def c2642M : Machine 4 := unpackMachine4 21054567487
noncomputable def c2642t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xff0c0fffc0cf3ef00fcc303c80310cc4c3c00003c03cf0c3e
noncomputable def c2642S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2642t⟩
theorem c2642t_closed : every (GhostNGram.checkLocal c2642M c2642S 1) c2642t.values = true := by
  decide +kernel
noncomputable def c2642 : VerifiedNonhalting4 := ⟨c2642M,
  GhostNGram.check_neverHalts c2642M c2642S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2642t_closed)⟩
noncomputable def c2643M : Machine 4 := unpackMachine4 23614567487
noncomputable def c2643t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffffcff0fffc3f3ffbc0303fcc3e03c83f23ff000030f0cfc00c4cfe
noncomputable def c2643S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2643t⟩
theorem c2643t_closed : every (GhostNGram.checkLocal c2643M c2643S 1) c2643t.values = true := by
  decide +kernel
noncomputable def c2643 : VerifiedNonhalting4 := ⟨c2643M,
  GhostNGram.check_neverHalts c2643M c2643S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2643t_closed)⟩
noncomputable def c2644M : Machine 4 := unpackMachine4 1876967487
noncomputable def c2644tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc4c3c3cf330000030000c030c0
noncomputable def c2644tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c3fcc3303fc033cc40f2033bf03
noncomputable def c2644t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3121) c2644tl c2644tr
noncomputable def c2644S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2644t⟩
theorem c2644tl_closed : every (GhostNGram.checkLocal c2644M c2644S 1) c2644tl.values = true := by
  decide +kernel
theorem c2644tr_closed : every (GhostNGram.checkLocal c2644M c2644S 1) c2644tr.values = true := by
  decide +kernel
theorem c2644t_closed : every (GhostNGram.checkLocal c2644M c2644S 1) c2644t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3121) c2644tl c2644tr (by decide +kernel) c2644tl_closed c2644tr_closed
noncomputable def c2644 : VerifiedNonhalting4 := ⟨c2644M,
  GhostNGram.check_neverHalts c2644M c2644S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2644t_closed)⟩
noncomputable def c2645M : Machine 4 := unpackMachine4 1880167487
noncomputable def c2645tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30c4f3c00c70c00003000cc00c3c
noncomputable def c2645tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c3fcc3303fc033cc40f2033bf03
noncomputable def c2645t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c2645tl c2645tr
noncomputable def c2645S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2645t⟩
theorem c2645tl_closed : every (GhostNGram.checkLocal c2645M c2645S 1) c2645tl.values = true := by
  decide +kernel
theorem c2645tr_closed : every (GhostNGram.checkLocal c2645M c2645S 1) c2645tr.values = true := by
  decide +kernel
theorem c2645t_closed : every (GhostNGram.checkLocal c2645M c2645S 1) c2645t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c2645tl c2645tr (by decide +kernel) c2645tl_closed c2645tr_closed
noncomputable def c2645 : VerifiedNonhalting4 := ⟨c2645M,
  GhostNGram.check_neverHalts c2645M c2645S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2645t_closed)⟩
noncomputable def c2646M : Machine 4 := unpackMachine4 1908967487
noncomputable def c2646tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30c4c3c3cf0031c3003c00003000cc033c0
noncomputable def c2646tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf0ff30ffc3303fc033cc40f203fbf03
noncomputable def c2646t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c2646tl c2646tr
noncomputable def c2646S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2646t⟩
theorem c2646tl_closed : every (GhostNGram.checkLocal c2646M c2646S 1) c2646tl.values = true := by
  decide +kernel
theorem c2646tr_closed : every (GhostNGram.checkLocal c2646M c2646S 1) c2646tr.values = true := by
  decide +kernel
theorem c2646t_closed : every (GhostNGram.checkLocal c2646M c2646S 1) c2646t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c2646tl c2646tr (by decide +kernel) c2646tl_closed c2646tr_closed
noncomputable def c2646 : VerifiedNonhalting4 := ⟨c2646M,
  GhostNGram.check_neverHalts c2646M c2646S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2646t_closed)⟩
noncomputable def c2647M : Machine 4 := unpackMachine4 4417775487
noncomputable def c2647t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf03fc03303ccf203cb0f2f3cb00dc0c400df0f00003000c3c00c7032
noncomputable def c2647S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c2647t⟩
theorem c2647t_closed : every (GhostNGram.checkLocal c2647M c2647S 1) c2647t.values = true := by
  decide +kernel
noncomputable def c2647 : VerifiedNonhalting4 := ⟨c2647M,
  GhostNGram.check_neverHalts c2647M c2647S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2647t_closed)⟩
noncomputable def c2648M : Machine 4 := unpackMachine4 4417815487
noncomputable def c2648t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf0030c03cc00d300c800f20c0f00031000003000cc000000d
noncomputable def c2648S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c2648t⟩
theorem c2648t_closed : every (GhostNGram.checkLocal c2648M c2648S 2) c2648t.values = true := by
  decide +kernel
noncomputable def c2648 : VerifiedNonhalting4 := ⟨c2648M,
  GhostNGram.check_neverHalts c2648M c2648S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2648t_closed)⟩
noncomputable def c2649M : Machine 4 := unpackMachine4 4417895487
noncomputable def c2649tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcc4c03dcccf3303c0ccf00031cf3000cc00f30030c0000033000cc300303c
noncomputable def c2649tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x330fccc3c300f3c30cfcc3cc03c0cf2333c800f230cf4c032303c8f003
noncomputable def c2649t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 829) c2649tl c2649tr
noncomputable def c2649S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c2649t⟩
theorem c2649tl_closed : every (GhostNGram.checkLocal c2649M c2649S 2) c2649tl.values = true := by
  decide +kernel
theorem c2649tr_closed : every (GhostNGram.checkLocal c2649M c2649S 2) c2649tr.values = true := by
  decide +kernel
theorem c2649t_closed : every (GhostNGram.checkLocal c2649M c2649S 2) c2649t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 829) c2649tl c2649tr (by decide +kernel) c2649tl_closed c2649tr_closed
noncomputable def c2649 : VerifiedNonhalting4 := ⟨c2649M,
  GhostNGram.check_neverHalts c2649M c2649S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2649t_closed)⟩
noncomputable def c2650M : Machine 4 := unpackMachine4 4417911487
noncomputable def c2650t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf03fc03303ccf203cb0f2f3cb03dc0c403df0f00003000c3c00c7032
noncomputable def c2650S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c2650t⟩
theorem c2650t_closed : every (GhostNGram.checkLocal c2650M c2650S 1) c2650t.values = true := by
  decide +kernel
noncomputable def c2650 : VerifiedNonhalting4 := ⟨c2650M,
  GhostNGram.check_neverHalts c2650M c2650S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2650t_closed)⟩
noncomputable def c2651M : Machine 4 := unpackMachine4 4417919487
noncomputable def c2651tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0c4f3cfcf00313300c3c0000c003c03c3c
noncomputable def c2651tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33cb33203cb0f200cb032c0f433dccf4332
noncomputable def c2651tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c2651tll c2651tlr
noncomputable def c2651trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc30cf03fc0c0c3f00c303000f003300f303
noncomputable def c2651trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f0f0c3f30f3c3cc0ff30c00fc03fc0f
noncomputable def c2651tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3267) c2651trl c2651trr
noncomputable def c2651t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c2651tl c2651tr
noncomputable def c2651S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c2651t⟩
theorem c2651tll_closed : every (GhostNGram.checkLocal c2651M c2651S 1) c2651tll.values = true := by
  decide +kernel
theorem c2651tlr_closed : every (GhostNGram.checkLocal c2651M c2651S 1) c2651tlr.values = true := by
  decide +kernel
theorem c2651tl_closed : every (GhostNGram.checkLocal c2651M c2651S 1) c2651tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c2651tll c2651tlr (by decide +kernel) c2651tll_closed c2651tlr_closed
theorem c2651trl_closed : every (GhostNGram.checkLocal c2651M c2651S 1) c2651trl.values = true := by
  decide +kernel
theorem c2651trr_closed : every (GhostNGram.checkLocal c2651M c2651S 1) c2651trr.values = true := by
  decide +kernel
theorem c2651tr_closed : every (GhostNGram.checkLocal c2651M c2651S 1) c2651tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3267) c2651trl c2651trr (by decide +kernel) c2651trl_closed c2651trr_closed
theorem c2651t_closed : every (GhostNGram.checkLocal c2651M c2651S 1) c2651t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c2651tl c2651tr (by decide +kernel) c2651tl_closed c2651tr_closed
noncomputable def c2651 : VerifiedNonhalting4 := ⟨c2651M,
  GhostNGram.check_neverHalts c2651M c2651S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2651t_closed)⟩
noncomputable def c2652M : Machine 4 := unpackMachine4 8257767487
noncomputable def c2652t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0f300fc03003c031000003c30f00f2
noncomputable def c2652S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c2652t⟩
theorem c2652t_closed : every (GhostNGram.checkLocal c2652M c2652S 1) c2652t.values = true := by
  decide +kernel
noncomputable def c2652 : VerifiedNonhalting4 := ⟨c2652M,
  GhostNGram.check_neverHalts c2652M c2652S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2652t_closed)⟩
noncomputable def c2653M : Machine 4 := unpackMachine4 9537775487
noncomputable def c2653t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc0f03cbc0300c400030f000d
noncomputable def c2653S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c2653t⟩
theorem c2653t_closed : every (GhostNGram.checkLocal c2653M c2653S 1) c2653t.values = true := by
  decide +kernel
noncomputable def c2653 : VerifiedNonhalting4 := ⟨c2653M,
  GhostNGram.check_neverHalts c2653M c2653S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2653t_closed)⟩
noncomputable def c2654M : Machine 4 := unpackMachine4 9537783487
noncomputable def c2654t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc0f03cbc0300c400030f000d
noncomputable def c2654S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c2654t⟩
theorem c2654t_closed : every (GhostNGram.checkLocal c2654M c2654S 1) c2654t.values = true := by
  decide +kernel
noncomputable def c2654 : VerifiedNonhalting4 := ⟨c2654M,
  GhostNGram.check_neverHalts c2654M c2654S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2654t_closed)⟩
noncomputable def c2655M : Machine 4 := unpackMachine4 9537791487
noncomputable def c2655t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0f00c80f2f00c0310000c0030f000d
noncomputable def c2655S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c2655t⟩
theorem c2655t_closed : every (GhostNGram.checkLocal c2655M c2655S 1) c2655t.values = true := by
  decide +kernel
noncomputable def c2655 : VerifiedNonhalting4 := ⟨c2655M,
  GhostNGram.check_neverHalts c2655M c2655S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2655t_closed)⟩
noncomputable def c2656M : Machine 4 := unpackMachine4 9537799487
noncomputable def c2656t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303c003f00c00d0000c3c00c40f2
noncomputable def c2656S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c2656t⟩
theorem c2656t_closed : every (GhostNGram.checkLocal c2656M c2656S 1) c2656t.values = true := by
  decide +kernel
noncomputable def c2656 : VerifiedNonhalting4 := ⟨c2656M,
  GhostNGram.check_neverHalts c2656M c2656S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2656t_closed)⟩
noncomputable def c2657M : Machine 4 := unpackMachine4 9537815487
noncomputable def c2657t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc0f03cbc0300c400030f000d
noncomputable def c2657S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c2657t⟩
theorem c2657t_closed : every (GhostNGram.checkLocal c2657M c2657S 1) c2657t.values = true := by
  decide +kernel
noncomputable def c2657 : VerifiedNonhalting4 := ⟨c2657M,
  GhostNGram.check_neverHalts c2657M c2657S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2657t_closed)⟩
noncomputable def c2658M : Machine 4 := unpackMachine4 9537823487
noncomputable def c2658t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc0f03cbc0300c400030f000d
noncomputable def c2658S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c2658t⟩
theorem c2658t_closed : every (GhostNGram.checkLocal c2658M c2658S 1) c2658t.values = true := by
  decide +kernel
noncomputable def c2658 : VerifiedNonhalting4 := ⟨c2658M,
  GhostNGram.check_neverHalts c2658M c2658S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2658t_closed)⟩
noncomputable def c2659M : Machine 4 := unpackMachine4 9537831487
noncomputable def c2659t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0f00c80f2f00c0310000c0030f000d
noncomputable def c2659S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c2659t⟩
theorem c2659t_closed : every (GhostNGram.checkLocal c2659M c2659S 1) c2659t.values = true := by
  decide +kernel
noncomputable def c2659 : VerifiedNonhalting4 := ⟨c2659M,
  GhostNGram.check_neverHalts c2659M c2659S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2659t_closed)⟩
noncomputable def c2660M : Machine 4 := unpackMachine4 9537839487
noncomputable def c2660t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303c003f00c00d0000c3c00c40f2
noncomputable def c2660S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c2660t⟩
theorem c2660t_closed : every (GhostNGram.checkLocal c2660M c2660S 1) c2660t.values = true := by
  decide +kernel
noncomputable def c2660 : VerifiedNonhalting4 := ⟨c2660M,
  GhostNGram.check_neverHalts c2660M c2660S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2660t_closed)⟩
noncomputable def c2661M : Machine 4 := unpackMachine4 9537855487
noncomputable def c2661t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303c0f2f00c0310000c0030f003d
noncomputable def c2661S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c2661t⟩
theorem c2661t_closed : every (GhostNGram.checkLocal c2661M c2661S 1) c2661t.values = true := by
  decide +kernel
noncomputable def c2661 : VerifiedNonhalting4 := ⟨c2661M,
  GhostNGram.check_neverHalts c2661M c2661S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2661t_closed)⟩
noncomputable def c2662M : Machine 4 := unpackMachine4 9537871487
noncomputable def c2662t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc0ff03c0f230cbc32f00c03d30f4c3c0003c0000c7c3d
noncomputable def c2662S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2662t⟩
theorem c2662t_closed : every (GhostNGram.checkLocal c2662M c2662S 1) c2662t.values = true := by
  decide +kernel
noncomputable def c2662 : VerifiedNonhalting4 := ⟨c2662M,
  GhostNGram.check_neverHalts c2662M c2662S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2662t_closed)⟩
noncomputable def c2663M : Machine 4 := unpackMachine4 9537879487
noncomputable def c2663t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0f300fc03003c03d0000c3c00c40f2
noncomputable def c2663S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c2663t⟩
theorem c2663t_closed : every (GhostNGram.checkLocal c2663M c2663S 1) c2663t.values = true := by
  decide +kernel
noncomputable def c2663 : VerifiedNonhalting4 := ⟨c2663M,
  GhostNGram.check_neverHalts c2663M c2663S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2663t_closed)⟩
noncomputable def c2664M : Machine 4 := unpackMachine4 9537895487
noncomputable def c2664t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc0f3c3ff0303cbc03f30c0310cc4c3c00000c03cf003d
noncomputable def c2664S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2664t⟩
theorem c2664t_closed : every (GhostNGram.checkLocal c2664M c2664S 1) c2664t.values = true := by
  decide +kernel
noncomputable def c2664 : VerifiedNonhalting4 := ⟨c2664M,
  GhostNGram.check_neverHalts c2664M c2664S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2664t_closed)⟩
noncomputable def c2665M : Machine 4 := unpackMachine4 9537903487
noncomputable def c2665tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cf40fd0fc403d30f4ffc00c4f3c0000c3c33f00f1
noncomputable def c2665tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ccfff3fc0f3c3ff0ff30ffc30fcbc03fc0cc0f
noncomputable def c2665t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c2665tl c2665tr
noncomputable def c2665S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2665t⟩
theorem c2665tl_closed : every (GhostNGram.checkLocal c2665M c2665S 1) c2665tl.values = true := by
  decide +kernel
theorem c2665tr_closed : every (GhostNGram.checkLocal c2665M c2665S 1) c2665tr.values = true := by
  decide +kernel
theorem c2665t_closed : every (GhostNGram.checkLocal c2665M c2665S 1) c2665t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c2665tl c2665tr (by decide +kernel) c2665tl_closed c2665tr_closed
noncomputable def c2665 : VerifiedNonhalting4 := ⟨c2665M,
  GhostNGram.check_neverHalts c2665M c2665S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2665t_closed)⟩
noncomputable def c2666M : Machine 4 := unpackMachine4 9537911487
noncomputable def c2666t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc0f03cbc0300c400030f003d
noncomputable def c2666S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c2666t⟩
theorem c2666t_closed : every (GhostNGram.checkLocal c2666M c2666S 1) c2666t.values = true := by
  decide +kernel
noncomputable def c2666 : VerifiedNonhalting4 := ⟨c2666M,
  GhostNGram.check_neverHalts c2666M c2666S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2666t_closed)⟩
noncomputable def c2667M : Machine 4 := unpackMachine4 9537919487
noncomputable def c2667t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x303cf0f030c303fc0fcc3000c03d03c8f3c0000c3c00c7c03
noncomputable def c2667S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2667t⟩
theorem c2667t_closed : every (GhostNGram.checkLocal c2667M c2667S 1) c2667t.values = true := by
  decide +kernel
noncomputable def c2667 : VerifiedNonhalting4 := ⟨c2667M,
  GhostNGram.check_neverHalts c2667M c2667S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2667t_closed)⟩
noncomputable def c2668M : Machine 4 := unpackMachine4 10820967487
noncomputable def c2668t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc0f003bc0300c400030f00f2
noncomputable def c2668S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c2668t⟩
theorem c2668t_closed : every (GhostNGram.checkLocal c2668M c2668S 1) c2668t.values = true := by
  decide +kernel
noncomputable def c2668 : VerifiedNonhalting4 := ⟨c2668M,
  GhostNGram.check_neverHalts c2668M c2668S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2668t_closed)⟩
noncomputable def c2669M : Machine 4 := unpackMachine4 10824167487
noncomputable def c2669t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc0f003bc0300c400030f00f2
noncomputable def c2669S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c2669t⟩
theorem c2669t_closed : every (GhostNGram.checkLocal c2669M c2669S 1) c2669t.values = true := by
  decide +kernel
noncomputable def c2669 : VerifiedNonhalting4 := ⟨c2669M,
  GhostNGram.check_neverHalts c2669M c2669S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2669t_closed)⟩
noncomputable def c2670M : Machine 4 := unpackMachine4 10830567487
noncomputable def c2670t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303c003f00c0f20000c3c00c400e
noncomputable def c2670S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c2670t⟩
theorem c2670t_closed : every (GhostNGram.checkLocal c2670M c2670S 1) c2670t.values = true := by
  decide +kernel
noncomputable def c2670 : VerifiedNonhalting4 := ⟨c2670M,
  GhostNGram.check_neverHalts c2670M c2670S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2670t_closed)⟩
noncomputable def c2671M : Machine 4 := unpackMachine4 10836967487
noncomputable def c2671t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc0f003bc0300c400030f00f2
noncomputable def c2671S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c2671t⟩
theorem c2671t_closed : every (GhostNGram.checkLocal c2671M c2671S 1) c2671t.values = true := by
  decide +kernel
noncomputable def c2671 : VerifiedNonhalting4 := ⟨c2671M,
  GhostNGram.check_neverHalts c2671M c2671S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2671t_closed)⟩
noncomputable def c2672M : Machine 4 := unpackMachine4 10840167487
noncomputable def c2672t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc0f003bc0300c400030f00f2
noncomputable def c2672S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c2672t⟩
theorem c2672t_closed : every (GhostNGram.checkLocal c2672M c2672S 1) c2672t.values = true := by
  decide +kernel
noncomputable def c2672 : VerifiedNonhalting4 := ⟨c2672M,
  GhostNGram.check_neverHalts c2672M c2672S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2672t_closed)⟩
noncomputable def c2673M : Machine 4 := unpackMachine4 10846567487
noncomputable def c2673t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303c003f00c0f20000c3c00c400e
noncomputable def c2673S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c2673t⟩
theorem c2673t_closed : every (GhostNGram.checkLocal c2673M c2673S 1) c2673t.values = true := by
  decide +kernel
noncomputable def c2673 : VerifiedNonhalting4 := ⟨c2673M,
  GhostNGram.check_neverHalts c2673M c2673S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2673t_closed)⟩
noncomputable def c2674M : Machine 4 := unpackMachine4 10868967487
noncomputable def c2674t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc0f3c3ff0300fbc03f30c0310cc4c3c00000c03cf00f2
noncomputable def c2674S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2674t⟩
theorem c2674t_closed : every (GhostNGram.checkLocal c2674M c2674S 1) c2674t.values = true := by
  decide +kernel
noncomputable def c2674 : VerifiedNonhalting4 := ⟨c2674M,
  GhostNGram.check_neverHalts c2674M c2674S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2674t_closed)⟩
noncomputable def c2675M : Machine 4 := unpackMachine4 10875367487
noncomputable def c2675t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc0f00fbc0300c400030f00f2
noncomputable def c2675S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c2675t⟩
theorem c2675t_closed : every (GhostNGram.checkLocal c2675M c2675S 1) c2675t.values = true := by
  decide +kernel
noncomputable def c2675 : VerifiedNonhalting4 := ⟨c2675M,
  GhostNGram.check_neverHalts c2675M c2675S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2675t_closed)⟩
noncomputable def c2676M : Machine 4 := unpackMachine4 10878567487
noncomputable def c2676t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x303cf0f030c303fc0fcc3000c0f200f8f3c0000c3c00c7c03
noncomputable def c2676S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2676t⟩
theorem c2676t_closed : every (GhostNGram.checkLocal c2676M c2676S 1) c2676t.values = true := by
  decide +kernel
noncomputable def c2676 : VerifiedNonhalting4 := ⟨c2676M,
  GhostNGram.check_neverHalts c2676M c2676S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2676t_closed)⟩
noncomputable def c2677M : Machine 4 := unpackMachine4 14657815487
noncomputable def c2677t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f30fcc0330340f2f00cc3c00c7c000000c0000f000d
noncomputable def c2677S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c2677t⟩
theorem c2677t_closed : every (GhostNGram.checkLocal c2677M c2677S 1) c2677t.values = true := by
  decide +kernel
noncomputable def c2677 : VerifiedNonhalting4 := ⟨c2677M,
  GhostNGram.check_neverHalts c2677M c2677S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2677t_closed)⟩
noncomputable def c2678M : Machine 4 := unpackMachine4 14657823487
noncomputable def c2678t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3f30340f2f00c0310003c0030f000d
noncomputable def c2678S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c2678t⟩
theorem c2678t_closed : every (GhostNGram.checkLocal c2678M c2678S 1) c2678t.values = true := by
  decide +kernel
noncomputable def c2678 : VerifiedNonhalting4 := ⟨c2678M,
  GhostNGram.check_neverHalts c2678M c2678S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2678t_closed)⟩
noncomputable def c2679M : Machine 4 := unpackMachine4 14657895487
noncomputable def c2679t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3f30f40f2f00c0fc0003c0030f0031
noncomputable def c2679S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c2679t⟩
theorem c2679t_closed : every (GhostNGram.checkLocal c2679M c2679S 1) c2679t.values = true := by
  decide +kernel
noncomputable def c2679 : VerifiedNonhalting4 := ⟨c2679M,
  GhostNGram.check_neverHalts c2679M c2679S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2679t_closed)⟩
noncomputable def c2680M : Machine 4 := unpackMachine4 14657903487
noncomputable def c2680tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30f7c3dfff00310fc4cfcf3f0c3c0003c00f0f0ffc
noncomputable def c2680tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3ffffff00cc3ff0ffffd03c83fd33f7cfd3ff43f2
noncomputable def c2680t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c2680tl c2680tr
noncomputable def c2680S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2680t⟩
theorem c2680tl_closed : every (GhostNGram.checkLocal c2680M c2680S 1) c2680tl.values = true := by
  decide +kernel
theorem c2680tr_closed : every (GhostNGram.checkLocal c2680M c2680S 1) c2680tr.values = true := by
  decide +kernel
theorem c2680t_closed : every (GhostNGram.checkLocal c2680M c2680S 1) c2680t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c2680tl c2680tr (by decide +kernel) c2680tl_closed c2680tr_closed
noncomputable def c2680 : VerifiedNonhalting4 := ⟨c2680M,
  GhostNGram.check_neverHalts c2680M c2680S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2680t_closed)⟩
noncomputable def c2681M : Machine 4 := unpackMachine4 15956967487
noncomputable def c2681tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fc7ff1fcc4cf1f3c4f3c00c4c3c00003000cf3c31
noncomputable def c2681tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcfcf3f3f0ffc330fff03330cfce33383cef00fcc3
noncomputable def c2681t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c2681tl c2681tr
noncomputable def c2681S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2681t⟩
theorem c2681tl_closed : every (GhostNGram.checkLocal c2681M c2681S 1) c2681tl.values = true := by
  decide +kernel
theorem c2681tr_closed : every (GhostNGram.checkLocal c2681M c2681S 1) c2681tr.values = true := by
  decide +kernel
theorem c2681t_closed : every (GhostNGram.checkLocal c2681M c2681S 1) c2681t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c2681tl c2681tr (by decide +kernel) c2681tl_closed c2681tr_closed
noncomputable def c2681 : VerifiedNonhalting4 := ⟨c2681M,
  GhostNGram.check_neverHalts c2681M c2681S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2681t_closed)⟩
noncomputable def c2682M : Machine 4 := unpackMachine4 17217815487
noncomputable def c2682t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0fc03f30fcc03f0c80f2f00fc0d00c4c0d30f0000f00003cf0f0c32
noncomputable def c2682S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2682t⟩
theorem c2682t_closed : every (GhostNGram.checkLocal c2682M c2682S 1) c2682t.values = true := by
  decide +kernel
noncomputable def c2682 : VerifiedNonhalting4 := ⟨c2682M,
  GhostNGram.check_neverHalts c2682M c2682S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2682t_closed)⟩
noncomputable def c2683M : Machine 4 := unpackMachine4 17217823487
noncomputable def c2683t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30ffc3ff0c80f2f00c00d3034c3c0003c0000c7c0d
noncomputable def c2683S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2683t⟩
theorem c2683t_closed : every (GhostNGram.checkLocal c2683M c2683S 1) c2683t.values = true := by
  decide +kernel
noncomputable def c2683 : VerifiedNonhalting4 := ⟨c2683M,
  GhostNGram.check_neverHalts c2683M c2683S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2683t_closed)⟩
noncomputable def c2684M : Machine 4 := unpackMachine4 17217895487
noncomputable def c2684t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30ffc3f03cbc3df0cbc0300c4cfcf3f0c3c0003c0003f0c3d
noncomputable def c2684S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2684t⟩
theorem c2684t_closed : every (GhostNGram.checkLocal c2684M c2684S 1) c2684t.values = true := by
  decide +kernel
noncomputable def c2684 : VerifiedNonhalting4 := ⟨c2684M,
  GhostNGram.check_neverHalts c2684M c2684S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2684t_closed)⟩
noncomputable def c2685M : Machine 4 := unpackMachine4 21057767487
noncomputable def c2685t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc3f03cbc0303f000030f0031
noncomputable def c2685S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c2685t⟩
theorem c2685t_closed : every (GhostNGram.checkLocal c2685M c2685S 1) c2685t.values = true := by
  decide +kernel
noncomputable def c2685 : VerifiedNonhalting4 := ⟨c2685M,
  GhostNGram.check_neverHalts c2685M c2685S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2685t_closed)⟩
noncomputable def c2686M : Machine 4 := unpackMachine4 22337783487
noncomputable def c2686t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fc0f2f00c00d0000c3c00c40cd
noncomputable def c2686S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c2686t⟩
theorem c2686t_closed : every (GhostNGram.checkLocal c2686M c2686S 1) c2686t.values = true := by
  decide +kernel
noncomputable def c2686 : VerifiedNonhalting4 := ⟨c2686M,
  GhostNGram.check_neverHalts c2686M c2686S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2686t_closed)⟩
noncomputable def c2687M : Machine 4 := unpackMachine4 22337815487
noncomputable def c2687t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30fcf3ff00ff03f30c0310334c3c00003003cf00f2
noncomputable def c2687S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2687t⟩
theorem c2687t_closed : every (GhostNGram.checkLocal c2687M c2687S 1) c2687t.values = true := by
  decide +kernel
noncomputable def c2687 : VerifiedNonhalting4 := ⟨c2687M,
  GhostNGram.check_neverHalts c2687M c2687S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2687t_closed)⟩
noncomputable def c2688M : Machine 4 := unpackMachine4 22337823487
noncomputable def c2688t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30fcf3ff00ff03f30c3310334f3c0000c3c00c40f2
noncomputable def c2688S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2688t⟩
theorem c2688t_closed : every (GhostNGram.checkLocal c2688M c2688S 1) c2688t.values = true := by
  decide +kernel
noncomputable def c2688 : VerifiedNonhalting4 := ⟨c2688M,
  GhostNGram.check_neverHalts c2688M c2688S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2688t_closed)⟩
noncomputable def c2689M : Machine 4 := unpackMachine4 22337831487
noncomputable def c2689tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30d3cf00310034cc00000c003c00c3c
noncomputable def c2689tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cffcc330ffc0300c833203cbf03
noncomputable def c2689t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c2689tl c2689tr
noncomputable def c2689S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2689t⟩
theorem c2689tl_closed : every (GhostNGram.checkLocal c2689M c2689S 1) c2689tl.values = true := by
  decide +kernel
theorem c2689tr_closed : every (GhostNGram.checkLocal c2689M c2689S 1) c2689tr.values = true := by
  decide +kernel
theorem c2689t_closed : every (GhostNGram.checkLocal c2689M c2689S 1) c2689t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c2689tl c2689tr (by decide +kernel) c2689tl_closed c2689tr_closed
noncomputable def c2689 : VerifiedNonhalting4 := ⟨c2689M,
  GhostNGram.check_neverHalts c2689M c2689S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2689t_closed)⟩
noncomputable def c2690M : Machine 4 := unpackMachine4 22337839487
noncomputable def c2690t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3f3cfff03f00c303f30c0cd03c8f3c0000c3c00c4003
noncomputable def c2690S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2690t⟩
theorem c2690t_closed : every (GhostNGram.checkLocal c2690M c2690S 1) c2690t.values = true := by
  decide +kernel
noncomputable def c2690 : VerifiedNonhalting4 := ⟨c2690M,
  GhostNGram.check_neverHalts c2690M c2690S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2690t_closed)⟩
noncomputable def c2691M : Machine 4 := unpackMachine4 22337855487
noncomputable def c2691t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc3f03cbc0300c400030f00fd
noncomputable def c2691S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c2691t⟩
theorem c2691t_closed : every (GhostNGram.checkLocal c2691M c2691S 1) c2691t.values = true := by
  decide +kernel
noncomputable def c2691 : VerifiedNonhalting4 := ⟨c2691M,
  GhostNGram.check_neverHalts c2691M c2691S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2691t_closed)⟩
noncomputable def c2692M : Machine 4 := unpackMachine4 22337879487
noncomputable def c2692t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc3f03cbc0300c400030f00fd
noncomputable def c2692S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c2692t⟩
theorem c2692t_closed : every (GhostNGram.checkLocal c2692M c2692S 1) c2692t.values = true := by
  decide +kernel
noncomputable def c2692 : VerifiedNonhalting4 := ⟨c2692M,
  GhostNGram.check_neverHalts c2692M c2692S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2692t_closed)⟩
noncomputable def c2693M : Machine 4 := unpackMachine4 22337895487
noncomputable def c2693t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30fcf3ff30fc03fc0ffc303f40310cc4c3c00003c03cf00f2
noncomputable def c2693S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2693t⟩
theorem c2693t_closed : every (GhostNGram.checkLocal c2693M c2693S 1) c2693t.values = true := by
  decide +kernel
noncomputable def c2693 : VerifiedNonhalting4 := ⟨c2693M,
  GhostNGram.check_neverHalts c2693M c2693S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2693t_closed)⟩
noncomputable def c2694M : Machine 4 := unpackMachine4 22337903487
noncomputable def c2694tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33f43f103f4ffc0000c3c33f0031
noncomputable def c2694tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffffc3ff3ffc033ff40f20fc8c3f
noncomputable def c2694t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c2694tl c2694tr
noncomputable def c2694S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2694t⟩
theorem c2694tl_closed : every (GhostNGram.checkLocal c2694M c2694S 1) c2694tl.values = true := by
  decide +kernel
theorem c2694tr_closed : every (GhostNGram.checkLocal c2694M c2694S 1) c2694tr.values = true := by
  decide +kernel
theorem c2694t_closed : every (GhostNGram.checkLocal c2694M c2694S 1) c2694t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c2694tl c2694tr (by decide +kernel) c2694tl_closed c2694tr_closed
noncomputable def c2694 : VerifiedNonhalting4 := ⟨c2694M,
  GhostNGram.check_neverHalts c2694M c2694S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2694t_closed)⟩
noncomputable def c2695M : Machine 4 := unpackMachine4 22337919487
noncomputable def c2695t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf3fff0cc3ff30c303fc0c3c3000c0fd03c8f3c0000c3c00c7c03
noncomputable def c2695S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2695t⟩
theorem c2695t_closed : every (GhostNGram.checkLocal c2695M c2695S 1) c2695t.values = true := by
  decide +kernel
noncomputable def c2695 : VerifiedNonhalting4 := ⟨c2695M,
  GhostNGram.check_neverHalts c2695M c2695S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2695t_closed)⟩
noncomputable def c2696M : Machine 4 := unpackMachine4 23636967487
noncomputable def c2696t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30fcf3ff00ff03f30c03103c8c3c00003003cf00ce
noncomputable def c2696S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2696t⟩
theorem c2696t_closed : every (GhostNGram.checkLocal c2696M c2696S 1) c2696t.values = true := by
  decide +kernel
noncomputable def c2696 : VerifiedNonhalting4 := ⟨c2696M,
  GhostNGram.check_neverHalts c2696M c2696S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2696t_closed)⟩
noncomputable def c2697M : Machine 4 := unpackMachine4 23640167487
noncomputable def c2697t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30fcf3ff00ff03f30c33103c8f3c0000c3c00c40ce
noncomputable def c2697S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2697t⟩
theorem c2697t_closed : every (GhostNGram.checkLocal c2697M c2697S 1) c2697t.values = true := by
  decide +kernel
noncomputable def c2697 : VerifiedNonhalting4 := ⟨c2697M,
  GhostNGram.check_neverHalts c2697M c2697S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2697t_closed)⟩
noncomputable def c2698M : Machine 4 := unpackMachine4 23668967487
noncomputable def c2698t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30fcf3ff30fc03fc0ffc303c80310cc4c3c00003c03cf00fe
noncomputable def c2698S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2698t⟩
theorem c2698t_closed : every (GhostNGram.checkLocal c2698M c2698S 1) c2698t.values = true := by
  decide +kernel
noncomputable def c2698 : VerifiedNonhalting4 := ⟨c2698M,
  GhostNGram.check_neverHalts c2698M c2698S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2698t_closed)⟩
noncomputable def c2699M : Machine 4 := unpackMachine4 724975487
noncomputable def c2699tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc31fcf00310cf0c3cf0f0f3cc303300fc03c0000030000c03cc0
noncomputable def c2699tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33cfcf3f0ccccef33bf3303c8f0dfc34c0d3cc7f31f0340ce
noncomputable def c2699t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15409) c2699tl c2699tr
noncomputable def c2699S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c2699t⟩
theorem c2699tl_closed : every (GhostNGram.checkLocal c2699M c2699S 1) c2699tl.values = true := by
  decide +kernel
theorem c2699tr_closed : every (GhostNGram.checkLocal c2699M c2699S 1) c2699tr.values = true := by
  decide +kernel
theorem c2699t_closed : every (GhostNGram.checkLocal c2699M c2699S 1) c2699t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15409) c2699tl c2699tr (by decide +kernel) c2699tl_closed c2699tr_closed
noncomputable def c2699 : VerifiedNonhalting4 := ⟨c2699M,
  GhostNGram.check_neverHalts c2699M c2699S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2699t_closed)⟩
noncomputable def c2700M : Machine 4 := unpackMachine4 728175487
noncomputable def c2700tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c3100c4c313cf0c3cf0f3f3cc303f000303c000003000cc03cc0
noncomputable def c2700tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfccfcf3f3380ce333bc33fc3430d3c34c0d3cc7f31f0340f2
noncomputable def c2700t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c2700tl c2700tr
noncomputable def c2700S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c2700t⟩
theorem c2700tl_closed : every (GhostNGram.checkLocal c2700M c2700S 1) c2700tl.values = true := by
  decide +kernel
theorem c2700tr_closed : every (GhostNGram.checkLocal c2700M c2700S 1) c2700tr.values = true := by
  decide +kernel
theorem c2700t_closed : every (GhostNGram.checkLocal c2700M c2700S 1) c2700t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c2700tl c2700tr (by decide +kernel) c2700tl_closed c2700tr_closed
noncomputable def c2700 : VerifiedNonhalting4 := ⟨c2700M,
  GhostNGram.check_neverHalts c2700M c2700S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2700t_closed)⟩
noncomputable def c2701M : Machine 4 := unpackMachine4 731375487
noncomputable def c2701tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc300f00fc000c0f00030000030003003300
noncomputable def c2701tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cc4c31f0c43313cf3f3cf300c3cf0f0031
noncomputable def c2701tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3264) c2701tll c2701tlr
noncomputable def c2701trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x380320cc80f20c34f0d0034c0df037f0d
noncomputable def c2701trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3cfccef0cff33fc380cef03830e3c38cce
noncomputable def c2701tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c2701trl c2701trr
noncomputable def c2701t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16177) c2701tl c2701tr
noncomputable def c2701S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c2701t⟩
theorem c2701tll_closed : every (GhostNGram.checkLocal c2701M c2701S 1) c2701tll.values = true := by
  decide +kernel
theorem c2701tlr_closed : every (GhostNGram.checkLocal c2701M c2701S 1) c2701tlr.values = true := by
  decide +kernel
theorem c2701tl_closed : every (GhostNGram.checkLocal c2701M c2701S 1) c2701tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3264) c2701tll c2701tlr (by decide +kernel) c2701tll_closed c2701tlr_closed
theorem c2701trl_closed : every (GhostNGram.checkLocal c2701M c2701S 1) c2701trl.values = true := by
  decide +kernel
theorem c2701trr_closed : every (GhostNGram.checkLocal c2701M c2701S 1) c2701trr.values = true := by
  decide +kernel
theorem c2701tr_closed : every (GhostNGram.checkLocal c2701M c2701S 1) c2701tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c2701trl c2701trr (by decide +kernel) c2701trl_closed c2701trr_closed
theorem c2701t_closed : every (GhostNGram.checkLocal c2701M c2701S 1) c2701t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16177) c2701tl c2701tr (by decide +kernel) c2701tl_closed c2701tr_closed
noncomputable def c2701 : VerifiedNonhalting4 := ⟨c2701M,
  GhostNGram.check_neverHalts c2701M c2701S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2701t_closed)⟩
noncomputable def c2702M : Machine 4 := unpackMachine4 705815487
noncomputable def c2702t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc33f0ccc0df0340f230f3c3c0003c0000f0031
noncomputable def c2702S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2702t⟩
theorem c2702t_closed : every (GhostNGram.checkLocal c2702M c2702S 1) c2702t.values = true := by
  decide +kernel
noncomputable def c2702 : VerifiedNonhalting4 := ⟨c2702M,
  GhostNGram.check_neverHalts c2702M c2702S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2702t_closed)⟩
noncomputable def c2703M : Machine 4 := unpackMachine4 705823487
noncomputable def c2703t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c333037c0d03c80310003c0030f000d
noncomputable def c2703S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2703t⟩
theorem c2703t_closed : every (GhostNGram.checkLocal c2703M c2703S 1) c2703t.values = true := by
  decide +kernel
noncomputable def c2703 : VerifiedNonhalting4 := ⟨c2703M,
  GhostNGram.check_neverHalts c2703M c2703S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2703t_closed)⟩
noncomputable def c2704M : Machine 4 := unpackMachine4 725031487
noncomputable def c2704t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30cfc3330380f2003bc0e3037c3c00c403c0003c0030f3c0d
noncomputable def c2704S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2704t⟩
theorem c2704t_closed : every (GhostNGram.checkLocal c2704M c2704S 1) c2704t.values = true := by
  decide +kernel
noncomputable def c2704 : VerifiedNonhalting4 := ⟨c2704M,
  GhostNGram.check_neverHalts c2704M c2704S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2704t_closed)⟩
noncomputable def c2705M : Machine 4 := unpackMachine4 728231487
noncomputable def c2705t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf03bc33003803203c8c0e30340310037c000000c0030f3c0d
noncomputable def c2705S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2705t⟩
theorem c2705t_closed : every (GhostNGram.checkLocal c2705M c2705S 1) c2705t.values = true := by
  decide +kernel
noncomputable def c2705 : VerifiedNonhalting4 := ⟨c2705M,
  GhostNGram.check_neverHalts c2705M c2705S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2705t_closed)⟩
noncomputable def c2706M : Machine 4 := unpackMachine4 760231487
noncomputable def c2706tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x34f00d0f0f3f0c00c0f00031fcc03fc000cc03f0000000030000f00030c0
noncomputable def c2706tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xfc333cccc3c3e003c8303e3c0cc0032030c8f30d3f034030d003340332
noncomputable def c2706t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3085) c2706tl c2706tr
noncomputable def c2706S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xccc00), (unpackWindows 3 3 2 0xf0c0), c2706t⟩
theorem c2706tl_closed : every (GhostNGram.checkLocal c2706M c2706S 2) c2706tl.values = true := by
  decide +kernel
theorem c2706tr_closed : every (GhostNGram.checkLocal c2706M c2706S 2) c2706tr.values = true := by
  decide +kernel
theorem c2706t_closed : every (GhostNGram.checkLocal c2706M c2706S 2) c2706t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3085) c2706tl c2706tr (by decide +kernel) c2706tl_closed c2706tr_closed
noncomputable def c2706 : VerifiedNonhalting4 := ⟨c2706M,
  GhostNGram.check_neverHalts c2706M c2706S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2706t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part076
