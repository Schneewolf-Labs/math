import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part083
noncomputable def c106M : Machine 4 := unpackMachine4 14147079427
noncomputable def c106tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3037c0df3f0031c0c40fcc3f0c3c0003c00f0f0cfc
noncomputable def c106tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ffffffff0c3ffcffc3c3cf0fcf2c3c8cf2c00cfc3
noncomputable def c106t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c106tl c106tr
noncomputable def c106S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c106t⟩
theorem c106tl_closed : every (GhostNGram.checkLocal c106M c106S 1) c106tl.values = true := by
  decide +kernel
theorem c106tr_closed : every (GhostNGram.checkLocal c106M c106S 1) c106tr.values = true := by
  decide +kernel
theorem c106t_closed : every (GhostNGram.checkLocal c106M c106S 1) c106t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c106tl c106tr (by decide +kernel) c106tl_closed c106tr_closed
noncomputable def c106 : VerifiedNonhalting4 := ⟨c106M,
  GhostNGram.check_neverHalts c106M c106S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c106t_closed)⟩
noncomputable def c107M : Machine 4 := unpackMachine4 20547079427
noncomputable def c107tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x33060bb7fcc831e2edff300040045c9c00113d1727000076f3d20fe6a000142008c8002a94000000004033060000100466a000142008cde7aa94
noncomputable def c107tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x63dfdbcdff1ffc8002af4cc19dbcdff20c7f6f37fc7bfe017737119af6f35687bde2edff320cf805dcdc63fe01773719fc8002af4
noncomputable def c107tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1715717504972) c107tll c107tlr
noncomputable def c107trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x4f4538202320176f09ffc800a855023379aa1540000045382fe60000bac408c800a85500000008a040005e7a2814660000bac59fc800a855
noncomputable def c107trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x7bfe2ede79c0040bb79e7833e2ede79d8ff8bb79e7466000018aff98000062b7ff20176f0800008a74030001a29d00d19876f362b
noncomputable def c107tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1785767254978) c107trl c107trr
noncomputable def c107t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2128146806780) c107tl c107tr
noncomputable def c107S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0xbb79e85dbf6f39e8a01140010000), (unpackWindows 14 3 5 0x1effb1ff833effe59fc8119fe608cc1ef7b1ef831f98300040000), c107t⟩
theorem c107tll_closed : every (GhostNGram.checkLocal c107M c107S 2) c107tll.values = true := by
  decide +kernel
theorem c107tlr_closed : every (GhostNGram.checkLocal c107M c107S 2) c107tlr.values = true := by
  decide +kernel
theorem c107tl_closed : every (GhostNGram.checkLocal c107M c107S 2) c107tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1715717504972) c107tll c107tlr (by decide +kernel) c107tll_closed c107tlr_closed
theorem c107trl_closed : every (GhostNGram.checkLocal c107M c107S 2) c107trl.values = true := by
  decide +kernel
theorem c107trr_closed : every (GhostNGram.checkLocal c107M c107S 2) c107trr.values = true := by
  decide +kernel
theorem c107tr_closed : every (GhostNGram.checkLocal c107M c107S 2) c107tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1785767254978) c107trl c107trr (by decide +kernel) c107trl_closed c107trr_closed
theorem c107t_closed : every (GhostNGram.checkLocal c107M c107S 2) c107t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2128146806780) c107tl c107tr (by decide +kernel) c107tl_closed c107tr_closed
noncomputable def c107 : VerifiedNonhalting4 := ⟨c107M,
  GhostNGram.check_neverHalts c107M c107S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c107t_closed)⟩
noncomputable def c108M : Machine 4 := unpackMachine4 24387079427
noncomputable def c108tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc70313ff03fccff3ffc33f00fcc3f0c3c0003c00f0f3cfc
noncomputable def c108tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ffffff0ffcfc3ff0f3ff0f0fcf2c00f0f2f0340f233cb3c3
noncomputable def c108t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c108tl c108tr
noncomputable def c108S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c108t⟩
theorem c108tl_closed : every (GhostNGram.checkLocal c108M c108S 1) c108tl.values = true := by
  decide +kernel
theorem c108tr_closed : every (GhostNGram.checkLocal c108M c108S 1) c108tr.values = true := by
  decide +kernel
theorem c108t_closed : every (GhostNGram.checkLocal c108M c108S 1) c108t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c108tl c108tr (by decide +kernel) c108tl_closed c108tr_closed
noncomputable def c108 : VerifiedNonhalting4 := ⟨c108M,
  GhostNGram.check_neverHalts c108M c108S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c108t_closed)⟩
noncomputable def c109M : Machine 4 := unpackMachine4 67095427
noncomputable def c109t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf20f0c0310034c0d00f0c3c0000c00f0000fc
noncomputable def c109S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c109t⟩
theorem c109t_closed : every (GhostNGram.checkLocal c109M c109S 1) c109t.values = true := by
  decide +kernel
noncomputable def c109 : VerifiedNonhalting4 := ⟨c109M,
  GhostNGram.check_neverHalts c109M c109S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c109t_closed)⟩
noncomputable def c110M : Machine 4 := unpackMachine4 67103427
noncomputable def c110t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c30034c0d03c80fc0003c0030f0031
noncomputable def c110S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c110t⟩
theorem c110t_closed : every (GhostNGram.checkLocal c110M c110S 1) c110t.values = true := by
  decide +kernel
noncomputable def c110 : VerifiedNonhalting4 := ⟨c110M,
  GhostNGram.check_neverHalts c110M c110S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c110t_closed)⟩
noncomputable def c111M : Machine 4 := unpackMachine4 70311427
noncomputable def c111t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c330340f200380fc0003c0030f0031
noncomputable def c111S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c111t⟩
theorem c111t_closed : every (GhostNGram.checkLocal c111M c111S 1) c111t.values = true := by
  decide +kernel
noncomputable def c111 : VerifiedNonhalting4 := ⟨c111M,
  GhostNGram.check_neverHalts c111M c111S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c111t_closed)⟩
noncomputable def c112M : Machine 4 := unpackMachine4 73511427
noncomputable def c112t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c330340f200380fc0003c0030f0031
noncomputable def c112S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c112t⟩
theorem c112t_closed : every (GhostNGram.checkLocal c112M c112S 1) c112t.values = true := by
  decide +kernel
noncomputable def c112 : VerifiedNonhalting4 := ⟨c112M,
  GhostNGram.check_neverHalts c112M c112S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c112t_closed)⟩
noncomputable def c113M : Machine 4 := unpackMachine4 76711427
noncomputable def c113t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30c3c303c8c0d00c800e00c4c3c03f3c000000c0000f000d
noncomputable def c113S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c113t⟩
theorem c113t_closed : every (GhostNGram.checkLocal c113M c113S 1) c113t.values = true := by
  decide +kernel
noncomputable def c113 : VerifiedNonhalting4 := ⟨c113M,
  GhostNGram.check_neverHalts c113M c113S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c113t_closed)⟩
noncomputable def c114M : Machine 4 := unpackMachine4 79911427
noncomputable def c114t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0c0f2003800303f00310003c0030f0c0d
noncomputable def c114S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c114t⟩
theorem c114t_closed : every (GhostNGram.checkLocal c114M c114S 1) c114t.values = true := by
  decide +kernel
noncomputable def c114 : VerifiedNonhalting4 := ⟨c114M,
  GhostNGram.check_neverHalts c114M c114S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c114t_closed)⟩
noncomputable def c115M : Machine 4 := unpackMachine4 86311427
noncomputable def c115t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c330340f200380fc0003c0030f0031
noncomputable def c115S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c115t⟩
theorem c115t_closed : every (GhostNGram.checkLocal c115M c115S 1) c115t.values = true := by
  decide +kernel
noncomputable def c115 : VerifiedNonhalting4 := ⟨c115M,
  GhostNGram.check_neverHalts c115M c115S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c115t_closed)⟩
noncomputable def c116M : Machine 4 := unpackMachine4 89511427
noncomputable def c116t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c330340f200380fc0003c0030f0031
noncomputable def c116S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c116t⟩
theorem c116t_closed : every (GhostNGram.checkLocal c116M c116S 1) c116t.values = true := by
  decide +kernel
noncomputable def c116 : VerifiedNonhalting4 := ⟨c116M,
  GhostNGram.check_neverHalts c116M c116S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c116t_closed)⟩
noncomputable def c117M : Machine 4 := unpackMachine4 92711427
noncomputable def c117t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30c3c303c8c0d00c800e00c4c3c03f3c000000c0000f000d
noncomputable def c117S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c117t⟩
theorem c117t_closed : every (GhostNGram.checkLocal c117M c117S 1) c117t.values = true := by
  decide +kernel
noncomputable def c117 : VerifiedNonhalting4 := ⟨c117M,
  GhostNGram.check_neverHalts c117M c117S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c117t_closed)⟩
noncomputable def c118M : Machine 4 := unpackMachine4 95911427
noncomputable def c118t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0c0f2003800303f00310003c0030f0c0d
noncomputable def c118S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c118t⟩
theorem c118t_closed : every (GhostNGram.checkLocal c118M c118S 1) c118t.values = true := by
  decide +kernel
noncomputable def c118 : VerifiedNonhalting4 := ⟨c118M,
  GhostNGram.check_neverHalts c118M c118S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c118t_closed)⟩
noncomputable def c119M : Machine 4 := unpackMachine4 102311427
noncomputable def c119t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30c3c303c8c0d00c803e00c4c3c03f3c000000c0000f000d
noncomputable def c119S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c119t⟩
theorem c119t_closed : every (GhostNGram.checkLocal c119M c119S 1) c119t.values = true := by
  decide +kernel
noncomputable def c119 : VerifiedNonhalting4 := ⟨c119M,
  GhostNGram.check_neverHalts c119M c119S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c119t_closed)⟩
noncomputable def c120M : Machine 4 := unpackMachine4 105511427
noncomputable def c120t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfe0f0cc0d03c803e03f00310003c0030f0c31
noncomputable def c120S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c120t⟩
theorem c120t_closed : every (GhostNGram.checkLocal c120M c120S 1) c120t.values = true := by
  decide +kernel
noncomputable def c120 : VerifiedNonhalting4 := ⟨c120M,
  GhostNGram.check_neverHalts c120M c120S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c120t_closed)⟩
noncomputable def c121M : Machine 4 := unpackMachine4 118311427
noncomputable def c121t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c303c803e30340310cc4f0d3cf3cc030f3f000003c0003000fc
noncomputable def c121S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c121t⟩
theorem c121t_closed : every (GhostNGram.checkLocal c121M c121S 1) c121t.values = true := by
  decide +kernel
noncomputable def c121 : VerifiedNonhalting4 := ⟨c121M,
  GhostNGram.check_neverHalts c121M c121S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c121t_closed)⟩
noncomputable def c122M : Machine 4 := unpackMachine4 121511427
noncomputable def c122tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c30f3cc03f03fc03c03f000000c00f000cc0
noncomputable def c122tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc43fc3ff3ffc03f0cfc0cf0f3cfcf3cfc
noncomputable def c122tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15420) c122tll c122tlr
noncomputable def c122trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc80cd3337ccd0c34f0d0034c0df037f0d
noncomputable def c122trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0cf3efcf80c330fbc3e03c83f200f833e
noncomputable def c122tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c122trl c122trr
noncomputable def c122t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c122tl c122tr
noncomputable def c122S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c122t⟩
theorem c122tll_closed : every (GhostNGram.checkLocal c122M c122S 1) c122tll.values = true := by
  decide +kernel
theorem c122tlr_closed : every (GhostNGram.checkLocal c122M c122S 1) c122tlr.values = true := by
  decide +kernel
theorem c122tl_closed : every (GhostNGram.checkLocal c122M c122S 1) c122tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15420) c122tll c122tlr (by decide +kernel) c122tll_closed c122tlr_closed
theorem c122trl_closed : every (GhostNGram.checkLocal c122M c122S 1) c122trl.values = true := by
  decide +kernel
theorem c122trr_closed : every (GhostNGram.checkLocal c122M c122S 1) c122trr.values = true := by
  decide +kernel
theorem c122tr_closed : every (GhostNGram.checkLocal c122M c122S 1) c122tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c122trl c122trr (by decide +kernel) c122trl_closed c122trr_closed
theorem c122t_closed : every (GhostNGram.checkLocal c122M c122S 1) c122t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c122tl c122tr (by decide +kernel) c122tl_closed c122tr_closed
noncomputable def c122 : VerifiedNonhalting4 := ⟨c122M,
  GhostNGram.check_neverHalts c122M c122S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c122t_closed)⟩
noncomputable def c123M : Machine 4 := unpackMachine4 124711427
noncomputable def c123t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c330340f200f80fc0003c0030f0031
noncomputable def c123S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c123t⟩
theorem c123t_closed : every (GhostNGram.checkLocal c123M c123S 1) c123t.values = true := by
  decide +kernel
noncomputable def c123 : VerifiedNonhalting4 := ⟨c123M,
  GhostNGram.check_neverHalts c123M c123S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c123t_closed)⟩
noncomputable def c124M : Machine 4 := unpackMachine4 127911427
noncomputable def c124t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30c3c303c8c0d00c803e00c4c3c03f3c000000c0000f000d
noncomputable def c124S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c124t⟩
theorem c124t_closed : every (GhostNGram.checkLocal c124M c124S 1) c124t.values = true := by
  decide +kernel
noncomputable def c124 : VerifiedNonhalting4 := ⟨c124M,
  GhostNGram.check_neverHalts c124M c124S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c124t_closed)⟩
noncomputable def c125M : Machine 4 := unpackMachine4 1347119427
noncomputable def c125t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf30340f20f0c0fc0003c0030f0031
noncomputable def c125S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c125t⟩
theorem c125t_closed : every (GhostNGram.checkLocal c125M c125S 1) c125t.values = true := by
  decide +kernel
noncomputable def c125 : VerifiedNonhalting4 := ⟨c125M,
  GhostNGram.check_neverHalts c125M c125S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c125t_closed)⟩
noncomputable def c126M : Machine 4 := unpackMachine4 2627119427
noncomputable def c126t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf30340f20f0c0fc0003c0030f0031
noncomputable def c126S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c126t⟩
theorem c126t_closed : every (GhostNGram.checkLocal c126M c126S 1) c126t.values = true := by
  decide +kernel
noncomputable def c126 : VerifiedNonhalting4 := ⟨c126M,
  GhostNGram.check_neverHalts c126M c126S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c126t_closed)⟩
noncomputable def c127M : Machine 4 := unpackMachine4 3907119427
noncomputable def c127t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf030c3c303c8c0d00c800300c4c3c03f3c000000c0000f000d
noncomputable def c127S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c127t⟩
theorem c127t_closed : every (GhostNGram.checkLocal c127M c127S 1) c127t.values = true := by
  decide +kernel
noncomputable def c127 : VerifiedNonhalting4 := ⟨c127M,
  GhostNGram.check_neverHalts c127M c127S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c127t_closed)⟩
noncomputable def c128M : Machine 4 := unpackMachine4 5187119427
noncomputable def c128t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c0f2000c3c303f00310003c0030f0c0d
noncomputable def c128S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c128t⟩
theorem c128t_closed : every (GhostNGram.checkLocal c128M c128S 1) c128t.values = true := by
  decide +kernel
noncomputable def c128 : VerifiedNonhalting4 := ⟨c128M,
  GhostNGram.check_neverHalts c128M c128S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c128t_closed)⟩
noncomputable def c129M : Machine 4 := unpackMachine4 7747119427
noncomputable def c129t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf30340f20f0c0fc0003c0030f0031
noncomputable def c129S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c129t⟩
theorem c129t_closed : every (GhostNGram.checkLocal c129M c129S 1) c129t.values = true := by
  decide +kernel
noncomputable def c129 : VerifiedNonhalting4 := ⟨c129M,
  GhostNGram.check_neverHalts c129M c129S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c129t_closed)⟩
noncomputable def c130M : Machine 4 := unpackMachine4 9027119427
noncomputable def c130t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf30340f20f0c0fc0003c0030f0031
noncomputable def c130S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c130t⟩
theorem c130t_closed : every (GhostNGram.checkLocal c130M c130S 1) c130t.values = true := by
  decide +kernel
noncomputable def c130 : VerifiedNonhalting4 := ⟨c130M,
  GhostNGram.check_neverHalts c130M c130S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c130t_closed)⟩
noncomputable def c131M : Machine 4 := unpackMachine4 10307119427
noncomputable def c131t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf030c3c303c8c0d00c800300c4c3c03f3c000000c0000f000d
noncomputable def c131S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c131t⟩
theorem c131t_closed : every (GhostNGram.checkLocal c131M c131S 1) c131t.values = true := by
  decide +kernel
noncomputable def c131 : VerifiedNonhalting4 := ⟨c131M,
  GhostNGram.check_neverHalts c131M c131S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c131t_closed)⟩
noncomputable def c132M : Machine 4 := unpackMachine4 11587119427
noncomputable def c132t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c0f2000c3c303f00310003c0030f0c0d
noncomputable def c132S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c132t⟩
theorem c132t_closed : every (GhostNGram.checkLocal c132M c132S 1) c132t.values = true := by
  decide +kernel
noncomputable def c132 : VerifiedNonhalting4 := ⟨c132M,
  GhostNGram.check_neverHalts c132M c132S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c132t_closed)⟩
noncomputable def c133M : Machine 4 := unpackMachine4 14147119427
noncomputable def c133t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0c03f30340f2000c0fc00c7c000000c0030f000d
noncomputable def c133S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c133t⟩
theorem c133t_closed : every (GhostNGram.checkLocal c133M c133S 1) c133t.values = true := by
  decide +kernel
noncomputable def c133 : VerifiedNonhalting4 := ⟨c133M,
  GhostNGram.check_neverHalts c133M c133S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c133t_closed)⟩
noncomputable def c134M : Machine 4 := unpackMachine4 20547119427
noncomputable def c134t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f03c83c330340310cc4f0d3cf3cc030f3f000003c0003000fc
noncomputable def c134S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c134t⟩
theorem c134t_closed : every (GhostNGram.checkLocal c134M c134S 1) c134t.values = true := by
  decide +kernel
noncomputable def c134 : VerifiedNonhalting4 := ⟨c134M,
  GhostNGram.check_neverHalts c134M c134S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c134t_closed)⟩
noncomputable def c135M : Machine 4 := unpackMachine4 21827119427
noncomputable def c135tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3c0f03fc030f00c00003c00fc03cc0
noncomputable def c135tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc4ffcfff3cfcfcf00fc33f03fc
noncomputable def c135tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3900) c135tll c135tlr
noncomputable def c135trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf20334ccdf334f0d03c4c0df037f0d
noncomputable def c135trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcfc33f3cfcc3f0c0c3c300ffc3f
noncomputable def c135tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c135trl c135trr
noncomputable def c135t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c135tl c135tr
noncomputable def c135S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c135t⟩
theorem c135tll_closed : every (GhostNGram.checkLocal c135M c135S 1) c135tll.values = true := by
  decide +kernel
theorem c135tlr_closed : every (GhostNGram.checkLocal c135M c135S 1) c135tlr.values = true := by
  decide +kernel
theorem c135tl_closed : every (GhostNGram.checkLocal c135M c135S 1) c135tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3900) c135tll c135tlr (by decide +kernel) c135tll_closed c135tlr_closed
theorem c135trl_closed : every (GhostNGram.checkLocal c135M c135S 1) c135trl.values = true := by
  decide +kernel
theorem c135trr_closed : every (GhostNGram.checkLocal c135M c135S 1) c135trr.values = true := by
  decide +kernel
theorem c135tr_closed : every (GhostNGram.checkLocal c135M c135S 1) c135tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c135trl c135trr (by decide +kernel) c135trl_closed c135trr_closed
theorem c135t_closed : every (GhostNGram.checkLocal c135M c135S 1) c135t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c135tl c135tr (by decide +kernel) c135tl_closed c135tr_closed
noncomputable def c135 : VerifiedNonhalting4 := ⟨c135M,
  GhostNGram.check_neverHalts c135M c135S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c135t_closed)⟩
noncomputable def c136M : Machine 4 := unpackMachine4 23107119427
noncomputable def c136t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f30340f20f0c0fc0003c0030f0031
noncomputable def c136S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c136t⟩
theorem c136t_closed : every (GhostNGram.checkLocal c136M c136S 1) c136t.values = true := by
  decide +kernel
noncomputable def c136 : VerifiedNonhalting4 := ⟨c136M,
  GhostNGram.check_neverHalts c136M c136S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c136t_closed)⟩
noncomputable def c137M : Machine 4 := unpackMachine4 24387119427
noncomputable def c137t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0c03f000cc0d03c80c300c4c3c03f3c000000c0000f000d
noncomputable def c137S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c137t⟩
theorem c137t_closed : every (GhostNGram.checkLocal c137M c137S 1) c137t.values = true := by
  decide +kernel
noncomputable def c137 : VerifiedNonhalting4 := ⟨c137M,
  GhostNGram.check_neverHalts c137M c137S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c137t_closed)⟩
noncomputable def c138M : Machine 4 := unpackMachine4 86343427
noncomputable def c138tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3cf300fc0ff03f000003c000c00cc0
noncomputable def c138tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffcf3f03fc3ff00fc0cf0f3cfcf0cfc
noncomputable def c138tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15420) c138tll c138tlr
noncomputable def c138trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33dffc4c3df0f7cf1f0c7f3133c4ff1
noncomputable def c138trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cfceff3bccefcf40f233383ce
noncomputable def c138tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3901) c138trl c138trr
noncomputable def c138t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 49) c138tl c138tr
noncomputable def c138S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c138t⟩
theorem c138tll_closed : every (GhostNGram.checkLocal c138M c138S 1) c138tll.values = true := by
  decide +kernel
theorem c138tlr_closed : every (GhostNGram.checkLocal c138M c138S 1) c138tlr.values = true := by
  decide +kernel
theorem c138tl_closed : every (GhostNGram.checkLocal c138M c138S 1) c138tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15420) c138tll c138tlr (by decide +kernel) c138tll_closed c138tlr_closed
theorem c138trl_closed : every (GhostNGram.checkLocal c138M c138S 1) c138trl.values = true := by
  decide +kernel
theorem c138trr_closed : every (GhostNGram.checkLocal c138M c138S 1) c138trr.values = true := by
  decide +kernel
theorem c138tr_closed : every (GhostNGram.checkLocal c138M c138S 1) c138tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3901) c138trl c138trr (by decide +kernel) c138trl_closed c138trr_closed
theorem c138t_closed : every (GhostNGram.checkLocal c138M c138S 1) c138t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 49) c138tl c138tr (by decide +kernel) c138tl_closed c138tr_closed
noncomputable def c138 : VerifiedNonhalting4 := ⟨c138M,
  GhostNGram.check_neverHalts c138M c138S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c138t_closed)⟩
noncomputable def c139M : Machine 4 := unpackMachine4 89543427
noncomputable def c139tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cf0c3cf0f3cc00003c00fc03fc0
noncomputable def c139tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0c7ffc00c43fc03f0cfcf3f0ffc
noncomputable def c139tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16188) c139tll c139tlr
noncomputable def c139trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf4c3df0f4ff1fcc4cf1f3c7ff1
noncomputable def c139trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cfceff3bccefcf40f233383ce
noncomputable def c139tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3901) c139trl c139trr
noncomputable def c139t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c139tl c139tr
noncomputable def c139S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c139t⟩
theorem c139tll_closed : every (GhostNGram.checkLocal c139M c139S 1) c139tll.values = true := by
  decide +kernel
theorem c139tlr_closed : every (GhostNGram.checkLocal c139M c139S 1) c139tlr.values = true := by
  decide +kernel
theorem c139tl_closed : every (GhostNGram.checkLocal c139M c139S 1) c139tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16188) c139tll c139tlr (by decide +kernel) c139tll_closed c139tlr_closed
theorem c139trl_closed : every (GhostNGram.checkLocal c139M c139S 1) c139trl.values = true := by
  decide +kernel
theorem c139trr_closed : every (GhostNGram.checkLocal c139M c139S 1) c139trr.values = true := by
  decide +kernel
theorem c139tr_closed : every (GhostNGram.checkLocal c139M c139S 1) c139tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3901) c139trl c139trr (by decide +kernel) c139trl_closed c139trr_closed
theorem c139t_closed : every (GhostNGram.checkLocal c139M c139S 1) c139t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c139tl c139tr (by decide +kernel) c139tl_closed c139tr_closed
noncomputable def c139 : VerifiedNonhalting4 := ⟨c139M,
  GhostNGram.check_neverHalts c139M c139S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c139t_closed)⟩
noncomputable def c140M : Machine 4 := unpackMachine4 92743427
noncomputable def c140tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c3c0cf003c3f03fc030f3f003303c000000c003c03cc0
noncomputable def c140tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cc7f3100c4c31f0c43fc3ff0cfcfcf00fcf3f3ffc
noncomputable def c140tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3900) c140tll c140tlr
noncomputable def c140trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf200380323cf7f3d0cc8c3df0f7ff1f3c4ff100f433d
noncomputable def c140trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30c3c30f38fceff380ce3338f0ef03830efc3bcce
noncomputable def c140tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c140trl c140trr
noncomputable def c140t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3313) c140tl c140tr
noncomputable def c140S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c140t⟩
theorem c140tll_closed : every (GhostNGram.checkLocal c140M c140S 1) c140tll.values = true := by
  decide +kernel
theorem c140tlr_closed : every (GhostNGram.checkLocal c140M c140S 1) c140tlr.values = true := by
  decide +kernel
theorem c140tl_closed : every (GhostNGram.checkLocal c140M c140S 1) c140tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3900) c140tll c140tlr (by decide +kernel) c140tll_closed c140tlr_closed
theorem c140trl_closed : every (GhostNGram.checkLocal c140M c140S 1) c140trl.values = true := by
  decide +kernel
theorem c140trr_closed : every (GhostNGram.checkLocal c140M c140S 1) c140trr.values = true := by
  decide +kernel
theorem c140tr_closed : every (GhostNGram.checkLocal c140M c140S 1) c140tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c140trl c140trr (by decide +kernel) c140trl_closed c140trr_closed
theorem c140t_closed : every (GhostNGram.checkLocal c140M c140S 1) c140t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3313) c140tl c140tr (by decide +kernel) c140tl_closed c140tr_closed
noncomputable def c140 : VerifiedNonhalting4 := ⟨c140M,
  GhostNGram.check_neverHalts c140M c140S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c140t_closed)⟩
noncomputable def c141M : Machine 4 := unpackMachine4 118343427
noncomputable def c141tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xffc33f3cfc0ff3c3c0003c0030f00fc
noncomputable def c141tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0ccfef3fbc3d00c7c3130f40f2
noncomputable def c141t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c141tl c141tr
noncomputable def c141S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c141t⟩
theorem c141tl_closed : every (GhostNGram.checkLocal c141M c141S 1) c141tl.values = true := by
  decide +kernel
theorem c141tr_closed : every (GhostNGram.checkLocal c141M c141S 1) c141tr.values = true := by
  decide +kernel
theorem c141t_closed : every (GhostNGram.checkLocal c141M c141S 1) c141t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c141tl c141tr (by decide +kernel) c141tl_closed c141tr_closed
noncomputable def c141 : VerifiedNonhalting4 := ⟨c141M,
  GhostNGram.check_neverHalts c141M c141S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c141t_closed)⟩
noncomputable def c142M : Machine 4 := unpackMachine4 121543427
noncomputable def c142tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0f7c3130f40fc0003c0030f0031
noncomputable def c142tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0ccfef3fbffdf3f43fd3ff40f2
noncomputable def c142t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c142tl c142tr
noncomputable def c142S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c142t⟩
theorem c142tl_closed : every (GhostNGram.checkLocal c142M c142S 1) c142tl.values = true := by
  decide +kernel
theorem c142tr_closed : every (GhostNGram.checkLocal c142M c142S 1) c142tr.values = true := by
  decide +kernel
theorem c142t_closed : every (GhostNGram.checkLocal c142M c142S 1) c142t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c142tl c142tr (by decide +kernel) c142tl_closed c142tr_closed
noncomputable def c142 : VerifiedNonhalting4 := ⟨c142M,
  GhostNGram.check_neverHalts c142M c142S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c142t_closed)⟩
noncomputable def c143M : Machine 4 := unpackMachine4 124743427
noncomputable def c143tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffc00c7cfc0ff0ffcf0f00fc0003c0030f0cfc
noncomputable def c143tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0c3fe3ffbffe0fc8cfe30f7c3d03cbcfe
noncomputable def c143t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15409) c143tl c143tr
noncomputable def c143S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c143t⟩
theorem c143tl_closed : every (GhostNGram.checkLocal c143M c143S 1) c143tl.values = true := by
  decide +kernel
theorem c143tr_closed : every (GhostNGram.checkLocal c143M c143S 1) c143tr.values = true := by
  decide +kernel
theorem c143t_closed : every (GhostNGram.checkLocal c143M c143S 1) c143t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15409) c143tl c143tr (by decide +kernel) c143tl_closed c143tr_closed
noncomputable def c143 : VerifiedNonhalting4 := ⟨c143M,
  GhostNGram.check_neverHalts c143M c143S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c143t_closed)⟩
noncomputable def c144M : Machine 4 := unpackMachine4 2627151427
noncomputable def c144tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x30320c0f7303dc00f70031000f4c03d303f000fcc03f0303c00000f000cc0f00031
noncomputable def c144tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc33f30cfc033f33c30033cc0cf30f0c03c3c0f0f00f23c0c800f2303c833c3
noncomputable def c144t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208946) c144tl c144tr
noncomputable def c144S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 5 3 2 0x330ccc00), c144t⟩
theorem c144tl_closed : every (GhostNGram.checkLocal c144M c144S 2) c144tl.values = true := by
  decide +kernel
theorem c144tr_closed : every (GhostNGram.checkLocal c144M c144S 2) c144tr.values = true := by
  decide +kernel
theorem c144t_closed : every (GhostNGram.checkLocal c144M c144S 2) c144t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208946) c144tl c144tr (by decide +kernel) c144tl_closed c144tr_closed
noncomputable def c144 : VerifiedNonhalting4 := ⟨c144M,
  GhostNGram.check_neverHalts c144M c144S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c144t_closed)⟩
noncomputable def c145M : Machine 4 := unpackMachine4 5187151427
noncomputable def c145tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf2c3cb03130f7c3203f30fc0003c0030f0031
noncomputable def c145tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf3c0cf333c3cf3f0c00f000c3c3cf0f00f
noncomputable def c145t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c145tl c145tr
noncomputable def c145S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c145t⟩
theorem c145tl_closed : every (GhostNGram.checkLocal c145M c145S 1) c145tl.values = true := by
  decide +kernel
theorem c145tr_closed : every (GhostNGram.checkLocal c145M c145S 1) c145tr.values = true := by
  decide +kernel
theorem c145t_closed : every (GhostNGram.checkLocal c145M c145S 1) c145t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c145tl c145tr (by decide +kernel) c145tl_closed c145tr_closed
noncomputable def c145 : VerifiedNonhalting4 := ⟨c145M,
  GhostNGram.check_neverHalts c145M c145S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c145t_closed)⟩
noncomputable def c146M : Machine 4 := unpackMachine4 7747151427
noncomputable def c146tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3cf300fc0ff03f000003c000c00cc0
noncomputable def c146tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffcf3f03fc3ff00fc0cf0f3cfcf0cfc
noncomputable def c146tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15420) c146tll c146tlr
noncomputable def c146trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf2f0cbf3203c8f3d30f7c3d0cf7f3d
noncomputable def c146trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3c3cf3f3cccf3fcbff20f0fccf
noncomputable def c146tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c146trl c146trr
noncomputable def c146t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 49) c146tl c146tr
noncomputable def c146S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c146t⟩
theorem c146tll_closed : every (GhostNGram.checkLocal c146M c146S 1) c146tll.values = true := by
  decide +kernel
theorem c146tlr_closed : every (GhostNGram.checkLocal c146M c146S 1) c146tlr.values = true := by
  decide +kernel
theorem c146tl_closed : every (GhostNGram.checkLocal c146M c146S 1) c146tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15420) c146tll c146tlr (by decide +kernel) c146tll_closed c146tlr_closed
theorem c146trl_closed : every (GhostNGram.checkLocal c146M c146S 1) c146trl.values = true := by
  decide +kernel
theorem c146trr_closed : every (GhostNGram.checkLocal c146M c146S 1) c146trr.values = true := by
  decide +kernel
theorem c146tr_closed : every (GhostNGram.checkLocal c146M c146S 1) c146tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c146trl c146trr (by decide +kernel) c146trl_closed c146trr_closed
theorem c146t_closed : every (GhostNGram.checkLocal c146M c146S 1) c146t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 49) c146tl c146tr (by decide +kernel) c146tl_closed c146tr_closed
noncomputable def c146 : VerifiedNonhalting4 := ⟨c146M,
  GhostNGram.check_neverHalts c146M c146S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c146t_closed)⟩
noncomputable def c147M : Machine 4 := unpackMachine4 9027151427
noncomputable def c147tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cf0c3cf0f3cc00003c00fc03fc0
noncomputable def c147tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc7ffc00c43fc03f0cfcf3f0ffc
noncomputable def c147tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16188) c147tll c147tlr
noncomputable def c147trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33cbf3203cbf3df0f433d3cf7c32
noncomputable def c147trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3c3cf3f3cccf3fcbff20f0fccf
noncomputable def c147tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c147trl c147trr
noncomputable def c147t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c147tl c147tr
noncomputable def c147S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c147t⟩
theorem c147tll_closed : every (GhostNGram.checkLocal c147M c147S 1) c147tll.values = true := by
  decide +kernel
theorem c147tlr_closed : every (GhostNGram.checkLocal c147M c147S 1) c147tlr.values = true := by
  decide +kernel
theorem c147tl_closed : every (GhostNGram.checkLocal c147M c147S 1) c147tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16188) c147tll c147tlr (by decide +kernel) c147tll_closed c147tlr_closed
theorem c147trl_closed : every (GhostNGram.checkLocal c147M c147S 1) c147trl.values = true := by
  decide +kernel
theorem c147trr_closed : every (GhostNGram.checkLocal c147M c147S 1) c147trr.values = true := by
  decide +kernel
theorem c147tr_closed : every (GhostNGram.checkLocal c147M c147S 1) c147tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c147trl c147trr (by decide +kernel) c147trl_closed c147trr_closed
theorem c147t_closed : every (GhostNGram.checkLocal c147M c147S 1) c147t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c147tl c147tr (by decide +kernel) c147tl_closed c147tr_closed
noncomputable def c147 : VerifiedNonhalting4 := ⟨c147M,
  GhostNGram.check_neverHalts c147M c147S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c147t_closed)⟩
noncomputable def c148M : Machine 4 := unpackMachine4 11587151427
noncomputable def c148tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3cff00c3cf0f3f000003c000c03cc0
noncomputable def c148tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3dfff003130f43fc03f0cfcf3f0ffc
noncomputable def c148tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16188) c148tll c148tlr
noncomputable def c148trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfffc80030f0c0f2fcf7c32fccbcf2
noncomputable def c148trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3fccf3f3ff0ff03c30f3c3cccf
noncomputable def c148tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3087) c148trl c148trr
noncomputable def c148t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3901) c148tl c148tr
noncomputable def c148S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c148t⟩
theorem c148tll_closed : every (GhostNGram.checkLocal c148M c148S 1) c148tll.values = true := by
  decide +kernel
theorem c148tlr_closed : every (GhostNGram.checkLocal c148M c148S 1) c148tlr.values = true := by
  decide +kernel
theorem c148tl_closed : every (GhostNGram.checkLocal c148M c148S 1) c148tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16188) c148tll c148tlr (by decide +kernel) c148tll_closed c148tlr_closed
theorem c148trl_closed : every (GhostNGram.checkLocal c148M c148S 1) c148trl.values = true := by
  decide +kernel
theorem c148trr_closed : every (GhostNGram.checkLocal c148M c148S 1) c148trr.values = true := by
  decide +kernel
theorem c148tr_closed : every (GhostNGram.checkLocal c148M c148S 1) c148tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3087) c148trl c148trr (by decide +kernel) c148trl_closed c148trr_closed
theorem c148t_closed : every (GhostNGram.checkLocal c148M c148S 1) c148t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3901) c148tl c148tr (by decide +kernel) c148tl_closed c148tr_closed
noncomputable def c148 : VerifiedNonhalting4 := ⟨c148M,
  GhostNGram.check_neverHalts c148M c148S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c148t_closed)⟩
noncomputable def c149M : Machine 4 := unpackMachine4 15427151427
noncomputable def c149t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ffcfff0c80f20f0c03130f4c3c0003c0003f3c3d
noncomputable def c149S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c149t⟩
theorem c149t_closed : every (GhostNGram.checkLocal c149M c149S 1) c149t.values = true := by
  decide +kernel
noncomputable def c149 : VerifiedNonhalting4 := ⟨c149M,
  GhostNGram.check_neverHalts c149M c149S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c149t_closed)⟩
noncomputable def c150M : Machine 4 := unpackMachine4 20547151427
noncomputable def c150tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xffc33f3cfc0ff3c3c0003c0030f00fc
noncomputable def c150tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3fc3c333ffc3200c4c3df0f40f2
noncomputable def c150t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c150tl c150tr
noncomputable def c150S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c150t⟩
theorem c150tl_closed : every (GhostNGram.checkLocal c150M c150S 1) c150tl.values = true := by
  decide +kernel
theorem c150tr_closed : every (GhostNGram.checkLocal c150M c150S 1) c150tr.values = true := by
  decide +kernel
theorem c150t_closed : every (GhostNGram.checkLocal c150M c150S 1) c150t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c150tl c150tr (by decide +kernel) c150tl_closed c150tr_closed
noncomputable def c150 : VerifiedNonhalting4 := ⟨c150M,
  GhostNGram.check_neverHalts c150M c150S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c150t_closed)⟩
noncomputable def c151M : Machine 4 := unpackMachine4 70359427
noncomputable def c151tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc0f0003cc00f0c03c0c003300000000c000f0000f000
noncomputable def c151tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3d0c0c730313c0c40031003f300fc303f30031
noncomputable def c151tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208956) c151tll c151tlr
noncomputable def c151trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc0ce303c800cec033800f2300f4303dcc0f700f2
noncomputable def c151trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x333c3c0f0cc3c30cf0cf003cc3383003cc00c03c3
noncomputable def c151tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12494) c151trl c151trr
noncomputable def c151t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196669) c151tl c151tr
noncomputable def c151S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 6 3 2 0x3f30ccc00), c151t⟩
theorem c151tll_closed : every (GhostNGram.checkLocal c151M c151S 2) c151tll.values = true := by
  decide +kernel
theorem c151tlr_closed : every (GhostNGram.checkLocal c151M c151S 2) c151tlr.values = true := by
  decide +kernel
theorem c151tl_closed : every (GhostNGram.checkLocal c151M c151S 2) c151tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208956) c151tll c151tlr (by decide +kernel) c151tll_closed c151tlr_closed
theorem c151trl_closed : every (GhostNGram.checkLocal c151M c151S 2) c151trl.values = true := by
  decide +kernel
theorem c151trr_closed : every (GhostNGram.checkLocal c151M c151S 2) c151trr.values = true := by
  decide +kernel
theorem c151tr_closed : every (GhostNGram.checkLocal c151M c151S 2) c151tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12494) c151trl c151trr (by decide +kernel) c151trl_closed c151trr_closed
theorem c151t_closed : every (GhostNGram.checkLocal c151M c151S 2) c151t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196669) c151tl c151tr (by decide +kernel) c151tl_closed c151tr_closed
noncomputable def c151 : VerifiedNonhalting4 := ⟨c151M,
  GhostNGram.check_neverHalts c151M c151S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c151t_closed)⟩
noncomputable def c152M : Machine 4 := unpackMachine4 73559427
noncomputable def c152tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc03f3303c003f0f00000000c000f0000303c
noncomputable def c152tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x300f4003dc00f73031000c700310c0c4f031
noncomputable def c152tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49404) c152tll c152tlr
noncomputable def c152trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc33b00ce30338c0f2cc0f400f2c03c800ce
noncomputable def c152trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xccf0cc3c30cf0c03c30c00f30033c00f03c3
noncomputable def c152tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209102) c152trl c152trr
noncomputable def c152t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12349) c152tl c152tr
noncomputable def c152S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 6 3 2 0x3f30ccc00), c152t⟩
theorem c152tll_closed : every (GhostNGram.checkLocal c152M c152S 2) c152tll.values = true := by
  decide +kernel
theorem c152tlr_closed : every (GhostNGram.checkLocal c152M c152S 2) c152tlr.values = true := by
  decide +kernel
theorem c152tl_closed : every (GhostNGram.checkLocal c152M c152S 2) c152tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49404) c152tll c152tlr (by decide +kernel) c152tll_closed c152tlr_closed
theorem c152trl_closed : every (GhostNGram.checkLocal c152M c152S 2) c152trl.values = true := by
  decide +kernel
theorem c152trr_closed : every (GhostNGram.checkLocal c152M c152S 2) c152trr.values = true := by
  decide +kernel
theorem c152tr_closed : every (GhostNGram.checkLocal c152M c152S 2) c152tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209102) c152trl c152trr (by decide +kernel) c152trl_closed c152trr_closed
theorem c152t_closed : every (GhostNGram.checkLocal c152M c152S 2) c152t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12349) c152tl c152tr (by decide +kernel) c152tl_closed c152tr_closed
noncomputable def c152 : VerifiedNonhalting4 := ⟨c152M,
  GhostNGram.check_neverHalts c152M c152S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c152t_closed)⟩
noncomputable def c153M : Machine 4 := unpackMachine4 76759427
noncomputable def c153tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xfcc03f3003c0c0f3303c0c000f00000000c000f0000003c
noncomputable def c153tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcb003d0c0f7303dcc0c4f031000c700310c0c4003d
noncomputable def c153tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49404) c153tll c153tlr
noncomputable def c153trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc33800cec0338c0ce0003b000e003cb00f2303c8c00e
noncomputable def c153trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xccf0f03c330f0c33c3c030cc0c30c00cf0030030c03c3
noncomputable def c153tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209102) c153trl c153trr
noncomputable def c153t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196658) c153tl c153tr
noncomputable def c153S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 6 3 2 0x3f30ccc00), c153t⟩
theorem c153tll_closed : every (GhostNGram.checkLocal c153M c153S 2) c153tll.values = true := by
  decide +kernel
theorem c153tlr_closed : every (GhostNGram.checkLocal c153M c153S 2) c153tlr.values = true := by
  decide +kernel
theorem c153tl_closed : every (GhostNGram.checkLocal c153M c153S 2) c153tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49404) c153tll c153tlr (by decide +kernel) c153tll_closed c153tlr_closed
theorem c153trl_closed : every (GhostNGram.checkLocal c153M c153S 2) c153trl.values = true := by
  decide +kernel
theorem c153trr_closed : every (GhostNGram.checkLocal c153M c153S 2) c153trr.values = true := by
  decide +kernel
theorem c153tr_closed : every (GhostNGram.checkLocal c153M c153S 2) c153tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209102) c153trl c153trr (by decide +kernel) c153trl_closed c153trr_closed
theorem c153t_closed : every (GhostNGram.checkLocal c153M c153S 2) c153t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196658) c153tl c153tr (by decide +kernel) c153tl_closed c153tr_closed
noncomputable def c153 : VerifiedNonhalting4 := ⟨c153M,
  GhostNGram.check_neverHalts c153M c153S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c153t_closed)⟩
noncomputable def c154M : Machine 4 := unpackMachine4 86359427
noncomputable def c154tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc03cc00cf000fc00cc000f00000000c000f0000cc00
noncomputable def c154tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3330030c0cc300f0c03cc00c0c0f0c003300ccc03c0c0
noncomputable def c154tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49920) c154tlll c154tllr
noncomputable def c154tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcf0cc3cf30f03c3c300f3c03c0f3033cc03f300303c
noncomputable def c154tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf0c730313c0c40c31033f00031f0cf0333c003f03031
noncomputable def c154tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49980) c154tlrl c154tlrr
noncomputable def c154tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 249024) c154tll c154tlr
noncomputable def c154trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x330f4303dcc0f40c3d3ccc4c03d3f0c43331cccc7c03d
noncomputable def c154trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3033b333d003c800ce30cf7c33d0f0f73c3d00cf4333d
noncomputable def c154trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 248893) c154trll c154trlr
noncomputable def c154trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcf00f3ccecc00cf0033333bccce0c33b30ce033383cce
noncomputable def c154trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf0c3cc3cf30cfcc30c30f30c30cc0f33033cc0cf0c3
noncomputable def c154trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64515) c154trrl c154trrr
noncomputable def c154tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245966) c154trl c154trr
noncomputable def c154t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212017) c154tl c154tr
noncomputable def c154S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 6 3 2 0x3f30fc300), c154t⟩
theorem c154tlll_closed : every (GhostNGram.checkLocal c154M c154S 2) c154tlll.values = true := by
  decide +kernel
theorem c154tllr_closed : every (GhostNGram.checkLocal c154M c154S 2) c154tllr.values = true := by
  decide +kernel
theorem c154tll_closed : every (GhostNGram.checkLocal c154M c154S 2) c154tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49920) c154tlll c154tllr (by decide +kernel) c154tlll_closed c154tllr_closed
theorem c154tlrl_closed : every (GhostNGram.checkLocal c154M c154S 2) c154tlrl.values = true := by
  decide +kernel
theorem c154tlrr_closed : every (GhostNGram.checkLocal c154M c154S 2) c154tlrr.values = true := by
  decide +kernel
theorem c154tlr_closed : every (GhostNGram.checkLocal c154M c154S 2) c154tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49980) c154tlrl c154tlrr (by decide +kernel) c154tlrl_closed c154tlrr_closed
theorem c154tl_closed : every (GhostNGram.checkLocal c154M c154S 2) c154tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 249024) c154tll c154tlr (by decide +kernel) c154tll_closed c154tlr_closed
theorem c154trll_closed : every (GhostNGram.checkLocal c154M c154S 2) c154trll.values = true := by
  decide +kernel
theorem c154trlr_closed : every (GhostNGram.checkLocal c154M c154S 2) c154trlr.values = true := by
  decide +kernel
theorem c154trl_closed : every (GhostNGram.checkLocal c154M c154S 2) c154trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 248893) c154trll c154trlr (by decide +kernel) c154trll_closed c154trlr_closed
theorem c154trrl_closed : every (GhostNGram.checkLocal c154M c154S 2) c154trrl.values = true := by
  decide +kernel
theorem c154trrr_closed : every (GhostNGram.checkLocal c154M c154S 2) c154trrr.values = true := by
  decide +kernel
theorem c154trr_closed : every (GhostNGram.checkLocal c154M c154S 2) c154trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64515) c154trrl c154trrr (by decide +kernel) c154trrl_closed c154trrr_closed
theorem c154tr_closed : every (GhostNGram.checkLocal c154M c154S 2) c154tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245966) c154trl c154trr (by decide +kernel) c154trl_closed c154trr_closed
theorem c154t_closed : every (GhostNGram.checkLocal c154M c154S 2) c154t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212017) c154tl c154tr (by decide +kernel) c154tl_closed c154tr_closed
noncomputable def c154 : VerifiedNonhalting4 := ⟨c154M,
  GhostNGram.check_neverHalts c154M c154S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c154t_closed)⟩
noncomputable def c155M : Machine 4 := unpackMachine4 89559427
noncomputable def c155tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x303c30cf0c03ccf300fcc0f00f0f000cc303c00000000c000cc000f0c0
noncomputable def c155tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc03df00f7333100cc433313ccc43031cc0c40cfc0ccf000fc000c4f031
noncomputable def c155tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246588) c155tll c155tlr
noncomputable def c155trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x30cecc338c0ce033c800cef0338333dcccf4c33dcc0f4033df0cf400f2
noncomputable def c155trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xfcc300f0c3cc3cc30cf0c3cf30f30033c00c3cce3333bcccecf33830c3
noncomputable def c155tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3278) c155trl c155trr
noncomputable def c155t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12349) c155tl c155tr
noncomputable def c155S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 6 3 2 0x3f30fc300), c155t⟩
theorem c155tll_closed : every (GhostNGram.checkLocal c155M c155S 2) c155tll.values = true := by
  decide +kernel
theorem c155tlr_closed : every (GhostNGram.checkLocal c155M c155S 2) c155tlr.values = true := by
  decide +kernel
theorem c155tl_closed : every (GhostNGram.checkLocal c155M c155S 2) c155tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246588) c155tll c155tlr (by decide +kernel) c155tll_closed c155tlr_closed
theorem c155trl_closed : every (GhostNGram.checkLocal c155M c155S 2) c155trl.values = true := by
  decide +kernel
theorem c155trr_closed : every (GhostNGram.checkLocal c155M c155S 2) c155trr.values = true := by
  decide +kernel
theorem c155tr_closed : every (GhostNGram.checkLocal c155M c155S 2) c155tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3278) c155trl c155trr (by decide +kernel) c155trl_closed c155trr_closed
theorem c155t_closed : every (GhostNGram.checkLocal c155M c155S 2) c155t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12349) c155tl c155tr (by decide +kernel) c155tl_closed c155tr_closed
noncomputable def c155 : VerifiedNonhalting4 := ⟨c155M,
  GhostNGram.check_neverHalts c155M c155S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c155t_closed)⟩
noncomputable def c156M : Machine 4 := unpackMachine4 102359427
noncomputable def c156tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30c40fc00c4c3c0003000f003c3c
noncomputable def c156tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0fcfef00c0fe30f7c3d03c8cfe
noncomputable def c156t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15409) c156tl c156tr
noncomputable def c156S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c156t⟩
theorem c156tl_closed : every (GhostNGram.checkLocal c156M c156S 1) c156tl.values = true := by
  decide +kernel
theorem c156tr_closed : every (GhostNGram.checkLocal c156M c156S 1) c156tr.values = true := by
  decide +kernel
theorem c156t_closed : every (GhostNGram.checkLocal c156M c156S 1) c156t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15409) c156tl c156tr (by decide +kernel) c156tl_closed c156tr_closed
noncomputable def c156 : VerifiedNonhalting4 := ⟨c156M,
  GhostNGram.check_neverHalts c156M c156S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c156t_closed)⟩
noncomputable def c157M : Machine 4 := unpackMachine4 105559427
noncomputable def c157t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0fcfef00c0fef0f40f233fbc3100c4c3130f0000c003c0003f0c3d
noncomputable def c157S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c157t⟩
theorem c157t_closed : every (GhostNGram.checkLocal c157M c157S 1) c157t.values = true := by
  decide +kernel
noncomputable def c157 : VerifiedNonhalting4 := ⟨c157M,
  GhostNGram.check_neverHalts c157M c157S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c157t_closed)⟩
noncomputable def c158M : Machine 4 := unpackMachine4 118359427
noncomputable def c158tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcff0f3fcfc3f030fc3c3f003fcfc0f0303c3c0f0f00000003c000fc00000fc
noncomputable def c158tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f00300f0ff0fe0c3f8f0fe3c00cf03dfc0f7f031000c4f0310c0f400f2
noncomputable def c158t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259068) c158tl c158tr
noncomputable def c158S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0xfcf0c0), c158t⟩
theorem c158tl_closed : every (GhostNGram.checkLocal c158M c158S 2) c158tl.values = true := by
  decide +kernel
theorem c158tr_closed : every (GhostNGram.checkLocal c158M c158S 2) c158tr.values = true := by
  decide +kernel
theorem c158t_closed : every (GhostNGram.checkLocal c158M c158S 2) c158t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259068) c158tl c158tr (by decide +kernel) c158tl_closed c158tr_closed
noncomputable def c158 : VerifiedNonhalting4 := ⟨c158M,
  GhostNGram.check_neverHalts c158M c158S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c158t_closed)⟩
noncomputable def c159M : Machine 4 := unpackMachine4 124759427
noncomputable def c159tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3130c4ffcf3f03fcfff3c3c03f3c00000300030f0cfc
noncomputable def c159tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf00c3c30ff8ffefff80fe33f80f230f7c3d0fcbcfe
noncomputable def c159t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15409) c159tl c159tr
noncomputable def c159S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c159t⟩
theorem c159tl_closed : every (GhostNGram.checkLocal c159M c159S 1) c159tl.values = true := by
  decide +kernel
theorem c159tr_closed : every (GhostNGram.checkLocal c159M c159S 1) c159tr.values = true := by
  decide +kernel
theorem c159t_closed : every (GhostNGram.checkLocal c159M c159S 1) c159t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15409) c159tl c159tr (by decide +kernel) c159tl_closed c159tr_closed
noncomputable def c159 : VerifiedNonhalting4 := ⟨c159M,
  GhostNGram.check_neverHalts c159M c159S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c159t_closed)⟩
noncomputable def c160M : Machine 4 := unpackMachine4 67175427
noncomputable def c160t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cc3d03c80fc0003c0030f0031
noncomputable def c160S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c160t⟩
theorem c160t_closed : every (GhostNGram.checkLocal c160M c160S 1) c160t.values = true := by
  decide +kernel
noncomputable def c160 : VerifiedNonhalting4 := ⟨c160M,
  GhostNGram.check_neverHalts c160M c160S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c160t_closed)⟩
noncomputable def c161M : Machine 4 := unpackMachine4 67183427
noncomputable def c161tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffc00c7cfc0ff0ffcf0f00fc0003c0030f0cfc
noncomputable def c161tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f20f0cffdfff40f233f7cfd30f7c3d03f43fd
noncomputable def c161t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c161tl c161tr
noncomputable def c161S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c161t⟩
theorem c161tl_closed : every (GhostNGram.checkLocal c161M c161S 1) c161tl.values = true := by
  decide +kernel
theorem c161tr_closed : every (GhostNGram.checkLocal c161M c161S 1) c161tr.values = true := by
  decide +kernel
theorem c161t_closed : every (GhostNGram.checkLocal c161M c161S 1) c161t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c161tl c161tr (by decide +kernel) c161tl_closed c161tr_closed
noncomputable def c161 : VerifiedNonhalting4 := ⟨c161M,
  GhostNGram.check_neverHalts c161M c161S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c161t_closed)⟩
noncomputable def c162M : Machine 4 := unpackMachine4 70391427
noncomputable def c162t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3383c300f4c3d03c8c3c03f3c000000c0000f0031
noncomputable def c162S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c162t⟩
theorem c162t_closed : every (GhostNGram.checkLocal c162M c162S 1) c162t.values = true := by
  decide +kernel
noncomputable def c162 : VerifiedNonhalting4 := ⟨c162M,
  GhostNGram.check_neverHalts c162M c162S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c162t_closed)⟩
noncomputable def c163M : Machine 4 := unpackMachine4 73591427
noncomputable def c163t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0cc3d03c80ce03f00310003c0030f003d
noncomputable def c163S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c163t⟩
theorem c163t_closed : every (GhostNGram.checkLocal c163M c163S 1) c163t.values = true := by
  decide +kernel
noncomputable def c163 : VerifiedNonhalting4 := ⟨c163M,
  GhostNGram.check_neverHalts c163M c163S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c163t_closed)⟩
noncomputable def c164M : Machine 4 := unpackMachine4 76791427
noncomputable def c164t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c303380c303c8c3d00c800e00c4c3c03f3c000000c0000f003d
noncomputable def c164S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c164t⟩
theorem c164t_closed : every (GhostNGram.checkLocal c164M c164S 1) c164t.values = true := by
  decide +kernel
noncomputable def c164 : VerifiedNonhalting4 := ⟨c164M,
  GhostNGram.check_neverHalts c164M c164S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c164t_closed)⟩
noncomputable def c165M : Machine 4 := unpackMachine4 86391427
noncomputable def c165t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3383c33cf403130f40f23cf3cc030f03000003c00fc000fc
noncomputable def c165S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c165t⟩
theorem c165t_closed : every (GhostNGram.checkLocal c165M c165S 1) c165t.values = true := by
  decide +kernel
noncomputable def c165 : VerifiedNonhalting4 := ⟨c165M,
  GhostNGram.check_neverHalts c165M c165S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c165t_closed)⟩
noncomputable def c166M : Machine 4 := unpackMachine4 89591427
noncomputable def c166t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3383c33cf433130f40f203f0c3c3cf3f000003c00f300031
noncomputable def c166S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c166t⟩
theorem c166t_closed : every (GhostNGram.checkLocal c166M c166S 1) c166t.values = true := by
  decide +kernel
noncomputable def c166 : VerifiedNonhalting4 := ⟨c166M,
  GhostNGram.check_neverHalts c166M c166S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c166t_closed)⟩
noncomputable def c167M : Machine 4 := unpackMachine4 92791427
noncomputable def c167tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33c3cf3cc000f0c3c3c03f000000c00f000cc0
noncomputable def c167tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0c0f203380c30cf4f3d00c403d30f4332
noncomputable def c167t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 252) c167tl c167tr
noncomputable def c167S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c167t⟩
theorem c167tl_closed : every (GhostNGram.checkLocal c167M c167S 1) c167tl.values = true := by
  decide +kernel
theorem c167tr_closed : every (GhostNGram.checkLocal c167M c167S 1) c167tr.values = true := by
  decide +kernel
theorem c167t_closed : every (GhostNGram.checkLocal c167M c167S 1) c167t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 252) c167tl c167tr (by decide +kernel) c167tl_closed c167tr_closed
noncomputable def c167 : VerifiedNonhalting4 := ⟨c167M,
  GhostNGram.check_neverHalts c167M c167S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c167t_closed)⟩
noncomputable def c168M : Machine 4 := unpackMachine4 95991427
noncomputable def c168t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0c0ce0c0cf3d0cc4c3d03c80fc30f0f3c0300000f003f00f300031
noncomputable def c168S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c168t⟩
theorem c168t_closed : every (GhostNGram.checkLocal c168M c168S 1) c168t.values = true := by
  decide +kernel
noncomputable def c168 : VerifiedNonhalting4 := ⟨c168M,
  GhostNGram.check_neverHalts c168M c168S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c168t_closed)⟩
noncomputable def c169M : Machine 4 := unpackMachine4 102391427
noncomputable def c169t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c330f40f203f80fc0003c0030f0031
noncomputable def c169S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c169t⟩
theorem c169t_closed : every (GhostNGram.checkLocal c169M c169S 1) c169t.values = true := by
  decide +kernel
noncomputable def c169 : VerifiedNonhalting4 := ⟨c169M,
  GhostNGram.check_neverHalts c169M c169S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c169t_closed)⟩
noncomputable def c170M : Machine 4 := unpackMachine4 105591427
noncomputable def c170t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c330f40f203f80fc0003c0030f0031
noncomputable def c170S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c170t⟩
theorem c170t_closed : every (GhostNGram.checkLocal c170M c170S 1) c170t.values = true := by
  decide +kernel
noncomputable def c170 : VerifiedNonhalting4 := ⟨c170M,
  GhostNGram.check_neverHalts c170M c170S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c170t_closed)⟩
noncomputable def c171M : Machine 4 := unpackMachine4 118391427
noncomputable def c171tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfcf3f3f3cf0f0f3c03f03c0ff03f000003c00f300c3c
noncomputable def c171tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cfe0f0c0fefcf40f233f8c3df0f40313ff3ffc0cc4f3d
noncomputable def c171t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1020) c171tl c171tr
noncomputable def c171S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c171t⟩
theorem c171tl_closed : every (GhostNGram.checkLocal c171M c171S 1) c171tl.values = true := by
  decide +kernel
theorem c171tr_closed : every (GhostNGram.checkLocal c171M c171S 1) c171tr.values = true := by
  decide +kernel
theorem c171t_closed : every (GhostNGram.checkLocal c171M c171S 1) c171t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1020) c171tl c171tr (by decide +kernel) c171tl_closed c171tr_closed
noncomputable def c171 : VerifiedNonhalting4 := ⟨c171M,
  GhostNGram.check_neverHalts c171M c171S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c171t_closed)⟩
noncomputable def c172M : Machine 4 := unpackMachine4 121591427
noncomputable def c172tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f130f7ffc0ff0ffc00c40fc33f0c3c0003c00f0f3cfc
noncomputable def c172tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfff83c3f3f83fe3ff83f203fbffd0ff4ffd03c8cfe
noncomputable def c172t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c172tl c172tr
noncomputable def c172S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c172t⟩
theorem c172tl_closed : every (GhostNGram.checkLocal c172M c172S 1) c172tl.values = true := by
  decide +kernel
theorem c172tr_closed : every (GhostNGram.checkLocal c172M c172S 1) c172tr.values = true := by
  decide +kernel
theorem c172t_closed : every (GhostNGram.checkLocal c172M c172S 1) c172t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c172tl c172tr (by decide +kernel) c172tl_closed c172tr_closed
noncomputable def c172 : VerifiedNonhalting4 := ⟨c172M,
  GhostNGram.check_neverHalts c172M c172S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c172t_closed)⟩
noncomputable def c173M : Machine 4 := unpackMachine4 124791427
noncomputable def c173tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffc00c7cfc0ff0ffcf0f00fc0003c0030f0cfc
noncomputable def c173tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0c3fe3ffbffe03f8cfef0f40f20fcbcfe
noncomputable def c173t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c173tl c173tr
noncomputable def c173S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c173t⟩
theorem c173tl_closed : every (GhostNGram.checkLocal c173M c173S 1) c173tl.values = true := by
  decide +kernel
theorem c173tr_closed : every (GhostNGram.checkLocal c173M c173S 1) c173tr.values = true := by
  decide +kernel
theorem c173t_closed : every (GhostNGram.checkLocal c173M c173S 1) c173t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c173tl c173tr (by decide +kernel) c173tl_closed c173tr_closed
noncomputable def c173 : VerifiedNonhalting4 := ⟨c173M,
  GhostNGram.check_neverHalts c173M c173S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c173t_closed)⟩
noncomputable def c174M : Machine 4 := unpackMachine4 127991427
noncomputable def c174t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c330f40f203f80fc0003c0030f0031
noncomputable def c174S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c174t⟩
theorem c174t_closed : every (GhostNGram.checkLocal c174M c174S 1) c174t.values = true := by
  decide +kernel
noncomputable def c174 : VerifiedNonhalting4 := ⟨c174M,
  GhostNGram.check_neverHalts c174M c174S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c174t_closed)⟩
noncomputable def c175M : Machine 4 := unpackMachine4 5187199427
noncomputable def c175t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf033c0f2000c3c303f00310003c0030f0c3d
noncomputable def c175S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c175t⟩
theorem c175t_closed : every (GhostNGram.checkLocal c175M c175S 1) c175t.values = true := by
  decide +kernel
noncomputable def c175 : VerifiedNonhalting4 := ⟨c175M,
  GhostNGram.check_neverHalts c175M c175S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c175t_closed)⟩
noncomputable def c176M : Machine 4 := unpackMachine4 7747199427
noncomputable def c176t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0c0cf3cf403130f40f23cf3cc030f03000003c00fc000fc
noncomputable def c176S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c176t⟩
theorem c176t_closed : every (GhostNGram.checkLocal c176M c176S 1) c176t.values = true := by
  decide +kernel
noncomputable def c176 : VerifiedNonhalting4 := ⟨c176M,
  GhostNGram.check_neverHalts c176M c176S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c176t_closed)⟩
noncomputable def c177M : Machine 4 := unpackMachine4 9027199427
noncomputable def c177t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0c0cf3cf433130f40f203f0c3c3cf3f000003c00f300031
noncomputable def c177S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c177t⟩
theorem c177t_closed : every (GhostNGram.checkLocal c177M c177S 1) c177t.values = true := by
  decide +kernel
noncomputable def c177 : VerifiedNonhalting4 := ⟨c177M,
  GhostNGram.check_neverHalts c177M c177S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c177t_closed)⟩
noncomputable def c178M : Machine 4 := unpackMachine4 10307199427
noncomputable def c178tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33c3cf3cc000f0c3c3c03f000000c00f000cc0
noncomputable def c178tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c0f2030c3c30cf4f3d00c403d30f4332
noncomputable def c178t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 252) c178tl c178tr
noncomputable def c178S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c178t⟩
theorem c178tl_closed : every (GhostNGram.checkLocal c178M c178S 1) c178tl.values = true := by
  decide +kernel
theorem c178tr_closed : every (GhostNGram.checkLocal c178M c178S 1) c178tr.values = true := by
  decide +kernel
theorem c178t_closed : every (GhostNGram.checkLocal c178M c178S 1) c178t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 252) c178tl c178tr (by decide +kernel) c178tl_closed c178tr_closed
noncomputable def c178 : VerifiedNonhalting4 := ⟨c178M,
  GhostNGram.check_neverHalts c178M c178S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c178t_closed)⟩
noncomputable def c179M : Machine 4 := unpackMachine4 11587199427
noncomputable def c179t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x33c3030f0cf3d0cc4c3d03c80fc30f0f3c0300000f003f00f300031
noncomputable def c179S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c179t⟩
theorem c179t_closed : every (GhostNGram.checkLocal c179M c179S 1) c179t.values = true := by
  decide +kernel
noncomputable def c179 : VerifiedNonhalting4 := ⟨c179M,
  GhostNGram.check_neverHalts c179M c179S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c179t_closed)⟩
noncomputable def c180M : Machine 4 := unpackMachine4 20547199427
noncomputable def c180tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfcf3f3f3cf0f0f3c03f03c0ff03f000003c00f300c3c
noncomputable def c180tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfff3fc3c3fcf40f203fcc3df0f40313ff3ffc0cc4f3d
noncomputable def c180t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1020) c180tl c180tr
noncomputable def c180S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c180t⟩
theorem c180tl_closed : every (GhostNGram.checkLocal c180M c180S 1) c180tl.values = true := by
  decide +kernel
theorem c180tr_closed : every (GhostNGram.checkLocal c180M c180S 1) c180tr.values = true := by
  decide +kernel
theorem c180t_closed : every (GhostNGram.checkLocal c180M c180S 1) c180t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1020) c180tl c180tr (by decide +kernel) c180tl_closed c180tr_closed
noncomputable def c180 : VerifiedNonhalting4 := ⟨c180M,
  GhostNGram.check_neverHalts c180M c180S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c180t_closed)⟩
noncomputable def c181M : Machine 4 := unpackMachine4 21827199427
noncomputable def c181tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f130f7ffc0ff0ffc00c40fc33f0c3c0003c00f0f3cfc
noncomputable def c181tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ffffff33ffcff0ffc3f20f0fffd0ff4ffd03c80ff
noncomputable def c181t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c181tl c181tr
noncomputable def c181S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c181t⟩
theorem c181tl_closed : every (GhostNGram.checkLocal c181M c181S 1) c181tl.values = true := by
  decide +kernel
theorem c181tr_closed : every (GhostNGram.checkLocal c181M c181S 1) c181tr.values = true := by
  decide +kernel
theorem c181t_closed : every (GhostNGram.checkLocal c181M c181S 1) c181t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c181tl c181tr (by decide +kernel) c181tl_closed c181tr_closed
noncomputable def c181 : VerifiedNonhalting4 := ⟨c181M,
  GhostNGram.check_neverHalts c181M c181S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c181t_closed)⟩
noncomputable def c182M : Machine 4 := unpackMachine4 70255447
noncomputable def c182t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0cc0d03c80ce03f0031000300000f0c31
noncomputable def c182S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c182t⟩
theorem c182t_closed : every (GhostNGram.checkLocal c182M c182S 1) c182t.values = true := by
  decide +kernel
noncomputable def c182 : VerifiedNonhalting4 := ⟨c182M,
  GhostNGram.check_neverHalts c182M c182S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c182t_closed)⟩
noncomputable def c183M : Machine 4 := unpackMachine4 73455447
noncomputable def c183t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0cc0d03c80ce00c4c31000300003f000d
noncomputable def c183S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c183t⟩
theorem c183t_closed : every (GhostNGram.checkLocal c183M c183S 1) c183t.values = true := by
  decide +kernel
noncomputable def c183 : VerifiedNonhalting4 := ⟨c183M,
  GhostNGram.check_neverHalts c183M c183S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c183t_closed)⟩
noncomputable def c184M : Machine 4 := unpackMachine4 76655447
noncomputable def c184t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc30f0c00e00c80f2033803130c403c000300003f0c0d
noncomputable def c184S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c184t⟩
theorem c184t_closed : every (GhostNGram.checkLocal c184M c184S 1) c184t.values = true := by
  decide +kernel
noncomputable def c184 : VerifiedNonhalting4 := ⟨c184M,
  GhostNGram.check_neverHalts c184M c184S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c184t_closed)⟩
noncomputable def c185M : Machine 4 := unpackMachine4 86255447
noncomputable def c185t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3383c33c34f3130340f200c70c003f03000003000cc00c31
noncomputable def c185S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c185t⟩
theorem c185t_closed : every (GhostNGram.checkLocal c185M c185S 1) c185t.values = true := by
  decide +kernel
noncomputable def c185 : VerifiedNonhalting4 := ⟨c185M,
  GhostNGram.check_neverHalts c185M c185S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c185t_closed)⟩
noncomputable def c186M : Machine 4 := unpackMachine4 89455447
noncomputable def c186t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3383c33c34f3130340f230c40fc00c73000003000c300331
noncomputable def c186S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c186t⟩
theorem c186t_closed : every (GhostNGram.checkLocal c186M c186S 1) c186t.values = true := by
  decide +kernel
noncomputable def c186 : VerifiedNonhalting4 := ⟨c186M,
  GhostNGram.check_neverHalts c186M c186S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c186t_closed)⟩
noncomputable def c187M : Machine 4 := unpackMachine4 92655447
noncomputable def c187tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33f1000c430310c3c40f3c00000c00000cf000fc
noncomputable def c187tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c300f380fce0330c00f20c034033203cc800ce
noncomputable def c187t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16369) c187tl c187tr
noncomputable def c187S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcf0fc300), (unpackWindows 2 3 2 0xc0), c187t⟩
theorem c187tl_closed : every (GhostNGram.checkLocal c187M c187S 2) c187tl.values = true := by
  decide +kernel
theorem c187tr_closed : every (GhostNGram.checkLocal c187M c187S 2) c187tr.values = true := by
  decide +kernel
theorem c187t_closed : every (GhostNGram.checkLocal c187M c187S 2) c187t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16369) c187tl c187tr (by decide +kernel) c187tl_closed c187tr_closed
noncomputable def c187 : VerifiedNonhalting4 := ⟨c187M,
  GhostNGram.check_neverHalts c187M c187S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c187t_closed)⟩
noncomputable def c188M : Machine 4 := unpackMachine4 95855447
noncomputable def c188t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0c0ce0c0cf0d3cc4c0d03c8c3103f00310300000c003300c300331
noncomputable def c188S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c188t⟩
theorem c188t_closed : every (GhostNGram.checkLocal c188M c188S 1) c188t.values = true := by
  decide +kernel
noncomputable def c188 : VerifiedNonhalting4 := ⟨c188M,
  GhostNGram.check_neverHalts c188M c188S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c188t_closed)⟩
noncomputable def c189M : Machine 4 := unpackMachine4 102255447
noncomputable def c189t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3f83c303f8c0d03c8cfe30c40fc00c4c3c0003000f0f3c31
noncomputable def c189S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c189t⟩
theorem c189t_closed : every (GhostNGram.checkLocal c189M c189S 1) c189t.values = true := by
  decide +kernel
noncomputable def c189 : VerifiedNonhalting4 := ⟨c189M,
  GhostNGram.check_neverHalts c189M c189S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c189t_closed)⟩
noncomputable def c190M : Machine 4 := unpackMachine4 105455447
noncomputable def c190t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c330340f203f8031000300003f0c31
noncomputable def c190S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c190t⟩
theorem c190t_closed : every (GhostNGram.checkLocal c190M c190S 1) c190t.values = true := by
  decide +kernel
noncomputable def c190 : VerifiedNonhalting4 := ⟨c190M,
  GhostNGram.check_neverHalts c190M c190S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c190t_closed)⟩
noncomputable def c191M : Machine 4 := unpackMachine4 118255447
noncomputable def c191tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc0c40cfc000c4c3c000000c00000f0000fc
noncomputable def c191tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf0c00fe033f800f20fcc4300d0fc340cf2
noncomputable def c191t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3889) c191tl c191tr
noncomputable def c191S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xfcc3f00), (unpackWindows 2 3 2 0xc0), c191t⟩
theorem c191tl_closed : every (GhostNGram.checkLocal c191M c191S 2) c191tl.values = true := by
  decide +kernel
theorem c191tr_closed : every (GhostNGram.checkLocal c191M c191S 2) c191tr.values = true := by
  decide +kernel
theorem c191t_closed : every (GhostNGram.checkLocal c191M c191S 2) c191t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3889) c191tl c191tr (by decide +kernel) c191tl_closed c191tr_closed
noncomputable def c191 : VerifiedNonhalting4 := ⟨c191M,
  GhostNGram.check_neverHalts c191M c191S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c191t_closed)⟩
noncomputable def c192M : Machine 4 := unpackMachine4 121455447
noncomputable def c192tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3ff003fc30ff000fc00000c000300f0c0fc
noncomputable def c192tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xffc733f103fc403f1000c43031cc0c433f1
noncomputable def c192tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53244) c192tll c192tlr
noncomputable def c192tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3f0ccffe00f0cc0fe03fc800fe03ffb3fcdccf343fcdcc334300dcc03430cd0cf3400f2
noncomputable def c192t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212977) c192tl c192tr
noncomputable def c192S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0xcc3300), c192t⟩
theorem c192tll_closed : every (GhostNGram.checkLocal c192M c192S 2) c192tll.values = true := by
  decide +kernel
theorem c192tlr_closed : every (GhostNGram.checkLocal c192M c192S 2) c192tlr.values = true := by
  decide +kernel
theorem c192tl_closed : every (GhostNGram.checkLocal c192M c192S 2) c192tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53244) c192tll c192tlr (by decide +kernel) c192tll_closed c192tlr_closed
theorem c192tr_closed : every (GhostNGram.checkLocal c192M c192S 2) c192tr.values = true := by
  decide +kernel
theorem c192t_closed : every (GhostNGram.checkLocal c192M c192S 2) c192t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212977) c192tl c192tr (by decide +kernel) c192tl_closed c192tr_closed
noncomputable def c192 : VerifiedNonhalting4 := ⟨c192M,
  GhostNGram.check_neverHalts c192M c192S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c192t_closed)⟩
noncomputable def c193M : Machine 4 := unpackMachine4 127855447
noncomputable def c193t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c330340f203f8031000300003f0c31
noncomputable def c193S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c193t⟩
theorem c193t_closed : every (GhostNGram.checkLocal c193M c193S 1) c193t.values = true := by
  decide +kernel
noncomputable def c193 : VerifiedNonhalting4 := ⟨c193M,
  GhostNGram.check_neverHalts c193M c193S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c193t_closed)⟩
noncomputable def c194M : Machine 4 := unpackMachine4 1347063447
noncomputable def c194t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf03c8cf20f0f03100000fc00c4c0d
noncomputable def c194S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c194t⟩
theorem c194t_closed : every (GhostNGram.checkLocal c194M c194S 1) c194t.values = true := by
  decide +kernel
noncomputable def c194 : VerifiedNonhalting4 := ⟨c194M,
  GhostNGram.check_neverHalts c194M c194S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c194t_closed)⟩
noncomputable def c195M : Machine 4 := unpackMachine4 2627063447
noncomputable def c195t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c30f3c0cd03c8cf2c0c400d00000fc00c4c0d
noncomputable def c195S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c195t⟩
theorem c195t_closed : every (GhostNGram.checkLocal c195M c195S 1) c195t.values = true := by
  decide +kernel
noncomputable def c195 : VerifiedNonhalting4 := ⟨c195M,
  GhostNGram.check_neverHalts c195M c195S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c195t_closed)⟩
noncomputable def c196M : Machine 4 := unpackMachine4 5187063447
noncomputable def c196t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33c3cf000c3c3003cc0d03c803100000fcc0c4cf2
noncomputable def c196S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c196t⟩
theorem c196t_closed : every (GhostNGram.checkLocal c196M c196S 1) c196t.values = true := by
  decide +kernel
noncomputable def c196 : VerifiedNonhalting4 := ⟨c196M,
  GhostNGram.check_neverHalts c196M c196S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c196t_closed)⟩
noncomputable def c197M : Machine 4 := unpackMachine4 7747063447
noncomputable def c197tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x30fc40c31330c4cf31033f00031000000f00003f0c031
noncomputable def c197tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3f3c3ff200f0c03cf003c830f20c0343c0d0fc343cf2
noncomputable def c197t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53233) c197tl c197tr
noncomputable def c197S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 2 3 2 0xc0), c197t⟩
theorem c197tl_closed : every (GhostNGram.checkLocal c197M c197S 2) c197tl.values = true := by
  decide +kernel
theorem c197tr_closed : every (GhostNGram.checkLocal c197M c197S 2) c197tr.values = true := by
  decide +kernel
theorem c197t_closed : every (GhostNGram.checkLocal c197M c197S 2) c197t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53233) c197tl c197tr (by decide +kernel) c197tl_closed c197tr_closed
noncomputable def c197 : VerifiedNonhalting4 := ⟨c197M,
  GhostNGram.check_neverHalts c197M c197S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c197t_closed)⟩
noncomputable def c198M : Machine 4 := unpackMachine4 9027063447
noncomputable def c198tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33fc40f3130fc400310000000fc033f0c031
noncomputable def c198tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3f3c03c300f3c0cf20fc3400f20c3c83ff2
noncomputable def c198t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12301) c198tl c198tr
noncomputable def c198S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 2 3 2 0xc0), c198t⟩
theorem c198tl_closed : every (GhostNGram.checkLocal c198M c198S 2) c198tl.values = true := by
  decide +kernel
theorem c198tr_closed : every (GhostNGram.checkLocal c198M c198S 2) c198tr.values = true := by
  decide +kernel
theorem c198t_closed : every (GhostNGram.checkLocal c198M c198S 2) c198t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12301) c198tl c198tr (by decide +kernel) c198tl_closed c198tr_closed
noncomputable def c198 : VerifiedNonhalting4 := ⟨c198M,
  GhostNGram.check_neverHalts c198M c198S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c198t_closed)⟩
noncomputable def c199M : Machine 4 := unpackMachine4 11587063447
noncomputable def c199tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33fc4c03103cc4c3f1003f00cfc0000003c003f000031
noncomputable def c199tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfcf03c0c03c300f3c0cf20fc3400f20c3c83ff2
noncomputable def c199t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12301) c199tl c199tr
noncomputable def c199S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 2 3 2 0xc0), c199t⟩
theorem c199tl_closed : every (GhostNGram.checkLocal c199M c199S 2) c199tl.values = true := by
  decide +kernel
theorem c199tr_closed : every (GhostNGram.checkLocal c199M c199S 2) c199tr.values = true := by
  decide +kernel
theorem c199t_closed : every (GhostNGram.checkLocal c199M c199S 2) c199t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12301) c199tl c199tr (by decide +kernel) c199tl_closed c199tr_closed
noncomputable def c199 : VerifiedNonhalting4 := ⟨c199M,
  GhostNGram.check_neverHalts c199M c199S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c199t_closed)⟩
noncomputable def c200M : Machine 4 := unpackMachine4 14147063447
noncomputable def c200t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fff0ffcffff3c80f233c83c33034031c0c4cfc00000fcf3f3c0d
noncomputable def c200S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c200t⟩
theorem c200t_closed : every (GhostNGram.checkLocal c200M c200S 1) c200t.values = true := by
  decide +kernel
noncomputable def c200 : VerifiedNonhalting4 := ⟨c200M,
  GhostNGram.check_neverHalts c200M c200S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c200t_closed)⟩
noncomputable def c201M : Machine 4 := unpackMachine4 15427063447
noncomputable def c201t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcffcfc30ffc3c3c3c8cf2cf0cccdc034c0d00c400003f30fcc0c40f2
noncomputable def c201S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c201t⟩
theorem c201t_closed : every (GhostNGram.checkLocal c201M c201S 1) c201t.values = true := by
  decide +kernel
noncomputable def c201 : VerifiedNonhalting4 := ⟨c201M,
  GhostNGram.check_neverHalts c201M c201S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c201t_closed)⟩
noncomputable def c202M : Machine 4 := unpackMachine4 20547063447
noncomputable def c202tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcff1300c40f3130fc40cfc000000fc0003f00031
noncomputable def c202tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3ffc03c300ffc0cf20fc3400f20c3c83ff2
noncomputable def c202t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12301) c202tl c202tr
noncomputable def c202S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 2 3 2 0xc0), c202t⟩
theorem c202tl_closed : every (GhostNGram.checkLocal c202M c202S 2) c202tl.values = true := by
  decide +kernel
theorem c202tr_closed : every (GhostNGram.checkLocal c202M c202S 2) c202tr.values = true := by
  decide +kernel
theorem c202t_closed : every (GhostNGram.checkLocal c202M c202S 2) c202t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12301) c202tl c202tr (by decide +kernel) c202tl_closed c202tr_closed
noncomputable def c202 : VerifiedNonhalting4 := ⟨c202M,
  GhostNGram.check_neverHalts c202M c202S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c202t_closed)⟩
noncomputable def c203M : Machine 4 := unpackMachine4 21827063447
noncomputable def c203tll : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 12 0x76ace000002810000000002281022b25c5b9ac4acab25c5b9ac4d4aae00000281abb5200005ac4022b22c5b9ac4000082c5b9a9c00000000001000000800045a9c000085c5b9a9cacab22c5b9ac4
noncomputable def c203tlr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 12 0x955da00005b45455da0000bb45022ae00171d35acaae00171d35455da00005b45abb560000072d022ae000b1d35001150000271576a5500000715abb56000007150000002e2dca1acaae000b1d35
noncomputable def c203tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 38130719655305) c203tll c203tlr
noncomputable def c203trl : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 12 0x76a55000058baabb56000058ba9565502e2d7650000000045382000005c5b9382956550162d7650011502e2d765001150162d765455da0162dcc9955da0162dcc9456550162d7654565502e2d765
noncomputable def c203trr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 11 0x455da000b195b955da000b195b956558b73193babb52000b16d700008001716d7000008b727403001158b73193b022ae2c5b98eaacaae2c5b98ea00000008a7403456558b73193b
noncomputable def c203tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 1189705988282) c203trl c203trr
noncomputable def c203t : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 2627669581675333) c203tl c203tr
noncomputable def c203S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 4 5 0x5c5b92c5b900171000b102e2d0162d0000b00045000050000200000), (unpackWindows 14 4 5 0x955da455daabb5676a55956554565500115abb52acab2022b2acaae022ae0000800000), c203t⟩
theorem c203tll_closed : every (GhostNGram.checkLocal c203M c203S 3) c203tll.values = true := by
  decide +kernel
theorem c203tlr_closed : every (GhostNGram.checkLocal c203M c203S 3) c203tlr.values = true := by
  decide +kernel
theorem c203tl_closed : every (GhostNGram.checkLocal c203M c203S 3) c203tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 38130719655305) c203tll c203tlr (by decide +kernel) c203tll_closed c203tlr_closed
theorem c203trl_closed : every (GhostNGram.checkLocal c203M c203S 3) c203trl.values = true := by
  decide +kernel
theorem c203trr_closed : every (GhostNGram.checkLocal c203M c203S 3) c203trr.values = true := by
  decide +kernel
theorem c203tr_closed : every (GhostNGram.checkLocal c203M c203S 3) c203tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 1189705988282) c203trl c203trr (by decide +kernel) c203trl_closed c203trr_closed
theorem c203t_closed : every (GhostNGram.checkLocal c203M c203S 3) c203t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 2627669581675333) c203tl c203tr (by decide +kernel) c203tl_closed c203tr_closed
noncomputable def c203 : VerifiedNonhalting4 := ⟨c203M,
  GhostNGram.check_neverHalts c203M c203S 3
    (ghost_check_of_parts _ _ _ (by decide +kernel) c203t_closed)⟩
noncomputable def c204M : Machine 4 := unpackMachine4 23107063447
noncomputable def c204tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30cd3334c0d003700d03373fc00c70fc00000fc0ff3031
noncomputable def c204tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ffcfff3c33fc83c33f0ccf20fc80f2cf34fcdc3cb3f2
noncomputable def c204t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c204tl c204tr
noncomputable def c204S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c204t⟩
theorem c204tl_closed : every (GhostNGram.checkLocal c204M c204S 1) c204tl.values = true := by
  decide +kernel
theorem c204tr_closed : every (GhostNGram.checkLocal c204M c204S 1) c204tr.values = true := by
  decide +kernel
theorem c204t_closed : every (GhostNGram.checkLocal c204M c204S 1) c204t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c204tl c204tr (by decide +kernel) c204tl_closed c204tr_closed
noncomputable def c204 : VerifiedNonhalting4 := ⟨c204M,
  GhostNGram.check_neverHalts c204M c204S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c204t_closed)⟩
noncomputable def c205M : Machine 4 := unpackMachine4 24387063447
noncomputable def c205tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3370cd003700d30373fc00c70fc00000fc0ff3031
noncomputable def c205tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffcffc3c3cf0cfc303cb0f20f373cd3f34cf2
noncomputable def c205t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c205tl c205tr
noncomputable def c205S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c205t⟩
theorem c205tl_closed : every (GhostNGram.checkLocal c205M c205S 1) c205tl.values = true := by
  decide +kernel
theorem c205tr_closed : every (GhostNGram.checkLocal c205M c205S 1) c205tr.values = true := by
  decide +kernel
theorem c205t_closed : every (GhostNGram.checkLocal c205M c205S 1) c205t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c205tl c205tr (by decide +kernel) c205tl_closed c205tr_closed
noncomputable def c205 : VerifiedNonhalting4 := ⟨c205M,
  GhostNGram.check_neverHalts c205M c205S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c205t_closed)⟩
noncomputable def c206M : Machine 4 := unpackMachine4 70271447
noncomputable def c206tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x300dcc0343031000c70031cc0c400fcc03f3003c00000003c300f0c0fc
noncomputable def c206tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33c3ccf0f03c3cc30c03c330f0f00ce30338c0f2003cb00f20033830c3
noncomputable def c206t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49202) c206tl c206tr
noncomputable def c206S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 5 3 2 0x330ccc00), c206t⟩
theorem c206tl_closed : every (GhostNGram.checkLocal c206M c206S 2) c206tl.values = true := by
  decide +kernel
theorem c206tr_closed : every (GhostNGram.checkLocal c206M c206S 2) c206tr.values = true := by
  decide +kernel
theorem c206t_closed : every (GhostNGram.checkLocal c206M c206S 2) c206t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49202) c206tl c206tr (by decide +kernel) c206tl_closed c206tr_closed
noncomputable def c206 : VerifiedNonhalting4 := ⟨c206M,
  GhostNGram.check_neverHalts c206M c206S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c206t_closed)⟩
noncomputable def c207M : Machine 4 := unpackMachine4 73471447
noncomputable def c207tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x320c037300d000343031cc0c7000d000c700fc303f0c03c00000003c003f30031
noncomputable def c207tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x333c330f0c33c300f0c30c3cc30f03c30030f00ce30338c0f2003cb00f20033b00c3
noncomputable def c207t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49202) c207tl c207tr
noncomputable def c207S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 5 3 2 0x330ccc00), c207t⟩
theorem c207tl_closed : every (GhostNGram.checkLocal c207M c207S 2) c207tl.values = true := by
  decide +kernel
theorem c207tr_closed : every (GhostNGram.checkLocal c207M c207S 2) c207tr.values = true := by
  decide +kernel
theorem c207t_closed : every (GhostNGram.checkLocal c207M c207S 2) c207t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49202) c207tl c207tr (by decide +kernel) c207tl_closed c207tr_closed
noncomputable def c207 : VerifiedNonhalting4 := ⟨c207M,
  GhostNGram.check_neverHalts c207M c207S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c207t_closed)⟩
noncomputable def c208M : Machine 4 := unpackMachine4 86271447
noncomputable def c208tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x8a80aec4800105bbb12115916eeaac02257bbaab11595eeeaac45640002ab008900aeaac000000004000040045a9c0010ec6ea7008916eeaac
noncomputable def c208tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2b2a96f7bb944ab7bdeee512a80b7bb9acaa02deee512a96f7bb9022a000a0540005dd8da1022b7bbb122b2a800028100000008a0512a8005bb9
noncomputable def c208tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1173285960) c208tll c208tlr
noncomputable def c208trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x115916f775602257bddd591590005756022402ddd5808916f775600000114e080003b1b382001057619540045dd8655022b77621b5158000058a
noncomputable def c208trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x8a800b943022b772e50c00063674030010572e4cc0045dcb93302197bb97891585eee5e2021802b978808616ee5e245605bb978800008a7403
noncomputable def c208tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1192221439830) c208trl c208trr
noncomputable def c208t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2966445587385) c208tl c208tr
noncomputable def c208S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0x76377762f7b96f7016f7bb8b7700ae008a00140010000), (unpackWindows 5 3 5 0x115456404480040000), c208t⟩
theorem c208tll_closed : every (GhostNGram.checkLocal c208M c208S 2) c208tll.values = true := by
  decide +kernel
theorem c208tlr_closed : every (GhostNGram.checkLocal c208M c208S 2) c208tlr.values = true := by
  decide +kernel
theorem c208tl_closed : every (GhostNGram.checkLocal c208M c208S 2) c208tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1173285960) c208tll c208tlr (by decide +kernel) c208tll_closed c208tlr_closed
theorem c208trl_closed : every (GhostNGram.checkLocal c208M c208S 2) c208trl.values = true := by
  decide +kernel
theorem c208trr_closed : every (GhostNGram.checkLocal c208M c208S 2) c208trr.values = true := by
  decide +kernel
theorem c208tr_closed : every (GhostNGram.checkLocal c208M c208S 2) c208tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1192221439830) c208trl c208trr (by decide +kernel) c208trl_closed c208trr_closed
theorem c208t_closed : every (GhostNGram.checkLocal c208M c208S 2) c208t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2966445587385) c208tl c208tr (by decide +kernel) c208tl_closed c208tr_closed
noncomputable def c208 : VerifiedNonhalting4 := ⟨c208M,
  GhostNGram.check_neverHalts c208M c208S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c208t_closed)⟩
noncomputable def c209M : Machine 4 := unpackMachine4 89471447
noncomputable def c209tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcc034330dcccc403310ccc4300d000c40cfc333f000fc00000c03c303f33031
noncomputable def c209tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33c3ccf0f30c33333830c300f0cccf230338c0f2300c800f2033c80cce
noncomputable def c209t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209677) c209tl c209tr
noncomputable def c209S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c209t⟩
theorem c209tl_closed : every (GhostNGram.checkLocal c209M c209S 2) c209tl.values = true := by
  decide +kernel
theorem c209tr_closed : every (GhostNGram.checkLocal c209M c209S 2) c209tr.values = true := by
  decide +kernel
theorem c209t_closed : every (GhostNGram.checkLocal c209M c209S 2) c209t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209677) c209tl c209tr (by decide +kernel) c209tl_closed c209tr_closed
noncomputable def c209 : VerifiedNonhalting4 := ⟨c209M,
  GhostNGram.check_neverHalts c209M c209S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c209t_closed)⟩
noncomputable def c210M : Machine 4 := unpackMachine4 95871447
noncomputable def c210tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x303f0c03c003f00cc00000000c030300ccc0
noncomputable def c210tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcc03733310c0340331333f00031cc0c43331
noncomputable def c210tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3324) c210tll c210tlr
noncomputable def c210trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3338ccf230338c0f2ccc34c032003c80cf2
noncomputable def c210trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xccf0c03c30cf0c30c300c0c3303ccc0f30c3
noncomputable def c210tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52430) c210trl c210trr
noncomputable def c210t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13069) c210tl c210tr
noncomputable def c210S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c210t⟩
theorem c210tll_closed : every (GhostNGram.checkLocal c210M c210S 2) c210tll.values = true := by
  decide +kernel
theorem c210tlr_closed : every (GhostNGram.checkLocal c210M c210S 2) c210tlr.values = true := by
  decide +kernel
theorem c210tl_closed : every (GhostNGram.checkLocal c210M c210S 2) c210tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3324) c210tll c210tlr (by decide +kernel) c210tll_closed c210tlr_closed
theorem c210trl_closed : every (GhostNGram.checkLocal c210M c210S 2) c210trl.values = true := by
  decide +kernel
theorem c210trr_closed : every (GhostNGram.checkLocal c210M c210S 2) c210trr.values = true := by
  decide +kernel
theorem c210tr_closed : every (GhostNGram.checkLocal c210M c210S 2) c210tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52430) c210trl c210trr (by decide +kernel) c210trl_closed c210trr_closed
theorem c210t_closed : every (GhostNGram.checkLocal c210M c210S 2) c210t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13069) c210tl c210tr (by decide +kernel) c210tl_closed c210tr_closed
noncomputable def c210 : VerifiedNonhalting4 := ⟨c210M,
  GhostNGram.check_neverHalts c210M c210S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c210t_closed)⟩
noncomputable def c211M : Machine 4 := unpackMachine4 118271447
noncomputable def c211tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc340031cc0c4300d300f000fc0000030c00cf0003fc
noncomputable def c211tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfc3303f830c300f0c03f20c334c032003c8c03e
noncomputable def c211t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3853) c211tl c211tr
noncomputable def c211S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0x3300), c211t⟩
theorem c211tl_closed : every (GhostNGram.checkLocal c211M c211S 2) c211tl.values = true := by
  decide +kernel
theorem c211tr_closed : every (GhostNGram.checkLocal c211M c211S 2) c211tr.values = true := by
  decide +kernel
theorem c211t_closed : every (GhostNGram.checkLocal c211M c211S 2) c211t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3853) c211tl c211tr (by decide +kernel) c211tl_closed c211tr_closed
noncomputable def c211 : VerifiedNonhalting4 := ⟨c211M,
  GhostNGram.check_neverHalts c211M c211S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c211t_closed)⟩
noncomputable def c212M : Machine 4 := unpackMachine4 121471447
noncomputable def c212tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x300d0c3340ff10c3c433f10ffc40ffc000c400fc00000c03c00ff33031
noncomputable def c212tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3c303f0ccffe30ff80ffe0c30cc03e303f800f20ff34c03203fc803fe
noncomputable def c212t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13261) c212tl c212tr
noncomputable def c212S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c212t⟩
theorem c212tl_closed : every (GhostNGram.checkLocal c212M c212S 2) c212tl.values = true := by
  decide +kernel
theorem c212tr_closed : every (GhostNGram.checkLocal c212M c212S 2) c212tr.values = true := by
  decide +kernel
theorem c212t_closed : every (GhostNGram.checkLocal c212M c212S 2) c212t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13261) c212tl c212tr (by decide +kernel) c212tl_closed c212tr_closed
noncomputable def c212 : VerifiedNonhalting4 := ⟨c212M,
  GhostNGram.check_neverHalts c212M c212S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c212t_closed)⟩
noncomputable def c213M : Machine 4 := unpackMachine4 127871447
noncomputable def c213t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xccf0c03c30cf0c30c3003c8c0fecc30f300dcc0c4300d303f00000300f000fc000c4c032
noncomputable def c213S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0xcc3300), c213t⟩
theorem c213t_closed : every (GhostNGram.checkLocal c213M c213S 2) c213t.values = true := by
  decide +kernel
noncomputable def c213 : VerifiedNonhalting4 := ⟨c213M,
  GhostNGram.check_neverHalts c213M c213S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c213t_closed)⟩
noncomputable def c214M : Machine 4 := unpackMachine4 1347079447
noncomputable def c214t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33cf3f0c3cf0f0ccf2c00f3c303cb03130370fc00000fc00c70f2
noncomputable def c214S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c214t⟩
theorem c214t_closed : every (GhostNGram.checkLocal c214M c214S 1) c214t.values = true := by
  decide +kernel
noncomputable def c214 : VerifiedNonhalting4 := ⟨c214M,
  GhostNGram.check_neverHalts c214M c214S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c214t_closed)⟩
noncomputable def c215M : Machine 4 := unpackMachine4 2627079447
noncomputable def c215tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c8c0d033403100000fcc3f3031
noncomputable def c215tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf3c00f0f3f3c333cb0030f0cfc3
noncomputable def c215t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c215tl c215tr
noncomputable def c215S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c215t⟩
theorem c215tl_closed : every (GhostNGram.checkLocal c215M c215S 1) c215tl.values = true := by
  decide +kernel
theorem c215tr_closed : every (GhostNGram.checkLocal c215M c215S 1) c215tr.values = true := by
  decide +kernel
theorem c215t_closed : every (GhostNGram.checkLocal c215M c215S 1) c215t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c215tl c215tr (by decide +kernel) c215tl_closed c215tr_closed
noncomputable def c215 : VerifiedNonhalting4 := ⟨c215M,
  GhostNGram.check_neverHalts c215M c215S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c215t_closed)⟩
noncomputable def c216M : Machine 4 := unpackMachine4 5187079447
noncomputable def c216tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf230340f2c3c803100000fcc3f3031
noncomputable def c216tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf3c0cf0f3cfc3c00c3c3cf0c00f
noncomputable def c216t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3) c216tl c216tr
noncomputable def c216S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c216t⟩
theorem c216tl_closed : every (GhostNGram.checkLocal c216M c216S 1) c216tl.values = true := by
  decide +kernel
theorem c216tr_closed : every (GhostNGram.checkLocal c216M c216S 1) c216tr.values = true := by
  decide +kernel
theorem c216t_closed : every (GhostNGram.checkLocal c216M c216S 1) c216t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3) c216tl c216tr (by decide +kernel) c216tl_closed c216tr_closed
noncomputable def c216 : VerifiedNonhalting4 := ⟨c216M,
  GhostNGram.check_neverHalts c216M c216S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c216t_closed)⟩
noncomputable def c217M : Machine 4 := unpackMachine4 7747079447
noncomputable def c217tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x89800271502271651c566e562f1c3000000008a0400045942810010ca166700005e2ca20000000004026e50000100001001166726e50af1c30
noncomputable def c217tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x462f164f44dd78b154c00050a740344dc000142c0040af164f0226015e2e8089c7178ba44dd78e2ea400000453820000ca14e0800008a7403
noncomputable def c217t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1182995065769) c217tl c217tr
noncomputable def c217S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x178e238b80578b298bc4578de2c650a01140010000), (unpackWindows 4 3 5 0x22689b80040000), c217t⟩
theorem c217tl_closed : every (GhostNGram.checkLocal c217M c217S 2) c217tl.values = true := by
  decide +kernel
theorem c217tr_closed : every (GhostNGram.checkLocal c217M c217S 2) c217tr.values = true := by
  decide +kernel
theorem c217t_closed : every (GhostNGram.checkLocal c217M c217S 2) c217t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1182995065769) c217tl c217tr (by decide +kernel) c217tl_closed c217tr_closed
noncomputable def c217 : VerifiedNonhalting4 := ⟨c217M,
  GhostNGram.check_neverHalts c217M c217S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c217t_closed)⟩
noncomputable def c218M : Machine 4 := unpackMachine4 9027079447
noncomputable def c218tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x2260009c566eb45959c400000008a04004459599c000000004026e50000100001001166726eb00559c4
noncomputable def c218tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x114e09137562cad9b4dd58b2b64089d62c75544dc000aaa6d370002aa975a60009d55d69d62c755
noncomputable def c218tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 90360481) c218tll c218tlr
noncomputable def c218tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x9baccac593e6eb0ab164f0010cac593ed3732b1b33b4dc2ac6ccd13732b1b3300102ac593ed37000050b0000ca9d00d137000050b75a716562e808980558ba75a601562e8089c5958ba0000229d00d1370ab1b33
noncomputable def c218t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 72962946) c218tl c218tr
noncomputable def c218S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0x8b2a01559588ab1ac5801140010000), (unpackWindows 7 3 5 0x13759d698113b4dc89b80040000), c218t⟩
theorem c218tll_closed : every (GhostNGram.checkLocal c218M c218S 2) c218tll.values = true := by
  decide +kernel
theorem c218tlr_closed : every (GhostNGram.checkLocal c218M c218S 2) c218tlr.values = true := by
  decide +kernel
theorem c218tl_closed : every (GhostNGram.checkLocal c218M c218S 2) c218tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 90360481) c218tll c218tlr (by decide +kernel) c218tll_closed c218tlr_closed
theorem c218tr_closed : every (GhostNGram.checkLocal c218M c218S 2) c218tr.values = true := by
  decide +kernel
theorem c218t_closed : every (GhostNGram.checkLocal c218M c218S 2) c218t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 72962946) c218tl c218tr (by decide +kernel) c218tl_closed c218tr_closed
noncomputable def c218 : VerifiedNonhalting4 := ⟨c218M,
  GhostNGram.check_neverHalts c218M c218S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c218t_closed)⟩
noncomputable def c219M : Machine 4 := unpackMachine4 11587079447
noncomputable def c219tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x9b951c5671000b62b1c309bad8ac70c26e500559c400111c5667000b0ab1c30000000004026e50000100001001166726eb0ab1c30
noncomputable def c219tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x15375638ad972a758e1d540005638ad944dd58e2b65ca9800275502260009c551370002aa954dc000aaa4089d638755
noncomputable def c219tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 8833) c219tll c219tlr
noncomputable def c219trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x158b2c8c00062a740344dc000142d537000050b02271c562e9ca9c7158ba00011c54e0808980558ba72a601562e800008a7403
noncomputable def c219trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x153762b156344dc2ac558d5370ab156344dd8ac558c00462b164f54dd58b2cac0040ab164f9b942ac593e6e562b164f
noncomputable def c219tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1183085415211) c219trl c219trr
noncomputable def c219t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 283522) c219tl c219tr
noncomputable def c219S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0xac711c5402ae2b1156201140010000), (unpackWindows 7 3 5 0xe54c089aa6e44dd37280040000), c219t⟩
theorem c219tll_closed : every (GhostNGram.checkLocal c219M c219S 2) c219tll.values = true := by
  decide +kernel
theorem c219tlr_closed : every (GhostNGram.checkLocal c219M c219S 2) c219tlr.values = true := by
  decide +kernel
theorem c219tl_closed : every (GhostNGram.checkLocal c219M c219S 2) c219tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 8833) c219tll c219tlr (by decide +kernel) c219tll_closed c219tlr_closed
theorem c219trl_closed : every (GhostNGram.checkLocal c219M c219S 2) c219trl.values = true := by
  decide +kernel
theorem c219trr_closed : every (GhostNGram.checkLocal c219M c219S 2) c219trr.values = true := by
  decide +kernel
theorem c219tr_closed : every (GhostNGram.checkLocal c219M c219S 2) c219tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1183085415211) c219trl c219trr (by decide +kernel) c219trl_closed c219trr_closed
theorem c219t_closed : every (GhostNGram.checkLocal c219M c219S 2) c219t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 283522) c219tl c219tr (by decide +kernel) c219tl_closed c219tr_closed
noncomputable def c219 : VerifiedNonhalting4 := ⟨c219M,
  GhostNGram.check_neverHalts c219M c219S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c219t_closed)⟩
noncomputable def c220M : Machine 4 := unpackMachine4 14147079447
noncomputable def c220tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf2c3cb0313037c0d33f3cfc00000fcc3f0031
noncomputable def c220tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffc3ffcffcfffcf0cfc3f3cb0030f0ffc3
noncomputable def c220t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c220tl c220tr
noncomputable def c220S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c220t⟩
theorem c220tl_closed : every (GhostNGram.checkLocal c220M c220S 1) c220tl.values = true := by
  decide +kernel
theorem c220tr_closed : every (GhostNGram.checkLocal c220M c220S 1) c220tr.values = true := by
  decide +kernel
theorem c220t_closed : every (GhostNGram.checkLocal c220M c220S 1) c220t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c220tl c220tr (by decide +kernel) c220tl_closed c220tr_closed
noncomputable def c220 : VerifiedNonhalting4 := ⟨c220M,
  GhostNGram.check_neverHalts c220M c220S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c220t_closed)⟩
noncomputable def c221M : Machine 4 := unpackMachine4 23107079447
noncomputable def c221tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cb0f23034ccd3f373fc00c70fc00000fc0ff3031
noncomputable def c221tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffcffcfc3c0ff0ffc00c3c30fcb3f23fcb3c3
noncomputable def c221t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c221tl c221tr
noncomputable def c221S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c221t⟩
theorem c221tl_closed : every (GhostNGram.checkLocal c221M c221S 1) c221tl.values = true := by
  decide +kernel
theorem c221tr_closed : every (GhostNGram.checkLocal c221M c221S 1) c221tr.values = true := by
  decide +kernel
theorem c221t_closed : every (GhostNGram.checkLocal c221M c221S 1) c221t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c221tl c221tr (by decide +kernel) c221tl_closed c221tr_closed
noncomputable def c221 : VerifiedNonhalting4 := ⟨c221M,
  GhostNGram.check_neverHalts c221M c221S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c221t_closed)⟩
noncomputable def c222M : Machine 4 := unpackMachine4 67103447
noncomputable def c222t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3c330340f200c400003f000d
noncomputable def c222S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c222t⟩
theorem c222t_closed : every (GhostNGram.checkLocal c222M c222S 1) c222t.values = true := by
  decide +kernel
noncomputable def c222 : VerifiedNonhalting4 := ⟨c222M,
  GhostNGram.check_neverHalts c222M c222S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c222t_closed)⟩
noncomputable def c223M : Machine 4 := unpackMachine4 79911447
noncomputable def c223t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0c00e000cc0d00000fc00c40f2
noncomputable def c223S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c223t⟩
theorem c223t_closed : every (GhostNGram.checkLocal c223M c223S 1) c223t.values = true := by
  decide +kernel
noncomputable def c223 : VerifiedNonhalting4 := ⟨c223M,
  GhostNGram.check_neverHalts c223M c223S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c223t_closed)⟩
noncomputable def c224M : Machine 4 := unpackMachine4 102311447
noncomputable def c224tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3103f003130c4c3c0000c0000f3c3c
noncomputable def c224tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c333fbcfe030c03e303403203c80fe
noncomputable def c224t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13) c224tl c224tr
noncomputable def c224S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c224t⟩
theorem c224tl_closed : every (GhostNGram.checkLocal c224M c224S 1) c224tl.values = true := by
  decide +kernel
theorem c224tr_closed : every (GhostNGram.checkLocal c224M c224S 1) c224tr.values = true := by
  decide +kernel
theorem c224t_closed : every (GhostNGram.checkLocal c224M c224S 1) c224t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13) c224tl c224tr (by decide +kernel) c224tl_closed c224tr_closed
noncomputable def c224 : VerifiedNonhalting4 := ⟨c224M,
  GhostNGram.check_neverHalts c224M c224S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c224t_closed)⟩
noncomputable def c225M : Machine 4 := unpackMachine4 1347119447
noncomputable def c225t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xf03c83c300c400003f0c0d
noncomputable def c225S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c225t⟩
theorem c225t_closed : every (GhostNGram.checkLocal c225M c225S 1) c225t.values = true := by
  decide +kernel
noncomputable def c225 : VerifiedNonhalting4 := ⟨c225M,
  GhostNGram.check_neverHalts c225M c225S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c225t_closed)⟩
noncomputable def c226M : Machine 4 := unpackMachine4 2627119447
noncomputable def c226t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xf03c83c300c400003f0c0d
noncomputable def c226S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c226t⟩
theorem c226t_closed : every (GhostNGram.checkLocal c226M c226S 1) c226t.values = true := by
  decide +kernel
noncomputable def c226 : VerifiedNonhalting4 := ⟨c226M,
  GhostNGram.check_neverHalts c226M c226S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c226t_closed)⟩
noncomputable def c227M : Machine 4 := unpackMachine4 5187119447
noncomputable def c227t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c0030f0cc0d00000fc00c40f2
noncomputable def c227S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c227t⟩
theorem c227t_closed : every (GhostNGram.checkLocal c227M c227S 1) c227t.values = true := by
  decide +kernel
noncomputable def c227 : VerifiedNonhalting4 := ⟨c227M,
  GhostNGram.check_neverHalts c227M c227S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c227t_closed)⟩
noncomputable def c228M : Machine 4 := unpackMachine4 7747119447
noncomputable def c228t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xf03c83c300c400003f0c0d
noncomputable def c228S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c228t⟩
theorem c228t_closed : every (GhostNGram.checkLocal c228M c228S 1) c228t.values = true := by
  decide +kernel
noncomputable def c228 : VerifiedNonhalting4 := ⟨c228M,
  GhostNGram.check_neverHalts c228M c228S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c228t_closed)⟩
noncomputable def c229M : Machine 4 := unpackMachine4 9027119447
noncomputable def c229t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xf03c83c300c400003f0c0d
noncomputable def c229S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c229t⟩
theorem c229t_closed : every (GhostNGram.checkLocal c229M c229S 1) c229t.values = true := by
  decide +kernel
noncomputable def c229 : VerifiedNonhalting4 := ⟨c229M,
  GhostNGram.check_neverHalts c229M c229S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c229t_closed)⟩
noncomputable def c230M : Machine 4 := unpackMachine4 11587119447
noncomputable def c230t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c0030f0cc0d00000fc00c40f2
noncomputable def c230S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c230t⟩
theorem c230t_closed : every (GhostNGram.checkLocal c230M c230S 1) c230t.values = true := by
  decide +kernel
noncomputable def c230 : VerifiedNonhalting4 := ⟨c230M,
  GhostNGram.check_neverHalts c230M c230S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c230t_closed)⟩
noncomputable def c231M : Machine 4 := unpackMachine4 14147119447
noncomputable def c231t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc0f2000c3c300c400d0000c0003f0c0d
noncomputable def c231S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c231t⟩
theorem c231t_closed : every (GhostNGram.checkLocal c231M c231S 1) c231t.values = true := by
  decide +kernel
noncomputable def c231 : VerifiedNonhalting4 := ⟨c231M,
  GhostNGram.check_neverHalts c231M c231S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c231t_closed)⟩
noncomputable def c232M : Machine 4 := unpackMachine4 20547119447
noncomputable def c232t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcf0d03c83c300c433100000c003f0c0d
noncomputable def c232S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c232t⟩
theorem c232t_closed : every (GhostNGram.checkLocal c232M c232S 1) c232t.values = true := by
  decide +kernel
noncomputable def c232 : VerifiedNonhalting4 := ⟨c232M,
  GhostNGram.check_neverHalts c232M c232S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c232t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part083
