import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part181
noncomputable def c101M : Machine 4 := unpackMachine4 14137917437
noncomputable def c101t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfffc3ff3ffcc3ef3f43c203f80f133f3cfcf0f0030f0c0c3c03f0cfd
noncomputable def c101S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c101t⟩
theorem c101t_closed : every (GhostNGram.checkLocal c101M c101S 1) c101t.values = true := by
  decide +kernel
noncomputable def c101 : VerifiedNonhalting4 := ⟨c101M,
  GhostNGram.check_neverHalts c101M c101S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c101t_closed)⟩
noncomputable def c102M : Machine 4 := unpackMachine4 15417917437
noncomputable def c102t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffc3c230f80fe03f00f100c3c3030f0cfd
noncomputable def c102S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c102t⟩
theorem c102t_closed : every (GhostNGram.checkLocal c102M c102S 1) c102t.values = true := by
  decide +kernel
noncomputable def c102 : VerifiedNonhalting4 := ⟨c102M,
  GhostNGram.check_neverHalts c102M c102S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c102t_closed)⟩
noncomputable def c103M : Machine 4 := unpackMachine4 16697917437
noncomputable def c103tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c4cfd0ff0ffcfff00fc33f0c3c00c3c30f0f3cfc
noncomputable def c103tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffcffefff83ff33fbcfe0f08c3e03f83fe
noncomputable def c103t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c103tl c103tr
noncomputable def c103S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c103t⟩
theorem c103tl_closed : every (GhostNGram.checkLocal c103M c103S 1) c103tl.values = true := by
  decide +kernel
theorem c103tr_closed : every (GhostNGram.checkLocal c103M c103S 1) c103tr.values = true := by
  decide +kernel
theorem c103t_closed : every (GhostNGram.checkLocal c103M c103S 1) c103t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c103tl c103tr (by decide +kernel) c103tl_closed c103tr_closed
noncomputable def c103 : VerifiedNonhalting4 := ⟨c103M,
  GhostNGram.check_neverHalts c103M c103S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c103t_closed)⟩
noncomputable def c104M : Machine 4 := unpackMachine4 20537917437
noncomputable def c104tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfff00f1f3f03fc3ff3c3c03f03f000c3c3030f0cfc
noncomputable def c104tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffc3fe3ff83ff30f80fe33f7cfd0f08cfe
noncomputable def c104t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c104tl c104tr
noncomputable def c104S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c104t⟩
theorem c104tl_closed : every (GhostNGram.checkLocal c104M c104S 1) c104tl.values = true := by
  decide +kernel
theorem c104tr_closed : every (GhostNGram.checkLocal c104M c104S 1) c104tr.values = true := by
  decide +kernel
theorem c104t_closed : every (GhostNGram.checkLocal c104M c104S 1) c104t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c104tl c104tr (by decide +kernel) c104tl_closed c104tr_closed
noncomputable def c104 : VerifiedNonhalting4 := ⟨c104M,
  GhostNGram.check_neverHalts c104M c104S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c104t_closed)⟩
noncomputable def c105M : Machine 4 := unpackMachine4 21817917437
noncomputable def c105tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x2f3c8daf9b4ccf236be6d333c80039b435ee000e6d2f3c80039b435ee36be6d2f79800048c9e660001233334800018000000000602f34800018035ee000060006b8000bac
noncomputable def c105tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x1aed7b6fb00000003281000c36eef100033dbbbc401ae01b6fb2f79b5edcbc9e66d7b72f2f79806dcbcbcf2f6be6d333cbdaf9b49e6601b72f0003000bbc4
noncomputable def c105tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 926569658804) c105tll c105tlr
noncomputable def c105trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x3771302000a000163a799bdaf6e59e6636bdb96f79bdaf6e5000005c4c0806b8daf6dd01aef6bdb7679980036a50000f6bea66f7980036a501ae000db76f798daf6e5
noncomputable def c105trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xc01b5f7c00335ed7df35eed7b5f3ef3cb5ed7cfccf2d7b5f3cd7b806d7cfbcf201b5f3c0000dbb8d6002a01b76f800ab5eddbe0000f6ee35b33c806d7cf
noncomputable def c105tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 47254) c105trl c105trr
noncomputable def c105t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 14351001) c105tl c105tr
noncomputable def c105S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x3dbb1b76f6bc6d7b5ed00da002c0018000), (unpackWindows 8 3 5 0xccf379e4d7b80d79e677bcc0030000), c105t⟩
theorem c105tll_closed : every (GhostNGram.checkLocal c105M c105S 2) c105tll.values = true := by
  decide +kernel
theorem c105tlr_closed : every (GhostNGram.checkLocal c105M c105S 2) c105tlr.values = true := by
  decide +kernel
theorem c105tl_closed : every (GhostNGram.checkLocal c105M c105S 2) c105tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 926569658804) c105tll c105tlr (by decide +kernel) c105tll_closed c105tlr_closed
theorem c105trl_closed : every (GhostNGram.checkLocal c105M c105S 2) c105trl.values = true := by
  decide +kernel
theorem c105trr_closed : every (GhostNGram.checkLocal c105M c105S 2) c105trr.values = true := by
  decide +kernel
theorem c105tr_closed : every (GhostNGram.checkLocal c105M c105S 2) c105tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 47254) c105trl c105trr (by decide +kernel) c105trl_closed c105trr_closed
theorem c105t_closed : every (GhostNGram.checkLocal c105M c105S 2) c105t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 14351001) c105tl c105tr (by decide +kernel) c105tl_closed c105tr_closed
noncomputable def c105 : VerifiedNonhalting4 := ⟨c105M,
  GhostNGram.check_neverHalts c105M c105S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c105t_closed)⟩
noncomputable def c106M : Machine 4 := unpackMachine4 23097917437
noncomputable def c106tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffc03c7cfc0ff0ffcf0f00fc00c3c3030f0cfc
noncomputable def c106tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffffe0ffcfff03f83fef3f43c230f8ffe
noncomputable def c106t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c106tl c106tr
noncomputable def c106S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c106t⟩
theorem c106tl_closed : every (GhostNGram.checkLocal c106M c106S 1) c106tl.values = true := by
  decide +kernel
theorem c106tr_closed : every (GhostNGram.checkLocal c106M c106S 1) c106tr.values = true := by
  decide +kernel
theorem c106t_closed : every (GhostNGram.checkLocal c106M c106S 1) c106t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c106tl c106tr (by decide +kernel) c106tl_closed c106tr_closed
noncomputable def c106 : VerifiedNonhalting4 := ⟨c106M,
  GhostNGram.check_neverHalts c106M c106S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c106t_closed)⟩
noncomputable def c107M : Machine 4 := unpackMachine4 121797457
noncomputable def c107t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30fec00cc3ecf08fc203fb0f130370fc00c00fc03c43c2
noncomputable def c107S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c107t⟩
theorem c107t_closed : every (GhostNGram.checkLocal c107M c107S 1) c107t.values = true := by
  decide +kernel
noncomputable def c107 : VerifiedNonhalting4 := ⟨c107M,
  GhostNGram.check_neverHalts c107M c107S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c107t_closed)⟩
noncomputable def c108M : Machine 4 := unpackMachine4 249797457
noncomputable def c108t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc3fb00330fb3c23f080fe000b0f130370fc00c00fc03c43c2
noncomputable def c108S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c108t⟩
theorem c108t_closed : every (GhostNGram.checkLocal c108M c108S 1) c108t.values = true := by
  decide +kernel
noncomputable def c108 : VerifiedNonhalting4 := ⟨c108M,
  GhostNGram.check_neverHalts c108M c108S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c108t_closed)⟩
noncomputable def c109M : Machine 4 := unpackMachine4 313797457
noncomputable def c109t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf00303f8fc230fb0fe0f0b0f130370fc00c00fc03c73c2
noncomputable def c109S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c109t⟩
theorem c109t_closed : every (GhostNGram.checkLocal c109M c109S 1) c109t.values = true := by
  decide +kernel
noncomputable def c109 : VerifiedNonhalting4 := ⟨c109M,
  GhostNGram.check_neverHalts c109M c109S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c109t_closed)⟩
noncomputable def c110M : Machine 4 := unpackMachine4 953797457
noncomputable def c110t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0cf03330cc0feff08c3ec3fb3c230343c203c403003f30fcc3c4fc2
noncomputable def c110S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c110t⟩
theorem c110t_closed : every (GhostNGram.checkLocal c110M c110S 1) c110t.values = true := by
  decide +kernel
noncomputable def c110 : VerifiedNonhalting4 := ⟨c110M,
  GhostNGram.check_neverHalts c110M c110S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c110t_closed)⟩
noncomputable def c111M : Machine 4 := unpackMachine4 7737837457
noncomputable def c111t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cc3e03f8c0d00c00fc03c43c2
noncomputable def c111S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c111t⟩
theorem c111t_closed : every (GhostNGram.checkLocal c111M c111S 1) c111t.values = true := by
  decide +kernel
noncomputable def c111 : VerifiedNonhalting4 := ⟨c111M,
  GhostNGram.check_neverHalts c111M c111S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c111t_closed)⟩
noncomputable def c112M : Machine 4 := unpackMachine4 9017837457
noncomputable def c112tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfcd3c34ccd3fc40f133c4c0d0ff33f003f333000c3030c3c0031
noncomputable def c112tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3c30f3ffbcfe0ffbffe03f8f3efcf8c3e3c083c2f0f8cfe
noncomputable def c112t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c112tl c112tr
noncomputable def c112S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c112t⟩
theorem c112tl_closed : every (GhostNGram.checkLocal c112M c112S 1) c112tl.values = true := by
  decide +kernel
theorem c112tr_closed : every (GhostNGram.checkLocal c112M c112S 1) c112tr.values = true := by
  decide +kernel
theorem c112t_closed : every (GhostNGram.checkLocal c112M c112S 1) c112t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c112tl c112tr (by decide +kernel) c112tl_closed c112tr_closed
noncomputable def c112 : VerifiedNonhalting4 := ⟨c112M,
  GhostNGram.check_neverHalts c112M c112S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c112t_closed)⟩
noncomputable def c113M : Machine 4 := unpackMachine4 20537837457
noncomputable def c113tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccd0fc4c0d3c343fc00c00f003f00f1
noncomputable def c113tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f0ff8ffe00fc0fe0f08c3e3cf8cfe
noncomputable def c113t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c113tl c113tr
noncomputable def c113S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c113t⟩
theorem c113tl_closed : every (GhostNGram.checkLocal c113M c113S 1) c113tl.values = true := by
  decide +kernel
theorem c113tr_closed : every (GhostNGram.checkLocal c113M c113S 1) c113tr.values = true := by
  decide +kernel
theorem c113t_closed : every (GhostNGram.checkLocal c113M c113S 1) c113t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c113tl c113tr (by decide +kernel) c113tl_closed c113tr_closed
noncomputable def c113 : VerifiedNonhalting4 := ⟨c113M,
  GhostNGram.check_neverHalts c113M c113S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c113t_closed)⟩
noncomputable def c114M : Machine 4 := unpackMachine4 21817837457
noncomputable def c114t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcc3e03f8c0d00c00fc03c43c2
noncomputable def c114S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c114t⟩
theorem c114t_closed : every (GhostNGram.checkLocal c114M c114S 1) c114t.values = true := by
  decide +kernel
noncomputable def c114 : VerifiedNonhalting4 := ⟨c114M,
  GhostNGram.check_neverHalts c114M c114S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c114t_closed)⟩
noncomputable def c115M : Machine 4 := unpackMachine4 249877457
noncomputable def c115t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c0303fb0feff0b3c23f08c3ec00b0f130f70fc00c00fc03c43c2
noncomputable def c115S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c115t⟩
theorem c115t_closed : every (GhostNGram.checkLocal c115M c115S 1) c115t.values = true := by
  decide +kernel
noncomputable def c115 : VerifiedNonhalting4 := ⟨c115M,
  GhostNGram.check_neverHalts c115M c115S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c115t_closed)⟩
noncomputable def c116M : Machine 4 := unpackMachine4 313877457
noncomputable def c116t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf00c003c00c0feff08c3ec3fb3c230f43c203c403003f30fcc3c4fc2
noncomputable def c116S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c116t⟩
theorem c116t_closed : every (GhostNGram.checkLocal c116M c116S 1) c116t.values = true := by
  decide +kernel
noncomputable def c116 : VerifiedNonhalting4 := ⟨c116M,
  GhostNGram.check_neverHalts c116M c116S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c116t_closed)⟩
noncomputable def c117M : Machine 4 := unpackMachine4 505877457
noncomputable def c117t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf00cc3e03f8c3d00c00fc03c43c2
noncomputable def c117S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c117t⟩
theorem c117t_closed : every (GhostNGram.checkLocal c117M c117S 1) c117t.values = true := by
  decide +kernel
noncomputable def c117 : VerifiedNonhalting4 := ⟨c117M,
  GhostNGram.check_neverHalts c117M c117S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c117t_closed)⟩
noncomputable def c118M : Machine 4 := unpackMachine4 569877457
noncomputable def c118t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf00cc3e03f8c3d00c00fc03c43c2
noncomputable def c118S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c118t⟩
theorem c118t_closed : every (GhostNGram.checkLocal c118M c118S 1) c118t.values = true := by
  decide +kernel
noncomputable def c118 : VerifiedNonhalting4 := ⟨c118M,
  GhostNGram.check_neverHalts c118M c118S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c118t_closed)⟩
noncomputable def c119M : Machine 4 := unpackMachine4 953877457
noncomputable def c119t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0ccc3e03f8c3d00c00fc03c43c2
noncomputable def c119S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c119t⟩
theorem c119t_closed : every (GhostNGram.checkLocal c119M c119S 1) c119t.values = true := by
  decide +kernel
noncomputable def c119 : VerifiedNonhalting4 := ⟨c119M,
  GhostNGram.check_neverHalts c119M c119S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c119t_closed)⟩
noncomputable def c120M : Machine 4 := unpackMachine4 1081877457
noncomputable def c120t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfef0cfc3d0f08c3ef3f00f100c00fc33f0c3d
noncomputable def c120S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c120t⟩
theorem c120t_closed : every (GhostNGram.checkLocal c120M c120S 1) c120t.values = true := by
  decide +kernel
noncomputable def c120 : VerifiedNonhalting4 := ⟨c120M,
  GhostNGram.check_neverHalts c120M c120S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c120t_closed)⟩
noncomputable def c121M : Machine 4 := unpackMachine4 7737917457
noncomputable def c121t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfe033c3c230f8f3e03c4c3d00c033003f0f3d
noncomputable def c121S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c121t⟩
theorem c121t_closed : every (GhostNGram.checkLocal c121M c121S 1) c121t.values = true := by
  decide +kernel
noncomputable def c121 : VerifiedNonhalting4 := ⟨c121M,
  GhostNGram.check_neverHalts c121M c121S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c121t_closed)⟩
noncomputable def c122M : Machine 4 := unpackMachine4 9017917457
noncomputable def c122tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xccc73fc30c433103f30fc00c3030c0f03fc
noncomputable def c122tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0230f4cfd3ff4cf1fcc40f1c3c7cf1
noncomputable def c122tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3889) c122tll c122tlr
noncomputable def c122trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30fe30fbc3e03f8fc2f3083c2cf0bfc2
noncomputable def c122trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33cf033f0cf0f3cffef3f83fecffbffe
noncomputable def c122tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c122trl c122trr
noncomputable def c122t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3266) c122tl c122tr
noncomputable def c122S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c122t⟩
theorem c122tll_closed : every (GhostNGram.checkLocal c122M c122S 1) c122tll.values = true := by
  decide +kernel
theorem c122tlr_closed : every (GhostNGram.checkLocal c122M c122S 1) c122tlr.values = true := by
  decide +kernel
theorem c122tl_closed : every (GhostNGram.checkLocal c122M c122S 1) c122tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3889) c122tll c122tlr (by decide +kernel) c122tll_closed c122tlr_closed
theorem c122trl_closed : every (GhostNGram.checkLocal c122M c122S 1) c122trl.values = true := by
  decide +kernel
theorem c122trr_closed : every (GhostNGram.checkLocal c122M c122S 1) c122trr.values = true := by
  decide +kernel
theorem c122tr_closed : every (GhostNGram.checkLocal c122M c122S 1) c122tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c122trl c122trr (by decide +kernel) c122trl_closed c122trr_closed
theorem c122t_closed : every (GhostNGram.checkLocal c122M c122S 1) c122t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3266) c122tl c122tr (by decide +kernel) c122tl_closed c122tr_closed
noncomputable def c122 : VerifiedNonhalting4 := ⟨c122M,
  GhostNGram.check_neverHalts c122M c122S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c122t_closed)⟩
noncomputable def c123M : Machine 4 := unpackMachine4 20537917457
noncomputable def c123tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33f43f130f43fc00c03f003f00f1
noncomputable def c123tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcffe03fccfe0f08c3e03f83fe
noncomputable def c123t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c123tl c123tr
noncomputable def c123S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c123t⟩
theorem c123tl_closed : every (GhostNGram.checkLocal c123M c123S 1) c123tl.values = true := by
  decide +kernel
theorem c123tr_closed : every (GhostNGram.checkLocal c123M c123S 1) c123tr.values = true := by
  decide +kernel
theorem c123t_closed : every (GhostNGram.checkLocal c123M c123S 1) c123t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c123tl c123tr (by decide +kernel) c123tl_closed c123tr_closed
noncomputable def c123 : VerifiedNonhalting4 := ⟨c123M,
  GhostNGram.check_neverHalts c123M c123S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c123t_closed)⟩
noncomputable def c124M : Machine 4 := unpackMachine4 21817917457
noncomputable def c124t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffcffe03fccfe30f80fe0ff8ffd30f4cfd03c403003f03fc0fc43c2
noncomputable def c124S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c124t⟩
theorem c124t_closed : every (GhostNGram.checkLocal c124M c124S 1) c124t.values = true := by
  decide +kernel
noncomputable def c124 : VerifiedNonhalting4 := ⟨c124M,
  GhostNGram.check_neverHalts c124M c124S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c124t_closed)⟩
noncomputable def c125M : Machine 4 := unpackMachine4 1465765497
noncomputable def c125tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc020f0b0f1c0c40f133c70fc0ff303c00c303003f33fc
noncomputable def c125tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333cfcfcff8c03303f0fe33fbc3e3f08c3e03f83fe
noncomputable def c125t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13250) c125tl c125tr
noncomputable def c125S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c125t⟩
theorem c125tl_closed : every (GhostNGram.checkLocal c125M c125S 1) c125tl.values = true := by
  decide +kernel
theorem c125tr_closed : every (GhostNGram.checkLocal c125M c125S 1) c125tr.values = true := by
  decide +kernel
theorem c125t_closed : every (GhostNGram.checkLocal c125M c125S 1) c125t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13250) c125tl c125tr (by decide +kernel) c125tl_closed c125tr_closed
noncomputable def c125 : VerifiedNonhalting4 := ⟨c125M,
  GhostNGram.check_neverHalts c125M c125S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c125t_closed)⟩
noncomputable def c126M : Machine 4 := unpackMachine4 2105765497
noncomputable def c126tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33c2f0083c233c40f1c3c7cf1cff30fc0ff303c00c303003f3c31
noncomputable def c126tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfcf303cccffffb3fe3ff8c33f3fb0fe33fbc3eff08c3e03f83fe
noncomputable def c126t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4034) c126tl c126tr
noncomputable def c126S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c126t⟩
theorem c126tl_closed : every (GhostNGram.checkLocal c126M c126S 1) c126tl.values = true := by
  decide +kernel
theorem c126tr_closed : every (GhostNGram.checkLocal c126M c126S 1) c126tr.values = true := by
  decide +kernel
theorem c126t_closed : every (GhostNGram.checkLocal c126M c126S 1) c126t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4034) c126tl c126tr (by decide +kernel) c126tl_closed c126tr_closed
noncomputable def c126 : VerifiedNonhalting4 := ⟨c126M,
  GhostNGram.check_neverHalts c126M c126S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c126t_closed)⟩
noncomputable def c127M : Machine 4 := unpackMachine4 2617773497
noncomputable def c127tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xcf0b300200f0b30f1303c430f130034c03100ff0c3fc003f00030c00c0c030303f000f1
noncomputable def c127tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xcc33f300f0c33cc3fecc3f803fe0c03cc0fe3c0f800fe0c0f80fc20ff0b3fc2cc0f830fe
noncomputable def c127t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209858) c127tl c127tr
noncomputable def c127S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xcc3300), c127t⟩
theorem c127tl_closed : every (GhostNGram.checkLocal c127M c127S 2) c127tl.values = true := by
  decide +kernel
theorem c127tr_closed : every (GhostNGram.checkLocal c127M c127S 2) c127tr.values = true := by
  decide +kernel
theorem c127t_closed : every (GhostNGram.checkLocal c127M c127S 2) c127t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209858) c127tl c127tr (by decide +kernel) c127tl_closed c127tr_closed
noncomputable def c127 : VerifiedNonhalting4 := ⟨c127M,
  GhostNGram.check_neverHalts c127M c127S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c127t_closed)⟩
noncomputable def c128M : Machine 4 := unpackMachine4 2617781497
noncomputable def c128tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30cdc0340cd33c40f1c3c400d00c43fccff00fc00c3030c3f3031
noncomputable def c128tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfcf303cccf0ffb0fe33fb3fef0f8fc230f83c2cf34c02cf080fe
noncomputable def c128t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c128tl c128tr
noncomputable def c128S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c128t⟩
theorem c128tl_closed : every (GhostNGram.checkLocal c128M c128S 1) c128tl.values = true := by
  decide +kernel
theorem c128tr_closed : every (GhostNGram.checkLocal c128M c128S 1) c128tr.values = true := by
  decide +kernel
theorem c128t_closed : every (GhostNGram.checkLocal c128M c128S 1) c128t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c128tl c128tr (by decide +kernel) c128tl_closed c128tr_closed
noncomputable def c128 : VerifiedNonhalting4 := ⟨c128M,
  GhostNGram.check_neverHalts c128M c128S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c128t_closed)⟩
noncomputable def c129M : Machine 4 := unpackMachine4 2617789497
noncomputable def c129tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x300c703fc30ff300fc000c0c030003f003fc
noncomputable def c129tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc0f0b300200f08c00dc03c430f1cc3c70002
noncomputable def c129tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c129tll c129tlr
noncomputable def c129trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3f8303e3c0f83fc203f0b0fc233f0b3fc2
noncomputable def c129trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcc33c300f0c33f03fe0c3fb30fe00ff8c3fe
noncomputable def c129tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196862) c129trl c129trr
noncomputable def c129t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50114) c129tl c129tr
noncomputable def c129S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 5 3 2 0x330ccc00), c129t⟩
theorem c129tll_closed : every (GhostNGram.checkLocal c129M c129S 2) c129tll.values = true := by
  decide +kernel
theorem c129tlr_closed : every (GhostNGram.checkLocal c129M c129S 2) c129tlr.values = true := by
  decide +kernel
theorem c129tl_closed : every (GhostNGram.checkLocal c129M c129S 2) c129tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c129tll c129tlr (by decide +kernel) c129tll_closed c129tlr_closed
theorem c129trl_closed : every (GhostNGram.checkLocal c129M c129S 2) c129trl.values = true := by
  decide +kernel
theorem c129trr_closed : every (GhostNGram.checkLocal c129M c129S 2) c129trr.values = true := by
  decide +kernel
theorem c129tr_closed : every (GhostNGram.checkLocal c129M c129S 2) c129tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196862) c129trl c129trr (by decide +kernel) c129trl_closed c129trr_closed
theorem c129t_closed : every (GhostNGram.checkLocal c129M c129S 2) c129t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50114) c129tl c129tr (by decide +kernel) c129tl_closed c129tr_closed
noncomputable def c129 : VerifiedNonhalting4 := ⟨c129M,
  GhostNGram.check_neverHalts c129M c129S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c129t_closed)⟩
noncomputable def c130M : Machine 4 := unpackMachine4 2617813497
noncomputable def c130tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x36d49ab4000d1526ad0d5e4549ab4e5791526ad00002a2a898000000006030530000180c3cc00006000030009ab4
noncomputable def c130tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x6adb6a8f0af2a005b78006aaa2a8f0af2aa8aa3c0d5e012dab4e579b526ad0d5e02c9ab4e5780b26ad395e012dab4
noncomputable def c130tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 918700726964) c130tlll c130tllr
noncomputable def c130tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xd5c6d517a9e5700002c94d5c45517a9e5711545ea6b82800399935700000a04000000328100011544a06b878003999
noncomputable def c130tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xd5e02db555000db545554d5e6d51555e579b545554d5e455155535700b6dea795c02db7a9000d154555795e4551555
noncomputable def c130tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3941820864425) c130tlrl c130tlrr
noncomputable def c130tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3009391536368) c130tll c130tlr
noncomputable def c130trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x9696000a000123b059800048ec3e60001238000012d302e5700001f66b828000302ae1e0000c08000292d302
noncomputable def c130trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xd5c012d6bee571b525af8d5c02c96bee5700b25afb95c45496be357004b5a5b95c012d69635711525af8d5c6d496be
noncomputable def c130trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 72652438) c130trll c130trlr
noncomputable def c130trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2bcad92de6201aaa4b798abcaa92de6201ab64b798ab8280096ce000aa8a931ab87aa2a4c6ae1f6da931ab8780096ce
noncomputable def c130trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2bca8009c3701ab6dab09ebcadb6ac27af2a005b09c06aaa2ac27af2a96b798ab8780164ee01aa000309ebcaaa2ac27
noncomputable def c130trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 28627885666) c130trrl c130trrr
noncomputable def c130tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3941707470526) c130trl c130trr
noncomputable def c130t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3942246102357) c130tl c130tr
noncomputable def c130S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0x5b6005b6a8c551025b6da951502c9da9315240048000), (unpackWindows 10 3 5 0x395e1abce5706ae2bca80d5ae1e001ab828000), c130t⟩
theorem c130tlll_closed : every (GhostNGram.checkLocal c130M c130S 2) c130tlll.values = true := by
  decide +kernel
theorem c130tllr_closed : every (GhostNGram.checkLocal c130M c130S 2) c130tllr.values = true := by
  decide +kernel
theorem c130tll_closed : every (GhostNGram.checkLocal c130M c130S 2) c130tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 918700726964) c130tlll c130tllr (by decide +kernel) c130tlll_closed c130tllr_closed
theorem c130tlrl_closed : every (GhostNGram.checkLocal c130M c130S 2) c130tlrl.values = true := by
  decide +kernel
theorem c130tlrr_closed : every (GhostNGram.checkLocal c130M c130S 2) c130tlrr.values = true := by
  decide +kernel
theorem c130tlr_closed : every (GhostNGram.checkLocal c130M c130S 2) c130tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3941820864425) c130tlrl c130tlrr (by decide +kernel) c130tlrl_closed c130tlrr_closed
theorem c130tl_closed : every (GhostNGram.checkLocal c130M c130S 2) c130tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3009391536368) c130tll c130tlr (by decide +kernel) c130tll_closed c130tlr_closed
theorem c130trll_closed : every (GhostNGram.checkLocal c130M c130S 2) c130trll.values = true := by
  decide +kernel
theorem c130trlr_closed : every (GhostNGram.checkLocal c130M c130S 2) c130trlr.values = true := by
  decide +kernel
theorem c130trl_closed : every (GhostNGram.checkLocal c130M c130S 2) c130trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 72652438) c130trll c130trlr (by decide +kernel) c130trll_closed c130trlr_closed
theorem c130trrl_closed : every (GhostNGram.checkLocal c130M c130S 2) c130trrl.values = true := by
  decide +kernel
theorem c130trrr_closed : every (GhostNGram.checkLocal c130M c130S 2) c130trrr.values = true := by
  decide +kernel
theorem c130trr_closed : every (GhostNGram.checkLocal c130M c130S 2) c130trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 28627885666) c130trrl c130trrr (by decide +kernel) c130trrl_closed c130trrr_closed
theorem c130tr_closed : every (GhostNGram.checkLocal c130M c130S 2) c130tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3941707470526) c130trl c130trr (by decide +kernel) c130trl_closed c130trr_closed
theorem c130t_closed : every (GhostNGram.checkLocal c130M c130S 2) c130t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3942246102357) c130tl c130tr (by decide +kernel) c130tl_closed c130tr_closed
noncomputable def c130 : VerifiedNonhalting4 := ⟨c130M,
  GhostNGram.check_neverHalts c130M c130S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c130t_closed)⟩
noncomputable def c131M : Machine 4 := unpackMachine4 2617829497
noncomputable def c131tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcff30fc0ff33f000c3030c3c00fc
noncomputable def c131tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x300b0cdcf34ff103c70f133c700d
noncomputable def c131tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12337) c131tll c131tlr
noncomputable def c131tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3f3cc0f333cffe0ffb3fefff8cfe03fb0fe30f83c2cf08fc2f0fbcfe
noncomputable def c131t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3842) c131tl c131tr
noncomputable def c131S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c131t⟩
theorem c131tll_closed : every (GhostNGram.checkLocal c131M c131S 1) c131tll.values = true := by
  decide +kernel
theorem c131tlr_closed : every (GhostNGram.checkLocal c131M c131S 1) c131tlr.values = true := by
  decide +kernel
theorem c131tl_closed : every (GhostNGram.checkLocal c131M c131S 1) c131tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12337) c131tll c131tlr (by decide +kernel) c131tll_closed c131tlr_closed
theorem c131tr_closed : every (GhostNGram.checkLocal c131M c131S 1) c131tr.values = true := by
  decide +kernel
theorem c131t_closed : every (GhostNGram.checkLocal c131M c131S 1) c131t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3842) c131tl c131tr (by decide +kernel) c131tl_closed c131tr_closed
noncomputable def c131 : VerifiedNonhalting4 := ⟨c131M,
  GhostNGram.check_neverHalts c131M c131S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c131t_closed)⟩
noncomputable def c132M : Machine 4 := unpackMachine4 2617861497
noncomputable def c132tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c703130c7c31c3f03fc00c303003f33fc
noncomputable def c132tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33fdc3f4cfdf3f4c3d33c7cf1c0f7c3d
noncomputable def c132tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c132tll c132tlr
noncomputable def c132trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fbfc230fbc3e0f0b3c2fff4c02f008fc2
noncomputable def c132trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcffff8c0f333f3fe33fbcfe0ff8ffe
noncomputable def c132tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12542) c132trl c132trr
noncomputable def c132t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c132tl c132tr
noncomputable def c132S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c132t⟩
theorem c132tll_closed : every (GhostNGram.checkLocal c132M c132S 1) c132tll.values = true := by
  decide +kernel
theorem c132tlr_closed : every (GhostNGram.checkLocal c132M c132S 1) c132tlr.values = true := by
  decide +kernel
theorem c132tl_closed : every (GhostNGram.checkLocal c132M c132S 1) c132tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c132tll c132tlr (by decide +kernel) c132tll_closed c132tlr_closed
theorem c132trl_closed : every (GhostNGram.checkLocal c132M c132S 1) c132trl.values = true := by
  decide +kernel
theorem c132trr_closed : every (GhostNGram.checkLocal c132M c132S 1) c132trr.values = true := by
  decide +kernel
theorem c132tr_closed : every (GhostNGram.checkLocal c132M c132S 1) c132tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12542) c132trl c132trr (by decide +kernel) c132trl_closed c132trr_closed
theorem c132t_closed : every (GhostNGram.checkLocal c132M c132S 1) c132t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c132tl c132tr (by decide +kernel) c132tl_closed c132tr_closed
noncomputable def c132 : VerifiedNonhalting4 := ⟨c132M,
  GhostNGram.check_neverHalts c132M c132S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c132t_closed)⟩
noncomputable def c133M : Machine 4 := unpackMachine4 2617869497
noncomputable def c133tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcff4c02c0f70f133c70fdc0c43fccff00fc00c3030c3f00f1
noncomputable def c133tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccf3f3cffe0ffb3fe303c0fec3f8c3ecf08fc2f0f8cfe
noncomputable def c133t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c133tl c133tr
noncomputable def c133S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c133t⟩
theorem c133tl_closed : every (GhostNGram.checkLocal c133M c133S 1) c133tl.values = true := by
  decide +kernel
theorem c133tr_closed : every (GhostNGram.checkLocal c133M c133S 1) c133tr.values = true := by
  decide +kernel
theorem c133t_closed : every (GhostNGram.checkLocal c133M c133S 1) c133t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c133tl c133tr (by decide +kernel) c133tl_closed c133tr_closed
noncomputable def c133 : VerifiedNonhalting4 := ⟨c133M,
  GhostNGram.check_neverHalts c133M c133S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c133t_closed)⟩
noncomputable def c134M : Machine 4 := unpackMachine4 2617893497
noncomputable def c134tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fc3fc00fcc3f03f000c303033c33f0
noncomputable def c134tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30fdcfc4ff1c0f4cf1c0c40f1c3c43f1
noncomputable def c134tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13308) c134tll c134tlr
noncomputable def c134trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30fe30fbc3e03fb3c2cff4c020f08fc2
noncomputable def c134trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f3cc0f333cffef3f83fecffbffe
noncomputable def c134tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c134trl c134trr
noncomputable def c134t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c134tl c134tr
noncomputable def c134S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c134t⟩
theorem c134tll_closed : every (GhostNGram.checkLocal c134M c134S 1) c134tll.values = true := by
  decide +kernel
theorem c134tlr_closed : every (GhostNGram.checkLocal c134M c134S 1) c134tlr.values = true := by
  decide +kernel
theorem c134tl_closed : every (GhostNGram.checkLocal c134M c134S 1) c134tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13308) c134tll c134tlr (by decide +kernel) c134tll_closed c134tlr_closed
theorem c134trl_closed : every (GhostNGram.checkLocal c134M c134S 1) c134trl.values = true := by
  decide +kernel
theorem c134trr_closed : every (GhostNGram.checkLocal c134M c134S 1) c134trr.values = true := by
  decide +kernel
theorem c134tr_closed : every (GhostNGram.checkLocal c134M c134S 1) c134tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c134trl c134trr (by decide +kernel) c134trl_closed c134trr_closed
theorem c134t_closed : every (GhostNGram.checkLocal c134M c134S 1) c134t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c134tl c134tr (by decide +kernel) c134tl_closed c134tr_closed
noncomputable def c134 : VerifiedNonhalting4 := ⟨c134M,
  GhostNGram.check_neverHalts c134M c134S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c134t_closed)⟩
noncomputable def c135M : Machine 4 := unpackMachine4 2617901497
noncomputable def c135tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc02c3f73fd3fc70f133c703dc0c43fccff00fc00c3030c3f00f1
noncomputable def c135tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfcf303cccf3ff83fecffbffe33f80fec3f8c3ecf08fc2f0fbcfe
noncomputable def c135t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c135tl c135tr
noncomputable def c135S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c135t⟩
theorem c135tl_closed : every (GhostNGram.checkLocal c135M c135S 1) c135tl.values = true := by
  decide +kernel
theorem c135tr_closed : every (GhostNGram.checkLocal c135M c135S 1) c135tr.values = true := by
  decide +kernel
theorem c135t_closed : every (GhostNGram.checkLocal c135M c135S 1) c135t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c135tl c135tr (by decide +kernel) c135tl_closed c135tr_closed
noncomputable def c135 : VerifiedNonhalting4 := ⟨c135M,
  GhostNGram.check_neverHalts c135M c135S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c135t_closed)⟩
noncomputable def c136M : Machine 4 := unpackMachine4 3897765497
noncomputable def c136t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30fe303cc3ecf08fc203fb0f1c00b0fc00c00fc03c43c2
noncomputable def c136S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c136t⟩
theorem c136t_closed : every (GhostNGram.checkLocal c136M c136S 1) c136t.values = true := by
  decide +kernel
noncomputable def c136 : VerifiedNonhalting4 := ⟨c136M,
  GhostNGram.check_neverHalts c136M c136S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c136t_closed)⟩
noncomputable def c137M : Machine 4 := unpackMachine4 5305765497
noncomputable def c137tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0f8fc230f83c233c4c02cf080f1cff0031c3f0030c0c00fc0ff30f1
noncomputable def c137tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfcf0f3f3cfc33cc0f033cccf003c003c00c3fec3f8cfecffb00f
noncomputable def c137t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c137tl c137tr
noncomputable def c137S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c137t⟩
theorem c137tl_closed : every (GhostNGram.checkLocal c137M c137S 1) c137tl.values = true := by
  decide +kernel
theorem c137tr_closed : every (GhostNGram.checkLocal c137M c137S 1) c137tr.values = true := by
  decide +kernel
theorem c137t_closed : every (GhostNGram.checkLocal c137M c137S 1) c137t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c137tl c137tr (by decide +kernel) c137tl_closed c137tr_closed
noncomputable def c137 : VerifiedNonhalting4 := ⟨c137M,
  GhostNGram.check_neverHalts c137M c137S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c137t_closed)⟩
noncomputable def c138M : Machine 4 := unpackMachine4 5625765497
noncomputable def c138tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0c4031c0c4c31c3f03fc00c303003f33fc
noncomputable def c138tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fc20f0b3c23f08c02c3c4cf1f3c7c02
noncomputable def c138tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c138tll c138tlr
noncomputable def c138trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3fe3ffbffe33fbcfef0f80fec3f83fe
noncomputable def c138trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcf333c3cfcf3c0cf003f00f303f0cf
noncomputable def c138tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12291) c138trl c138trr
noncomputable def c138t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c138tl c138tr
noncomputable def c138S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c138t⟩
theorem c138tll_closed : every (GhostNGram.checkLocal c138M c138S 1) c138tll.values = true := by
  decide +kernel
theorem c138tlr_closed : every (GhostNGram.checkLocal c138M c138S 1) c138tlr.values = true := by
  decide +kernel
theorem c138tl_closed : every (GhostNGram.checkLocal c138M c138S 1) c138tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c138tll c138tlr (by decide +kernel) c138tll_closed c138tlr_closed
theorem c138trl_closed : every (GhostNGram.checkLocal c138M c138S 1) c138trl.values = true := by
  decide +kernel
theorem c138trr_closed : every (GhostNGram.checkLocal c138M c138S 1) c138trr.values = true := by
  decide +kernel
theorem c138tr_closed : every (GhostNGram.checkLocal c138M c138S 1) c138tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12291) c138trl c138trr (by decide +kernel) c138trl_closed c138trr_closed
theorem c138t_closed : every (GhostNGram.checkLocal c138M c138S 1) c138t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c138tl c138tr (by decide +kernel) c138tl_closed c138tr_closed
noncomputable def c138 : VerifiedNonhalting4 := ⟨c138M,
  GhostNGram.check_neverHalts c138M c138S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c138t_closed)⟩
noncomputable def c139M : Machine 4 := unpackMachine4 5945765497
noncomputable def c139tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f1cff0c3103c70fc00c303003f03fc
noncomputable def c139tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0fbfc230fb3c2f3c7c020f08fc2
noncomputable def c139tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3313) c139tll c139tlr
noncomputable def c139trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30333ffbffe00cc3fec3f8cfef3fb3fe
noncomputable def c139trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f3c3cfcf3f0cfc03cc0f033cccf
noncomputable def c139tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15) c139trl c139trr
noncomputable def c139t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c139tl c139tr
noncomputable def c139S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c139t⟩
theorem c139tll_closed : every (GhostNGram.checkLocal c139M c139S 1) c139tll.values = true := by
  decide +kernel
theorem c139tlr_closed : every (GhostNGram.checkLocal c139M c139S 1) c139tlr.values = true := by
  decide +kernel
theorem c139tl_closed : every (GhostNGram.checkLocal c139M c139S 1) c139tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3313) c139tll c139tlr (by decide +kernel) c139tll_closed c139tlr_closed
theorem c139trl_closed : every (GhostNGram.checkLocal c139M c139S 1) c139trl.values = true := by
  decide +kernel
theorem c139trr_closed : every (GhostNGram.checkLocal c139M c139S 1) c139trr.values = true := by
  decide +kernel
theorem c139tr_closed : every (GhostNGram.checkLocal c139M c139S 1) c139tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15) c139trl c139trr (by decide +kernel) c139trl_closed c139trr_closed
theorem c139t_closed : every (GhostNGram.checkLocal c139M c139S 1) c139t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c139tl c139tr (by decide +kernel) c139tl_closed c139tr_closed
noncomputable def c139 : VerifiedNonhalting4 := ⟨c139M,
  GhostNGram.check_neverHalts c139M c139S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c139t_closed)⟩
noncomputable def c140M : Machine 4 := unpackMachine4 6265765497
noncomputable def c140tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0f80fe3f083c2cf08c3ec3c73fc03c70fc00c00fc0ff0cf1
noncomputable def c140tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcf3cfcf333c0cfc33c3cfc03f033003f3fe33f83fe00ccc0f
noncomputable def c140t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12542) c140tl c140tr
noncomputable def c140S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c140t⟩
theorem c140tl_closed : every (GhostNGram.checkLocal c140M c140S 1) c140tl.values = true := by
  decide +kernel
theorem c140tr_closed : every (GhostNGram.checkLocal c140M c140S 1) c140tr.values = true := by
  decide +kernel
theorem c140t_closed : every (GhostNGram.checkLocal c140M c140S 1) c140t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12542) c140tl c140tr (by decide +kernel) c140tl_closed c140tr_closed
noncomputable def c140 : VerifiedNonhalting4 := ⟨c140M,
  GhostNGram.check_neverHalts c140M c140S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c140t_closed)⟩
noncomputable def c141M : Machine 4 := unpackMachine4 7993765497
noncomputable def c141tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf080f1c3c40fc00c003cc0f30fc
noncomputable def c141tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303f003300f0fe3f08c3e03f8003
noncomputable def c141t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13250) c141tl c141tr
noncomputable def c141S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c141t⟩
theorem c141tl_closed : every (GhostNGram.checkLocal c141M c141S 1) c141tl.values = true := by
  decide +kernel
theorem c141tr_closed : every (GhostNGram.checkLocal c141M c141S 1) c141tr.values = true := by
  decide +kernel
theorem c141t_closed : every (GhostNGram.checkLocal c141M c141S 1) c141t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13250) c141tl c141tr (by decide +kernel) c141tl_closed c141tr_closed
noncomputable def c141 : VerifiedNonhalting4 := ⟨c141M,
  GhostNGram.check_neverHalts c141M c141S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c141t_closed)⟩
noncomputable def c142M : Machine 4 := unpackMachine4 9017773497
noncomputable def c142t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303cc3e03f800d00c00fc03c43c2
noncomputable def c142S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c142t⟩
theorem c142t_closed : every (GhostNGram.checkLocal c142M c142S 1) c142t.values = true := by
  decide +kernel
noncomputable def c142 : VerifiedNonhalting4 := ⟨c142M,
  GhostNGram.check_neverHalts c142M c142S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c142t_closed)⟩
noncomputable def c143M : Machine 4 := unpackMachine4 9017781497
noncomputable def c143tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc34cf10fc400d0ff003100c303003f00f1
noncomputable def c143tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f3cffe303cccf03f8cfe0f08c3ef0f83fe
noncomputable def c143t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c143tl c143tr
noncomputable def c143S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c143t⟩
theorem c143tl_closed : every (GhostNGram.checkLocal c143M c143S 1) c143tl.values = true := by
  decide +kernel
theorem c143tr_closed : every (GhostNGram.checkLocal c143M c143S 1) c143tr.values = true := by
  decide +kernel
theorem c143t_closed : every (GhostNGram.checkLocal c143M c143S 1) c143t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c143tl c143tr (by decide +kernel) c143tl_closed c143tr_closed
noncomputable def c143 : VerifiedNonhalting4 := ⟨c143M,
  GhostNGram.check_neverHalts c143M c143S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c143t_closed)⟩
noncomputable def c144M : Machine 4 := unpackMachine4 9017789497
noncomputable def c144t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0f0f08c3e03f800d00c00fc03c4002
noncomputable def c144S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c144t⟩
theorem c144t_closed : every (GhostNGram.checkLocal c144M c144S 1) c144t.values = true := by
  decide +kernel
noncomputable def c144 : VerifiedNonhalting4 := ⟨c144M,
  GhostNGram.check_neverHalts c144M c144S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c144t_closed)⟩
noncomputable def c145M : Machine 4 := unpackMachine4 9017813497
noncomputable def c145t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303cc3e03f800d00c00fc03c43c2
noncomputable def c145S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c145t⟩
theorem c145t_closed : every (GhostNGram.checkLocal c145M c145S 1) c145t.values = true := by
  decide +kernel
noncomputable def c145 : VerifiedNonhalting4 := ⟨c145M,
  GhostNGram.check_neverHalts c145M c145S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c145t_closed)⟩
noncomputable def c146M : Machine 4 := unpackMachine4 9017821497
noncomputable def c146tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf020c34c023fc40f133c400d0ff33f003f333000c3030c3c0031
noncomputable def c146tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333cfcf303cffefff8f0ff3f80fe33f8f3e30fbc3efcf83fe
noncomputable def c146t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c146tl c146tr
noncomputable def c146S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c146t⟩
theorem c146tl_closed : every (GhostNGram.checkLocal c146M c146S 1) c146tl.values = true := by
  decide +kernel
theorem c146tr_closed : every (GhostNGram.checkLocal c146M c146S 1) c146tr.values = true := by
  decide +kernel
theorem c146t_closed : every (GhostNGram.checkLocal c146M c146S 1) c146t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c146tl c146tr (by decide +kernel) c146tl_closed c146tr_closed
noncomputable def c146 : VerifiedNonhalting4 := ⟨c146M,
  GhostNGram.check_neverHalts c146M c146S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c146t_closed)⟩
noncomputable def c147M : Machine 4 := unpackMachine4 9017829497
noncomputable def c147t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0f0f08c3e03f800d00c00fc03c4002
noncomputable def c147S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c147t⟩
theorem c147t_closed : every (GhostNGram.checkLocal c147M c147S 1) c147t.values = true := by
  decide +kernel
noncomputable def c147 : VerifiedNonhalting4 := ⟨c147M,
  GhostNGram.check_neverHalts c147M c147S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c147t_closed)⟩
noncomputable def c148M : Machine 4 := unpackMachine4 9017861497
noncomputable def c148tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcf7c02f3c4ff100f4c3103c40fc00c30300ff0cf1
noncomputable def c148tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccf3f3cffefff8c0f33fbcfe30fbc3e03f83fe
noncomputable def c148t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c148tl c148tr
noncomputable def c148S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c148t⟩
theorem c148tl_closed : every (GhostNGram.checkLocal c148M c148S 1) c148tl.values = true := by
  decide +kernel
theorem c148tr_closed : every (GhostNGram.checkLocal c148M c148S 1) c148tr.values = true := by
  decide +kernel
theorem c148t_closed : every (GhostNGram.checkLocal c148M c148S 1) c148t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c148tl c148tr (by decide +kernel) c148tl_closed c148tr_closed
noncomputable def c148 : VerifiedNonhalting4 := ⟨c148M,
  GhostNGram.check_neverHalts c148M c148S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c148t_closed)⟩
noncomputable def c149M : Machine 4 := unpackMachine4 9017893497
noncomputable def c149tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c20fc403d0cf43fc00c00f003f00f1
noncomputable def c149tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcf303cf0f333c3fe3cf80fe33f8ffe
noncomputable def c149t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c149tl c149tr
noncomputable def c149S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c149t⟩
theorem c149tl_closed : every (GhostNGram.checkLocal c149M c149S 1) c149tl.values = true := by
  decide +kernel
theorem c149tr_closed : every (GhostNGram.checkLocal c149M c149S 1) c149tr.values = true := by
  decide +kernel
theorem c149t_closed : every (GhostNGram.checkLocal c149M c149S 1) c149t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c149tl c149tr (by decide +kernel) c149tl_closed c149tr_closed
noncomputable def c149 : VerifiedNonhalting4 := ⟨c149M,
  GhostNGram.check_neverHalts c149M c149S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c149t_closed)⟩
noncomputable def c150M : Machine 4 := unpackMachine4 9017901497
noncomputable def c150t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303cc3e03f803d00c00fc03c43c2
noncomputable def c150S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c150t⟩
theorem c150t_closed : every (GhostNGram.checkLocal c150M c150S 1) c150t.values = true := by
  decide +kernel
noncomputable def c150 : VerifiedNonhalting4 := ⟨c150M,
  GhostNGram.check_neverHalts c150M c150S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c150t_closed)⟩
noncomputable def c151M : Machine 4 := unpackMachine4 11705765497
noncomputable def c151tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33130ff00031300c400fc000c0c030300f003fc
noncomputable def c151tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfc20c30b30c200f083002003c430f1cc3c73002
noncomputable def c151tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49969) c151tll c151tlr
noncomputable def c151trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3cc3f803fe30ff800fecff08303e3c0f830fe
noncomputable def c151trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x330cf00c3cc30f0c33c000f0300c3c03cf00c300f
noncomputable def c151tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208899) c151trl c151trr
noncomputable def c151t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16322) c151tl c151tr
noncomputable def c151S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0x3c3300), (unpackWindows 4 3 2 0xcc3300), c151t⟩
theorem c151tll_closed : every (GhostNGram.checkLocal c151M c151S 2) c151tll.values = true := by
  decide +kernel
theorem c151tlr_closed : every (GhostNGram.checkLocal c151M c151S 2) c151tlr.values = true := by
  decide +kernel
theorem c151tl_closed : every (GhostNGram.checkLocal c151M c151S 2) c151tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49969) c151tll c151tlr (by decide +kernel) c151tll_closed c151tlr_closed
theorem c151trl_closed : every (GhostNGram.checkLocal c151M c151S 2) c151trl.values = true := by
  decide +kernel
theorem c151trr_closed : every (GhostNGram.checkLocal c151M c151S 2) c151trr.values = true := by
  decide +kernel
theorem c151tr_closed : every (GhostNGram.checkLocal c151M c151S 2) c151tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208899) c151trl c151trr (by decide +kernel) c151trl_closed c151trr_closed
theorem c151t_closed : every (GhostNGram.checkLocal c151M c151S 2) c151t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16322) c151tl c151tr (by decide +kernel) c151tl_closed c151tr_closed
noncomputable def c151 : VerifiedNonhalting4 := ⟨c151M,
  GhostNGram.check_neverHalts c151M c151S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c151t_closed)⟩
noncomputable def c152M : Machine 4 := unpackMachine4 12025765497
noncomputable def c152tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc3e3c083c23fc40f133c4c020ff33f003f333000c3030c3c0031
noncomputable def c152tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfcf3c3cccf303c003003c30f3ffbcfe0ff80fe3cfbf3e33fbffe
noncomputable def c152t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c152tl c152tr
noncomputable def c152S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c152t⟩
theorem c152tl_closed : every (GhostNGram.checkLocal c152M c152S 1) c152tl.values = true := by
  decide +kernel
theorem c152tr_closed : every (GhostNGram.checkLocal c152M c152S 1) c152tr.values = true := by
  decide +kernel
theorem c152t_closed : every (GhostNGram.checkLocal c152M c152S 1) c152t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c152tl c152tr (by decide +kernel) c152tl_closed c152tr_closed
noncomputable def c152 : VerifiedNonhalting4 := ⟨c152M,
  GhostNGram.check_neverHalts c152M c152S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c152t_closed)⟩
noncomputable def c153M : Machine 4 := unpackMachine4 12345765497
noncomputable def c153tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xffcc7f3310fcc7f0310c0c4f0310ccc40ffc00ff3c3fc003f00030f00c3c03cf03f3cffc
noncomputable def c153tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xfe0c0fbf03e3ff0bf3c203f0bffc200f08f0c2fc308f0023c3c7f0f1fc008f3c2
noncomputable def c153tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c153tll c153tlr
noncomputable def c153trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x30ccf033fc0cc00333fffbfffecc0cc3ffe03ffbcffe3cffbf0fe0cffb33fefcffb3ffe
noncomputable def c153trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x33fcfccf3c3fcfcc33fcf0f0c33c33cff0c3f300f00c3fc00fff0cc000f0c03c0f0f
noncomputable def c153tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64563) c153trl c153trr
noncomputable def c153t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61694) c153tl c153tr
noncomputable def c153S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcf0fc300), (unpackWindows 6 3 2 0xfcfcc3f00), c153t⟩
theorem c153tll_closed : every (GhostNGram.checkLocal c153M c153S 2) c153tll.values = true := by
  decide +kernel
theorem c153tlr_closed : every (GhostNGram.checkLocal c153M c153S 2) c153tlr.values = true := by
  decide +kernel
theorem c153tl_closed : every (GhostNGram.checkLocal c153M c153S 2) c153tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c153tll c153tlr (by decide +kernel) c153tll_closed c153tlr_closed
theorem c153trl_closed : every (GhostNGram.checkLocal c153M c153S 2) c153trl.values = true := by
  decide +kernel
theorem c153trr_closed : every (GhostNGram.checkLocal c153M c153S 2) c153trr.values = true := by
  decide +kernel
theorem c153tr_closed : every (GhostNGram.checkLocal c153M c153S 2) c153tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64563) c153trl c153trr (by decide +kernel) c153trl_closed c153trr_closed
theorem c153t_closed : every (GhostNGram.checkLocal c153M c153S 2) c153t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61694) c153tl c153tr (by decide +kernel) c153tl_closed c153tr_closed
noncomputable def c153 : VerifiedNonhalting4 := ⟨c153M,
  GhostNGram.check_neverHalts c153M c153S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c153t_closed)⟩
noncomputable def c154M : Machine 4 := unpackMachine4 12665765497
noncomputable def c154t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0f03f8033003c3c200c00fc03c4c3e
noncomputable def c154S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c154t⟩
theorem c154t_closed : every (GhostNGram.checkLocal c154M c154S 1) c154t.values = true := by
  decide +kernel
noncomputable def c154 : VerifiedNonhalting4 := ⟨c154M,
  GhostNGram.check_neverHalts c154M c154S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c154t_closed)⟩
noncomputable def c155M : Machine 4 := unpackMachine4 14137797497
noncomputable def c155tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30cd03c70f103340fc00c0c30f0c30fc
noncomputable def c155tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3fc3f803fc0fcc3e0f0b3c23f080fe
noncomputable def c155t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c155tl c155tr
noncomputable def c155S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c155t⟩
theorem c155tl_closed : every (GhostNGram.checkLocal c155M c155S 1) c155tl.values = true := by
  decide +kernel
theorem c155tr_closed : every (GhostNGram.checkLocal c155M c155S 1) c155tr.values = true := by
  decide +kernel
theorem c155t_closed : every (GhostNGram.checkLocal c155M c155S 1) c155t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c155tl c155tr (by decide +kernel) c155tl_closed c155tr_closed
noncomputable def c155 : VerifiedNonhalting4 := ⟨c155M,
  GhostNGram.check_neverHalts c155M c155S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c155t_closed)⟩
noncomputable def c156M : Machine 4 := unpackMachine4 14137861497
noncomputable def c156tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xcdf3d6f6ed0003000bbbc0029d6f6ed297cc5bdbb4cdf316f6ed297cf5bdbb4cdf2f8c6ed000a3e31bb4a5f2f8c6ed0d7c8000180000000006012530000180cdf2000060000a45bdbb4
noncomputable def c156tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x49660001638000000b796000005bcc0af9b8003de5da4a0000c08002800058eda4a000e664d7d800048dcdf60001236fb48000281a5f2b7bef1337cadefbc40000000ca0406b8003de5
noncomputable def c156tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3538113575868) c156tll c156tlr
noncomputable def c156trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xa5f3d6f5b7b37cf5bd6decdf316f5b7800a45bd6dea5f316f5b7800a75bd6dea5f2f8c5b7800037ada52000cf8c5b7b37dadef8a6000118b6868d7dadef8a6da4a002df3b37cbe316de
noncomputable def c156trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x52edeb73def9bb7adcf7052f18b73dc14bbdf1cc7be6ef7c731ef9bc62dcf7be6e00032bef9bbdf18ee01ae00032bef9bb7adee6be6f18b7b9814bb7adee601aef7c63baf9b816fcbf
noncomputable def c156tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 89059942118) c156trl c156trr
noncomputable def c156t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3278269511574) c156tl c156tr
noncomputable def c156S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x3adec5bd7c62f7c56f7816f6f5b18b40058000), (unpackWindows 12 3 5 0xcdf66bef37cd2f9be6e0a5c06b8014bed2001b6928000), c156t⟩
theorem c156tll_closed : every (GhostNGram.checkLocal c156M c156S 2) c156tll.values = true := by
  decide +kernel
theorem c156tlr_closed : every (GhostNGram.checkLocal c156M c156S 2) c156tlr.values = true := by
  decide +kernel
theorem c156tl_closed : every (GhostNGram.checkLocal c156M c156S 2) c156tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3538113575868) c156tll c156tlr (by decide +kernel) c156tll_closed c156tlr_closed
theorem c156trl_closed : every (GhostNGram.checkLocal c156M c156S 2) c156trl.values = true := by
  decide +kernel
theorem c156trr_closed : every (GhostNGram.checkLocal c156M c156S 2) c156trr.values = true := by
  decide +kernel
theorem c156tr_closed : every (GhostNGram.checkLocal c156M c156S 2) c156tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 89059942118) c156trl c156trr (by decide +kernel) c156trl_closed c156trr_closed
theorem c156t_closed : every (GhostNGram.checkLocal c156M c156S 2) c156t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3278269511574) c156tl c156tr (by decide +kernel) c156tl_closed c156tr_closed
noncomputable def c156 : VerifiedNonhalting4 := ⟨c156M,
  GhostNGram.check_neverHalts c156M c156S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c156t_closed)⟩
noncomputable def c157M : Machine 4 := unpackMachine4 14137877497
noncomputable def c157t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3ff0fc3c230f80fe03c4cfd00c3c3003f3cfd
noncomputable def c157S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c157t⟩
theorem c157t_closed : every (GhostNGram.checkLocal c157M c157S 1) c157t.values = true := by
  decide +kernel
noncomputable def c157 : VerifiedNonhalting4 := ⟨c157M,
  GhostNGram.check_neverHalts c157M c157S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c157t_closed)⟩
noncomputable def c158M : Machine 4 := unpackMachine4 14137901497
noncomputable def c158tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x371a8fad8f436763eb63d0d9d80038f4ac6a000e3d371a80038f4ac6a3eb63d00030009cbc000c3ecf2f3715800018000000000602b1580001803676000060000337b3cbc
noncomputable def c158tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xac6bd6f5b1771af5bd6c5ac6a01f5b1771a807d6c5367601f5b1400037adb998d62000fab40000003281dc6adeb63d0d9db7ad8f400003eb6e673b88003ead
noncomputable def c158tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2962109421812) c158tll c158tlr
noncomputable def c158trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x2800048e00000025e58000012f30201b23eb7bb406cb7adeed0001d9bcc08003007d6e5000dd6f5b96358b7aded58d623eb7b573b88faded5cee2deb7b5406c8003eed
noncomputable def c158trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x1b201f773c06cf5bddcfcee201f6ade358f5bdab7cee3d6f6adf3b8800058f01b2000369c00037b37de002fd6f66d80000fb37de8d62000163e358807dab7
noncomputable def c158tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3087522230) c158trl c158trr
noncomputable def c158t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 935755241157) c158tl c158tr
noncomputable def c158S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x75bd00fadecc7d9b7ad1f5a00240018000), (unpackWindows 8 3 5 0x3676036771ad635cee31ac40030000), c158t⟩
theorem c158tll_closed : every (GhostNGram.checkLocal c158M c158S 2) c158tll.values = true := by
  decide +kernel
theorem c158tlr_closed : every (GhostNGram.checkLocal c158M c158S 2) c158tlr.values = true := by
  decide +kernel
theorem c158tl_closed : every (GhostNGram.checkLocal c158M c158S 2) c158tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2962109421812) c158tll c158tlr (by decide +kernel) c158tll_closed c158tlr_closed
theorem c158trl_closed : every (GhostNGram.checkLocal c158M c158S 2) c158trl.values = true := by
  decide +kernel
theorem c158trr_closed : every (GhostNGram.checkLocal c158M c158S 2) c158trr.values = true := by
  decide +kernel
theorem c158tr_closed : every (GhostNGram.checkLocal c158M c158S 2) c158tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3087522230) c158trl c158trr (by decide +kernel) c158trl_closed c158trr_closed
theorem c158t_closed : every (GhostNGram.checkLocal c158M c158S 2) c158t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 935755241157) c158tl c158tr (by decide +kernel) c158tl_closed c158tr_closed
noncomputable def c158 : VerifiedNonhalting4 := ⟨c158M,
  GhostNGram.check_neverHalts c158M c158S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c158t_closed)⟩
noncomputable def c159M : Machine 4 := unpackMachine4 14137917497
noncomputable def c159t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfffc3ff3ffcc3f30f80fef0ffcfd03c4cfd33f0030f0c00fcf3f03c2
noncomputable def c159S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c159t⟩
theorem c159t_closed : every (GhostNGram.checkLocal c159M c159S 1) c159t.values = true := by
  decide +kernel
noncomputable def c159 : VerifiedNonhalting4 := ⟨c159M,
  GhostNGram.check_neverHalts c159M c159S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c159t_closed)⟩
noncomputable def c160M : Machine 4 := unpackMachine4 15417773497
noncomputable def c160tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x1d5c812db35957204b6cd4000000328135720000a06d5c8000281ae4a000e266b9935bbaac000c0026ad2b9735bbaac0000000060325300001800024d6eeab2b9b0009ab4
noncomputable def c160tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x7572ddae4ea55cb76b93ab57204b5a58000376b91a3572ddae4e8d5c812d696757204b5a5b258800048e000004b4c08002800048e00000025a5a55c812d696
noncomputable def c160tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2994263294722) c160tll c160tlr
noncomputable def c160trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xae6cd6ed758d5cb76b75aae5cd6ed75800935bb5d6ae64d6ed75a55cb76b94ab572ddae528d5cb76b94aae4a0025b18000376b94a7572ddae52800335bb5d6
noncomputable def c160trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x4aa96b73bf32aa5adcef01aa000329f36a8000ca7cbaa96b73bc12aa5adde6ccaa96b779806aa5adde69572ddadd6ad5cb76b75acbaa96b779b36aa5adde6
noncomputable def c160tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2017753216858) c160trl c160trr
noncomputable def c160t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3117264845114) c160tl c160tr
noncomputable def c160S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x35bb4b5a04b40048000), (unpackWindows 16 3 5 0xb5732ae5d5c9ab9ae6d9b5732a8255cbaa0356b990012ae5c001ab928000), c160t⟩
theorem c160tll_closed : every (GhostNGram.checkLocal c160M c160S 2) c160tll.values = true := by
  decide +kernel
theorem c160tlr_closed : every (GhostNGram.checkLocal c160M c160S 2) c160tlr.values = true := by
  decide +kernel
theorem c160tl_closed : every (GhostNGram.checkLocal c160M c160S 2) c160tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2994263294722) c160tll c160tlr (by decide +kernel) c160tll_closed c160tlr_closed
theorem c160trl_closed : every (GhostNGram.checkLocal c160M c160S 2) c160trl.values = true := by
  decide +kernel
theorem c160trr_closed : every (GhostNGram.checkLocal c160M c160S 2) c160trr.values = true := by
  decide +kernel
theorem c160tr_closed : every (GhostNGram.checkLocal c160M c160S 2) c160tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2017753216858) c160trl c160trr (by decide +kernel) c160trl_closed c160trr_closed
theorem c160t_closed : every (GhostNGram.checkLocal c160M c160S 2) c160t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3117264845114) c160tl c160tr (by decide +kernel) c160tl_closed c160tr_closed
noncomputable def c160 : VerifiedNonhalting4 := ⟨c160M,
  GhostNGram.check_neverHalts c160M c160S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c160t_closed)⟩
noncomputable def c161M : Machine 4 := unpackMachine4 15417781497
noncomputable def c161tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c4031c0c7c31c3f03fc00c303003f33fc
noncomputable def c161tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cd03370cdf33700d33c7cf10037c0d
noncomputable def c161tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c161tll c161tlr
noncomputable def c161trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fbfc230fbc3e0f0b3c2ff34c02f008fc2
noncomputable def c161trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xffffff8c3f33ff3fe33fbcfe0ff8ffe
noncomputable def c161tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12542) c161trl c161trr
noncomputable def c161t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13261) c161tl c161tr
noncomputable def c161S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c161t⟩
theorem c161tll_closed : every (GhostNGram.checkLocal c161M c161S 1) c161tll.values = true := by
  decide +kernel
theorem c161tlr_closed : every (GhostNGram.checkLocal c161M c161S 1) c161tlr.values = true := by
  decide +kernel
theorem c161tl_closed : every (GhostNGram.checkLocal c161M c161S 1) c161tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c161tll c161tlr (by decide +kernel) c161tll_closed c161tlr_closed
theorem c161trl_closed : every (GhostNGram.checkLocal c161M c161S 1) c161trl.values = true := by
  decide +kernel
theorem c161trr_closed : every (GhostNGram.checkLocal c161M c161S 1) c161trr.values = true := by
  decide +kernel
theorem c161tr_closed : every (GhostNGram.checkLocal c161M c161S 1) c161tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12542) c161trl c161trr (by decide +kernel) c161trl_closed c161trr_closed
theorem c161t_closed : every (GhostNGram.checkLocal c161M c161S 1) c161t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13261) c161tl c161tr (by decide +kernel) c161tl_closed c161tr_closed
noncomputable def c161 : VerifiedNonhalting4 := ⟨c161M,
  GhostNGram.check_neverHalts c161M c161S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c161t_closed)⟩
noncomputable def c162M : Machine 4 := unpackMachine4 15417789497
noncomputable def c162tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2bb28003899957604b6cd4d5d800028175760000a040000003281aee4d6f6ab00030009ab40000000060365300001800024d6f6ab2bb70009ae4
noncomputable def c162tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x3576deae4ea55d812d6960000deae46abbb0009cb600000025a58d5d812d696000004b4c08002800048ed9620001239d5d812d696
noncomputable def c162tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3002853229314) c162tll c162tlr
noncomputable def c162trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xaee4d6f575800335bd5d6aedcd6f575800935bd5d63576deae529d5db7ab94a9576deae4eabb280096c60000deae52a55db7ab94a
noncomputable def c162trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xdcaa96b77dc06a8000da7dbaa000369c12aa5addf7dbaa96b7bb812aa5adeee757604e5d6a55d813975a01aa96b7bbb72aa5adeee
noncomputable def c162tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 918453196634) c162trl c162trr
noncomputable def c162t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2018021914938) c162tl c162tr
noncomputable def c162S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x35bd4b5a04b40048000), (unpackWindows 13 3 5 0x4abb75766aef72a8255dbaa0356bb90012aedc001abb28000), c162t⟩
theorem c162tll_closed : every (GhostNGram.checkLocal c162M c162S 2) c162tll.values = true := by
  decide +kernel
theorem c162tlr_closed : every (GhostNGram.checkLocal c162M c162S 2) c162tlr.values = true := by
  decide +kernel
theorem c162tl_closed : every (GhostNGram.checkLocal c162M c162S 2) c162tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3002853229314) c162tll c162tlr (by decide +kernel) c162tll_closed c162tlr_closed
theorem c162trl_closed : every (GhostNGram.checkLocal c162M c162S 2) c162trl.values = true := by
  decide +kernel
theorem c162trr_closed : every (GhostNGram.checkLocal c162M c162S 2) c162trr.values = true := by
  decide +kernel
theorem c162tr_closed : every (GhostNGram.checkLocal c162M c162S 2) c162tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 918453196634) c162trl c162trr (by decide +kernel) c162trl_closed c162trr_closed
theorem c162t_closed : every (GhostNGram.checkLocal c162M c162S 2) c162t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2018021914938) c162tl c162tr (by decide +kernel) c162tl_closed c162tr_closed
noncomputable def c162 : VerifiedNonhalting4 := ⟨c162M,
  GhostNGram.check_neverHalts c162M c162S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c162t_closed)⟩
noncomputable def c163M : Machine 4 := unpackMachine4 15417821497
noncomputable def c163tll : GhostNGram.LocalTree 4 := unpackTree4 3 6 5 16 0x199740000689597450000d51900001a78a5464665d0000050101548f69a45e0055269a691780000000031404055224f6917800019a24f64f005520006917800018000964f00000000003007451800000c0000163cf8593400018024f64f0055201a69178
noncomputable def c163tlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 15 0x59924f69e7500019a69e2994019900069e7500018069e2994001569a4554900001a78a556400163da78a650005406915525665d0093da3d59975a24f68f4665d3da69a251997493da6894665d01a69a2519975a69a689400153da45549
noncomputable def c163tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 112549618424357) c163tll c163tlr
noncomputable def c163trl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 15 0x55524f6894600055a69e48a805550006894600054069e48a8665d0093cf1600000f84d586800153da7922a7455400002438000024f3c602000140000243997450000060200664f69a79d4019969a69e7500000024f1808000000024f16
noncomputable def c163trr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 15 0x59924f3dd8700664f68974fc019969a25d3f00664000974fc019924f3e176006640000749c019901a25d3f00001a24f3d5800153da24f5600055a6893d59974500024f5601554f69a2518055569a689460005406893d5800063cf84d66
noncomputable def c163tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 5862658050374) c163trl c163trr
noncomputable def c163t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 1756669320821) c163tl c163tr
noncomputable def c163S : GhostNGram.Certificate 4 := ⟨(unpackWindows 17 3 6 0xf3e169a78f69e01a79a69a3da68069a24f68001a24f3da24f0093da6893da240689000240000), (unpackWindows 8 3 6 0x19974059900664001600054000665d140000), c163t⟩
theorem c163tll_closed : every (GhostNGram.checkLocal c163M c163S 2) c163tll.values = true := by
  decide +kernel
theorem c163tlr_closed : every (GhostNGram.checkLocal c163M c163S 2) c163tlr.values = true := by
  decide +kernel
theorem c163tl_closed : every (GhostNGram.checkLocal c163M c163S 2) c163tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 112549618424357) c163tll c163tlr (by decide +kernel) c163tll_closed c163tlr_closed
theorem c163trl_closed : every (GhostNGram.checkLocal c163M c163S 2) c163trl.values = true := by
  decide +kernel
theorem c163trr_closed : every (GhostNGram.checkLocal c163M c163S 2) c163trr.values = true := by
  decide +kernel
theorem c163tr_closed : every (GhostNGram.checkLocal c163M c163S 2) c163tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 5862658050374) c163trl c163trr (by decide +kernel) c163trl_closed c163trr_closed
theorem c163t_closed : every (GhostNGram.checkLocal c163M c163S 2) c163t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 1756669320821) c163tl c163tr (by decide +kernel) c163tl_closed c163tr_closed
noncomputable def c163 : VerifiedNonhalting4 := ⟨c163M,
  GhostNGram.check_neverHalts c163M c163S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c163t_closed)⟩
noncomputable def c164M : Machine 4 := unpackMachine4 15417829497
noncomputable def c164tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2bb28003899957604b6cd40030009ab435760000a040000003281002596f6ab000936ddaac0000000060365300001800024d6f6ab000966ddaac
noncomputable def c164tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x37ab91aaede00272d80000009696357604b5a5a55d812d696000004b4c08002800048e957604b5f6655d81397d9aeca0000c0b658800048e
noncomputable def c164tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2567720639285) c164tll c164tlr
noncomputable def c164trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x966dd5d6aede002739800365bd5d6002596f575800936dd5d600016eae52800335bd5d6957604e5afabb280096c60000deae52800935bd5d6
noncomputable def c164trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x4aa9cdb7dc12aa5addf704aa9cb77dc12aa5b6df704aa96dbbb812aa736eee04aa96b7bb806aa72deee04aa9cb7bb806a8000da7
noncomputable def c164tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 28627885806) c164trl c164trr
noncomputable def c164t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 918453196478) c164tl c164tr
noncomputable def c164S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0xcdbadb772deb5bd02729cd92db272d4b5a04b40048000), (unpackWindows 8 3 5 0x95766aec12a80d50024001abb28000), c164t⟩
theorem c164tll_closed : every (GhostNGram.checkLocal c164M c164S 2) c164tll.values = true := by
  decide +kernel
theorem c164tlr_closed : every (GhostNGram.checkLocal c164M c164S 2) c164tlr.values = true := by
  decide +kernel
theorem c164tl_closed : every (GhostNGram.checkLocal c164M c164S 2) c164tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2567720639285) c164tll c164tlr (by decide +kernel) c164tll_closed c164tlr_closed
theorem c164trl_closed : every (GhostNGram.checkLocal c164M c164S 2) c164trl.values = true := by
  decide +kernel
theorem c164trr_closed : every (GhostNGram.checkLocal c164M c164S 2) c164trr.values = true := by
  decide +kernel
theorem c164tr_closed : every (GhostNGram.checkLocal c164M c164S 2) c164tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 28627885806) c164trl c164trr (by decide +kernel) c164trl_closed c164trr_closed
theorem c164t_closed : every (GhostNGram.checkLocal c164M c164S 2) c164t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 918453196478) c164tl c164tr (by decide +kernel) c164tl_closed c164tr_closed
noncomputable def c164 : VerifiedNonhalting4 := ⟨c164M,
  GhostNGram.check_neverHalts c164M c164S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c164t_closed)⟩
noncomputable def c165M : Machine 4 := unpackMachine4 15417837497
noncomputable def c165tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0083c2f337ff1f037fcd33c7c3103c40fc00c30300ff3cf1
noncomputable def c165tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcff3ffcf3f30ffc3ffcfc3fe3ff8cfef0f80fef3fbffe
noncomputable def c165t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c165tl c165tr
noncomputable def c165S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c165t⟩
theorem c165tl_closed : every (GhostNGram.checkLocal c165M c165S 1) c165tl.values = true := by
  decide +kernel
theorem c165tr_closed : every (GhostNGram.checkLocal c165M c165S 1) c165tr.values = true := by
  decide +kernel
theorem c165t_closed : every (GhostNGram.checkLocal c165M c165S 1) c165t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c165tl c165tr (by decide +kernel) c165tl_closed c165tr_closed
noncomputable def c165 : VerifiedNonhalting4 := ⟨c165M,
  GhostNGram.check_neverHalts c165M c165S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c165t_closed)⟩
noncomputable def c166M : Machine 4 := unpackMachine4 15417853497
noncomputable def c166tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x2b928003899957204b6ed6f5c8000281ae6e0026ad0d5c80002810000000ca040092dfbaacae6eb7eeab000935bbaac000000006032530000180ae6ed6eeab00030009ab4
noncomputable def c166tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x2f5c812d6960000ddae468d5c812d696c96200012380000009696957204b5a5ab928000302000004b4c0a55cbf6bbbd9572ddaeef6f5cb76bbbdbd72fdaeef4002800048e
noncomputable def c166tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3254646922165) c166tll c166tlr
noncomputable def c166trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x2f5cb76b7de3572fdadf78d5cb76b7de0024b7ed75ab9badfb5d69572ddadf7800935bb5d6ae6ed6ed7580003f6b94aae4a0025b18000376b94a000cd6ed7580032dfb5d6
noncomputable def c166trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x12aed6fcefcdebb5bf3bc12aa5adcef01aa000329f37a8000ca7cdea96b73bc06aed6fde604abb5bf79812aa5adde6bd72fdadf7806aa5adde6cdea96b779b37aed6fde6
noncomputable def c166tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2567517419486) c166trl c166trr
noncomputable def c166t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 66500890) c166tl c166tr
noncomputable def c166S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x2dfb6b77b5bd2d6812d7ed6ddac0048000), (unpackWindows 11 3 5 0x17ae655c9ab9ae6f9bd412a80d50024001ab928000), c166t⟩
theorem c166tll_closed : every (GhostNGram.checkLocal c166M c166S 2) c166tll.values = true := by
  decide +kernel
theorem c166tlr_closed : every (GhostNGram.checkLocal c166M c166S 2) c166tlr.values = true := by
  decide +kernel
theorem c166tl_closed : every (GhostNGram.checkLocal c166M c166S 2) c166tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3254646922165) c166tll c166tlr (by decide +kernel) c166tll_closed c166tlr_closed
theorem c166trl_closed : every (GhostNGram.checkLocal c166M c166S 2) c166trl.values = true := by
  decide +kernel
theorem c166trr_closed : every (GhostNGram.checkLocal c166M c166S 2) c166trr.values = true := by
  decide +kernel
theorem c166tr_closed : every (GhostNGram.checkLocal c166M c166S 2) c166tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2567517419486) c166trl c166trr (by decide +kernel) c166trl_closed c166trr_closed
theorem c166t_closed : every (GhostNGram.checkLocal c166M c166S 2) c166t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 66500890) c166tl c166tr (by decide +kernel) c166tl_closed c166tr_closed
noncomputable def c166 : VerifiedNonhalting4 := ⟨c166M,
  GhostNGram.check_neverHalts c166M c166S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c166t_closed)⟩
noncomputable def c167M : Machine 4 := unpackMachine4 15417861497
noncomputable def c167tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfff7c02f3c7c3df3f7c3103c40fc00c30300ff0cf1
noncomputable def c167tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcff3ffcffefff8c3f33fbcfe30fbc3e03f83fe
noncomputable def c167t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c167tl c167tr
noncomputable def c167S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c167t⟩
theorem c167tl_closed : every (GhostNGram.checkLocal c167M c167S 1) c167tl.values = true := by
  decide +kernel
theorem c167tr_closed : every (GhostNGram.checkLocal c167M c167S 1) c167tr.values = true := by
  decide +kernel
theorem c167t_closed : every (GhostNGram.checkLocal c167M c167S 1) c167t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c167tl c167tr (by decide +kernel) c167tl_closed c167tr_closed
noncomputable def c167 : VerifiedNonhalting4 := ⟨c167M,
  GhostNGram.check_neverHalts c167M c167S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c167t_closed)⟩
noncomputable def c168M : Machine 4 := unpackMachine4 15417869497
noncomputable def c168tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfff7c02f3c7c3df3f7c3103c40fc00c30300ff0cf1
noncomputable def c168tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcff3ffcffefff8c3f33fbcfe30fbc3e03f83fe
noncomputable def c168t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c168tl c168tr
noncomputable def c168S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c168t⟩
theorem c168tl_closed : every (GhostNGram.checkLocal c168M c168S 1) c168tl.values = true := by
  decide +kernel
theorem c168tr_closed : every (GhostNGram.checkLocal c168M c168S 1) c168tr.values = true := by
  decide +kernel
theorem c168t_closed : every (GhostNGram.checkLocal c168M c168S 1) c168t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c168tl c168tr (by decide +kernel) c168tl_closed c168tr_closed
noncomputable def c168 : VerifiedNonhalting4 := ⟨c168M,
  GhostNGram.check_neverHalts c168M c168S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c168t_closed)⟩
noncomputable def c169M : Machine 4 := unpackMachine4 15417893497
noncomputable def c169tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ffdf0f7cfd33c7c3103c7cf13ff3cfc0ff00fc00c303033f3ffc
noncomputable def c169tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ffff3fcffff0ffffe30fccff0ff8cfef3fbc3e0f08c3e03f8ffe
noncomputable def c169t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c169tl c169tr
noncomputable def c169S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c169t⟩
theorem c169tl_closed : every (GhostNGram.checkLocal c169M c169S 1) c169tl.values = true := by
  decide +kernel
theorem c169tr_closed : every (GhostNGram.checkLocal c169M c169S 1) c169tr.values = true := by
  decide +kernel
theorem c169t_closed : every (GhostNGram.checkLocal c169M c169S 1) c169t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c169tl c169tr (by decide +kernel) c169tl_closed c169tr_closed
noncomputable def c169 : VerifiedNonhalting4 := ⟨c169M,
  GhostNGram.check_neverHalts c169M c169S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c169t_closed)⟩
noncomputable def c170M : Machine 4 := unpackMachine4 15417901497
noncomputable def c170tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xff4ffd33f43f1f0f7cfd33c7c3103c40fc00c30300ff3cf1
noncomputable def c170tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcff3fffffe0ff8ffe30fc0fe33f8c3ef0083c2f0fbcfe
noncomputable def c170t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c170tl c170tr
noncomputable def c170S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c170t⟩
theorem c170tl_closed : every (GhostNGram.checkLocal c170M c170S 1) c170tl.values = true := by
  decide +kernel
theorem c170tr_closed : every (GhostNGram.checkLocal c170M c170S 1) c170tr.values = true := by
  decide +kernel
theorem c170t_closed : every (GhostNGram.checkLocal c170M c170S 1) c170t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c170tl c170tr (by decide +kernel) c170tl_closed c170tr_closed
noncomputable def c170 : VerifiedNonhalting4 := ⟨c170M,
  GhostNGram.check_neverHalts c170M c170S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c170t_closed)⟩
noncomputable def c171M : Machine 4 := unpackMachine4 15417909497
noncomputable def c171tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfff7c02f3c7c3df3f7c3103c40fc00c30300ff0cf1
noncomputable def c171tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcff3ffcffefff8c3f33fbcfe30fbc3e03f83fe
noncomputable def c171t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c171tl c171tr
noncomputable def c171S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c171t⟩
theorem c171tl_closed : every (GhostNGram.checkLocal c171M c171S 1) c171tl.values = true := by
  decide +kernel
theorem c171tr_closed : every (GhostNGram.checkLocal c171M c171S 1) c171tr.values = true := by
  decide +kernel
theorem c171t_closed : every (GhostNGram.checkLocal c171M c171S 1) c171t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c171tl c171tr (by decide +kernel) c171tl_closed c171tr_closed
noncomputable def c171 : VerifiedNonhalting4 := ⟨c171M,
  GhostNGram.check_neverHalts c171M c171S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c171t_closed)⟩
noncomputable def c172M : Machine 4 := unpackMachine4 15417917497
noncomputable def c172tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c020f0bcfdf3c7c3dfff7c3103c40fc00c30300ff0cf1
noncomputable def c172tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ffffff30fccfff3fc3fe3ff8cfef0f80fef3fbffe
noncomputable def c172t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c172tl c172tr
noncomputable def c172S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c172t⟩
theorem c172tl_closed : every (GhostNGram.checkLocal c172M c172S 1) c172tl.values = true := by
  decide +kernel
theorem c172tr_closed : every (GhostNGram.checkLocal c172M c172S 1) c172tr.values = true := by
  decide +kernel
theorem c172t_closed : every (GhostNGram.checkLocal c172M c172S 1) c172t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c172tl c172tr (by decide +kernel) c172tl_closed c172tr_closed
noncomputable def c172 : VerifiedNonhalting4 := ⟨c172M,
  GhostNGram.check_neverHalts c172M c172S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c172t_closed)⟩
noncomputable def c173M : Machine 4 := unpackMachine4 16697765497
noncomputable def c173tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30fbcf1f0083c20ff00f100c303003f0cf1
noncomputable def c173tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xffffff8c3f33fc3fe03f8cfef3f8ffe
noncomputable def c173t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c173tl c173tr
noncomputable def c173S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c173t⟩
theorem c173tl_closed : every (GhostNGram.checkLocal c173M c173S 1) c173tl.values = true := by
  decide +kernel
theorem c173tr_closed : every (GhostNGram.checkLocal c173M c173S 1) c173tr.values = true := by
  decide +kernel
theorem c173t_closed : every (GhostNGram.checkLocal c173M c173S 1) c173t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c173tl c173tr (by decide +kernel) c173tl_closed c173tr_closed
noncomputable def c173 : VerifiedNonhalting4 := ⟨c173M,
  GhostNGram.check_neverHalts c173M c173S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c173t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part181
