import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part062
noncomputable def c1167M : Machine 4 := unpackMachine4 20492197547
noncomputable def c1167tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xce5403a5f9154d00e97e42e5403a5f9000280e97e4015403a5f9299500e97e4caa8001ed400550007b502aa8001ed4000025a9794000000004000000009794000074b65029aa0007b50
noncomputable def c1167tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x2e5403db34699500f6cd1000a03db2a699c9d2fca9ce7274bf2a405500f6cd1553274bf2a40029d2fca9017274bf2a400025b2281000004bca04000352f281000074be054b9c9d2fca9
noncomputable def c1167tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 8833) c1167tll c1167tlr
noncomputable def c1167trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xce54001e89954d0007a262e54001e89a9aa0000a1e0154000289a9950007a26000a000122954a0000382d5280000e0b2aa1d2fce9553403db344aaa1d2fce92aa80000e0b2aa0000a1e
noncomputable def c1167trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xa6b2001d36800800e96bf2ab2001d3680029d2d4ca0172001d36b2ac80074dace7203a54f8b9c80e953ea67203a54f805c80e953e2aa803a74d8002800953e553203a54f8002a5a953e
noncomputable def c1167tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22847609382) c1167trl c1167trr
noncomputable def c1167t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3544691207377) c1167tl c1167tr
noncomputable def c1167S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0xe96a5a901d200240038000), (unpackWindows 15 3 5 0xaa6b39cd3392e72aa6405cd354caa85553395532a2e5402a80028000), c1167t⟩
theorem c1167tll_closed : every (GhostNGram.checkLocal c1167M c1167S 2) c1167tll.values = true := by
  decide +kernel
theorem c1167tlr_closed : every (GhostNGram.checkLocal c1167M c1167S 2) c1167tlr.values = true := by
  decide +kernel
theorem c1167tl_closed : every (GhostNGram.checkLocal c1167M c1167S 2) c1167tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 8833) c1167tll c1167tlr (by decide +kernel) c1167tll_closed c1167tlr_closed
theorem c1167trl_closed : every (GhostNGram.checkLocal c1167M c1167S 2) c1167trl.values = true := by
  decide +kernel
theorem c1167trr_closed : every (GhostNGram.checkLocal c1167M c1167S 2) c1167trr.values = true := by
  decide +kernel
theorem c1167tr_closed : every (GhostNGram.checkLocal c1167M c1167S 2) c1167tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22847609382) c1167trl c1167trr (by decide +kernel) c1167trl_closed c1167trr_closed
theorem c1167t_closed : every (GhostNGram.checkLocal c1167M c1167S 2) c1167t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3544691207377) c1167tl c1167tr (by decide +kernel) c1167tl_closed c1167tr_closed
noncomputable def c1167 : VerifiedNonhalting4 := ⟨c1167M,
  GhostNGram.check_neverHalts c1167M c1167S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1167t_closed)⟩
noncomputable def c1168M : Machine 4 := unpackMachine4 21772197547
noncomputable def c1168tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc73fc3ff3ffc03f30fc00000c0c3003fc
noncomputable def c1168tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf34ff1ffc43cdfcc43f10cc73313cc73f1
noncomputable def c1168tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12337) c1168tll c1168tlr
noncomputable def c1168trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33bff2003b00e33cbcf2ff3403230c8ff2
noncomputable def c1168trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcffc0ffc3fc3ffcf38fce333bcce0f3bfce
noncomputable def c1168tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12494) c1168trl c1168trr
noncomputable def c1168t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c1168tl c1168tr
noncomputable def c1168S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1168t⟩
theorem c1168tll_closed : every (GhostNGram.checkLocal c1168M c1168S 1) c1168tll.values = true := by
  decide +kernel
theorem c1168tlr_closed : every (GhostNGram.checkLocal c1168M c1168S 1) c1168tlr.values = true := by
  decide +kernel
theorem c1168tl_closed : every (GhostNGram.checkLocal c1168M c1168S 1) c1168tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12337) c1168tll c1168tlr (by decide +kernel) c1168tll_closed c1168tlr_closed
theorem c1168trl_closed : every (GhostNGram.checkLocal c1168M c1168S 1) c1168trl.values = true := by
  decide +kernel
theorem c1168trr_closed : every (GhostNGram.checkLocal c1168M c1168S 1) c1168trr.values = true := by
  decide +kernel
theorem c1168tr_closed : every (GhostNGram.checkLocal c1168M c1168S 1) c1168tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12494) c1168trl c1168trr (by decide +kernel) c1168trl_closed c1168trr_closed
theorem c1168t_closed : every (GhostNGram.checkLocal c1168M c1168S 1) c1168t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c1168tl c1168tr (by decide +kernel) c1168tl_closed c1168tr_closed
noncomputable def c1168 : VerifiedNonhalting4 := ⟨c1168M,
  GhostNGram.check_neverHalts c1168M c1168S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1168t_closed)⟩
noncomputable def c1169M : Machine 4 := unpackMachine4 23052197547
noncomputable def c1169tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x2281ce5403a5f9294d00e97e42e5403a5f9000280e97e4015403a5f9299500e97e4caa8001ed400550007b502aa8001ed4000000097940000000040000025b31000000d9a5e529aa0007b50
noncomputable def c1169tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xa65403db34739500f6cd1015403db34739c9d2fca9000a03db2a4b9500f6cd12e7274bf2a405c9d2fca9a53274bf2a40001d2f815000004bca040004d2f281000a74bf2a699c9d2fca9
noncomputable def c1169tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 57025153) c1169tll c1169tlr
noncomputable def c1169trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xa534001e89805525b3a26a654001e8980550000a262e54001e89b3950007a26caa80002878002800048a000a96cd22954a0000382552874bf3a4aaa0000382d5280000e0a9aa0000a1e
noncomputable def c1169trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xa6b2001d36800800e96bf2ab2001d368aaa1d2da4e0172001d36b2ac80074da000ad9a54fa99c80e953ece7203a54fa94c80e953e000a00254f805c80e953e2e7203a54f80001d2d9c2
noncomputable def c1169tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1462974192950) c1169trl c1169trr
noncomputable def c1169t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2838169087185) c1169tl c1169tr
noncomputable def c1169S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x96cce96b66901d200240038000), (unpackWindows 16 3 5 0xa5359ce699c9739a53202e69aa2a94caa85553395532a2e5402a80028000), c1169t⟩
theorem c1169tll_closed : every (GhostNGram.checkLocal c1169M c1169S 2) c1169tll.values = true := by
  decide +kernel
theorem c1169tlr_closed : every (GhostNGram.checkLocal c1169M c1169S 2) c1169tlr.values = true := by
  decide +kernel
theorem c1169tl_closed : every (GhostNGram.checkLocal c1169M c1169S 2) c1169tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 57025153) c1169tll c1169tlr (by decide +kernel) c1169tll_closed c1169tlr_closed
theorem c1169trl_closed : every (GhostNGram.checkLocal c1169M c1169S 2) c1169trl.values = true := by
  decide +kernel
theorem c1169trr_closed : every (GhostNGram.checkLocal c1169M c1169S 2) c1169trr.values = true := by
  decide +kernel
theorem c1169tr_closed : every (GhostNGram.checkLocal c1169M c1169S 2) c1169tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1462974192950) c1169trl c1169trr (by decide +kernel) c1169trl_closed c1169trr_closed
theorem c1169t_closed : every (GhostNGram.checkLocal c1169M c1169S 2) c1169t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2838169087185) c1169tl c1169tr (by decide +kernel) c1169tl_closed c1169tr_closed
noncomputable def c1169 : VerifiedNonhalting4 := ⟨c1169M,
  GhostNGram.check_neverHalts c1169M c1169S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1169t_closed)⟩
noncomputable def c1170M : Machine 4 := unpackMachine4 76237547
noncomputable def c1170tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xce5803adf900002deb7ec2e5803adf9005600eb7e4651803adf9299600eb7e4cb28001ed40aca0007b50a328001ed400041d6f94000000000400000000b7940158001ed4000280eb7e4
noncomputable def c1170tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xce7275bf2c400280f6cb12e7275bf2c405c9d6fcb1653275bf2c699c9d6fcb1a32875bf2c40029d6fcb12b2875bf2c40001d6f815000005bca040003d6f2810000b7cb6872ca1d6fcb1
noncomputable def c1170tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 8833) c1170tll c1170tlr
noncomputable def c1170trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xa658001e8bb3960007a2e6518001e8bb2ca0000a1e015800028b8b960007a2e000a0001628aca000038265280000e0a99600f6cd1651803db344b9600f6cd1ce5803db3468ca0000a1e
noncomputable def c1170trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xcb32001d7680002df04032b32001d76800d9d6f5ca0172001d76a8cc80075dace7203ad8f8b9c80eb63ea67203ad8f805c80eb63e000a002d8f8aca00eb63e653203ad8f8002adeb63e
noncomputable def c1170tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 23116315182) c1170trl c1170trr
noncomputable def c1170t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 23086460113) c1170tl c1170tr
noncomputable def c1170S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0xeb7adeb01d6002c0038000), (unpackWindows 15 3 5 0x19ce699c9739653202e72ca51942b299cb2996172c651802b00028000), c1170t⟩
theorem c1170tll_closed : every (GhostNGram.checkLocal c1170M c1170S 2) c1170tll.values = true := by
  decide +kernel
theorem c1170tlr_closed : every (GhostNGram.checkLocal c1170M c1170S 2) c1170tlr.values = true := by
  decide +kernel
theorem c1170tl_closed : every (GhostNGram.checkLocal c1170M c1170S 2) c1170tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 8833) c1170tll c1170tlr (by decide +kernel) c1170tll_closed c1170tlr_closed
theorem c1170trl_closed : every (GhostNGram.checkLocal c1170M c1170S 2) c1170trl.values = true := by
  decide +kernel
theorem c1170trr_closed : every (GhostNGram.checkLocal c1170M c1170S 2) c1170trr.values = true := by
  decide +kernel
theorem c1170tr_closed : every (GhostNGram.checkLocal c1170M c1170S 2) c1170tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 23116315182) c1170trl c1170trr (by decide +kernel) c1170trl_closed c1170trr_closed
theorem c1170t_closed : every (GhostNGram.checkLocal c1170M c1170S 2) c1170t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 23086460113) c1170tl c1170tr (by decide +kernel) c1170tl_closed c1170tr_closed
noncomputable def c1170 : VerifiedNonhalting4 := ⟨c1170M,
  GhostNGram.check_neverHalts c1170M c1170S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1170t_closed)⟩
noncomputable def c1171M : Machine 4 := unpackMachine4 140237547
noncomputable def c1171tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x339600eb7e4000a03adf9113600eb7e49e5803adf926ca0007b5000000000400000000b7940158001ed432ca0007b50
noncomputable def c1171tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x113600f6cd1ce7275bf2c400280f6cb1001075be70513c9d6fcb1000005bca040001d6f815022675bf2c679c9d6fcb1
noncomputable def c1171tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 8833) c1171tll c1171tlr
noncomputable def c1171trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x27960007a2ecb2800028780560000a2e44d8001e8b8002800058ace5803db344aca000038265280000e0a6ca0000a1e
noncomputable def c1171trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2df04030172001d76a6cc80075dacb32001d76a79c80eb63e000a002d8f808980eb63e44f203ad8fb39c80eb63e
noncomputable def c1171tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3544958663214) c1171trl c1171trr
noncomputable def c1171t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2720325922001) c1171tl c1171tr
noncomputable def c1171S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x1d6f01d6002c0038000), (unpackWindows 13 3 5 0x67399e7289e72ca4d9402279cb2796226c015800200028000), c1171t⟩
theorem c1171tll_closed : every (GhostNGram.checkLocal c1171M c1171S 2) c1171tll.values = true := by
  decide +kernel
theorem c1171tlr_closed : every (GhostNGram.checkLocal c1171M c1171S 2) c1171tlr.values = true := by
  decide +kernel
theorem c1171tl_closed : every (GhostNGram.checkLocal c1171M c1171S 2) c1171tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 8833) c1171tll c1171tlr (by decide +kernel) c1171tll_closed c1171tlr_closed
theorem c1171trl_closed : every (GhostNGram.checkLocal c1171M c1171S 2) c1171trl.values = true := by
  decide +kernel
theorem c1171trr_closed : every (GhostNGram.checkLocal c1171M c1171S 2) c1171trr.values = true := by
  decide +kernel
theorem c1171tr_closed : every (GhostNGram.checkLocal c1171M c1171S 2) c1171tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3544958663214) c1171trl c1171trr (by decide +kernel) c1171trl_closed c1171trr_closed
theorem c1171t_closed : every (GhostNGram.checkLocal c1171M c1171S 2) c1171t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2720325922001) c1171tl c1171tr (by decide +kernel) c1171tl_closed c1171tr_closed
noncomputable def c1171 : VerifiedNonhalting4 := ⟨c1171M,
  GhostNGram.check_neverHalts c1171M c1171S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1171t_closed)⟩
noncomputable def c1172M : Machine 4 := unpackMachine4 204237547
noncomputable def c1172tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xa65803adf9339600eb7e4a51803adf9000280eb7e4015803adf90b9600eb7e4a328001ed400560007b502b28001ed400003e6b79400000000400000000b7940000b7cf4832ca0007b50
noncomputable def c1172tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x15803db34694600f6cd1ce7275bf2c4b9c9d6fcb1a67275bf2c400280f6cb1017275bf2c40029d6fcb1652875bf2c40003e7a281000005bca040004d6f281000075be05694c9d6fcb1
noncomputable def c1172tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 8833) c1172tll c1172tlr
noncomputable def c1172trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x158b7ce8b8002800b63ea658001e8ba9460007a2e2e58001e8bb3960007a2ecb280002878002800058aa3280002878aca0000382a65803db34739600f6cd165280000e080560000a2e
noncomputable def c1172trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xab7cd7a80002df0403a332001d76805c80075da2b32001d76b2cc80075da001075be70b39c80eb63e000af9ad8f8b9c80eb63e017203ad8fa94c80eb63ea67203ad8f8aca1d6fa4e
noncomputable def c1172tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1737852106302) c1172trl c1172trr
noncomputable def c1172t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 796180573393) c1172tl c1172tr
noncomputable def c1172S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0xb7cceb7be6b01d6002c0038000), (unpackWindows 16 3 5 0xce734ce4b9cd2990172ca532ca51942b299cb2996172ca51802b00028000), c1172t⟩
theorem c1172tll_closed : every (GhostNGram.checkLocal c1172M c1172S 2) c1172tll.values = true := by
  decide +kernel
theorem c1172tlr_closed : every (GhostNGram.checkLocal c1172M c1172S 2) c1172tlr.values = true := by
  decide +kernel
theorem c1172tl_closed : every (GhostNGram.checkLocal c1172M c1172S 2) c1172tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 8833) c1172tll c1172tlr (by decide +kernel) c1172tll_closed c1172tlr_closed
theorem c1172trl_closed : every (GhostNGram.checkLocal c1172M c1172S 2) c1172trl.values = true := by
  decide +kernel
theorem c1172trr_closed : every (GhostNGram.checkLocal c1172M c1172S 2) c1172trr.values = true := by
  decide +kernel
theorem c1172tr_closed : every (GhostNGram.checkLocal c1172M c1172S 2) c1172tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1737852106302) c1172trl c1172trr (by decide +kernel) c1172trl_closed c1172trr_closed
theorem c1172t_closed : every (GhostNGram.checkLocal c1172M c1172S 2) c1172t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 796180573393) c1172tl c1172tr (by decide +kernel) c1172tl_closed c1172tr_closed
noncomputable def c1172 : VerifiedNonhalting4 := ⟨c1172M,
  GhostNGram.check_neverHalts c1172M c1172S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1172t_closed)⟩
noncomputable def c1173M : Machine 4 := unpackMachine4 396237547
noncomputable def c1173tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x303203f3700320fcc400310ccc403f10cff0cfc0003f0c0c0000000c00333003ffc
noncomputable def c1173tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf3380f0333c38c00e3303830cec3fcb03f23cfc8f0f20f0cb0f323f3c8fff2
noncomputable def c1173t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 199730) c1173tl c1173tr
noncomputable def c1173S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 3 3 2 0x3300), c1173t⟩
theorem c1173tl_closed : every (GhostNGram.checkLocal c1173M c1173S 2) c1173tl.values = true := by
  decide +kernel
theorem c1173tr_closed : every (GhostNGram.checkLocal c1173M c1173S 2) c1173tr.values = true := by
  decide +kernel
theorem c1173t_closed : every (GhostNGram.checkLocal c1173M c1173S 2) c1173t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 199730) c1173tl c1173tr (by decide +kernel) c1173tl_closed c1173tr_closed
noncomputable def c1173 : VerifiedNonhalting4 := ⟨c1173M,
  GhostNGram.check_neverHalts c1173M c1173S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1173t_closed)⟩
noncomputable def c1174M : Machine 4 := unpackMachine4 460237547
noncomputable def c1174tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f103f343331000c40c310fcc40cfc0cff0cfc000000c0c0003f03ffc
noncomputable def c1174tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3cce03c0ccf0e3ffc8c00e0c33b03f23cfc8f0f20c0c83f323f3cb0ff2
noncomputable def c1174t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196658) c1174tl c1174tr
noncomputable def c1174S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0x3300), c1174t⟩
theorem c1174tl_closed : every (GhostNGram.checkLocal c1174M c1174S 2) c1174tl.values = true := by
  decide +kernel
theorem c1174tr_closed : every (GhostNGram.checkLocal c1174M c1174S 2) c1174tr.values = true := by
  decide +kernel
theorem c1174t_closed : every (GhostNGram.checkLocal c1174M c1174S 2) c1174t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196658) c1174tl c1174tr (by decide +kernel) c1174tl_closed c1174tr_closed
noncomputable def c1174 : VerifiedNonhalting4 := ⟨c1174M,
  GhostNGram.check_neverHalts c1174M c1174S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1174t_closed)⟩
noncomputable def c1175M : Machine 4 := unpackMachine4 524237547
noncomputable def c1175tllll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xcb28001ed40aca0007b50a328001ed4000020eb7940000000040000041071000000002de500560007b50
noncomputable def c1175tlllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xa51803adf9000280eb7e4015803adf928ca3e1bb50a328b7ced432ca2df3b502b28f86ed432ca3e1bb50
noncomputable def c1175tlll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 741466913616) c1175tllll c1175tlllr
noncomputable def c1175tllrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x1590dadf929963e6b7e4ce58f9adf929463e6b7e4a65803adf9339600eb7e40158f9adf90b963e6b7e4
noncomputable def c1175tllrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x75be054000016f281000075bca0400000022812e590dadf92996436b7e4ce590dadf9000020e2281
noncomputable def c1175tllr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2836359722980) c1175tllrl c1175tllrr
noncomputable def c1175tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 796180527076) c1175tlll c1175tllr
noncomputable def c1175tlrll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x652935bf2c739c9d6fcb1000b35bf2c4b9c9d6fcb1652875bf2c405c9d6fcb1a53275bf2c699c9d6fcb1
noncomputable def c1175tlrlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xa533b5bf2c594a6d6fcb10173b5bf2c739ccd6fcb1a53335bf2c4b9ccd6fcb1a67335bf2c4002ed6fcb1
noncomputable def c1175tlrl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 24911477937) c1175tlrll c1175tlrlr
noncomputable def c1175tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x2e590ddb3440564376cd1a5190ddb3469963e76cd1a518f9db344b963e76cd1ce58f9db34739600f6cd12e5803db34699600f6cd1015803db34699ced6fcb1ce73b5bf2c400280f6cb1a51803db3440563e76cd1
noncomputable def c1175tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 798039145649) c1175tlrl c1175tlrr
noncomputable def c1175tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 701955249) c1175tll c1175tlr
noncomputable def c1175trlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xa3280002878002c10758a2b2800028780003e08382ce590ddb344aca000038265280000e08002800058a
noncomputable def c1175trllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x2e58001e8b80560007a2ea518001e8b994a2df0da22b28f82287a8ca3e08a1ecb28f8228780560000a2e
noncomputable def c1175trll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3490197801502) c1175trlll c1175trllr
noncomputable def c1175trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x17203ad8f800280eb63e652803ad8fb3963e1ba2e2e58f86e8ba9963e1ba2e000a002d8fa9962df3a2ece59041e8b8b962df3a2e2e59041e8bb3960007a2e0159041e8ba9464107a2ea659041e8bb3962df3a2e
noncomputable def c1175trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2857763895854) c1175trll c1175trlr
noncomputable def c1175trrll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x2e7283ad8f805ca0eb63ea53283ad8f8002a0eb63e2e7203ad8fa99c80eb63ece7203ad8f994a20eb63e
noncomputable def c1175trrlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xa5330dad8fb39cbe6b63e01730dad8f8b9cbe6b63ece7283ad8f805cbe6b63ea532f9ad8fa99cbe6b63e
noncomputable def c1175trrl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2859543213630) c1175trrll c1175trrlr
noncomputable def c1175trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0xb7c100f2ccbe1b5dacb28b7c29b8accbe1b5daa332b7cd76b2ccadf35daa332f86d76b2cc80075da2b32001d76a8cc80075dacb2875be93a99cc36b63ece730dad8f994a1d6f9c20172001d768accadf35da
noncomputable def c1175trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 797995087422) c1175trrl c1175trrr
noncomputable def c1175tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2838034822718) c1175trl c1175trr
noncomputable def c1175t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2857834605777) c1175tl c1175tr
noncomputable def c1175S : GhostNGram.Certificate 4 := ⟨(unpackWindows 13 3 5 0x3e1b5be6b7c0eb7c36b7cd683ac075800b7c11041c0038000), (unpackWindows 16 3 5 0xce734ce4b9cd2990172ca532ca51942b299cb2996172ca51802b00028000), c1175t⟩
theorem c1175tllll_closed : every (GhostNGram.checkLocal c1175M c1175S 2) c1175tllll.values = true := by
  decide +kernel
theorem c1175tlllr_closed : every (GhostNGram.checkLocal c1175M c1175S 2) c1175tlllr.values = true := by
  decide +kernel
theorem c1175tlll_closed : every (GhostNGram.checkLocal c1175M c1175S 2) c1175tlll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 741466913616) c1175tllll c1175tlllr (by decide +kernel) c1175tllll_closed c1175tlllr_closed
theorem c1175tllrl_closed : every (GhostNGram.checkLocal c1175M c1175S 2) c1175tllrl.values = true := by
  decide +kernel
theorem c1175tllrr_closed : every (GhostNGram.checkLocal c1175M c1175S 2) c1175tllrr.values = true := by
  decide +kernel
theorem c1175tllr_closed : every (GhostNGram.checkLocal c1175M c1175S 2) c1175tllr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2836359722980) c1175tllrl c1175tllrr (by decide +kernel) c1175tllrl_closed c1175tllrr_closed
theorem c1175tll_closed : every (GhostNGram.checkLocal c1175M c1175S 2) c1175tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 796180527076) c1175tlll c1175tllr (by decide +kernel) c1175tlll_closed c1175tllr_closed
theorem c1175tlrll_closed : every (GhostNGram.checkLocal c1175M c1175S 2) c1175tlrll.values = true := by
  decide +kernel
theorem c1175tlrlr_closed : every (GhostNGram.checkLocal c1175M c1175S 2) c1175tlrlr.values = true := by
  decide +kernel
theorem c1175tlrl_closed : every (GhostNGram.checkLocal c1175M c1175S 2) c1175tlrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 24911477937) c1175tlrll c1175tlrlr (by decide +kernel) c1175tlrll_closed c1175tlrlr_closed
theorem c1175tlrr_closed : every (GhostNGram.checkLocal c1175M c1175S 2) c1175tlrr.values = true := by
  decide +kernel
theorem c1175tlr_closed : every (GhostNGram.checkLocal c1175M c1175S 2) c1175tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 798039145649) c1175tlrl c1175tlrr (by decide +kernel) c1175tlrl_closed c1175tlrr_closed
theorem c1175tl_closed : every (GhostNGram.checkLocal c1175M c1175S 2) c1175tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 701955249) c1175tll c1175tlr (by decide +kernel) c1175tll_closed c1175tlr_closed
theorem c1175trlll_closed : every (GhostNGram.checkLocal c1175M c1175S 2) c1175trlll.values = true := by
  decide +kernel
theorem c1175trllr_closed : every (GhostNGram.checkLocal c1175M c1175S 2) c1175trllr.values = true := by
  decide +kernel
theorem c1175trll_closed : every (GhostNGram.checkLocal c1175M c1175S 2) c1175trll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3490197801502) c1175trlll c1175trllr (by decide +kernel) c1175trlll_closed c1175trllr_closed
theorem c1175trlr_closed : every (GhostNGram.checkLocal c1175M c1175S 2) c1175trlr.values = true := by
  decide +kernel
theorem c1175trl_closed : every (GhostNGram.checkLocal c1175M c1175S 2) c1175trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2857763895854) c1175trll c1175trlr (by decide +kernel) c1175trll_closed c1175trlr_closed
theorem c1175trrll_closed : every (GhostNGram.checkLocal c1175M c1175S 2) c1175trrll.values = true := by
  decide +kernel
theorem c1175trrlr_closed : every (GhostNGram.checkLocal c1175M c1175S 2) c1175trrlr.values = true := by
  decide +kernel
theorem c1175trrl_closed : every (GhostNGram.checkLocal c1175M c1175S 2) c1175trrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2859543213630) c1175trrll c1175trrlr (by decide +kernel) c1175trrll_closed c1175trrlr_closed
theorem c1175trrr_closed : every (GhostNGram.checkLocal c1175M c1175S 2) c1175trrr.values = true := by
  decide +kernel
theorem c1175trr_closed : every (GhostNGram.checkLocal c1175M c1175S 2) c1175trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 797995087422) c1175trrl c1175trrr (by decide +kernel) c1175trrl_closed c1175trrr_closed
theorem c1175tr_closed : every (GhostNGram.checkLocal c1175M c1175S 2) c1175tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2838034822718) c1175trl c1175trr (by decide +kernel) c1175trl_closed c1175trr_closed
theorem c1175t_closed : every (GhostNGram.checkLocal c1175M c1175S 2) c1175t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2857834605777) c1175tl c1175tr (by decide +kernel) c1175tl_closed c1175tr_closed
noncomputable def c1175 : VerifiedNonhalting4 := ⟨c1175M,
  GhostNGram.check_neverHalts c1175M c1175S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1175t_closed)⟩
noncomputable def c1176M : Machine 4 := unpackMachine4 588237547
noncomputable def c1176tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x30c32c00c8303200fc433310fcc40fcd0fff000fc0cff0ccc000000c0c033f000031
noncomputable def c1176tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xf030000c0c030c338cc0e33c383cce3ffc8f3f2c3fc8fcf2c3cc8f0f2c0fc8c00e
noncomputable def c1176t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15410) c1176tl c1176tr
noncomputable def c1176S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 3 3 2 0x3300), c1176t⟩
theorem c1176tl_closed : every (GhostNGram.checkLocal c1176M c1176S 2) c1176tl.values = true := by
  decide +kernel
theorem c1176tr_closed : every (GhostNGram.checkLocal c1176M c1176S 2) c1176tr.values = true := by
  decide +kernel
theorem c1176t_closed : every (GhostNGram.checkLocal c1176M c1176S 2) c1176t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15410) c1176tl c1176tr (by decide +kernel) c1176tl_closed c1176tr_closed
noncomputable def c1176 : VerifiedNonhalting4 := ⟨c1176M,
  GhostNGram.check_neverHalts c1176M c1176S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1176t_closed)⟩
noncomputable def c1177M : Machine 4 := unpackMachine4 716237547
noncomputable def c1177tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3fc03330033c033f003f000000030000f000c0c0
noncomputable def c1177tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf0d00fc4000d0303433310cff03ffc000c43f31
noncomputable def c1177tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 252) c1177tll c1177tlr
noncomputable def c1177trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf3f23c3c8fcf2c0fc83c32c00c83032c30cb0f32
noncomputable def c1177trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf330f3380033030cccf0e3ffc8c00e3303830ce
noncomputable def c1177tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 200690) c1177trl c1177trr
noncomputable def c1177t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4045) c1177tl c1177tr
noncomputable def c1177S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 3 3 2 0x3300), c1177t⟩
theorem c1177tll_closed : every (GhostNGram.checkLocal c1177M c1177S 2) c1177tll.values = true := by
  decide +kernel
theorem c1177tlr_closed : every (GhostNGram.checkLocal c1177M c1177S 2) c1177tlr.values = true := by
  decide +kernel
theorem c1177tl_closed : every (GhostNGram.checkLocal c1177M c1177S 2) c1177tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 252) c1177tll c1177tlr (by decide +kernel) c1177tll_closed c1177tlr_closed
theorem c1177trl_closed : every (GhostNGram.checkLocal c1177M c1177S 2) c1177trl.values = true := by
  decide +kernel
theorem c1177trr_closed : every (GhostNGram.checkLocal c1177M c1177S 2) c1177trr.values = true := by
  decide +kernel
theorem c1177tr_closed : every (GhostNGram.checkLocal c1177M c1177S 2) c1177tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 200690) c1177trl c1177trr (by decide +kernel) c1177trl_closed c1177trr_closed
theorem c1177t_closed : every (GhostNGram.checkLocal c1177M c1177S 2) c1177t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4045) c1177tl c1177tr (by decide +kernel) c1177tl_closed c1177tr_closed
noncomputable def c1177 : VerifiedNonhalting4 := ⟨c1177M,
  GhostNGram.check_neverHalts c1177M c1177S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1177t_closed)⟩
noncomputable def c1178M : Machine 4 := unpackMachine4 780237547
noncomputable def c1178tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x339600eb7e4000a03adf9133600eb7e49e5803adf926ca0007b5000000000400000000b7940158001ed432ca0007b50
noncomputable def c1178tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x133600f6cd1ce7275bf2c400280f6cb1001275be70533c9d6fcb1000005bca040001d6f815026675bf2c679c9d6fcb1
noncomputable def c1178tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 8833) c1178tll c1178tlr
noncomputable def c1178trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x27960007a2ecb2800028780560000a2e4cd8001e8b8002800058ace5803db344aca000038265280000e0a6ca0000a1e
noncomputable def c1178trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2df04830172001d76a6cc80075dacb32001d76a79c80eb63e000a002d8f809980eb63e4cf203ad8fb39c80eb63e
noncomputable def c1178tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3544958663214) c1178trl c1178trr
noncomputable def c1178t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2720325922001) c1178tl c1178tr
noncomputable def c1178S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x1d6f01d6002c0038000), (unpackWindows 13 3 5 0x67399e7299e72ca4d9402679cb2796266c015800240028000), c1178t⟩
theorem c1178tll_closed : every (GhostNGram.checkLocal c1178M c1178S 2) c1178tll.values = true := by
  decide +kernel
theorem c1178tlr_closed : every (GhostNGram.checkLocal c1178M c1178S 2) c1178tlr.values = true := by
  decide +kernel
theorem c1178tl_closed : every (GhostNGram.checkLocal c1178M c1178S 2) c1178tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 8833) c1178tll c1178tlr (by decide +kernel) c1178tll_closed c1178tlr_closed
theorem c1178trl_closed : every (GhostNGram.checkLocal c1178M c1178S 2) c1178trl.values = true := by
  decide +kernel
theorem c1178trr_closed : every (GhostNGram.checkLocal c1178M c1178S 2) c1178trr.values = true := by
  decide +kernel
theorem c1178tr_closed : every (GhostNGram.checkLocal c1178M c1178S 2) c1178tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3544958663214) c1178trl c1178trr (by decide +kernel) c1178trl_closed c1178trr_closed
theorem c1178t_closed : every (GhostNGram.checkLocal c1178M c1178S 2) c1178t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2720325922001) c1178tl c1178tr (by decide +kernel) c1178tl_closed c1178tr_closed
noncomputable def c1178 : VerifiedNonhalting4 := ⟨c1178M,
  GhostNGram.check_neverHalts c1178M c1178S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1178t_closed)⟩
noncomputable def c1179M : Machine 4 := unpackMachine4 844237547
noncomputable def c1179tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xce5803adf9000000022812e5803adf9005600eb7e4651803adf9299600eb7e4cb28001ed40aca0007b50a328001ed400002df3da400000000400000000b7940158001ed4000280eb7e4
noncomputable def c1179tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x280f6cb1015803db34699c9d6fcb1653275bf2c4b9c9d6fcb1ce7275bf2c68ca1d6fcb1cb2875bf2c40029d6fcb10000f9eca040001d6f8152b2875bf2c405c9d6fcb1
noncomputable def c1179tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1503873) c1179tll c1179tlr
noncomputable def c1179trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xce58001e8b8002800b63e2e58001e8b80560000a2e6518001e8ba9960007a2ea328000287994a0000382000a000162b39600f6cd12e5803db34699600f6cd12b280000e0b2ca0000a1e
noncomputable def c1179trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x2adf366e0000b7c120e8cc80075da0172001d768acc80075dacb32001d76b39c80eb63e001275be708b9c80eb63e017203ad8f994c80eb63ea67203ad8f80561d6fa4e
noncomputable def c1179tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 741419693630) c1179trl c1179trr
noncomputable def c1179t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1736778411217) c1179tl c1179tr
noncomputable def c1179S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x16f99d6f01d6002c0038000), (unpackWindows 15 3 5 0x19ce699c9739653202e72ca51942b299cb2996172c651802b00028000), c1179t⟩
theorem c1179tll_closed : every (GhostNGram.checkLocal c1179M c1179S 2) c1179tll.values = true := by
  decide +kernel
theorem c1179tlr_closed : every (GhostNGram.checkLocal c1179M c1179S 2) c1179tlr.values = true := by
  decide +kernel
theorem c1179tl_closed : every (GhostNGram.checkLocal c1179M c1179S 2) c1179tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1503873) c1179tll c1179tlr (by decide +kernel) c1179tll_closed c1179tlr_closed
theorem c1179trl_closed : every (GhostNGram.checkLocal c1179M c1179S 2) c1179trl.values = true := by
  decide +kernel
theorem c1179trr_closed : every (GhostNGram.checkLocal c1179M c1179S 2) c1179trr.values = true := by
  decide +kernel
theorem c1179tr_closed : every (GhostNGram.checkLocal c1179M c1179S 2) c1179tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 741419693630) c1179trl c1179trr (by decide +kernel) c1179trl_closed c1179trr_closed
theorem c1179t_closed : every (GhostNGram.checkLocal c1179M c1179S 2) c1179t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1736778411217) c1179tl c1179tr (by decide +kernel) c1179tl_closed c1179tr_closed
noncomputable def c1179 : VerifiedNonhalting4 := ⟨c1179M,
  GhostNGram.check_neverHalts c1179M c1179S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1179t_closed)⟩
noncomputable def c1180M : Machine 4 := unpackMachine4 1036237547
noncomputable def c1180tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x5600eb7e4a51803adf928ca0007b50cb28001ed4000280eb7e4000104ade500560007b50000000004000003e091000000002de50aca0007b50
noncomputable def c1180tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xcb28b7ceda33963e6b7e42b28b7ceda28ca2df3b68a518f9adf90b963e6b7e4a65803adf9339600eb7e40158f9adf929963e6b7e4
noncomputable def c1180tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 796180527076) c1180tlll c1180tllr
noncomputable def c1180tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x299c9d6fcb1ce7275bf2c405c9d6fcb1a53275bf2c4b9c9d6fcb1000075be0540029d6fcb100010488a04000016f281000095bca0594a1d6fcb1
noncomputable def c1180tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x2e5803db34400280f6cb1015803db34694600f6cd12e7335bf2c699ccd6fcb1652935bf2c405ccd6fcb1a53335bf2c739ccd6fcb1
noncomputable def c1180tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 752286897) c1180tlrl c1180tlrr
noncomputable def c1180tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 8833) c1180tll c1180tlr
noncomputable def c1180trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2be0958aa3280002878aca000038265280000e08002800058a2e58f9db3469963e76cd1ce5803db3440563e76cd1a518f9db3473963e76cd1
noncomputable def c1180trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xce58b7ce8b80563e09a2e2e58b7ce8ba9962df3a2e2e58001e8ba9960007a2e2b28b7c34980560000a2ea518001e8bb3960007a2e
noncomputable def c1180trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3490197801502) c1180trll c1180trlr
noncomputable def c1180trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xb9cbe6b63ea672f9ad8f8002c12b63e0172f9ad8fa94cbe6b63e2e7203ad8fa99c80eb63e652803ad8f805c80eb63ea53203ad8fb39c80eb63e
noncomputable def c1180trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xb7c120caccadf35daa332b7cd76b2ccadf35da2b32001d76a8cc80075da653475be70b2ca1d6fa4e0172001d76b2cc80075da
noncomputable def c1180trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3546768913982) c1180trrl c1180trrr
noncomputable def c1180tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 671135294) c1180trl c1180trr
noncomputable def c1180t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2857764875473) c1180tl c1180tr
noncomputable def c1180S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x16f9adf03adef9ae09580eb0016f8240038000), (unpackWindows 16 3 5 0xce734ce4b9cd2990172ca532ca51942b299cb2996172ca51802b00028000), c1180t⟩
theorem c1180tlll_closed : every (GhostNGram.checkLocal c1180M c1180S 2) c1180tlll.values = true := by
  decide +kernel
theorem c1180tllr_closed : every (GhostNGram.checkLocal c1180M c1180S 2) c1180tllr.values = true := by
  decide +kernel
theorem c1180tll_closed : every (GhostNGram.checkLocal c1180M c1180S 2) c1180tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 796180527076) c1180tlll c1180tllr (by decide +kernel) c1180tlll_closed c1180tllr_closed
theorem c1180tlrl_closed : every (GhostNGram.checkLocal c1180M c1180S 2) c1180tlrl.values = true := by
  decide +kernel
theorem c1180tlrr_closed : every (GhostNGram.checkLocal c1180M c1180S 2) c1180tlrr.values = true := by
  decide +kernel
theorem c1180tlr_closed : every (GhostNGram.checkLocal c1180M c1180S 2) c1180tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 752286897) c1180tlrl c1180tlrr (by decide +kernel) c1180tlrl_closed c1180tlrr_closed
theorem c1180tl_closed : every (GhostNGram.checkLocal c1180M c1180S 2) c1180tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 8833) c1180tll c1180tlr (by decide +kernel) c1180tll_closed c1180tlr_closed
theorem c1180trll_closed : every (GhostNGram.checkLocal c1180M c1180S 2) c1180trll.values = true := by
  decide +kernel
theorem c1180trlr_closed : every (GhostNGram.checkLocal c1180M c1180S 2) c1180trlr.values = true := by
  decide +kernel
theorem c1180trl_closed : every (GhostNGram.checkLocal c1180M c1180S 2) c1180trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3490197801502) c1180trll c1180trlr (by decide +kernel) c1180trll_closed c1180trlr_closed
theorem c1180trrl_closed : every (GhostNGram.checkLocal c1180M c1180S 2) c1180trrl.values = true := by
  decide +kernel
theorem c1180trrr_closed : every (GhostNGram.checkLocal c1180M c1180S 2) c1180trrr.values = true := by
  decide +kernel
theorem c1180trr_closed : every (GhostNGram.checkLocal c1180M c1180S 2) c1180trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3546768913982) c1180trrl c1180trrr (by decide +kernel) c1180trrl_closed c1180trrr_closed
theorem c1180tr_closed : every (GhostNGram.checkLocal c1180M c1180S 2) c1180tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 671135294) c1180trl c1180trr (by decide +kernel) c1180trl_closed c1180trr_closed
theorem c1180t_closed : every (GhostNGram.checkLocal c1180M c1180S 2) c1180t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2857764875473) c1180tl c1180tr (by decide +kernel) c1180tl_closed c1180tr_closed
noncomputable def c1180 : VerifiedNonhalting4 := ⟨c1180M,
  GhostNGram.check_neverHalts c1180M c1180S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1180t_closed)⟩
noncomputable def c1181M : Machine 4 := unpackMachine4 1100237547
noncomputable def c1181tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3ffc000c400fc33f003fc00cff03cc030f0030c000000c0c03330033c0
noncomputable def c1181tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xcc320f0c83032c00c8c032c30c8030d03c340cf10fcc400f100fc40fcd
noncomputable def c1181tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13105) c1181tll c1181tlr
noncomputable def c1181trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf3f2c3fcb03f2333c8fcf230fc8c0f23c3c8cf3230ccb0f32c03cb0cf2
noncomputable def c1181trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc3303ccc30ce33c383f0e0f3383c0e30c38300e3ffc8c00e33038330e
noncomputable def c1181tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53234) c1181trl c1181trr
noncomputable def c1181t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197426) c1181tl c1181tr
noncomputable def c1181S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c1181t⟩
theorem c1181tll_closed : every (GhostNGram.checkLocal c1181M c1181S 2) c1181tll.values = true := by
  decide +kernel
theorem c1181tlr_closed : every (GhostNGram.checkLocal c1181M c1181S 2) c1181tlr.values = true := by
  decide +kernel
theorem c1181tl_closed : every (GhostNGram.checkLocal c1181M c1181S 2) c1181tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13105) c1181tll c1181tlr (by decide +kernel) c1181tll_closed c1181tlr_closed
theorem c1181trl_closed : every (GhostNGram.checkLocal c1181M c1181S 2) c1181trl.values = true := by
  decide +kernel
theorem c1181trr_closed : every (GhostNGram.checkLocal c1181M c1181S 2) c1181trr.values = true := by
  decide +kernel
theorem c1181tr_closed : every (GhostNGram.checkLocal c1181M c1181S 2) c1181tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53234) c1181trl c1181trr (by decide +kernel) c1181trl_closed c1181trr_closed
theorem c1181t_closed : every (GhostNGram.checkLocal c1181M c1181S 2) c1181t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197426) c1181tl c1181tr (by decide +kernel) c1181tl_closed c1181tr_closed
noncomputable def c1181 : VerifiedNonhalting4 := ⟨c1181M,
  GhostNGram.check_neverHalts c1181M c1181S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1181t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part062
