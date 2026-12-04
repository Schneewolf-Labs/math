import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part053
noncomputable def c1043M : Machine 4 := unpackMachine4 22883917207
noncomputable def c1043tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f0c03cc03f3003c300fc0000000f000fc003fc00
noncomputable def c1043tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3f034f00d0f0343cf1003c430f1033c4300d
noncomputable def c1043tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49) c1043tll c1043tlr
noncomputable def c1043trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x333e3c0f83c3e3f0f83c023cc3400cd0c008303e
noncomputable def c1043trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf0fc303f030fcc333300cccc3300ccc003f
noncomputable def c1043tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62270) c1043trl c1043trr
noncomputable def c1043t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13069) c1043tl c1043tr
noncomputable def c1043S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xccc00), (unpackWindows 3 3 2 0xf0c0), c1043t⟩
theorem c1043tll_closed : every (GhostNGram.checkLocal c1043M c1043S 2) c1043tll.values = true := by
  decide +kernel
theorem c1043tlr_closed : every (GhostNGram.checkLocal c1043M c1043S 2) c1043tlr.values = true := by
  decide +kernel
theorem c1043tl_closed : every (GhostNGram.checkLocal c1043M c1043S 2) c1043tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49) c1043tll c1043tlr (by decide +kernel) c1043tll_closed c1043tlr_closed
theorem c1043trl_closed : every (GhostNGram.checkLocal c1043M c1043S 2) c1043trl.values = true := by
  decide +kernel
theorem c1043trr_closed : every (GhostNGram.checkLocal c1043M c1043S 2) c1043trr.values = true := by
  decide +kernel
theorem c1043tr_closed : every (GhostNGram.checkLocal c1043M c1043S 2) c1043tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62270) c1043trl c1043trr (by decide +kernel) c1043trl_closed c1043trr_closed
theorem c1043t_closed : every (GhostNGram.checkLocal c1043M c1043S 2) c1043t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13069) c1043tl c1043tr (by decide +kernel) c1043tl_closed c1043tr_closed
noncomputable def c1043 : VerifiedNonhalting4 := ⟨c1043M,
  GhostNGram.check_neverHalts c1043M c1043S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1043t_closed)⟩
noncomputable def c1044M : Machine 4 := unpackMachine4 1123973227
noncomputable def c1044tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3330cc333300c0003c0000300cc
noncomputable def c1044tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0ccc02f0f8c3dc0c4cf1f3c7c3d
noncomputable def c1044t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 49) c1044tl c1044tr
noncomputable def c1044S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c1044t⟩
theorem c1044tl_closed : every (GhostNGram.checkLocal c1044M c1044S 1) c1044tl.values = true := by
  decide +kernel
theorem c1044tr_closed : every (GhostNGram.checkLocal c1044M c1044S 1) c1044tr.values = true := by
  decide +kernel
theorem c1044t_closed : every (GhostNGram.checkLocal c1044M c1044S 1) c1044t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 49) c1044tl c1044tr (by decide +kernel) c1044tl_closed c1044tr_closed
noncomputable def c1044 : VerifiedNonhalting4 := ⟨c1044M,
  GhostNGram.check_neverHalts c1044M c1044S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1044t_closed)⟩
noncomputable def c1045M : Machine 4 := unpackMachine4 1123973327
noncomputable def c1045tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x313333cccfc3030c3c300cc3033cc000303000003c00fc03c0c
noncomputable def c1045tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30f3c0cf333fcf8f02f0fbcfefcf7c3d3cf7ff1f3c4ff130f4c02
noncomputable def c1045t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3313) c1045tl c1045tr
noncomputable def c1045S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c1045t⟩
theorem c1045tl_closed : every (GhostNGram.checkLocal c1045M c1045S 1) c1045tl.values = true := by
  decide +kernel
theorem c1045tr_closed : every (GhostNGram.checkLocal c1045M c1045S 1) c1045tr.values = true := by
  decide +kernel
theorem c1045t_closed : every (GhostNGram.checkLocal c1045M c1045S 1) c1045t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3313) c1045tl c1045tr (by decide +kernel) c1045tl_closed c1045tr_closed
noncomputable def c1045 : VerifiedNonhalting4 := ⟨c1045M,
  GhostNGram.check_neverHalts c1045M c1045S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1045t_closed)⟩
noncomputable def c1046M : Machine 4 := unpackMachine4 1123973427
noncomputable def c1046t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3033300bc3e30f4cf1f3c7c3df3f00fc33f0c3c0003c00f0f0031
noncomputable def c1046S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c1046t⟩
theorem c1046t_closed : every (GhostNGram.checkLocal c1046M c1046S 1) c1046t.values = true := by
  decide +kernel
noncomputable def c1046 : VerifiedNonhalting4 := ⟨c1046M,
  GhostNGram.check_neverHalts c1046M c1046S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1046t_closed)⟩
noncomputable def c1047M : Machine 4 := unpackMachine4 1123973447
noncomputable def c1047t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c3ec0cfc3df3c4c3d300bcfc00c40fc0003c0033f0cf1
noncomputable def c1047S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c1047t⟩
theorem c1047t_closed : every (GhostNGram.checkLocal c1047M c1047S 1) c1047t.values = true := by
  decide +kernel
noncomputable def c1047 : VerifiedNonhalting4 := ⟨c1047M,
  GhostNGram.check_neverHalts c1047M c1047S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1047t_closed)⟩
noncomputable def c1048M : Machine 4 := unpackMachine4 1123973467
noncomputable def c1048t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0fb0333008c3df0f4c3e33c7cfc00c40fc0003c0033f3cf1
noncomputable def c1048S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c1048t⟩
theorem c1048t_closed : every (GhostNGram.checkLocal c1048M c1048S 1) c1048t.values = true := by
  decide +kernel
noncomputable def c1048 : VerifiedNonhalting4 := ⟨c1048M,
  GhostNGram.check_neverHalts c1048M c1048S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1048t_closed)⟩
noncomputable def c1049M : Machine 4 := unpackMachine4 1123973567
noncomputable def c1049t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x300cc30023c0f803fe000c430f100003f0000c3f0f03d
noncomputable def c1049S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0xf0c0), c1049t⟩
theorem c1049t_closed : every (GhostNGram.checkLocal c1049M c1049S 2) c1049t.values = true := by
  decide +kernel
noncomputable def c1049 : VerifiedNonhalting4 := ⟨c1049M,
  GhostNGram.check_neverHalts c1049M c1049S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1049t_closed)⟩
noncomputable def c1050M : Machine 4 := unpackMachine4 1123981227
noncomputable def c1050tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf300ccc333ccc003300c0003000f003c0c
noncomputable def c1050tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f133c7cf10fc4c31ff30031c0c7c31
noncomputable def c1050tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13260) c1050tll c1050tlr
noncomputable def c1050trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33fd33f7cfd0ff40fdffc4c3df0f70fd
noncomputable def c1050trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3033f3f8ffefffbc3efff4c02f008cfe
noncomputable def c1050tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c1050trl c1050trr
noncomputable def c1050t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c1050tl c1050tr
noncomputable def c1050S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1050t⟩
theorem c1050tll_closed : every (GhostNGram.checkLocal c1050M c1050S 1) c1050tll.values = true := by
  decide +kernel
theorem c1050tlr_closed : every (GhostNGram.checkLocal c1050M c1050S 1) c1050tlr.values = true := by
  decide +kernel
theorem c1050tl_closed : every (GhostNGram.checkLocal c1050M c1050S 1) c1050tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13260) c1050tll c1050tlr (by decide +kernel) c1050tll_closed c1050tlr_closed
theorem c1050trl_closed : every (GhostNGram.checkLocal c1050M c1050S 1) c1050trl.values = true := by
  decide +kernel
theorem c1050trr_closed : every (GhostNGram.checkLocal c1050M c1050S 1) c1050trr.values = true := by
  decide +kernel
theorem c1050tr_closed : every (GhostNGram.checkLocal c1050M c1050S 1) c1050tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c1050trl c1050trr (by decide +kernel) c1050trl_closed c1050trr_closed
theorem c1050t_closed : every (GhostNGram.checkLocal c1050M c1050S 1) c1050t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c1050tl c1050tr (by decide +kernel) c1050tl_closed c1050tr_closed
noncomputable def c1050 : VerifiedNonhalting4 := ⟨c1050M,
  GhostNGram.check_neverHalts c1050M c1050S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1050t_closed)⟩
noncomputable def c1051M : Machine 4 := unpackMachine4 1123981247
noncomputable def c1051tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc3dffc703dcfc7cf10fc4ff1c0c7fcc00c7c0c0003c00f330cf1
noncomputable def c1051tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30333ffbffe33f8c02f0fbcfe3ff43fdcff4cfd03f70fdf3f7ffd
noncomputable def c1051t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c1051tl c1051tr
noncomputable def c1051S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1051t⟩
theorem c1051tl_closed : every (GhostNGram.checkLocal c1051M c1051S 1) c1051tl.values = true := by
  decide +kernel
theorem c1051tr_closed : every (GhostNGram.checkLocal c1051M c1051S 1) c1051tr.values = true := by
  decide +kernel
theorem c1051t_closed : every (GhostNGram.checkLocal c1051M c1051S 1) c1051t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c1051tl c1051tr (by decide +kernel) c1051tl_closed c1051tr_closed
noncomputable def c1051 : VerifiedNonhalting4 := ⟨c1051M,
  GhostNGram.check_neverHalts c1051M c1051S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1051t_closed)⟩
noncomputable def c1052M : Machine 4 := unpackMachine4 1123981267
noncomputable def c1052tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x31c0c7ccc3f33fcc3033c0c0000c00f000ccc
noncomputable def c1052tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30f7ff100f703d0fc73f1c3c4cf1f3c4ff1
noncomputable def c1052tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c1052tll c1052tlr
noncomputable def c1052trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3008ffdfff7002f3f43fd03f70fd33f73fd
noncomputable def c1052trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0ccffefff803333fbcfe30fbc3ec3fb3fe
noncomputable def c1052tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12350) c1052trl c1052trr
noncomputable def c1052t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c1052tl c1052tr
noncomputable def c1052S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1052t⟩
theorem c1052tll_closed : every (GhostNGram.checkLocal c1052M c1052S 1) c1052tll.values = true := by
  decide +kernel
theorem c1052tlr_closed : every (GhostNGram.checkLocal c1052M c1052S 1) c1052tlr.values = true := by
  decide +kernel
theorem c1052tl_closed : every (GhostNGram.checkLocal c1052M c1052S 1) c1052tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c1052tll c1052tlr (by decide +kernel) c1052tll_closed c1052tlr_closed
theorem c1052trl_closed : every (GhostNGram.checkLocal c1052M c1052S 1) c1052trl.values = true := by
  decide +kernel
theorem c1052trr_closed : every (GhostNGram.checkLocal c1052M c1052S 1) c1052trr.values = true := by
  decide +kernel
theorem c1052tr_closed : every (GhostNGram.checkLocal c1052M c1052S 1) c1052tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12350) c1052trl c1052trr (by decide +kernel) c1052trl_closed c1052trr_closed
theorem c1052t_closed : every (GhostNGram.checkLocal c1052M c1052S 1) c1052t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c1052tl c1052tr (by decide +kernel) c1052tl_closed c1052tr_closed
noncomputable def c1052 : VerifiedNonhalting4 := ⟨c1052M,
  GhostNGram.check_neverHalts c1052M c1052S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1052t_closed)⟩
noncomputable def c1053M : Machine 4 := unpackMachine4 1123981327
noncomputable def c1053tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc30c0cf030f0cf303fc00003c00fc0000c
noncomputable def c1053tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3d3fc7ff130f7cf1ff3003133c43f1
noncomputable def c1053tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15564) c1053tll c1053tlr
noncomputable def c1053trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf023ff7ffd300bcfdfcf40fd33f43fd
noncomputable def c1053trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f3c0cf333c3ccffefcf8cfef3fbffe
noncomputable def c1053tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c1053trl c1053trr
noncomputable def c1053t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3901) c1053tl c1053tr
noncomputable def c1053S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1053t⟩
theorem c1053tll_closed : every (GhostNGram.checkLocal c1053M c1053S 1) c1053tll.values = true := by
  decide +kernel
theorem c1053tlr_closed : every (GhostNGram.checkLocal c1053M c1053S 1) c1053tlr.values = true := by
  decide +kernel
theorem c1053tl_closed : every (GhostNGram.checkLocal c1053M c1053S 1) c1053tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15564) c1053tll c1053tlr (by decide +kernel) c1053tll_closed c1053tlr_closed
theorem c1053trl_closed : every (GhostNGram.checkLocal c1053M c1053S 1) c1053trl.values = true := by
  decide +kernel
theorem c1053trr_closed : every (GhostNGram.checkLocal c1053M c1053S 1) c1053trr.values = true := by
  decide +kernel
theorem c1053tr_closed : every (GhostNGram.checkLocal c1053M c1053S 1) c1053tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c1053trl c1053trr (by decide +kernel) c1053trl_closed c1053trr_closed
theorem c1053t_closed : every (GhostNGram.checkLocal c1053M c1053S 1) c1053t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3901) c1053tl c1053tr (by decide +kernel) c1053tl_closed c1053tr_closed
noncomputable def c1053 : VerifiedNonhalting4 := ⟨c1053M,
  GhostNGram.check_neverHalts c1053M c1053S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1053t_closed)⟩
noncomputable def c1054M : Machine 4 := unpackMachine4 1123981447
noncomputable def c1054tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30f7c3d33c7cf10fc7ffc00c7c3c0003c00f3f3c31
noncomputable def c1054tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffec0cfc02f0f8cfe3ff7ffd33f7cfd0ff4c02
noncomputable def c1054t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c1054tl c1054tr
noncomputable def c1054S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1054t⟩
theorem c1054tl_closed : every (GhostNGram.checkLocal c1054M c1054S 1) c1054tl.values = true := by
  decide +kernel
theorem c1054tr_closed : every (GhostNGram.checkLocal c1054M c1054S 1) c1054tr.values = true := by
  decide +kernel
theorem c1054t_closed : every (GhostNGram.checkLocal c1054M c1054S 1) c1054t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c1054tl c1054tr (by decide +kernel) c1054tl_closed c1054tr_closed
noncomputable def c1054 : VerifiedNonhalting4 := ⟨c1054M,
  GhostNGram.check_neverHalts c1054M c1054S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1054t_closed)⟩
noncomputable def c1055M : Machine 4 := unpackMachine4 1123981467
noncomputable def c1055tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0f40fdf3c43f130f7ffc00c7c3c0003c00f3f0cf1
noncomputable def c1055tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfffb03333fbcfe3ff8c02f008ffdf3f43fdfff7c3e
noncomputable def c1055t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1055tl c1055tr
noncomputable def c1055S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1055t⟩
theorem c1055tl_closed : every (GhostNGram.checkLocal c1055M c1055S 1) c1055tl.values = true := by
  decide +kernel
theorem c1055tr_closed : every (GhostNGram.checkLocal c1055M c1055S 1) c1055tr.values = true := by
  decide +kernel
theorem c1055t_closed : every (GhostNGram.checkLocal c1055M c1055S 1) c1055t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1055tl c1055tr (by decide +kernel) c1055tl_closed c1055tr_closed
noncomputable def c1055 : VerifiedNonhalting4 := ⟨c1055M,
  GhostNGram.check_neverHalts c1055M c1055S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1055t_closed)⟩
noncomputable def c1056M : Machine 4 := unpackMachine4 1123989227
noncomputable def c1056tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf100c4c31f0c4c0c0003000f003c0c
noncomputable def c1056tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303303f8cfef3fbc0230f7c3d300bc3e
noncomputable def c1056t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c1056tl c1056tr
noncomputable def c1056S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c1056t⟩
theorem c1056tl_closed : every (GhostNGram.checkLocal c1056M c1056S 1) c1056tl.values = true := by
  decide +kernel
theorem c1056tr_closed : every (GhostNGram.checkLocal c1056M c1056S 1) c1056tr.values = true := by
  decide +kernel
theorem c1056t_closed : every (GhostNGram.checkLocal c1056M c1056S 1) c1056t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c1056tl c1056tr (by decide +kernel) c1056tl_closed c1056tr_closed
noncomputable def c1056 : VerifiedNonhalting4 := ⟨c1056M,
  GhostNGram.check_neverHalts c1056M c1056S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1056t_closed)⟩
noncomputable def c1057M : Machine 4 := unpackMachine4 1123989247
noncomputable def c1057tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c703133c7c0c0003c003030031
noncomputable def c1057tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0cccfef3f80fef0f4c02f0fb0fe
noncomputable def c1057t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c1057tl c1057tr
noncomputable def c1057S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c1057t⟩
theorem c1057tl_closed : every (GhostNGram.checkLocal c1057M c1057S 1) c1057tl.values = true := by
  decide +kernel
theorem c1057tr_closed : every (GhostNGram.checkLocal c1057M c1057S 1) c1057tr.values = true := by
  decide +kernel
theorem c1057t_closed : every (GhostNGram.checkLocal c1057M c1057S 1) c1057t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c1057tl c1057tr (by decide +kernel) c1057tl_closed c1057tr_closed
noncomputable def c1057 : VerifiedNonhalting4 := ⟨c1057M,
  GhostNGram.check_neverHalts c1057M c1057S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1057t_closed)⟩
noncomputable def c1058M : Machine 4 := unpackMachine4 1123989267
noncomputable def c1058tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cf130f40f1c3c4cf1f0300310003c003033031
noncomputable def c1058tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0cccfef3f8033f0f80fec008c0230fb0fe
noncomputable def c1058t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c1058tl c1058tr
noncomputable def c1058S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c1058t⟩
theorem c1058tl_closed : every (GhostNGram.checkLocal c1058M c1058S 1) c1058tl.values = true := by
  decide +kernel
theorem c1058tr_closed : every (GhostNGram.checkLocal c1058M c1058S 1) c1058tr.values = true := by
  decide +kernel
theorem c1058t_closed : every (GhostNGram.checkLocal c1058M c1058S 1) c1058t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c1058tl c1058tr (by decide +kernel) c1058tl_closed c1058tr_closed
noncomputable def c1058 : VerifiedNonhalting4 := ⟨c1058M,
  GhostNGram.check_neverHalts c1058M c1058S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1058t_closed)⟩
noncomputable def c1059M : Machine 4 := unpackMachine4 1123989287
noncomputable def c1059t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x303333fbcfef0fbc3d30080fef3c403133c4c0c0003c00f030c3d
noncomputable def c1059S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c1059t⟩
theorem c1059t_closed : every (GhostNGram.checkLocal c1059M c1059S 1) c1059t.values = true := by
  decide +kernel
noncomputable def c1059 : VerifiedNonhalting4 := ⟨c1059M,
  GhostNGram.check_neverHalts c1059M c1059S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1059t_closed)⟩
noncomputable def c1060M : Machine 4 := unpackMachine4 1123989327
noncomputable def c1060t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0cccfef3fbc3ef0f4c0203fbcf100c4cf13030000f00000cf030c3d
noncomputable def c1060S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c1060t⟩
theorem c1060t_closed : every (GhostNGram.checkLocal c1060M c1060S 1) c1060t.values = true := by
  decide +kernel
noncomputable def c1060 : VerifiedNonhalting4 := ⟨c1060M,
  GhostNGram.check_neverHalts c1060M c1060S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1060t_closed)⟩
noncomputable def c1061M : Machine 4 := unpackMachine4 1123989427
noncomputable def c1061t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x303333fbcfef0fbc3d30080fef3c403133c4c3c0003c00f0f0c3d
noncomputable def c1061S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c1061t⟩
theorem c1061t_closed : every (GhostNGram.checkLocal c1061M c1061S 1) c1061t.values = true := by
  decide +kernel
noncomputable def c1061 : VerifiedNonhalting4 := ⟨c1061M,
  GhostNGram.check_neverHalts c1061M c1061S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1061t_closed)⟩
noncomputable def c1062M : Machine 4 := unpackMachine4 1123989447
noncomputable def c1062tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c7c3133c7c3c0003c0030f0031
noncomputable def c1062tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0cccfef3fbc3ef0f4c02f0080fe
noncomputable def c1062t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c1062tl c1062tr
noncomputable def c1062S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c1062t⟩
theorem c1062tl_closed : every (GhostNGram.checkLocal c1062M c1062S 1) c1062tl.values = true := by
  decide +kernel
theorem c1062tr_closed : every (GhostNGram.checkLocal c1062M c1062S 1) c1062tr.values = true := by
  decide +kernel
theorem c1062t_closed : every (GhostNGram.checkLocal c1062M c1062S 1) c1062t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c1062tl c1062tr (by decide +kernel) c1062tl_closed c1062tr_closed
noncomputable def c1062 : VerifiedNonhalting4 := ⟨c1062M,
  GhostNGram.check_neverHalts c1062M c1062S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1062t_closed)⟩
noncomputable def c1063M : Machine 4 := unpackMachine4 1123989467
noncomputable def c1063t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0cccfef3fbc3e300bc0203f8c3d33c7cf1f0f0000f000c3c00c7c3d
noncomputable def c1063S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c1063t⟩
theorem c1063t_closed : every (GhostNGram.checkLocal c1063M c1063S 1) c1063t.values = true := by
  decide +kernel
noncomputable def c1063 : VerifiedNonhalting4 := ⟨c1063M,
  GhostNGram.check_neverHalts c1063M c1063S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1063t_closed)⟩
noncomputable def c1064M : Machine 4 := unpackMachine4 1123989567
noncomputable def c1064t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x303333fbcfef0fbc3d30080fef3c403133c4c3c0003c00f0f0c3d
noncomputable def c1064S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c1064t⟩
theorem c1064t_closed : every (GhostNGram.checkLocal c1064M c1064S 1) c1064t.values = true := by
  decide +kernel
noncomputable def c1064 : VerifiedNonhalting4 := ⟨c1064M,
  GhostNGram.check_neverHalts c1064M c1064S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1064t_closed)⟩
noncomputable def c1065M : Machine 4 := unpackMachine4 6243997207
noncomputable def c1065tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0f4cf1f3c4c3dc0c40f10003c0000c70f1
noncomputable def c1065tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf33c0cfc33cccfc0cc00f30fbc3e00cf00f
noncomputable def c1065t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c1065tl c1065tr
noncomputable def c1065S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c1065t⟩
theorem c1065tl_closed : every (GhostNGram.checkLocal c1065M c1065S 1) c1065tl.values = true := by
  decide +kernel
theorem c1065tr_closed : every (GhostNGram.checkLocal c1065M c1065S 1) c1065tr.values = true := by
  decide +kernel
theorem c1065t_closed : every (GhostNGram.checkLocal c1065M c1065S 1) c1065t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c1065tl c1065tr (by decide +kernel) c1065tl_closed c1065tr_closed
noncomputable def c1065 : VerifiedNonhalting4 := ⟨c1065M,
  GhostNGram.check_neverHalts c1065M c1065S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1065t_closed)⟩
noncomputable def c1066M : Machine 4 := unpackMachine4 12643997207
noncomputable def c1066tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3f303f3003c303f0c03f003fc0000000f000fc000f300
noncomputable def c1066tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfc3d0c0f4f03d0f0f40cf1000c400f10c3c43cf1
noncomputable def c1066tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261312) c1066tll c1066tlr
noncomputable def c1066trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf33e0f0f8fc3e0ccf8303e3ccf430020f008f03e
noncomputable def c1066trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3ccf0033c30cf0333cc333030cccc3300ccc030f
noncomputable def c1066tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49203) c1066trl c1066trr
noncomputable def c1066t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13117) c1066tl c1066tr
noncomputable def c1066S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 3 3 2 0xf0c0), c1066t⟩
theorem c1066tll_closed : every (GhostNGram.checkLocal c1066M c1066S 2) c1066tll.values = true := by
  decide +kernel
theorem c1066tlr_closed : every (GhostNGram.checkLocal c1066M c1066S 2) c1066tlr.values = true := by
  decide +kernel
theorem c1066tl_closed : every (GhostNGram.checkLocal c1066M c1066S 2) c1066tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261312) c1066tll c1066tlr (by decide +kernel) c1066tll_closed c1066tlr_closed
theorem c1066trl_closed : every (GhostNGram.checkLocal c1066M c1066S 2) c1066trl.values = true := by
  decide +kernel
theorem c1066trr_closed : every (GhostNGram.checkLocal c1066M c1066S 2) c1066trr.values = true := by
  decide +kernel
theorem c1066tr_closed : every (GhostNGram.checkLocal c1066M c1066S 2) c1066tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49203) c1066trl c1066trr (by decide +kernel) c1066trl_closed c1066trr_closed
theorem c1066t_closed : every (GhostNGram.checkLocal c1066M c1066S 2) c1066t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13117) c1066tl c1066tr (by decide +kernel) c1066tl_closed c1066tr_closed
noncomputable def c1066 : VerifiedNonhalting4 := ⟨c1066M,
  GhostNGram.check_neverHalts c1066M c1066S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1066t_closed)⟩
noncomputable def c1067M : Machine 4 := unpackMachine4 16483997207
noncomputable def c1067t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfff3ff033300bc3e03ffcf130f40310003c0033c7c3d
noncomputable def c1067S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c1067t⟩
theorem c1067t_closed : every (GhostNGram.checkLocal c1067M c1067S 1) c1067t.values = true := by
  decide +kernel
noncomputable def c1067 : VerifiedNonhalting4 := ⟨c1067M,
  GhostNGram.check_neverHalts c1067M c1067S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1067t_closed)⟩
noncomputable def c1068M : Machine 4 := unpackMachine4 17763997207
noncomputable def c1068t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33ffcffc0ccc3ef0f80fff0f7cf130f40310003c0033c4c02
noncomputable def c1068S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c1068t⟩
theorem c1068t_closed : every (GhostNGram.checkLocal c1068M c1068S 1) c1068t.values = true := by
  decide +kernel
noncomputable def c1068 : VerifiedNonhalting4 := ⟨c1068M,
  GhostNGram.check_neverHalts c1068M c1068S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1068t_closed)⟩
noncomputable def c1069M : Machine 4 := unpackMachine4 19043997207
noncomputable def c1069tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x300bc3d33f7cfd33c7cf10003c0000c4c3d
noncomputable def c1069tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffcff0ffcffff0fc0ffc0cfc3330fccff
noncomputable def c1069t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c1069tl c1069tr
noncomputable def c1069S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1069t⟩
theorem c1069tl_closed : every (GhostNGram.checkLocal c1069M c1069S 1) c1069tl.values = true := by
  decide +kernel
theorem c1069tr_closed : every (GhostNGram.checkLocal c1069M c1069S 1) c1069tr.values = true := by
  decide +kernel
theorem c1069t_closed : every (GhostNGram.checkLocal c1069M c1069S 1) c1069t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c1069tl c1069tr (by decide +kernel) c1069tl_closed c1069tr_closed
noncomputable def c1069 : VerifiedNonhalting4 := ⟨c1069M,
  GhostNGram.check_neverHalts c1069M c1069S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1069t_closed)⟩
noncomputable def c1070M : Machine 4 := unpackMachine4 1133493247
noncomputable def c1070tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f100c703103c4f0c000030ccc33f0c
noncomputable def c1070tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cfc3ec0ccc02f3c4ccdf334c3e
noncomputable def c1070t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3313) c1070tl c1070tr
noncomputable def c1070S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1070t⟩
theorem c1070tl_closed : every (GhostNGram.checkLocal c1070M c1070S 1) c1070tl.values = true := by
  decide +kernel
theorem c1070tr_closed : every (GhostNGram.checkLocal c1070M c1070S 1) c1070tr.values = true := by
  decide +kernel
theorem c1070t_closed : every (GhostNGram.checkLocal c1070M c1070S 1) c1070t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3313) c1070tl c1070tr (by decide +kernel) c1070tl_closed c1070tr_closed
noncomputable def c1070 : VerifiedNonhalting4 := ⟨c1070M,
  GhostNGram.check_neverHalts c1070M c1070S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1070t_closed)⟩
noncomputable def c1071M : Machine 4 := unpackMachine4 1133493327
noncomputable def c1071tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf008f03e3ff34fccd3cf3430020f3c400310c3c4330c000000c0c0fc30f0cd
noncomputable def c1071tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xfcfcffff3fc3cccf33ffccffcf330ccccc33ff0ccc0333ccf8ff3efc0cff333
noncomputable def c1071t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64574) c1071tl c1071tr
noncomputable def c1071S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c1071t⟩
theorem c1071tl_closed : every (GhostNGram.checkLocal c1071M c1071S 2) c1071tl.values = true := by
  decide +kernel
theorem c1071tr_closed : every (GhostNGram.checkLocal c1071M c1071S 2) c1071tr.values = true := by
  decide +kernel
theorem c1071t_closed : every (GhostNGram.checkLocal c1071M c1071S 2) c1071t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64574) c1071tl c1071tr (by decide +kernel) c1071tl_closed c1071tr_closed
noncomputable def c1071 : VerifiedNonhalting4 := ⟨c1071M,
  GhostNGram.check_neverHalts c1071M c1071S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1071t_closed)⟩
noncomputable def c1072M : Machine 4 := unpackMachine4 1133493347
noncomputable def c1072tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf008f03e3ff34fccd3cf3430020303430f10f3c43f0c00000330c000c4f0cd
noncomputable def c1072tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xfcfcffff3fc3cccf33ffccffcf330ccccc33ff0ccc0333ccf8ff3efc0cff333
noncomputable def c1072t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64574) c1072tl c1072tr
noncomputable def c1072S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c1072t⟩
theorem c1072tl_closed : every (GhostNGram.checkLocal c1072M c1072S 2) c1072tl.values = true := by
  decide +kernel
theorem c1072tr_closed : every (GhostNGram.checkLocal c1072M c1072S 2) c1072tr.values = true := by
  decide +kernel
theorem c1072t_closed : every (GhostNGram.checkLocal c1072M c1072S 2) c1072t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64574) c1072tl c1072tr (by decide +kernel) c1072tl_closed c1072tr_closed
noncomputable def c1072 : VerifiedNonhalting4 := ⟨c1072M,
  GhostNGram.check_neverHalts c1072M c1072S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1072t_closed)⟩
noncomputable def c1073M : Machine 4 := unpackMachine4 1133493427
noncomputable def c1073tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x333c3cf00ffc0030f0f0c00000033000fc00fcc0
noncomputable def c1073tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf3cd0fc34f0cd3f3340c0d000c430f10f3c4330d
noncomputable def c1073tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16188) c1073tll c1073tlr
noncomputable def c1073trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcc333fcf8c033fc0ccfc3e0c0083c023c0f8f33e
noncomputable def c1073trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfffcffcf3fcfcfff3330ccff33333ccff0f3
noncomputable def c1073tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261171) c1073trl c1073trr
noncomputable def c1073t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65485) c1073tl c1073tr
noncomputable def c1073S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c1073t⟩
theorem c1073tll_closed : every (GhostNGram.checkLocal c1073M c1073S 2) c1073tll.values = true := by
  decide +kernel
theorem c1073tlr_closed : every (GhostNGram.checkLocal c1073M c1073S 2) c1073tlr.values = true := by
  decide +kernel
theorem c1073tl_closed : every (GhostNGram.checkLocal c1073M c1073S 2) c1073tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16188) c1073tll c1073tlr (by decide +kernel) c1073tll_closed c1073tlr_closed
theorem c1073trl_closed : every (GhostNGram.checkLocal c1073M c1073S 2) c1073trl.values = true := by
  decide +kernel
theorem c1073trr_closed : every (GhostNGram.checkLocal c1073M c1073S 2) c1073trr.values = true := by
  decide +kernel
theorem c1073tr_closed : every (GhostNGram.checkLocal c1073M c1073S 2) c1073tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261171) c1073trl c1073trr (by decide +kernel) c1073trl_closed c1073trr_closed
theorem c1073t_closed : every (GhostNGram.checkLocal c1073M c1073S 2) c1073t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65485) c1073tl c1073tr (by decide +kernel) c1073tl_closed c1073tr_closed
noncomputable def c1073 : VerifiedNonhalting4 := ⟨c1073M,
  GhostNGram.check_neverHalts c1073M c1073S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1073t_closed)⟩
noncomputable def c1074M : Machine 4 := unpackMachine4 1133493447
noncomputable def c1074t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3033f0ccc023337ccdf0f803133c4f3c000033cfcf3cf1
noncomputable def c1074S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1074t⟩
theorem c1074t_closed : every (GhostNGram.checkLocal c1074M c1074S 1) c1074t.values = true := by
  decide +kernel
noncomputable def c1074 : VerifiedNonhalting4 := ⟨c1074M,
  GhostNGram.check_neverHalts c1074M c1074S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1074t_closed)⟩
noncomputable def c1075M : Machine 4 := unpackMachine4 1133501207
noncomputable def c1075tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf008f03e3ff34fccd3cf3430020fc340c0d0cc3430f10000000310f3c4f0cd
noncomputable def c1075tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xfcfcffff3fc3cccf33ffccffcf330ccccc33ff0ccc0333ccf8ff3efc0cff333
noncomputable def c1075t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64574) c1075tl c1075tr
noncomputable def c1075S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c1075t⟩
theorem c1075tl_closed : every (GhostNGram.checkLocal c1075M c1075S 2) c1075tl.values = true := by
  decide +kernel
theorem c1075tr_closed : every (GhostNGram.checkLocal c1075M c1075S 2) c1075tr.values = true := by
  decide +kernel
theorem c1075t_closed : every (GhostNGram.checkLocal c1075M c1075S 2) c1075t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64574) c1075tl c1075tr (by decide +kernel) c1075tl_closed c1075tr_closed
noncomputable def c1075 : VerifiedNonhalting4 := ⟨c1075M,
  GhostNGram.check_neverHalts c1075M c1075S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1075t_closed)⟩
noncomputable def c1076M : Machine 4 := unpackMachine4 2413517207
noncomputable def c1076tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3c4ccd3cc7f3133c70310cc70c000000c000c7331
noncomputable def c1076tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf0ffc3f00f0c3f30ff0fb0333008cc2f30bc33
noncomputable def c1076t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c1076tl c1076tr
noncomputable def c1076S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1076t⟩
theorem c1076tl_closed : every (GhostNGram.checkLocal c1076M c1076S 1) c1076tl.values = true := by
  decide +kernel
theorem c1076tr_closed : every (GhostNGram.checkLocal c1076M c1076S 1) c1076tr.values = true := by
  decide +kernel
theorem c1076t_closed : every (GhostNGram.checkLocal c1076M c1076S 1) c1076t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c1076tl c1076tr (by decide +kernel) c1076tl_closed c1076tr_closed
noncomputable def c1076 : VerifiedNonhalting4 := ⟨c1076M,
  GhostNGram.check_neverHalts c1076M c1076S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1076t_closed)⟩
noncomputable def c1077M : Machine 4 := unpackMachine4 15213517207
noncomputable def c1077tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x30f10f3c400313cf00ffc0003c4f0c00f3003f000000033000c300fcc0
noncomputable def c1077tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf008303e3cf34ffcd0c008f0cd0f3343f0d00c34330d0c334fccd
noncomputable def c1077tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3085) c1077tll c1077tlr
noncomputable def c1077trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3fc3330ccccc33fc0cc0c333f0cc0033300ccf33e0f0f8fc3e3fcf8f033
noncomputable def c1077trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xccfc3f3ffffcc0c3f00cfff0f3ff3ccff33fcccccf33ffccff3f3
noncomputable def c1077tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62259) c1077trl c1077trr
noncomputable def c1077t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61502) c1077tl c1077tr
noncomputable def c1077S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c1077t⟩
theorem c1077tll_closed : every (GhostNGram.checkLocal c1077M c1077S 2) c1077tll.values = true := by
  decide +kernel
theorem c1077tlr_closed : every (GhostNGram.checkLocal c1077M c1077S 2) c1077tlr.values = true := by
  decide +kernel
theorem c1077tl_closed : every (GhostNGram.checkLocal c1077M c1077S 2) c1077tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3085) c1077tll c1077tlr (by decide +kernel) c1077tll_closed c1077tlr_closed
theorem c1077trl_closed : every (GhostNGram.checkLocal c1077M c1077S 2) c1077trl.values = true := by
  decide +kernel
theorem c1077trr_closed : every (GhostNGram.checkLocal c1077M c1077S 2) c1077trr.values = true := by
  decide +kernel
theorem c1077tr_closed : every (GhostNGram.checkLocal c1077M c1077S 2) c1077tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62259) c1077trl c1077trr (by decide +kernel) c1077trl_closed c1077trr_closed
theorem c1077t_closed : every (GhostNGram.checkLocal c1077M c1077S 2) c1077t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61502) c1077tl c1077tr (by decide +kernel) c1077tl_closed c1077tr_closed
noncomputable def c1077 : VerifiedNonhalting4 := ⟨c1077M,
  GhostNGram.check_neverHalts c1077M c1077S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1077t_closed)⟩
noncomputable def c1078M : Machine 4 := unpackMachine4 1133573227
noncomputable def c1078tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x31cf30fccff330cc000000c03303cc
noncomputable def c1078tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cfc3ec0cfcfd33c7cf133f4c02
noncomputable def c1078t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12337) c1078tl c1078tr
noncomputable def c1078S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1078t⟩
theorem c1078tl_closed : every (GhostNGram.checkLocal c1078M c1078S 1) c1078tl.values = true := by
  decide +kernel
theorem c1078tr_closed : every (GhostNGram.checkLocal c1078M c1078S 1) c1078tr.values = true := by
  decide +kernel
theorem c1078t_closed : every (GhostNGram.checkLocal c1078M c1078S 1) c1078t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12337) c1078tl c1078tr (by decide +kernel) c1078tl_closed c1078tr_closed
noncomputable def c1078 : VerifiedNonhalting4 := ⟨c1078M,
  GhostNGram.check_neverHalts c1078M c1078S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1078t_closed)⟩
noncomputable def c1079M : Machine 4 := unpackMachine4 1133573327
noncomputable def c1079tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3fff430020f3c4f0fd3f3f43fcc000c40f0c000000c000cf3030f1
noncomputable def c1079tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f3f3fffcffc3333ccfff33300cff0333c0f8fc3e3fcf8cc33
noncomputable def c1079t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15362) c1079tl c1079tr
noncomputable def c1079S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 3 3 2 0xf0c0), c1079t⟩
theorem c1079tl_closed : every (GhostNGram.checkLocal c1079M c1079S 2) c1079tl.values = true := by
  decide +kernel
theorem c1079tr_closed : every (GhostNGram.checkLocal c1079M c1079S 2) c1079tr.values = true := by
  decide +kernel
theorem c1079t_closed : every (GhostNGram.checkLocal c1079M c1079S 2) c1079t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15362) c1079tl c1079tr (by decide +kernel) c1079tl_closed c1079tr_closed
noncomputable def c1079 : VerifiedNonhalting4 := ⟨c1079M,
  GhostNGram.check_neverHalts c1079M c1079S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1079t_closed)⟩
noncomputable def c1080M : Machine 4 := unpackMachine4 1133573427
noncomputable def c1080tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfff3cfc0ff0ffcf0f00fc0003c0030f0cfc
noncomputable def c1080tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0ccc02f0fb033f0f4cfd33c7cf130f7cfd
noncomputable def c1080t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 49) c1080tl c1080tr
noncomputable def c1080S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1080t⟩
theorem c1080tl_closed : every (GhostNGram.checkLocal c1080M c1080S 1) c1080tl.values = true := by
  decide +kernel
theorem c1080tr_closed : every (GhostNGram.checkLocal c1080M c1080S 1) c1080tr.values = true := by
  decide +kernel
theorem c1080t_closed : every (GhostNGram.checkLocal c1080M c1080S 1) c1080t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 49) c1080tl c1080tr (by decide +kernel) c1080tl_closed c1080tr_closed
noncomputable def c1080 : VerifiedNonhalting4 := ⟨c1080M,
  GhostNGram.check_neverHalts c1080M c1080S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1080t_closed)⟩
noncomputable def c1081M : Machine 4 := unpackMachine4 1133573447
noncomputable def c1081t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3033f0ccc0233f7cfdf0f803133c4ffc00003fcfff3cf1
noncomputable def c1081S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1081t⟩
theorem c1081t_closed : every (GhostNGram.checkLocal c1081M c1081S 1) c1081t.values = true := by
  decide +kernel
noncomputable def c1081 : VerifiedNonhalting4 := ⟨c1081M,
  GhostNGram.check_neverHalts c1081M c1081S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1081t_closed)⟩
noncomputable def c1082M : Machine 4 := unpackMachine4 1139917247
noncomputable def c1082tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3370cd0c3400dc03730d33c403103c4ccc00000cc3f30ff1
noncomputable def c1082tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf33c3cc333c0ccc33cccff3ef3fbc3e3c08c3e3cf8033
noncomputable def c1082t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c1082tl c1082tr
noncomputable def c1082S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1082t⟩
theorem c1082tl_closed : every (GhostNGram.checkLocal c1082M c1082S 1) c1082tl.values = true := by
  decide +kernel
theorem c1082tr_closed : every (GhostNGram.checkLocal c1082M c1082S 1) c1082tr.values = true := by
  decide +kernel
theorem c1082t_closed : every (GhostNGram.checkLocal c1082M c1082S 1) c1082t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c1082tl c1082tr (by decide +kernel) c1082tl_closed c1082tr_closed
noncomputable def c1082 : VerifiedNonhalting4 := ⟨c1082M,
  GhostNGram.check_neverHalts c1082M c1082S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1082t_closed)⟩
noncomputable def c1083M : Machine 4 := unpackMachine4 1139997247
noncomputable def c1083t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcf03333cccfe300bc3e3ff80fd0fc703d00c400033303cc33c43fd
noncomputable def c1083S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1083t⟩
theorem c1083t_closed : every (GhostNGram.checkLocal c1083M c1083S 1) c1083t.values = true := by
  decide +kernel
noncomputable def c1083 : VerifiedNonhalting4 := ⟨c1083M,
  GhostNGram.check_neverHalts c1083M c1083S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1083t_closed)⟩
noncomputable def c1084M : Machine 4 := unpackMachine4 1139893267
noncomputable def c1084tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc023c08cf13fc430d3330fcc0000cc03f00031
noncomputable def c1084tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30f3cfcfffec0cf333c3fbcfef0fb33efcfb3fe
noncomputable def c1084t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12350) c1084tl c1084tr
noncomputable def c1084S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1084t⟩
theorem c1084tl_closed : every (GhostNGram.checkLocal c1084M c1084S 1) c1084tl.values = true := by
  decide +kernel
theorem c1084tr_closed : every (GhostNGram.checkLocal c1084M c1084S 1) c1084tr.values = true := by
  decide +kernel
theorem c1084t_closed : every (GhostNGram.checkLocal c1084M c1084S 1) c1084t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12350) c1084tl c1084tr (by decide +kernel) c1084tl_closed c1084tr_closed
noncomputable def c1084 : VerifiedNonhalting4 := ⟨c1084M,
  GhostNGram.check_neverHalts c1084M c1084S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1084t_closed)⟩
noncomputable def c1085M : Machine 4 := unpackMachine4 1139901267
noncomputable def c1085tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc023c08cf13fc430d3330fcc0000cc03f00031
noncomputable def c1085tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30f3cfcfffec0cf333c3fbcfef0fb33efcfb3fe
noncomputable def c1085t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12350) c1085tl c1085tr
noncomputable def c1085S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1085t⟩
theorem c1085tl_closed : every (GhostNGram.checkLocal c1085M c1085S 1) c1085tl.values = true := by
  decide +kernel
theorem c1085tr_closed : every (GhostNGram.checkLocal c1085M c1085S 1) c1085tr.values = true := by
  decide +kernel
theorem c1085t_closed : every (GhostNGram.checkLocal c1085M c1085S 1) c1085t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12350) c1085tl c1085tr (by decide +kernel) c1085tl_closed c1085tr_closed
noncomputable def c1085 : VerifiedNonhalting4 := ⟨c1085M,
  GhostNGram.check_neverHalts c1085M c1085S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1085t_closed)⟩
noncomputable def c1086M : Machine 4 := unpackMachine4 1139933267
noncomputable def c1086t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0ccc02c0fbc3e00c4cf10000cc0333033d
noncomputable def c1086S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1086t⟩
theorem c1086t_closed : every (GhostNGram.checkLocal c1086M c1086S 1) c1086t.values = true := by
  decide +kernel
noncomputable def c1086 : VerifiedNonhalting4 := ⟨c1086M,
  GhostNGram.check_neverHalts c1086M c1086S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1086t_closed)⟩
noncomputable def c1087M : Machine 4 := unpackMachine4 1139941267
noncomputable def c1087t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0ccc02c0fbc3e00c4cf10000cc0333033d
noncomputable def c1087S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1087t⟩
theorem c1087t_closed : every (GhostNGram.checkLocal c1087M c1087S 1) c1087t.values = true := by
  decide +kernel
noncomputable def c1087 : VerifiedNonhalting4 := ⟨c1087M,
  GhostNGram.check_neverHalts c1087M c1087S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1087t_closed)⟩
noncomputable def c1088M : Machine 4 := unpackMachine4 1139845327
noncomputable def c1088tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3008cf13fc4fcc000030c3330031
noncomputable def c1088tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfcf333c3cfffef0fbf3ef3fb033
noncomputable def c1088t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3842) c1088tl c1088tr
noncomputable def c1088S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1088t⟩
theorem c1088tl_closed : every (GhostNGram.checkLocal c1088M c1088S 1) c1088tl.values = true := by
  decide +kernel
theorem c1088tr_closed : every (GhostNGram.checkLocal c1088M c1088S 1) c1088tr.values = true := by
  decide +kernel
theorem c1088t_closed : every (GhostNGram.checkLocal c1088M c1088S 1) c1088t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3842) c1088tl c1088tr (by decide +kernel) c1088tl_closed c1088tr_closed
noncomputable def c1088 : VerifiedNonhalting4 := ⟨c1088M,
  GhostNGram.check_neverHalts c1088M c1088S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1088t_closed)⟩
noncomputable def c1089M : Machine 4 := unpackMachine4 1139893347
noncomputable def c1089tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3008ff10c340310000ccc3f30cf1
noncomputable def c1089tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfcf333c3cfffef0fbf3ef3fb033
noncomputable def c1089t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3842) c1089tl c1089tr
noncomputable def c1089S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1089t⟩
theorem c1089tl_closed : every (GhostNGram.checkLocal c1089M c1089S 1) c1089tl.values = true := by
  decide +kernel
theorem c1089tr_closed : every (GhostNGram.checkLocal c1089M c1089S 1) c1089tr.values = true := by
  decide +kernel
theorem c1089t_closed : every (GhostNGram.checkLocal c1089M c1089S 1) c1089t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3842) c1089tl c1089tr (by decide +kernel) c1089tl_closed c1089tr_closed
noncomputable def c1089 : VerifiedNonhalting4 := ⟨c1089M,
  GhostNGram.check_neverHalts c1089M c1089S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1089t_closed)⟩
noncomputable def c1090M : Machine 4 := unpackMachine4 1139901347
noncomputable def c1090tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3008ff10c340310000ccc3f30cf1
noncomputable def c1090tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfcf333c3cfffef0fbf3ef3fb033
noncomputable def c1090t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3842) c1090tl c1090tr
noncomputable def c1090S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1090t⟩
theorem c1090tl_closed : every (GhostNGram.checkLocal c1090M c1090S 1) c1090tl.values = true := by
  decide +kernel
theorem c1090tr_closed : every (GhostNGram.checkLocal c1090M c1090S 1) c1090tr.values = true := by
  decide +kernel
theorem c1090t_closed : every (GhostNGram.checkLocal c1090M c1090S 1) c1090t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3842) c1090tl c1090tr (by decide +kernel) c1090tl_closed c1090tr_closed
noncomputable def c1090 : VerifiedNonhalting4 := ⟨c1090M,
  GhostNGram.check_neverHalts c1090M c1090S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1090t_closed)⟩
noncomputable def c1091M : Machine 4 := unpackMachine4 1139933347
noncomputable def c1091t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30330cf4c02f0f80310000cc03330cf1
noncomputable def c1091S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1091t⟩
theorem c1091t_closed : every (GhostNGram.checkLocal c1091M c1091S 1) c1091t.values = true := by
  decide +kernel
noncomputable def c1091 : VerifiedNonhalting4 := ⟨c1091M,
  GhostNGram.check_neverHalts c1091M c1091S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1091t_closed)⟩
noncomputable def c1092M : Machine 4 := unpackMachine4 1139941347
noncomputable def c1092t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0ccc02f0f8cf10000ccc00c433d
noncomputable def c1092S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1092t⟩
theorem c1092t_closed : every (GhostNGram.checkLocal c1092M c1092S 1) c1092t.values = true := by
  decide +kernel
noncomputable def c1092 : VerifiedNonhalting4 := ⟨c1092M,
  GhostNGram.check_neverHalts c1092M c1092S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1092t_closed)⟩
noncomputable def c1093M : Machine 4 := unpackMachine4 3699845367
noncomputable def c1093tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x228101500bedd300546efb74c000b7dedd30a8c5f7772c000000004000006dd11002a30005dcb0002801b74c
noncomputable def c1093tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x36e8960151bbb67c4002800040a000bb745028002df6d9d1000a001e684a8c001b5b92a317ded6e405402ed9f1
noncomputable def c1093tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 60957313) c1093tll c1093tlr
noncomputable def c1093trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x11858000bee0167bbef6d805402eee620151bbbb988a89df77db601660003678002df6ea222a26005f6d805982fbdb6
noncomputable def c1093trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x151bdbb11c05a6efb6bb01500dbb11ca8e5f776bb4617bbeefb805400003832a38005daec05a02fb6bb
noncomputable def c1093tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1204070366190) c1093trl c1093trr
noncomputable def c1093t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 116844694) c1093tl c1093tr
noncomputable def c1093S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x2fbdeefb05f6006efbb8017dba3bdb81b70000), (unpackWindows 4 3 5 0x2a3002a00028000), c1093t⟩
theorem c1093tll_closed : every (GhostNGram.checkLocal c1093M c1093S 2) c1093tll.values = true := by
  decide +kernel
theorem c1093tlr_closed : every (GhostNGram.checkLocal c1093M c1093S 2) c1093tlr.values = true := by
  decide +kernel
theorem c1093tl_closed : every (GhostNGram.checkLocal c1093M c1093S 2) c1093tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 60957313) c1093tll c1093tlr (by decide +kernel) c1093tll_closed c1093tlr_closed
theorem c1093trl_closed : every (GhostNGram.checkLocal c1093M c1093S 2) c1093trl.values = true := by
  decide +kernel
theorem c1093trr_closed : every (GhostNGram.checkLocal c1093M c1093S 2) c1093trr.values = true := by
  decide +kernel
theorem c1093tr_closed : every (GhostNGram.checkLocal c1093M c1093S 2) c1093tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1204070366190) c1093trl c1093trr (by decide +kernel) c1093trl_closed c1093trr_closed
theorem c1093t_closed : every (GhostNGram.checkLocal c1093M c1093S 2) c1093t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 116844694) c1093tl c1093tr (by decide +kernel) c1093tl_closed c1093tr_closed
noncomputable def c1093 : VerifiedNonhalting4 := ⟨c1093M,
  GhostNGram.check_neverHalts c1093M c1093S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1093t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part053
