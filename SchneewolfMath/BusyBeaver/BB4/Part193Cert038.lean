import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part193
noncomputable def c4007M : Machine 4 := unpackMachine4 20501119477
noncomputable def c4007tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f1fff00f10ff0cfcf3f0ffc3cf3c3c0cf03f000c3c3030f3f3c
noncomputable def c4007tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fff0ffcfff3f38ccef33bfceffc83f23fc8cf2f3f7c32f3cbc0e
noncomputable def c4007t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c4007tl c4007tr
noncomputable def c4007S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c4007t⟩
theorem c4007tl_closed : every (GhostNGram.checkLocal c4007M c4007S 1) c4007tl.values = true := by
  decide +kernel
theorem c4007tr_closed : every (GhostNGram.checkLocal c4007M c4007S 1) c4007tr.values = true := by
  decide +kernel
theorem c4007t_closed : every (GhostNGram.checkLocal c4007M c4007S 1) c4007t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c4007tl c4007tr (by decide +kernel) c4007tl_closed c4007tr_closed
noncomputable def c4007 : VerifiedNonhalting4 := ⟨c4007M,
  GhostNGram.check_neverHalts c4007M c4007S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4007t_closed)⟩
noncomputable def c4008M : Machine 4 := unpackMachine4 23061119477
noncomputable def c4008tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33cffc0c3cf0f3f3000c3c300cc3cf0
noncomputable def c4008tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3f40f133f4ffcfcf0cfcf3f3ffc
noncomputable def c4008tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3900) c4008tll c4008tlr
noncomputable def c4008trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffc83f23fc8cf2fff7c32fccbcf2
noncomputable def c4008trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffcfcefc3bcce0f3bfce
noncomputable def c4008tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15374) c4008trl c4008trr
noncomputable def c4008t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c4008tl c4008tr
noncomputable def c4008S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c4008t⟩
theorem c4008tll_closed : every (GhostNGram.checkLocal c4008M c4008S 1) c4008tll.values = true := by
  decide +kernel
theorem c4008tlr_closed : every (GhostNGram.checkLocal c4008M c4008S 1) c4008tlr.values = true := by
  decide +kernel
theorem c4008tl_closed : every (GhostNGram.checkLocal c4008M c4008S 1) c4008tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3900) c4008tll c4008tlr (by decide +kernel) c4008tll_closed c4008tlr_closed
theorem c4008trl_closed : every (GhostNGram.checkLocal c4008M c4008S 1) c4008trl.values = true := by
  decide +kernel
theorem c4008trr_closed : every (GhostNGram.checkLocal c4008M c4008S 1) c4008trr.values = true := by
  decide +kernel
theorem c4008tr_closed : every (GhostNGram.checkLocal c4008M c4008S 1) c4008tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15374) c4008trl c4008trr (by decide +kernel) c4008trl_closed c4008trr_closed
theorem c4008t_closed : every (GhostNGram.checkLocal c4008M c4008S 1) c4008t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c4008tl c4008tr (by decide +kernel) c4008tl_closed c4008tr_closed
noncomputable def c4008 : VerifiedNonhalting4 := ⟨c4008M,
  GhostNGram.check_neverHalts c4008M c4008S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4008t_closed)⟩
noncomputable def c4009M : Machine 4 := unpackMachine4 88199477
noncomputable def c4009t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c0ec00cff20fcb3f2ffcb0f13037cfc00c0cfc03c7c0d
noncomputable def c4009S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4009t⟩
theorem c4009t_closed : every (GhostNGram.checkLocal c4009M c4009S 1) c4009t.values = true := by
  decide +kernel
noncomputable def c4009 : VerifiedNonhalting4 := ⟨c4009M,
  GhostNGram.check_neverHalts c4009M c4009S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4009t_closed)⟩
noncomputable def c4010M : Machine 4 := unpackMachine4 280199477
noncomputable def c4010t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf003ffcb3f23fcbc0ef0370f13037cfc00c0cfc03c43f2
noncomputable def c4010S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4010t⟩
theorem c4010t_closed : every (GhostNGram.checkLocal c4010M c4010S 1) c4010t.values = true := by
  decide +kernel
noncomputable def c4010 : VerifiedNonhalting4 := ⟨c4010M,
  GhostNGram.check_neverHalts c4010M c4010S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4010t_closed)⟩
noncomputable def c4011M : Machine 4 := unpackMachine4 920199477
noncomputable def c4011t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c33c0ccc33ffcb3f23fcbc0ef0370f13037cfc00c0cfc03c43f2
noncomputable def c4011S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4011t⟩
theorem c4011t_closed : every (GhostNGram.checkLocal c4011M c4011S 1) c4011t.values = true := by
  decide +kernel
noncomputable def c4011 : VerifiedNonhalting4 := ⟨c4011M,
  GhostNGram.check_neverHalts c4011M c4011S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4011t_closed)⟩
noncomputable def c4012M : Machine 4 := unpackMachine4 1112199477
noncomputable def c4012tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xfc3c433f10c3c40f31003c4f0f10fff033fcfcff030fc000c03f3cfc3f3fffc
noncomputable def c4012tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf0d0fc34f30dfc034330dfcc37fff10c0343ff1fcfc40ff13ffc4f00d
noncomputable def c4012tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62449) c4012tll c4012tlr
noncomputable def c4012trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3cf3bf3ce00f38f0cefc33833ce3c0380ff23ffc803f2ffc340cf23cfcbf00e
noncomputable def c4012trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xcff3f3fcfc3f300fccc3f303fcfc033303cfffce0ff38ffce300cfc0f3
noncomputable def c4012tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4046) c4012trl c4012trr
noncomputable def c4012t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65293) c4012tl c4012tr
noncomputable def c4012S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x3f3c3f00), (unpackWindows 4 3 2 0xfcf0c0), c4012t⟩
theorem c4012tll_closed : every (GhostNGram.checkLocal c4012M c4012S 2) c4012tll.values = true := by
  decide +kernel
theorem c4012tlr_closed : every (GhostNGram.checkLocal c4012M c4012S 2) c4012tlr.values = true := by
  decide +kernel
theorem c4012tl_closed : every (GhostNGram.checkLocal c4012M c4012S 2) c4012tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62449) c4012tll c4012tlr (by decide +kernel) c4012tll_closed c4012tlr_closed
theorem c4012trl_closed : every (GhostNGram.checkLocal c4012M c4012S 2) c4012trl.values = true := by
  decide +kernel
theorem c4012trr_closed : every (GhostNGram.checkLocal c4012M c4012S 2) c4012trr.values = true := by
  decide +kernel
theorem c4012tr_closed : every (GhostNGram.checkLocal c4012M c4012S 2) c4012tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4046) c4012trl c4012trr (by decide +kernel) c4012trl_closed c4012trr_closed
theorem c4012t_closed : every (GhostNGram.checkLocal c4012M c4012S 2) c4012t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65293) c4012tl c4012tr (by decide +kernel) c4012tl_closed c4012tr_closed
noncomputable def c4012 : VerifiedNonhalting4 := ⟨c4012M,
  GhostNGram.check_neverHalts c4012M c4012S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4012t_closed)⟩
noncomputable def c4013M : Machine 4 := unpackMachine4 1304239477
noncomputable def c4013t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xf0fcbc0e03c403033f0c0d
noncomputable def c4013S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c4013t⟩
theorem c4013t_closed : every (GhostNGram.checkLocal c4013M c4013S 1) c4013t.values = true := by
  decide +kernel
noncomputable def c4013 : VerifiedNonhalting4 := ⟨c4013M,
  GhostNGram.check_neverHalts c4013M c4013S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4013t_closed)⟩
noncomputable def c4014M : Machine 4 := unpackMachine4 2584239477
noncomputable def c4014tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3337ccd30340f1c3c7c0d00c4cfcf3f0c3c00c3c30f0f3031
noncomputable def c4014tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf0ffc3fc0f003cc0f0c3cff2ffcbcf203c8cf20fcbc0e
noncomputable def c4014t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c4014tl c4014tr
noncomputable def c4014S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4014t⟩
theorem c4014tl_closed : every (GhostNGram.checkLocal c4014M c4014S 1) c4014tl.values = true := by
  decide +kernel
theorem c4014tr_closed : every (GhostNGram.checkLocal c4014M c4014S 1) c4014tr.values = true := by
  decide +kernel
theorem c4014t_closed : every (GhostNGram.checkLocal c4014M c4014S 1) c4014t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c4014tl c4014tr (by decide +kernel) c4014tl_closed c4014tr_closed
noncomputable def c4014 : VerifiedNonhalting4 := ⟨c4014M,
  GhostNGram.check_neverHalts c4014M c4014S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4014t_closed)⟩
noncomputable def c4015M : Machine 4 := unpackMachine4 7704239477
noncomputable def c4015t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xf0fcbc0e03c403033f0c0d
noncomputable def c4015S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c4015t⟩
theorem c4015t_closed : every (GhostNGram.checkLocal c4015M c4015S 1) c4015t.values = true := by
  decide +kernel
noncomputable def c4015 : VerifiedNonhalting4 := ⟨c4015M,
  GhostNGram.check_neverHalts c4015M c4015S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4015t_closed)⟩
noncomputable def c4016M : Machine 4 := unpackMachine4 16664239477
noncomputable def c4016tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30cbc0d3337ccd33f00f100c3c30f0f0c0d
noncomputable def c4016tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcffc3f0cfcf3ff03803f33cbcf20fc8c3f
noncomputable def c4016t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c4016tl c4016tr
noncomputable def c4016S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4016t⟩
theorem c4016tl_closed : every (GhostNGram.checkLocal c4016M c4016S 1) c4016tl.values = true := by
  decide +kernel
theorem c4016tr_closed : every (GhostNGram.checkLocal c4016M c4016S 1) c4016tr.values = true := by
  decide +kernel
theorem c4016t_closed : every (GhostNGram.checkLocal c4016M c4016S 1) c4016t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c4016tl c4016tr (by decide +kernel) c4016tl_closed c4016tr_closed
noncomputable def c4016 : VerifiedNonhalting4 := ⟨c4016M,
  GhostNGram.check_neverHalts c4016M c4016S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4016t_closed)⟩
noncomputable def c4017M : Machine 4 := unpackMachine4 20504239477
noncomputable def c4017t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xff3803ffc383f2f03bcce30340f10fc4cfc00c00f03ff0f0d
noncomputable def c4017S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4017t⟩
theorem c4017t_closed : every (GhostNGram.checkLocal c4017M c4017S 1) c4017t.values = true := by
  decide +kernel
noncomputable def c4017 : VerifiedNonhalting4 := ⟨c4017M,
  GhostNGram.check_neverHalts c4017M c4017S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4017t_closed)⟩
noncomputable def c4018M : Machine 4 := unpackMachine4 21784239477
noncomputable def c4018t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3f0fcbc0e03c403033f0c0d
noncomputable def c4018S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c4018t⟩
theorem c4018t_closed : every (GhostNGram.checkLocal c4018M c4018S 1) c4018t.values = true := by
  decide +kernel
noncomputable def c4018 : VerifiedNonhalting4 := ⟨c4018M,
  GhostNGram.check_neverHalts c4018M c4018S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4018t_closed)⟩
noncomputable def c4019M : Machine 4 := unpackMachine4 88279477
noncomputable def c4019tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x28d98eee6dc3b663bb9b726d98eee6dc0468000db726d980036dca366000db71b1a00036dc000eebb9a500038003694000e3bb9a526ba000018000000000600eba0000180a2e80000600ed980036dc
noncomputable def c4019tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0xeee89d0000000ca040003aee2810468ebb9b726ba3aee6dca2e8ebb9b71b1a3aee6dca366ebb9b70ed9baee6dc9b66ebb9b7011a0eee6dc9ae83bb9b728ba0eee6dc6c683bb9b70eba3aee6dc
noncomputable def c4019tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1012017325788) c4019tlll c4019tllr
noncomputable def c4019tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x1b1a3aee5b5a2e8ebb96d411a3aee5b53ae8ebb96d66d9baee5b5a366ebb96d66ba3aee5b5000eebb96d411a00085b56c6800216d66d980085b5000e00216d4ed980085b5a36600216d4ed9baee5b5
noncomputable def c4019tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x23458eeebd16cd63bbaf457458eeebd18d16000ef45b358003bd15d16000ef440758eeebd18d1aebba335b36baee8cd5d1aebba3363468eee8cd6cda3bba3357468eee8cd01daebba3340758003bd1
noncomputable def c4019tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 31825258701) c4019tlrl c4019tlrr
noncomputable def c4019tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 61794461) c4019tll c4019tlr
noncomputable def c4019trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x1b36800040e00017714e08076800040ea362ebbaf44ed8baeebd19b62ebbaf4400000653828d16ebbaf45b35baeebd15d16ebbaf468d88eeebd13b623bbaf466d88eeebd101d6ebbaf44008baeebd1
noncomputable def c4019trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x26ba5dd772ea367775dcb8eba5dd772e3b67775dcb9b1a007772e000f775dcba6d9ddd772ea2e801ddcb8eba007772e9ae801ddcba6d9807772e000e01ddcb8ed9807772ea36601ddcb811a007772e
noncomputable def c4019trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2424106386446) c4019trll c4019trlr
noncomputable def c4019trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x2346ddd77466cdb775dd19746ddd77460001775dd19746ddd79ba8d1b775e6e8076ddd774601db775e6e974680779ba8d1a01de6e807680779ba0469775dcb9b1a5dd772e6cda01de6e9b36ddd79ba
noncomputable def c4019trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x9b63775e8ee8d8ddd7a3b0023775e8ed745ddd7a3b8d17775e8eced8ddd7a3b01d7775e8ee6d88077a3ba36201de8ec0088077a3b6cd6000288e3458000a233b6201de8edb35ddd7a3b
noncomputable def c4019trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 31541168675) c4019trrl c4019trrr
noncomputable def c4019tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2798806464302) c4019trl c4019trr
noncomputable def c4019t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2297359313) c4019tl c4019tr
noncomputable def c4019S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x2eeb807775dc3bb80018000), (unpackWindows 22 3 5 0x1b1a0234a2e935d0eba51b39b6676ce8d8cdb13b620046346ae8d6cda03b6345ae8b6cd603ac0038000), c4019t⟩
theorem c4019tlll_closed : every (GhostNGram.checkLocal c4019M c4019S 2) c4019tlll.values = true := by
  decide +kernel
theorem c4019tllr_closed : every (GhostNGram.checkLocal c4019M c4019S 2) c4019tllr.values = true := by
  decide +kernel
theorem c4019tll_closed : every (GhostNGram.checkLocal c4019M c4019S 2) c4019tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1012017325788) c4019tlll c4019tllr (by decide +kernel) c4019tlll_closed c4019tllr_closed
theorem c4019tlrl_closed : every (GhostNGram.checkLocal c4019M c4019S 2) c4019tlrl.values = true := by
  decide +kernel
theorem c4019tlrr_closed : every (GhostNGram.checkLocal c4019M c4019S 2) c4019tlrr.values = true := by
  decide +kernel
theorem c4019tlr_closed : every (GhostNGram.checkLocal c4019M c4019S 2) c4019tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 31825258701) c4019tlrl c4019tlrr (by decide +kernel) c4019tlrl_closed c4019tlrr_closed
theorem c4019tl_closed : every (GhostNGram.checkLocal c4019M c4019S 2) c4019tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 61794461) c4019tll c4019tlr (by decide +kernel) c4019tll_closed c4019tlr_closed
theorem c4019trll_closed : every (GhostNGram.checkLocal c4019M c4019S 2) c4019trll.values = true := by
  decide +kernel
theorem c4019trlr_closed : every (GhostNGram.checkLocal c4019M c4019S 2) c4019trlr.values = true := by
  decide +kernel
theorem c4019trl_closed : every (GhostNGram.checkLocal c4019M c4019S 2) c4019trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2424106386446) c4019trll c4019trlr (by decide +kernel) c4019trll_closed c4019trlr_closed
theorem c4019trrl_closed : every (GhostNGram.checkLocal c4019M c4019S 2) c4019trrl.values = true := by
  decide +kernel
theorem c4019trrr_closed : every (GhostNGram.checkLocal c4019M c4019S 2) c4019trrr.values = true := by
  decide +kernel
theorem c4019trr_closed : every (GhostNGram.checkLocal c4019M c4019S 2) c4019trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 31541168675) c4019trrl c4019trrr (by decide +kernel) c4019trrl_closed c4019trrr_closed
theorem c4019tr_closed : every (GhostNGram.checkLocal c4019M c4019S 2) c4019tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2798806464302) c4019trl c4019trr (by decide +kernel) c4019trl_closed c4019trr_closed
theorem c4019t_closed : every (GhostNGram.checkLocal c4019M c4019S 2) c4019t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2297359313) c4019tl c4019tr (by decide +kernel) c4019tl_closed c4019tr_closed
noncomputable def c4019 : VerifiedNonhalting4 := ⟨c4019M,
  GhostNGram.check_neverHalts c4019M c4019S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4019t_closed)⟩
noncomputable def c4020M : Machine 4 := unpackMachine4 280279477
noncomputable def c4020t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c03000f003ffcb3f23fcbc0ef0f70f130f7cfc00c0cfc03c43f2
noncomputable def c4020S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4020t⟩
theorem c4020t_closed : every (GhostNGram.checkLocal c4020M c4020S 1) c4020t.values = true := by
  decide +kernel
noncomputable def c4020 : VerifiedNonhalting4 := ⟨c4020M,
  GhostNGram.check_neverHalts c4020M c4020S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4020t_closed)⟩
noncomputable def c4021M : Machine 4 := unpackMachine4 472279477
noncomputable def c4021t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3c030fcbc0e03c403033f0c3d
noncomputable def c4021S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c4021t⟩
theorem c4021t_closed : every (GhostNGram.checkLocal c4021M c4021S 1) c4021t.values = true := by
  decide +kernel
noncomputable def c4021 : VerifiedNonhalting4 := ⟨c4021M,
  GhostNGram.check_neverHalts c4021M c4021S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4021t_closed)⟩
noncomputable def c4022M : Machine 4 := unpackMachine4 792279477
noncomputable def c4022t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3cfc3333cccce0fcbc0ef338f3df0f433d03c403033f3c3130f7f3d
noncomputable def c4022S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4022t⟩
theorem c4022t_closed : every (GhostNGram.checkLocal c4022M c4022S 1) c4022t.values = true := by
  decide +kernel
noncomputable def c4022 : VerifiedNonhalting4 := ⟨c4022M,
  GhostNGram.check_neverHalts c4022M c4022S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4022t_closed)⟩
noncomputable def c4023M : Machine 4 := unpackMachine4 920279477
noncomputable def c4023t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cc3f2f038c3d00c0cfc03c7c3d
noncomputable def c4023S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4023t⟩
theorem c4023t_closed : every (GhostNGram.checkLocal c4023M c4023S 1) c4023t.values = true := by
  decide +kernel
noncomputable def c4023 : VerifiedNonhalting4 := ⟨c4023M,
  GhostNGram.check_neverHalts c4023M c4023S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4023t_closed)⟩
noncomputable def c4024M : Machine 4 := unpackMachine4 1048279477
noncomputable def c4024t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3c330fcbc0e03c403033f0c3d
noncomputable def c4024S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c4024t⟩
theorem c4024t_closed : every (GhostNGram.checkLocal c4024M c4024S 1) c4024t.values = true := by
  decide +kernel
noncomputable def c4024 : VerifiedNonhalting4 := ⟨c4024M,
  GhostNGram.check_neverHalts c4024M c4024S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4024t_closed)⟩
noncomputable def c4025M : Machine 4 := unpackMachine4 1176279477
noncomputable def c4025tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf03dfc0f40f31003c4303dfc3f3f3fc000c03f3c0c3f3fffc
noncomputable def c4025tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf3f23ffcbff3d033c803f203cf43f3d0ccf4f33dfccf4ff3d
noncomputable def c4025tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 829) c4025tll c4025tlr
noncomputable def c4025trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3fce3ff38f3cefcf380fcefc33803cefc03830ce3c33833ce
noncomputable def c4025trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xfff3fffccf3f3fcfcc3ff33c3cff0f33c0cff0330c3cc33f3
noncomputable def c4025tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 262094) c4025trl c4025trr
noncomputable def c4025t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61454) c4025tl c4025tr
noncomputable def c4025S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x3f3c3f00), (unpackWindows 4 3 2 0xfcf0c0), c4025t⟩
theorem c4025tll_closed : every (GhostNGram.checkLocal c4025M c4025S 2) c4025tll.values = true := by
  decide +kernel
theorem c4025tlr_closed : every (GhostNGram.checkLocal c4025M c4025S 2) c4025tlr.values = true := by
  decide +kernel
theorem c4025tl_closed : every (GhostNGram.checkLocal c4025M c4025S 2) c4025tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 829) c4025tll c4025tlr (by decide +kernel) c4025tll_closed c4025tlr_closed
theorem c4025trl_closed : every (GhostNGram.checkLocal c4025M c4025S 2) c4025trl.values = true := by
  decide +kernel
theorem c4025trr_closed : every (GhostNGram.checkLocal c4025M c4025S 2) c4025trr.values = true := by
  decide +kernel
theorem c4025tr_closed : every (GhostNGram.checkLocal c4025M c4025S 2) c4025tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 262094) c4025trl c4025trr (by decide +kernel) c4025trl_closed c4025trr_closed
theorem c4025t_closed : every (GhostNGram.checkLocal c4025M c4025S 2) c4025t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61454) c4025tl c4025tr (by decide +kernel) c4025tl_closed c4025tr_closed
noncomputable def c4025 : VerifiedNonhalting4 := ⟨c4025M,
  GhostNGram.check_neverHalts c4025M c4025S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4025t_closed)⟩
noncomputable def c4026M : Machine 4 := unpackMachine4 7704319477
noncomputable def c4026t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf0fcbc0efc380f100c033033f0c3d
noncomputable def c4026S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c4026t⟩
theorem c4026t_closed : every (GhostNGram.checkLocal c4026M c4026S 1) c4026t.values = true := by
  decide +kernel
noncomputable def c4026 : VerifiedNonhalting4 := ⟨c4026M,
  GhostNGram.check_neverHalts c4026M c4026S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4026t_closed)⟩
noncomputable def c4027M : Machine 4 := unpackMachine4 14104319477
noncomputable def c4027tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f40f130f7c3df0f0cfc00c3c3030f3cfc
noncomputable def c4027tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3fc3ff3ffc0fff0c83f2f038cff
noncomputable def c4027t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c4027tl c4027tr
noncomputable def c4027S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4027t⟩
theorem c4027tl_closed : every (GhostNGram.checkLocal c4027M c4027S 1) c4027tl.values = true := by
  decide +kernel
theorem c4027tr_closed : every (GhostNGram.checkLocal c4027M c4027S 1) c4027tr.values = true := by
  decide +kernel
theorem c4027t_closed : every (GhostNGram.checkLocal c4027M c4027S 1) c4027t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c4027tl c4027tr (by decide +kernel) c4027tl_closed c4027tr_closed
noncomputable def c4027 : VerifiedNonhalting4 := ⟨c4027M,
  GhostNGram.check_neverHalts c4027M c4027S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4027t_closed)⟩
noncomputable def c4028M : Machine 4 := unpackMachine4 15384319477
noncomputable def c4028t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xff0fcbc0e03c403033f0c3d
noncomputable def c4028S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c4028t⟩
theorem c4028t_closed : every (GhostNGram.checkLocal c4028M c4028S 1) c4028t.values = true := by
  decide +kernel
noncomputable def c4028 : VerifiedNonhalting4 := ⟨c4028M,
  GhostNGram.check_neverHalts c4028M c4028S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4028t_closed)⟩
noncomputable def c4029M : Machine 4 := unpackMachine4 20504319477
noncomputable def c4029t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xff380fffc383f2f03bcce30f40f10fc4cfc00c03f03ff0f3d
noncomputable def c4029S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4029t⟩
theorem c4029t_closed : every (GhostNGram.checkLocal c4029M c4029S 1) c4029t.values = true := by
  decide +kernel
noncomputable def c4029 : VerifiedNonhalting4 := ⟨c4029M,
  GhostNGram.check_neverHalts c4029M c4029S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4029t_closed)⟩
noncomputable def c4030M : Machine 4 := unpackMachine4 21784319477
noncomputable def c4030t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3fce03fff0e0fcbc0ef3383f130f4ffc00c0cfc03c4f3d
noncomputable def c4030S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4030t⟩
theorem c4030t_closed : every (GhostNGram.checkLocal c4030M c4030S 1) c4030t.values = true := by
  decide +kernel
noncomputable def c4030 : VerifiedNonhalting4 := ⟨c4030M,
  GhostNGram.check_neverHalts c4030M c4030S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4030t_closed)⟩
noncomputable def c4031M : Machine 4 := unpackMachine4 23064319477
noncomputable def c4031t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xff0fcbc0e03c403033f0c3d
noncomputable def c4031S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c4031t⟩
theorem c4031t_closed : every (GhostNGram.checkLocal c4031M c4031S 1) c4031t.values = true := by
  decide +kernel
noncomputable def c4031 : VerifiedNonhalting4 := ⟨c4031M,
  GhostNGram.check_neverHalts c4031M c4031S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4031t_closed)⟩
noncomputable def c4032M : Machine 4 := unpackMachine4 2587399477
noncomputable def c4032tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf334032c3370f10334ccd00c4cfcf3f3c3000c0c3030f00f1
noncomputable def c4032tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f00f303800ec03bc0e3fc83f2cfc80f230cbc32c3cbff2
noncomputable def c4032t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c4032tl c4032tr
noncomputable def c4032S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4032t⟩
theorem c4032tl_closed : every (GhostNGram.checkLocal c4032M c4032S 1) c4032tl.values = true := by
  decide +kernel
theorem c4032tr_closed : every (GhostNGram.checkLocal c4032M c4032S 1) c4032tr.values = true := by
  decide +kernel
theorem c4032t_closed : every (GhostNGram.checkLocal c4032M c4032S 1) c4032t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c4032tl c4032tr (by decide +kernel) c4032tl_closed c4032tr_closed
noncomputable def c4032 : VerifiedNonhalting4 := ⟨c4032M,
  GhostNGram.check_neverHalts c4032M c4032S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4032t_closed)⟩
noncomputable def c4033M : Machine 4 := unpackMachine4 91439477
noncomputable def c4033tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x334ffc03c43f103c03f000c0c303cc0cfc
noncomputable def c4033tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303fc3bcceff3bc0e0fc800e3038f0e
noncomputable def c4033t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c4033tl c4033tr
noncomputable def c4033S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4033t⟩
theorem c4033tl_closed : every (GhostNGram.checkLocal c4033M c4033S 1) c4033tl.values = true := by
  decide +kernel
theorem c4033tr_closed : every (GhostNGram.checkLocal c4033M c4033S 1) c4033tr.values = true := by
  decide +kernel
theorem c4033t_closed : every (GhostNGram.checkLocal c4033M c4033S 1) c4033t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c4033tl c4033tr (by decide +kernel) c4033tl_closed c4033tr_closed
noncomputable def c4033 : VerifiedNonhalting4 := ⟨c4033M,
  GhostNGram.check_neverHalts c4033M c4033S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4033t_closed)⟩
noncomputable def c4034M : Machine 4 := unpackMachine4 155439477
noncomputable def c4034t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c0e0c0c3f20038c0e03c40cd00c0c3033f0032
noncomputable def c4034S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c4034t⟩
theorem c4034t_closed : every (GhostNGram.checkLocal c4034M c4034S 1) c4034t.values = true := by
  decide +kernel
noncomputable def c4034 : VerifiedNonhalting4 := ⟨c4034M,
  GhostNGram.check_neverHalts c4034M c4034S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4034t_closed)⟩
noncomputable def c4035M : Machine 4 := unpackMachine4 411439477
noncomputable def c4035t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f0e0c0cc0e0fc800ef0380f10334f3000c0c3033f0032
noncomputable def c4035S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c4035t⟩
theorem c4035t_closed : every (GhostNGram.checkLocal c4035M c4035S 1) c4035t.values = true := by
  decide +kernel
noncomputable def c4035 : VerifiedNonhalting4 := ⟨c4035M,
  GhostNGram.check_neverHalts c4035M c4035S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4035t_closed)⟩
noncomputable def c4036M : Machine 4 := unpackMachine4 539439477
noncomputable def c4036t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f0e0c0cc0e0fc800ef0380f10334f3000c0c3033f0032
noncomputable def c4036S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c4036t⟩
theorem c4036t_closed : every (GhostNGram.checkLocal c4036M c4036S 1) c4036t.values = true := by
  decide +kernel
noncomputable def c4036 : VerifiedNonhalting4 := ⟨c4036M,
  GhostNGram.check_neverHalts c4036M c4036S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4036t_closed)⟩
noncomputable def c4037M : Machine 4 := unpackMachine4 603439477
noncomputable def c4037t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc303f03800e303bf0e00c80f10334f3000c0c3033f03f2
noncomputable def c4037S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c4037t⟩
theorem c4037t_closed : every (GhostNGram.checkLocal c4037M c4037S 1) c4037t.values = true := by
  decide +kernel
noncomputable def c4037 : VerifiedNonhalting4 := ⟨c4037M,
  GhostNGram.check_neverHalts c4037M c4037S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4037t_closed)⟩
noncomputable def c4038M : Machine 4 := unpackMachine4 731439477
noncomputable def c4038tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf34ffc03c40cd33c0ff000c0c303cc0cfc
noncomputable def c4038tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x333fc3bcceff3bc0e0fc800e3038f0e
noncomputable def c4038t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c4038tl c4038tr
noncomputable def c4038S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4038t⟩
theorem c4038tl_closed : every (GhostNGram.checkLocal c4038M c4038S 1) c4038tl.values = true := by
  decide +kernel
theorem c4038tr_closed : every (GhostNGram.checkLocal c4038M c4038S 1) c4038tr.values = true := by
  decide +kernel
theorem c4038t_closed : every (GhostNGram.checkLocal c4038M c4038S 1) c4038t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c4038tl c4038tr (by decide +kernel) c4038tl_closed c4038tr_closed
noncomputable def c4038 : VerifiedNonhalting4 := ⟨c4038M,
  GhostNGram.check_neverHalts c4038M c4038S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4038t_closed)⟩
noncomputable def c4039M : Machine 4 := unpackMachine4 795439477
noncomputable def c4039tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3343cd03c4cf13fc4ff033f0f3000c0c3033c0ffc
noncomputable def c4039tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fce0ccff0ef3383ce303bc0e0cc83f20038f0e
noncomputable def c4039t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c4039tl c4039tr
noncomputable def c4039S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4039t⟩
theorem c4039tl_closed : every (GhostNGram.checkLocal c4039M c4039S 1) c4039tl.values = true := by
  decide +kernel
theorem c4039tr_closed : every (GhostNGram.checkLocal c4039M c4039S 1) c4039tr.values = true := by
  decide +kernel
theorem c4039t_closed : every (GhostNGram.checkLocal c4039M c4039S 1) c4039t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c4039tl c4039tr (by decide +kernel) c4039tl_closed c4039tr_closed
noncomputable def c4039 : VerifiedNonhalting4 := ⟨c4039M,
  GhostNGram.check_neverHalts c4039M c4039S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4039t_closed)⟩
noncomputable def c4040M : Machine 4 := unpackMachine4 1051439477
noncomputable def c4040tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcd3ff00f10fc40f000c0c303cc0cfc
noncomputable def c4040tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x333fc3bcceff3bc0e0fc800e3038f0e
noncomputable def c4040t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c4040tl c4040tr
noncomputable def c4040S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4040t⟩
theorem c4040tl_closed : every (GhostNGram.checkLocal c4040M c4040S 1) c4040tl.values = true := by
  decide +kernel
theorem c4040tr_closed : every (GhostNGram.checkLocal c4040M c4040S 1) c4040tr.values = true := by
  decide +kernel
theorem c4040t_closed : every (GhostNGram.checkLocal c4040M c4040S 1) c4040t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c4040tl c4040tr (by decide +kernel) c4040tl_closed c4040tr_closed
noncomputable def c4040 : VerifiedNonhalting4 := ⟨c4040M,
  GhostNGram.check_neverHalts c4040M c4040S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4040t_closed)⟩
noncomputable def c4041M : Machine 4 := unpackMachine4 1115439477
noncomputable def c4041t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f0e0cccc0e0fc800ef0380f10334f3000c0c3033f0032
noncomputable def c4041S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c4041t⟩
theorem c4041t_closed : every (GhostNGram.checkLocal c4041M c4041S 1) c4041t.values = true := by
  decide +kernel
noncomputable def c4041 : VerifiedNonhalting4 := ⟨c4041M,
  GhostNGram.check_neverHalts c4041M c4041S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4041t_closed)⟩
noncomputable def c4042M : Machine 4 := unpackMachine4 1243439477
noncomputable def c4042tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f203c40cd00c8cfc00c0c303cc0ffc
noncomputable def c4042tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3ff3833303cff0e303bc0e3c3bcce
noncomputable def c4042t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 14) c4042tl c4042tr
noncomputable def c4042S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4042t⟩
theorem c4042tl_closed : every (GhostNGram.checkLocal c4042M c4042S 1) c4042tl.values = true := by
  decide +kernel
theorem c4042tr_closed : every (GhostNGram.checkLocal c4042M c4042S 1) c4042tr.values = true := by
  decide +kernel
theorem c4042t_closed : every (GhostNGram.checkLocal c4042M c4042S 1) c4042t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 14) c4042tl c4042tr (by decide +kernel) c4042tl_closed c4042tr_closed
noncomputable def c4042 : VerifiedNonhalting4 := ⟨c4042M,
  GhostNGram.check_neverHalts c4042M c4042S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4042t_closed)⟩
noncomputable def c4043M : Machine 4 := unpackMachine4 2587479477
noncomputable def c4043tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3f40f103f4cfdf0f0cfc00c0c30f0c3031
noncomputable def c4043tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0f303bc0e303c3f2f0c8cf2f3c800e
noncomputable def c4043t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c4043tl c4043tr
noncomputable def c4043S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4043t⟩
theorem c4043tl_closed : every (GhostNGram.checkLocal c4043M c4043S 1) c4043tl.values = true := by
  decide +kernel
theorem c4043tr_closed : every (GhostNGram.checkLocal c4043M c4043S 1) c4043tr.values = true := by
  decide +kernel
theorem c4043t_closed : every (GhostNGram.checkLocal c4043M c4043S 1) c4043t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c4043tl c4043tr (by decide +kernel) c4043tl_closed c4043tr_closed
noncomputable def c4043 : VerifiedNonhalting4 := ⟨c4043M,
  GhostNGram.check_neverHalts c4043M c4043S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4043t_closed)⟩
noncomputable def c4044M : Machine 4 := unpackMachine4 15387479477
noncomputable def c4044tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f403203c7cf1ffc4ffcf0c4f3000c0c3033f3f31
noncomputable def c4044tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30fcf3ff338fceff38f0efc3bc0e0038c0e0c38cce
noncomputable def c4044t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c4044tl c4044tr
noncomputable def c4044S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4044t⟩
theorem c4044tl_closed : every (GhostNGram.checkLocal c4044M c4044S 1) c4044tl.values = true := by
  decide +kernel
theorem c4044tr_closed : every (GhostNGram.checkLocal c4044M c4044S 1) c4044tr.values = true := by
  decide +kernel
theorem c4044t_closed : every (GhostNGram.checkLocal c4044M c4044S 1) c4044t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c4044tl c4044tr (by decide +kernel) c4044tl_closed c4044tr_closed
noncomputable def c4044 : VerifiedNonhalting4 := ⟨c4044M,
  GhostNGram.check_neverHalts c4044M c4044S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4044t_closed)⟩
noncomputable def c4045M : Machine 4 := unpackMachine4 91519477
noncomputable def c4045t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0383c30fc800e30380f103f40fc00c0c3033f0032
noncomputable def c4045S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c4045t⟩
theorem c4045t_closed : every (GhostNGram.checkLocal c4045M c4045S 1) c4045t.values = true := by
  decide +kernel
noncomputable def c4045 : VerifiedNonhalting4 := ⟨c4045M,
  GhostNGram.check_neverHalts c4045M c4045S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4045t_closed)⟩
noncomputable def c4046M : Machine 4 := unpackMachine4 155519477
noncomputable def c4046t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c0e0f0c3f20038c0e03c40fd00c0c3033f0032
noncomputable def c4046S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c4046t⟩
theorem c4046t_closed : every (GhostNGram.checkLocal c4046M c4046S 1) c4046t.values = true := by
  decide +kernel
noncomputable def c4046 : VerifiedNonhalting4 := ⟨c4046M,
  GhostNGram.check_neverHalts c4046M c4046S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4046t_closed)⟩
noncomputable def c4047M : Machine 4 := unpackMachine4 219519477
noncomputable def c4047tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fd00c8ffc03c40fd33c0ff000c0c303cc0cfc
noncomputable def c4047tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fce0f0c0cef3383cef038f0e0fc800e303bf0e
noncomputable def c4047t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c4047tl c4047tr
noncomputable def c4047S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4047t⟩
theorem c4047tl_closed : every (GhostNGram.checkLocal c4047M c4047S 1) c4047tl.values = true := by
  decide +kernel
theorem c4047tr_closed : every (GhostNGram.checkLocal c4047M c4047S 1) c4047tr.values = true := by
  decide +kernel
theorem c4047t_closed : every (GhostNGram.checkLocal c4047M c4047S 1) c4047t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c4047tl c4047tr (by decide +kernel) c4047tl_closed c4047tr_closed
noncomputable def c4047 : VerifiedNonhalting4 := ⟨c4047M,
  GhostNGram.check_neverHalts c4047M c4047S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4047t_closed)⟩
noncomputable def c4048M : Machine 4 := unpackMachine4 411519477
noncomputable def c4048tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x323ff00f103f4f3000c0c300cc0cfc
noncomputable def c4048tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0fcceff38f0e0038c0ef03bf0e
noncomputable def c4048t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c4048tl c4048tr
noncomputable def c4048S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4048t⟩
theorem c4048tl_closed : every (GhostNGram.checkLocal c4048M c4048S 1) c4048tl.values = true := by
  decide +kernel
theorem c4048tr_closed : every (GhostNGram.checkLocal c4048M c4048S 1) c4048tr.values = true := by
  decide +kernel
theorem c4048t_closed : every (GhostNGram.checkLocal c4048M c4048S 1) c4048t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c4048tl c4048tr (by decide +kernel) c4048tl_closed c4048tr_closed
noncomputable def c4048 : VerifiedNonhalting4 := ⟨c4048M,
  GhostNGram.check_neverHalts c4048M c4048S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4048t_closed)⟩
noncomputable def c4049M : Machine 4 := unpackMachine4 475519477
noncomputable def c4049tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3f40f31003c430fc000c030300fcf3f0fc
noncomputable def c4049tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf0cf00efc038000e033c803f23cfc8300e
noncomputable def c4049t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50) c4049tl c4049tr
noncomputable def c4049S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0x3c3f00), (unpackWindows 4 3 2 0xfcf0c0), c4049t⟩
theorem c4049tl_closed : every (GhostNGram.checkLocal c4049M c4049S 2) c4049tl.values = true := by
  decide +kernel
theorem c4049tr_closed : every (GhostNGram.checkLocal c4049M c4049S 2) c4049tr.values = true := by
  decide +kernel
theorem c4049t_closed : every (GhostNGram.checkLocal c4049M c4049S 2) c4049t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50) c4049tl c4049tr (by decide +kernel) c4049tl_closed c4049tr_closed
noncomputable def c4049 : VerifiedNonhalting4 := ⟨c4049M,
  GhostNGram.check_neverHalts c4049M c4049S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4049t_closed)⟩
noncomputable def c4050M : Machine 4 := unpackMachine4 539519477
noncomputable def c4050tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff4ffc03c40fd33c0ff000c0c303cc0cfc
noncomputable def c4050tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0ff0ef33bfce303bc0e0cc83f20038f0e
noncomputable def c4050t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c4050tl c4050tr
noncomputable def c4050S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4050t⟩
theorem c4050tl_closed : every (GhostNGram.checkLocal c4050M c4050S 1) c4050tl.values = true := by
  decide +kernel
theorem c4050tr_closed : every (GhostNGram.checkLocal c4050M c4050S 1) c4050tr.values = true := by
  decide +kernel
theorem c4050t_closed : every (GhostNGram.checkLocal c4050M c4050S 1) c4050t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c4050tl c4050tr (by decide +kernel) c4050tl_closed c4050tr_closed
noncomputable def c4050 : VerifiedNonhalting4 := ⟨c4050M,
  GhostNGram.check_neverHalts c4050M c4050S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4050t_closed)⟩
noncomputable def c4051M : Machine 4 := unpackMachine4 603519477
noncomputable def c4051tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f203c40fd00c8cfc00c0c303cc0ffc
noncomputable def c4051tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3ff380030c0ff0e303bc0e3c3bcce
noncomputable def c4051t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 14) c4051tl c4051tr
noncomputable def c4051S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4051t⟩
theorem c4051tl_closed : every (GhostNGram.checkLocal c4051M c4051S 1) c4051tl.values = true := by
  decide +kernel
theorem c4051tr_closed : every (GhostNGram.checkLocal c4051M c4051S 1) c4051tr.values = true := by
  decide +kernel
theorem c4051t_closed : every (GhostNGram.checkLocal c4051M c4051S 1) c4051t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 14) c4051tl c4051tr (by decide +kernel) c4051tl_closed c4051tr_closed
noncomputable def c4051 : VerifiedNonhalting4 := ⟨c4051M,
  GhostNGram.check_neverHalts c4051M c4051S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4051t_closed)⟩
noncomputable def c4052M : Machine 4 := unpackMachine4 731519477
noncomputable def c4052t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c0e0fcc3f20038c0e03c40fd00c0c3033f0032
noncomputable def c4052S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c4052t⟩
theorem c4052t_closed : every (GhostNGram.checkLocal c4052M c4052S 1) c4052t.values = true := by
  decide +kernel
noncomputable def c4052 : VerifiedNonhalting4 := ⟨c4052M,
  GhostNGram.check_neverHalts c4052M c4052S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4052t_closed)⟩
noncomputable def c4053M : Machine 4 := unpackMachine4 859519477
noncomputable def c4053t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f3fc38ccef03800e303830e00c80f103f4f3000c0c3033f03f2
noncomputable def c4053S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c4053t⟩
theorem c4053t_closed : every (GhostNGram.checkLocal c4053M c4053S 1) c4053t.values = true := by
  decide +kernel
noncomputable def c4053 : VerifiedNonhalting4 := ⟨c4053M,
  GhostNGram.check_neverHalts c4053M c4053S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4053t_closed)⟩
noncomputable def c4054M : Machine 4 := unpackMachine4 1051519477
noncomputable def c4054tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfd3ff00f10fc43f000c0c303cc0cfc
noncomputable def c4054tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3fc3bcceff3bc0e0fc800e3038f0e
noncomputable def c4054t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c4054tl c4054tr
noncomputable def c4054S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4054t⟩
theorem c4054tl_closed : every (GhostNGram.checkLocal c4054M c4054S 1) c4054tl.values = true := by
  decide +kernel
theorem c4054tr_closed : every (GhostNGram.checkLocal c4054M c4054S 1) c4054tr.values = true := by
  decide +kernel
theorem c4054t_closed : every (GhostNGram.checkLocal c4054M c4054S 1) c4054t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c4054tl c4054tr (by decide +kernel) c4054tl_closed c4054tr_closed
noncomputable def c4054 : VerifiedNonhalting4 := ⟨c4054M,
  GhostNGram.check_neverHalts c4054M c4054S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4054t_closed)⟩
noncomputable def c4055M : Machine 4 := unpackMachine4 1115519477
noncomputable def c4055tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3203c43f103f4cfc00c0c303cc0ffc
noncomputable def c4055tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcfcceff38f0e0038c0ef03bf0e
noncomputable def c4055t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c4055tl c4055tr
noncomputable def c4055S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4055t⟩
theorem c4055tl_closed : every (GhostNGram.checkLocal c4055M c4055S 1) c4055tl.values = true := by
  decide +kernel
theorem c4055tr_closed : every (GhostNGram.checkLocal c4055M c4055S 1) c4055tr.values = true := by
  decide +kernel
theorem c4055t_closed : every (GhostNGram.checkLocal c4055M c4055S 1) c4055t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c4055tl c4055tr (by decide +kernel) c4055tl_closed c4055tr_closed
noncomputable def c4055 : VerifiedNonhalting4 := ⟨c4055M,
  GhostNGram.check_neverHalts c4055M c4055S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4055t_closed)⟩
noncomputable def c4056M : Machine 4 := unpackMachine4 1179519477
noncomputable def c4056tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc80f103f4cfc00c0c303cc0ffc
noncomputable def c4056tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcfcceff38f0e0038c0ef03bf0e
noncomputable def c4056t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c4056tl c4056tr
noncomputable def c4056S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4056t⟩
theorem c4056tl_closed : every (GhostNGram.checkLocal c4056M c4056S 1) c4056tl.values = true := by
  decide +kernel
theorem c4056tr_closed : every (GhostNGram.checkLocal c4056M c4056S 1) c4056tr.values = true := by
  decide +kernel
theorem c4056t_closed : every (GhostNGram.checkLocal c4056M c4056S 1) c4056t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c4056tl c4056tr (by decide +kernel) c4056tl_closed c4056tr_closed
noncomputable def c4056 : VerifiedNonhalting4 := ⟨c4056M,
  GhostNGram.check_neverHalts c4056M c4056S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4056t_closed)⟩
noncomputable def c4057M : Machine 4 := unpackMachine4 1243519477
noncomputable def c4057tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc80f103f4cfc00c0c303cc0ffc
noncomputable def c4057tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcfcceff38f0e0038c0ef03bf0e
noncomputable def c4057t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c4057tl c4057tr
noncomputable def c4057S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4057t⟩
theorem c4057tl_closed : every (GhostNGram.checkLocal c4057M c4057S 1) c4057tl.values = true := by
  decide +kernel
theorem c4057tr_closed : every (GhostNGram.checkLocal c4057M c4057S 1) c4057tr.values = true := by
  decide +kernel
theorem c4057t_closed : every (GhostNGram.checkLocal c4057M c4057S 1) c4057t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c4057tl c4057tr (by decide +kernel) c4057tl_closed c4057tr_closed
noncomputable def c4057 : VerifiedNonhalting4 := ⟨c4057M,
  GhostNGram.check_neverHalts c4057M c4057S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4057t_closed)⟩
noncomputable def c4058M : Machine 4 := unpackMachine4 1374567477
noncomputable def c4058tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c4cfc3ff00f1c3c03f000c303003c33f0
noncomputable def c4058tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf0fff38303303fcce3fc43f2f0383ce
noncomputable def c4058t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c4058tl c4058tr
noncomputable def c4058S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4058t⟩
theorem c4058tl_closed : every (GhostNGram.checkLocal c4058M c4058S 1) c4058tl.values = true := by
  decide +kernel
theorem c4058tr_closed : every (GhostNGram.checkLocal c4058M c4058S 1) c4058tr.values = true := by
  decide +kernel
theorem c4058t_closed : every (GhostNGram.checkLocal c4058M c4058S 1) c4058t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c4058tl c4058tr (by decide +kernel) c4058tl_closed c4058tr_closed
noncomputable def c4058 : VerifiedNonhalting4 := ⟨c4058M,
  GhostNGram.check_neverHalts c4058M c4058S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4058t_closed)⟩
noncomputable def c4059M : Machine 4 := unpackMachine4 1438567477
noncomputable def c4059tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f13ff00f133c73f000c3030c3c0cfc
noncomputable def c4059tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c3c303303c3ce0fcbc0ef33bfce
noncomputable def c4059t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c4059tl c4059tr
noncomputable def c4059S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4059t⟩
theorem c4059tl_closed : every (GhostNGram.checkLocal c4059M c4059S 1) c4059tl.values = true := by
  decide +kernel
theorem c4059tr_closed : every (GhostNGram.checkLocal c4059M c4059S 1) c4059tr.values = true := by
  decide +kernel
theorem c4059t_closed : every (GhostNGram.checkLocal c4059M c4059S 1) c4059t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c4059tl c4059tr (by decide +kernel) c4059tl_closed c4059tr_closed
noncomputable def c4059 : VerifiedNonhalting4 := ⟨c4059M,
  GhostNGram.check_neverHalts c4059M c4059S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4059t_closed)⟩
noncomputable def c4060M : Machine 4 := unpackMachine4 1502567477
noncomputable def c4060t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc03cf00e00f380f03003c430f1000c0c0300c3f003f2
noncomputable def c4060S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 2 3 2 0xc0), c4060t⟩
theorem c4060t_closed : every (GhostNGram.checkLocal c4060M c4060S 2) c4060t.values = true := by
  decide +kernel
noncomputable def c4060 : VerifiedNonhalting4 := ⟨c4060M,
  GhostNGram.check_neverHalts c4060M c4060S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4060t_closed)⟩
noncomputable def c4061M : Machine 4 := unpackMachine4 1694567477
noncomputable def c4061tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf133f0ffc03c70f000c3030ccc33f0
noncomputable def c4061tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf0fff38303303fcce0fcbc0efc383ce
noncomputable def c4061t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c4061tl c4061tr
noncomputable def c4061S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4061t⟩
theorem c4061tl_closed : every (GhostNGram.checkLocal c4061M c4061S 1) c4061tl.values = true := by
  decide +kernel
theorem c4061tr_closed : every (GhostNGram.checkLocal c4061M c4061S 1) c4061tr.values = true := by
  decide +kernel
theorem c4061t_closed : every (GhostNGram.checkLocal c4061M c4061S 1) c4061t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c4061tl c4061tr (by decide +kernel) c4061tl_closed c4061tr_closed
noncomputable def c4061 : VerifiedNonhalting4 := ⟨c4061M,
  GhostNGram.check_neverHalts c4061M c4061S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4061t_closed)⟩
noncomputable def c4062M : Machine 4 := unpackMachine4 1886567477
noncomputable def c4062tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fc4ffc03c4cf1c3c33f000c3030ccc0cfc
noncomputable def c4062tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf0f000c303303c3cef03bf0ef33bfce
noncomputable def c4062t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c4062tl c4062tr
noncomputable def c4062S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4062t⟩
theorem c4062tl_closed : every (GhostNGram.checkLocal c4062M c4062S 1) c4062tl.values = true := by
  decide +kernel
theorem c4062tr_closed : every (GhostNGram.checkLocal c4062M c4062S 1) c4062tr.values = true := by
  decide +kernel
theorem c4062t_closed : every (GhostNGram.checkLocal c4062M c4062S 1) c4062t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c4062tl c4062tr (by decide +kernel) c4062tl_closed c4062tr_closed
noncomputable def c4062 : VerifiedNonhalting4 := ⟨c4062M,
  GhostNGram.check_neverHalts c4062M c4062S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4062t_closed)⟩
noncomputable def c4063M : Machine 4 := unpackMachine4 2078567477
noncomputable def c4063tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c4ffc03c73f000c3030c3c0cfc
noncomputable def c4063tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c3c333303c3ce0fcbc0ef33bfce
noncomputable def c4063t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c4063tl c4063tr
noncomputable def c4063S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4063t⟩
theorem c4063tl_closed : every (GhostNGram.checkLocal c4063M c4063S 1) c4063tl.values = true := by
  decide +kernel
theorem c4063tr_closed : every (GhostNGram.checkLocal c4063M c4063S 1) c4063tr.values = true := by
  decide +kernel
theorem c4063t_closed : every (GhostNGram.checkLocal c4063M c4063S 1) c4063t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c4063tl c4063tr (by decide +kernel) c4063tl_closed c4063tr_closed
noncomputable def c4063 : VerifiedNonhalting4 := ⟨c4063M,
  GhostNGram.check_neverHalts c4063M c4063S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4063t_closed)⟩
noncomputable def c4064M : Machine 4 := unpackMachine4 2142567477
noncomputable def c4064tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf3fc030fcf0fc00ff033fc3c0f000fc3c030000c0c030303c0c3f0
noncomputable def c4064tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xff10ffc4f0f10cfc4f3f13fff000f10cff0f3fc0fff030f1
noncomputable def c4064tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61692) c4064tll c4064tlr
noncomputable def c4064trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3cf3bf3cefc33803ce0cf38f00efc0380ff200fc833f20ffc8f0ce
noncomputable def c4064trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f0f3fc3c330f3cc3c0f0f03ccc300f0ff38ffcefff38f00f
noncomputable def c4064tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4046) c4064trl c4064trr
noncomputable def c4064t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65521) c4064tl c4064tr
noncomputable def c4064S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c4064t⟩
theorem c4064tll_closed : every (GhostNGram.checkLocal c4064M c4064S 2) c4064tll.values = true := by
  decide +kernel
theorem c4064tlr_closed : every (GhostNGram.checkLocal c4064M c4064S 2) c4064tlr.values = true := by
  decide +kernel
theorem c4064tl_closed : every (GhostNGram.checkLocal c4064M c4064S 2) c4064tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61692) c4064tll c4064tlr (by decide +kernel) c4064tll_closed c4064tlr_closed
theorem c4064trl_closed : every (GhostNGram.checkLocal c4064M c4064S 2) c4064trl.values = true := by
  decide +kernel
theorem c4064trr_closed : every (GhostNGram.checkLocal c4064M c4064S 2) c4064trr.values = true := by
  decide +kernel
theorem c4064tr_closed : every (GhostNGram.checkLocal c4064M c4064S 2) c4064tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4046) c4064trl c4064trr (by decide +kernel) c4064trl_closed c4064trr_closed
theorem c4064t_closed : every (GhostNGram.checkLocal c4064M c4064S 2) c4064t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65521) c4064tl c4064tr (by decide +kernel) c4064tl_closed c4064tr_closed
noncomputable def c4064 : VerifiedNonhalting4 := ⟨c4064M,
  GhostNGram.check_neverHalts c4064M c4064S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4064t_closed)⟩
noncomputable def c4065M : Machine 4 := unpackMachine4 2334567477
noncomputable def c4065tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c4cfc3ff00f103c30f000c3030ccc33f0
noncomputable def c4065tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c3ffce0cccc0ffc3bcce3fc43f2f0383ce
noncomputable def c4065t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c4065tl c4065tr
noncomputable def c4065S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4065t⟩
theorem c4065tl_closed : every (GhostNGram.checkLocal c4065M c4065S 1) c4065tl.values = true := by
  decide +kernel
theorem c4065tr_closed : every (GhostNGram.checkLocal c4065M c4065S 1) c4065tr.values = true := by
  decide +kernel
theorem c4065t_closed : every (GhostNGram.checkLocal c4065M c4065S 1) c4065t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c4065tl c4065tr (by decide +kernel) c4065tl_closed c4065tr_closed
noncomputable def c4065 : VerifiedNonhalting4 := ⟨c4065M,
  GhostNGram.check_neverHalts c4065M c4065S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4065t_closed)⟩
noncomputable def c4066M : Machine 4 := unpackMachine4 2398567477
noncomputable def c4066tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf133f0ffc03c70f000c3030ccc33f0
noncomputable def c4066tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf0fff38333303fcce0fcbc0efc383ce
noncomputable def c4066t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c4066tl c4066tr
noncomputable def c4066S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4066t⟩
theorem c4066tl_closed : every (GhostNGram.checkLocal c4066M c4066S 1) c4066tl.values = true := by
  decide +kernel
theorem c4066tr_closed : every (GhostNGram.checkLocal c4066M c4066S 1) c4066tr.values = true := by
  decide +kernel
theorem c4066t_closed : every (GhostNGram.checkLocal c4066M c4066S 1) c4066t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c4066tl c4066tr (by decide +kernel) c4066tl_closed c4066tr_closed
noncomputable def c4066 : VerifiedNonhalting4 := ⟨c4066M,
  GhostNGram.check_neverHalts c4066M c4066S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4066t_closed)⟩
noncomputable def c4067M : Machine 4 := unpackMachine4 2462567477
noncomputable def c4067tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc3f3f0fcf3fc00ff033fc03f3c30fc3c0f000fc3c030000c0c030303c3c3f0
noncomputable def c4067tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3ff13ffc7f3f10cfc4f3f103fc430f13c3c7fffcfcff03ffc003c7f0f1
noncomputable def c4067tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13308) c4067tll c4067tlr
noncomputable def c4067trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xfcf380fce0cf3bf0ce00f38f3cefc038fff23c038f3f2033c803f203fc8f0ce
noncomputable def c4067trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xff0fffc3c0f0f3cc3ff30f0fc3cf00ffc03c0f333ff3bffce0c03c330f
noncomputable def c4067tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16334) c4067trl c4067trr
noncomputable def c4067t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 262129) c4067tl c4067tr
noncomputable def c4067S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x3f3c3f00), (unpackWindows 4 3 2 0xfcf0c0), c4067t⟩
theorem c4067tll_closed : every (GhostNGram.checkLocal c4067M c4067S 2) c4067tll.values = true := by
  decide +kernel
theorem c4067tlr_closed : every (GhostNGram.checkLocal c4067M c4067S 2) c4067tlr.values = true := by
  decide +kernel
theorem c4067tl_closed : every (GhostNGram.checkLocal c4067M c4067S 2) c4067tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13308) c4067tll c4067tlr (by decide +kernel) c4067tll_closed c4067tlr_closed
theorem c4067trl_closed : every (GhostNGram.checkLocal c4067M c4067S 2) c4067trl.values = true := by
  decide +kernel
theorem c4067trr_closed : every (GhostNGram.checkLocal c4067M c4067S 2) c4067trr.values = true := by
  decide +kernel
theorem c4067tr_closed : every (GhostNGram.checkLocal c4067M c4067S 2) c4067tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16334) c4067trl c4067trr (by decide +kernel) c4067trl_closed c4067trr_closed
theorem c4067t_closed : every (GhostNGram.checkLocal c4067M c4067S 2) c4067t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 262129) c4067tl c4067tr (by decide +kernel) c4067tl_closed c4067tr_closed
noncomputable def c4067 : VerifiedNonhalting4 := ⟨c4067M,
  GhostNGram.check_neverHalts c4067M c4067S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4067t_closed)⟩
noncomputable def c4068M : Machine 4 := unpackMachine4 2526567477
noncomputable def c4068tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fc4ffc03c4cf1c3c33f000c3030ccc0cfc
noncomputable def c4068tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c3c0f30fccc0f0f3bfcef03bf0ef338333
noncomputable def c4068t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c4068tl c4068tr
noncomputable def c4068S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4068t⟩
theorem c4068tl_closed : every (GhostNGram.checkLocal c4068M c4068S 1) c4068tl.values = true := by
  decide +kernel
theorem c4068tr_closed : every (GhostNGram.checkLocal c4068M c4068S 1) c4068tr.values = true := by
  decide +kernel
theorem c4068t_closed : every (GhostNGram.checkLocal c4068M c4068S 1) c4068t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c4068tl c4068tr (by decide +kernel) c4068tl_closed c4068tr_closed
noncomputable def c4068 : VerifiedNonhalting4 := ⟨c4068M,
  GhostNGram.check_neverHalts c4068M c4068S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4068t_closed)⟩
noncomputable def c4069M : Machine 4 := unpackMachine4 2590599477
noncomputable def c4069tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3337ccdc0c40f1c3c4cfcf3f0c3c00c3c30f0f0031
noncomputable def c4069tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x303fc0fffcbc0ec03c3f2cfc8cf203cb0f2f3c8ff2
noncomputable def c4069t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c4069tl c4069tr
noncomputable def c4069S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4069t⟩
theorem c4069tl_closed : every (GhostNGram.checkLocal c4069M c4069S 1) c4069tl.values = true := by
  decide +kernel
theorem c4069tr_closed : every (GhostNGram.checkLocal c4069M c4069S 1) c4069tr.values = true := by
  decide +kernel
theorem c4069t_closed : every (GhostNGram.checkLocal c4069M c4069S 1) c4069t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c4069tl c4069tr (by decide +kernel) c4069tl_closed c4069tr_closed
noncomputable def c4069 : VerifiedNonhalting4 := ⟨c4069M,
  GhostNGram.check_neverHalts c4069M c4069S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4069t_closed)⟩
noncomputable def c4070M : Machine 4 := unpackMachine4 2590615477
noncomputable def c4070tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf1fcf0cfcc0c433c00c3c30f0f0f3c
noncomputable def c4070tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03fc0e303fcf2f337c3233c83f2
noncomputable def c4070t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c4070tl c4070tr
noncomputable def c4070S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4070t⟩
theorem c4070tl_closed : every (GhostNGram.checkLocal c4070M c4070S 1) c4070tl.values = true := by
  decide +kernel
theorem c4070tr_closed : every (GhostNGram.checkLocal c4070M c4070S 1) c4070tr.values = true := by
  decide +kernel
theorem c4070t_closed : every (GhostNGram.checkLocal c4070M c4070S 1) c4070t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c4070tl c4070tr (by decide +kernel) c4070tl_closed c4070tr_closed
noncomputable def c4070 : VerifiedNonhalting4 := ⟨c4070M,
  GhostNGram.check_neverHalts c4070M c4070S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4070t_closed)⟩
noncomputable def c4071M : Machine 4 := unpackMachine4 2590623477
noncomputable def c4071tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfcf3f3c3c3cf3f3cf3c3ff000c3c30fcc0c3c
noncomputable def c4071tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0373f10034c0dccc40f1fff0031c0c70f1
noncomputable def c4071tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4092) c4071tll c4071tlr
noncomputable def c4071trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf2f3cbc32fcc80f2f334fcd3c37f0d3337fcd
noncomputable def c4071trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc3cc0ff03cf0ffc3bcce3fcbff2f03bfce
noncomputable def c4071tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c4071trl c4071trr
noncomputable def c4071t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 781) c4071tl c4071tr
noncomputable def c4071S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c4071t⟩
theorem c4071tll_closed : every (GhostNGram.checkLocal c4071M c4071S 1) c4071tll.values = true := by
  decide +kernel
theorem c4071tlr_closed : every (GhostNGram.checkLocal c4071M c4071S 1) c4071tlr.values = true := by
  decide +kernel
theorem c4071tl_closed : every (GhostNGram.checkLocal c4071M c4071S 1) c4071tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4092) c4071tll c4071tlr (by decide +kernel) c4071tll_closed c4071tlr_closed
theorem c4071trl_closed : every (GhostNGram.checkLocal c4071M c4071S 1) c4071trl.values = true := by
  decide +kernel
theorem c4071trr_closed : every (GhostNGram.checkLocal c4071M c4071S 1) c4071trr.values = true := by
  decide +kernel
theorem c4071tr_closed : every (GhostNGram.checkLocal c4071M c4071S 1) c4071tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c4071trl c4071trr (by decide +kernel) c4071trl_closed c4071trr_closed
theorem c4071t_closed : every (GhostNGram.checkLocal c4071M c4071S 1) c4071t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 781) c4071tl c4071tr (by decide +kernel) c4071tl_closed c4071tr_closed
noncomputable def c4071 : VerifiedNonhalting4 := ⟨c4071M,
  GhostNGram.check_neverHalts c4071M c4071S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4071t_closed)⟩
noncomputable def c4072M : Machine 4 := unpackMachine4 2590631477
noncomputable def c4072tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfc0c8f0cdfc337c33100cc4c331003c430fc3ccf3f33cfc0f00030fc0c0f03c0ccf0c031
noncomputable def c4072tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xff03c3c0f3f03c300f3cc3bf30e0303cf00eff3c803f20f3c8f0f2fc3c80cf23f3c8330e
noncomputable def c4072t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12530) c4072tl c4072tr
noncomputable def c4072S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xfcf0c0), c4072t⟩
theorem c4072tl_closed : every (GhostNGram.checkLocal c4072M c4072S 2) c4072tl.values = true := by
  decide +kernel
theorem c4072tr_closed : every (GhostNGram.checkLocal c4072M c4072S 2) c4072tr.values = true := by
  decide +kernel
theorem c4072t_closed : every (GhostNGram.checkLocal c4072M c4072S 2) c4072t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12530) c4072tl c4072tr (by decide +kernel) c4072tl_closed c4072tr_closed
noncomputable def c4072 : VerifiedNonhalting4 := ⟨c4072M,
  GhostNGram.check_neverHalts c4072M c4072S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4072t_closed)⟩
noncomputable def c4073M : Machine 4 := unpackMachine4 2590639477
noncomputable def c4073tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ccdf0c80f1c3c4ccd33f3cfc00c3c30f0f3031
noncomputable def c4073tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc3fc0f0c3cf0fffcbc0ef3c83f23fc8c0f
noncomputable def c4073t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c4073tl c4073tr
noncomputable def c4073S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4073t⟩
theorem c4073tl_closed : every (GhostNGram.checkLocal c4073M c4073S 1) c4073tl.values = true := by
  decide +kernel
theorem c4073tr_closed : every (GhostNGram.checkLocal c4073M c4073S 1) c4073tr.values = true := by
  decide +kernel
theorem c4073t_closed : every (GhostNGram.checkLocal c4073M c4073S 1) c4073t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c4073tl c4073tr (by decide +kernel) c4073tl_closed c4073tr_closed
noncomputable def c4073 : VerifiedNonhalting4 := ⟨c4073M,
  GhostNGram.check_neverHalts c4073M c4073S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4073t_closed)⟩
noncomputable def c4074M : Machine 4 := unpackMachine4 2590663477
noncomputable def c4074tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cfdf0cbc3d03c70f133f7cfcc0c7c3c00c3c3033f3c31
noncomputable def c4074tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c3ff0f303fc0f0c3fc0e3338ff2f3c83f2ffcbcce
noncomputable def c4074t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c4074tl c4074tr
noncomputable def c4074S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4074t⟩
theorem c4074tl_closed : every (GhostNGram.checkLocal c4074M c4074S 1) c4074tl.values = true := by
  decide +kernel
theorem c4074tr_closed : every (GhostNGram.checkLocal c4074M c4074S 1) c4074tr.values = true := by
  decide +kernel
theorem c4074t_closed : every (GhostNGram.checkLocal c4074M c4074S 1) c4074t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c4074tl c4074tr (by decide +kernel) c4074tl_closed c4074tr_closed
noncomputable def c4074 : VerifiedNonhalting4 := ⟨c4074M,
  GhostNGram.check_neverHalts c4074M c4074S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4074t_closed)⟩
noncomputable def c4075M : Machine 4 := unpackMachine4 2590679477
noncomputable def c4075t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c0ff038c0ff3cbc3233c83f233f703103c7c3c00c3c3033f3cfd
noncomputable def c4075S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4075t⟩
theorem c4075t_closed : every (GhostNGram.checkLocal c4075M c4075S 1) c4075t.values = true := by
  decide +kernel
noncomputable def c4075 : VerifiedNonhalting4 := ⟨c4075M,
  GhostNGram.check_neverHalts c4075M c4075S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4075t_closed)⟩
noncomputable def c4076M : Machine 4 := unpackMachine4 2590695477
noncomputable def c4076tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfdf3f40f1fff3031c3c7cfc0ff3c3c00c3c3033f0ffc
noncomputable def c4076tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf0ffc3fc0ff338c0f0c3fff2f0383f233cbcf23fc8cce
noncomputable def c4076t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c4076tl c4076tr
noncomputable def c4076S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4076t⟩
theorem c4076tl_closed : every (GhostNGram.checkLocal c4076M c4076S 1) c4076tl.values = true := by
  decide +kernel
theorem c4076tr_closed : every (GhostNGram.checkLocal c4076M c4076S 1) c4076tr.values = true := by
  decide +kernel
theorem c4076t_closed : every (GhostNGram.checkLocal c4076M c4076S 1) c4076t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c4076tl c4076tr (by decide +kernel) c4076tl_closed c4076tr_closed
noncomputable def c4076 : VerifiedNonhalting4 := ⟨c4076M,
  GhostNGram.check_neverHalts c4076M c4076S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4076t_closed)⟩
noncomputable def c4077M : Machine 4 := unpackMachine4 2590703477
noncomputable def c4077tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fd33f7cfd0fc40f1c3c73f1fff3cfc3ff3c3c00c3c3033f3031
noncomputable def c4077tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3c3ff0f303fcceff3bc0fffc83f23fc8cf2fff7c32f3cbc0e
noncomputable def c4077t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c4077tl c4077tr
noncomputable def c4077S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c4077t⟩
theorem c4077tl_closed : every (GhostNGram.checkLocal c4077M c4077S 1) c4077tl.values = true := by
  decide +kernel
theorem c4077tr_closed : every (GhostNGram.checkLocal c4077M c4077S 1) c4077tr.values = true := by
  decide +kernel
theorem c4077t_closed : every (GhostNGram.checkLocal c4077M c4077S 1) c4077t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c4077tl c4077tr (by decide +kernel) c4077tl_closed c4077tr_closed
noncomputable def c4077 : VerifiedNonhalting4 := ⟨c4077M,
  GhostNGram.check_neverHalts c4077M c4077S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4077t_closed)⟩
noncomputable def c4078M : Machine 4 := unpackMachine4 2590711477
noncomputable def c4078tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x300c7c0310cff0f3fcfcff030fc3c3f0f03c000c3f030fc0f3f0fc
noncomputable def c4078tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf0f2fc3cbf0fdfc0c830f230fc7c3f1303c7c0f100fc4f0fd
noncomputable def c4078tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c4078tll c4078tlr
noncomputable def c4078trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfc33833ce3c03bf00e3c3383ff23ffcbf3f20cfc8f3f203fcbfff2
noncomputable def c4078trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xff0fffc3ff30f03c3c3f0ffc03c330ffcf38300f3c03cf30f
noncomputable def c4078tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62414) c4078trl c4078trr
noncomputable def c4078t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1010) c4078tl c4078tr
noncomputable def c4078S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c4078t⟩
theorem c4078tll_closed : every (GhostNGram.checkLocal c4078M c4078S 2) c4078tll.values = true := by
  decide +kernel
theorem c4078tlr_closed : every (GhostNGram.checkLocal c4078M c4078S 2) c4078tlr.values = true := by
  decide +kernel
theorem c4078tl_closed : every (GhostNGram.checkLocal c4078M c4078S 2) c4078tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c4078tll c4078tlr (by decide +kernel) c4078tll_closed c4078tlr_closed
theorem c4078trl_closed : every (GhostNGram.checkLocal c4078M c4078S 2) c4078trl.values = true := by
  decide +kernel
theorem c4078trr_closed : every (GhostNGram.checkLocal c4078M c4078S 2) c4078trr.values = true := by
  decide +kernel
theorem c4078tr_closed : every (GhostNGram.checkLocal c4078M c4078S 2) c4078tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62414) c4078trl c4078trr (by decide +kernel) c4078trl_closed c4078trr_closed
theorem c4078t_closed : every (GhostNGram.checkLocal c4078M c4078S 2) c4078t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1010) c4078tl c4078tr (by decide +kernel) c4078tl_closed c4078tr_closed
noncomputable def c4078 : VerifiedNonhalting4 := ⟨c4078M,
  GhostNGram.check_neverHalts c4078M c4078S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4078t_closed)⟩
noncomputable def c4079M : Machine 4 := unpackMachine4 3870599477
noncomputable def c4079tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x32c3c40cdc337cfc00c0c3033f00f1
noncomputable def c4079tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03c00f303fff20fcb3f23fcbc0e
noncomputable def c4079t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c4079tl c4079tr
noncomputable def c4079S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4079t⟩
theorem c4079tl_closed : every (GhostNGram.checkLocal c4079M c4079S 1) c4079tl.values = true := by
  decide +kernel
theorem c4079tr_closed : every (GhostNGram.checkLocal c4079M c4079S 1) c4079tr.values = true := by
  decide +kernel
theorem c4079t_closed : every (GhostNGram.checkLocal c4079M c4079S 1) c4079t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c4079tl c4079tr (by decide +kernel) c4079tl_closed c4079tr_closed
noncomputable def c4079 : VerifiedNonhalting4 := ⟨c4079M,
  GhostNGram.check_neverHalts c4079M c4079S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4079t_closed)⟩
noncomputable def c4080M : Machine 4 := unpackMachine4 3870615477
noncomputable def c4080tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf1033c430fcccfc33ff00f3f03f30cc3c00330000c330300ccc33cf0
noncomputable def c4080tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc03c3c0f3c038f30e3fc38c33233cc8cfcd03334c3cd300c803f2
noncomputable def c4080t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49357) c4080tl c4080tr
noncomputable def c4080S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0x3300), c4080t⟩
theorem c4080tl_closed : every (GhostNGram.checkLocal c4080M c4080S 2) c4080tl.values = true := by
  decide +kernel
theorem c4080tr_closed : every (GhostNGram.checkLocal c4080M c4080S 2) c4080tr.values = true := by
  decide +kernel
theorem c4080t_closed : every (GhostNGram.checkLocal c4080M c4080S 2) c4080t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49357) c4080tl c4080tr (by decide +kernel) c4080tl_closed c4080tr_closed
noncomputable def c4080 : VerifiedNonhalting4 := ⟨c4080M,
  GhostNGram.check_neverHalts c4080M c4080S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4080t_closed)⟩
noncomputable def c4081M : Machine 4 := unpackMachine4 3870663477
noncomputable def c4081tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0c8cfdf3f40fd30f7c3dc3f40f1f3f3c3130f003030c3c3033f30f1
noncomputable def c4081tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f0fcc3cf0ff03fcce303c30ff038ff2ffc83f203cb0f2cfc8cce
noncomputable def c4081t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c4081tl c4081tr
noncomputable def c4081S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4081t⟩
theorem c4081tl_closed : every (GhostNGram.checkLocal c4081M c4081S 1) c4081tl.values = true := by
  decide +kernel
theorem c4081tr_closed : every (GhostNGram.checkLocal c4081M c4081S 1) c4081tr.values = true := by
  decide +kernel
theorem c4081t_closed : every (GhostNGram.checkLocal c4081M c4081S 1) c4081t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c4081tl c4081tr (by decide +kernel) c4081tl_closed c4081tr_closed
noncomputable def c4081 : VerifiedNonhalting4 := ⟨c4081M,
  GhostNGram.check_neverHalts c4081M c4081S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4081t_closed)⟩
noncomputable def c4082M : Machine 4 := unpackMachine4 3870679477
noncomputable def c4082t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf03fc0e303cff20fcb3f2ffcb0fdc3c40fdf3f003030c0cfc03c7032
noncomputable def c4082S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4082t⟩
theorem c4082t_closed : every (GhostNGram.checkLocal c4082M c4082S 1) c4082t.values = true := by
  decide +kernel
noncomputable def c4082 : VerifiedNonhalting4 := ⟨c4082M,
  GhostNGram.check_neverHalts c4082M c4082S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4082t_closed)⟩
noncomputable def c4083M : Machine 4 := unpackMachine4 3870695477
noncomputable def c4083tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3303c03fc03ff0cffc033f0000c33030fc0c333f0
noncomputable def c4083tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf0fd003c40ff1303f43ffccc3f033fcccff33ffc
noncomputable def c4083tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12540) c4083tll c4083tlr
noncomputable def c4083trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf00e30fc80ff233fc8c0f233ff4c0323c0c803f2
noncomputable def c4083trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcfc3f330f0fc3f300f3cf38ffce0c03c330f
noncomputable def c4083tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61646) c4083trl c4083trr
noncomputable def c4083t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4093) c4083tl c4083tr
noncomputable def c4083S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 5 3 2 0xfcc3300), c4083t⟩
theorem c4083tll_closed : every (GhostNGram.checkLocal c4083M c4083S 2) c4083tll.values = true := by
  decide +kernel
theorem c4083tlr_closed : every (GhostNGram.checkLocal c4083M c4083S 2) c4083tlr.values = true := by
  decide +kernel
theorem c4083tl_closed : every (GhostNGram.checkLocal c4083M c4083S 2) c4083tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12540) c4083tll c4083tlr (by decide +kernel) c4083tll_closed c4083tlr_closed
theorem c4083trl_closed : every (GhostNGram.checkLocal c4083M c4083S 2) c4083trl.values = true := by
  decide +kernel
theorem c4083trr_closed : every (GhostNGram.checkLocal c4083M c4083S 2) c4083trr.values = true := by
  decide +kernel
theorem c4083tr_closed : every (GhostNGram.checkLocal c4083M c4083S 2) c4083tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61646) c4083trl c4083trr (by decide +kernel) c4083trl_closed c4083trr_closed
theorem c4083t_closed : every (GhostNGram.checkLocal c4083M c4083S 2) c4083t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4093) c4083tl c4083tr (by decide +kernel) c4083tl_closed c4083tr_closed
noncomputable def c4083 : VerifiedNonhalting4 := ⟨c4083M,
  GhostNGram.check_neverHalts c4083M c4083S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4083t_closed)⟩
noncomputable def c4084M : Machine 4 := unpackMachine4 3870711477
noncomputable def c4084t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf03fc0e303cff20fcb3f2ffcb0fdc3c40fdf3f003030c0cfc03c7032
noncomputable def c4084S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4084t⟩
theorem c4084t_closed : every (GhostNGram.checkLocal c4084M c4084S 1) c4084t.values = true := by
  decide +kernel
noncomputable def c4084 : VerifiedNonhalting4 := ⟨c4084M,
  GhostNGram.check_neverHalts c4084M c4084S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4084t_closed)⟩
noncomputable def c4085M : Machine 4 := unpackMachine4 5214567477
noncomputable def c4085t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc0ff03fc0e3fcbff2c00f0f10fcbcfc00c0cfc03c73f2
noncomputable def c4085S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4085t⟩
theorem c4085t_closed : every (GhostNGram.checkLocal c4085M c4085S 1) c4085t.values = true := by
  decide +kernel
noncomputable def c4085 : VerifiedNonhalting4 := ⟨c4085M,
  GhostNGram.check_neverHalts c4085M c4085S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4085t_closed)⟩
noncomputable def c4086M : Machine 4 := unpackMachine4 5406567477
noncomputable def c4086t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x303fc0f000fff2f03b003cfcb0f10fcbcfc00c0cfc03c4ff2
noncomputable def c4086S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4086t⟩
theorem c4086t_closed : every (GhostNGram.checkLocal c4086M c4086S 1) c4086t.values = true := by
  decide +kernel
noncomputable def c4086 : VerifiedNonhalting4 := ⟨c4086M,
  GhostNGram.check_neverHalts c4086M c4086S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4086t_closed)⟩
noncomputable def c4087M : Machine 4 := unpackMachine4 5726567477
noncomputable def c4087t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303f003300c00f0fcbc0e00c0cfc03c4003
noncomputable def c4087S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c4087t⟩
theorem c4087t_closed : every (GhostNGram.checkLocal c4087M c4087S 1) c4087t.values = true := by
  decide +kernel
noncomputable def c4087 : VerifiedNonhalting4 := ⟨c4087M,
  GhostNGram.check_neverHalts c4087M c4087S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4087t_closed)⟩
noncomputable def c4088M : Machine 4 := unpackMachine4 6046567477
noncomputable def c4088t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c0ff0ccc0fc0cfff2f038c33cfcb0f10fcbcfc00c0cfc03c4ff2
noncomputable def c4088S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4088t⟩
theorem c4088t_closed : every (GhostNGram.checkLocal c4088M c4088S 1) c4088t.values = true := by
  decide +kernel
noncomputable def c4088 : VerifiedNonhalting4 := ⟨c4088M,
  GhostNGram.check_neverHalts c4088M c4088S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4088t_closed)⟩
noncomputable def c4089M : Machine 4 := unpackMachine4 6238567477
noncomputable def c4089tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f0e3fc43f2f0380f100c0cfc3ff0cf1
noncomputable def c4089tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf0fc3cf3f3303c3330f3bfcec0cf333
noncomputable def c4089t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15566) c4089tl c4089tr
noncomputable def c4089S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4089t⟩
theorem c4089tl_closed : every (GhostNGram.checkLocal c4089M c4089S 1) c4089tl.values = true := by
  decide +kernel
theorem c4089tr_closed : every (GhostNGram.checkLocal c4089M c4089S 1) c4089tr.values = true := by
  decide +kernel
theorem c4089t_closed : every (GhostNGram.checkLocal c4089M c4089S 1) c4089t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15566) c4089tl c4089tr (by decide +kernel) c4089tl_closed c4089tr_closed
noncomputable def c4089 : VerifiedNonhalting4 := ⟨c4089M,
  GhostNGram.check_neverHalts c4089M c4089S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4089t_closed)⟩
noncomputable def c4090M : Machine 4 := unpackMachine4 6366567477
noncomputable def c4090tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0cfcceff3803303c43f200c0cfc3ff3c0e
noncomputable def c4090tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3cc0f3c3c0cfcfccff3c3cccf30fcc00f
noncomputable def c4090t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 243) c4090tl c4090tr
noncomputable def c4090S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4090t⟩
theorem c4090tl_closed : every (GhostNGram.checkLocal c4090M c4090S 1) c4090tl.values = true := by
  decide +kernel
theorem c4090tr_closed : every (GhostNGram.checkLocal c4090M c4090S 1) c4090tr.values = true := by
  decide +kernel
theorem c4090t_closed : every (GhostNGram.checkLocal c4090M c4090S 1) c4090t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 243) c4090tl c4090tr (by decide +kernel) c4090tl_closed c4090tr_closed
noncomputable def c4090 : VerifiedNonhalting4 := ⟨c4090M,
  GhostNGram.check_neverHalts c4090M c4090S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4090t_closed)⟩
noncomputable def c4091M : Machine 4 := unpackMachine4 7710575477
noncomputable def c4091tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3c4cfcf3f00f1c0f0c3c00c3c3000f3c3c
noncomputable def c4091tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf03fff2f038c0f0fcb3f2f334c32f0c8ff2
noncomputable def c4091t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c4091tl c4091tr
noncomputable def c4091S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4091t⟩
theorem c4091tl_closed : every (GhostNGram.checkLocal c4091M c4091S 1) c4091tl.values = true := by
  decide +kernel
theorem c4091tr_closed : every (GhostNGram.checkLocal c4091M c4091S 1) c4091tr.values = true := by
  decide +kernel
theorem c4091t_closed : every (GhostNGram.checkLocal c4091M c4091S 1) c4091t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c4091tl c4091tr (by decide +kernel) c4091tl_closed c4091tr_closed
noncomputable def c4091 : VerifiedNonhalting4 := ⟨c4091M,
  GhostNGram.check_neverHalts c4091M c4091S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4091t_closed)⟩
noncomputable def c4092M : Machine 4 := unpackMachine4 7710583477
noncomputable def c4092tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3c700df3f003103c4c3cf0f003c00c3c30c0f0cfc
noncomputable def c4092tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x303fc0f3fcbff2f03b0f20fcbc32f334c3203cb3f2
noncomputable def c4092t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c4092tl c4092tr
noncomputable def c4092S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4092t⟩
theorem c4092tl_closed : every (GhostNGram.checkLocal c4092M c4092S 1) c4092tl.values = true := by
  decide +kernel
theorem c4092tr_closed : every (GhostNGram.checkLocal c4092M c4092S 1) c4092tr.values = true := by
  decide +kernel
theorem c4092t_closed : every (GhostNGram.checkLocal c4092M c4092S 1) c4092t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c4092tl c4092tr (by decide +kernel) c4092tl_closed c4092tr_closed
noncomputable def c4092 : VerifiedNonhalting4 := ⟨c4092M,
  GhostNGram.check_neverHalts c4092M c4092S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4092t_closed)⟩
noncomputable def c4093M : Machine 4 := unpackMachine4 7710599477
noncomputable def c4093t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc03cc0ff038c320fc800f0334cfc03c7c3000c0c3000f0ccd
noncomputable def c4093S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c4093t⟩
theorem c4093t_closed : every (GhostNGram.checkLocal c4093M c4093S 1) c4093t.values = true := by
  decide +kernel
noncomputable def c4093 : VerifiedNonhalting4 := ⟨c4093M,
  GhostNGram.check_neverHalts c4093M c4093S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4093t_closed)⟩
noncomputable def c4094M : Machine 4 := unpackMachine4 7710615477
noncomputable def c4094tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c4f3cfcf0cfc30f3c3c00c3c3000f033c
noncomputable def c4094tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0f0fcbc0e303ccf2f334c32f0cbcf2
noncomputable def c4094t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c4094tl c4094tr
noncomputable def c4094S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4094t⟩
theorem c4094tl_closed : every (GhostNGram.checkLocal c4094M c4094S 1) c4094tl.values = true := by
  decide +kernel
theorem c4094tr_closed : every (GhostNGram.checkLocal c4094M c4094S 1) c4094tr.values = true := by
  decide +kernel
theorem c4094t_closed : every (GhostNGram.checkLocal c4094M c4094S 1) c4094t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c4094tl c4094tr (by decide +kernel) c4094tl_closed c4094tr_closed
noncomputable def c4094 : VerifiedNonhalting4 := ⟨c4094M,
  GhostNGram.check_neverHalts c4094M c4094S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4094t_closed)⟩
noncomputable def c4095M : Machine 4 := unpackMachine4 7710623477
noncomputable def c4095tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcf0c3cf0f0f3cf3c3ff000c3c30fcc003c
noncomputable def c4095tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c34c0df03430d00c40f1f3f0ffcfff000d
noncomputable def c4095tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3324) c4095tll c4095tlr
noncomputable def c4095trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3c8f32fcc80f2ff34c323337ccd3f37c32
noncomputable def c4095trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f0f303fc0f3c3fcceffcbc0efc3bfce
noncomputable def c4095tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c4095trl c4095trr
noncomputable def c4095t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16141) c4095tl c4095tr
noncomputable def c4095S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c4095t⟩
theorem c4095tll_closed : every (GhostNGram.checkLocal c4095M c4095S 1) c4095tll.values = true := by
  decide +kernel
theorem c4095tlr_closed : every (GhostNGram.checkLocal c4095M c4095S 1) c4095tlr.values = true := by
  decide +kernel
theorem c4095tl_closed : every (GhostNGram.checkLocal c4095M c4095S 1) c4095tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3324) c4095tll c4095tlr (by decide +kernel) c4095tll_closed c4095tlr_closed
theorem c4095trl_closed : every (GhostNGram.checkLocal c4095M c4095S 1) c4095trl.values = true := by
  decide +kernel
theorem c4095trr_closed : every (GhostNGram.checkLocal c4095M c4095S 1) c4095trr.values = true := by
  decide +kernel
theorem c4095tr_closed : every (GhostNGram.checkLocal c4095M c4095S 1) c4095tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c4095trl c4095trr (by decide +kernel) c4095trl_closed c4095trr_closed
theorem c4095t_closed : every (GhostNGram.checkLocal c4095M c4095S 1) c4095t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16141) c4095tl c4095tr (by decide +kernel) c4095tl_closed c4095tr_closed
noncomputable def c4095 : VerifiedNonhalting4 := ⟨c4095M,
  GhostNGram.check_neverHalts c4095M c4095S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4095t_closed)⟩
noncomputable def c4096M : Machine 4 := unpackMachine4 7710639477
noncomputable def c4096tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3334cfc3ff00f1f3c3ff000c3c30fcc003c
noncomputable def c4096tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c3ffce303c30ff03bf0e30c8f320fcbcce
noncomputable def c4096t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c4096tl c4096tr
noncomputable def c4096S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4096t⟩
theorem c4096tl_closed : every (GhostNGram.checkLocal c4096M c4096S 1) c4096tl.values = true := by
  decide +kernel
theorem c4096tr_closed : every (GhostNGram.checkLocal c4096M c4096S 1) c4096tr.values = true := by
  decide +kernel
theorem c4096t_closed : every (GhostNGram.checkLocal c4096M c4096S 1) c4096t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c4096tl c4096tr (by decide +kernel) c4096tl_closed c4096tr_closed
noncomputable def c4096 : VerifiedNonhalting4 := ⟨c4096M,
  GhostNGram.check_neverHalts c4096M c4096S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4096t_closed)⟩
noncomputable def c4097M : Machine 4 := unpackMachine4 7710655477
noncomputable def c4097t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c0ff038c0ff0cbcfd30c83f203c7c3c33f003c00c3c3030f0cfd
noncomputable def c4097S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4097t⟩
theorem c4097t_closed : every (GhostNGram.checkLocal c4097M c4097S 1) c4097t.values = true := by
  decide +kernel
noncomputable def c4097 : VerifiedNonhalting4 := ⟨c4097M,
  GhostNGram.check_neverHalts c4097M c4097S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4097t_closed)⟩
noncomputable def c4098M : Machine 4 := unpackMachine4 7710663477
noncomputable def c4098tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfc00f0c3cf0f3cf000c3c30fcc3ff0
noncomputable def c4098tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33f7c3dfcf7cf1f0c7f3103c7ff1
noncomputable def c4098tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4092) c4098tll c4098tlr
noncomputable def c4098trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f0efcc83f2f03bc323ff7ffd30c8f32
noncomputable def c4098trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc3c30f3c3cc0ff338fceff3bc0f
noncomputable def c4098tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3278) c4098trl c4098trr
noncomputable def c4098t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c4098tl c4098tr
noncomputable def c4098S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c4098t⟩
theorem c4098tll_closed : every (GhostNGram.checkLocal c4098M c4098S 1) c4098tll.values = true := by
  decide +kernel
theorem c4098tlr_closed : every (GhostNGram.checkLocal c4098M c4098S 1) c4098tlr.values = true := by
  decide +kernel
theorem c4098tl_closed : every (GhostNGram.checkLocal c4098M c4098S 1) c4098tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4092) c4098tll c4098tlr (by decide +kernel) c4098tll_closed c4098tlr_closed
theorem c4098trl_closed : every (GhostNGram.checkLocal c4098M c4098S 1) c4098trl.values = true := by
  decide +kernel
theorem c4098trr_closed : every (GhostNGram.checkLocal c4098M c4098S 1) c4098trr.values = true := by
  decide +kernel
theorem c4098tr_closed : every (GhostNGram.checkLocal c4098M c4098S 1) c4098tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3278) c4098trl c4098trr (by decide +kernel) c4098trl_closed c4098trr_closed
theorem c4098t_closed : every (GhostNGram.checkLocal c4098M c4098S 1) c4098t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c4098tl c4098tr (by decide +kernel) c4098tl_closed c4098tr_closed
noncomputable def c4098 : VerifiedNonhalting4 := ⟨c4098M,
  GhostNGram.check_neverHalts c4098M c4098S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4098t_closed)⟩
noncomputable def c4099M : Machine 4 := unpackMachine4 7710671477
noncomputable def c4099t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303cc320fcbc0e33f00f100c3c3000f0cfd
noncomputable def c4099S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c4099t⟩
theorem c4099t_closed : every (GhostNGram.checkLocal c4099M c4099S 1) c4099t.values = true := by
  decide +kernel
noncomputable def c4099 : VerifiedNonhalting4 := ⟨c4099M,
  GhostNGram.check_neverHalts c4099M c4099S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4099t_closed)⟩
noncomputable def c4100M : Machine 4 := unpackMachine4 7710679477
noncomputable def c4100t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c0ff038c0ff0cbcfd30c83f203c7c3c33f003c00c3c3030f0cfd
noncomputable def c4100S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4100t⟩
theorem c4100t_closed : every (GhostNGram.checkLocal c4100M c4100S 1) c4100t.values = true := by
  decide +kernel
noncomputable def c4100 : VerifiedNonhalting4 := ⟨c4100M,
  GhostNGram.check_neverHalts c4100M c4100S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4100t_closed)⟩
noncomputable def c4101M : Machine 4 := unpackMachine4 7710695477
noncomputable def c4101tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33f4ffd0ff0ffc03c7ff000f3f3000c3c30f3c0cfc
noncomputable def c4101tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30f3c3cfceff38c0ffc38cce3cc83f2f03bcce
noncomputable def c4101t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c4101tl c4101tr
noncomputable def c4101S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4101t⟩
theorem c4101tl_closed : every (GhostNGram.checkLocal c4101M c4101S 1) c4101tl.values = true := by
  decide +kernel
theorem c4101tr_closed : every (GhostNGram.checkLocal c4101M c4101S 1) c4101tr.values = true := by
  decide +kernel
theorem c4101t_closed : every (GhostNGram.checkLocal c4101M c4101S 1) c4101t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c4101tl c4101tr (by decide +kernel) c4101tl_closed c4101tr_closed
noncomputable def c4101 : VerifiedNonhalting4 := ⟨c4101M,
  GhostNGram.check_neverHalts c4101M c4101S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4101t_closed)⟩
noncomputable def c4102M : Machine 4 := unpackMachine4 7710703477
noncomputable def c4102tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f133f4cfc3ff00f1f3c3ff000c3c30fcc003c
noncomputable def c4102tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c3fcceff38c0f0fcbc0e3ff4c323ccbf0e
noncomputable def c4102t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c4102tl c4102tr
noncomputable def c4102S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4102t⟩
theorem c4102tl_closed : every (GhostNGram.checkLocal c4102M c4102S 1) c4102tl.values = true := by
  decide +kernel
theorem c4102tr_closed : every (GhostNGram.checkLocal c4102M c4102S 1) c4102tr.values = true := by
  decide +kernel
theorem c4102t_closed : every (GhostNGram.checkLocal c4102M c4102S 1) c4102t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c4102tl c4102tr (by decide +kernel) c4102tl_closed c4102tr_closed
noncomputable def c4102 : VerifiedNonhalting4 := ⟨c4102M,
  GhostNGram.check_neverHalts c4102M c4102S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4102t_closed)⟩
noncomputable def c4103M : Machine 4 := unpackMachine4 7710719477
noncomputable def c4103tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf133f403c33f0ffcfcc3cf000c3c300cc3ff0
noncomputable def c4103tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3ffce303cf0ff03bf0e30c8f320fcbcce
noncomputable def c4103t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c4103tl c4103tr
noncomputable def c4103S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4103t⟩
theorem c4103tl_closed : every (GhostNGram.checkLocal c4103M c4103S 1) c4103tl.values = true := by
  decide +kernel
theorem c4103tr_closed : every (GhostNGram.checkLocal c4103M c4103S 1) c4103tr.values = true := by
  decide +kernel
theorem c4103t_closed : every (GhostNGram.checkLocal c4103M c4103S 1) c4103t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c4103tl c4103tr (by decide +kernel) c4103tl_closed c4103tr_closed
noncomputable def c4103 : VerifiedNonhalting4 := ⟨c4103M,
  GhostNGram.check_neverHalts c4103M c4103S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4103t_closed)⟩
noncomputable def c4104M : Machine 4 := unpackMachine4 8990575477
noncomputable def c4104t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc0f0fcbc0e03c403033f000d
noncomputable def c4104S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c4104t⟩
theorem c4104t_closed : every (GhostNGram.checkLocal c4104M c4104S 1) c4104t.values = true := by
  decide +kernel
noncomputable def c4104 : VerifiedNonhalting4 := ⟨c4104M,
  GhostNGram.check_neverHalts c4104M c4104S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4104t_closed)⟩
noncomputable def c4105M : Machine 4 := unpackMachine4 8990583477
noncomputable def c4105tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3037c0d00340f1c3c700d00c4cfcf3f0c3c00c3c30f0f3031
noncomputable def c4105tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc0ff03fff2cfc8ff2f038cf2f3c80f2f337c32c3c83f2
noncomputable def c4105t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c4105tl c4105tr
noncomputable def c4105S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4105t⟩
theorem c4105tl_closed : every (GhostNGram.checkLocal c4105M c4105S 1) c4105tl.values = true := by
  decide +kernel
theorem c4105tr_closed : every (GhostNGram.checkLocal c4105M c4105S 1) c4105tr.values = true := by
  decide +kernel
theorem c4105t_closed : every (GhostNGram.checkLocal c4105M c4105S 1) c4105t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c4105tl c4105tr (by decide +kernel) c4105tl_closed c4105tr_closed
noncomputable def c4105 : VerifiedNonhalting4 := ⟨c4105M,
  GhostNGram.check_neverHalts c4105M c4105S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4105t_closed)⟩
noncomputable def c4106M : Machine 4 := unpackMachine4 8990615477
noncomputable def c4106t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc0f0fcbc0e03c403033f000d
noncomputable def c4106S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c4106t⟩
theorem c4106t_closed : every (GhostNGram.checkLocal c4106M c4106S 1) c4106t.values = true := by
  decide +kernel
noncomputable def c4106 : VerifiedNonhalting4 := ⟨c4106M,
  GhostNGram.check_neverHalts c4106M c4106S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4106t_closed)⟩
noncomputable def c4107M : Machine 4 := unpackMachine4 8990623477
noncomputable def c4107tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3c30f3c3c3cf3cf000c3c30fcc3ff0
noncomputable def c4107tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30d0034c0df034031f3f0ffcfff00f1
noncomputable def c4107tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3324) c4107tll c4107tlr
noncomputable def c4107trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf2f0cbf3203c8fcdfc34ccdf337fcd
noncomputable def c4107trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f0f303fc0f3c3fcceffcbc0efc3bfce
noncomputable def c4107tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c4107trl c4107trr
noncomputable def c4107t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3853) c4107tl c4107tr
noncomputable def c4107S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c4107t⟩
theorem c4107tll_closed : every (GhostNGram.checkLocal c4107M c4107S 1) c4107tll.values = true := by
  decide +kernel
theorem c4107tlr_closed : every (GhostNGram.checkLocal c4107M c4107S 1) c4107tlr.values = true := by
  decide +kernel
theorem c4107tl_closed : every (GhostNGram.checkLocal c4107M c4107S 1) c4107tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3324) c4107tll c4107tlr (by decide +kernel) c4107tll_closed c4107tlr_closed
theorem c4107trl_closed : every (GhostNGram.checkLocal c4107M c4107S 1) c4107trl.values = true := by
  decide +kernel
theorem c4107trr_closed : every (GhostNGram.checkLocal c4107M c4107S 1) c4107trr.values = true := by
  decide +kernel
theorem c4107tr_closed : every (GhostNGram.checkLocal c4107M c4107S 1) c4107tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c4107trl c4107trr (by decide +kernel) c4107trl_closed c4107trr_closed
theorem c4107t_closed : every (GhostNGram.checkLocal c4107M c4107S 1) c4107t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3853) c4107tl c4107tr (by decide +kernel) c4107tl_closed c4107tr_closed
noncomputable def c4107 : VerifiedNonhalting4 := ⟨c4107M,
  GhostNGram.check_neverHalts c4107M c4107S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4107t_closed)⟩
noncomputable def c4108M : Machine 4 := unpackMachine4 8990631477
noncomputable def c4108tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x334ffc03c400d33c0ff000c0c303cc0cfc
noncomputable def c4108tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf0ff33bfce303fc0e00c83320fcbf0e
noncomputable def c4108t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c4108tl c4108tr
noncomputable def c4108S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4108t⟩
theorem c4108tl_closed : every (GhostNGram.checkLocal c4108M c4108S 1) c4108tl.values = true := by
  decide +kernel
theorem c4108tr_closed : every (GhostNGram.checkLocal c4108M c4108S 1) c4108tr.values = true := by
  decide +kernel
theorem c4108t_closed : every (GhostNGram.checkLocal c4108M c4108S 1) c4108t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c4108tl c4108tr (by decide +kernel) c4108tl_closed c4108tr_closed
noncomputable def c4108 : VerifiedNonhalting4 := ⟨c4108M,
  GhostNGram.check_neverHalts c4108M c4108S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4108t_closed)⟩
noncomputable def c4109M : Machine 4 := unpackMachine4 8990655477
noncomputable def c4109tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3d33f00f100f4c3c00c0c30f0c3c3c
noncomputable def c4109tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03fc0e303fc3203f4cfdf3f43f2
noncomputable def c4109t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c4109tl c4109tr
noncomputable def c4109S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4109t⟩
theorem c4109tl_closed : every (GhostNGram.checkLocal c4109M c4109S 1) c4109tl.values = true := by
  decide +kernel
theorem c4109tr_closed : every (GhostNGram.checkLocal c4109M c4109S 1) c4109tr.values = true := by
  decide +kernel
theorem c4109t_closed : every (GhostNGram.checkLocal c4109M c4109S 1) c4109t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c4109tl c4109tr (by decide +kernel) c4109tl_closed c4109tr_closed
noncomputable def c4109 : VerifiedNonhalting4 := ⟨c4109M,
  GhostNGram.check_neverHalts c4109M c4109S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4109t_closed)⟩
noncomputable def c4110M : Machine 4 := unpackMachine4 8990671477
noncomputable def c4110t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303cc320fcbc0e03c403d00c3c3033f0cfd
noncomputable def c4110S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c4110t⟩
theorem c4110t_closed : every (GhostNGram.checkLocal c4110M c4110S 1) c4110t.values = true := by
  decide +kernel
noncomputable def c4110 : VerifiedNonhalting4 := ⟨c4110M,
  GhostNGram.check_neverHalts c4110M c4110S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4110t_closed)⟩
noncomputable def c4111M : Machine 4 := unpackMachine4 8990695477
noncomputable def c4111t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x303cf0ff33bc0efc3bfce00f40f10fc4cfc00c00f03ff03f2
noncomputable def c4111S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4111t⟩
theorem c4111t_closed : every (GhostNGram.checkLocal c4111M c4111S 1) c4111t.values = true := by
  decide +kernel
noncomputable def c4111 : VerifiedNonhalting4 := ⟨c4111M,
  GhostNGram.check_neverHalts c4111M c4111S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4111t_closed)⟩
noncomputable def c4112M : Machine 4 := unpackMachine4 8990703477
noncomputable def c4112t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc0f0fcbc0e03c403033f003d
noncomputable def c4112S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c4112t⟩
theorem c4112t_closed : every (GhostNGram.checkLocal c4112M c4112S 1) c4112t.values = true := by
  decide +kernel
noncomputable def c4112 : VerifiedNonhalting4 := ⟨c4112M,
  GhostNGram.check_neverHalts c4112M c4112S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4112t_closed)⟩
noncomputable def c4113M : Machine 4 := unpackMachine4 8990711477
noncomputable def c4113tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf4f0fd030c430fc0f3f000f10c0f3f3f0fffc3fc30000c3f030ffcc03c3c
noncomputable def c4113tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf03c0f0f0ff38ff0e0cf38300f3c03800f200fc8fc323fff4f0323fcc8fc0e
noncomputable def c4113t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64765) c4113tl c4113tr
noncomputable def c4113S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 3 3 2 0xf0c0), c4113t⟩
theorem c4113tl_closed : every (GhostNGram.checkLocal c4113M c4113S 2) c4113tl.values = true := by
  decide +kernel
theorem c4113tr_closed : every (GhostNGram.checkLocal c4113M c4113S 2) c4113tr.values = true := by
  decide +kernel
theorem c4113t_closed : every (GhostNGram.checkLocal c4113M c4113S 2) c4113t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64765) c4113tl c4113tr (by decide +kernel) c4113tl_closed c4113tr_closed
noncomputable def c4113 : VerifiedNonhalting4 := ⟨c4113M,
  GhostNGram.check_neverHalts c4113M c4113S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4113t_closed)⟩
noncomputable def c4114M : Machine 4 := unpackMachine4 10334567477
noncomputable def c4114t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303fc0e000c3f200c0cfc03c400e
noncomputable def c4114S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c4114t⟩
theorem c4114t_closed : every (GhostNGram.checkLocal c4114M c4114S 1) c4114t.values = true := by
  decide +kernel
noncomputable def c4114 : VerifiedNonhalting4 := ⟨c4114M,
  GhostNGram.check_neverHalts c4114M c4114S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4114t_closed)⟩
noncomputable def c4115M : Machine 4 := unpackMachine4 10526567477
noncomputable def c4115t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303fc0e000c3f200c0cfc03c400e
noncomputable def c4115S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c4115t⟩
theorem c4115t_closed : every (GhostNGram.checkLocal c4115M c4115S 1) c4115t.values = true := by
  decide +kernel
noncomputable def c4115 : VerifiedNonhalting4 := ⟨c4115M,
  GhostNGram.check_neverHalts c4115M c4115S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4115t_closed)⟩
noncomputable def c4116M : Machine 4 := unpackMachine4 10654567477
noncomputable def c4116t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303fc0e000c3f200c0cfc03c400e
noncomputable def c4116S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c4116t⟩
theorem c4116t_closed : every (GhostNGram.checkLocal c4116M c4116S 1) c4116t.values = true := by
  decide +kernel
noncomputable def c4116 : VerifiedNonhalting4 := ⟨c4116M,
  GhostNGram.check_neverHalts c4116M c4116S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4116t_closed)⟩
noncomputable def c4117M : Machine 4 := unpackMachine4 10846567477
noncomputable def c4117t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303fc0e000c3f200c0cfc03c400e
noncomputable def c4117S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c4117t⟩
theorem c4117t_closed : every (GhostNGram.checkLocal c4117M c4117S 1) c4117t.values = true := by
  decide +kernel
noncomputable def c4117 : VerifiedNonhalting4 := ⟨c4117M,
  GhostNGram.check_neverHalts c4117M c4117S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4117t_closed)⟩
noncomputable def c4118M : Machine 4 := unpackMachine4 11038567477
noncomputable def c4118tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x38cf13fc43f230c4f3100c0cfc3ff00f1
noncomputable def c4118tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf0f00cc333303c3cefc380cef33bfce
noncomputable def c4118t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15374) c4118tl c4118tr
noncomputable def c4118S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4118t⟩
theorem c4118tl_closed : every (GhostNGram.checkLocal c4118M c4118S 1) c4118tl.values = true := by
  decide +kernel
theorem c4118tr_closed : every (GhostNGram.checkLocal c4118M c4118S 1) c4118tr.values = true := by
  decide +kernel
theorem c4118t_closed : every (GhostNGram.checkLocal c4118M c4118S 1) c4118t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15374) c4118tl c4118tr (by decide +kernel) c4118tl_closed c4118tr_closed
noncomputable def c4118 : VerifiedNonhalting4 := ⟨c4118M,
  GhostNGram.check_neverHalts c4118M c4118S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4118t_closed)⟩
noncomputable def c4119M : Machine 4 := unpackMachine4 11166567477
noncomputable def c4119t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f0330c03c00330c0ccf03300fc8000e000c030fc003c4f00e
noncomputable def c4119S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0xfcf0c0), c4119t⟩
theorem c4119t_closed : every (GhostNGram.checkLocal c4119M c4119S 2) c4119t.values = true := by
  decide +kernel
noncomputable def c4119 : VerifiedNonhalting4 := ⟨c4119M,
  GhostNGram.check_neverHalts c4119M c4119S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4119t_closed)⟩
noncomputable def c4120M : Machine 4 := unpackMachine4 11294567477
noncomputable def c4120t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf0f00ccc0ff33bc0efc3bfce0fc80f10fc4cfc00c00f03ff000e
noncomputable def c4120S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4120t⟩
theorem c4120t_closed : every (GhostNGram.checkLocal c4120M c4120S 1) c4120t.values = true := by
  decide +kernel
noncomputable def c4120 : VerifiedNonhalting4 := ⟨c4120M,
  GhostNGram.check_neverHalts c4120M c4120S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4120t_closed)⟩
noncomputable def c4121M : Machine 4 := unpackMachine4 11358567477
noncomputable def c4121t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303fc0e00cc3f200c0cfc03c400e
noncomputable def c4121S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c4121t⟩
theorem c4121t_closed : every (GhostNGram.checkLocal c4121M c4121S 1) c4121t.values = true := by
  decide +kernel
noncomputable def c4121 : VerifiedNonhalting4 := ⟨c4121M,
  GhostNGram.check_neverHalts c4121M c4121S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4121t_closed)⟩
noncomputable def c4122M : Machine 4 := unpackMachine4 11486567477
noncomputable def c4122t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf0f0fccc0f00cfcceff380f3f0383f20038ffc00c0cfc03c7f0e
noncomputable def c4122S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4122t⟩
theorem c4122t_closed : every (GhostNGram.checkLocal c4122M c4122S 1) c4122t.values = true := by
  decide +kernel
noncomputable def c4122 : VerifiedNonhalting4 := ⟨c4122M,
  GhostNGram.check_neverHalts c4122M c4122S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4122t_closed)⟩
noncomputable def c4123M : Machine 4 := unpackMachine4 11614567477
noncomputable def c4123t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303c003003c3f200c0cfc03c7c0e
noncomputable def c4123S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c4123t⟩
theorem c4123t_closed : every (GhostNGram.checkLocal c4123M c4123S 1) c4123t.values = true := by
  decide +kernel
noncomputable def c4123 : VerifiedNonhalting4 := ⟨c4123M,
  GhostNGram.check_neverHalts c4123M c4123S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4123t_closed)⟩
noncomputable def c4124M : Machine 4 := unpackMachine4 11806567477
noncomputable def c4124t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303c003003c3f200c0cfc03c7c0e
noncomputable def c4124S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c4124t⟩
theorem c4124t_closed : every (GhostNGram.checkLocal c4124M c4124S 1) c4124t.values = true := by
  decide +kernel
noncomputable def c4124 : VerifiedNonhalting4 := ⟨c4124M,
  GhostNGram.check_neverHalts c4124M c4124S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4124t_closed)⟩
noncomputable def c4125M : Machine 4 := unpackMachine4 11934567477
noncomputable def c4125t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303c003003c3f200c0cfc03c7c0e
noncomputable def c4125S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c4125t⟩
theorem c4125t_closed : every (GhostNGram.checkLocal c4125M c4125S 1) c4125t.values = true := by
  decide +kernel
noncomputable def c4125 : VerifiedNonhalting4 := ⟨c4125M,
  GhostNGram.check_neverHalts c4125M c4125S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4125t_closed)⟩
noncomputable def c4126M : Machine 4 := unpackMachine4 12126567477
noncomputable def c4126t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303c003003c3f200c0cfc03c7c0e
noncomputable def c4126S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c4126t⟩
theorem c4126t_closed : every (GhostNGram.checkLocal c4126M c4126S 1) c4126t.values = true := by
  decide +kernel
noncomputable def c4126 : VerifiedNonhalting4 := ⟨c4126M,
  GhostNGram.check_neverHalts c4126M c4126S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4126t_closed)⟩
noncomputable def c4127M : Machine 4 := unpackMachine4 12318567477
noncomputable def c4127tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf038cf13fc43f230c4f3100c0cfc3ff00f1
noncomputable def c4127tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf0f0ccc00f303ffce033bcce0f38033
noncomputable def c4127t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16142) c4127tl c4127tr
noncomputable def c4127S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4127t⟩
theorem c4127tl_closed : every (GhostNGram.checkLocal c4127M c4127S 1) c4127tl.values = true := by
  decide +kernel
theorem c4127tr_closed : every (GhostNGram.checkLocal c4127M c4127S 1) c4127tr.values = true := by
  decide +kernel
theorem c4127t_closed : every (GhostNGram.checkLocal c4127M c4127S 1) c4127t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16142) c4127tl c4127tr (by decide +kernel) c4127tl_closed c4127tr_closed
noncomputable def c4127 : VerifiedNonhalting4 := ⟨c4127M,
  GhostNGram.check_neverHalts c4127M c4127S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4127t_closed)⟩
noncomputable def c4128M : Machine 4 := unpackMachine4 12446567477
noncomputable def c4128t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0ff03cc33f0cc00f0fcbc0e00c0cfc03c4033
noncomputable def c4128S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4128t⟩
theorem c4128t_closed : every (GhostNGram.checkLocal c4128M c4128S 1) c4128t.values = true := by
  decide +kernel
noncomputable def c4128 : VerifiedNonhalting4 := ⟨c4128M,
  GhostNGram.check_neverHalts c4128M c4128S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4128t_closed)⟩
noncomputable def c4129M : Machine 4 := unpackMachine4 12574567477
noncomputable def c4129t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf0f003cc0fff3bf0ef3380330fc80f10fc4cfc00c00f03ff3c0e
noncomputable def c4129S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4129t⟩
theorem c4129t_closed : every (GhostNGram.checkLocal c4129M c4129S 1) c4129t.values = true := by
  decide +kernel
noncomputable def c4129 : VerifiedNonhalting4 := ⟨c4129M,
  GhostNGram.check_neverHalts c4129M c4129S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4129t_closed)⟩
noncomputable def c4130M : Machine 4 := unpackMachine4 12638567477
noncomputable def c4130t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303c033003c3f200c0cfc03c7c0e
noncomputable def c4130S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c4130t⟩
theorem c4130t_closed : every (GhostNGram.checkLocal c4130M c4130S 1) c4130t.values = true := by
  decide +kernel
noncomputable def c4130 : VerifiedNonhalting4 := ⟨c4130M,
  GhostNGram.check_neverHalts c4130M c4130S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4130t_closed)⟩
noncomputable def c4131M : Machine 4 := unpackMachine4 12766567477
noncomputable def c4131t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf0f003cc0f03cffce00cc3f3fc383f2f038ffc00c0cfc03c7cce
noncomputable def c4131S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4131t⟩
theorem c4131t_closed : every (GhostNGram.checkLocal c4131M c4131S 1) c4131t.values = true := by
  decide +kernel
noncomputable def c4131 : VerifiedNonhalting4 := ⟨c4131M,
  GhostNGram.check_neverHalts c4131M c4131S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4131t_closed)⟩
noncomputable def c4132M : Machine 4 := unpackMachine4 14110615477
noncomputable def c4132tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c7f3c33f033c00c3c30f0f0f3c
noncomputable def c4132tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0ffc0e30ffcf2f337c3233c83f2
noncomputable def c4132t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c4132tl c4132tr
noncomputable def c4132S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4132t⟩
theorem c4132tl_closed : every (GhostNGram.checkLocal c4132M c4132S 1) c4132tl.values = true := by
  decide +kernel
theorem c4132tr_closed : every (GhostNGram.checkLocal c4132M c4132S 1) c4132tr.values = true := by
  decide +kernel
theorem c4132t_closed : every (GhostNGram.checkLocal c4132M c4132S 1) c4132t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c4132tl c4132tr (by decide +kernel) c4132tl_closed c4132tr_closed
noncomputable def c4132 : VerifiedNonhalting4 := ⟨c4132M,
  GhostNGram.check_neverHalts c4132M c4132S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4132t_closed)⟩
noncomputable def c4133M : Machine 4 := unpackMachine4 14110623477
noncomputable def c4133tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3c30f3c3c3cf3cf000c3c30fcc3ff0
noncomputable def c4133tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30d0034c0df034031f3f0ffcfff00f1
noncomputable def c4133tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3324) c4133tll c4133tlr
noncomputable def c4133trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf2f0cbf3203c8fcdfc34ccdf337fcd
noncomputable def c4133trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3f30ffc3f3cffcceffcbc0efc3bfce
noncomputable def c4133tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c4133trl c4133trr
noncomputable def c4133t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3853) c4133tl c4133tr
noncomputable def c4133S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c4133t⟩
theorem c4133tll_closed : every (GhostNGram.checkLocal c4133M c4133S 1) c4133tll.values = true := by
  decide +kernel
theorem c4133tlr_closed : every (GhostNGram.checkLocal c4133M c4133S 1) c4133tlr.values = true := by
  decide +kernel
theorem c4133tl_closed : every (GhostNGram.checkLocal c4133M c4133S 1) c4133tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3324) c4133tll c4133tlr (by decide +kernel) c4133tll_closed c4133tlr_closed
theorem c4133trl_closed : every (GhostNGram.checkLocal c4133M c4133S 1) c4133trl.values = true := by
  decide +kernel
theorem c4133trr_closed : every (GhostNGram.checkLocal c4133M c4133S 1) c4133trr.values = true := by
  decide +kernel
theorem c4133tr_closed : every (GhostNGram.checkLocal c4133M c4133S 1) c4133tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c4133trl c4133trr (by decide +kernel) c4133trl_closed c4133trr_closed
theorem c4133t_closed : every (GhostNGram.checkLocal c4133M c4133S 1) c4133t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3853) c4133tl c4133tr (by decide +kernel) c4133tl_closed c4133tr_closed
noncomputable def c4133 : VerifiedNonhalting4 := ⟨c4133M,
  GhostNGram.check_neverHalts c4133M c4133S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4133t_closed)⟩
noncomputable def c4134M : Machine 4 := unpackMachine4 14110663477
noncomputable def c4134tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfd0ff40f1f0f4cfdf3c0cfc00c3c3033c3c31
noncomputable def c4134tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcffc3f0cfcf3f333bccefff43f2f038c3f
noncomputable def c4134t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c4134tl c4134tr
noncomputable def c4134S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4134t⟩
theorem c4134tl_closed : every (GhostNGram.checkLocal c4134M c4134S 1) c4134tl.values = true := by
  decide +kernel
theorem c4134tr_closed : every (GhostNGram.checkLocal c4134M c4134S 1) c4134tr.values = true := by
  decide +kernel
theorem c4134t_closed : every (GhostNGram.checkLocal c4134M c4134S 1) c4134t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c4134tl c4134tr (by decide +kernel) c4134tl_closed c4134tr_closed
noncomputable def c4134 : VerifiedNonhalting4 := ⟨c4134M,
  GhostNGram.check_neverHalts c4134M c4134S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4134t_closed)⟩
noncomputable def c4135M : Machine 4 := unpackMachine4 14110695477
noncomputable def c4135tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c43f133f03fc3ff03f03fc0cf000c3c30f3c3ff0
noncomputable def c4135tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33f3cfcfceff38c3ff038cce0ff4ffd0fcbcce
noncomputable def c4135t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c4135tl c4135tr
noncomputable def c4135S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4135t⟩
theorem c4135tl_closed : every (GhostNGram.checkLocal c4135M c4135S 1) c4135tl.values = true := by
  decide +kernel
theorem c4135tr_closed : every (GhostNGram.checkLocal c4135M c4135S 1) c4135tr.values = true := by
  decide +kernel
theorem c4135t_closed : every (GhostNGram.checkLocal c4135M c4135S 1) c4135t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c4135tl c4135tr (by decide +kernel) c4135tl_closed c4135tr_closed
noncomputable def c4135 : VerifiedNonhalting4 := ⟨c4135M,
  GhostNGram.check_neverHalts c4135M c4135S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4135t_closed)⟩
noncomputable def c4136M : Machine 4 := unpackMachine4 14110703477
noncomputable def c4136tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc4ffc03c7ff000c3c30f3c0cfc
noncomputable def c4136tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cfffce30ffc0e0ff4ffd0fcbcce
noncomputable def c4136t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c4136tl c4136tr
noncomputable def c4136S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4136t⟩
theorem c4136tl_closed : every (GhostNGram.checkLocal c4136M c4136S 1) c4136tl.values = true := by
  decide +kernel
theorem c4136tr_closed : every (GhostNGram.checkLocal c4136M c4136S 1) c4136tr.values = true := by
  decide +kernel
theorem c4136t_closed : every (GhostNGram.checkLocal c4136M c4136S 1) c4136t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c4136tl c4136tr (by decide +kernel) c4136tl_closed c4136tr_closed
noncomputable def c4136 : VerifiedNonhalting4 := ⟨c4136M,
  GhostNGram.check_neverHalts c4136M c4136S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4136t_closed)⟩
noncomputable def c4137M : Machine 4 := unpackMachine4 14110719477
noncomputable def c4137t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff0fcbc0e30fc0f100c3c3033f0cfd
noncomputable def c4137S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c4137t⟩
theorem c4137t_closed : every (GhostNGram.checkLocal c4137M c4137S 1) c4137t.values = true := by
  decide +kernel
noncomputable def c4137 : VerifiedNonhalting4 := ⟨c4137M,
  GhostNGram.check_neverHalts c4137M c4137S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4137t_closed)⟩
noncomputable def c4138M : Machine 4 := unpackMachine4 15454567477
noncomputable def c4138tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f13fc40f133c7cf133f0ffc00c00f00fc3c31
noncomputable def c4138tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33f3cfffce0c0cc3ff3383ce0fcbc0e3338fce
noncomputable def c4138t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c4138tl c4138tr
noncomputable def c4138S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4138t⟩
theorem c4138tl_closed : every (GhostNGram.checkLocal c4138M c4138S 1) c4138tl.values = true := by
  decide +kernel
theorem c4138tr_closed : every (GhostNGram.checkLocal c4138M c4138S 1) c4138tr.values = true := by
  decide +kernel
theorem c4138t_closed : every (GhostNGram.checkLocal c4138M c4138S 1) c4138t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c4138tl c4138tr (by decide +kernel) c4138tl_closed c4138tr_closed
noncomputable def c4138 : VerifiedNonhalting4 := ⟨c4138M,
  GhostNGram.check_neverHalts c4138M c4138S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4138t_closed)⟩
noncomputable def c4139M : Machine 4 := unpackMachine4 15518567477
noncomputable def c4139tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffc7cf10fc4ff1f0c40f100c0cfc3ff0cf1
noncomputable def c4139tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cfc30330fc33f0f38fcef038ccef33bfce
noncomputable def c4139t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c4139tl c4139tr
noncomputable def c4139S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4139t⟩
theorem c4139tl_closed : every (GhostNGram.checkLocal c4139M c4139S 1) c4139tl.values = true := by
  decide +kernel
theorem c4139tr_closed : every (GhostNGram.checkLocal c4139M c4139S 1) c4139tr.values = true := by
  decide +kernel
theorem c4139t_closed : every (GhostNGram.checkLocal c4139M c4139S 1) c4139t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c4139tl c4139tr (by decide +kernel) c4139tl_closed c4139tr_closed
noncomputable def c4139 : VerifiedNonhalting4 := ⟨c4139M,
  GhostNGram.check_neverHalts c4139M c4139S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4139t_closed)⟩
noncomputable def c4140M : Machine 4 := unpackMachine4 15582567477
noncomputable def c4140t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc0fc033f0c33803ce03c0c30f100fc8f031000c030fc003c4f00e
noncomputable def c4140S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 2 3 2 0xc0), c4140t⟩
theorem c4140t_closed : every (GhostNGram.checkLocal c4140M c4140S 2) c4140t.values = true := by
  decide +kernel
noncomputable def c4140 : VerifiedNonhalting4 := ⟨c4140M,
  GhostNGram.check_neverHalts c4140M c4140S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4140t_closed)⟩
noncomputable def c4141M : Machine 4 := unpackMachine4 15774567477
noncomputable def c4141tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ff10fc8cf1f3c4ff1f0c7f3100c0cfc3ff00f1
noncomputable def c4141tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cfc30330fc33f0f38fcefc38ccef33bfce
noncomputable def c4141t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15374) c4141tl c4141tr
noncomputable def c4141S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4141t⟩
theorem c4141tl_closed : every (GhostNGram.checkLocal c4141M c4141S 1) c4141tl.values = true := by
  decide +kernel
theorem c4141tr_closed : every (GhostNGram.checkLocal c4141M c4141S 1) c4141tr.values = true := by
  decide +kernel
theorem c4141t_closed : every (GhostNGram.checkLocal c4141M c4141S 1) c4141t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15374) c4141tl c4141tr (by decide +kernel) c4141tl_closed c4141tr_closed
noncomputable def c4141 : VerifiedNonhalting4 := ⟨c4141M,
  GhostNGram.check_neverHalts c4141M c4141S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4141t_closed)⟩
noncomputable def c4142M : Machine 4 := unpackMachine4 15966567477
noncomputable def c4142tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ff10fc8cf1f3c4ff1f0c7f3100c0cfc3ff00f1
noncomputable def c4142tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33f3cfc0030c0cc3f0f38fcefc38ccef33bfce
noncomputable def c4142t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15374) c4142tl c4142tr
noncomputable def c4142S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4142t⟩
theorem c4142tl_closed : every (GhostNGram.checkLocal c4142M c4142S 1) c4142tl.values = true := by
  decide +kernel
theorem c4142tr_closed : every (GhostNGram.checkLocal c4142M c4142S 1) c4142tr.values = true := by
  decide +kernel
theorem c4142t_closed : every (GhostNGram.checkLocal c4142M c4142S 1) c4142t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15374) c4142tl c4142tr (by decide +kernel) c4142tl_closed c4142tr_closed
noncomputable def c4142 : VerifiedNonhalting4 := ⟨c4142M,
  GhostNGram.check_neverHalts c4142M c4142S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4142t_closed)⟩
noncomputable def c4143M : Machine 4 := unpackMachine4 16158567477
noncomputable def c4143tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcbcf13fc7ff1f0c40f100c0cfc3ff0cf1
noncomputable def c4143tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3f0cccc3f0cfcfce333bcce0f3bfce
noncomputable def c4143t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15374) c4143tl c4143tr
noncomputable def c4143S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4143t⟩
theorem c4143tl_closed : every (GhostNGram.checkLocal c4143M c4143S 1) c4143tl.values = true := by
  decide +kernel
theorem c4143tr_closed : every (GhostNGram.checkLocal c4143M c4143S 1) c4143tr.values = true := by
  decide +kernel
theorem c4143t_closed : every (GhostNGram.checkLocal c4143M c4143S 1) c4143t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15374) c4143tl c4143tr (by decide +kernel) c4143tl_closed c4143tr_closed
noncomputable def c4143 : VerifiedNonhalting4 := ⟨c4143M,
  GhostNGram.check_neverHalts c4143M c4143S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4143t_closed)⟩
noncomputable def c4144M : Machine 4 := unpackMachine4 16222567477
noncomputable def c4144tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c3c7f031003c430f13cff0fffc000c030fc3c3f0f031
noncomputable def c4144tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c03803f20cfc83ff20ffc4fff10cfc4f3f1fcfc7fff1
noncomputable def c4144tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258289) c4144tll c4144tlr
noncomputable def c4144trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3ff3bf3ce03f383fce00f3833ce0c338f0cefc338f3ce
noncomputable def c4144trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xff3f3ccfc0f3f0fcfc033f03ccc303f3c0fc333f
noncomputable def c4144tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 262094) c4144trl c4144trr
noncomputable def c4144t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258062) c4144tl c4144tr
noncomputable def c4144S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c4144t⟩
theorem c4144tll_closed : every (GhostNGram.checkLocal c4144M c4144S 2) c4144tll.values = true := by
  decide +kernel
theorem c4144tlr_closed : every (GhostNGram.checkLocal c4144M c4144S 2) c4144tlr.values = true := by
  decide +kernel
theorem c4144tl_closed : every (GhostNGram.checkLocal c4144M c4144S 2) c4144tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258289) c4144tll c4144tlr (by decide +kernel) c4144tll_closed c4144tlr_closed
theorem c4144trl_closed : every (GhostNGram.checkLocal c4144M c4144S 2) c4144trl.values = true := by
  decide +kernel
theorem c4144trr_closed : every (GhostNGram.checkLocal c4144M c4144S 2) c4144trr.values = true := by
  decide +kernel
theorem c4144tr_closed : every (GhostNGram.checkLocal c4144M c4144S 2) c4144tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 262094) c4144trl c4144trr (by decide +kernel) c4144trl_closed c4144trr_closed
theorem c4144t_closed : every (GhostNGram.checkLocal c4144M c4144S 2) c4144t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258062) c4144tl c4144tr (by decide +kernel) c4144tl_closed c4144tr_closed
noncomputable def c4144 : VerifiedNonhalting4 := ⟨c4144M,
  GhostNGram.check_neverHalts c4144M c4144S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4144t_closed)⟩
noncomputable def c4145M : Machine 4 := unpackMachine4 16414567477
noncomputable def c4145tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fc7ff133c7cf10fc7c31fcc4cfc00c00f03ff00f1
noncomputable def c4145tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33f3cfffce0cccc3ff3383cef03bf0e3338fce
noncomputable def c4145t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c4145tl c4145tr
noncomputable def c4145S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4145t⟩
theorem c4145tl_closed : every (GhostNGram.checkLocal c4145M c4145S 1) c4145tl.values = true := by
  decide +kernel
theorem c4145tr_closed : every (GhostNGram.checkLocal c4145M c4145S 1) c4145tr.values = true := by
  decide +kernel
theorem c4145t_closed : every (GhostNGram.checkLocal c4145M c4145S 1) c4145t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c4145tl c4145tr (by decide +kernel) c4145tl_closed c4145tr_closed
noncomputable def c4145 : VerifiedNonhalting4 := ⟨c4145M,
  GhostNGram.check_neverHalts c4145M c4145S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4145t_closed)⟩
noncomputable def c4146M : Machine 4 := unpackMachine4 16478567477
noncomputable def c4146tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ff10fc8cf1f3c4ff1f0c7f3100c0cfc3ff00f1
noncomputable def c4146tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cfc33330fc33f0f38fcefc38ccef33bfce
noncomputable def c4146t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15374) c4146tl c4146tr
noncomputable def c4146S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4146t⟩
theorem c4146tl_closed : every (GhostNGram.checkLocal c4146M c4146S 1) c4146tl.values = true := by
  decide +kernel
theorem c4146tr_closed : every (GhostNGram.checkLocal c4146M c4146S 1) c4146tr.values = true := by
  decide +kernel
theorem c4146t_closed : every (GhostNGram.checkLocal c4146M c4146S 1) c4146t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15374) c4146tl c4146tr (by decide +kernel) c4146tl_closed c4146tr_closed
noncomputable def c4146 : VerifiedNonhalting4 := ⟨c4146M,
  GhostNGram.check_neverHalts c4146M c4146S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4146t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part193
