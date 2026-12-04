import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part145
noncomputable def c3891M : Machine 4 := unpackMachine4 22991684477
noncomputable def c3891tll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 10 0x31404001b0001e2641626c00098a10d89b000262840053497518950534d25d462540000000000c00000500000a0c0001497518950d34d25d46254
noncomputable def c3891tlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 10 0x1cf4858534d75154d8934d35d4553624014a0000070234d8802616de4000575154d890000001d96d24016200985b7914d8802616de4014d75154d89
noncomputable def c3891tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 1964328193) c3891tll c3891tlr
noncomputable def c3891trl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 10 0x89b880009756db89e0000090300048000764fc06e200025d5b14d88025d7918d36200975e4689b880000789800050001cf2a00588025d7919b89600000903
noncomputable def c3891trr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 10 0x3626c025d462e26e200025d7b0006c025d462c589b0097518b16278000985dcd89e0002617700588975155bc536225d4556f34d88975155bc06e200025d7b
noncomputable def c3891tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 634672495) c3891trl c3891trr
noncomputable def c3891t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 7567732381214) c3891tl c3891tr
noncomputable def c3891S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 6 0x25d25d4400090001c0000), (unpackWindows 13 3 6 0x226e201b88d36214d8801623626c589b0006cd34d14d34014d000140000), c3891t⟩
theorem c3891tll_closed : every (GhostNGram.checkLocal c3891M c3891S 2) c3891tll.values = true := by
  decide +kernel
theorem c3891tlr_closed : every (GhostNGram.checkLocal c3891M c3891S 2) c3891tlr.values = true := by
  decide +kernel
theorem c3891tl_closed : every (GhostNGram.checkLocal c3891M c3891S 2) c3891tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 1964328193) c3891tll c3891tlr (by decide +kernel) c3891tll_closed c3891tlr_closed
theorem c3891trl_closed : every (GhostNGram.checkLocal c3891M c3891S 2) c3891trl.values = true := by
  decide +kernel
theorem c3891trr_closed : every (GhostNGram.checkLocal c3891M c3891S 2) c3891trr.values = true := by
  decide +kernel
theorem c3891tr_closed : every (GhostNGram.checkLocal c3891M c3891S 2) c3891tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 634672495) c3891trl c3891trr (by decide +kernel) c3891trl_closed c3891trr_closed
theorem c3891t_closed : every (GhostNGram.checkLocal c3891M c3891S 2) c3891t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 7567732381214) c3891tl c3891tr (by decide +kernel) c3891tl_closed c3891tr_closed
noncomputable def c3891 : VerifiedNonhalting4 := ⟨c3891M,
  GhostNGram.check_neverHalts c3891M c3891S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3891t_closed)⟩
noncomputable def c3892M : Machine 4 := unpackMachine4 24719684477
noncomputable def c3892t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff0f0c0ff3fc8cf2cfc83ceccc80f1c0c8c0c00c03303c330f2
noncomputable def c3892S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3892t⟩
theorem c3892t_closed : every (GhostNGram.checkLocal c3892M c3892S 1) c3892t.values = true := by
  decide +kernel
noncomputable def c3892 : VerifiedNonhalting4 := ⟨c3892M,
  GhostNGram.check_neverHalts c3892M c3892S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3892t_closed)⟩
noncomputable def c3893M : Machine 4 := unpackMachine4 25423684477
noncomputable def c3893tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf10cf30f3ccfcf30f0cc000c0300ccc033f0cc
noncomputable def c3893tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfff103fc43ff1cffc4f3f1f03c433f1ccfc7f3f1
noncomputable def c3893tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49393) c3893tll c3893tlr
noncomputable def c3893trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c3cef033803ce30f3bc00e300c830f2cc3c8c0ce
noncomputable def c3893trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc03ff003f003fcc3f3303cfc0f300fcfc3f3
noncomputable def c3893tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196659) c3893trl c3893trr
noncomputable def c3893t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 262129) c3893tl c3893tr
noncomputable def c3893S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0x3f3f30fc300), c3893t⟩
theorem c3893tll_closed : every (GhostNGram.checkLocal c3893M c3893S 2) c3893tll.values = true := by
  decide +kernel
theorem c3893tlr_closed : every (GhostNGram.checkLocal c3893M c3893S 2) c3893tlr.values = true := by
  decide +kernel
theorem c3893tl_closed : every (GhostNGram.checkLocal c3893M c3893S 2) c3893tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49393) c3893tll c3893tlr (by decide +kernel) c3893tll_closed c3893tlr_closed
theorem c3893trl_closed : every (GhostNGram.checkLocal c3893M c3893S 2) c3893trl.values = true := by
  decide +kernel
theorem c3893trr_closed : every (GhostNGram.checkLocal c3893M c3893S 2) c3893trr.values = true := by
  decide +kernel
theorem c3893tr_closed : every (GhostNGram.checkLocal c3893M c3893S 2) c3893tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196659) c3893trl c3893trr (by decide +kernel) c3893trl_closed c3893trr_closed
theorem c3893t_closed : every (GhostNGram.checkLocal c3893M c3893S 2) c3893t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 262129) c3893tl c3893tr (by decide +kernel) c3893tl_closed c3893tr_closed
noncomputable def c3893 : VerifiedNonhalting4 := ⟨c3893M,
  GhostNGram.check_neverHalts c3893M c3893S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3893t_closed)⟩
noncomputable def c3894M : Machine 4 := unpackMachine4 22084477
noncomputable def c3894t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fc83cec3c8cf2cfc80f1c0c8c0c00c03303c33332
noncomputable def c3894S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3894t⟩
theorem c3894t_closed : every (GhostNGram.checkLocal c3894M c3894S 1) c3894t.values = true := by
  decide +kernel
noncomputable def c3894 : VerifiedNonhalting4 := ⟨c3894M,
  GhostNGram.check_neverHalts c3894M c3894S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3894t_closed)⟩
noncomputable def c3895M : Machine 4 := unpackMachine4 1305316477
noncomputable def c3895tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c40cd0f300310cc400c3030cf000c0c303fc00cc
noncomputable def c3895tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf0f3c0ce0f3800f33c83f200cb03203c800e
noncomputable def c3895t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c3895tl c3895tr
noncomputable def c3895S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3895t⟩
theorem c3895tl_closed : every (GhostNGram.checkLocal c3895M c3895S 1) c3895tl.values = true := by
  decide +kernel
theorem c3895tr_closed : every (GhostNGram.checkLocal c3895M c3895S 1) c3895tr.values = true := by
  decide +kernel
theorem c3895t_closed : every (GhostNGram.checkLocal c3895M c3895S 1) c3895t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c3895tl c3895tr (by decide +kernel) c3895tl_closed c3895tr_closed
noncomputable def c3895 : VerifiedNonhalting4 := ⟨c3895M,
  GhostNGram.check_neverHalts c3895M c3895S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3895t_closed)⟩
noncomputable def c3896M : Machine 4 := unpackMachine4 2585316477
noncomputable def c3896t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3c03cf0c3c80fcd300c803ce003c4003103cc433f0000c030300c03000cd
noncomputable def c3896S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 2 3 2 0xc0), c3896t⟩
theorem c3896t_closed : every (GhostNGram.checkLocal c3896M c3896S 2) c3896t.values = true := by
  decide +kernel
noncomputable def c3896 : VerifiedNonhalting4 := ⟨c3896M,
  GhostNGram.check_neverHalts c3896M c3896S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3896t_closed)⟩
noncomputable def c3897M : Machine 4 := unpackMachine4 3865316477
noncomputable def c3897tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3433103c40cd3fc0c0c00c0c3033c0031
noncomputable def c3897tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3c3ce003c0cf0fc800ec0c80f233c80ce
noncomputable def c3897t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c3897tl c3897tr
noncomputable def c3897S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3897t⟩
theorem c3897tl_closed : every (GhostNGram.checkLocal c3897M c3897S 1) c3897tl.values = true := by
  decide +kernel
theorem c3897tr_closed : every (GhostNGram.checkLocal c3897M c3897S 1) c3897tr.values = true := by
  decide +kernel
theorem c3897t_closed : every (GhostNGram.checkLocal c3897M c3897S 1) c3897t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c3897tl c3897tr (by decide +kernel) c3897tl_closed c3897tr_closed
noncomputable def c3897 : VerifiedNonhalting4 := ⟨c3897M,
  GhostNGram.check_neverHalts c3897M c3897S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3897t_closed)⟩
noncomputable def c3898M : Machine 4 := unpackMachine4 7705316477
noncomputable def c3898tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cd3c3033103c4ff000c033033c0c0c
noncomputable def c3898tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c3ce033f3f2cccb0f233c8ff2
noncomputable def c3898t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c3898tl c3898tr
noncomputable def c3898S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3898t⟩
theorem c3898tl_closed : every (GhostNGram.checkLocal c3898M c3898S 1) c3898tl.values = true := by
  decide +kernel
theorem c3898tr_closed : every (GhostNGram.checkLocal c3898M c3898S 1) c3898tr.values = true := by
  decide +kernel
theorem c3898t_closed : every (GhostNGram.checkLocal c3898M c3898S 1) c3898t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c3898tl c3898tr (by decide +kernel) c3898tl_closed c3898tr_closed
noncomputable def c3898 : VerifiedNonhalting4 := ⟨c3898M,
  GhostNGram.check_neverHalts c3898M c3898S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3898t_closed)⟩
noncomputable def c3899M : Machine 4 := unpackMachine4 8985316477
noncomputable def c3899t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33c3cfc0c8cf20f3833103c4ff000c0cf030303cd
noncomputable def c3899S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3899t⟩
theorem c3899t_closed : every (GhostNGram.checkLocal c3899M c3899S 1) c3899t.values = true := by
  decide +kernel
noncomputable def c3899 : VerifiedNonhalting4 := ⟨c3899M,
  GhostNGram.check_neverHalts c3899M c3899S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3899t_closed)⟩
noncomputable def c3900M : Machine 4 := unpackMachine4 10265316477
noncomputable def c3900tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc80f10f370323030f0c00c0cf03fc0331
noncomputable def c3900tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf3fc83ce033c3f203cb0f233cb3f2
noncomputable def c3900t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c3900tl c3900tr
noncomputable def c3900S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3900t⟩
theorem c3900tl_closed : every (GhostNGram.checkLocal c3900M c3900S 1) c3900tl.values = true := by
  decide +kernel
theorem c3900tr_closed : every (GhostNGram.checkLocal c3900M c3900S 1) c3900tr.values = true := by
  decide +kernel
theorem c3900t_closed : every (GhostNGram.checkLocal c3900M c3900S 1) c3900t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c3900tl c3900tr (by decide +kernel) c3900tl_closed c3900tr_closed
noncomputable def c3900 : VerifiedNonhalting4 := ⟨c3900M,
  GhostNGram.check_neverHalts c3900M c3900S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3900t_closed)⟩
noncomputable def c3901M : Machine 4 := unpackMachine4 14105316477
noncomputable def c3901tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3030ff0ffc0cf000c0c30f0c3cf0
noncomputable def c3901tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3340f1c3c73313f30c310cc4f31
noncomputable def c3901tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3276) c3901tll c3901tlr
noncomputable def c3901tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcfff0ff0fff03fcf3803f03ff0ce33cb00e3f34ccd0f373cdc0c83ce
noncomputable def c3901t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c3901tl c3901tr
noncomputable def c3901S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c3901t⟩
theorem c3901tll_closed : every (GhostNGram.checkLocal c3901M c3901S 1) c3901tll.values = true := by
  decide +kernel
theorem c3901tlr_closed : every (GhostNGram.checkLocal c3901M c3901S 1) c3901tlr.values = true := by
  decide +kernel
theorem c3901tl_closed : every (GhostNGram.checkLocal c3901M c3901S 1) c3901tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3276) c3901tll c3901tlr (by decide +kernel) c3901tll_closed c3901tlr_closed
theorem c3901tr_closed : every (GhostNGram.checkLocal c3901M c3901S 1) c3901tr.values = true := by
  decide +kernel
theorem c3901t_closed : every (GhostNGram.checkLocal c3901M c3901S 1) c3901t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c3901tl c3901tr (by decide +kernel) c3901tl_closed c3901tr_closed
noncomputable def c3901 : VerifiedNonhalting4 := ⟨c3901M,
  GhostNGram.check_neverHalts c3901M c3901S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3901t_closed)⟩
noncomputable def c3902M : Machine 4 := unpackMachine4 15385316477
noncomputable def c3902tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf10c3340f310fcc73f313cfc0300c000c0f0300cfc33031
noncomputable def c3902tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3ff30ffc03ce30f38c03f300c830f203f343fcdcff3730f2
noncomputable def c3902t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209101) c3902tl c3902tr
noncomputable def c3902S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xcc3300), c3902t⟩
theorem c3902tl_closed : every (GhostNGram.checkLocal c3902M c3902S 2) c3902tl.values = true := by
  decide +kernel
theorem c3902tr_closed : every (GhostNGram.checkLocal c3902M c3902S 2) c3902tr.values = true := by
  decide +kernel
theorem c3902t_closed : every (GhostNGram.checkLocal c3902M c3902S 2) c3902t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209101) c3902tl c3902tr (by decide +kernel) c3902tl_closed c3902tr_closed
noncomputable def c3902 : VerifiedNonhalting4 := ⟨c3902M,
  GhostNGram.check_neverHalts c3902M c3902S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3902t_closed)⟩
noncomputable def c3903M : Machine 4 := unpackMachine4 20505316477
noncomputable def c3903tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cc40f130c4ccc3f30331ffc03f03fc0cf000c3c30f3c0c0c
noncomputable def c3903tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfff3ff03ff3cec0ff0ffc338cf2c038fcd33343cdc0c83ce
noncomputable def c3903t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c3903tl c3903tr
noncomputable def c3903S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3903t⟩
theorem c3903tl_closed : every (GhostNGram.checkLocal c3903M c3903S 1) c3903tl.values = true := by
  decide +kernel
theorem c3903tr_closed : every (GhostNGram.checkLocal c3903M c3903S 1) c3903tr.values = true := by
  decide +kernel
theorem c3903t_closed : every (GhostNGram.checkLocal c3903M c3903S 1) c3903t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c3903tl c3903tr (by decide +kernel) c3903tl_closed c3903tr_closed
noncomputable def c3903 : VerifiedNonhalting4 := ⟨c3903M,
  GhostNGram.check_neverHalts c3903M c3903S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3903t_closed)⟩
noncomputable def c3904M : Machine 4 := unpackMachine4 23065316477
noncomputable def c3904t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xff0ffc3f2c0c8cf20f3833103c4ff000c0cf030303cd
noncomputable def c3904S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3904t⟩
theorem c3904t_closed : every (GhostNGram.checkLocal c3904M c3904S 1) c3904t.values = true := by
  decide +kernel
noncomputable def c3904 : VerifiedNonhalting4 := ⟨c3904M,
  GhostNGram.check_neverHalts c3904M c3904S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3904t_closed)⟩
noncomputable def c3905M : Machine 4 := unpackMachine4 217356477
noncomputable def c3905t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ce0c0ccf2c0c80f20fc833103c4ff000c0cf030303cd
noncomputable def c3905S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3905t⟩
theorem c3905t_closed : every (GhostNGram.checkLocal c3905M c3905S 1) c3905t.values = true := by
  decide +kernel
noncomputable def c3905 : VerifiedNonhalting4 := ⟨c3905M,
  GhostNGram.check_neverHalts c3905M c3905S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3905t_closed)⟩
noncomputable def c3906M : Machine 4 := unpackMachine4 409356477
noncomputable def c3906t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0cff20f38cf2cccb0f2cfc83cd0cc40f1303003033c0ff03c33032
noncomputable def c3906S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3906t⟩
theorem c3906t_closed : every (GhostNGram.checkLocal c3906M c3906S 1) c3906t.values = true := by
  decide +kernel
noncomputable def c3906 : VerifiedNonhalting4 := ⟨c3906M,
  GhostNGram.check_neverHalts c3906M c3906S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3906t_closed)⟩
noncomputable def c3907M : Machine 4 := unpackMachine4 473356477
noncomputable def c3907tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c4f0c00c433133c0ff000c0c303cc0c0c
noncomputable def c3907tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303cfc8ff20f3b0f20f37032ccc8cf2
noncomputable def c3907t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c3907tl c3907tr
noncomputable def c3907S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3907t⟩
theorem c3907tl_closed : every (GhostNGram.checkLocal c3907M c3907S 1) c3907tl.values = true := by
  decide +kernel
theorem c3907tr_closed : every (GhostNGram.checkLocal c3907M c3907S 1) c3907tr.values = true := by
  decide +kernel
theorem c3907t_closed : every (GhostNGram.checkLocal c3907M c3907S 1) c3907t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c3907tl c3907tr (by decide +kernel) c3907tl_closed c3907tr_closed
noncomputable def c3907 : VerifiedNonhalting4 := ⟨c3907M,
  GhostNGram.check_neverHalts c3907M c3907S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3907t_closed)⟩
noncomputable def c3908M : Machine 4 := unpackMachine4 537356477
noncomputable def c3908tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x320cc40f10f34c0c00c0cf03fc0f0c
noncomputable def c3908tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303cfc8ff20f38cf2ccc80f2c3c83f2
noncomputable def c3908t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c3908tl c3908tr
noncomputable def c3908S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3908t⟩
theorem c3908tl_closed : every (GhostNGram.checkLocal c3908M c3908S 1) c3908tl.values = true := by
  decide +kernel
theorem c3908tr_closed : every (GhostNGram.checkLocal c3908M c3908S 1) c3908tr.values = true := by
  decide +kernel
theorem c3908t_closed : every (GhostNGram.checkLocal c3908M c3908S 1) c3908t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c3908tl c3908tr (by decide +kernel) c3908tl_closed c3908tr_closed
noncomputable def c3908 : VerifiedNonhalting4 := ⟨c3908M,
  GhostNGram.check_neverHalts c3908M c3908S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3908t_closed)⟩
noncomputable def c3909M : Machine 4 := unpackMachine4 601356477
noncomputable def c3909tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3433103c4c0c00c0cf03fc0f0c
noncomputable def c3909tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0c3ce000f3f2cccb0f233c8ff2
noncomputable def c3909t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c3909tl c3909tr
noncomputable def c3909S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3909t⟩
theorem c3909tl_closed : every (GhostNGram.checkLocal c3909M c3909S 1) c3909tl.values = true := by
  decide +kernel
theorem c3909tr_closed : every (GhostNGram.checkLocal c3909M c3909S 1) c3909tr.values = true := by
  decide +kernel
theorem c3909t_closed : every (GhostNGram.checkLocal c3909M c3909S 1) c3909t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c3909tl c3909tr (by decide +kernel) c3909tl_closed c3909tr_closed
noncomputable def c3909 : VerifiedNonhalting4 := ⟨c3909M,
  GhostNGram.check_neverHalts c3909M c3909S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3909t_closed)⟩
noncomputable def c3910M : Machine 4 := unpackMachine4 729356477
noncomputable def c3910t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ce0ccc3cdc0c8cf2303033100c0cf03fc00f1
noncomputable def c3910S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3910t⟩
theorem c3910t_closed : every (GhostNGram.checkLocal c3910M c3910S 1) c3910t.values = true := by
  decide +kernel
noncomputable def c3910 : VerifiedNonhalting4 := ⟨c3910M,
  GhostNGram.check_neverHalts c3910M c3910S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3910t_closed)⟩
noncomputable def c3911M : Machine 4 := unpackMachine4 857356477
noncomputable def c3911t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf38333c0c8cf23fc833103c4ff000c0cf030303cd
noncomputable def c3911S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3911t⟩
theorem c3911t_closed : every (GhostNGram.checkLocal c3911M c3911S 1) c3911t.values = true := by
  decide +kernel
noncomputable def c3911 : VerifiedNonhalting4 := ⟨c3911M,
  GhostNGram.check_neverHalts c3911M c3911S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3911t_closed)⟩
noncomputable def c3912M : Machine 4 := unpackMachine4 1113356477
noncomputable def c3912t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcccff20f38cf2cccb0f2cfc83cd0cc40f1303003033c0ff03c33032
noncomputable def c3912S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3912t⟩
theorem c3912t_closed : every (GhostNGram.checkLocal c3912M c3912S 1) c3912t.values = true := by
  decide +kernel
noncomputable def c3912 : VerifiedNonhalting4 := ⟨c3912M,
  GhostNGram.check_neverHalts c3912M c3912S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3912t_closed)⟩
noncomputable def c3913M : Machine 4 := unpackMachine4 1177356477
noncomputable def c3913tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30320cc40f10f34c0c00c0cf03fc0f0c
noncomputable def c3913tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcccff20f383f203cb0f233cb3f2
noncomputable def c3913t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c3913tl c3913tr
noncomputable def c3913S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3913t⟩
theorem c3913tl_closed : every (GhostNGram.checkLocal c3913M c3913S 1) c3913tl.values = true := by
  decide +kernel
theorem c3913tr_closed : every (GhostNGram.checkLocal c3913M c3913S 1) c3913tr.values = true := by
  decide +kernel
theorem c3913t_closed : every (GhostNGram.checkLocal c3913M c3913S 1) c3913t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c3913tl c3913tr (by decide +kernel) c3913tl_closed c3913tr_closed
noncomputable def c3913 : VerifiedNonhalting4 := ⟨c3913M,
  GhostNGram.check_neverHalts c3913M c3913S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3913t_closed)⟩
noncomputable def c3914M : Machine 4 := unpackMachine4 1241356477
noncomputable def c3914tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30320cc40f10f34c0c00c0cf03fc0f0c
noncomputable def c3914tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcc33303ccff2c3c8cf2cfc83ce
noncomputable def c3914t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c3914tl c3914tr
noncomputable def c3914S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3914t⟩
theorem c3914tl_closed : every (GhostNGram.checkLocal c3914M c3914S 1) c3914tl.values = true := by
  decide +kernel
theorem c3914tr_closed : every (GhostNGram.checkLocal c3914M c3914S 1) c3914tr.values = true := by
  decide +kernel
theorem c3914t_closed : every (GhostNGram.checkLocal c3914M c3914S 1) c3914t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c3914tl c3914tr (by decide +kernel) c3914tl_closed c3914tr_closed
noncomputable def c3914 : VerifiedNonhalting4 := ⟨c3914M,
  GhostNGram.check_neverHalts c3914M c3914S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3914t_closed)⟩
noncomputable def c3915M : Machine 4 := unpackMachine4 2585396477
noncomputable def c3915tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3c0fd003c4c0fd3fcc43f31cfcc7ff31300c7f3f00c03033f0000c330303cfc00f31
noncomputable def c3915tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3cf3ff3cfcc03cc3cef0f3833cfcc3c8c0320c3c8fffd0fff73ffdffff403ce
noncomputable def c3915t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4093) c3915tl c3915tr
noncomputable def c3915S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0x3f3f30fc300), c3915t⟩
theorem c3915tl_closed : every (GhostNGram.checkLocal c3915M c3915S 2) c3915tl.values = true := by
  decide +kernel
theorem c3915tr_closed : every (GhostNGram.checkLocal c3915M c3915S 2) c3915tr.values = true := by
  decide +kernel
theorem c3915t_closed : every (GhostNGram.checkLocal c3915M c3915S 2) c3915t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4093) c3915tl c3915tr (by decide +kernel) c3915tl_closed c3915tr_closed
noncomputable def c3915 : VerifiedNonhalting4 := ⟨c3915M,
  GhostNGram.check_neverHalts c3915M c3915S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3915t_closed)⟩
noncomputable def c3916M : Machine 4 := unpackMachine4 7705396477
noncomputable def c3916t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfcf0f38ccf33cb03203c83f203c430c0cc4ff000c0cf030303fd
noncomputable def c3916S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3916t⟩
theorem c3916t_closed : every (GhostNGram.checkLocal c3916M c3916S 1) c3916t.values = true := by
  decide +kernel
noncomputable def c3916 : VerifiedNonhalting4 := ⟨c3916M,
  GhostNGram.check_neverHalts c3916M c3916S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3916t_closed)⟩
noncomputable def c3917M : Machine 4 := unpackMachine4 10265396477
noncomputable def c3917tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f43fd00c433103c4ff03030f3000c0c3033c0f0c
noncomputable def c3917tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333cfcf0f38c0f3c3cff20038cf2cccb0f2cfc830e
noncomputable def c3917t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c3917tl c3917tr
noncomputable def c3917S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3917t⟩
theorem c3917tl_closed : every (GhostNGram.checkLocal c3917M c3917S 1) c3917tl.values = true := by
  decide +kernel
theorem c3917tr_closed : every (GhostNGram.checkLocal c3917M c3917S 1) c3917tr.values = true := by
  decide +kernel
theorem c3917t_closed : every (GhostNGram.checkLocal c3917M c3917S 1) c3917t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c3917tl c3917tr (by decide +kernel) c3917tl_closed c3917tr_closed
noncomputable def c3917 : VerifiedNonhalting4 := ⟨c3917M,
  GhostNGram.check_neverHalts c3917M c3917S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3917t_closed)⟩
noncomputable def c3918M : Machine 4 := unpackMachine4 14105396477
noncomputable def c3918tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf13c0c7f03103cc4300c000c3f0300cfc0f0cc
noncomputable def c3918tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcffc03cefc0fc30f2fc3f40ffd300cbc00e
noncomputable def c3918t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61693) c3918tl c3918tr
noncomputable def c3918S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c3918t⟩
theorem c3918tl_closed : every (GhostNGram.checkLocal c3918M c3918S 2) c3918tl.values = true := by
  decide +kernel
theorem c3918tr_closed : every (GhostNGram.checkLocal c3918M c3918S 2) c3918tr.values = true := by
  decide +kernel
theorem c3918t_closed : every (GhostNGram.checkLocal c3918M c3918S 2) c3918t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61693) c3918tl c3918tr (by decide +kernel) c3918tl_closed c3918tr_closed
noncomputable def c3918 : VerifiedNonhalting4 := ⟨c3918M,
  GhostNGram.check_neverHalts c3918M c3918S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3918t_closed)⟩
noncomputable def c3919M : Machine 4 := unpackMachine4 15385396477
noncomputable def c3919t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x33ff00f3bf03f300cbf0fd03ff430f2003c7f03103cc433f0000c3f0300c030f0fd
noncomputable def c3919S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c3919t⟩
theorem c3919t_closed : every (GhostNGram.checkLocal c3919M c3919S 2) c3919t.values = true := by
  decide +kernel
noncomputable def c3919 : VerifiedNonhalting4 := ⟨c3919M,
  GhostNGram.check_neverHalts c3919M c3919S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3919t_closed)⟩
noncomputable def c3920M : Machine 4 := unpackMachine4 20505396477
noncomputable def c3920t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33fcfff033b03233c83ce03c43cc0cc4ff000c0cf030303fd
noncomputable def c3920S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3920t⟩
theorem c3920t_closed : every (GhostNGram.checkLocal c3920M c3920S 1) c3920t.values = true := by
  decide +kernel
noncomputable def c3920 : VerifiedNonhalting4 := ⟨c3920M,
  GhostNGram.check_neverHalts c3920M c3920S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3920t_closed)⟩
noncomputable def c3921M : Machine 4 := unpackMachine4 21785396477
noncomputable def c3921t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33fcfffc0c8cf20f3833103c4ff000c0cf030303fd
noncomputable def c3921S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3921t⟩
theorem c3921t_closed : every (GhostNGram.checkLocal c3921M c3921S 1) c3921t.values = true := by
  decide +kernel
noncomputable def c3921 : VerifiedNonhalting4 := ⟨c3921M,
  GhostNGram.check_neverHalts c3921M c3921S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3921t_closed)⟩
noncomputable def c3922M : Machine 4 := unpackMachine4 23065396477
noncomputable def c3922t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33fcfffc0c8cf20f3833103c4ff000c0cf030303fd
noncomputable def c3922S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3922t⟩
theorem c3922t_closed : every (GhostNGram.checkLocal c3922M c3922S 1) c3922t.values = true := by
  decide +kernel
noncomputable def c3922 : VerifiedNonhalting4 := ⟨c3922M,
  GhostNGram.check_neverHalts c3922M c3922S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3922t_closed)⟩
noncomputable def c3923M : Machine 4 := unpackMachine4 89436477
noncomputable def c3923tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33103303cc00c4ff000c0c3033c0c0c
noncomputable def c3923tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0c0ce0f38cf203f43fdc0c800e
noncomputable def c3923t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c3923tl c3923tr
noncomputable def c3923S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3923t⟩
theorem c3923tl_closed : every (GhostNGram.checkLocal c3923M c3923S 1) c3923tl.values = true := by
  decide +kernel
theorem c3923tr_closed : every (GhostNGram.checkLocal c3923M c3923S 1) c3923tr.values = true := by
  decide +kernel
theorem c3923t_closed : every (GhostNGram.checkLocal c3923M c3923S 1) c3923t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c3923tl c3923tr (by decide +kernel) c3923tl_closed c3923tr_closed
noncomputable def c3923 : VerifiedNonhalting4 := ⟨c3923M,
  GhostNGram.check_neverHalts c3923M c3923S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3923t_closed)⟩
noncomputable def c3924M : Machine 4 := unpackMachine4 153436477
noncomputable def c3924t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf383c30ff703233c833103c4ff000c0cf030300fd
noncomputable def c3924S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3924t⟩
theorem c3924t_closed : every (GhostNGram.checkLocal c3924M c3924S 1) c3924t.values = true := by
  decide +kernel
noncomputable def c3924 : VerifiedNonhalting4 := ⟨c3924M,
  GhostNGram.check_neverHalts c3924M c3924S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3924t_closed)⟩
noncomputable def c3925M : Machine 4 := unpackMachine4 217436477
noncomputable def c3925t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf383c3c0c8cf2033833103c4ff000c0cf030303fd
noncomputable def c3925S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3925t⟩
theorem c3925t_closed : every (GhostNGram.checkLocal c3925M c3925S 1) c3925t.values = true := by
  decide +kernel
noncomputable def c3925 : VerifiedNonhalting4 := ⟨c3925M,
  GhostNGram.check_neverHalts c3925M c3925S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3925t_closed)⟩
noncomputable def c3926M : Machine 4 := unpackMachine4 409436477
noncomputable def c3926tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c4f0c0cc4ff000c033033c0c0c
noncomputable def c3926tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cff20f38cf2c0cb332c3cb3f2
noncomputable def c3926t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c3926tl c3926tr
noncomputable def c3926S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3926t⟩
theorem c3926tl_closed : every (GhostNGram.checkLocal c3926M c3926S 1) c3926tl.values = true := by
  decide +kernel
theorem c3926tr_closed : every (GhostNGram.checkLocal c3926M c3926S 1) c3926tr.values = true := by
  decide +kernel
theorem c3926t_closed : every (GhostNGram.checkLocal c3926M c3926S 1) c3926t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c3926tl c3926tr (by decide +kernel) c3926tl_closed c3926tr_closed
noncomputable def c3926 : VerifiedNonhalting4 := ⟨c3926M,
  GhostNGram.check_neverHalts c3926M c3926S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3926t_closed)⟩
noncomputable def c3927M : Machine 4 := unpackMachine4 473436477
noncomputable def c3927t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ce0f0c3fdc0c8cf2303033100c0cf03fc00f1
noncomputable def c3927S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3927t⟩
theorem c3927t_closed : every (GhostNGram.checkLocal c3927M c3927S 1) c3927t.values = true := by
  decide +kernel
noncomputable def c3927 : VerifiedNonhalting4 := ⟨c3927M,
  GhostNGram.check_neverHalts c3927M c3927S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3927t_closed)⟩
noncomputable def c3928M : Machine 4 := unpackMachine4 537436477
noncomputable def c3928tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30320cc40f10ff4c0c00c0cf03fc0f0c
noncomputable def c3928tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3cfc8ff20f38cf2ccc80f2c3c83f2
noncomputable def c3928t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c3928tl c3928tr
noncomputable def c3928S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3928t⟩
theorem c3928tl_closed : every (GhostNGram.checkLocal c3928M c3928S 1) c3928tl.values = true := by
  decide +kernel
theorem c3928tr_closed : every (GhostNGram.checkLocal c3928M c3928S 1) c3928tr.values = true := by
  decide +kernel
theorem c3928t_closed : every (GhostNGram.checkLocal c3928M c3928S 1) c3928t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c3928tl c3928tr (by decide +kernel) c3928tl_closed c3928tr_closed
noncomputable def c3928 : VerifiedNonhalting4 := ⟨c3928M,
  GhostNGram.check_neverHalts c3928M c3928S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3928t_closed)⟩
noncomputable def c3929M : Machine 4 := unpackMachine4 601436477
noncomputable def c3929tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30320cc40f10ff4c0c00c0cf03fc0f0c
noncomputable def c3929tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0c0030c0cff2c3c8cf2cfc83ce
noncomputable def c3929t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c3929tl c3929tr
noncomputable def c3929S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3929t⟩
theorem c3929tl_closed : every (GhostNGram.checkLocal c3929M c3929S 1) c3929tl.values = true := by
  decide +kernel
theorem c3929tr_closed : every (GhostNGram.checkLocal c3929M c3929S 1) c3929tr.values = true := by
  decide +kernel
theorem c3929t_closed : every (GhostNGram.checkLocal c3929M c3929S 1) c3929t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c3929tl c3929tr (by decide +kernel) c3929tl_closed c3929tr_closed
noncomputable def c3929 : VerifiedNonhalting4 := ⟨c3929M,
  GhostNGram.check_neverHalts c3929M c3929S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3929t_closed)⟩
noncomputable def c3930M : Machine 4 := unpackMachine4 857436477
noncomputable def c3930tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fdc0c80f100f433d3030f0c00c0cf03fc0331
noncomputable def c3930tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf30fcccce0f38fce3fc8c0ec3c8cf2cfc8f0e
noncomputable def c3930t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c3930tl c3930tr
noncomputable def c3930S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3930t⟩
theorem c3930tl_closed : every (GhostNGram.checkLocal c3930M c3930S 1) c3930tl.values = true := by
  decide +kernel
theorem c3930tr_closed : every (GhostNGram.checkLocal c3930M c3930S 1) c3930tr.values = true := by
  decide +kernel
theorem c3930t_closed : every (GhostNGram.checkLocal c3930M c3930S 1) c3930t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c3930tl c3930tr (by decide +kernel) c3930tl_closed c3930tr_closed
noncomputable def c3930 : VerifiedNonhalting4 := ⟨c3930M,
  GhostNGram.check_neverHalts c3930M c3930S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3930t_closed)⟩
noncomputable def c3931M : Machine 4 := unpackMachine4 1177436477
noncomputable def c3931t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf383f3c0c8cf20fc833103c4ff000c0cf030303fd
noncomputable def c3931S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3931t⟩
theorem c3931t_closed : every (GhostNGram.checkLocal c3931M c3931S 1) c3931t.values = true := by
  decide +kernel
noncomputable def c3931 : VerifiedNonhalting4 := ⟨c3931M,
  GhostNGram.check_neverHalts c3931M c3931S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3931t_closed)⟩
noncomputable def c3932M : Machine 4 := unpackMachine4 1241436477
noncomputable def c3932t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ce0fcc3fdc0c8cf2303033100c0cf03fc00f1
noncomputable def c3932S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3932t⟩
theorem c3932t_closed : every (GhostNGram.checkLocal c3932M c3932S 1) c3932t.values = true := by
  decide +kernel
noncomputable def c3932 : VerifiedNonhalting4 := ⟨c3932M,
  GhostNGram.check_neverHalts c3932M c3932S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3932t_closed)⟩
noncomputable def c3933M : Machine 4 := unpackMachine4 2655684477
noncomputable def c3933tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccccfc0c0cf0330f000c303003c03f0
noncomputable def c3933tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff1f3c43f1cfc70f13f33fcc03c4cf1
noncomputable def c3933tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15564) c3933tll c3933tlr
noncomputable def c3933trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fce0f3b3ce3f3b00ec0c8cf2f3cb0ce
noncomputable def c3933trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f0f0c3f30f3c3cf03f00c303cc0ff03
noncomputable def c3933tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3075) c3933trl c3933trr
noncomputable def c3933t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c3933tl c3933tr
noncomputable def c3933S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c3933t⟩
theorem c3933tll_closed : every (GhostNGram.checkLocal c3933M c3933S 1) c3933tll.values = true := by
  decide +kernel
theorem c3933tlr_closed : every (GhostNGram.checkLocal c3933M c3933S 1) c3933tlr.values = true := by
  decide +kernel
theorem c3933tl_closed : every (GhostNGram.checkLocal c3933M c3933S 1) c3933tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15564) c3933tll c3933tlr (by decide +kernel) c3933tll_closed c3933tlr_closed
theorem c3933trl_closed : every (GhostNGram.checkLocal c3933M c3933S 1) c3933trl.values = true := by
  decide +kernel
theorem c3933trr_closed : every (GhostNGram.checkLocal c3933M c3933S 1) c3933trr.values = true := by
  decide +kernel
theorem c3933tr_closed : every (GhostNGram.checkLocal c3933M c3933S 1) c3933tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3075) c3933trl c3933trr (by decide +kernel) c3933trl_closed c3933trr_closed
theorem c3933t_closed : every (GhostNGram.checkLocal c3933M c3933S 1) c3933t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c3933tl c3933tr (by decide +kernel) c3933tl_closed c3933tr_closed
noncomputable def c3933 : VerifiedNonhalting4 := ⟨c3933M,
  GhostNGram.check_neverHalts c3933M c3933S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3933t_closed)⟩
noncomputable def c3934M : Machine 4 := unpackMachine4 7775684477
noncomputable def c3934tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c33f0c0030c0cf0330f00fc333000c303003c33f0
noncomputable def c3934tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x32c0c83f13fc7ff103c4cf1f330fccff33cf1
noncomputable def c3934tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3276) c3934tll c3934tlr
noncomputable def c3934trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc3b0ce3fcbff2c03bcf20fcb0f2ccc80f233cb3f2
noncomputable def c3934trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf0ffc3cf03fc0c30f300fc03cf38fceff38303
noncomputable def c3934tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 974) c3934trl c3934trr
noncomputable def c3934t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c3934tl c3934tr
noncomputable def c3934S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c3934t⟩
theorem c3934tll_closed : every (GhostNGram.checkLocal c3934M c3934S 1) c3934tll.values = true := by
  decide +kernel
theorem c3934tlr_closed : every (GhostNGram.checkLocal c3934M c3934S 1) c3934tlr.values = true := by
  decide +kernel
theorem c3934tl_closed : every (GhostNGram.checkLocal c3934M c3934S 1) c3934tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3276) c3934tll c3934tlr (by decide +kernel) c3934tll_closed c3934tlr_closed
theorem c3934trl_closed : every (GhostNGram.checkLocal c3934M c3934S 1) c3934trl.values = true := by
  decide +kernel
theorem c3934trr_closed : every (GhostNGram.checkLocal c3934M c3934S 1) c3934trr.values = true := by
  decide +kernel
theorem c3934tr_closed : every (GhostNGram.checkLocal c3934M c3934S 1) c3934tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 974) c3934trl c3934trr (by decide +kernel) c3934trl_closed c3934trr_closed
theorem c3934t_closed : every (GhostNGram.checkLocal c3934M c3934S 1) c3934t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c3934tl c3934tr (by decide +kernel) c3934tl_closed c3934tr_closed
noncomputable def c3934 : VerifiedNonhalting4 := ⟨c3934M,
  GhostNGram.check_neverHalts c3934M c3934S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3934t_closed)⟩
noncomputable def c3935M : Machine 4 := unpackMachine4 15455684477
noncomputable def c3935tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0333f030330f000c303003c03f0
noncomputable def c3935tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc7cf10fc40f1f330fccff30cf1
noncomputable def c3935tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3276) c3935tll c3935tlr
noncomputable def c3935trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f383cecf3b00ec0c8cf2f3cb0ce
noncomputable def c3935trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcfc33f3cfcf03300fc030c0ff03
noncomputable def c3935tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16334) c3935trl c3935trr
noncomputable def c3935t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c3935tl c3935tr
noncomputable def c3935S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c3935t⟩
theorem c3935tll_closed : every (GhostNGram.checkLocal c3935M c3935S 1) c3935tll.values = true := by
  decide +kernel
theorem c3935tlr_closed : every (GhostNGram.checkLocal c3935M c3935S 1) c3935tlr.values = true := by
  decide +kernel
theorem c3935tl_closed : every (GhostNGram.checkLocal c3935M c3935S 1) c3935tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3276) c3935tll c3935tlr (by decide +kernel) c3935tll_closed c3935tlr_closed
theorem c3935trl_closed : every (GhostNGram.checkLocal c3935M c3935S 1) c3935trl.values = true := by
  decide +kernel
theorem c3935trr_closed : every (GhostNGram.checkLocal c3935M c3935S 1) c3935trr.values = true := by
  decide +kernel
theorem c3935tr_closed : every (GhostNGram.checkLocal c3935M c3935S 1) c3935tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16334) c3935trl c3935trr (by decide +kernel) c3935trl_closed c3935trr_closed
theorem c3935t_closed : every (GhostNGram.checkLocal c3935M c3935S 1) c3935t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c3935tl c3935tr (by decide +kernel) c3935tl_closed c3935tr_closed
noncomputable def c3935 : VerifiedNonhalting4 := ⟨c3935M,
  GhostNGram.check_neverHalts c3935M c3935S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3935t_closed)⟩
noncomputable def c3936M : Machine 4 := unpackMachine4 20575684477
noncomputable def c3936tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c33f0ccfc0c0cf0300f0c3c033000c3030ccc03f0
noncomputable def c3936tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ff1c0cbcf10fc4ff1ff300f13333ccc3f30cf1
noncomputable def c3936tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 204) c3936tll c3936tlr
noncomputable def c3936trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3383cec03830ecc38ff2ffcbcf2c3c8cf2cfc800e
noncomputable def c3936trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3ffcfcf03fc0c33f300fc033f3bfce000c303
noncomputable def c3936tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13262) c3936trl c3936trr
noncomputable def c3936t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c3936tl c3936tr
noncomputable def c3936S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c3936t⟩
theorem c3936tll_closed : every (GhostNGram.checkLocal c3936M c3936S 1) c3936tll.values = true := by
  decide +kernel
theorem c3936tlr_closed : every (GhostNGram.checkLocal c3936M c3936S 1) c3936tlr.values = true := by
  decide +kernel
theorem c3936tl_closed : every (GhostNGram.checkLocal c3936M c3936S 1) c3936tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 204) c3936tll c3936tlr (by decide +kernel) c3936tll_closed c3936tlr_closed
theorem c3936trl_closed : every (GhostNGram.checkLocal c3936M c3936S 1) c3936trl.values = true := by
  decide +kernel
theorem c3936trr_closed : every (GhostNGram.checkLocal c3936M c3936S 1) c3936trr.values = true := by
  decide +kernel
theorem c3936tr_closed : every (GhostNGram.checkLocal c3936M c3936S 1) c3936tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13262) c3936trl c3936trr (by decide +kernel) c3936trl_closed c3936trr_closed
theorem c3936t_closed : every (GhostNGram.checkLocal c3936M c3936S 1) c3936t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c3936tl c3936tr (by decide +kernel) c3936tl_closed c3936tr_closed
noncomputable def c3936 : VerifiedNonhalting4 := ⟨c3936M,
  GhostNGram.check_neverHalts c3936M c3936S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3936t_closed)⟩
noncomputable def c3937M : Machine 4 := unpackMachine4 159692477
noncomputable def c3937tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc334032cfc70f10fc40cdc0c4ccc3f3000c00c0c3030300f1
noncomputable def c3937tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcc0cf03300c3cecf38303c03b3f23fc8cf203cb0f20fcb0ce
noncomputable def c3937t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c3937tl c3937tr
noncomputable def c3937S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c3937t⟩
theorem c3937tl_closed : every (GhostNGram.checkLocal c3937M c3937S 1) c3937tl.values = true := by
  decide +kernel
theorem c3937tr_closed : every (GhostNGram.checkLocal c3937M c3937S 1) c3937tr.values = true := by
  decide +kernel
theorem c3937t_closed : every (GhostNGram.checkLocal c3937M c3937S 1) c3937t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c3937tl c3937tr (by decide +kernel) c3937tl_closed c3937tr_closed
noncomputable def c3937 : VerifiedNonhalting4 := ⟨c3937M,
  GhostNGram.check_neverHalts c3937M c3937S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3937t_closed)⟩
noncomputable def c3938M : Machine 4 := unpackMachine4 159700477
noncomputable def c3938tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcfc400d03c70f10fc4fcc00c4c0c00c0c303333031
noncomputable def c3938tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33033c0f3ce300c303c03b0cec33703233c83ce
noncomputable def c3938t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c3938tl c3938tr
noncomputable def c3938S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c3938t⟩
theorem c3938tl_closed : every (GhostNGram.checkLocal c3938M c3938S 1) c3938tl.values = true := by
  decide +kernel
theorem c3938tr_closed : every (GhostNGram.checkLocal c3938M c3938S 1) c3938tr.values = true := by
  decide +kernel
theorem c3938t_closed : every (GhostNGram.checkLocal c3938M c3938S 1) c3938t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c3938tl c3938tr (by decide +kernel) c3938tl_closed c3938tr_closed
noncomputable def c3938 : VerifiedNonhalting4 := ⟨c3938M,
  GhostNGram.check_neverHalts c3938M c3938S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3938t_closed)⟩
noncomputable def c3939M : Machine 4 := unpackMachine4 159708477
noncomputable def c3939tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcdc3343f103c70f1cfc4fcc00c4c0c00c0c303333031
noncomputable def c3939tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc0cf03c00cc030c0c3cecf3b00e33c800ec338003
noncomputable def c3939t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c3939tl c3939tr
noncomputable def c3939S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c3939t⟩
theorem c3939tl_closed : every (GhostNGram.checkLocal c3939M c3939S 1) c3939tl.values = true := by
  decide +kernel
theorem c3939tr_closed : every (GhostNGram.checkLocal c3939M c3939S 1) c3939tr.values = true := by
  decide +kernel
theorem c3939t_closed : every (GhostNGram.checkLocal c3939M c3939S 1) c3939t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c3939tl c3939tr (by decide +kernel) c3939tl_closed c3939tr_closed
noncomputable def c3939 : VerifiedNonhalting4 := ⟨c3939M,
  GhostNGram.check_neverHalts c3939M c3939S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3939t_closed)⟩
noncomputable def c3940M : Machine 4 := unpackMachine4 159732477
noncomputable def c3940tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcc3c03f30cfcc03330000c3303000cc33330
noncomputable def c3940tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcfc33330c0fc33300cccfc33ff00c030330c
noncomputable def c3940tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212208) c3940tlll c3940tllr
noncomputable def c3940tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x300c43fcccff3033cccc3303ccccf33333cc
noncomputable def c3940tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3fc403f130fc40cf133cc400f1303c4ccf1
noncomputable def c3940tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49969) c3940tlrl c3940tlrr
noncomputable def c3940tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12492) c3940tll c3940tlr
noncomputable def c3940trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc3c8c032303c8c3cd303340ccd33334cfcd
noncomputable def c3940trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x300383ff2cffcb33f2333c8c3f20cfc8cff2
noncomputable def c3940trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209138) c3940trll c3940trlr
noncomputable def c3940trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xcfc0c0f030fc0c33030f00f3c03ccc0c300303f38cfce00f38cf0e30338ccce30f3b3003
noncomputable def c3940tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49934) c3940trl c3940trr
noncomputable def c3940t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53233) c3940tl c3940tr
noncomputable def c3940S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 4 3 2 0xcc3300), c3940t⟩
theorem c3940tlll_closed : every (GhostNGram.checkLocal c3940M c3940S 2) c3940tlll.values = true := by
  decide +kernel
theorem c3940tllr_closed : every (GhostNGram.checkLocal c3940M c3940S 2) c3940tllr.values = true := by
  decide +kernel
theorem c3940tll_closed : every (GhostNGram.checkLocal c3940M c3940S 2) c3940tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212208) c3940tlll c3940tllr (by decide +kernel) c3940tlll_closed c3940tllr_closed
theorem c3940tlrl_closed : every (GhostNGram.checkLocal c3940M c3940S 2) c3940tlrl.values = true := by
  decide +kernel
theorem c3940tlrr_closed : every (GhostNGram.checkLocal c3940M c3940S 2) c3940tlrr.values = true := by
  decide +kernel
theorem c3940tlr_closed : every (GhostNGram.checkLocal c3940M c3940S 2) c3940tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49969) c3940tlrl c3940tlrr (by decide +kernel) c3940tlrl_closed c3940tlrr_closed
theorem c3940tl_closed : every (GhostNGram.checkLocal c3940M c3940S 2) c3940tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12492) c3940tll c3940tlr (by decide +kernel) c3940tll_closed c3940tlr_closed
theorem c3940trll_closed : every (GhostNGram.checkLocal c3940M c3940S 2) c3940trll.values = true := by
  decide +kernel
theorem c3940trlr_closed : every (GhostNGram.checkLocal c3940M c3940S 2) c3940trlr.values = true := by
  decide +kernel
theorem c3940trl_closed : every (GhostNGram.checkLocal c3940M c3940S 2) c3940trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209138) c3940trll c3940trlr (by decide +kernel) c3940trll_closed c3940trlr_closed
theorem c3940trr_closed : every (GhostNGram.checkLocal c3940M c3940S 2) c3940trr.values = true := by
  decide +kernel
theorem c3940tr_closed : every (GhostNGram.checkLocal c3940M c3940S 2) c3940tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49934) c3940trl c3940trr (by decide +kernel) c3940trl_closed c3940trr_closed
theorem c3940t_closed : every (GhostNGram.checkLocal c3940M c3940S 2) c3940t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53233) c3940tl c3940tr (by decide +kernel) c3940tl_closed c3940tr_closed
noncomputable def c3940 : VerifiedNonhalting4 := ⟨c3940M,
  GhostNGram.check_neverHalts c3940M c3940S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3940t_closed)⟩
noncomputable def c3941M : Machine 4 := unpackMachine4 159740477
noncomputable def c3941tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0c3c33cf03fc3ff03cc3f3000c0c30f0c0cf0
noncomputable def c3941tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f1cfc4f3103c70f130c43313f30031c0c7331
noncomputable def c3941tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3276) c3941tll c3941tlr
noncomputable def c3941trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30f233c8fcdc0cb33233343cdcc340cdc3373cd
noncomputable def c3941trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c0cc030c0f303c3383ce3fcb00ecc3b3ce
noncomputable def c3941tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c3941trl c3941trr
noncomputable def c3941t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 781) c3941tl c3941tr
noncomputable def c3941S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c3941t⟩
theorem c3941tll_closed : every (GhostNGram.checkLocal c3941M c3941S 1) c3941tll.values = true := by
  decide +kernel
theorem c3941tlr_closed : every (GhostNGram.checkLocal c3941M c3941S 1) c3941tlr.values = true := by
  decide +kernel
theorem c3941tl_closed : every (GhostNGram.checkLocal c3941M c3941S 1) c3941tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3276) c3941tll c3941tlr (by decide +kernel) c3941tll_closed c3941tlr_closed
theorem c3941trl_closed : every (GhostNGram.checkLocal c3941M c3941S 1) c3941trl.values = true := by
  decide +kernel
theorem c3941trr_closed : every (GhostNGram.checkLocal c3941M c3941S 1) c3941trr.values = true := by
  decide +kernel
theorem c3941tr_closed : every (GhostNGram.checkLocal c3941M c3941S 1) c3941tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c3941trl c3941trr (by decide +kernel) c3941trl_closed c3941trr_closed
theorem c3941t_closed : every (GhostNGram.checkLocal c3941M c3941S 1) c3941t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 781) c3941tl c3941tr (by decide +kernel) c3941tl_closed c3941tr_closed
noncomputable def c3941 : VerifiedNonhalting4 := ⟨c3941M,
  GhostNGram.check_neverHalts c3941M c3941S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3941t_closed)⟩
noncomputable def c3942M : Machine 4 := unpackMachine4 159748477
noncomputable def c3942tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcc3030f0c3330cf000c0c303cc0ff0
noncomputable def c3942tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33cd03370cd0f343f1ccc40f1c3c73f1
noncomputable def c3942tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12337) c3942tll c3942tlr
noncomputable def c3942trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff233c83f2cfc80f20ccb3323ccb0f2
noncomputable def c3942trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf03300c303cc0c3cecc380cec33b3ce
noncomputable def c3942tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12302) c3942trl c3942trr
noncomputable def c3942t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c3942tl c3942tr
noncomputable def c3942S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c3942t⟩
theorem c3942tll_closed : every (GhostNGram.checkLocal c3942M c3942S 1) c3942tll.values = true := by
  decide +kernel
theorem c3942tlr_closed : every (GhostNGram.checkLocal c3942M c3942S 1) c3942tlr.values = true := by
  decide +kernel
theorem c3942tl_closed : every (GhostNGram.checkLocal c3942M c3942S 1) c3942tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12337) c3942tll c3942tlr (by decide +kernel) c3942tll_closed c3942tlr_closed
theorem c3942trl_closed : every (GhostNGram.checkLocal c3942M c3942S 1) c3942trl.values = true := by
  decide +kernel
theorem c3942trr_closed : every (GhostNGram.checkLocal c3942M c3942S 1) c3942trr.values = true := by
  decide +kernel
theorem c3942tr_closed : every (GhostNGram.checkLocal c3942M c3942S 1) c3942tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12302) c3942trl c3942trr (by decide +kernel) c3942trl_closed c3942trr_closed
theorem c3942t_closed : every (GhostNGram.checkLocal c3942M c3942S 1) c3942t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c3942tl c3942tr (by decide +kernel) c3942tl_closed c3942tr_closed
noncomputable def c3942 : VerifiedNonhalting4 := ⟨c3942M,
  GhostNGram.check_neverHalts c3942M c3942S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3942t_closed)⟩
noncomputable def c3943M : Machine 4 := unpackMachine4 159756477
noncomputable def c3943tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33f103340f1c3c43f13330fcc00c0c303033031
noncomputable def c3943tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c0cc030c0f303c3383cec0c8cf2c03b3ce
noncomputable def c3943t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c3943tl c3943tr
noncomputable def c3943S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c3943t⟩
theorem c3943tl_closed : every (GhostNGram.checkLocal c3943M c3943S 1) c3943tl.values = true := by
  decide +kernel
theorem c3943tr_closed : every (GhostNGram.checkLocal c3943M c3943S 1) c3943tr.values = true := by
  decide +kernel
theorem c3943t_closed : every (GhostNGram.checkLocal c3943M c3943S 1) c3943t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c3943tl c3943tr (by decide +kernel) c3943tl_closed c3943tr_closed
noncomputable def c3943 : VerifiedNonhalting4 := ⟨c3943M,
  GhostNGram.check_neverHalts c3943M c3943S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3943t_closed)⟩
noncomputable def c3944M : Machine 4 := unpackMachine4 159772477
noncomputable def c3944tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33f103f40f1c3c43f13330fcc00c0c303033031
noncomputable def c3944tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c0cc030c0f303c3383cec0c8cf2c03b3ce
noncomputable def c3944t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c3944tl c3944tr
noncomputable def c3944S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c3944t⟩
theorem c3944tl_closed : every (GhostNGram.checkLocal c3944M c3944S 1) c3944tl.values = true := by
  decide +kernel
theorem c3944tr_closed : every (GhostNGram.checkLocal c3944M c3944S 1) c3944tr.values = true := by
  decide +kernel
theorem c3944t_closed : every (GhostNGram.checkLocal c3944M c3944S 1) c3944t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c3944tl c3944tr (by decide +kernel) c3944tl_closed c3944tr_closed
noncomputable def c3944 : VerifiedNonhalting4 := ⟨c3944M,
  GhostNGram.check_neverHalts c3944M c3944S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3944t_closed)⟩
noncomputable def c3945M : Machine 4 := unpackMachine4 159780477
noncomputable def c3945tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcc0f7f03d00fc7f031003c4c3f1300c430cccc333f030000c330300c030f031
noncomputable def c3945tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f03cfc0f300330f38300303c0f30f230038c0323c3f7f0fd0c3c803ce
noncomputable def c3945t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49405) c3945tl c3945tr
noncomputable def c3945S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0xfcfcc3300), c3945t⟩
theorem c3945tl_closed : every (GhostNGram.checkLocal c3945M c3945S 2) c3945tl.values = true := by
  decide +kernel
theorem c3945tr_closed : every (GhostNGram.checkLocal c3945M c3945S 2) c3945tr.values = true := by
  decide +kernel
theorem c3945t_closed : every (GhostNGram.checkLocal c3945M c3945S 2) c3945t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49405) c3945tl c3945tr (by decide +kernel) c3945tl_closed c3945tr_closed
noncomputable def c3945 : VerifiedNonhalting4 := ⟨c3945M,
  GhostNGram.check_neverHalts c3945M c3945S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3945t_closed)⟩
noncomputable def c3946M : Machine 4 := unpackMachine4 159812477
noncomputable def c3946tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc3333ff00c033300cccfc00ff0000c330300cfc03ff0
noncomputable def c3946tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc3f1003c4c0f100fc73fcc0cf3333cc0ff30c031
noncomputable def c3946tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209100) c3946tll c3946tlr
noncomputable def c3946trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc0ce0c3cb30f230038cffd33fc4c0fd03ff4c032
noncomputable def c3946trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33f03ccc0c0f030fc0f300330f38cfce0c00c3303
noncomputable def c3946tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 974) c3946trl c3946trr
noncomputable def c3946t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4081) c3946tl c3946tr
noncomputable def c3946S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0xcc3300), c3946t⟩
theorem c3946tll_closed : every (GhostNGram.checkLocal c3946M c3946S 2) c3946tll.values = true := by
  decide +kernel
theorem c3946tlr_closed : every (GhostNGram.checkLocal c3946M c3946S 2) c3946tlr.values = true := by
  decide +kernel
theorem c3946tl_closed : every (GhostNGram.checkLocal c3946M c3946S 2) c3946tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209100) c3946tll c3946tlr (by decide +kernel) c3946tll_closed c3946tlr_closed
theorem c3946trl_closed : every (GhostNGram.checkLocal c3946M c3946S 2) c3946trl.values = true := by
  decide +kernel
theorem c3946trr_closed : every (GhostNGram.checkLocal c3946M c3946S 2) c3946trr.values = true := by
  decide +kernel
theorem c3946tr_closed : every (GhostNGram.checkLocal c3946M c3946S 2) c3946tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 974) c3946trl c3946trr (by decide +kernel) c3946trl_closed c3946trr_closed
theorem c3946t_closed : every (GhostNGram.checkLocal c3946M c3946S 2) c3946t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4081) c3946tl c3946tr (by decide +kernel) c3946tl_closed c3946tr_closed
noncomputable def c3946 : VerifiedNonhalting4 := ⟨c3946M,
  GhostNGram.check_neverHalts c3946M c3946S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3946t_closed)⟩
noncomputable def c3947M : Machine 4 := unpackMachine4 159820477
noncomputable def c3947tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcfc4f3f1f00c400f100fc4f0ccfc330300c000c330300c330c031
noncomputable def c3947tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f00303c0c03ce0c00cf0030c3c8c00e303f7c0fd300cbc00e
noncomputable def c3947t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259057) c3947tl c3947tr
noncomputable def c3947S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0xfcf0fc300), c3947t⟩
theorem c3947tl_closed : every (GhostNGram.checkLocal c3947M c3947S 2) c3947tl.values = true := by
  decide +kernel
theorem c3947tr_closed : every (GhostNGram.checkLocal c3947M c3947S 2) c3947tr.values = true := by
  decide +kernel
theorem c3947t_closed : every (GhostNGram.checkLocal c3947M c3947S 2) c3947t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259057) c3947tl c3947tr (by decide +kernel) c3947tl_closed c3947tr_closed
noncomputable def c3947 : VerifiedNonhalting4 := ⟨c3947M,
  GhostNGram.check_neverHalts c3947M c3947S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3947t_closed)⟩
noncomputable def c3948M : Machine 4 := unpackMachine4 159828477
noncomputable def c3948tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f70fdc3c43f1cfc4fccc0c4c0c00c0c3033300f1
noncomputable def c3948tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc0cf03cf38c030c0f00ec33b3f233c83f23fc83ce
noncomputable def c3948t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c3948tl c3948tr
noncomputable def c3948S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c3948t⟩
theorem c3948tl_closed : every (GhostNGram.checkLocal c3948M c3948S 1) c3948tl.values = true := by
  decide +kernel
theorem c3948tr_closed : every (GhostNGram.checkLocal c3948M c3948S 1) c3948tr.values = true := by
  decide +kernel
theorem c3948t_closed : every (GhostNGram.checkLocal c3948M c3948S 1) c3948t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c3948tl c3948tr (by decide +kernel) c3948tl_closed c3948tr_closed
noncomputable def c3948 : VerifiedNonhalting4 := ⟨c3948M,
  GhostNGram.check_neverHalts c3948M c3948S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3948t_closed)⟩
noncomputable def c3949M : Machine 4 := unpackMachine4 159836477
noncomputable def c3949tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30fd0ff73f1c3c43f103f4fccc0c4c0c00c0c3033300f1
noncomputable def c3949tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33c33f0cf030c0f3030f0c3cecf3b00ec0c8cf2c338c03
noncomputable def c3949t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c3949tl c3949tr
noncomputable def c3949S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c3949t⟩
theorem c3949tl_closed : every (GhostNGram.checkLocal c3949M c3949S 1) c3949tl.values = true := by
  decide +kernel
theorem c3949tr_closed : every (GhostNGram.checkLocal c3949M c3949S 1) c3949tr.values = true := by
  decide +kernel
theorem c3949t_closed : every (GhostNGram.checkLocal c3949M c3949S 1) c3949t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c3949tl c3949tr (by decide +kernel) c3949tl_closed c3949tr_closed
noncomputable def c3949 : VerifiedNonhalting4 := ⟨c3949M,
  GhostNGram.check_neverHalts c3949M c3949S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3949t_closed)⟩
noncomputable def c3950M : Machine 4 := unpackMachine4 223684477
noncomputable def c3950t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30333c83f20f3b03200c0c0c03c40f2
noncomputable def c3950S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3950t⟩
theorem c3950t_closed : every (GhostNGram.checkLocal c3950M c3950S 1) c3950t.values = true := by
  decide +kernel
noncomputable def c3950 : VerifiedNonhalting4 := ⟨c3950M,
  GhostNGram.check_neverHalts c3950M c3950S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3950t_closed)⟩
noncomputable def c3951M : Machine 4 := unpackMachine4 7967684477
noncomputable def c3951tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf2c0cb332c3c8f0c00c033030300f1
noncomputable def c3951tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf003c30f033c0c33fc83ce0c0c3c3
noncomputable def c3951t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c3951tl c3951tr
noncomputable def c3951S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3951t⟩
theorem c3951tl_closed : every (GhostNGram.checkLocal c3951M c3951S 1) c3951tl.values = true := by
  decide +kernel
theorem c3951tr_closed : every (GhostNGram.checkLocal c3951M c3951S 1) c3951tr.values = true := by
  decide +kernel
theorem c3951t_closed : every (GhostNGram.checkLocal c3951M c3951S 1) c3951t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c3951tl c3951tr (by decide +kernel) c3951tl_closed c3951tr_closed
noncomputable def c3951 : VerifiedNonhalting4 := ⟨c3951M,
  GhostNGram.check_neverHalts c3951M c3951S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3951t_closed)⟩
noncomputable def c3952M : Machine 4 := unpackMachine4 14367684477
noncomputable def c3952t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xff00f380f0300f0cc032000c0300c003c430f2
noncomputable def c3952S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 2 3 2 0xc0), c3952t⟩
theorem c3952t_closed : every (GhostNGram.checkLocal c3952M c3952S 2) c3952t.values = true := by
  decide +kernel
noncomputable def c3952 : VerifiedNonhalting4 := ⟨c3952M,
  GhostNGram.check_neverHalts c3952M c3952S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3952t_closed)⟩
noncomputable def c3953M : Machine 4 := unpackMachine4 20767684477
noncomputable def c3953tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xc03c7f3cc003c733ccfc33033cc3cf30300c30fc3c3f000fc00030303c3c0f0c0fc0f0cc
noncomputable def c3953tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3c00e0c3cb30f2fffc73ff13ffc4c032f3fc70ff133fc7f3f1ccfc4f3f103fc43ff1
noncomputable def c3953tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13297) c3953tll c3953tlr
noncomputable def c3953trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xf033cc0ff3030cc0cf003fc00f3303c000fc3ce0000f03cef033803ce30f3bc003
noncomputable def c3953trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x300ffc00fc00ff30f0c03c3c0f0fc3c33030cff03ffc0c3f0333c0fcf03cfc0fc0c3
noncomputable def c3953tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 200451) c3953trl c3953trr
noncomputable def c3953t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49358) c3953tl c3953tr
noncomputable def c3953S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c3953t⟩
theorem c3953tll_closed : every (GhostNGram.checkLocal c3953M c3953S 2) c3953tll.values = true := by
  decide +kernel
theorem c3953tlr_closed : every (GhostNGram.checkLocal c3953M c3953S 2) c3953tlr.values = true := by
  decide +kernel
theorem c3953tl_closed : every (GhostNGram.checkLocal c3953M c3953S 2) c3953tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13297) c3953tll c3953tlr (by decide +kernel) c3953tll_closed c3953tlr_closed
theorem c3953trl_closed : every (GhostNGram.checkLocal c3953M c3953S 2) c3953trl.values = true := by
  decide +kernel
theorem c3953trr_closed : every (GhostNGram.checkLocal c3953M c3953S 2) c3953trr.values = true := by
  decide +kernel
theorem c3953tr_closed : every (GhostNGram.checkLocal c3953M c3953S 2) c3953tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 200451) c3953trl c3953trr (by decide +kernel) c3953trl_closed c3953trr_closed
theorem c3953t_closed : every (GhostNGram.checkLocal c3953M c3953S 2) c3953t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49358) c3953tl c3953tr (by decide +kernel) c3953tl_closed c3953tr_closed
noncomputable def c3953 : VerifiedNonhalting4 := ⟨c3953M,
  GhostNGram.check_neverHalts c3953M c3953S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3953t_closed)⟩
noncomputable def c3954M : Machine 4 := unpackMachine4 22047684477
noncomputable def c3954tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30ce0f38cf2cfc7032c0380f1c3c4ccc00c0c0c3f303f1
noncomputable def c3954tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xff0fff3c3c30c3c300ff3033c0cc03000f0030c0c0c3
noncomputable def c3954t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13262) c3954tl c3954tr
noncomputable def c3954S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c3954t⟩
theorem c3954tl_closed : every (GhostNGram.checkLocal c3954M c3954S 1) c3954tl.values = true := by
  decide +kernel
theorem c3954tr_closed : every (GhostNGram.checkLocal c3954M c3954S 1) c3954tr.values = true := by
  decide +kernel
theorem c3954t_closed : every (GhostNGram.checkLocal c3954M c3954S 1) c3954t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13262) c3954tl c3954tr (by decide +kernel) c3954tl_closed c3954tr_closed
noncomputable def c3954 : VerifiedNonhalting4 := ⟨c3954M,
  GhostNGram.check_neverHalts c3954M c3954S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3954t_closed)⟩
noncomputable def c3955M : Machine 4 := unpackMachine4 415684477
noncomputable def c3955t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3830333cb3f23fcb032ccc8f0c00c0c0c03c70f2
noncomputable def c3955S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3955t⟩
theorem c3955t_closed : every (GhostNGram.checkLocal c3955M c3955S 1) c3955t.values = true := by
  decide +kernel
noncomputable def c3955 : VerifiedNonhalting4 := ⟨c3955M,
  GhostNGram.check_neverHalts c3955M c3955S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3955t_closed)⟩
noncomputable def c3956M : Machine 4 := unpackMachine4 479692477
noncomputable def c3956tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcd00c8f0c00c40f10030c0c00c0c303cc030c
noncomputable def c3956tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0f3f23fc83cec3c8cf20ccb33203c83f2
noncomputable def c3956t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c3956tl c3956tr
noncomputable def c3956S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3956t⟩
theorem c3956tl_closed : every (GhostNGram.checkLocal c3956M c3956S 1) c3956tl.values = true := by
  decide +kernel
theorem c3956tr_closed : every (GhostNGram.checkLocal c3956M c3956S 1) c3956tr.values = true := by
  decide +kernel
theorem c3956t_closed : every (GhostNGram.checkLocal c3956M c3956S 1) c3956t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c3956tl c3956tr (by decide +kernel) c3956tl_closed c3956tr_closed
noncomputable def c3956 : VerifiedNonhalting4 := ⟨c3956M,
  GhostNGram.check_neverHalts c3956M c3956S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3956t_closed)⟩
noncomputable def c3957M : Machine 4 := unpackMachine4 479700477
noncomputable def c3957tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30d0fc400d0cc4fcc00c40f13c30ff03030f3000c0c3033c0ccc
noncomputable def c3957tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf03300c3030f3b30ec33b3ce3fc8cf2cfcb3320f37032c3cb00e
noncomputable def c3957t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c3957tl c3957tr
noncomputable def c3957S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3957t⟩
theorem c3957tl_closed : every (GhostNGram.checkLocal c3957M c3957S 1) c3957tl.values = true := by
  decide +kernel
theorem c3957tr_closed : every (GhostNGram.checkLocal c3957M c3957S 1) c3957tr.values = true := by
  decide +kernel
theorem c3957t_closed : every (GhostNGram.checkLocal c3957M c3957S 1) c3957t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c3957tl c3957tr (by decide +kernel) c3957tl_closed c3957tr_closed
noncomputable def c3957 : VerifiedNonhalting4 := ⟨c3957M,
  GhostNGram.check_neverHalts c3957M c3957S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3957t_closed)⟩
noncomputable def c3958M : Machine 4 := unpackMachine4 479708477
noncomputable def c3958tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303200c40f10334c0c00c0c303cc0f0c
noncomputable def c3958tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3030c383ce000cff2c3c8cf2cfc800e
noncomputable def c3958t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c3958tl c3958tr
noncomputable def c3958S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3958t⟩
theorem c3958tl_closed : every (GhostNGram.checkLocal c3958M c3958S 1) c3958tl.values = true := by
  decide +kernel
theorem c3958tr_closed : every (GhostNGram.checkLocal c3958M c3958S 1) c3958tr.values = true := by
  decide +kernel
theorem c3958t_closed : every (GhostNGram.checkLocal c3958M c3958S 1) c3958t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c3958tl c3958tr (by decide +kernel) c3958tl_closed c3958tr_closed
noncomputable def c3958 : VerifiedNonhalting4 := ⟨c3958M,
  GhostNGram.check_neverHalts c3958M c3958S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3958t_closed)⟩
noncomputable def c3959M : Machine 4 := unpackMachine4 479732477
noncomputable def c3959tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c4f0c00c4f3000c0c300cc0c0c
noncomputable def c3959tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0cff20f38cf2c0cb332c3cb3f2
noncomputable def c3959t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c3959tl c3959tr
noncomputable def c3959S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3959t⟩
theorem c3959tl_closed : every (GhostNGram.checkLocal c3959M c3959S 1) c3959tl.values = true := by
  decide +kernel
theorem c3959tr_closed : every (GhostNGram.checkLocal c3959M c3959S 1) c3959tr.values = true := by
  decide +kernel
theorem c3959t_closed : every (GhostNGram.checkLocal c3959M c3959S 1) c3959t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c3959tl c3959tr (by decide +kernel) c3959tl_closed c3959tr_closed
noncomputable def c3959 : VerifiedNonhalting4 := ⟨c3959M,
  GhostNGram.check_neverHalts c3959M c3959S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3959t_closed)⟩
noncomputable def c3960M : Machine 4 := unpackMachine4 479740477
noncomputable def c3960tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c4f0c00c433133c0ff000c0c303cc0c0c
noncomputable def c3960tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303cfc8ff20f3b0f20f37032ccc8cf2
noncomputable def c3960t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c3960tl c3960tr
noncomputable def c3960S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3960t⟩
theorem c3960tl_closed : every (GhostNGram.checkLocal c3960M c3960S 1) c3960tl.values = true := by
  decide +kernel
theorem c3960tr_closed : every (GhostNGram.checkLocal c3960M c3960S 1) c3960tr.values = true := by
  decide +kernel
theorem c3960t_closed : every (GhostNGram.checkLocal c3960M c3960S 1) c3960t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c3960tl c3960tr (by decide +kernel) c3960tl_closed c3960tr_closed
noncomputable def c3960 : VerifiedNonhalting4 := ⟨c3960M,
  GhostNGram.check_neverHalts c3960M c3960S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3960t_closed)⟩
noncomputable def c3961M : Machine 4 := unpackMachine4 479748477
noncomputable def c3961tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303200c40f10334c0c00c0c303cc0f0c
noncomputable def c3961tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303cfc8ff20f38cf2ccc80f2c3c83f2
noncomputable def c3961t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c3961tl c3961tr
noncomputable def c3961S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3961t⟩
theorem c3961tl_closed : every (GhostNGram.checkLocal c3961M c3961S 1) c3961tl.values = true := by
  decide +kernel
theorem c3961tr_closed : every (GhostNGram.checkLocal c3961M c3961S 1) c3961tr.values = true := by
  decide +kernel
theorem c3961t_closed : every (GhostNGram.checkLocal c3961M c3961S 1) c3961t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c3961tl c3961tr (by decide +kernel) c3961tl_closed c3961tr_closed
noncomputable def c3961 : VerifiedNonhalting4 := ⟨c3961M,
  GhostNGram.check_neverHalts c3961M c3961S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3961t_closed)⟩
noncomputable def c3962M : Machine 4 := unpackMachine4 479756477
noncomputable def c3962t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0cff20f38cf2cccb0f2cfc80cd00c40f1303003030c0f303c33032
noncomputable def c3962S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3962t⟩
theorem c3962t_closed : every (GhostNGram.checkLocal c3962M c3962S 1) c3962t.values = true := by
  decide +kernel
noncomputable def c3962 : VerifiedNonhalting4 := ⟨c3962M,
  GhostNGram.check_neverHalts c3962M c3962S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3962t_closed)⟩
noncomputable def c3963M : Machine 4 := unpackMachine4 479772477
noncomputable def c3963t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0cff20f38cf2cccb0f2cfc80fd00c40f1303003030c0f303c33032
noncomputable def c3963S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3963t⟩
theorem c3963t_closed : every (GhostNGram.checkLocal c3963M c3963S 1) c3963t.values = true := by
  decide +kernel
noncomputable def c3963 : VerifiedNonhalting4 := ⟨c3963M,
  GhostNGram.check_neverHalts c3963M c3963S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3963t_closed)⟩
noncomputable def c3964M : Machine 4 := unpackMachine4 479780477
noncomputable def c3964tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc0f4f03d030c400f13cfc7f0cc3c0c43f30000c3f0300c033f031
noncomputable def c3964tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f00303c0fc00e00f38f003033f4c0320fcf4f0fdfc3f430f2
noncomputable def c3964t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258109) c3964tl c3964tr
noncomputable def c3964S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0x3c3f00), (unpackWindows 4 3 2 0xfcf0c0), c3964t⟩
theorem c3964tl_closed : every (GhostNGram.checkLocal c3964M c3964S 2) c3964tl.values = true := by
  decide +kernel
theorem c3964tr_closed : every (GhostNGram.checkLocal c3964M c3964S 2) c3964tr.values = true := by
  decide +kernel
theorem c3964t_closed : every (GhostNGram.checkLocal c3964M c3964S 2) c3964t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258109) c3964tl c3964tr (by decide +kernel) c3964tl_closed c3964tr_closed
noncomputable def c3964 : VerifiedNonhalting4 := ⟨c3964M,
  GhostNGram.check_neverHalts c3964M c3964S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3964t_closed)⟩
noncomputable def c3965M : Machine 4 := unpackMachine4 479812477
noncomputable def c3965tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf40fd03c4fcc00c43f13c303f03030f3000c0c3003c0ccc
noncomputable def c3965tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3033c0f3cec3383ce300cff2c038cf2cccb0f2cfcb30e
noncomputable def c3965t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c3965tl c3965tr
noncomputable def c3965S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3965t⟩
theorem c3965tl_closed : every (GhostNGram.checkLocal c3965M c3965S 1) c3965tl.values = true := by
  decide +kernel
theorem c3965tr_closed : every (GhostNGram.checkLocal c3965M c3965S 1) c3965tr.values = true := by
  decide +kernel
theorem c3965t_closed : every (GhostNGram.checkLocal c3965M c3965S 1) c3965t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c3965tl c3965tr (by decide +kernel) c3965tl_closed c3965tr_closed
noncomputable def c3965 : VerifiedNonhalting4 := ⟨c3965M,
  GhostNGram.check_neverHalts c3965M c3965S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3965t_closed)⟩
noncomputable def c3966M : Machine 4 := unpackMachine4 479820477
noncomputable def c3966tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfdc0c83f100c40f100f4f0c3330f3000c0c303030fcc
noncomputable def c3966tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0cf030f3b3ce300f00ecc3b3f2c3c8cf23fcb0ce
noncomputable def c3966t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c3966tl c3966tr
noncomputable def c3966S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3966t⟩
theorem c3966tl_closed : every (GhostNGram.checkLocal c3966M c3966S 1) c3966tl.values = true := by
  decide +kernel
theorem c3966tr_closed : every (GhostNGram.checkLocal c3966M c3966S 1) c3966tr.values = true := by
  decide +kernel
theorem c3966t_closed : every (GhostNGram.checkLocal c3966M c3966S 1) c3966t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c3966tl c3966tr (by decide +kernel) c3966tl_closed c3966tr_closed
noncomputable def c3966 : VerifiedNonhalting4 := ⟨c3966M,
  GhostNGram.check_neverHalts c3966M c3966S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3966t_closed)⟩
noncomputable def c3967M : Machine 4 := unpackMachine4 479828477
noncomputable def c3967tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f403103c4c0c00c0c303cc0f0c
noncomputable def c3967tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0cff20f383f2cccb0f233cb3f2
noncomputable def c3967t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c3967tl c3967tr
noncomputable def c3967S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3967t⟩
theorem c3967tl_closed : every (GhostNGram.checkLocal c3967M c3967S 1) c3967tl.values = true := by
  decide +kernel
theorem c3967tr_closed : every (GhostNGram.checkLocal c3967M c3967S 1) c3967tr.values = true := by
  decide +kernel
theorem c3967t_closed : every (GhostNGram.checkLocal c3967M c3967S 1) c3967t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c3967tl c3967tr (by decide +kernel) c3967tl_closed c3967tr_closed
noncomputable def c3967 : VerifiedNonhalting4 := ⟨c3967M,
  GhostNGram.check_neverHalts c3967M c3967S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3967t_closed)⟩
noncomputable def c3968M : Machine 4 := unpackMachine4 479836477
noncomputable def c3968tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c4f0c00c433133c0ff000c0c303cc0c0c
noncomputable def c3968tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0cff20f38303c3c8cf20ff7032cccb3f2
noncomputable def c3968t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c3968tl c3968tr
noncomputable def c3968S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3968t⟩
theorem c3968tl_closed : every (GhostNGram.checkLocal c3968M c3968S 1) c3968tl.values = true := by
  decide +kernel
theorem c3968tr_closed : every (GhostNGram.checkLocal c3968M c3968S 1) c3968tr.values = true := by
  decide +kernel
theorem c3968t_closed : every (GhostNGram.checkLocal c3968M c3968S 1) c3968t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c3968tl c3968tr (by decide +kernel) c3968tl_closed c3968tr_closed
noncomputable def c3968 : VerifiedNonhalting4 := ⟨c3968M,
  GhostNGram.check_neverHalts c3968M c3968S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3968t_closed)⟩
noncomputable def c3969M : Machine 4 := unpackMachine4 543684477
noncomputable def c3969t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3033fc83ce0fcb0f233cb3f2ccc8032c0c8f0c00c0c0c03c40f2
noncomputable def c3969S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3969t⟩
theorem c3969t_closed : every (GhostNGram.checkLocal c3969M c3969S 1) c3969t.values = true := by
  decide +kernel
noncomputable def c3969 : VerifiedNonhalting4 := ⟨c3969M,
  GhostNGram.check_neverHalts c3969M c3969S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3969t_closed)⟩
noncomputable def c3970M : Machine 4 := unpackMachine4 607684477
noncomputable def c3970t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30c0cff233cb3f20f3b032ccc8f0c00c0c0c03c70f2
noncomputable def c3970S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3970t⟩
theorem c3970t_closed : every (GhostNGram.checkLocal c3970M c3970S 1) c3970t.values = true := by
  decide +kernel
noncomputable def c3970 : VerifiedNonhalting4 := ⟨c3970M,
  GhostNGram.check_neverHalts c3970M c3970S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3970t_closed)⟩
noncomputable def c3971M : Machine 4 := unpackMachine4 735692477
noncomputable def c3971tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3340cc0f300f13fc000c00c0c3033c0c0c
noncomputable def c3971tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xccc0ce0f3803333c83f200cb03203c800e
noncomputable def c3971t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c3971tl c3971tr
noncomputable def c3971S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3971t⟩
theorem c3971tl_closed : every (GhostNGram.checkLocal c3971M c3971S 1) c3971tl.values = true := by
  decide +kernel
theorem c3971tr_closed : every (GhostNGram.checkLocal c3971M c3971S 1) c3971tr.values = true := by
  decide +kernel
theorem c3971t_closed : every (GhostNGram.checkLocal c3971M c3971S 1) c3971t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c3971tl c3971tr (by decide +kernel) c3971tl_closed c3971tr_closed
noncomputable def c3971 : VerifiedNonhalting4 := ⟨c3971M,
  GhostNGram.check_neverHalts c3971M c3971S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3971t_closed)⟩
noncomputable def c3972M : Machine 4 := unpackMachine4 735700477
noncomputable def c3972t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf38333c0c80cd0f34cf203c4c0c00c4cf000c0c303fc000d
noncomputable def c3972S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3972t⟩
theorem c3972t_closed : every (GhostNGram.checkLocal c3972M c3972S 1) c3972t.values = true := by
  decide +kernel
noncomputable def c3972 : VerifiedNonhalting4 := ⟨c3972M,
  GhostNGram.check_neverHalts c3972M c3972S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3972t_closed)⟩
noncomputable def c3973M : Machine 4 := unpackMachine4 735708477
noncomputable def c3973t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ce0ccf03233c80ce30300f100c0cf03fc03cd
noncomputable def c3973S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3973t⟩
theorem c3973t_closed : every (GhostNGram.checkLocal c3973M c3973S 1) c3973t.values = true := by
  decide +kernel
noncomputable def c3973 : VerifiedNonhalting4 := ⟨c3973M,
  GhostNGram.check_neverHalts c3973M c3973S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3973t_closed)⟩
noncomputable def c3974M : Machine 4 := unpackMachine4 735732477
noncomputable def c3974t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcccff20f38cf2cccb0f2cfc83cd3c300f13fc00300cc0cf03033032
noncomputable def c3974S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3974t⟩
theorem c3974t_closed : every (GhostNGram.checkLocal c3974M c3974S 1) c3974t.values = true := by
  decide +kernel
noncomputable def c3974 : VerifiedNonhalting4 := ⟨c3974M,
  GhostNGram.check_neverHalts c3974M c3974S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3974t_closed)⟩
noncomputable def c3975M : Machine 4 := unpackMachine4 735740477
noncomputable def c3975t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ce0ccc3cdc0c8cf2303033100c0cf03fc00f1
noncomputable def c3975S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3975t⟩
theorem c3975t_closed : every (GhostNGram.checkLocal c3975M c3975S 1) c3975t.values = true := by
  decide +kernel
noncomputable def c3975 : VerifiedNonhalting4 := ⟨c3975M,
  GhostNGram.check_neverHalts c3975M c3975S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3975t_closed)⟩
noncomputable def c3976M : Machine 4 := unpackMachine4 735748477
noncomputable def c3976tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33203c43cdc0c8c0c00c0cf03fc0f0c
noncomputable def c3976tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcccff20f383f203cb0f233cb3f2
noncomputable def c3976t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c3976tl c3976tr
noncomputable def c3976S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3976t⟩
theorem c3976tl_closed : every (GhostNGram.checkLocal c3976M c3976S 1) c3976tl.values = true := by
  decide +kernel
theorem c3976tr_closed : every (GhostNGram.checkLocal c3976M c3976S 1) c3976tr.values = true := by
  decide +kernel
theorem c3976t_closed : every (GhostNGram.checkLocal c3976M c3976S 1) c3976t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c3976tl c3976tr (by decide +kernel) c3976tl_closed c3976tr_closed
noncomputable def c3976 : VerifiedNonhalting4 := ⟨c3976M,
  GhostNGram.check_neverHalts c3976M c3976S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3976t_closed)⟩
noncomputable def c3977M : Machine 4 := unpackMachine4 735756477
noncomputable def c3977t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xccf03233c83ce30300f100c0cf03fc03cd
noncomputable def c3977S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3977t⟩
theorem c3977t_closed : every (GhostNGram.checkLocal c3977M c3977S 1) c3977t.values = true := by
  decide +kernel
noncomputable def c3977 : VerifiedNonhalting4 := ⟨c3977M,
  GhostNGram.check_neverHalts c3977M c3977S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3977t_closed)⟩
noncomputable def c3978M : Machine 4 := unpackMachine4 735780477
noncomputable def c3978t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xf330c3c803ce03ff7f0fd0cff4c032fc0f7f031003c433f0000c3f0300c030f0fd
noncomputable def c3978S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c3978t⟩
theorem c3978t_closed : every (GhostNGram.checkLocal c3978M c3978S 2) c3978t.values = true := by
  decide +kernel
noncomputable def c3978 : VerifiedNonhalting4 := ⟨c3978M,
  GhostNGram.check_neverHalts c3978M c3978S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3978t_closed)⟩
noncomputable def c3979M : Machine 4 := unpackMachine4 735812477
noncomputable def c3979tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf10fc43cc3030ccc3f303f03fc0cf000c3c30f3c3ff0
noncomputable def c3979tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcccf330f3b3ce30cf00e033b0320ff4ffd33cb0ce
noncomputable def c3979t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c3979tl c3979tr
noncomputable def c3979S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3979t⟩
theorem c3979tl_closed : every (GhostNGram.checkLocal c3979M c3979S 1) c3979tl.values = true := by
  decide +kernel
theorem c3979tr_closed : every (GhostNGram.checkLocal c3979M c3979S 1) c3979tr.values = true := by
  decide +kernel
theorem c3979t_closed : every (GhostNGram.checkLocal c3979M c3979S 1) c3979t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c3979tl c3979tr (by decide +kernel) c3979tl_closed c3979tr_closed
noncomputable def c3979 : VerifiedNonhalting4 := ⟨c3979M,
  GhostNGram.check_neverHalts c3979M c3979S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3979t_closed)⟩
noncomputable def c3980M : Machine 4 := unpackMachine4 735820477
noncomputable def c3980tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf10fc4c0c3330fccf3c0ff000c3c3033c3ff0
noncomputable def c3980tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3333ccc3cecf38c3333cb00e0ff4ffdc0cb0ce
noncomputable def c3980t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c3980tl c3980tr
noncomputable def c3980S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3980t⟩
theorem c3980tl_closed : every (GhostNGram.checkLocal c3980M c3980S 1) c3980tl.values = true := by
  decide +kernel
theorem c3980tr_closed : every (GhostNGram.checkLocal c3980M c3980S 1) c3980tr.values = true := by
  decide +kernel
theorem c3980t_closed : every (GhostNGram.checkLocal c3980M c3980S 1) c3980t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c3980tl c3980tr (by decide +kernel) c3980tl_closed c3980tr_closed
noncomputable def c3980 : VerifiedNonhalting4 := ⟨c3980M,
  GhostNGram.check_neverHalts c3980M c3980S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3980t_closed)⟩
noncomputable def c3981M : Machine 4 := unpackMachine4 735828477
noncomputable def c3981t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ce0ccf03233c83f230300f100c0cf03fc03fd
noncomputable def c3981S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3981t⟩
theorem c3981t_closed : every (GhostNGram.checkLocal c3981M c3981S 1) c3981t.values = true := by
  decide +kernel
noncomputable def c3981 : VerifiedNonhalting4 := ⟨c3981M,
  GhostNGram.check_neverHalts c3981M c3981S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3981t_closed)⟩
noncomputable def c3982M : Machine 4 := unpackMachine4 799700477
noncomputable def c3982tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc00c7f0cc000c4300c000c03030fc0c0f0cc
noncomputable def c3982tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x334000df003733f1003c700f10cfc7f3f1
noncomputable def c3982tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258097) c3982tll c3982tlr
noncomputable def c3982tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xffccfcf333fccc0f333c0cff033c3ccf03cef003803ce0c3c8f0cdfc334c032cc3cbc3ce
noncomputable def c3982t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196813) c3982tl c3982tr
noncomputable def c3982S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0x3f3f30fcc00), c3982t⟩
theorem c3982tll_closed : every (GhostNGram.checkLocal c3982M c3982S 2) c3982tll.values = true := by
  decide +kernel
theorem c3982tlr_closed : every (GhostNGram.checkLocal c3982M c3982S 2) c3982tlr.values = true := by
  decide +kernel
theorem c3982tl_closed : every (GhostNGram.checkLocal c3982M c3982S 2) c3982tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258097) c3982tll c3982tlr (by decide +kernel) c3982tll_closed c3982tlr_closed
theorem c3982tr_closed : every (GhostNGram.checkLocal c3982M c3982S 2) c3982tr.values = true := by
  decide +kernel
theorem c3982t_closed : every (GhostNGram.checkLocal c3982M c3982S 2) c3982t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196813) c3982tl c3982tr (by decide +kernel) c3982tl_closed c3982tr_closed
noncomputable def c3982 : VerifiedNonhalting4 := ⟨c3982M,
  GhostNGram.check_neverHalts c3982M c3982S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3982t_closed)⟩
noncomputable def c3983M : Machine 4 := unpackMachine4 799708477
noncomputable def c3983t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3cccf033fc0cfc00e300c830f200f38f0cd003c433f13c3300030fc0c0300cfc0c7f0cd
noncomputable def c3983S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c3983t⟩
theorem c3983t_closed : every (GhostNGram.checkLocal c3983M c3983S 2) c3983t.values = true := by
  decide +kernel
noncomputable def c3983 : VerifiedNonhalting4 := ⟨c3983M,
  GhostNGram.check_neverHalts c3983M c3983S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3983t_closed)⟩
noncomputable def c3984M : Machine 4 := unpackMachine4 799740477
noncomputable def c3984tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x721c2810001c85605400042b0281000b0e42bc0000000328100015ac0a04002f215ac0000b0ad6b00002800050c000000006036fd80001800276001ecd0002d6b5ac0
noncomputable def c3984tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x1db248302760061f6d3bb0000c1e01540000e0800000ed916000a001daa93b78000de14ede000e1b409d8070e3d00015ad60540004390e25001203b77240048e1c86d
noncomputable def c3984t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 69949461) c3984tl c3984tr
noncomputable def c3984S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x70e56b5856bc8561c8007001da001c0018000), (unpackWindows 5 3 5 0x13b4ede00240028000), c3984t⟩
theorem c3984tl_closed : every (GhostNGram.checkLocal c3984M c3984S 2) c3984tl.values = true := by
  decide +kernel
theorem c3984tr_closed : every (GhostNGram.checkLocal c3984M c3984S 2) c3984tr.values = true := by
  decide +kernel
theorem c3984t_closed : every (GhostNGram.checkLocal c3984M c3984S 2) c3984t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 69949461) c3984tl c3984tr (by decide +kernel) c3984tl_closed c3984tr_closed
noncomputable def c3984 : VerifiedNonhalting4 := ⟨c3984M,
  GhostNGram.check_neverHalts c3984M c3984S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3984t_closed)⟩
noncomputable def c3985M : Machine 4 := unpackMachine4 799780477
noncomputable def c3985tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc0f400f10cfc4f0cc000c3f0300c033f031
noncomputable def c3985tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3cccf033fc0cfc00efc3f4c0320c3c803ce
noncomputable def c3985t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61693) c3985tl c3985tr
noncomputable def c3985S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c3985t⟩
theorem c3985tl_closed : every (GhostNGram.checkLocal c3985M c3985S 2) c3985tl.values = true := by
  decide +kernel
theorem c3985tr_closed : every (GhostNGram.checkLocal c3985M c3985S 2) c3985tr.values = true := by
  decide +kernel
theorem c3985t_closed : every (GhostNGram.checkLocal c3985M c3985S 2) c3985t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61693) c3985tl c3985tr (by decide +kernel) c3985tl_closed c3985tr_closed
noncomputable def c3985 : VerifiedNonhalting4 := ⟨c3985M,
  GhostNGram.check_neverHalts c3985M c3985S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3985t_closed)⟩
noncomputable def c3986M : Machine 4 := unpackMachine4 863684477
noncomputable def c3986t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcccff20f3b03200c0c0c03c4cf2
noncomputable def c3986S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3986t⟩
theorem c3986t_closed : every (GhostNGram.checkLocal c3986M c3986S 1) c3986t.values = true := by
  decide +kernel
noncomputable def c3986 : VerifiedNonhalting4 := ⟨c3986M,
  GhostNGram.check_neverHalts c3986M c3986S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3986t_closed)⟩
noncomputable def c3987M : Machine 4 := unpackMachine4 8607684477
noncomputable def c3987t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff3fc0ff33ccf30f383333fcf3f2c3c8cf203c40303030f0cc0c8ff2
noncomputable def c3987S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3987t⟩
theorem c3987t_closed : every (GhostNGram.checkLocal c3987M c3987S 1) c3987t.values = true := by
  decide +kernel
noncomputable def c3987 : VerifiedNonhalting4 := ⟨c3987M,
  GhostNGram.check_neverHalts c3987M c3987S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3987t_closed)⟩
noncomputable def c3988M : Machine 4 := unpackMachine4 21407684477
noncomputable def c3988tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf10fc7ccc3f33fcc3c300cc00c00f03030ccc
noncomputable def c3988tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3bff2003b00ef3cb3f2cccb0f233c8ff2
noncomputable def c3988tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c3988tll c3988tlr
noncomputable def c3988trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cccc33f0cc3333f3bfcec3383cecf38033
noncomputable def c3988trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffcf3ffcffcffffcfc3f33cfcf33fcc33f
noncomputable def c3988tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16179) c3988trl c3988trr
noncomputable def c3988t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13070) c3988tl c3988tr
noncomputable def c3988S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c3988t⟩
theorem c3988tll_closed : every (GhostNGram.checkLocal c3988M c3988S 1) c3988tll.values = true := by
  decide +kernel
theorem c3988tlr_closed : every (GhostNGram.checkLocal c3988M c3988S 1) c3988tlr.values = true := by
  decide +kernel
theorem c3988tl_closed : every (GhostNGram.checkLocal c3988M c3988S 1) c3988tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c3988tll c3988tlr (by decide +kernel) c3988tll_closed c3988tlr_closed
theorem c3988trl_closed : every (GhostNGram.checkLocal c3988M c3988S 1) c3988trl.values = true := by
  decide +kernel
theorem c3988trr_closed : every (GhostNGram.checkLocal c3988M c3988S 1) c3988trr.values = true := by
  decide +kernel
theorem c3988tr_closed : every (GhostNGram.checkLocal c3988M c3988S 1) c3988tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16179) c3988trl c3988trr (by decide +kernel) c3988trl_closed c3988trr_closed
theorem c3988t_closed : every (GhostNGram.checkLocal c3988M c3988S 1) c3988t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13070) c3988tl c3988tr (by decide +kernel) c3988tl_closed c3988tr_closed
noncomputable def c3988 : VerifiedNonhalting4 := ⟨c3988M,
  GhostNGram.check_neverHalts c3988M c3988S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3988t_closed)⟩
noncomputable def c3989M : Machine 4 := unpackMachine4 1055684477
noncomputable def c3989tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30f233cb03203c43f1ccc80cc3330c0c00c00f03c30fcc
noncomputable def c3989tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcccf33cf3803330cf30ec33b00e3fc800e0c383ce
noncomputable def c3989t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c3989tl c3989tr
noncomputable def c3989S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3989t⟩
theorem c3989tl_closed : every (GhostNGram.checkLocal c3989M c3989S 1) c3989tl.values = true := by
  decide +kernel
theorem c3989tr_closed : every (GhostNGram.checkLocal c3989M c3989S 1) c3989tr.values = true := by
  decide +kernel
theorem c3989t_closed : every (GhostNGram.checkLocal c3989M c3989S 1) c3989t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c3989tl c3989tr (by decide +kernel) c3989tl_closed c3989tr_closed
noncomputable def c3989 : VerifiedNonhalting4 := ⟨c3989M,
  GhostNGram.check_neverHalts c3989M c3989S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3989t_closed)⟩
noncomputable def c3990M : Machine 4 := unpackMachine4 1119684477
noncomputable def c3990t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3833333cb3f23fcb032ccc8f0c00c0c0c03c70f2
noncomputable def c3990S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3990t⟩
theorem c3990t_closed : every (GhostNGram.checkLocal c3990M c3990S 1) c3990t.values = true := by
  decide +kernel
noncomputable def c3990 : VerifiedNonhalting4 := ⟨c3990M,
  GhostNGram.check_neverHalts c3990M c3990S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3990t_closed)⟩
noncomputable def c3991M : Machine 4 := unpackMachine4 1183684477
noncomputable def c3991t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf38333cfc8cf20fc8ff203cb032ccc8f0c00c0c0c03c70f2
noncomputable def c3991S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3991t⟩
theorem c3991t_closed : every (GhostNGram.checkLocal c3991M c3991S 1) c3991t.values = true := by
  decide +kernel
noncomputable def c3991 : VerifiedNonhalting4 := ⟨c3991M,
  GhostNGram.check_neverHalts c3991M c3991S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3991t_closed)⟩
noncomputable def c3992M : Machine 4 := unpackMachine4 1247684477
noncomputable def c3992t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cc3f30f3b3f23fc8333c3cb032ccc8f0c00c0c0c03c4cf2
noncomputable def c3992S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3992t⟩
theorem c3992t_closed : every (GhostNGram.checkLocal c3992M c3992S 1) c3992t.values = true := by
  decide +kernel
noncomputable def c3992 : VerifiedNonhalting4 := ⟨c3992M,
  GhostNGram.check_neverHalts c3992M c3992S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3992t_closed)⟩
noncomputable def c3993M : Machine 4 := unpackMachine4 2598116477
noncomputable def c3993t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf0ffb3fe33cb0cdc0cb03ec3c403103c4c0c00c0c3033300cd
noncomputable def c3993S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c3993t⟩
theorem c3993t_closed : every (GhostNGram.checkLocal c3993M c3993S 1) c3993t.values = true := by
  decide +kernel
noncomputable def c3993 : VerifiedNonhalting4 := ⟨c3993M,
  GhostNGram.check_neverHalts c3993M c3993S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3993t_closed)⟩
noncomputable def c3994M : Machine 4 := unpackMachine4 15398116477
noncomputable def c3994tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcd30c40f1c3c4c0c00c0c30f0c0ccc
noncomputable def c3994tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0ff3fe00ff03e333703233c83fe
noncomputable def c3994t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c3994tl c3994tr
noncomputable def c3994S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c3994t⟩
theorem c3994tl_closed : every (GhostNGram.checkLocal c3994M c3994S 1) c3994tl.values = true := by
  decide +kernel
theorem c3994tr_closed : every (GhostNGram.checkLocal c3994M c3994S 1) c3994tr.values = true := by
  decide +kernel
theorem c3994t_closed : every (GhostNGram.checkLocal c3994M c3994S 1) c3994t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c3994tl c3994tr (by decide +kernel) c3994tl_closed c3994tr_closed
noncomputable def c3994 : VerifiedNonhalting4 := ⟨c3994M,
  GhostNGram.check_neverHalts c3994M c3994S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3994t_closed)⟩
noncomputable def c3995M : Machine 4 := unpackMachine4 102156477
noncomputable def c3995tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xff1ffc43f103c70f1cfc4c0c33300f000c0c30c3c3ccc
noncomputable def c3995tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf03fc0c3033ffbffecc0f03e0ff8cf2c337032f3cb3fe
noncomputable def c3995t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c3995tl c3995tr
noncomputable def c3995S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3995t⟩
theorem c3995tl_closed : every (GhostNGram.checkLocal c3995M c3995S 1) c3995tl.values = true := by
  decide +kernel
theorem c3995tr_closed : every (GhostNGram.checkLocal c3995M c3995S 1) c3995tr.values = true := by
  decide +kernel
theorem c3995t_closed : every (GhostNGram.checkLocal c3995M c3995S 1) c3995t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c3995tl c3995tr (by decide +kernel) c3995tl_closed c3995tr_closed
noncomputable def c3995 : VerifiedNonhalting4 := ⟨c3995M,
  GhostNGram.check_neverHalts c3995M c3995S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3995t_closed)⟩
noncomputable def c3996M : Machine 4 := unpackMachine4 166156477
noncomputable def c3996t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3c0c303cc0c3fe33cb03ecffb0cdc3c40cd333003030c0c0c03c7032
noncomputable def c3996S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c3996t⟩
theorem c3996t_closed : every (GhostNGram.checkLocal c3996M c3996S 1) c3996t.values = true := by
  decide +kernel
noncomputable def c3996 : VerifiedNonhalting4 := ⟨c3996M,
  GhostNGram.check_neverHalts c3996M c3996S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3996t_closed)⟩
noncomputable def c3997M : Machine 4 := unpackMachine4 230156477
noncomputable def c3997tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x303203cb0f103370cd3330fcc00c0c3030300f1
noncomputable def c3997tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33033c0c3fecff83033fcb03e33c83f2cfcb0fe
noncomputable def c3997t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c3997tl c3997tr
noncomputable def c3997S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c3997t⟩
theorem c3997tl_closed : every (GhostNGram.checkLocal c3997M c3997S 1) c3997tl.values = true := by
  decide +kernel
theorem c3997tr_closed : every (GhostNGram.checkLocal c3997M c3997S 1) c3997tr.values = true := by
  decide +kernel
theorem c3997t_closed : every (GhostNGram.checkLocal c3997M c3997S 1) c3997t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c3997tl c3997tr (by decide +kernel) c3997tl_closed c3997tr_closed
noncomputable def c3997 : VerifiedNonhalting4 := ⟨c3997M,
  GhostNGram.check_neverHalts c3997M c3997S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3997t_closed)⟩
noncomputable def c3998M : Machine 4 := unpackMachine4 422156477
noncomputable def c3998tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc0cd30f343ccc0303030cc003c733f0cffc330f0000c33030cf3c0300c
noncomputable def c3998tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33030fc0ccf3e300f8c33e00ff80cf200fc80f32300c803320c3c80ff2
noncomputable def c3998t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53197) c3998tl c3998tr
noncomputable def c3998S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0x3300), c3998t⟩
theorem c3998tl_closed : every (GhostNGram.checkLocal c3998M c3998S 2) c3998tl.values = true := by
  decide +kernel
theorem c3998tr_closed : every (GhostNGram.checkLocal c3998M c3998S 2) c3998tr.values = true := by
  decide +kernel
theorem c3998t_closed : every (GhostNGram.checkLocal c3998M c3998S 2) c3998t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53197) c3998tl c3998tr (by decide +kernel) c3998tl_closed c3998tr_closed
noncomputable def c3998 : VerifiedNonhalting4 := ⟨c3998M,
  GhostNGram.check_neverHalts c3998M c3998S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3998t_closed)⟩
noncomputable def c3999M : Machine 4 := unpackMachine4 486156477
noncomputable def c3999tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcc3c333300fcc33f300f0c33c30000c03030cc0c03330
noncomputable def c3999tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x30340031030c400f10f03030ccccfc33ff00c0303ccc
noncomputable def c3999tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212208) c3999tll c3999tlr
noncomputable def c3999trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc3c8cc3230cc8cf3230f34cfcd303340ccd33334c032
noncomputable def c3999trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f030000c03030cc0ccf3e300f8cc3e30cf803fe
noncomputable def c3999tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15602) c3999trl c3999trr
noncomputable def c3999t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 205) c3999tl c3999tr
noncomputable def c3999S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c3999t⟩
theorem c3999tll_closed : every (GhostNGram.checkLocal c3999M c3999S 2) c3999tll.values = true := by
  decide +kernel
theorem c3999tlr_closed : every (GhostNGram.checkLocal c3999M c3999S 2) c3999tlr.values = true := by
  decide +kernel
theorem c3999tl_closed : every (GhostNGram.checkLocal c3999M c3999S 2) c3999tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212208) c3999tll c3999tlr (by decide +kernel) c3999tll_closed c3999tlr_closed
theorem c3999trl_closed : every (GhostNGram.checkLocal c3999M c3999S 2) c3999trl.values = true := by
  decide +kernel
theorem c3999trr_closed : every (GhostNGram.checkLocal c3999M c3999S 2) c3999trr.values = true := by
  decide +kernel
theorem c3999tr_closed : every (GhostNGram.checkLocal c3999M c3999S 2) c3999tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15602) c3999trl c3999trr (by decide +kernel) c3999trl_closed c3999trr_closed
theorem c3999t_closed : every (GhostNGram.checkLocal c3999M c3999S 2) c3999t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 205) c3999tl c3999tr (by decide +kernel) c3999tl_closed c3999tr_closed
noncomputable def c3999 : VerifiedNonhalting4 := ⟨c3999M,
  GhostNGram.check_neverHalts c3999M c3999S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3999t_closed)⟩
noncomputable def c4000M : Machine 4 := unpackMachine4 550156477
noncomputable def c4000tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3330c0c3c30cf000c0c303cc0ff0
noncomputable def c4000tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0cb3cd00cb0cd03c70f103343cd
noncomputable def c4000tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4044) c4000tll c4000tlr
noncomputable def c4000trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfb3f23fc8cf2ccc80f2c3c83f2
noncomputable def c4000trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c0c303cc0c3feccf80fec3fb3fe
noncomputable def c4000tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12350) c4000trl c4000trr
noncomputable def c4000t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c4000tl c4000tr
noncomputable def c4000S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c4000t⟩
theorem c4000tll_closed : every (GhostNGram.checkLocal c4000M c4000S 1) c4000tll.values = true := by
  decide +kernel
theorem c4000tlr_closed : every (GhostNGram.checkLocal c4000M c4000S 1) c4000tlr.values = true := by
  decide +kernel
theorem c4000tl_closed : every (GhostNGram.checkLocal c4000M c4000S 1) c4000tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4044) c4000tll c4000tlr (by decide +kernel) c4000tll_closed c4000tlr_closed
theorem c4000trl_closed : every (GhostNGram.checkLocal c4000M c4000S 1) c4000trl.values = true := by
  decide +kernel
theorem c4000trr_closed : every (GhostNGram.checkLocal c4000M c4000S 1) c4000trr.values = true := by
  decide +kernel
theorem c4000tr_closed : every (GhostNGram.checkLocal c4000M c4000S 1) c4000tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12350) c4000trl c4000trr (by decide +kernel) c4000trl_closed c4000trr_closed
theorem c4000t_closed : every (GhostNGram.checkLocal c4000M c4000S 1) c4000t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c4000tl c4000tr (by decide +kernel) c4000tl_closed c4000tr_closed
noncomputable def c4000 : VerifiedNonhalting4 := ⟨c4000M,
  GhostNGram.check_neverHalts c4000M c4000S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4000t_closed)⟩
noncomputable def c4001M : Machine 4 := unpackMachine4 806156477
noncomputable def c4001tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3370cdc3c4cf1f3c4cccf330c0c00c0c30f0300f1
noncomputable def c4001tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf33fccfffe0ccf3330ffb3fe33cbcf2c0f8ffe
noncomputable def c4001t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c4001tl c4001tr
noncomputable def c4001S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4001t⟩
theorem c4001tl_closed : every (GhostNGram.checkLocal c4001M c4001S 1) c4001tl.values = true := by
  decide +kernel
theorem c4001tr_closed : every (GhostNGram.checkLocal c4001M c4001S 1) c4001tr.values = true := by
  decide +kernel
theorem c4001t_closed : every (GhostNGram.checkLocal c4001M c4001S 1) c4001t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c4001tl c4001tr (by decide +kernel) c4001tl_closed c4001tr_closed
noncomputable def c4001 : VerifiedNonhalting4 := ⟨c4001M,
  GhostNGram.check_neverHalts c4001M c4001S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4001t_closed)⟩
noncomputable def c4002M : Machine 4 := unpackMachine4 870156477
noncomputable def c4002tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0cb0f103370cd3333ccc00c0c3030300f1
noncomputable def c4002tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfccc333ccccf33cff8ffef3cb03e0ffbffe
noncomputable def c4002t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c4002tl c4002tr
noncomputable def c4002S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4002t⟩
theorem c4002tl_closed : every (GhostNGram.checkLocal c4002M c4002S 1) c4002tl.values = true := by
  decide +kernel
theorem c4002tr_closed : every (GhostNGram.checkLocal c4002M c4002S 1) c4002tr.values = true := by
  decide +kernel
theorem c4002t_closed : every (GhostNGram.checkLocal c4002M c4002S 1) c4002t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c4002tl c4002tr (by decide +kernel) c4002tl_closed c4002tr_closed
noncomputable def c4002 : VerifiedNonhalting4 := ⟨c4002M,
  GhostNGram.check_neverHalts c4002M c4002S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4002t_closed)⟩
noncomputable def c4003M : Machine 4 := unpackMachine4 1062156477
noncomputable def c4003tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3c40ccc0f330300c0ffc33ff00c33033f00f3c33cf0cc3c00030cc0c030f0033c333f0
noncomputable def c4003tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfccc333303ccccf3e30cf80f3e00ff8c03e300c830f203f34c0cd00f34c3cd33f34033e
noncomputable def c4003t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1009) c4003tl c4003tr
noncomputable def c4003S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0x3300), c4003t⟩
theorem c4003tl_closed : every (GhostNGram.checkLocal c4003M c4003S 2) c4003tl.values = true := by
  decide +kernel
theorem c4003tr_closed : every (GhostNGram.checkLocal c4003M c4003S 2) c4003tr.values = true := by
  decide +kernel
theorem c4003t_closed : every (GhostNGram.checkLocal c4003M c4003S 2) c4003t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1009) c4003tl c4003tr (by decide +kernel) c4003tl_closed c4003tr_closed
noncomputable def c4003 : VerifiedNonhalting4 := ⟨c4003M,
  GhostNGram.check_neverHalts c4003M c4003S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4003t_closed)⟩
noncomputable def c4004M : Machine 4 := unpackMachine4 1126156477
noncomputable def c4004tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33f0c0c333330ccc030330c0fc3333f0cffc330f0000c33030cf3c0300c
noncomputable def c4004tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x33334c3cd033c4c0cd033343fcccff3033cc0f3333cccccf3000f1
noncomputable def c4004tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209100) c4004tll c4004tlr
noncomputable def c4004trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcffc8c03eccfc8cff20ffc8ccf230fc830f2300c8c0f2cc3c833f2
noncomputable def c4004trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfccf3f3300ccc3333cccccc3fe03ff8ccfe33cf8c0fe00ff8cffe
noncomputable def c4004tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49982) c4004trl c4004trr
noncomputable def c4004t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53197) c4004tl c4004tr
noncomputable def c4004S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 4 3 2 0xcc3300), c4004t⟩
theorem c4004tll_closed : every (GhostNGram.checkLocal c4004M c4004S 2) c4004tll.values = true := by
  decide +kernel
theorem c4004tlr_closed : every (GhostNGram.checkLocal c4004M c4004S 2) c4004tlr.values = true := by
  decide +kernel
theorem c4004tl_closed : every (GhostNGram.checkLocal c4004M c4004S 2) c4004tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209100) c4004tll c4004tlr (by decide +kernel) c4004tll_closed c4004tlr_closed
theorem c4004trl_closed : every (GhostNGram.checkLocal c4004M c4004S 2) c4004trl.values = true := by
  decide +kernel
theorem c4004trr_closed : every (GhostNGram.checkLocal c4004M c4004S 2) c4004trr.values = true := by
  decide +kernel
theorem c4004tr_closed : every (GhostNGram.checkLocal c4004M c4004S 2) c4004tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49982) c4004trl c4004trr (by decide +kernel) c4004trl_closed c4004trr_closed
theorem c4004t_closed : every (GhostNGram.checkLocal c4004M c4004S 2) c4004t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53197) c4004tl c4004tr (by decide +kernel) c4004tl_closed c4004tr_closed
noncomputable def c4004 : VerifiedNonhalting4 := ⟨c4004M,
  GhostNGram.check_neverHalts c4004M c4004S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4004t_closed)⟩
noncomputable def c4005M : Machine 4 := unpackMachine4 1190156477
noncomputable def c4005tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0c83cdcf340cd03c70f1c334ccc3030f0c33c003030c0f303fc0fcc
noncomputable def c4005tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf330ccf3330ff80fec3fb3fec0fb3f23fc8cf203cb0f20fcb33e
noncomputable def c4005t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c4005tl c4005tr
noncomputable def c4005S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c4005t⟩
theorem c4005tl_closed : every (GhostNGram.checkLocal c4005M c4005S 1) c4005tl.values = true := by
  decide +kernel
theorem c4005tr_closed : every (GhostNGram.checkLocal c4005M c4005S 1) c4005tr.values = true := by
  decide +kernel
theorem c4005t_closed : every (GhostNGram.checkLocal c4005M c4005S 1) c4005t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c4005tl c4005tr (by decide +kernel) c4005tl_closed c4005tr_closed
noncomputable def c4005 : VerifiedNonhalting4 := ⟨c4005M,
  GhostNGram.check_neverHalts c4005M c4005S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4005t_closed)⟩
noncomputable def c4006M : Machine 4 := unpackMachine4 2598196477
noncomputable def c4006t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc0f0ffb3fe33cb0fdc0cb03ec3c703103c4c0c00c0c3033300fd
noncomputable def c4006S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c4006t⟩
theorem c4006t_closed : every (GhostNGram.checkLocal c4006M c4006S 1) c4006t.values = true := by
  decide +kernel
noncomputable def c4006 : VerifiedNonhalting4 := ⟨c4006M,
  GhostNGram.check_neverHalts c4006M c4006S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4006t_closed)⟩
noncomputable def c4007M : Machine 4 := unpackMachine4 15398196477
noncomputable def c4007tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfdc3f7c3103c70f13030ccc00c0c30f0c3ccc
noncomputable def c4007tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3ff0ff3fe3ffbffef3cb03ef3f703233c83fe
noncomputable def c4007t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c4007tl c4007tr
noncomputable def c4007S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4007t⟩
theorem c4007tl_closed : every (GhostNGram.checkLocal c4007M c4007S 1) c4007tl.values = true := by
  decide +kernel
theorem c4007tr_closed : every (GhostNGram.checkLocal c4007M c4007S 1) c4007tr.values = true := by
  decide +kernel
theorem c4007t_closed : every (GhostNGram.checkLocal c4007M c4007S 1) c4007t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c4007tl c4007tr (by decide +kernel) c4007tl_closed c4007tr_closed
noncomputable def c4007 : VerifiedNonhalting4 := ⟨c4007M,
  GhostNGram.check_neverHalts c4007M c4007S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4007t_closed)⟩
noncomputable def c4008M : Machine 4 := unpackMachine4 102236477
noncomputable def c4008tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfd33300f1c3c40cc00c0c3030330cc
noncomputable def c4008tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfc3cff83c3cf0f03ec0c8cf200f83fe
noncomputable def c4008t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c4008tl c4008tr
noncomputable def c4008S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c4008t⟩
theorem c4008tl_closed : every (GhostNGram.checkLocal c4008M c4008S 1) c4008tl.values = true := by
  decide +kernel
theorem c4008tr_closed : every (GhostNGram.checkLocal c4008M c4008S 1) c4008tr.values = true := by
  decide +kernel
theorem c4008t_closed : every (GhostNGram.checkLocal c4008M c4008S 1) c4008t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c4008tl c4008tr (by decide +kernel) c4008tl_closed c4008tr_closed
noncomputable def c4008 : VerifiedNonhalting4 := ⟨c4008M,
  GhostNGram.check_neverHalts c4008M c4008S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4008t_closed)⟩
noncomputable def c4009M : Machine 4 := unpackMachine4 166236477
noncomputable def c4009t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3f0c3c3cf0c3fe33cb03ecffb0fdc3c40fd333003030c0c0c03c7032
noncomputable def c4009S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c4009t⟩
theorem c4009t_closed : every (GhostNGram.checkLocal c4009M c4009S 1) c4009t.values = true := by
  decide +kernel
noncomputable def c4009 : VerifiedNonhalting4 := ⟨c4009M,
  GhostNGram.check_neverHalts c4009M c4009S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4009t_closed)⟩
noncomputable def c4010M : Machine 4 := unpackMachine4 230236477
noncomputable def c4010tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3032c3c40fdc3f4ccc00c0c3030300f1
noncomputable def c4010tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f0c3c3cf0c3fec0f80fec3fb3fe
noncomputable def c4010t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c4010tl c4010tr
noncomputable def c4010S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c4010t⟩
theorem c4010tl_closed : every (GhostNGram.checkLocal c4010M c4010S 1) c4010tl.values = true := by
  decide +kernel
theorem c4010tr_closed : every (GhostNGram.checkLocal c4010M c4010S 1) c4010tr.values = true := by
  decide +kernel
theorem c4010t_closed : every (GhostNGram.checkLocal c4010M c4010S 1) c4010t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c4010tl c4010tr (by decide +kernel) c4010tl_closed c4010tr_closed
noncomputable def c4010 : VerifiedNonhalting4 := ⟨c4010M,
  GhostNGram.check_neverHalts c4010M c4010S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4010t_closed)⟩
noncomputable def c4011M : Machine 4 := unpackMachine4 422236477
noncomputable def c4011t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xff833c303fc830f200fc8c03e303f430cc003c4300c000c3303003c30c032
noncomputable def c4011S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c4011t⟩
theorem c4011t_closed : every (GhostNGram.checkLocal c4011M c4011S 2) c4011t.values = true := by
  decide +kernel
noncomputable def c4011 : VerifiedNonhalting4 := ⟨c4011M,
  GhostNGram.check_neverHalts c4011M c4011S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4011t_closed)⟩
noncomputable def c4012M : Machine 4 := unpackMachine4 486236477
noncomputable def c4012tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3cc400f10f330300c0c33003310ffc033f0ccfc030f0000c330300f3c33ff0
noncomputable def c4012tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xfc30ff0c0cc333cf803fe0cf0cc0320c3c80ffd303f403fd33ff4c03e
noncomputable def c4012t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3901) c4012tl c4012tr
noncomputable def c4012S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0x3300), c4012t⟩
theorem c4012tl_closed : every (GhostNGram.checkLocal c4012M c4012S 2) c4012tl.values = true := by
  decide +kernel
theorem c4012tr_closed : every (GhostNGram.checkLocal c4012M c4012S 2) c4012tr.values = true := by
  decide +kernel
theorem c4012t_closed : every (GhostNGram.checkLocal c4012M c4012S 2) c4012t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3901) c4012tl c4012tr (by decide +kernel) c4012tl_closed c4012tr_closed
noncomputable def c4012 : VerifiedNonhalting4 := ⟨c4012M,
  GhostNGram.check_neverHalts c4012M c4012S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4012t_closed)⟩
noncomputable def c4013M : Machine 4 := unpackMachine4 550236477
noncomputable def c4013tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3330c0c3c30cf000c0c303cc0ff0
noncomputable def c4013tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xccb3fdc0cb0fd03c70f103f43fd
noncomputable def c4013tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4044) c4013tll c4013tlr
noncomputable def c4013trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0fb3f23fc8cf23cc80f2c3c83f2
noncomputable def c4013trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f0c3c3cf0c3feccf80fec3fb3fe
noncomputable def c4013tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 830) c4013trl c4013trr
noncomputable def c4013t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c4013tl c4013tr
noncomputable def c4013S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c4013t⟩
theorem c4013tll_closed : every (GhostNGram.checkLocal c4013M c4013S 1) c4013tll.values = true := by
  decide +kernel
theorem c4013tlr_closed : every (GhostNGram.checkLocal c4013M c4013S 1) c4013tlr.values = true := by
  decide +kernel
theorem c4013tl_closed : every (GhostNGram.checkLocal c4013M c4013S 1) c4013tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4044) c4013tll c4013tlr (by decide +kernel) c4013tll_closed c4013tlr_closed
theorem c4013trl_closed : every (GhostNGram.checkLocal c4013M c4013S 1) c4013trl.values = true := by
  decide +kernel
theorem c4013trr_closed : every (GhostNGram.checkLocal c4013M c4013S 1) c4013trr.values = true := by
  decide +kernel
theorem c4013tr_closed : every (GhostNGram.checkLocal c4013M c4013S 1) c4013tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 830) c4013trl c4013trr (by decide +kernel) c4013trl_closed c4013trr_closed
theorem c4013t_closed : every (GhostNGram.checkLocal c4013M c4013S 1) c4013t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c4013tl c4013tr (by decide +kernel) c4013tl_closed c4013tr_closed
noncomputable def c4013 : VerifiedNonhalting4 := ⟨c4013M,
  GhostNGram.check_neverHalts c4013M c4013S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4013t_closed)⟩
noncomputable def c4014M : Machine 4 := unpackMachine4 742236477
noncomputable def c4014tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0cb0f103f70fd3333ccc00c0c3030300f1
noncomputable def c4014tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffcc3f3cfccff3cff8ffef3cb03e0ffbffe
noncomputable def c4014t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c4014tl c4014tr
noncomputable def c4014S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4014t⟩
theorem c4014tl_closed : every (GhostNGram.checkLocal c4014M c4014S 1) c4014tl.values = true := by
  decide +kernel
theorem c4014tr_closed : every (GhostNGram.checkLocal c4014M c4014S 1) c4014tr.values = true := by
  decide +kernel
theorem c4014t_closed : every (GhostNGram.checkLocal c4014M c4014S 1) c4014t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c4014tl c4014tr (by decide +kernel) c4014tl_closed c4014tr_closed
noncomputable def c4014 : VerifiedNonhalting4 := ⟨c4014M,
  GhostNGram.check_neverHalts c4014M c4014S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4014t_closed)⟩
noncomputable def c4015M : Machine 4 := unpackMachine4 870236477
noncomputable def c4015tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0c8cf2c3c40fdc3f4cccf330c0c00c0c30f0300f1
noncomputable def c4015tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff3ffcfffe0fcf3f30ffb3fec0f8cfef3f8ffe
noncomputable def c4015t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c4015tl c4015tr
noncomputable def c4015S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4015t⟩
theorem c4015tl_closed : every (GhostNGram.checkLocal c4015M c4015S 1) c4015tl.values = true := by
  decide +kernel
theorem c4015tr_closed : every (GhostNGram.checkLocal c4015M c4015S 1) c4015tr.values = true := by
  decide +kernel
theorem c4015t_closed : every (GhostNGram.checkLocal c4015M c4015S 1) c4015t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c4015tl c4015tr (by decide +kernel) c4015tl_closed c4015tr_closed
noncomputable def c4015 : VerifiedNonhalting4 := ⟨c4015M,
  GhostNGram.check_neverHalts c4015M c4015S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4015t_closed)⟩
noncomputable def c4016M : Machine 4 := unpackMachine4 1062236477
noncomputable def c4016t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xff833f3300c830f2300f80fcc003c4300c000c330300c330c0fd
noncomputable def c4016S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0x3300), c4016t⟩
theorem c4016t_closed : every (GhostNGram.checkLocal c4016M c4016S 2) c4016t.values = true := by
  decide +kernel
noncomputable def c4016 : VerifiedNonhalting4 := ⟨c4016M,
  GhostNGram.check_neverHalts c4016M c4016S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4016t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part145
