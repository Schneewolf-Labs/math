import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part014
noncomputable def c122M : Machine 4 := unpackMachine4 15810369587
noncomputable def c122tll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 9 0x42d70086d0780048555558cf000044153637400011554d8dd001216d05633c000000000080000000086d01000011b42564b001214155633c
noncomputable def c122tlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 9 0x484f555555350001000086cb4484f6d0555351213d055554d4b5de00021b1d0000086d0100400009594840100000d8d2100442d700001e21
noncomputable def c122tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 33793) c122tll c122tlr
noncomputable def c122trl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 9 0x454d8e14a0001000002c2800040086cb420001109598528484f21b4159500475b4153634011d41554d8d0047555553634b5de00000702
noncomputable def c122trr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 9 0x12155534f8f000110563761c00045558dd8700485054d3e3c01216d094f670042c0000200c000042565213000015363484c010b0002176f
noncomputable def c122tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 412896681003011) c122trl c122trr
noncomputable def c122t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 1147321722205) c122tl c122tr
noncomputable def c122S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 6 0x6d09553630086d09595555505556d05486d055535054d000200000), (unpackWindows 6 3 6 0x484b5de10b5c010b000100000), c122t⟩
theorem c122tll_closed : every (GhostNGram.checkLocal c122M c122S 2) c122tll.values = true := by
  decide +kernel
theorem c122tlr_closed : every (GhostNGram.checkLocal c122M c122S 2) c122tlr.values = true := by
  decide +kernel
theorem c122tl_closed : every (GhostNGram.checkLocal c122M c122S 2) c122tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 33793) c122tll c122tlr (by decide +kernel) c122tll_closed c122tlr_closed
theorem c122trl_closed : every (GhostNGram.checkLocal c122M c122S 2) c122trl.values = true := by
  decide +kernel
theorem c122trr_closed : every (GhostNGram.checkLocal c122M c122S 2) c122trr.values = true := by
  decide +kernel
theorem c122tr_closed : every (GhostNGram.checkLocal c122M c122S 2) c122tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 412896681003011) c122trl c122trr (by decide +kernel) c122trl_closed c122trr_closed
theorem c122t_closed : every (GhostNGram.checkLocal c122M c122S 2) c122t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 1147321722205) c122tl c122tr (by decide +kernel) c122tl_closed c122tr_closed
noncomputable def c122 : VerifiedNonhalting4 := ⟨c122M,
  GhostNGram.check_neverHalts c122M c122S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c122t_closed)⟩
noncomputable def c123M : Machine 4 := unpackMachine4 17090369227
noncomputable def c123tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x330c033000cc03030cc300cc000003000303cc0
noncomputable def c123tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0f4f01fc0403dc0043013333ccc0007301
noncomputable def c123tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12492) c123tll c123tlr
noncomputable def c123trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf2c3cbc320ccbf323cf7f3df0f433dccf4032
noncomputable def c123trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcfcc3ff0fcf3ffc0ccc3300fc033c0fcc3
noncomputable def c123tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c123trl c123trr
noncomputable def c123t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c123tl c123tr
noncomputable def c123S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c123t⟩
theorem c123tll_closed : every (GhostNGram.checkLocal c123M c123S 1) c123tll.values = true := by
  decide +kernel
theorem c123tlr_closed : every (GhostNGram.checkLocal c123M c123S 1) c123tlr.values = true := by
  decide +kernel
theorem c123tl_closed : every (GhostNGram.checkLocal c123M c123S 1) c123tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12492) c123tll c123tlr (by decide +kernel) c123tll_closed c123tlr_closed
theorem c123trl_closed : every (GhostNGram.checkLocal c123M c123S 1) c123trl.values = true := by
  decide +kernel
theorem c123trr_closed : every (GhostNGram.checkLocal c123M c123S 1) c123trr.values = true := by
  decide +kernel
theorem c123tr_closed : every (GhostNGram.checkLocal c123M c123S 1) c123tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c123trl c123trr (by decide +kernel) c123trl_closed c123trr_closed
theorem c123t_closed : every (GhostNGram.checkLocal c123M c123S 1) c123t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c123tl c123tr (by decide +kernel) c123tl_closed c123tr_closed
noncomputable def c123 : VerifiedNonhalting4 := ⟨c123M,
  GhostNGram.check_neverHalts c123M c123S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c123t_closed)⟩
noncomputable def c124M : Machine 4 := unpackMachine4 17090369247
noncomputable def c124tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3cf433dccf4c3d00f703df0f40013333cccf3000000300cc00330301
noncomputable def c124tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcffc3f3cffcc3fc0ccc330ffc03f3c8c03fcc8032f0c833203c8f03
noncomputable def c124t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16189) c124tl c124tr
noncomputable def c124S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c124t⟩
theorem c124tl_closed : every (GhostNGram.checkLocal c124M c124S 1) c124tl.values = true := by
  decide +kernel
theorem c124tr_closed : every (GhostNGram.checkLocal c124M c124S 1) c124tr.values = true := by
  decide +kernel
theorem c124t_closed : every (GhostNGram.checkLocal c124M c124S 1) c124t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16189) c124tl c124tr (by decide +kernel) c124tl_closed c124tr_closed
noncomputable def c124 : VerifiedNonhalting4 := ⟨c124M,
  GhostNGram.check_neverHalts c124M c124S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c124t_closed)⟩
noncomputable def c125M : Machine 4 := unpackMachine4 17090369287
noncomputable def c125tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x1c0070cc3333ccc3303cc000000c0c3000cc
noncomputable def c125tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3dfcf7c3d0cf733d00f703dcc04f01fc04c3d
noncomputable def c125tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 769) c125tll c125tlr
noncomputable def c125trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc03f00f0f233cbcf23ccbf3230cbc320cc80f2
noncomputable def c125trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3ffcffc3f0cff33f00ff03ffc0ccc3f30cc3f
noncomputable def c125tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3843) c125trl c125trr
noncomputable def c125t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c125tl c125tr
noncomputable def c125S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c125t⟩
theorem c125tll_closed : every (GhostNGram.checkLocal c125M c125S 1) c125tll.values = true := by
  decide +kernel
theorem c125tlr_closed : every (GhostNGram.checkLocal c125M c125S 1) c125tlr.values = true := by
  decide +kernel
theorem c125tl_closed : every (GhostNGram.checkLocal c125M c125S 1) c125tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 769) c125tll c125tlr (by decide +kernel) c125tll_closed c125tlr_closed
theorem c125trl_closed : every (GhostNGram.checkLocal c125M c125S 1) c125trl.values = true := by
  decide +kernel
theorem c125trr_closed : every (GhostNGram.checkLocal c125M c125S 1) c125trr.values = true := by
  decide +kernel
theorem c125tr_closed : every (GhostNGram.checkLocal c125M c125S 1) c125tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3843) c125trl c125trr (by decide +kernel) c125trl_closed c125trr_closed
theorem c125t_closed : every (GhostNGram.checkLocal c125M c125S 1) c125t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c125tl c125tr (by decide +kernel) c125tl_closed c125tr_closed
noncomputable def c125 : VerifiedNonhalting4 := ⟨c125M,
  GhostNGram.check_neverHalts c125M c125S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c125t_closed)⟩
noncomputable def c126M : Machine 4 := unpackMachine4 17090369327
noncomputable def c126tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f0cf03030c3c3000c00003000300c0c
noncomputable def c126tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf4c3df0f43013333ccc000403d
noncomputable def c126tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 204) c126tll c126tlr
noncomputable def c126trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x300c0f2f3c8332fcf4032f0cbf32
noncomputable def c126trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcffc3f3cffcc33c0ff03330cc3f
noncomputable def c126tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15363) c126trl c126trr
noncomputable def c126t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3901) c126tl c126tr
noncomputable def c126S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c126t⟩
theorem c126tll_closed : every (GhostNGram.checkLocal c126M c126S 1) c126tll.values = true := by
  decide +kernel
theorem c126tlr_closed : every (GhostNGram.checkLocal c126M c126S 1) c126tlr.values = true := by
  decide +kernel
theorem c126tl_closed : every (GhostNGram.checkLocal c126M c126S 1) c126tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 204) c126tll c126tlr (by decide +kernel) c126tll_closed c126tlr_closed
theorem c126trl_closed : every (GhostNGram.checkLocal c126M c126S 1) c126trl.values = true := by
  decide +kernel
theorem c126trr_closed : every (GhostNGram.checkLocal c126M c126S 1) c126trr.values = true := by
  decide +kernel
theorem c126tr_closed : every (GhostNGram.checkLocal c126M c126S 1) c126tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15363) c126trl c126trr (by decide +kernel) c126trl_closed c126trr_closed
theorem c126t_closed : every (GhostNGram.checkLocal c126M c126S 1) c126t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3901) c126tl c126tr (by decide +kernel) c126tl_closed c126tr_closed
noncomputable def c126 : VerifiedNonhalting4 := ⟨c126M,
  GhostNGram.check_neverHalts c126M c126S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c126t_closed)⟩
noncomputable def c127M : Machine 4 := unpackMachine4 17090369347
noncomputable def c127tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfcf40320cf4c3df0f4f3d0c07ccc00040cc00000c0333003d
noncomputable def c127tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cfff3f30fccc3f30fc3f3c0cc03f00c0f20ccbf32f3cbf03
noncomputable def c127t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c127tl c127tr
noncomputable def c127S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c127t⟩
theorem c127tl_closed : every (GhostNGram.checkLocal c127M c127S 1) c127tl.values = true := by
  decide +kernel
theorem c127tr_closed : every (GhostNGram.checkLocal c127M c127S 1) c127tr.values = true := by
  decide +kernel
theorem c127t_closed : every (GhostNGram.checkLocal c127M c127S 1) c127t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c127tl c127tr (by decide +kernel) c127tl_closed c127tr_closed
noncomputable def c127 : VerifiedNonhalting4 := ⟨c127M,
  GhostNGram.check_neverHalts c127M c127S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c127t_closed)⟩
noncomputable def c128M : Machine 4 := unpackMachine4 17090369387
noncomputable def c128tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcc8032f0c8f3df0f433dfcf403d0004301333000003000ccf330c3d
noncomputable def c128tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f3f0cfcf3f30fccc3f30fc3f3c0fc030c0fcf203c8cf2300ff03
noncomputable def c128t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c128tl c128tr
noncomputable def c128S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c128t⟩
theorem c128tl_closed : every (GhostNGram.checkLocal c128M c128S 1) c128tl.values = true := by
  decide +kernel
theorem c128tr_closed : every (GhostNGram.checkLocal c128M c128S 1) c128tr.values = true := by
  decide +kernel
theorem c128t_closed : every (GhostNGram.checkLocal c128M c128S 1) c128t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c128tl c128tr (by decide +kernel) c128tl_closed c128tr_closed
noncomputable def c128 : VerifiedNonhalting4 := ⟨c128M,
  GhostNGram.check_neverHalts c128M c128S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c128t_closed)⟩
noncomputable def c129M : Machine 4 := unpackMachine4 17090369427
noncomputable def c129tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x103f0cfcf3f0c3c0003c000303c3c
noncomputable def c129tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3f03c8c03f00c03200f4c3df0f7c32
noncomputable def c129t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 769) c129tl c129tr
noncomputable def c129S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c129t⟩
theorem c129tl_closed : every (GhostNGram.checkLocal c129M c129S 1) c129tl.values = true := by
  decide +kernel
theorem c129tr_closed : every (GhostNGram.checkLocal c129M c129S 1) c129tr.values = true := by
  decide +kernel
theorem c129t_closed : every (GhostNGram.checkLocal c129M c129S 1) c129t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 769) c129tl c129tr (by decide +kernel) c129tl_closed c129tr_closed
noncomputable def c129 : VerifiedNonhalting4 := ⟨c129M,
  GhostNGram.check_neverHalts c129M c129S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c129t_closed)⟩
noncomputable def c130M : Machine 4 := unpackMachine4 17090369447
noncomputable def c130t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x30fcc03f00fc32f0f403203c803d000430133f000003000fcf3f0c3d
noncomputable def c130S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c130t⟩
theorem c130t_closed : every (GhostNGram.checkLocal c130M c130S 1) c130t.values = true := by
  decide +kernel
noncomputable def c130 : VerifiedNonhalting4 := ⟨c130M,
  GhostNGram.check_neverHalts c130M c130S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c130t_closed)⟩
noncomputable def c131M : Machine 4 := unpackMachine4 17090369487
noncomputable def c131tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf40010c04cfc00000c003f3cfc
noncomputable def c131tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0ffc0330fc0f2f0f4032f0c8c03
noncomputable def c131t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c131tl c131tr
noncomputable def c131S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c131t⟩
theorem c131tl_closed : every (GhostNGram.checkLocal c131M c131S 1) c131tl.values = true := by
  decide +kernel
theorem c131tr_closed : every (GhostNGram.checkLocal c131M c131S 1) c131tr.values = true := by
  decide +kernel
theorem c131t_closed : every (GhostNGram.checkLocal c131M c131S 1) c131t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c131tl c131tr (by decide +kernel) c131tl_closed c131tr_closed
noncomputable def c131 : VerifiedNonhalting4 := ⟨c131M,
  GhostNGram.check_neverHalts c131M c131S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c131t_closed)⟩
noncomputable def c132M : Machine 4 := unpackMachine4 18370369367
noncomputable def c132tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc8c3d0cf4f3d000430100000c0033003d
noncomputable def c132tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3f330fcc330fcf0303c8c03f00ff03
noncomputable def c132t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c132tl c132tr
noncomputable def c132S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c132t⟩
theorem c132tl_closed : every (GhostNGram.checkLocal c132M c132S 1) c132tl.values = true := by
  decide +kernel
theorem c132tr_closed : every (GhostNGram.checkLocal c132M c132S 1) c132tr.values = true := by
  decide +kernel
theorem c132t_closed : every (GhostNGram.checkLocal c132M c132S 1) c132t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c132tl c132tr (by decide +kernel) c132tl_closed c132tr_closed
noncomputable def c132 : VerifiedNonhalting4 := ⟨c132M,
  GhostNGram.check_neverHalts c132M c132S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c132t_closed)⟩
noncomputable def c133M : Machine 4 := unpackMachine4 488777207
noncomputable def c133t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc0f8c03c0cb03d00c803e33040c1c3070010000001300403d
noncomputable def c133S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c133t⟩
theorem c133t_closed : every (GhostNGram.checkLocal c133M c133S 1) c133t.values = true := by
  decide +kernel
noncomputable def c133 : VerifiedNonhalting4 := ⟨c133M,
  GhostNGram.check_neverHalts c133M c133S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c133t_closed)⟩
noncomputable def c134M : Machine 4 := unpackMachine4 491977207
noncomputable def c134tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffdfff7cfd03f4cfd0ff403d30f40c100000010f07c3d
noncomputable def c134tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc03f00cffef3f83fefffbc3e03f803e30cbc3230f8cfe
noncomputable def c134t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c134tl c134tr
noncomputable def c134S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c134t⟩
theorem c134tl_closed : every (GhostNGram.checkLocal c134M c134S 1) c134tl.values = true := by
  decide +kernel
theorem c134tr_closed : every (GhostNGram.checkLocal c134M c134S 1) c134tr.values = true := by
  decide +kernel
theorem c134t_closed : every (GhostNGram.checkLocal c134M c134S 1) c134t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c134tl c134tr (by decide +kernel) c134tl_closed c134tr_closed
noncomputable def c134 : VerifiedNonhalting4 := ⟨c134M,
  GhostNGram.check_neverHalts c134M c134S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c134t_closed)⟩
noncomputable def c135M : Machine 4 := unpackMachine4 1781577207
noncomputable def c135tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc004cc000040c00003000cc030c0
noncomputable def c135tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0f4cc100f40c10c073013c070c1
noncomputable def c135tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3073) c135tll c135tlr
noncomputable def c135tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3c3ccc3303cc030cfb33e3c0c03e03cb0f20ccb33d00cb032cccb03e
noncomputable def c135t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c135tl c135tr
noncomputable def c135S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c135t⟩
theorem c135tll_closed : every (GhostNGram.checkLocal c135M c135S 1) c135tll.values = true := by
  decide +kernel
theorem c135tlr_closed : every (GhostNGram.checkLocal c135M c135S 1) c135tlr.values = true := by
  decide +kernel
theorem c135tl_closed : every (GhostNGram.checkLocal c135M c135S 1) c135tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3073) c135tll c135tlr (by decide +kernel) c135tll_closed c135tlr_closed
theorem c135tr_closed : every (GhostNGram.checkLocal c135M c135S 1) c135tr.values = true := by
  decide +kernel
theorem c135t_closed : every (GhostNGram.checkLocal c135M c135S 1) c135t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c135tl c135tr (by decide +kernel) c135tl_closed c135tr_closed
noncomputable def c135 : VerifiedNonhalting4 := ⟨c135M,
  GhostNGram.check_neverHalts c135M c135S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c135t_closed)⟩
noncomputable def c136M : Machine 4 := unpackMachine4 1787977207
noncomputable def c136tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cc100f40c1c304cc1c004c0100030000007c01
noncomputable def c136tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0ff03c03ec0f8c03c3c8cf200cb03203cbcf2
noncomputable def c136t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12349) c136tl c136tr
noncomputable def c136S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c136t⟩
theorem c136tl_closed : every (GhostNGram.checkLocal c136M c136S 1) c136tl.values = true := by
  decide +kernel
theorem c136tr_closed : every (GhostNGram.checkLocal c136M c136S 1) c136tr.values = true := by
  decide +kernel
theorem c136t_closed : every (GhostNGram.checkLocal c136M c136S 1) c136t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12349) c136tl c136tr (by decide +kernel) c136tl_closed c136tr_closed
noncomputable def c136 : VerifiedNonhalting4 := ⟨c136M,
  GhostNGram.check_neverHalts c136M c136S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c136t_closed)⟩
noncomputable def c137M : Machine 4 := unpackMachine4 1791177207
noncomputable def c137tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0700130070c00003000cc00001
noncomputable def c137tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xccf703d0cf4cc13c040c1c30403d
noncomputable def c137tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13057) c137tll c137tlr
noncomputable def c137tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3c3ccc3303c0c3300cf03c30c33e00fb03e03cb0320ccb332c3cb33e
noncomputable def c137t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c137tl c137tr
noncomputable def c137S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c137t⟩
theorem c137tll_closed : every (GhostNGram.checkLocal c137M c137S 1) c137tll.values = true := by
  decide +kernel
theorem c137tlr_closed : every (GhostNGram.checkLocal c137M c137S 1) c137tlr.values = true := by
  decide +kernel
theorem c137tl_closed : every (GhostNGram.checkLocal c137M c137S 1) c137tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13057) c137tll c137tlr (by decide +kernel) c137tll_closed c137tlr_closed
theorem c137tr_closed : every (GhostNGram.checkLocal c137M c137S 1) c137tr.values = true := by
  decide +kernel
theorem c137t_closed : every (GhostNGram.checkLocal c137M c137S 1) c137t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c137tl c137tr (by decide +kernel) c137tl_closed c137tr_closed
noncomputable def c137 : VerifiedNonhalting4 := ⟨c137M,
  GhostNGram.check_neverHalts c137M c137S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c137t_closed)⟩
noncomputable def c138M : Machine 4 := unpackMachine4 1730385207
noncomputable def c138tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0f7c0100f700100030000004c01
noncomputable def c138tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03cc03303ccf2c0c80f2c3cbcf2
noncomputable def c138t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c138tl c138tr
noncomputable def c138S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c138t⟩
theorem c138tl_closed : every (GhostNGram.checkLocal c138M c138S 1) c138tl.values = true := by
  decide +kernel
theorem c138tr_closed : every (GhostNGram.checkLocal c138M c138S 1) c138tr.values = true := by
  decide +kernel
theorem c138t_closed : every (GhostNGram.checkLocal c138M c138S 1) c138t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c138tl c138tr (by decide +kernel) c138tl_closed c138tr_closed
noncomputable def c138 : VerifiedNonhalting4 := ⟨c138M,
  GhostNGram.check_neverHalts c138M c138S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c138t_closed)⟩
noncomputable def c139M : Machine 4 := unpackMachine4 3010385207
noncomputable def c139t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc0ff03fcf2c3c8cf2300f03d00cb001000000100f40f2
noncomputable def c139S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c139t⟩
theorem c139t_closed : every (GhostNGram.checkLocal c139M c139S 1) c139t.values = true := by
  decide +kernel
noncomputable def c139 : VerifiedNonhalting4 := ⟨c139M,
  GhostNGram.check_neverHalts c139M c139S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c139t_closed)⟩
noncomputable def c140M : Machine 4 := unpackMachine4 4290385207
noncomputable def c140t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x303fc0ff3cb0f233c8c03c0cb03d00cb001000000100f40f2
noncomputable def c140S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c140t⟩
theorem c140t_closed : every (GhostNGram.checkLocal c140M c140S 1) c140t.values = true := by
  decide +kernel
noncomputable def c140 : VerifiedNonhalting4 := ⟨c140M,
  GhostNGram.check_neverHalts c140M c140S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c140t_closed)⟩
noncomputable def c141M : Machine 4 := unpackMachine4 5570385207
noncomputable def c141tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc803dc0f4c010000001c007c01
noncomputable def c141tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03cc03303fcf203cb0f233cb003
noncomputable def c141t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c141tl c141tr
noncomputable def c141S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c141t⟩
theorem c141tl_closed : every (GhostNGram.checkLocal c141M c141S 1) c141tl.values = true := by
  decide +kernel
theorem c141tr_closed : every (GhostNGram.checkLocal c141M c141S 1) c141tr.values = true := by
  decide +kernel
theorem c141t_closed : every (GhostNGram.checkLocal c141M c141S 1) c141t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c141tl c141tr (by decide +kernel) c141tl_closed c141tr_closed
noncomputable def c141 : VerifiedNonhalting4 := ⟨c141M,
  GhostNGram.check_neverHalts c141M c141S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c141t_closed)⟩
noncomputable def c142M : Machine 4 := unpackMachine4 8130385447
noncomputable def c142tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf70013007c0130f3c3c000003cc0f0001
noncomputable def c142tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0ff3c8c03303f0f200cb03203c8cf2
noncomputable def c142t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12349) c142tl c142tr
noncomputable def c142S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c142t⟩
theorem c142tl_closed : every (GhostNGram.checkLocal c142M c142S 1) c142tl.values = true := by
  decide +kernel
theorem c142tr_closed : every (GhostNGram.checkLocal c142M c142S 1) c142tr.values = true := by
  decide +kernel
theorem c142t_closed : every (GhostNGram.checkLocal c142M c142S 1) c142t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12349) c142tl c142tr (by decide +kernel) c142tl_closed c142tr_closed
noncomputable def c142 : VerifiedNonhalting4 := ⟨c142M,
  GhostNGram.check_neverHalts c142M c142S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c142t_closed)⟩
noncomputable def c143M : Machine 4 := unpackMachine4 14549585207
noncomputable def c143tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33d000403d30f7f000003c000c03cc0
noncomputable def c143tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3f3c0ccc330fc0ce00c833203c8c03
noncomputable def c143t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3901) c143tl c143tr
noncomputable def c143S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c143t⟩
theorem c143tl_closed : every (GhostNGram.checkLocal c143M c143S 1) c143tl.values = true := by
  decide +kernel
theorem c143tr_closed : every (GhostNGram.checkLocal c143M c143S 1) c143tr.values = true := by
  decide +kernel
theorem c143t_closed : every (GhostNGram.checkLocal c143M c143S 1) c143t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3901) c143tl c143tr (by decide +kernel) c143tl_closed c143tr_closed
noncomputable def c143 : VerifiedNonhalting4 := ⟨c143M,
  GhostNGram.check_neverHalts c143M c143S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c143t_closed)⟩
noncomputable def c144M : Machine 4 := unpackMachine4 14552785207
noncomputable def c144t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0330fc03203c80ce0c0403d0003c000004c3d
noncomputable def c144S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c144t⟩
theorem c144t_closed : every (GhostNGram.checkLocal c144M c144S 1) c144t.values = true := by
  decide +kernel
noncomputable def c144 : VerifiedNonhalting4 := ⟨c144M,
  GhostNGram.check_neverHalts c144M c144S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c144t_closed)⟩
noncomputable def c145M : Machine 4 := unpackMachine4 14555985207
noncomputable def c145tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3d00f4c3d0cf7cc00003c00fc00001
noncomputable def c145tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cfccc330fcc030cc80f20338f03
noncomputable def c145t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c145tl c145tr
noncomputable def c145S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c145t⟩
theorem c145tl_closed : every (GhostNGram.checkLocal c145M c145S 1) c145tl.values = true := by
  decide +kernel
theorem c145tr_closed : every (GhostNGram.checkLocal c145M c145S 1) c145tr.values = true := by
  decide +kernel
theorem c145t_closed : every (GhostNGram.checkLocal c145M c145S 1) c145t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c145tl c145tr (by decide +kernel) c145tl_closed c145tr_closed
noncomputable def c145 : VerifiedNonhalting4 := ⟨c145M,
  GhostNGram.check_neverHalts c145M c145S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c145t_closed)⟩
noncomputable def c146M : Machine 4 := unpackMachine4 14559185207
noncomputable def c146tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3d00f4c3d0cf7cc00003c00fc00001
noncomputable def c146tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3f3c0ccc330fcc030cc80f20338303
noncomputable def c146t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c146tl c146tr
noncomputable def c146S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c146t⟩
theorem c146tl_closed : every (GhostNGram.checkLocal c146M c146S 1) c146tl.values = true := by
  decide +kernel
theorem c146tr_closed : every (GhostNGram.checkLocal c146M c146S 1) c146tr.values = true := by
  decide +kernel
theorem c146t_closed : every (GhostNGram.checkLocal c146M c146S 1) c146t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c146tl c146tr (by decide +kernel) c146tl_closed c146tr_closed
noncomputable def c146 : VerifiedNonhalting4 := ⟨c146M,
  GhostNGram.check_neverHalts c146M c146S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c146t_closed)⟩
noncomputable def c147M : Machine 4 := unpackMachine4 14584785207
noncomputable def c147t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0330fc03203c80fe0f0403d0003c000004c3d
noncomputable def c147S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c147t⟩
theorem c147t_closed : every (GhostNGram.checkLocal c147M c147S 1) c147t.values = true := by
  decide +kernel
noncomputable def c147 : VerifiedNonhalting4 := ⟨c147M,
  GhostNGram.check_neverHalts c147M c147S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c147t_closed)⟩
noncomputable def c148M : Machine 4 := unpackMachine4 15810385207
noncomputable def c148t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c3f300cc3f33c80f2c3cbcf200c803dc0f70010000001f007032
noncomputable def c148S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c148t⟩
theorem c148t_closed : every (GhostNGram.checkLocal c148M c148S 1) c148t.values = true := by
  decide +kernel
noncomputable def c148 : VerifiedNonhalting4 := ⟨c148M,
  GhostNGram.check_neverHalts c148M c148S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c148t_closed)⟩
noncomputable def c149M : Machine 4 := unpackMachine4 18389585207
noncomputable def c149tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3320cf4f3d00c803d00003000004c3d
noncomputable def c149tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3f330fcc330fcf030338c03f00ff03
noncomputable def c149t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c149tl c149tr
noncomputable def c149S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c149t⟩
theorem c149tl_closed : every (GhostNGram.checkLocal c149M c149S 1) c149tl.values = true := by
  decide +kernel
theorem c149tr_closed : every (GhostNGram.checkLocal c149M c149S 1) c149tr.values = true := by
  decide +kernel
theorem c149t_closed : every (GhostNGram.checkLocal c149M c149S 1) c149t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c149tl c149tr (by decide +kernel) c149tl_closed c149tr_closed
noncomputable def c149 : VerifiedNonhalting4 := ⟨c149M,
  GhostNGram.check_neverHalts c149M c149S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c149t_closed)⟩
noncomputable def c150M : Machine 4 := unpackMachine4 1730393207
noncomputable def c150tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x303d0cf4f010c0730100f4001c0073000003000c300c01
noncomputable def c150tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc0f3c3f0c33c0c0c3330c0f2c3c833200cb032ccc8c03
noncomputable def c150t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13117) c150tl c150tr
noncomputable def c150S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c150t⟩
theorem c150tl_closed : every (GhostNGram.checkLocal c150M c150S 1) c150tl.values = true := by
  decide +kernel
theorem c150tr_closed : every (GhostNGram.checkLocal c150M c150S 1) c150tr.values = true := by
  decide +kernel
theorem c150t_closed : every (GhostNGram.checkLocal c150M c150S 1) c150t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13117) c150tl c150tr (by decide +kernel) c150tl_closed c150tr_closed
noncomputable def c150 : VerifiedNonhalting4 := ⟨c150M,
  GhostNGram.check_neverHalts c150M c150S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c150t_closed)⟩
noncomputable def c151M : Machine 4 := unpackMachine4 3010393207
noncomputable def c151tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3dc00f4c3010cc073301300040301000000001c00070301
noncomputable def c151tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcc03f00c33030c300f303c83003c00c800f2c03c800c3
noncomputable def c151t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50) c151tl c151tr
noncomputable def c151S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 5 3 2 0x330ccc00), c151t⟩
theorem c151tl_closed : every (GhostNGram.checkLocal c151M c151S 2) c151tl.values = true := by
  decide +kernel
theorem c151tr_closed : every (GhostNGram.checkLocal c151M c151S 2) c151tr.values = true := by
  decide +kernel
theorem c151t_closed : every (GhostNGram.checkLocal c151M c151S 2) c151t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50) c151tl c151tr (by decide +kernel) c151tl_closed c151tr_closed
noncomputable def c151 : VerifiedNonhalting4 := ⟨c151M,
  GhostNGram.check_neverHalts c151M c151S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c151t_closed)⟩
noncomputable def c152M : Machine 4 := unpackMachine4 4290393207
noncomputable def c152tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x333d00c803dc0f433d0c073010000001c004f01
noncomputable def c152tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0f3c3c0c3c30ccc3c3c8c030ccb33203c8f03
noncomputable def c152t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c152tl c152tr
noncomputable def c152S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c152t⟩
theorem c152tl_closed : every (GhostNGram.checkLocal c152M c152S 1) c152tl.values = true := by
  decide +kernel
theorem c152tr_closed : every (GhostNGram.checkLocal c152M c152S 1) c152tr.values = true := by
  decide +kernel
theorem c152t_closed : every (GhostNGram.checkLocal c152M c152S 1) c152t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c152tl c152tr (by decide +kernel) c152tl_closed c152tr_closed
noncomputable def c152 : VerifiedNonhalting4 := ⟨c152M,
  GhostNGram.check_neverHalts c152M c152S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c152t_closed)⟩
noncomputable def c153M : Machine 4 := unpackMachine4 8130393247
noncomputable def c153t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303c0f2300c0c30c0403d000000c0004032
noncomputable def c153S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c153t⟩
theorem c153t_closed : every (GhostNGram.checkLocal c153M c153S 1) c153t.values = true := by
  decide +kernel
noncomputable def c153 : VerifiedNonhalting4 := ⟨c153M,
  GhostNGram.check_neverHalts c153M c153S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c153t_closed)⟩
noncomputable def c154M : Machine 4 := unpackMachine4 8130393447
noncomputable def c154tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33dccf403dcc04f01c0f7001300703c000003c0004301
noncomputable def c154tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x303cf0f030f0c3330f0f2300f332c0c833203c8f03
noncomputable def c154t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c154tl c154tr
noncomputable def c154S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c154t⟩
theorem c154tl_closed : every (GhostNGram.checkLocal c154M c154S 1) c154tl.values = true := by
  decide +kernel
theorem c154tr_closed : every (GhostNGram.checkLocal c154M c154S 1) c154tr.values = true := by
  decide +kernel
theorem c154t_closed : every (GhostNGram.checkLocal c154M c154S 1) c154t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c154tl c154tr (by decide +kernel) c154tl_closed c154tr_closed
noncomputable def c154 : VerifiedNonhalting4 := ⟨c154M,
  GhostNGram.check_neverHalts c154M c154S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c154t_closed)⟩
noncomputable def c155M : Machine 4 := unpackMachine4 14530393247
noncomputable def c155tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x303d000f7003d0cc07030130c073301300040001c0004300c00000f000cc0300301
noncomputable def c155tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc03fcc0ffcc0fcc0c30c0fc00ff0030cc0f20c00c00f2000cb0032c03cb00c3
noncomputable def c155t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208957) c155tl c155tr
noncomputable def c155S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 5 3 2 0x330ccc00), c155t⟩
theorem c155tl_closed : every (GhostNGram.checkLocal c155M c155S 2) c155tl.values = true := by
  decide +kernel
theorem c155tr_closed : every (GhostNGram.checkLocal c155M c155S 2) c155tr.values = true := by
  decide +kernel
theorem c155t_closed : every (GhostNGram.checkLocal c155M c155S 2) c155t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208957) c155tl c155tr (by decide +kernel) c155tl_closed c155tr_closed
noncomputable def c155 : VerifiedNonhalting4 := ⟨c155M,
  GhostNGram.check_neverHalts c155M c155S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c155t_closed)⟩
noncomputable def c156M : Machine 4 := unpackMachine4 14530393267
noncomputable def c156tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xccf4c3d0cf403dcc04f01c0f70013c30001f300000f003f003030301
noncomputable def c156tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30ff3cfc0ff330c0c3c30cc3f300c0f2c3c833200cb032ccc8f03
noncomputable def c156t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3901) c156tl c156tr
noncomputable def c156S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c156t⟩
theorem c156tl_closed : every (GhostNGram.checkLocal c156M c156S 1) c156tl.values = true := by
  decide +kernel
theorem c156tr_closed : every (GhostNGram.checkLocal c156M c156S 1) c156tr.values = true := by
  decide +kernel
theorem c156t_closed : every (GhostNGram.checkLocal c156M c156S 1) c156t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3901) c156tl c156tr (by decide +kernel) c156tl_closed c156tr_closed
noncomputable def c156 : VerifiedNonhalting4 := ⟨c156M,
  GhostNGram.check_neverHalts c156M c156S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c156t_closed)⟩
noncomputable def c157M : Machine 4 := unpackMachine4 14530393467
noncomputable def c157tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3d0c0403d30f7c3c0003c0030f0001
noncomputable def c157tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cff30fc0ff33ffc03f0c80f2300c0c3
noncomputable def c157t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c157tl c157tr
noncomputable def c157S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c157t⟩
theorem c157tl_closed : every (GhostNGram.checkLocal c157M c157S 1) c157tl.values = true := by
  decide +kernel
theorem c157tr_closed : every (GhostNGram.checkLocal c157M c157S 1) c157tr.values = true := by
  decide +kernel
theorem c157t_closed : every (GhostNGram.checkLocal c157M c157S 1) c157t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c157tl c157tr (by decide +kernel) c157tl_closed c157tr_closed
noncomputable def c157 : VerifiedNonhalting4 := ⟨c157M,
  GhostNGram.check_neverHalts c157M c157S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c157t_closed)⟩
noncomputable def c158M : Machine 4 := unpackMachine4 15810393207
noncomputable def c158t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x33fcf0c30c0ff3003003c830030030c0032f00f4333d00c04000000004f001000f7c032
noncomputable def c158S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0x3c3f00), c158t⟩
theorem c158t_closed : every (GhostNGram.checkLocal c158M c158S 2) c158t.values = true := by
  decide +kernel
noncomputable def c158 : VerifiedNonhalting4 := ⟨c158M,
  GhostNGram.check_neverHalts c158M c158S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c158t_closed)⟩
noncomputable def c159M : Machine 4 := unpackMachine4 17093593207
noncomputable def c159tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c07f01f004301cc04001c0073000003000c300c01
noncomputable def c159tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c320ccbf3d00cb0320cf733dc0f4c3df0f4f3d
noncomputable def c159tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c159tll c159tlr
noncomputable def c159trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c0ff03fc38c03f00cc0ef03b0f2fcc80f2f3c8f0e
noncomputable def c159trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfff3fff3f03ff0ff30ffc3fc30ccc3f30cf3f
noncomputable def c159tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 195) c159trl c159trr
noncomputable def c159t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c159tl c159tr
noncomputable def c159S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c159t⟩
theorem c159tll_closed : every (GhostNGram.checkLocal c159M c159S 1) c159tll.values = true := by
  decide +kernel
theorem c159tlr_closed : every (GhostNGram.checkLocal c159M c159S 1) c159tlr.values = true := by
  decide +kernel
theorem c159tl_closed : every (GhostNGram.checkLocal c159M c159S 1) c159tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c159tll c159tlr (by decide +kernel) c159tll_closed c159tlr_closed
theorem c159trl_closed : every (GhostNGram.checkLocal c159M c159S 1) c159trl.values = true := by
  decide +kernel
theorem c159trr_closed : every (GhostNGram.checkLocal c159M c159S 1) c159trr.values = true := by
  decide +kernel
theorem c159tr_closed : every (GhostNGram.checkLocal c159M c159S 1) c159tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 195) c159trl c159trr (by decide +kernel) c159trl_closed c159trr_closed
theorem c159t_closed : every (GhostNGram.checkLocal c159M c159S 1) c159t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c159tl c159tr (by decide +kernel) c159tl_closed c159tr_closed
noncomputable def c159 : VerifiedNonhalting4 := ⟨c159M,
  GhostNGram.check_neverHalts c159M c159S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c159t_closed)⟩
noncomputable def c160M : Machine 4 := unpackMachine4 17125593207
noncomputable def c160tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3230f7c3d00c83010003c00000403d
noncomputable def c160tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cff30fc0ff33ffc0330fbc3e300c0c3
noncomputable def c160t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c160tl c160tr
noncomputable def c160S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c160t⟩
theorem c160tl_closed : every (GhostNGram.checkLocal c160M c160S 1) c160tl.values = true := by
  decide +kernel
theorem c160tr_closed : every (GhostNGram.checkLocal c160M c160S 1) c160tr.values = true := by
  decide +kernel
theorem c160t_closed : every (GhostNGram.checkLocal c160M c160S 1) c160t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c160tl c160tr (by decide +kernel) c160tl_closed c160tr_closed
noncomputable def c160 : VerifiedNonhalting4 := ⟨c160M,
  GhostNGram.check_neverHalts c160M c160S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c160t_closed)⟩
noncomputable def c161M : Machine 4 := unpackMachine4 1829569207
noncomputable def c161tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0f4f0100f4301c004c01cc04cc003030c0cc00000c000c003c00001
noncomputable def c161tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3c3ccc3303cc030cfb33e3c0c03e03cb0f20ccb33d00cb032cccb03e
noncomputable def c161t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c161tl c161tr
noncomputable def c161S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c161t⟩
theorem c161tl_closed : every (GhostNGram.checkLocal c161M c161S 1) c161tl.values = true := by
  decide +kernel
theorem c161tr_closed : every (GhostNGram.checkLocal c161M c161S 1) c161tr.values = true := by
  decide +kernel
theorem c161t_closed : every (GhostNGram.checkLocal c161M c161S 1) c161t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c161tl c161tr (by decide +kernel) c161tl_closed c161tr_closed
noncomputable def c161 : VerifiedNonhalting4 := ⟨c161M,
  GhostNGram.check_neverHalts c161M c161S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c161t_closed)⟩
noncomputable def c162M : Machine 4 := unpackMachine4 3109569207
noncomputable def c162tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf703d3c04301cc070c100070c03300f000000c000303001
noncomputable def c162tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x303cf0f3c0f33e300ccc3c0fb0f200f8332ccf403203c833e
noncomputable def c162t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c162tl c162tr
noncomputable def c162S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c162t⟩
theorem c162tl_closed : every (GhostNGram.checkLocal c162M c162S 1) c162tl.values = true := by
  decide +kernel
theorem c162tr_closed : every (GhostNGram.checkLocal c162M c162S 1) c162tr.values = true := by
  decide +kernel
theorem c162t_closed : every (GhostNGram.checkLocal c162M c162S 1) c162t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c162tl c162tr (by decide +kernel) c162tl_closed c162tr_closed
noncomputable def c162 : VerifiedNonhalting4 := ⟨c162M,
  GhostNGram.check_neverHalts c162M c162S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c162t_closed)⟩
noncomputable def c163M : Machine 4 := unpackMachine4 4389569207
noncomputable def c163tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x333dc0f433d3c04301cc0403d00070c03300f000000c000303001
noncomputable def c163tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x303cf0f3c0f33e300ccc3c0fb0f200fb332c0c833203c833e
noncomputable def c163t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c163tl c163tr
noncomputable def c163S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c163t⟩
theorem c163tl_closed : every (GhostNGram.checkLocal c163M c163S 1) c163tl.values = true := by
  decide +kernel
theorem c163tr_closed : every (GhostNGram.checkLocal c163M c163S 1) c163tr.values = true := by
  decide +kernel
theorem c163t_closed : every (GhostNGram.checkLocal c163M c163S 1) c163t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c163tl c163tr (by decide +kernel) c163tl_closed c163tr_closed
noncomputable def c163 : VerifiedNonhalting4 := ⟨c163M,
  GhostNGram.check_neverHalts c163M c163S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c163t_closed)⟩
noncomputable def c164M : Machine 4 := unpackMachine4 1829585207
noncomputable def c164tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcbc0100f703d000700100030003000c01
noncomputable def c164tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0fc0f8c03303fcf203cb0f233c803e
noncomputable def c164t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c164tl c164tr
noncomputable def c164S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c164t⟩
theorem c164tl_closed : every (GhostNGram.checkLocal c164M c164S 1) c164tl.values = true := by
  decide +kernel
theorem c164tr_closed : every (GhostNGram.checkLocal c164M c164S 1) c164tr.values = true := by
  decide +kernel
theorem c164t_closed : every (GhostNGram.checkLocal c164M c164S 1) c164t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c164tl c164tr (by decide +kernel) c164tl_closed c164tr_closed
noncomputable def c164 : VerifiedNonhalting4 := ⟨c164M,
  GhostNGram.check_neverHalts c164M c164S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c164t_closed)⟩
noncomputable def c165M : Machine 4 := unpackMachine4 3109585207
noncomputable def c165t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf03cc03303c03e33cbcf2c0f80f2c0f4032c004000300000100f70f2
noncomputable def c165S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c165t⟩
theorem c165t_closed : every (GhostNGram.checkLocal c165M c165S 1) c165t.values = true := by
  decide +kernel
noncomputable def c165 : VerifiedNonhalting4 := ⟨c165M,
  GhostNGram.check_neverHalts c165M c165S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c165t_closed)⟩
noncomputable def c166M : Machine 4 := unpackMachine4 4389585207
noncomputable def c166tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0cb03d00cb0010000c00000403d
noncomputable def c166tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03cc03303c03ec3c8cf2f3cb03e
noncomputable def c166t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c166tl c166tr
noncomputable def c166S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c166t⟩
theorem c166tl_closed : every (GhostNGram.checkLocal c166M c166S 1) c166tl.values = true := by
  decide +kernel
theorem c166tr_closed : every (GhostNGram.checkLocal c166M c166S 1) c166tr.values = true := by
  decide +kernel
theorem c166t_closed : every (GhostNGram.checkLocal c166M c166S 1) c166t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c166tl c166tr (by decide +kernel) c166tl_closed c166tr_closed
noncomputable def c166 : VerifiedNonhalting4 := ⟨c166M,
  GhostNGram.check_neverHalts c166M c166S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c166t_closed)⟩
noncomputable def c167M : Machine 4 := unpackMachine4 15909585207
noncomputable def c167tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303200f703d00cb0010000c000007c01
noncomputable def c167tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0fcc0330fc03ec3c8cf2f3cb03e
noncomputable def c167t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c167tl c167tr
noncomputable def c167S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c167t⟩
theorem c167tl_closed : every (GhostNGram.checkLocal c167M c167S 1) c167tl.values = true := by
  decide +kernel
theorem c167tr_closed : every (GhostNGram.checkLocal c167M c167S 1) c167tr.values = true := by
  decide +kernel
theorem c167t_closed : every (GhostNGram.checkLocal c167M c167S 1) c167t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c167tl c167tr (by decide +kernel) c167tl_closed c167tr_closed
noncomputable def c167 : VerifiedNonhalting4 := ⟨c167M,
  GhostNGram.check_neverHalts c167M c167S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c167t_closed)⟩
noncomputable def c168M : Machine 4 := unpackMachine4 1845449207
noncomputable def c168tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc070013004301c300cc000030000300001
noncomputable def c168tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303c03ec0f8c03c0c80f20c3730d00cb0f2
noncomputable def c168t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3841) c168tl c168tr
noncomputable def c168S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c168t⟩
theorem c168tl_closed : every (GhostNGram.checkLocal c168M c168S 1) c168tl.values = true := by
  decide +kernel
theorem c168tr_closed : every (GhostNGram.checkLocal c168M c168S 1) c168tr.values = true := by
  decide +kernel
theorem c168t_closed : every (GhostNGram.checkLocal c168M c168S 1) c168t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3841) c168tl c168tr (by decide +kernel) c168tl_closed c168tr_closed
noncomputable def c168 : VerifiedNonhalting4 := ⟨c168M,
  GhostNGram.check_neverHalts c168M c168S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c168t_closed)⟩
noncomputable def c169M : Machine 4 := unpackMachine4 1845457207
noncomputable def c169tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33013c070013004301c300cc000030000300001
noncomputable def c169tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303c03ec0f8c03c0c80f20c3730d00cb0f2
noncomputable def c169t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c169tl c169tr
noncomputable def c169S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c169t⟩
theorem c169tl_closed : every (GhostNGram.checkLocal c169M c169S 1) c169tl.values = true := by
  decide +kernel
theorem c169tr_closed : every (GhostNGram.checkLocal c169M c169S 1) c169tr.values = true := by
  decide +kernel
theorem c169t_closed : every (GhostNGram.checkLocal c169M c169S 1) c169t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c169tl c169tr (by decide +kernel) c169tl_closed c169tr_closed
noncomputable def c169 : VerifiedNonhalting4 := ⟨c169M,
  GhostNGram.check_neverHalts c169M c169S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c169t_closed)⟩
noncomputable def c170M : Machine 4 := unpackMachine4 1845465207
noncomputable def c170tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc070013004301c300cc000030000300001
noncomputable def c170tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303c03ec0f8c03c0c80f20c3730d00cb0f2
noncomputable def c170t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3841) c170tl c170tr
noncomputable def c170S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c170t⟩
theorem c170tl_closed : every (GhostNGram.checkLocal c170M c170S 1) c170tl.values = true := by
  decide +kernel
theorem c170tr_closed : every (GhostNGram.checkLocal c170M c170S 1) c170tr.values = true := by
  decide +kernel
theorem c170t_closed : every (GhostNGram.checkLocal c170M c170S 1) c170t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3841) c170tl c170tr (by decide +kernel) c170tl_closed c170tr_closed
noncomputable def c170 : VerifiedNonhalting4 := ⟨c170M,
  GhostNGram.check_neverHalts c170M c170S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c170t_closed)⟩
noncomputable def c171M : Machine 4 := unpackMachine4 1845473207
noncomputable def c171tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x320c3730dcc04c010c04f0100070c0330330000030000303001
noncomputable def c171tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x303cf0f030cc033c0ccc30cf803ec0f80f20ccb332c3cb33e
noncomputable def c171t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c171tl c171tr
noncomputable def c171S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c171t⟩
theorem c171tl_closed : every (GhostNGram.checkLocal c171M c171S 1) c171tl.values = true := by
  decide +kernel
theorem c171tr_closed : every (GhostNGram.checkLocal c171M c171S 1) c171tr.values = true := by
  decide +kernel
theorem c171t_closed : every (GhostNGram.checkLocal c171M c171S 1) c171t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c171tl c171tr (by decide +kernel) c171tl_closed c171tr_closed
noncomputable def c171 : VerifiedNonhalting4 := ⟨c171M,
  GhostNGram.check_neverHalts c171M c171S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c171t_closed)⟩
noncomputable def c172M : Machine 4 := unpackMachine4 1845489207
noncomputable def c172tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3400dc03730130043013c04001c300cc0cc00000c000c000303001
noncomputable def c172tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf0f330cc0f300c33eccf8f0300f80f2c3c833200cb032cccb03e
noncomputable def c172t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13069) c172tl c172tr
noncomputable def c172S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c172t⟩
theorem c172tl_closed : every (GhostNGram.checkLocal c172M c172S 1) c172tl.values = true := by
  decide +kernel
theorem c172tr_closed : every (GhostNGram.checkLocal c172M c172S 1) c172tr.values = true := by
  decide +kernel
theorem c172t_closed : every (GhostNGram.checkLocal c172M c172S 1) c172t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13069) c172tl c172tr (by decide +kernel) c172tl_closed c172tr_closed
noncomputable def c172 : VerifiedNonhalting4 := ⟨c172M,
  GhostNGram.check_neverHalts c172M c172S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c172t_closed)⟩
noncomputable def c173M : Machine 4 := unpackMachine4 1845497207
noncomputable def c173tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc3730dcc04c010c04f0100070c0330330000030000303001
noncomputable def c173tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x303cf0f3c0f33e300ccc3c0fb0f200fb332c0c833203c833e
noncomputable def c173t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c173tl c173tr
noncomputable def c173S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c173t⟩
theorem c173tl_closed : every (GhostNGram.checkLocal c173M c173S 1) c173tl.values = true := by
  decide +kernel
theorem c173tr_closed : every (GhostNGram.checkLocal c173M c173S 1) c173tr.values = true := by
  decide +kernel
theorem c173t_closed : every (GhostNGram.checkLocal c173M c173S 1) c173t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c173tl c173tr (by decide +kernel) c173tl_closed c173tr_closed
noncomputable def c173 : VerifiedNonhalting4 := ⟨c173M,
  GhostNGram.check_neverHalts c173M c173S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c173t_closed)⟩
noncomputable def c174M : Machine 4 := unpackMachine4 1845505207
noncomputable def c174tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x11355559a089b2aacc40011203559a089b0000c180000000040000032151000000035584089b1aacc40
noncomputable def c174tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x8c855228044d598d59000800012280022aac92500010a888040001aac20100086ab24940448018d59
noncomputable def c174tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 8705) c174tll c174tlr
noncomputable def c174trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x22746ab13880005590abe2274000138889d2aaaaa60008001aa9889d0006aa622746aaaa9800200d54b2
noncomputable def c174trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x1135642d5c007aaac84b0112001ad5d3a4d55553301120000c0d3a480003034e9203554cc0079aac84b
noncomputable def c174tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 591944926434) c174trl c174trr
noncomputable def c174t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 89728914) c174tl c174tr
noncomputable def c174S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x190ad55501ab56415561aac55546aa80030000), (unpackWindows 4 3 5 0x227402240020000), c174t⟩
theorem c174tll_closed : every (GhostNGram.checkLocal c174M c174S 2) c174tll.values = true := by
  decide +kernel
theorem c174tlr_closed : every (GhostNGram.checkLocal c174M c174S 2) c174tlr.values = true := by
  decide +kernel
theorem c174tl_closed : every (GhostNGram.checkLocal c174M c174S 2) c174tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 8705) c174tll c174tlr (by decide +kernel) c174tll_closed c174tlr_closed
theorem c174trl_closed : every (GhostNGram.checkLocal c174M c174S 2) c174trl.values = true := by
  decide +kernel
theorem c174trr_closed : every (GhostNGram.checkLocal c174M c174S 2) c174trr.values = true := by
  decide +kernel
theorem c174tr_closed : every (GhostNGram.checkLocal c174M c174S 2) c174tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 591944926434) c174trl c174trr (by decide +kernel) c174trl_closed c174trr_closed
theorem c174t_closed : every (GhostNGram.checkLocal c174M c174S 2) c174t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 89728914) c174tl c174tr (by decide +kernel) c174tl_closed c174tr_closed
noncomputable def c174 : VerifiedNonhalting4 := ⟨c174M,
  GhostNGram.check_neverHalts c174M c174S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c174t_closed)⟩
noncomputable def c175M : Machine 4 := unpackMachine4 1845513207
noncomputable def c175tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcf3000001cc300ccc00f30000c030300cc0000000c00030c0030c0
noncomputable def c175tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x30c8cc3230c340032300c83301ccc073c01cc0043c0100c04030d
noncomputable def c175tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12289) c175tll c175tlr
noncomputable def c175trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcc00c0c03330f8c33e0c00c003e300f80cf2003c8c0f2333c80c3e
noncomputable def c175trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x330fccc3f300f0f03f3c0fcc30f3cc3cf00c3303ccc0c300f
noncomputable def c175tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15363) c175trl c175trr
noncomputable def c175t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49970) c175tl c175tr
noncomputable def c175S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 4 3 2 0xcc3300), c175t⟩
theorem c175tll_closed : every (GhostNGram.checkLocal c175M c175S 2) c175tll.values = true := by
  decide +kernel
theorem c175tlr_closed : every (GhostNGram.checkLocal c175M c175S 2) c175tlr.values = true := by
  decide +kernel
theorem c175tl_closed : every (GhostNGram.checkLocal c175M c175S 2) c175tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12289) c175tll c175tlr (by decide +kernel) c175tll_closed c175tlr_closed
theorem c175trl_closed : every (GhostNGram.checkLocal c175M c175S 2) c175trl.values = true := by
  decide +kernel
theorem c175trr_closed : every (GhostNGram.checkLocal c175M c175S 2) c175trr.values = true := by
  decide +kernel
theorem c175tr_closed : every (GhostNGram.checkLocal c175M c175S 2) c175tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15363) c175trl c175trr (by decide +kernel) c175trl_closed c175trr_closed
theorem c175t_closed : every (GhostNGram.checkLocal c175M c175S 2) c175t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49970) c175tl c175tr (by decide +kernel) c175tl_closed c175tr_closed
noncomputable def c175 : VerifiedNonhalting4 := ⟨c175M,
  GhostNGram.check_neverHalts c175M c175S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c175t_closed)⟩
noncomputable def c176M : Machine 4 := unpackMachine4 1845529207
noncomputable def c176tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc070013004301c300cc000030000300001
noncomputable def c176tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303c03ec0f8c03c0c80f20cf733d00cb0f2
noncomputable def c176t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3841) c176tl c176tr
noncomputable def c176S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c176t⟩
theorem c176tl_closed : every (GhostNGram.checkLocal c176M c176S 1) c176tl.values = true := by
  decide +kernel
theorem c176tr_closed : every (GhostNGram.checkLocal c176M c176S 1) c176tr.values = true := by
  decide +kernel
theorem c176t_closed : every (GhostNGram.checkLocal c176M c176S 1) c176t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3841) c176tl c176tr (by decide +kernel) c176tl_closed c176tr_closed
noncomputable def c176 : VerifiedNonhalting4 := ⟨c176M,
  GhostNGram.check_neverHalts c176M c176S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c176t_closed)⟩
noncomputable def c177M : Machine 4 := unpackMachine4 1845537207
noncomputable def c177tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33013c070013004301c300cc000030000300001
noncomputable def c177tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303c03ec0f8c03c0c80f20cf733d00cb0f2
noncomputable def c177t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3265) c177tl c177tr
noncomputable def c177S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c177t⟩
theorem c177tl_closed : every (GhostNGram.checkLocal c177M c177S 1) c177tl.values = true := by
  decide +kernel
theorem c177tr_closed : every (GhostNGram.checkLocal c177M c177S 1) c177tr.values = true := by
  decide +kernel
theorem c177t_closed : every (GhostNGram.checkLocal c177M c177S 1) c177t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3265) c177tl c177tr (by decide +kernel) c177tl_closed c177tr_closed
noncomputable def c177 : VerifiedNonhalting4 := ⟨c177M,
  GhostNGram.check_neverHalts c177M c177S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c177t_closed)⟩
noncomputable def c178M : Machine 4 := unpackMachine4 1845545207
noncomputable def c178tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3c07f010c04c01f0073010004cc0f3000c00003000c303001
noncomputable def c178tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x303fc0fc0fbcf200f8c03c3cb03203cbf3dccf4f3d00c8cf2
noncomputable def c178t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c178tl c178tr
noncomputable def c178S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c178t⟩
theorem c178tl_closed : every (GhostNGram.checkLocal c178M c178S 1) c178tl.values = true := by
  decide +kernel
theorem c178tr_closed : every (GhostNGram.checkLocal c178M c178S 1) c178tr.values = true := by
  decide +kernel
theorem c178t_closed : every (GhostNGram.checkLocal c178M c178S 1) c178t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c178tl c178tr (by decide +kernel) c178tl_closed c178tr_closed
noncomputable def c178 : VerifiedNonhalting4 := ⟨c178M,
  GhostNGram.check_neverHalts c178M c178S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c178t_closed)⟩
noncomputable def c179M : Machine 4 := unpackMachine4 1845553207
noncomputable def c179tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcf733dcc04c010c04f0100070c0330330000030000303001
noncomputable def c179tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x303cf0f3c0f33e300ccc3c0fb0f200fb332c0c833203c833e
noncomputable def c179t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c179tl c179tr
noncomputable def c179S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c179t⟩
theorem c179tl_closed : every (GhostNGram.checkLocal c179M c179S 1) c179tl.values = true := by
  decide +kernel
theorem c179tr_closed : every (GhostNGram.checkLocal c179M c179S 1) c179tr.values = true := by
  decide +kernel
theorem c179t_closed : every (GhostNGram.checkLocal c179M c179S 1) c179t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c179tl c179tr (by decide +kernel) c179tl_closed c179tr_closed
noncomputable def c179 : VerifiedNonhalting4 := ⟨c179M,
  GhostNGram.check_neverHalts c179M c179S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c179t_closed)⟩
noncomputable def c180M : Machine 4 := unpackMachine4 1845569207
noncomputable def c180tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcf733dcc04c010c04f0100070c0330330000030000303001
noncomputable def c180tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x303cf0f3c0f33e300ccc3c0fb0f200fb332c0c833203c833e
noncomputable def c180t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c180tl c180tr
noncomputable def c180S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c180t⟩
theorem c180tl_closed : every (GhostNGram.checkLocal c180M c180S 1) c180tl.values = true := by
  decide +kernel
theorem c180tr_closed : every (GhostNGram.checkLocal c180M c180S 1) c180tr.values = true := by
  decide +kernel
theorem c180t_closed : every (GhostNGram.checkLocal c180M c180S 1) c180t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c180tl c180tr (by decide +kernel) c180tl_closed c180tr_closed
noncomputable def c180 : VerifiedNonhalting4 := ⟨c180M,
  GhostNGram.check_neverHalts c180M c180S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c180t_closed)⟩
noncomputable def c181M : Machine 4 := unpackMachine4 1845577207
noncomputable def c181tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcf70c13304f010c07301030700133000010300000c003300c300c01
noncomputable def c181tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf0f330cc0f300c33eccf8f0300f80f2c3c833200cb032cccb03e
noncomputable def c181t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13117) c181tl c181tr
noncomputable def c181S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c181t⟩
theorem c181tl_closed : every (GhostNGram.checkLocal c181M c181S 1) c181tl.values = true := by
  decide +kernel
theorem c181tr_closed : every (GhostNGram.checkLocal c181M c181S 1) c181tr.values = true := by
  decide +kernel
theorem c181t_closed : every (GhostNGram.checkLocal c181M c181S 1) c181t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13117) c181tl c181tr (by decide +kernel) c181tl_closed c181tr_closed
noncomputable def c181 : VerifiedNonhalting4 := ⟨c181M,
  GhostNGram.check_neverHalts c181M c181S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c181t_closed)⟩
noncomputable def c182M : Machine 4 := unpackMachine4 1845585207
noncomputable def c182tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x22017be003550c004580d56687e9603559a34bb0000c180000000040000000d561022ec00030600f800d5430
noncomputable def c182tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2000058a7bde6aa35040458018d597e9600635640079aa8d4100086ab26b40fd1aac9ad7bf46ab26b40f79aa8d41
noncomputable def c182tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 27968001) c182tll c182tlr
noncomputable def c182trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x7d5937ea000803556c88bd00005e2d2f400017888bd0006aae03f40355689efd00d55a20008001aabb4bd0006aae
noncomputable def c182trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x7e96001ad5def79aac84f0116001ad5c0079aac84f7bdf564dfa804580003035e960000c0c0f79aac84f
noncomputable def c182tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 66527508458) c182trl c182trr
noncomputable def c182t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 89733010) c182tl c182tr
noncomputable def c182S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x1aa6ab00030000), (unpackWindows 11 3 5 0xf7e80fd697a22f4f7bc0f7800f7e96022c0020000), c182t⟩
theorem c182tll_closed : every (GhostNGram.checkLocal c182M c182S 2) c182tll.values = true := by
  decide +kernel
theorem c182tlr_closed : every (GhostNGram.checkLocal c182M c182S 2) c182tlr.values = true := by
  decide +kernel
theorem c182tl_closed : every (GhostNGram.checkLocal c182M c182S 2) c182tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 27968001) c182tll c182tlr (by decide +kernel) c182tll_closed c182tlr_closed
theorem c182trl_closed : every (GhostNGram.checkLocal c182M c182S 2) c182trl.values = true := by
  decide +kernel
theorem c182trr_closed : every (GhostNGram.checkLocal c182M c182S 2) c182trr.values = true := by
  decide +kernel
theorem c182tr_closed : every (GhostNGram.checkLocal c182M c182S 2) c182tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 66527508458) c182trl c182trr (by decide +kernel) c182trl_closed c182trr_closed
theorem c182t_closed : every (GhostNGram.checkLocal c182M c182S 2) c182t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 89733010) c182tl c182tr (by decide +kernel) c182tl_closed c182tr_closed
noncomputable def c182 : VerifiedNonhalting4 := ⟨c182M,
  GhostNGram.check_neverHalts c182M c182S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c182t_closed)⟩
noncomputable def c183M : Machine 4 := unpackMachine4 1845593207
noncomputable def c183tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3cc0cc3000cc033300c0c000000c0000030030c0
noncomputable def c183tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x32ccc04033d30cf40301000043001cc0043301
noncomputable def c183tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212160) c183tll c183tlr
noncomputable def c183trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc33e000f8c03e00cf80cf200cc800f2303c8ccf2
noncomputable def c183trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3330f0c03f300f0cc3c3cc3cc00c30c30330f3cc3
noncomputable def c183tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12291) c183trl c183trr
noncomputable def c183t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49202) c183tl c183tr
noncomputable def c183S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c183t⟩
theorem c183tll_closed : every (GhostNGram.checkLocal c183M c183S 2) c183tll.values = true := by
  decide +kernel
theorem c183tlr_closed : every (GhostNGram.checkLocal c183M c183S 2) c183tlr.values = true := by
  decide +kernel
theorem c183tl_closed : every (GhostNGram.checkLocal c183M c183S 2) c183tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212160) c183tll c183tlr (by decide +kernel) c183tll_closed c183tlr_closed
theorem c183trl_closed : every (GhostNGram.checkLocal c183M c183S 2) c183trl.values = true := by
  decide +kernel
theorem c183trr_closed : every (GhostNGram.checkLocal c183M c183S 2) c183trr.values = true := by
  decide +kernel
theorem c183tr_closed : every (GhostNGram.checkLocal c183M c183S 2) c183tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12291) c183trl c183trr (by decide +kernel) c183trl_closed c183trr_closed
theorem c183t_closed : every (GhostNGram.checkLocal c183M c183S 2) c183t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49202) c183tl c183tr (by decide +kernel) c183tl_closed c183tr_closed
noncomputable def c183 : VerifiedNonhalting4 := ⟨c183M,
  GhostNGram.check_neverHalts c183M c183S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c183t_closed)⟩
noncomputable def c184M : Machine 4 := unpackMachine4 3125441207
noncomputable def c184tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc3010cc04c00100c0703013030000010000000c0c03030001
noncomputable def c184tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcc03f003e0c00c300fc03c8c0f2000cb0032003c8003e
noncomputable def c184t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209665) c184tl c184tr
noncomputable def c184S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 5 3 2 0x330ccc00), c184t⟩
theorem c184tl_closed : every (GhostNGram.checkLocal c184M c184S 2) c184tl.values = true := by
  decide +kernel
theorem c184tr_closed : every (GhostNGram.checkLocal c184M c184S 2) c184tr.values = true := by
  decide +kernel
theorem c184t_closed : every (GhostNGram.checkLocal c184M c184S 2) c184t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209665) c184tl c184tr (by decide +kernel) c184tl_closed c184tr_closed
noncomputable def c184 : VerifiedNonhalting4 := ⟨c184M,
  GhostNGram.check_neverHalts c184M c184S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c184t_closed)⟩
noncomputable def c185M : Machine 4 := unpackMachine4 4405449207
noncomputable def c185tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf01c004301cc04cc000000c0c300001
noncomputable def c185tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0f00fb03e300c0f2cc34032c0cb0f2
noncomputable def c185t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 781) c185tl c185tr
noncomputable def c185S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c185t⟩
theorem c185tl_closed : every (GhostNGram.checkLocal c185M c185S 1) c185tl.values = true := by
  decide +kernel
theorem c185tr_closed : every (GhostNGram.checkLocal c185M c185S 1) c185tr.values = true := by
  decide +kernel
theorem c185t_closed : every (GhostNGram.checkLocal c185M c185S 1) c185t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 781) c185tl c185tr (by decide +kernel) c185tl_closed c185tr_closed
noncomputable def c185 : VerifiedNonhalting4 := ⟨c185M,
  GhostNGram.check_neverHalts c185M c185S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c185t_closed)⟩
noncomputable def c186M : Machine 4 := unpackMachine4 4405457207
noncomputable def c186tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x304301cc04f01330000100000c0c303001
noncomputable def c186tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0f00fb03e300c0f2cc34032c0cb0f2
noncomputable def c186t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 781) c186tl c186tr
noncomputable def c186S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c186t⟩
theorem c186tl_closed : every (GhostNGram.checkLocal c186M c186S 1) c186tl.values = true := by
  decide +kernel
theorem c186tr_closed : every (GhostNGram.checkLocal c186M c186S 1) c186tr.values = true := by
  decide +kernel
theorem c186t_closed : every (GhostNGram.checkLocal c186M c186S 1) c186t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 781) c186tl c186tr (by decide +kernel) c186tl_closed c186tr_closed
noncomputable def c186 : VerifiedNonhalting4 := ⟨c186M,
  GhostNGram.check_neverHalts c186M c186S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c186t_closed)⟩
noncomputable def c187M : Machine 4 := unpackMachine4 4405465207
noncomputable def c187tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf01c004301cc04cc000000c0c300001
noncomputable def c187tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0f00fb03e300c0f2cc34032c0cb0f2
noncomputable def c187t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 781) c187tl c187tr
noncomputable def c187S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c187t⟩
theorem c187tl_closed : every (GhostNGram.checkLocal c187M c187S 1) c187tl.values = true := by
  decide +kernel
theorem c187tr_closed : every (GhostNGram.checkLocal c187M c187S 1) c187tr.values = true := by
  decide +kernel
theorem c187t_closed : every (GhostNGram.checkLocal c187M c187S 1) c187t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 781) c187tl c187tr (by decide +kernel) c187tl_closed c187tr_closed
noncomputable def c187 : VerifiedNonhalting4 := ⟨c187M,
  GhostNGram.check_neverHalts c187M c187S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c187t_closed)⟩
noncomputable def c188M : Machine 4 := unpackMachine4 4405473207
noncomputable def c188tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x32c0c830dcc04f01cc34001c0070c000000c03300301
noncomputable def c188tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc0f3c3c0c3300cf03330f03e0cfb0f2ccc80f200fb33e
noncomputable def c188t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c188tl c188tr
noncomputable def c188S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c188t⟩
theorem c188tl_closed : every (GhostNGram.checkLocal c188M c188S 1) c188tl.values = true := by
  decide +kernel
theorem c188tr_closed : every (GhostNGram.checkLocal c188M c188S 1) c188tr.values = true := by
  decide +kernel
theorem c188t_closed : every (GhostNGram.checkLocal c188M c188S 1) c188t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c188tl c188tr (by decide +kernel) c188tl_closed c188tr_closed
noncomputable def c188 : VerifiedNonhalting4 := ⟨c188M,
  GhostNGram.check_neverHalts c188M c188S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c188t_closed)⟩
noncomputable def c189M : Machine 4 := unpackMachine4 4405489207
noncomputable def c189tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30d003700dcc04c010c04f0100070c03300c0000030000303001
noncomputable def c189tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf0f330cc0f300c33eccf8f0300f80f2c3c833200cb032cccb03e
noncomputable def c189t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13069) c189tl c189tr
noncomputable def c189S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c189t⟩
theorem c189tl_closed : every (GhostNGram.checkLocal c189M c189S 1) c189tl.values = true := by
  decide +kernel
theorem c189tr_closed : every (GhostNGram.checkLocal c189M c189S 1) c189tr.values = true := by
  decide +kernel
theorem c189t_closed : every (GhostNGram.checkLocal c189M c189S 1) c189t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13069) c189tl c189tr (by decide +kernel) c189tl_closed c189tr_closed
noncomputable def c189 : VerifiedNonhalting4 := ⟨c189M,
  GhostNGram.check_neverHalts c189M c189S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c189t_closed)⟩
noncomputable def c190M : Machine 4 := unpackMachine4 4405497207
noncomputable def c190tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x330d00c8f010c073010c34001c0070c000000c03300c01
noncomputable def c190tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc0f3c3cf03ccf8c03330c03ec0f80f20ccb332c3c833e
noncomputable def c190t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c190tl c190tr
noncomputable def c190S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c190t⟩
theorem c190tl_closed : every (GhostNGram.checkLocal c190M c190S 1) c190tl.values = true := by
  decide +kernel
theorem c190tr_closed : every (GhostNGram.checkLocal c190M c190S 1) c190tr.values = true := by
  decide +kernel
theorem c190t_closed : every (GhostNGram.checkLocal c190M c190S 1) c190t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c190tl c190tr (by decide +kernel) c190tl_closed c190tr_closed
noncomputable def c190 : VerifiedNonhalting4 := ⟨c190M,
  GhostNGram.check_neverHalts c190M c190S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c190t_closed)⟩
noncomputable def c191M : Machine 4 := unpackMachine4 4405505207
noncomputable def c191tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x20006aa600015d49e4889b0000c9a000800012280021aba9250008aaea4940026a1548a00010a88804044d555d580000000880400000d5610000000004000006a15100011203575600001aac201
noncomputable def c191tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x4db203555ad36cd55556b0112001ad5c0079aba84b001eaaea12c044d750b5701120000c0c89b1aaaae6226caaaab9889b2abacc200015d42af889b1abacc2226c001ab9936c8000303
noncomputable def c191t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 537744562) c191tl c191tr
noncomputable def c191S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x155d1abad42b555406ad75055546aa80030000), (unpackWindows 4 3 5 0x226c02240020000), c191t⟩
theorem c191tl_closed : every (GhostNGram.checkLocal c191M c191S 2) c191tl.values = true := by
  decide +kernel
theorem c191tr_closed : every (GhostNGram.checkLocal c191M c191S 2) c191tr.values = true := by
  decide +kernel
theorem c191t_closed : every (GhostNGram.checkLocal c191M c191S 2) c191t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 537744562) c191tl c191tr (by decide +kernel) c191tl_closed c191tr_closed
noncomputable def c191 : VerifiedNonhalting4 := ⟨c191M,
  GhostNGram.check_neverHalts c191M c191S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c191t_closed)⟩
noncomputable def c192M : Machine 4 := unpackMachine4 4405513207
noncomputable def c192tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30dcf300000100c0730c00000000c00c3003cc0
noncomputable def c192tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xccf2003c8c0f2033c8cc32000c8c032030c8c332
noncomputable def c192tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49933) c192tll c192tlr
noncomputable def c192trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33c03cc00c0c030f00cc33e300f80c3e330f83003
noncomputable def c192trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3330f0f03f3c0f0cc3c300fccc0f30c3cf30f300f
noncomputable def c192tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13059) c192trl c192trr
noncomputable def c192t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62) c192tl c192tr
noncomputable def c192S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 4 3 2 0xcc3300), c192t⟩
theorem c192tll_closed : every (GhostNGram.checkLocal c192M c192S 2) c192tll.values = true := by
  decide +kernel
theorem c192tlr_closed : every (GhostNGram.checkLocal c192M c192S 2) c192tlr.values = true := by
  decide +kernel
theorem c192tl_closed : every (GhostNGram.checkLocal c192M c192S 2) c192tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49933) c192tll c192tlr (by decide +kernel) c192tll_closed c192tlr_closed
theorem c192trl_closed : every (GhostNGram.checkLocal c192M c192S 2) c192trl.values = true := by
  decide +kernel
theorem c192trr_closed : every (GhostNGram.checkLocal c192M c192S 2) c192trr.values = true := by
  decide +kernel
theorem c192tr_closed : every (GhostNGram.checkLocal c192M c192S 2) c192tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13059) c192trl c192trr (by decide +kernel) c192trl_closed c192trr_closed
theorem c192t_closed : every (GhostNGram.checkLocal c192M c192S 2) c192t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62) c192tl c192tr (by decide +kernel) c192tl_closed c192tr_closed
noncomputable def c192 : VerifiedNonhalting4 := ⟨c192M,
  GhostNGram.check_neverHalts c192M c192S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c192t_closed)⟩
noncomputable def c193M : Machine 4 := unpackMachine4 4405529207
noncomputable def c193tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf01c004301cc04cc000000c0c300001
noncomputable def c193tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0f00fb03e300c0f2ccf4032c0cb0f2
noncomputable def c193t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c193tl c193tr
noncomputable def c193S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c193t⟩
theorem c193tl_closed : every (GhostNGram.checkLocal c193M c193S 1) c193tl.values = true := by
  decide +kernel
theorem c193tr_closed : every (GhostNGram.checkLocal c193M c193S 1) c193tr.values = true := by
  decide +kernel
theorem c193t_closed : every (GhostNGram.checkLocal c193M c193S 1) c193t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c193tl c193tr (by decide +kernel) c193tl_closed c193tr_closed
noncomputable def c193 : VerifiedNonhalting4 := ⟨c193M,
  GhostNGram.check_neverHalts c193M c193S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c193t_closed)⟩
noncomputable def c194M : Machine 4 := unpackMachine4 4405537207
noncomputable def c194tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3304301cc04f01330000100000c0c303001
noncomputable def c194tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0f00fb03e300c0f2ccf4032c0cb0f2
noncomputable def c194t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c194tl c194tr
noncomputable def c194S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c194t⟩
theorem c194tl_closed : every (GhostNGram.checkLocal c194M c194S 1) c194tl.values = true := by
  decide +kernel
theorem c194tr_closed : every (GhostNGram.checkLocal c194M c194S 1) c194tr.values = true := by
  decide +kernel
theorem c194t_closed : every (GhostNGram.checkLocal c194M c194S 1) c194t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c194tl c194tr (by decide +kernel) c194tl_closed c194tr_closed
noncomputable def c194 : VerifiedNonhalting4 := ⟨c194M,
  GhostNGram.check_neverHalts c194M c194S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c194t_closed)⟩
noncomputable def c195M : Machine 4 := unpackMachine4 4405545207
noncomputable def c195tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33dccf4f010c07301fc07cc000070c000000c03303001
noncomputable def c195tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x303fc0f00fb03e300f0f233cb032fcf403203cbcf2
noncomputable def c195t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3901) c195tl c195tr
noncomputable def c195S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c195t⟩
theorem c195tl_closed : every (GhostNGram.checkLocal c195M c195S 1) c195tl.values = true := by
  decide +kernel
theorem c195tr_closed : every (GhostNGram.checkLocal c195M c195S 1) c195tr.values = true := by
  decide +kernel
theorem c195t_closed : every (GhostNGram.checkLocal c195M c195S 1) c195t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3901) c195tl c195tr (by decide +kernel) c195tl_closed c195tr_closed
noncomputable def c195 : VerifiedNonhalting4 := ⟨c195M,
  GhostNGram.check_neverHalts c195M c195S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c195t_closed)⟩
noncomputable def c196M : Machine 4 := unpackMachine4 4405553207
noncomputable def c196tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x32c0c833dcc04f01ccf4001c0070c000000c03300301
noncomputable def c196tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x303cf0f300cf03330f03e0cfb0f2ccc80f200fb33e
noncomputable def c196t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c196tl c196tr
noncomputable def c196S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c196t⟩
theorem c196tl_closed : every (GhostNGram.checkLocal c196M c196S 1) c196tl.values = true := by
  decide +kernel
theorem c196tr_closed : every (GhostNGram.checkLocal c196M c196S 1) c196tr.values = true := by
  decide +kernel
theorem c196t_closed : every (GhostNGram.checkLocal c196M c196S 1) c196t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c196tl c196tr (by decide +kernel) c196tl_closed c196tr_closed
noncomputable def c196 : VerifiedNonhalting4 := ⟨c196M,
  GhostNGram.check_neverHalts c196M c196S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c196t_closed)⟩
noncomputable def c197M : Machine 4 := unpackMachine4 4405569207
noncomputable def c197tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x32c0c833dcc04f01ccf4001c0070c000000c03300301
noncomputable def c197tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x303cf0f300cf03330f03e0cfb0f2ccc80f200fb33e
noncomputable def c197t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c197tl c197tr
noncomputable def c197S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c197t⟩
theorem c197tl_closed : every (GhostNGram.checkLocal c197M c197S 1) c197tl.values = true := by
  decide +kernel
theorem c197tr_closed : every (GhostNGram.checkLocal c197M c197S 1) c197tr.values = true := by
  decide +kernel
theorem c197t_closed : every (GhostNGram.checkLocal c197M c197S 1) c197t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c197tl c197tr (by decide +kernel) c197tl_closed c197tr_closed
noncomputable def c197 : VerifiedNonhalting4 := ⟨c197M,
  GhostNGram.check_neverHalts c197M c197S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c197t_closed)⟩
noncomputable def c198M : Machine 4 := unpackMachine4 4405577207
noncomputable def c198tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcf733dc304f010304cc10c04001c0070c000000c03303301
noncomputable def c198tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x303cf0f3c0f33e300ccc3c0fb0f200fb332c0c833203c833e
noncomputable def c198t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c198tl c198tr
noncomputable def c198S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c198t⟩
theorem c198tl_closed : every (GhostNGram.checkLocal c198M c198S 1) c198tl.values = true := by
  decide +kernel
theorem c198tr_closed : every (GhostNGram.checkLocal c198M c198S 1) c198tr.values = true := by
  decide +kernel
theorem c198t_closed : every (GhostNGram.checkLocal c198M c198S 1) c198t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c198tl c198tr (by decide +kernel) c198tl_closed c198tr_closed
noncomputable def c198 : VerifiedNonhalting4 := ⟨c198M,
  GhostNGram.check_neverHalts c198M c198S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c198t_closed)⟩
noncomputable def c199M : Machine 4 := unpackMachine4 4405585207
noncomputable def c199tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x869e22940000002201000069a8805ae480d3c500000000040000000d35100112034f1436e480d3c50
noncomputable def c199tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x8034d2a9c9a0000b9a0008001a6980004f116926edc69e22977b71a788a50008000122889a0000b9a
noncomputable def c199tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 57741379749) c199tll c199tlr
noncomputable def c199trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xdedc034d3880d700d34e26edc034d38889a00069de03773c476e9bbdcf11dbadef73c476e9c9a00069de
noncomputable def c199trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xdb92001a93c0448006a4f6b92001a93dbbd9a787474d2e0000c0c0069a78747037669e1d1f7bd9a78747
noncomputable def c199tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 18387829507) c199trl c199trr
noncomputable def c199t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1827741114) c199tl c199tr
noncomputable def c199S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x34f0034c0030000), (unpackWindows 14 3 5 0x37bdb77b0376e4d089a6f6e6edc06b8006edc96b9202240020000), c199t⟩
theorem c199tll_closed : every (GhostNGram.checkLocal c199M c199S 2) c199tll.values = true := by
  decide +kernel
theorem c199tlr_closed : every (GhostNGram.checkLocal c199M c199S 2) c199tlr.values = true := by
  decide +kernel
theorem c199tl_closed : every (GhostNGram.checkLocal c199M c199S 2) c199tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 57741379749) c199tll c199tlr (by decide +kernel) c199tll_closed c199tlr_closed
theorem c199trl_closed : every (GhostNGram.checkLocal c199M c199S 2) c199trl.values = true := by
  decide +kernel
theorem c199trr_closed : every (GhostNGram.checkLocal c199M c199S 2) c199trr.values = true := by
  decide +kernel
theorem c199tr_closed : every (GhostNGram.checkLocal c199M c199S 2) c199tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 18387829507) c199trl c199trr (by decide +kernel) c199trl_closed c199trr_closed
theorem c199t_closed : every (GhostNGram.checkLocal c199M c199S 2) c199t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1827741114) c199tl c199tr (by decide +kernel) c199tl_closed c199tr_closed
noncomputable def c199 : VerifiedNonhalting4 := ⟨c199M,
  GhostNGram.check_neverHalts c199M c199S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c199t_closed)⟩
noncomputable def c200M : Machine 4 := unpackMachine4 4405593207
noncomputable def c200tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x303c80332003c8003200cf4c33d300c800010f3033cc0cc30000000030030c0033000301
noncomputable def c200tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3330fcc03c330fcf30c0cc30f30c300fcc00cc33e0c00cc03e333c8003e00cf830c3
noncomputable def c200t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3314) c200tl c200tr
noncomputable def c200S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c200t⟩
theorem c200tl_closed : every (GhostNGram.checkLocal c200M c200S 2) c200tl.values = true := by
  decide +kernel
theorem c200tr_closed : every (GhostNGram.checkLocal c200M c200S 2) c200tr.values = true := by
  decide +kernel
theorem c200t_closed : every (GhostNGram.checkLocal c200M c200S 2) c200t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3314) c200tl c200tr (by decide +kernel) c200tl_closed c200tr_closed
noncomputable def c200 : VerifiedNonhalting4 := ⟨c200M,
  GhostNGram.check_neverHalts c200M c200S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c200t_closed)⟩
noncomputable def c201M : Machine 4 := unpackMachine4 5685441227
noncomputable def c201t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc0f300fc0330f80f200fb00300c80010c0400c00000c00330c32
noncomputable def c201S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c201t⟩
theorem c201t_closed : every (GhostNGram.checkLocal c201M c201S 1) c201t.values = true := by
  decide +kernel
noncomputable def c201 : VerifiedNonhalting4 := ⟨c201M,
  GhostNGram.check_neverHalts c201M c201S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c201t_closed)⟩
noncomputable def c202M : Machine 4 := unpackMachine4 5685441267
noncomputable def c202t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf00cc0fc00c03e30f8c0330c830100c80cc00000c000040f2
noncomputable def c202S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c202t⟩
theorem c202t_closed : every (GhostNGram.checkLocal c202M c202S 1) c202t.values = true := by
  decide +kernel
noncomputable def c202 : VerifiedNonhalting4 := ⟨c202M,
  GhostNGram.check_neverHalts c202M c202S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c202t_closed)⟩
noncomputable def c203M : Machine 4 := unpackMachine4 5685441287
noncomputable def c203t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x303fc03003f00330f8003300c0f200c8c32000400003000cc0c0403e
noncomputable def c203S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c203t⟩
theorem c203t_closed : every (GhostNGram.checkLocal c203M c203S 1) c203t.values = true := by
  decide +kernel
noncomputable def c203 : VerifiedNonhalting4 := ⟨c203M,
  GhostNGram.check_neverHalts c203M c203S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c203t_closed)⟩
noncomputable def c204M : Machine 4 := unpackMachine4 5685441327
noncomputable def c204tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3e30f8f3230c833203c80010c040c000003000330032
noncomputable def c204tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x303cf0fc30ccc3f30f3033c0cc033cfb003f00ff03
noncomputable def c204t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 830) c204tl c204tr
noncomputable def c204S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c204t⟩
theorem c204tl_closed : every (GhostNGram.checkLocal c204M c204S 1) c204tl.values = true := by
  decide +kernel
theorem c204tr_closed : every (GhostNGram.checkLocal c204M c204S 1) c204tr.values = true := by
  decide +kernel
theorem c204t_closed : every (GhostNGram.checkLocal c204M c204S 1) c204t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 830) c204tl c204tr (by decide +kernel) c204tl_closed c204tr_closed
noncomputable def c204 : VerifiedNonhalting4 := ⟨c204M,
  GhostNGram.check_neverHalts c204M c204S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c204t_closed)⟩
noncomputable def c205M : Machine 4 := unpackMachine4 5685441347
noncomputable def c205t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf00cc0fc00c03e30f8c0330c830100c80cc00000c000040f2
noncomputable def c205S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c205t⟩
theorem c205t_closed : every (GhostNGram.checkLocal c205M c205S 1) c205t.values = true := by
  decide +kernel
noncomputable def c205 : VerifiedNonhalting4 := ⟨c205M,
  GhostNGram.check_neverHalts c205M c205S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c205t_closed)⟩
noncomputable def c206M : Machine 4 := unpackMachine4 5685441367
noncomputable def c206tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf8c3e0cc8f3203c830100c80cc00000c00004c32
noncomputable def c206tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x303cf0fc30ccc3f30f3033c0cc033cfb003f00ff03
noncomputable def c206t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 830) c206tl c206tr
noncomputable def c206S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c206t⟩
theorem c206tl_closed : every (GhostNGram.checkLocal c206M c206S 1) c206tl.values = true := by
  decide +kernel
theorem c206tr_closed : every (GhostNGram.checkLocal c206M c206S 1) c206tr.values = true := by
  decide +kernel
theorem c206t_closed : every (GhostNGram.checkLocal c206M c206S 1) c206t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 830) c206tl c206tr (by decide +kernel) c206tl_closed c206tr_closed
noncomputable def c206 : VerifiedNonhalting4 := ⟨c206M,
  GhostNGram.check_neverHalts c206M c206S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c206t_closed)⟩
noncomputable def c207M : Machine 4 := unpackMachine4 5685441387
noncomputable def c207tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3e0cf80f20cc8f3200f830100c80cc00000c00004c32
noncomputable def c207tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x303cf0fc30ccc3f30f3033c0fc03c00cc030c0ff03
noncomputable def c207t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3902) c207tl c207tr
noncomputable def c207S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c207t⟩
theorem c207tl_closed : every (GhostNGram.checkLocal c207M c207S 1) c207tl.values = true := by
  decide +kernel
theorem c207tr_closed : every (GhostNGram.checkLocal c207M c207S 1) c207tr.values = true := by
  decide +kernel
theorem c207t_closed : every (GhostNGram.checkLocal c207M c207S 1) c207t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3902) c207tl c207tr (by decide +kernel) c207tl_closed c207tr_closed
noncomputable def c207 : VerifiedNonhalting4 := ⟨c207M,
  GhostNGram.check_neverHalts c207M c207S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c207t_closed)⟩
noncomputable def c208M : Machine 4 := unpackMachine4 5685441467
noncomputable def c208t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf00cc0fc00c03e30f8c0330c830100c80fc00000c000040f2
noncomputable def c208S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c208t⟩
theorem c208t_closed : every (GhostNGram.checkLocal c208M c208S 1) c208t.values = true := by
  decide +kernel
noncomputable def c208 : VerifiedNonhalting4 := ⟨c208M,
  GhostNGram.check_neverHalts c208M c208S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c208t_closed)⟩
noncomputable def c209M : Machine 4 := unpackMachine4 5685441487
noncomputable def c209t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf00cc0fc00c03e30f8c0330c830100c80fc00000c000040f2
noncomputable def c209S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c209t⟩
theorem c209t_closed : every (GhostNGram.checkLocal c209M c209S 1) c209t.values = true := by
  decide +kernel
noncomputable def c209 : VerifiedNonhalting4 := ⟨c209M,
  GhostNGram.check_neverHalts c209M c209S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c209t_closed)⟩
noncomputable def c210M : Machine 4 := unpackMachine4 5685441587
noncomputable def c210tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf2033c80f32000c830320fcc80cfc000040cc00000000c0003f00301
noncomputable def c210tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc03c3f0f30f0c33c33cf0c30033c00c3f3e0c0f80f3e3000c03c3
noncomputable def c210t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62) c210tl c210tr
noncomputable def c210S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xfcc3f00), (unpackWindows 2 3 2 0xc0), c210t⟩
theorem c210tl_closed : every (GhostNGram.checkLocal c210M c210S 2) c210tl.values = true := by
  decide +kernel
theorem c210tr_closed : every (GhostNGram.checkLocal c210M c210S 2) c210tr.values = true := by
  decide +kernel
theorem c210t_closed : every (GhostNGram.checkLocal c210M c210S 2) c210t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62) c210tl c210tr (by decide +kernel) c210tl_closed c210tr_closed
noncomputable def c210 : VerifiedNonhalting4 := ⟨c210M,
  GhostNGram.check_neverHalts c210M c210S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c210t_closed)⟩
noncomputable def c211M : Machine 4 := unpackMachine4 8245441467
noncomputable def c211t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf00cc0f30f80f200f8c0300c80010c0403c00000c003f0c32
noncomputable def c211S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c211t⟩
theorem c211t_closed : every (GhostNGram.checkLocal c211M c211S 1) c211t.values = true := by
  decide +kernel
noncomputable def c211 : VerifiedNonhalting4 := ⟨c211M,
  GhostNGram.check_neverHalts c211M c211S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c211t_closed)⟩
noncomputable def c212M : Machine 4 := unpackMachine4 9525537207
noncomputable def c212tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf013304c010c07301330000100000c0c303001
noncomputable def c212tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc03303f0f200fb03e00cb032c0f433dccf40f2
noncomputable def c212t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c212tl c212tr
noncomputable def c212S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c212t⟩
theorem c212tl_closed : every (GhostNGram.checkLocal c212M c212S 1) c212tl.values = true := by
  decide +kernel
theorem c212tr_closed : every (GhostNGram.checkLocal c212M c212S 1) c212tr.values = true := by
  decide +kernel
theorem c212t_closed : every (GhostNGram.checkLocal c212M c212S 1) c212t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c212tl c212tr (by decide +kernel) c212tl_closed c212tr_closed
noncomputable def c212 : VerifiedNonhalting4 := ⟨c212M,
  GhostNGram.check_neverHalts c212M c212S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c212t_closed)⟩
noncomputable def c213M : Machine 4 := unpackMachine4 14645449207
noncomputable def c213tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x301cc04001c004c0103030c00003000f000cc0
noncomputable def c213tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0330ff0f200fb03e00cb032303430dcc340f2
noncomputable def c213t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3841) c213tl c213tr
noncomputable def c213S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c213t⟩
theorem c213tl_closed : every (GhostNGram.checkLocal c213M c213S 1) c213tl.values = true := by
  decide +kernel
theorem c213tr_closed : every (GhostNGram.checkLocal c213M c213S 1) c213tr.values = true := by
  decide +kernel
theorem c213t_closed : every (GhostNGram.checkLocal c213M c213S 1) c213t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3841) c213tl c213tr (by decide +kernel) c213tl_closed c213tr_closed
noncomputable def c213 : VerifiedNonhalting4 := ⟨c213M,
  GhostNGram.check_neverHalts c213M c213S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c213t_closed)⟩
noncomputable def c214M : Machine 4 := unpackMachine4 14645457207
noncomputable def c214tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c070010c07301c300cc00003c000300001
noncomputable def c214tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30fc03ec0f8c0300c80f2303430dcc370f2
noncomputable def c214t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c214tl c214tr
noncomputable def c214S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c214t⟩
theorem c214tl_closed : every (GhostNGram.checkLocal c214M c214S 1) c214tl.values = true := by
  decide +kernel
theorem c214tr_closed : every (GhostNGram.checkLocal c214M c214S 1) c214tr.values = true := by
  decide +kernel
theorem c214t_closed : every (GhostNGram.checkLocal c214M c214S 1) c214t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c214tl c214tr (by decide +kernel) c214tl_closed c214tr_closed
noncomputable def c214 : VerifiedNonhalting4 := ⟨c214M,
  GhostNGram.check_neverHalts c214M c214S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c214t_closed)⟩
noncomputable def c215M : Machine 4 := unpackMachine4 14645465207
noncomputable def c215tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c070010c07301c300cc00003c000300001
noncomputable def c215tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30fc03ec0f8c03c0c80f20c3730d00cb0f2
noncomputable def c215t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c215tl c215tr
noncomputable def c215S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c215t⟩
theorem c215tl_closed : every (GhostNGram.checkLocal c215M c215S 1) c215tl.values = true := by
  decide +kernel
theorem c215tr_closed : every (GhostNGram.checkLocal c215M c215S 1) c215tr.values = true := by
  decide +kernel
theorem c215t_closed : every (GhostNGram.checkLocal c215M c215S 1) c215t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c215tl c215tr (by decide +kernel) c215tl_closed c215tr_closed
noncomputable def c215 : VerifiedNonhalting4 := ⟨c215M,
  GhostNGram.check_neverHalts c215M c215S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c215t_closed)⟩
noncomputable def c216M : Machine 4 := unpackMachine4 14645497207
noncomputable def c216t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x300cc3f00c80f200f830100340c00003c000004c0d
noncomputable def c216S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c216t⟩
theorem c216t_closed : every (GhostNGram.checkLocal c216M c216S 1) c216t.values = true := by
  decide +kernel
noncomputable def c216 : VerifiedNonhalting4 := ⟨c216M,
  GhostNGram.check_neverHalts c216M c216S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c216t_closed)⟩
noncomputable def c217M : Machine 4 := unpackMachine4 14645505207
noncomputable def c217t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0330fc03203c803e00043010003c000300c0d
noncomputable def c217S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c217t⟩
theorem c217t_closed : every (GhostNGram.checkLocal c217M c217S 1) c217t.values = true := by
  decide +kernel
noncomputable def c217 : VerifiedNonhalting4 := ⟨c217M,
  GhostNGram.check_neverHalts c217M c217S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c217t_closed)⟩
noncomputable def c218M : Machine 4 := unpackMachine4 14645513207
noncomputable def c218t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc3f300c03f00f803203c800300340010c07c000000c000300c0d
noncomputable def c218S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c218t⟩
theorem c218t_closed : every (GhostNGram.checkLocal c218M c218S 1) c218t.values = true := by
  decide +kernel
noncomputable def c218 : VerifiedNonhalting4 := ⟨c218M,
  GhostNGram.check_neverHalts c218M c218S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c218t_closed)⟩
noncomputable def c219M : Machine 4 := unpackMachine4 14645529207
noncomputable def c219t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0330fc03203c803e00043010003c000300c3d
noncomputable def c219S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c219t⟩
theorem c219t_closed : every (GhostNGram.checkLocal c219M c219S 1) c219t.values = true := by
  decide +kernel
noncomputable def c219 : VerifiedNonhalting4 := ⟨c219M,
  GhostNGram.check_neverHalts c219M c219S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c219t_closed)⟩
noncomputable def c220M : Machine 4 := unpackMachine4 14645537207
noncomputable def c220tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfc04cc1cc07c010c04f010004cc0f3000c00003c00c303001
noncomputable def c220tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x300cc3f00f80f2c3cb03e00c8f3dfcf433d30f7c3dccf7032
noncomputable def c220t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15553) c220tl c220tr
noncomputable def c220S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c220t⟩
theorem c220tl_closed : every (GhostNGram.checkLocal c220M c220S 1) c220tl.values = true := by
  decide +kernel
theorem c220tr_closed : every (GhostNGram.checkLocal c220M c220S 1) c220tr.values = true := by
  decide +kernel
theorem c220t_closed : every (GhostNGram.checkLocal c220M c220S 1) c220t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15553) c220tl c220tr (by decide +kernel) c220tl_closed c220tr_closed
noncomputable def c220 : VerifiedNonhalting4 := ⟨c220M,
  GhostNGram.check_neverHalts c220M c220S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c220t_closed)⟩
noncomputable def c221M : Machine 4 := unpackMachine4 15925449207
noncomputable def c221tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c07f01f004301cc07cc000070c000000c03303001
noncomputable def c221tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0330ff0f200fb03e00cb032cc34f0dfc340f2
noncomputable def c221t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 781) c221tl c221tr
noncomputable def c221S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c221t⟩
theorem c221tl_closed : every (GhostNGram.checkLocal c221M c221S 1) c221tl.values = true := by
  decide +kernel
theorem c221tr_closed : every (GhostNGram.checkLocal c221M c221S 1) c221tr.values = true := by
  decide +kernel
theorem c221t_closed : every (GhostNGram.checkLocal c221M c221S 1) c221t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 781) c221tl c221tr (by decide +kernel) c221tl_closed c221tr_closed
noncomputable def c221 : VerifiedNonhalting4 := ⟨c221M,
  GhostNGram.check_neverHalts c221M c221S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c221t_closed)⟩
noncomputable def c222M : Machine 4 := unpackMachine4 15925457207
noncomputable def c222tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f010307301f0043013c07cc000070c000000c03303001
noncomputable def c222tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x300cc3fc3c803ec0f8032c0c8f0d0c3730dfc340f2
noncomputable def c222t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12481) c222tl c222tr
noncomputable def c222S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c222t⟩
theorem c222tl_closed : every (GhostNGram.checkLocal c222M c222S 1) c222tl.values = true := by
  decide +kernel
theorem c222tr_closed : every (GhostNGram.checkLocal c222M c222S 1) c222tr.values = true := by
  decide +kernel
theorem c222t_closed : every (GhostNGram.checkLocal c222M c222S 1) c222t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12481) c222tl c222tr (by decide +kernel) c222tl_closed c222tr_closed
noncomputable def c222 : VerifiedNonhalting4 := ⟨c222M,
  GhostNGram.check_neverHalts c222M c222S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c222t_closed)⟩
noncomputable def c223M : Machine 4 := unpackMachine4 15925465207
noncomputable def c223tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c07f01f004301cc07cc000070c000000c03303001
noncomputable def c223tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0330ff0f200fb03e00cb032cc34f0dfc340f2
noncomputable def c223t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 781) c223tl c223tr
noncomputable def c223S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c223t⟩
theorem c223tl_closed : every (GhostNGram.checkLocal c223M c223S 1) c223tl.values = true := by
  decide +kernel
theorem c223tr_closed : every (GhostNGram.checkLocal c223M c223S 1) c223tr.values = true := by
  decide +kernel
theorem c223t_closed : every (GhostNGram.checkLocal c223M c223S 1) c223t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 781) c223tl c223tr (by decide +kernel) c223tl_closed c223tr_closed
noncomputable def c223 : VerifiedNonhalting4 := ⟨c223M,
  GhostNGram.check_neverHalts c223M c223S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c223t_closed)⟩
noncomputable def c224M : Machine 4 := unpackMachine4 15925497207
noncomputable def c224tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0100070013004cc000000c0c303cc0
noncomputable def c224tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03700d3037cc1cc04f01fc0400d
noncomputable def c224tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 769) c224tll c224tlr
noncomputable def c224trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f20ccb33203c8032cc34f0dfc37032
noncomputable def c224trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cfccc330fcc03c0f833eccf8f03
noncomputable def c224tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c224trl c224trr
noncomputable def c224t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 781) c224tl c224tr
noncomputable def c224S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c224t⟩
theorem c224tll_closed : every (GhostNGram.checkLocal c224M c224S 1) c224tll.values = true := by
  decide +kernel
theorem c224tlr_closed : every (GhostNGram.checkLocal c224M c224S 1) c224tlr.values = true := by
  decide +kernel
theorem c224tl_closed : every (GhostNGram.checkLocal c224M c224S 1) c224tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 769) c224tll c224tlr (by decide +kernel) c224tll_closed c224tlr_closed
theorem c224trl_closed : every (GhostNGram.checkLocal c224M c224S 1) c224trl.values = true := by
  decide +kernel
theorem c224trr_closed : every (GhostNGram.checkLocal c224M c224S 1) c224trr.values = true := by
  decide +kernel
theorem c224tr_closed : every (GhostNGram.checkLocal c224M c224S 1) c224tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c224trl c224trr (by decide +kernel) c224trl_closed c224trr_closed
theorem c224t_closed : every (GhostNGram.checkLocal c224M c224S 1) c224t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 781) c224tl c224tr (by decide +kernel) c224tl_closed c224tr_closed
noncomputable def c224 : VerifiedNonhalting4 := ⟨c224M,
  GhostNGram.check_neverHalts c224M c224S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c224t_closed)⟩
noncomputable def c225M : Machine 4 := unpackMachine4 15925505207
noncomputable def c225tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c304fc0100c04f3013f30000010000000c03c300f001
noncomputable def c225tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c0f2f30cbc332003cbc0320cc37330d000c80c32
noncomputable def c225tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64705) c225tll c225tlr
noncomputable def c225trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcf00c3003cc00c3c03030fbcc3ef33c8003ef00fbc33e
noncomputable def c225trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3333f0f0ff3c3f0ccfc303fccc0f30c3cf30f303f
noncomputable def c225tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13059) c225trl c225trr
noncomputable def c225t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3314) c225tl c225tr
noncomputable def c225S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 5 3 2 0xfcc3f00), c225t⟩
theorem c225tll_closed : every (GhostNGram.checkLocal c225M c225S 2) c225tll.values = true := by
  decide +kernel
theorem c225tlr_closed : every (GhostNGram.checkLocal c225M c225S 2) c225tlr.values = true := by
  decide +kernel
theorem c225tl_closed : every (GhostNGram.checkLocal c225M c225S 2) c225tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64705) c225tll c225tlr (by decide +kernel) c225tll_closed c225tlr_closed
theorem c225trl_closed : every (GhostNGram.checkLocal c225M c225S 2) c225trl.values = true := by
  decide +kernel
theorem c225trr_closed : every (GhostNGram.checkLocal c225M c225S 2) c225trr.values = true := by
  decide +kernel
theorem c225tr_closed : every (GhostNGram.checkLocal c225M c225S 2) c225tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13059) c225trl c225trr (by decide +kernel) c225trl_closed c225trr_closed
theorem c225t_closed : every (GhostNGram.checkLocal c225M c225S 2) c225t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3314) c225tl c225tr (by decide +kernel) c225tl_closed c225tr_closed
noncomputable def c225 : VerifiedNonhalting4 := ⟨c225M,
  GhostNGram.check_neverHalts c225M c225S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c225t_closed)⟩
noncomputable def c226M : Machine 4 := unpackMachine4 15925513207
noncomputable def c226tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x26e9a22c7615d6c0000e0a6e5a22cc5572ea0002c84045a22cc55012688b1d840000002201000088b08048ba811165800000000400000011161072ea04459608ba8000b21
noncomputable def c226tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x1160022b1e6e58008ac7000916626bc93745989af74dd16626bdd3701115b2ad8e000100c00201115b25d6c002227800200088ae24dc04456c80458000403
noncomputable def c226t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 536872330) c226tl c226tr
noncomputable def c226S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x22288b00040000), (unpackWindows 11 3 5 0xbad9cba91759ba6024dd37126e9b96022c0020000), c226t⟩
theorem c226tl_closed : every (GhostNGram.checkLocal c226M c226S 2) c226tl.values = true := by
  decide +kernel
theorem c226tr_closed : every (GhostNGram.checkLocal c226M c226S 2) c226tr.values = true := by
  decide +kernel
theorem c226t_closed : every (GhostNGram.checkLocal c226M c226S 2) c226t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 536872330) c226tl c226tr (by decide +kernel) c226tl_closed c226tr_closed
noncomputable def c226 : VerifiedNonhalting4 := ⟨c226M,
  GhostNGram.check_neverHalts c226M c226S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c226t_closed)⟩
noncomputable def c227M : Machine 4 := unpackMachine4 15925529207
noncomputable def c227tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c07f01f004301cc07cc000070c000000c03303001
noncomputable def c227tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0330ff0f200fb03e00cb032ccf4f3dfcf40f2
noncomputable def c227t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c227tl c227tr
noncomputable def c227S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c227t⟩
theorem c227tl_closed : every (GhostNGram.checkLocal c227M c227S 1) c227tl.values = true := by
  decide +kernel
theorem c227tr_closed : every (GhostNGram.checkLocal c227M c227S 1) c227tr.values = true := by
  decide +kernel
theorem c227t_closed : every (GhostNGram.checkLocal c227M c227S 1) c227t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c227tl c227tr (by decide +kernel) c227tl_closed c227tr_closed
noncomputable def c227 : VerifiedNonhalting4 := ⟨c227M,
  GhostNGram.check_neverHalts c227M c227S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c227t_closed)⟩
noncomputable def c228M : Machine 4 := unpackMachine4 15925537207
noncomputable def c228tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f013307301f0043013c07cc000070c000000c03303001
noncomputable def c228tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x300cc3fc3c803ec0f8032c0c8f3d0cf733dfcf40f2
noncomputable def c228t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15553) c228tl c228tr
noncomputable def c228S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c228t⟩
theorem c228tl_closed : every (GhostNGram.checkLocal c228M c228S 1) c228tl.values = true := by
  decide +kernel
theorem c228tr_closed : every (GhostNGram.checkLocal c228M c228S 1) c228tr.values = true := by
  decide +kernel
theorem c228t_closed : every (GhostNGram.checkLocal c228M c228S 1) c228t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15553) c228tl c228tr (by decide +kernel) c228tl_closed c228tr_closed
noncomputable def c228 : VerifiedNonhalting4 := ⟨c228M,
  GhostNGram.check_neverHalts c228M c228S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c228t_closed)⟩
noncomputable def c229M : Machine 4 := unpackMachine4 15925545207
noncomputable def c229tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f010cf7301f0043013c07cc000070c000000c03303001
noncomputable def c229tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3ff0ff03ef3c803e300c0f2c3c80323cf7f3dc0c8cf2
noncomputable def c229t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13117) c229tl c229tr
noncomputable def c229S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c229t⟩
theorem c229tl_closed : every (GhostNGram.checkLocal c229M c229S 1) c229tl.values = true := by
  decide +kernel
theorem c229tr_closed : every (GhostNGram.checkLocal c229M c229S 1) c229tr.values = true := by
  decide +kernel
theorem c229t_closed : every (GhostNGram.checkLocal c229M c229S 1) c229t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13117) c229tl c229tr (by decide +kernel) c229tl_closed c229tr_closed
noncomputable def c229 : VerifiedNonhalting4 := ⟨c229M,
  GhostNGram.check_neverHalts c229M c229S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c229t_closed)⟩
noncomputable def c230M : Machine 4 := unpackMachine4 15925577207
noncomputable def c230tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf010c07301c007fc00007c01cf03cc00f030c000000c03300fc0
noncomputable def c230tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfcf40fdccf7c3d0cf4f3d3f043c1cf04cc103070c1f307fc1
noncomputable def c230tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16129) c230tll c230tlr
noncomputable def c230trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3e0fcb3f203c8332cccb0f200c8ffdfff43fd33f7cfdcff7032
noncomputable def c230trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33fcfff30fccc33f0cf3f300c3fecff80fe0cfb33ec3f8f03
noncomputable def c230tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12350) c230trl c230trr
noncomputable def c230t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c230tl c230tr
noncomputable def c230S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c230t⟩
theorem c230tll_closed : every (GhostNGram.checkLocal c230M c230S 1) c230tll.values = true := by
  decide +kernel
theorem c230tlr_closed : every (GhostNGram.checkLocal c230M c230S 1) c230tlr.values = true := by
  decide +kernel
theorem c230tl_closed : every (GhostNGram.checkLocal c230M c230S 1) c230tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16129) c230tll c230tlr (by decide +kernel) c230tll_closed c230tlr_closed
theorem c230trl_closed : every (GhostNGram.checkLocal c230M c230S 1) c230trl.values = true := by
  decide +kernel
theorem c230trr_closed : every (GhostNGram.checkLocal c230M c230S 1) c230trr.values = true := by
  decide +kernel
theorem c230tr_closed : every (GhostNGram.checkLocal c230M c230S 1) c230tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12350) c230trl c230trr (by decide +kernel) c230trl_closed c230trr_closed
theorem c230t_closed : every (GhostNGram.checkLocal c230M c230S 1) c230t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c230tl c230tr (by decide +kernel) c230tl_closed c230tr_closed
noncomputable def c230 : VerifiedNonhalting4 := ⟨c230M,
  GhostNGram.check_neverHalts c230M c230S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c230t_closed)⟩
noncomputable def c231M : Machine 4 := unpackMachine4 15925593207
noncomputable def c231t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x33ff30030c0ffc03e003c8003e0c00c003200c04333d00004000000300f0c03c007c032
noncomputable def c231S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0x3c3f00), c231t⟩
theorem c231t_closed : every (GhostNGram.checkLocal c231M c231S 2) c231t.values = true := by
  decide +kernel
noncomputable def c231 : VerifiedNonhalting4 := ⟨c231M,
  GhostNGram.check_neverHalts c231M c231S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c231t_closed)⟩
noncomputable def c232M : Machine 4 := unpackMachine4 17205441227
noncomputable def c232tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc0c04c301300040001c000403010c330c0c03003000c0000030000c030330cc
noncomputable def c232tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc0ff303f0c00f003e3c0fbf003303c800f2c03cb0032ccc0400323c0c8003e
noncomputable def c232t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13057) c232tl c232tr
noncomputable def c232S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 6 3 2 0x3f30ccc00), c232t⟩
theorem c232tl_closed : every (GhostNGram.checkLocal c232M c232S 2) c232tl.values = true := by
  decide +kernel
theorem c232tr_closed : every (GhostNGram.checkLocal c232M c232S 2) c232tr.values = true := by
  decide +kernel
theorem c232t_closed : every (GhostNGram.checkLocal c232M c232S 2) c232t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13057) c232tl c232tr (by decide +kernel) c232tl_closed c232tr_closed
noncomputable def c232 : VerifiedNonhalting4 := ⟨c232M,
  GhostNGram.check_neverHalts c232M c232S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c232t_closed)⟩
noncomputable def c233M : Machine 4 := unpackMachine4 17205441287
noncomputable def c233tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x330ccc0330c0cc0c330c0c00000000c0c030000cc
noncomputable def c233tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc0cb3301000c8c301c00040301c0c043301
noncomputable def c233tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1) c233tll c233tlr
noncomputable def c233trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcc0fb003e0c0f8c0f23c0c800f2c03c8003e
noncomputable def c233trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcc0fcc03f0c0fc003f0c00cf003fc00f003f
noncomputable def c233tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61502) c233trl c233trr
noncomputable def c233t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208946) c233tl c233tr
noncomputable def c233S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 6 3 2 0x3f30ccc00), c233t⟩
theorem c233tll_closed : every (GhostNGram.checkLocal c233M c233S 2) c233tll.values = true := by
  decide +kernel
theorem c233tlr_closed : every (GhostNGram.checkLocal c233M c233S 2) c233tlr.values = true := by
  decide +kernel
theorem c233tl_closed : every (GhostNGram.checkLocal c233M c233S 2) c233tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1) c233tll c233tlr (by decide +kernel) c233tll_closed c233tlr_closed
theorem c233trl_closed : every (GhostNGram.checkLocal c233M c233S 2) c233trl.values = true := by
  decide +kernel
theorem c233trr_closed : every (GhostNGram.checkLocal c233M c233S 2) c233trr.values = true := by
  decide +kernel
theorem c233tr_closed : every (GhostNGram.checkLocal c233M c233S 2) c233tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61502) c233trl c233trr (by decide +kernel) c233trl_closed c233trr_closed
theorem c233t_closed : every (GhostNGram.checkLocal c233M c233S 2) c233t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208946) c233tl c233tr (by decide +kernel) c233tl_closed c233tr_closed
noncomputable def c233 : VerifiedNonhalting4 := ⟨c233M,
  GhostNGram.check_neverHalts c233M c233S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c233t_closed)⟩
noncomputable def c234M : Machine 4 := unpackMachine4 17205441327
noncomputable def c234tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f0cf03030c3c3000c00003000300c0c
noncomputable def c234tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfccbc320cc83013333ccc0004032
noncomputable def c234tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 204) c234tll c234tlr
noncomputable def c234trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x300cf3efcfbc3ef3c803e30f833e
noncomputable def c234trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcffc3f3cffcc33c0ff03330cc3f
noncomputable def c234tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15363) c234trl c234trr
noncomputable def c234t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c234tl c234tr
noncomputable def c234S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c234t⟩
theorem c234tll_closed : every (GhostNGram.checkLocal c234M c234S 1) c234tll.values = true := by
  decide +kernel
theorem c234tlr_closed : every (GhostNGram.checkLocal c234M c234S 1) c234tlr.values = true := by
  decide +kernel
theorem c234tl_closed : every (GhostNGram.checkLocal c234M c234S 1) c234tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 204) c234tll c234tlr (by decide +kernel) c234tll_closed c234tlr_closed
theorem c234trl_closed : every (GhostNGram.checkLocal c234M c234S 1) c234trl.values = true := by
  decide +kernel
theorem c234trr_closed : every (GhostNGram.checkLocal c234M c234S 1) c234trr.values = true := by
  decide +kernel
theorem c234tr_closed : every (GhostNGram.checkLocal c234M c234S 1) c234tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15363) c234trl c234trr (by decide +kernel) c234trl_closed c234trr_closed
theorem c234t_closed : every (GhostNGram.checkLocal c234M c234S 1) c234t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c234tl c234tr (by decide +kernel) c234tl_closed c234tr_closed
noncomputable def c234 : VerifiedNonhalting4 := ⟨c234M,
  GhostNGram.check_neverHalts c234M c234S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c234t_closed)⟩
noncomputable def c235M : Machine 4 := unpackMachine4 17205441367
noncomputable def c235tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3c803efccbc320cc80f20c07ccc00040cc00000c03330032
noncomputable def c235tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cfff3f30fccc3f30fc3f3c0cc03f00cf3ef0f833efcfbf03
noncomputable def c235t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c235tl c235tr
noncomputable def c235S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c235t⟩
theorem c235tl_closed : every (GhostNGram.checkLocal c235M c235S 1) c235tl.values = true := by
  decide +kernel
theorem c235tr_closed : every (GhostNGram.checkLocal c235M c235S 1) c235tr.values = true := by
  decide +kernel
theorem c235t_closed : every (GhostNGram.checkLocal c235M c235S 1) c235t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c235tl c235tr (by decide +kernel) c235tl_closed c235tr_closed
noncomputable def c235 : VerifiedNonhalting4 := ⟨c235M,
  GhostNGram.check_neverHalts c235M c235S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c235t_closed)⟩
noncomputable def c236M : Machine 4 := unpackMachine4 17205441387
noncomputable def c236tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x30fbcf200f80f20ccbf3233c80320004301333000003000ccf333c32
noncomputable def c236tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f3f0cfcf3f30fccc3f30fc3f3c0fc030c0ff3e0cf8f3e300ff03
noncomputable def c236t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c236tl c236tr
noncomputable def c236S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c236t⟩
theorem c236tl_closed : every (GhostNGram.checkLocal c236M c236S 1) c236tl.values = true := by
  decide +kernel
theorem c236tr_closed : every (GhostNGram.checkLocal c236M c236S 1) c236tr.values = true := by
  decide +kernel
theorem c236t_closed : every (GhostNGram.checkLocal c236M c236S 1) c236t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c236tl c236tr (by decide +kernel) c236tl_closed c236tr_closed
noncomputable def c236 : VerifiedNonhalting4 := ⟨c236M,
  GhostNGram.check_neverHalts c236M c236S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c236t_closed)⟩
noncomputable def c237M : Machine 4 := unpackMachine4 17205441467
noncomputable def c237t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x30fcc03f00cc3e03c803ef0f8032000430133f000003000fcf3f3c32
noncomputable def c237S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c237t⟩
theorem c237t_closed : every (GhostNGram.checkLocal c237M c237S 1) c237t.values = true := by
  decide +kernel
noncomputable def c237 : VerifiedNonhalting4 := ⟨c237M,
  GhostNGram.check_neverHalts c237M c237S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c237t_closed)⟩
noncomputable def c238M : Machine 4 := unpackMachine4 17205441487
noncomputable def c238tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc80010c04cfc00000c003f3cfc
noncomputable def c238tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0ffc0330ffc3e03c803e30f8c03
noncomputable def c238t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c238tl c238tr
noncomputable def c238S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c238t⟩
theorem c238tl_closed : every (GhostNGram.checkLocal c238M c238S 1) c238tl.values = true := by
  decide +kernel
theorem c238tr_closed : every (GhostNGram.checkLocal c238M c238S 1) c238tr.values = true := by
  decide +kernel
theorem c238t_closed : every (GhostNGram.checkLocal c238M c238S 1) c238t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c238tl c238tr (by decide +kernel) c238tl_closed c238tr_closed
noncomputable def c238 : VerifiedNonhalting4 := ⟨c238M,
  GhostNGram.check_neverHalts c238M c238S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c238t_closed)⟩
noncomputable def c239M : Machine 4 := unpackMachine4 17205441527
noncomputable def c239tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc040323ff3ffc0004cfcf3f03c000000c003f03fc
noncomputable def c239tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33fcfff300fc0330ffc3ef3f803e03c83f230fbffe
noncomputable def c239t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c239tl c239tr
noncomputable def c239S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c239t⟩
theorem c239tl_closed : every (GhostNGram.checkLocal c239M c239S 1) c239tl.values = true := by
  decide +kernel
theorem c239tr_closed : every (GhostNGram.checkLocal c239M c239S 1) c239tr.values = true := by
  decide +kernel
theorem c239t_closed : every (GhostNGram.checkLocal c239M c239S 1) c239t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c239tl c239tr (by decide +kernel) c239tl_closed c239tr_closed
noncomputable def c239 : VerifiedNonhalting4 := ⟨c239M,
  GhostNGram.check_neverHalts c239M c239S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c239t_closed)⟩
noncomputable def c240M : Machine 4 := unpackMachine4 17205441567
noncomputable def c240tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x32f0c80013ff3ffc0c04cfcf3f03c000000c003f03fc
noncomputable def c240tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcff3fffc03fff8c0330ffcfe0ff8c3e0fc803ef0f8ffe
noncomputable def c240t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c240tl c240tr
noncomputable def c240S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c240t⟩
theorem c240tl_closed : every (GhostNGram.checkLocal c240M c240S 1) c240tl.values = true := by
  decide +kernel
theorem c240tr_closed : every (GhostNGram.checkLocal c240M c240S 1) c240tr.values = true := by
  decide +kernel
theorem c240t_closed : every (GhostNGram.checkLocal c240M c240S 1) c240t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c240tl c240tr (by decide +kernel) c240tl_closed c240tr_closed
noncomputable def c240 : VerifiedNonhalting4 := ⟨c240M,
  GhostNGram.check_neverHalts c240M c240S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c240t_closed)⟩
noncomputable def c241M : Machine 4 := unpackMachine4 17205441587
noncomputable def c241tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30100c8ffcfff000133f3cfc00000c003f03fc
noncomputable def c241tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33e3cf803e30fbc3ef3c83f20ccbf3203cbff2
noncomputable def c241tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c241tll c241tlr
noncomputable def c241trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cc30f0cf03fc0ccc3fff8c0333fbcfe3ffbc03
noncomputable def c241trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffcff0ffcfff3cfff3fff0cc3ff0fccff
noncomputable def c241tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4035) c241trl c241trr
noncomputable def c241t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16190) c241tl c241tr
noncomputable def c241S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c241t⟩
theorem c241tll_closed : every (GhostNGram.checkLocal c241M c241S 1) c241tll.values = true := by
  decide +kernel
theorem c241tlr_closed : every (GhostNGram.checkLocal c241M c241S 1) c241tlr.values = true := by
  decide +kernel
theorem c241tl_closed : every (GhostNGram.checkLocal c241M c241S 1) c241tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c241tll c241tlr (by decide +kernel) c241tll_closed c241tlr_closed
theorem c241trl_closed : every (GhostNGram.checkLocal c241M c241S 1) c241trl.values = true := by
  decide +kernel
theorem c241trr_closed : every (GhostNGram.checkLocal c241M c241S 1) c241trr.values = true := by
  decide +kernel
theorem c241tr_closed : every (GhostNGram.checkLocal c241M c241S 1) c241tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4035) c241trl c241trr (by decide +kernel) c241trl_closed c241trr_closed
theorem c241t_closed : every (GhostNGram.checkLocal c241M c241S 1) c241t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16190) c241tl c241tr (by decide +kernel) c241tl_closed c241tr_closed
noncomputable def c241 : VerifiedNonhalting4 := ⟨c241M,
  GhostNGram.check_neverHalts c241M c241S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c241t_closed)⟩
noncomputable def c242M : Machine 4 := unpackMachine4 18485441227
noncomputable def c242t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c0330fcc3e03c803e300c0010c0400c00000c00330032
noncomputable def c242S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c242t⟩
theorem c242t_closed : every (GhostNGram.checkLocal c242M c242S 1) c242t.values = true := by
  decide +kernel
noncomputable def c242 : VerifiedNonhalting4 := ⟨c242M,
  GhostNGram.check_neverHalts c242M c242S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c242t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part014
