import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part075
noncomputable def c122M : Machine 4 := unpackMachine4 708743247
noncomputable def c122t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ce0ccc0c200f433d033803130c400c0000cc00330cf1
noncomputable def c122S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c122t⟩
theorem c122t_closed : every (GhostNGram.checkLocal c122M c122S 1) c122t.values = true := by
  decide +kernel
noncomputable def c122 : VerifiedNonhalting4 := ⟨c122M,
  GhostNGram.check_neverHalts c122M c122S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c122t_closed)⟩
noncomputable def c123M : Machine 4 := unpackMachine4 4558343207
noncomputable def c123tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf4cf100f40310000c003300c31
noncomputable def c123tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c333003c3ce030800e0338033
noncomputable def c123t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 2) c123tl c123tr
noncomputable def c123S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c123t⟩
theorem c123tl_closed : every (GhostNGram.checkLocal c123M c123S 1) c123tl.values = true := by
  decide +kernel
theorem c123tr_closed : every (GhostNGram.checkLocal c123M c123S 1) c123tr.values = true := by
  decide +kernel
theorem c123t_closed : every (GhostNGram.checkLocal c123M c123S 1) c123t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 2) c123tl c123tr (by decide +kernel) c123tl_closed c123tr_closed
noncomputable def c123 : VerifiedNonhalting4 := ⟨c123M,
  GhostNGram.check_neverHalts c123M c123S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c123t_closed)⟩
noncomputable def c124M : Machine 4 := unpackMachine4 5838343207
noncomputable def c124t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcf0ccc00f0f380c2033803300f4c3133c4cc00000c0000c433d
noncomputable def c124S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c124t⟩
theorem c124t_closed : every (GhostNGram.checkLocal c124M c124S 1) c124t.values = true := by
  decide +kernel
noncomputable def c124 : VerifiedNonhalting4 := ⟨c124M,
  GhostNGram.check_neverHalts c124M c124S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c124t_closed)⟩
noncomputable def c125M : Machine 4 := unpackMachine4 17358343207
noncomputable def c125tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c703130c7cc00000c003300031
noncomputable def c125tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc308c02030b33d00f703d0cf4f3d
noncomputable def c125tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c125tll c125tlr
noncomputable def c125tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3ff33f03ff03f3ccc03f0cfc3333f3b0330f38c0e033b0cecf3b333
noncomputable def c125t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3266) c125tl c125tr
noncomputable def c125S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c125t⟩
theorem c125tll_closed : every (GhostNGram.checkLocal c125M c125S 1) c125tll.values = true := by
  decide +kernel
theorem c125tlr_closed : every (GhostNGram.checkLocal c125M c125S 1) c125tlr.values = true := by
  decide +kernel
theorem c125tl_closed : every (GhostNGram.checkLocal c125M c125S 1) c125tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c125tll c125tlr (by decide +kernel) c125tll_closed c125tlr_closed
theorem c125tr_closed : every (GhostNGram.checkLocal c125M c125S 1) c125tr.values = true := by
  decide +kernel
theorem c125t_closed : every (GhostNGram.checkLocal c125M c125S 1) c125t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3266) c125tl c125tr (by decide +kernel) c125tl_closed c125tr_closed
noncomputable def c125 : VerifiedNonhalting4 := ⟨c125M,
  GhostNGram.check_neverHalts c125M c125S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c125t_closed)⟩
noncomputable def c126M : Machine 4 := unpackMachine4 18638343207
noncomputable def c126tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c0f4033d0c3c4303dcc0f400313c0c7f00000000f0000c303f031
noncomputable def c126tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x303f003fc0333300ffc03f00f3b30330c33b30ce3c338f033
noncomputable def c126t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 194) c126tl c126tr
noncomputable def c126S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 6 3 2 0x3f30fc300), c126t⟩
theorem c126tl_closed : every (GhostNGram.checkLocal c126M c126S 2) c126tl.values = true := by
  decide +kernel
theorem c126tr_closed : every (GhostNGram.checkLocal c126M c126S 2) c126tr.values = true := by
  decide +kernel
theorem c126t_closed : every (GhostNGram.checkLocal c126M c126S 2) c126t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 194) c126tl c126tr (by decide +kernel) c126tl_closed c126tr_closed
noncomputable def c126 : VerifiedNonhalting4 := ⟨c126M,
  GhostNGram.check_neverHalts c126M c126S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c126t_closed)⟩
noncomputable def c127M : Machine 4 := unpackMachine4 5867143207
noncomputable def c127tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfc00800c2f00f4033d3c00b30310c3c430c0000033000000c4c03d
noncomputable def c127tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3300f3c03fc03300ccc300f0c3f803fe3c0f8c0fef03f8c033
noncomputable def c127t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208958) c127tl c127tr
noncomputable def c127S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 6 3 2 0x3f30fc300), c127t⟩
theorem c127tl_closed : every (GhostNGram.checkLocal c127M c127S 2) c127tl.values = true := by
  decide +kernel
theorem c127tr_closed : every (GhostNGram.checkLocal c127M c127S 2) c127tr.values = true := by
  decide +kernel
theorem c127t_closed : every (GhostNGram.checkLocal c127M c127S 2) c127t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208958) c127tl c127tr (by decide +kernel) c127tl_closed c127tr_closed
noncomputable def c127 : VerifiedNonhalting4 := ⟨c127M,
  GhostNGram.check_neverHalts c127M c127S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c127t_closed)⟩
noncomputable def c128M : Machine 4 := unpackMachine4 18667143207
noncomputable def c128tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33d33c4c3df0f40310003c003303c31
noncomputable def c128tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3ff0cc33330ffcfe030bc3e33f83fe
noncomputable def c128t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c128tl c128tr
noncomputable def c128S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c128t⟩
theorem c128tl_closed : every (GhostNGram.checkLocal c128M c128S 1) c128tl.values = true := by
  decide +kernel
theorem c128tr_closed : every (GhostNGram.checkLocal c128M c128S 1) c128tr.values = true := by
  decide +kernel
theorem c128t_closed : every (GhostNGram.checkLocal c128M c128S 1) c128t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c128tl c128tr (by decide +kernel) c128tl_closed c128tr_closed
noncomputable def c128 : VerifiedNonhalting4 := ⟨c128M,
  GhostNGram.check_neverHalts c128M c128S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c128t_closed)⟩
noncomputable def c129M : Machine 4 := unpackMachine4 4590343207
noncomputable def c129tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30f7c3133c7cf1f3000310003c003303031
noncomputable def c129tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cc2030b0c2330bf3d0cf733d3cf7002
noncomputable def c129tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c129tll c129tlr
noncomputable def c129trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x333fff8c33f0cf3fe33fbcfe0ff8ffe
noncomputable def c129trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccf3c3ff0f333c30f3ccff33f03f30f
noncomputable def c129tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13107) c129trl c129trr
noncomputable def c129t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12350) c129tl c129tr
noncomputable def c129S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c129t⟩
theorem c129tll_closed : every (GhostNGram.checkLocal c129M c129S 1) c129tll.values = true := by
  decide +kernel
theorem c129tlr_closed : every (GhostNGram.checkLocal c129M c129S 1) c129tlr.values = true := by
  decide +kernel
theorem c129tl_closed : every (GhostNGram.checkLocal c129M c129S 1) c129tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c129tll c129tlr (by decide +kernel) c129tll_closed c129tlr_closed
theorem c129trl_closed : every (GhostNGram.checkLocal c129M c129S 1) c129trl.values = true := by
  decide +kernel
theorem c129trr_closed : every (GhostNGram.checkLocal c129M c129S 1) c129trr.values = true := by
  decide +kernel
theorem c129tr_closed : every (GhostNGram.checkLocal c129M c129S 1) c129tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13107) c129trl c129trr (by decide +kernel) c129trl_closed c129trr_closed
theorem c129t_closed : every (GhostNGram.checkLocal c129M c129S 1) c129t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12350) c129tl c129tr (by decide +kernel) c129tl_closed c129tr_closed
noncomputable def c129 : VerifiedNonhalting4 := ⟨c129M,
  GhostNGram.check_neverHalts c129M c129S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c129t_closed)⟩
noncomputable def c130M : Machine 4 := unpackMachine4 5870343207
noncomputable def c130tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3f0f1cc3c4f0f1cc0c700310c0c430f1fc30330c03c30330000000030000c3000031
noncomputable def c130tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc0308c0c2fccf7333d3ccf400c2f0cf7033d30cf7c03dc00f4c03d00cf4333d
noncomputable def c130tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61) c130tll c130tlr
noncomputable def c130trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x333c00ccc0333cff833feccffbf3fe30ff803fec0ff8c0fe003fb00fef03fbc3fe
noncomputable def c130trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3c33ff0cf0c33c300fcc03f30cf3003cf333fcccc333330ccfc333ccccfc00f
noncomputable def c130tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197427) c130trl c130trr
noncomputable def c130t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245954) c130tl c130tr
noncomputable def c130S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c130t⟩
theorem c130tll_closed : every (GhostNGram.checkLocal c130M c130S 2) c130tll.values = true := by
  decide +kernel
theorem c130tlr_closed : every (GhostNGram.checkLocal c130M c130S 2) c130tlr.values = true := by
  decide +kernel
theorem c130tl_closed : every (GhostNGram.checkLocal c130M c130S 2) c130tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61) c130tll c130tlr (by decide +kernel) c130tll_closed c130tlr_closed
theorem c130trl_closed : every (GhostNGram.checkLocal c130M c130S 2) c130trl.values = true := by
  decide +kernel
theorem c130trr_closed : every (GhostNGram.checkLocal c130M c130S 2) c130trr.values = true := by
  decide +kernel
theorem c130tr_closed : every (GhostNGram.checkLocal c130M c130S 2) c130tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197427) c130trl c130trr (by decide +kernel) c130trl_closed c130trr_closed
theorem c130t_closed : every (GhostNGram.checkLocal c130M c130S 2) c130t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245954) c130tl c130tr (by decide +kernel) c130tl_closed c130tr_closed
noncomputable def c130 : VerifiedNonhalting4 := ⟨c130M,
  GhostNGram.check_neverHalts c130M c130S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c130t_closed)⟩
noncomputable def c131M : Machine 4 := unpackMachine4 17390343207
noncomputable def c131tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf008c3df0f433d00c7c310003c003300cf1
noncomputable def c131tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcff0cccc3ff0fc3fef0f8cfef3fbc33
noncomputable def c131t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c131tl c131tr
noncomputable def c131S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c131t⟩
theorem c131tl_closed : every (GhostNGram.checkLocal c131M c131S 1) c131tl.values = true := by
  decide +kernel
theorem c131tr_closed : every (GhostNGram.checkLocal c131M c131S 1) c131tr.values = true := by
  decide +kernel
theorem c131t_closed : every (GhostNGram.checkLocal c131M c131S 1) c131t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c131tl c131tr (by decide +kernel) c131tl_closed c131tr_closed
noncomputable def c131 : VerifiedNonhalting4 := ⟨c131M,
  GhostNGram.check_neverHalts c131M c131S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c131t_closed)⟩
noncomputable def c132M : Machine 4 := unpackMachine4 18670343207
noncomputable def c132tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0f4cf130f40310003c003303c31
noncomputable def c132tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33fc333f0fc3fe0308cfef3fbc33
noncomputable def c132t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c132tl c132tr
noncomputable def c132S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c132t⟩
theorem c132tl_closed : every (GhostNGram.checkLocal c132M c132S 1) c132tl.values = true := by
  decide +kernel
theorem c132tr_closed : every (GhostNGram.checkLocal c132M c132S 1) c132tr.values = true := by
  decide +kernel
theorem c132t_closed : every (GhostNGram.checkLocal c132M c132S 1) c132t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c132tl c132tr (by decide +kernel) c132tl_closed c132tr_closed
noncomputable def c132 : VerifiedNonhalting4 := ⟨c132M,
  GhostNGram.check_neverHalts c132M c132S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c132t_closed)⟩
noncomputable def c133M : Machine 4 := unpackMachine4 5825551247
noncomputable def c133t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf30c3c0c2330833300c70310000cc0303033d
noncomputable def c133S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c133t⟩
theorem c133t_closed : every (GhostNGram.checkLocal c133M c133S 1) c133t.values = true := by
  decide +kernel
noncomputable def c133 : VerifiedNonhalting4 := ⟨c133M,
  GhostNGram.check_neverHalts c133M c133S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c133t_closed)⟩
noncomputable def c134M : Machine 4 := unpackMachine4 5825551267
noncomputable def c134tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0c4c0c00c4cc00000c00f003cc0
noncomputable def c134tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf00b002300b33dc0f4c3d0cf4f3d
noncomputable def c134tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c134tll c134tlr
noncomputable def c134trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xccccc330ccc033c308cc2f30b033
noncomputable def c134trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c3c30fcc3f00f03cf0f3003cc0f
noncomputable def c134tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3891) c134trl c134trr
noncomputable def c134t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c134tl c134tr
noncomputable def c134S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c134t⟩
theorem c134tll_closed : every (GhostNGram.checkLocal c134M c134S 1) c134tll.values = true := by
  decide +kernel
theorem c134tlr_closed : every (GhostNGram.checkLocal c134M c134S 1) c134tlr.values = true := by
  decide +kernel
theorem c134tl_closed : every (GhostNGram.checkLocal c134M c134S 1) c134tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c134tll c134tlr (by decide +kernel) c134tll_closed c134tlr_closed
theorem c134trl_closed : every (GhostNGram.checkLocal c134M c134S 1) c134trl.values = true := by
  decide +kernel
theorem c134trr_closed : every (GhostNGram.checkLocal c134M c134S 1) c134trr.values = true := by
  decide +kernel
theorem c134tr_closed : every (GhostNGram.checkLocal c134M c134S 1) c134tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3891) c134trl c134trr (by decide +kernel) c134trl_closed c134trr_closed
theorem c134t_closed : every (GhostNGram.checkLocal c134M c134S 1) c134t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c134tl c134tr (by decide +kernel) c134tl_closed c134tr_closed
noncomputable def c134 : VerifiedNonhalting4 := ⟨c134M,
  GhostNGram.check_neverHalts c134M c134S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c134t_closed)⟩
noncomputable def c135M : Machine 4 := unpackMachine4 5825551467
noncomputable def c135tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc2300bc02ccf703d0cf4f3dc0c4c3c00c4cc00000c00f30003d
noncomputable def c135tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf0f0c3f30fc03f0f3003cc0f3ccc333cccc033330bcc2c0cc0f3
noncomputable def c135t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12482) c135tl c135tr
noncomputable def c135S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c135t⟩
theorem c135tl_closed : every (GhostNGram.checkLocal c135M c135S 1) c135tl.values = true := by
  decide +kernel
theorem c135tr_closed : every (GhostNGram.checkLocal c135M c135S 1) c135tr.values = true := by
  decide +kernel
theorem c135t_closed : every (GhostNGram.checkLocal c135M c135S 1) c135t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12482) c135tl c135tr (by decide +kernel) c135tl_closed c135tr_closed
noncomputable def c135 : VerifiedNonhalting4 := ⟨c135M,
  GhostNGram.check_neverHalts c135M c135S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c135t_closed)⟩
noncomputable def c136M : Machine 4 := unpackMachine4 16078351207
noncomputable def c136tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c4c31f0c40310000cc0f303031
noncomputable def c136tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33080c2c308f3d30f433dccf7c02
noncomputable def c136tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c136tll c136tlr
noncomputable def c136trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xccccfce0ccc3ce033b0ce333b3ce
noncomputable def c136trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3fcf3f03fc33f00ff03f30ff33f
noncomputable def c136tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3891) c136trl c136trr
noncomputable def c136t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15554) c136tl c136tr
noncomputable def c136S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c136t⟩
theorem c136tll_closed : every (GhostNGram.checkLocal c136M c136S 1) c136tll.values = true := by
  decide +kernel
theorem c136tlr_closed : every (GhostNGram.checkLocal c136M c136S 1) c136tlr.values = true := by
  decide +kernel
theorem c136tl_closed : every (GhostNGram.checkLocal c136M c136S 1) c136tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c136tll c136tlr (by decide +kernel) c136tll_closed c136tlr_closed
theorem c136trl_closed : every (GhostNGram.checkLocal c136M c136S 1) c136trl.values = true := by
  decide +kernel
theorem c136trr_closed : every (GhostNGram.checkLocal c136M c136S 1) c136trr.values = true := by
  decide +kernel
theorem c136tr_closed : every (GhostNGram.checkLocal c136M c136S 1) c136tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3891) c136trl c136trr (by decide +kernel) c136trl_closed c136trr_closed
theorem c136t_closed : every (GhostNGram.checkLocal c136M c136S 1) c136t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15554) c136tl c136tr (by decide +kernel) c136tl_closed c136tr_closed
noncomputable def c136 : VerifiedNonhalting4 := ⟨c136M,
  GhostNGram.check_neverHalts c136M c136S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c136t_closed)⟩
noncomputable def c137M : Machine 4 := unpackMachine4 16110351207
noncomputable def c137tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc2f0f433df00bc310000cc000c4cf1
noncomputable def c137tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33ffc3f0cfc33333fbcfe0ff8c3f
noncomputable def c137t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3266) c137tl c137tr
noncomputable def c137S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c137t⟩
theorem c137tl_closed : every (GhostNGram.checkLocal c137M c137S 1) c137tl.values = true := by
  decide +kernel
theorem c137tr_closed : every (GhostNGram.checkLocal c137M c137S 1) c137tr.values = true := by
  decide +kernel
theorem c137t_closed : every (GhostNGram.checkLocal c137M c137S 1) c137t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3266) c137tl c137tr (by decide +kernel) c137tl_closed c137tr_closed
noncomputable def c137 : VerifiedNonhalting4 := ⟨c137M,
  GhostNGram.check_neverHalts c137M c137S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c137t_closed)⟩
noncomputable def c138M : Machine 4 := unpackMachine4 18625551247
noncomputable def c138t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f3f0cfcf3f33cfcc20ccfcf3030b0310cf7c0c0000cc000c4cc2
noncomputable def c138S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c138t⟩
theorem c138t_closed : every (GhostNGram.checkLocal c138M c138S 1) c138t.values = true := by
  decide +kernel
noncomputable def c138 : VerifiedNonhalting4 := ⟨c138M,
  GhostNGram.check_neverHalts c138M c138S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c138t_closed)⟩
noncomputable def c139M : Machine 4 := unpackMachine4 18625551267
noncomputable def c139tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300230f7c3d0cf7c0c0003c003300031
noncomputable def c139tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f33ccc3ff0ffc330308cc230cc333
noncomputable def c139t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c139tl c139tr
noncomputable def c139S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c139t⟩
theorem c139tl_closed : every (GhostNGram.checkLocal c139M c139S 1) c139tl.values = true := by
  decide +kernel
theorem c139tr_closed : every (GhostNGram.checkLocal c139M c139S 1) c139tr.values = true := by
  decide +kernel
theorem c139t_closed : every (GhostNGram.checkLocal c139M c139S 1) c139t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c139tl c139tr (by decide +kernel) c139tl_closed c139tr_closed
noncomputable def c139 : VerifiedNonhalting4 := ⟨c139M,
  GhostNGram.check_neverHalts c139M c139S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c139t_closed)⟩
noncomputable def c140M : Machine 4 := unpackMachine4 18625551327
noncomputable def c140t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33cc33f0308cc20ccfc0c00c400c0000cc0303033d
noncomputable def c140S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c140t⟩
theorem c140t_closed : every (GhostNGram.checkLocal c140M c140S 1) c140t.values = true := by
  decide +kernel
noncomputable def c140 : VerifiedNonhalting4 := ⟨c140M,
  GhostNGram.check_neverHalts c140M c140S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c140t_closed)⟩
noncomputable def c141M : Machine 4 := unpackMachine4 18625551467
noncomputable def c141tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf4c3df0f7c3c0003c003300031
noncomputable def c141tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfcc3ff0fc3330308cc2f0cccf3
noncomputable def c141t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c141tl c141tr
noncomputable def c141S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c141t⟩
theorem c141tl_closed : every (GhostNGram.checkLocal c141M c141S 1) c141tl.values = true := by
  decide +kernel
theorem c141tr_closed : every (GhostNGram.checkLocal c141M c141S 1) c141tr.values = true := by
  decide +kernel
theorem c141t_closed : every (GhostNGram.checkLocal c141M c141S 1) c141t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c141tl c141tr (by decide +kernel) c141tl_closed c141tr_closed
noncomputable def c141 : VerifiedNonhalting4 := ⟨c141M,
  GhostNGram.check_neverHalts c141M c141S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c141t_closed)⟩
noncomputable def c142M : Machine 4 := unpackMachine4 18625551527
noncomputable def c142tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ff0cfcf3f03fc3f03c3c0000cc00f03f3c
noncomputable def c142tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfc33333ccff30308cc200c43310cf4fc2
noncomputable def c142t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c142tl c142tr
noncomputable def c142S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c142t⟩
theorem c142tl_closed : every (GhostNGram.checkLocal c142M c142S 1) c142tl.values = true := by
  decide +kernel
theorem c142tr_closed : every (GhostNGram.checkLocal c142M c142S 1) c142tr.values = true := by
  decide +kernel
theorem c142t_closed : every (GhostNGram.checkLocal c142M c142S 1) c142t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c142tl c142tr (by decide +kernel) c142tl_closed c142tr_closed
noncomputable def c142 : VerifiedNonhalting4 := ⟨c142M,
  GhostNGram.check_neverHalts c142M c142S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c142t_closed)⟩
noncomputable def c143M : Machine 4 := unpackMachine4 25025551247
noncomputable def c143tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xccc4031c0c4c0c0000cc03f00f0c
noncomputable def c143tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfc33303cccc2cfc433d0308fc2
noncomputable def c143t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c143tl c143tr
noncomputable def c143S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c143t⟩
theorem c143tl_closed : every (GhostNGram.checkLocal c143M c143S 1) c143tl.values = true := by
  decide +kernel
theorem c143tr_closed : every (GhostNGram.checkLocal c143M c143S 1) c143tr.values = true := by
  decide +kernel
theorem c143t_closed : every (GhostNGram.checkLocal c143M c143S 1) c143t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c143tl c143tr (by decide +kernel) c143tl_closed c143tr_closed
noncomputable def c143 : VerifiedNonhalting4 := ⟨c143M,
  GhostNGram.check_neverHalts c143M c143S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c143t_closed)⟩
noncomputable def c144M : Machine 4 := unpackMachine4 711959227
noncomputable def c144tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x303dcc0f4c03d3c0c7f031f00f430c03c030f00000003c000fc0000031
noncomputable def c144tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xccc30f3cc0ccf033fc0cf30ce3c33800c2fc0f4033d0c33bf0ce
noncomputable def c144t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61501) c144tl c144tr
noncomputable def c144S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 7 3 2 0x3f3f30fc300), c144t⟩
theorem c144tl_closed : every (GhostNGram.checkLocal c144M c144S 2) c144tl.values = true := by
  decide +kernel
theorem c144tr_closed : every (GhostNGram.checkLocal c144M c144S 2) c144tr.values = true := by
  decide +kernel
theorem c144t_closed : every (GhostNGram.checkLocal c144M c144S 2) c144t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61501) c144tl c144tr (by decide +kernel) c144tl_closed c144tr_closed
noncomputable def c144 : VerifiedNonhalting4 := ⟨c144M,
  GhostNGram.check_neverHalts c144M c144S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c144t_closed)⟩
noncomputable def c145M : Machine 4 := unpackMachine4 715159227
noncomputable def c145tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfc0f7303d3c0f7c03dfc0c4c03d0c0f400310c300f00c3c0000000f00033000fc000f031
noncomputable def c145tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x30f3fc0cc0333cc0ccc033f00ccf0333c33830cecc338c00ec000800c2f003bf0ce
noncomputable def c145t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 829) c145tl c145tr
noncomputable def c145S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 7 3 2 0x3f3f30fc300), c145t⟩
theorem c145tl_closed : every (GhostNGram.checkLocal c145M c145S 2) c145tl.values = true := by
  decide +kernel
theorem c145tr_closed : every (GhostNGram.checkLocal c145M c145S 2) c145tr.values = true := by
  decide +kernel
theorem c145t_closed : every (GhostNGram.checkLocal c145M c145S 2) c145t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 829) c145tl c145tr (by decide +kernel) c145tl_closed c145tr_closed
noncomputable def c145 : VerifiedNonhalting4 := ⟨c145M,
  GhostNGram.check_neverHalts c145M c145S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c145t_closed)⟩
noncomputable def c146M : Machine 4 := unpackMachine4 724759227
noncomputable def c146tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfc30031f03030c3c300c0c3003000003000cc00cc0
noncomputable def c146tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33333cc0ce333bccefcc433df0c43313cc40c2
noncomputable def c146t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3121) c146tl c146tr
noncomputable def c146S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c146t⟩
theorem c146tl_closed : every (GhostNGram.checkLocal c146M c146S 1) c146tl.values = true := by
  decide +kernel
theorem c146tr_closed : every (GhostNGram.checkLocal c146M c146S 1) c146tr.values = true := by
  decide +kernel
theorem c146t_closed : every (GhostNGram.checkLocal c146M c146S 1) c146t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3121) c146tl c146tr (by decide +kernel) c146tl_closed c146tr_closed
noncomputable def c146 : VerifiedNonhalting4 := ⟨c146M,
  GhostNGram.check_neverHalts c146M c146S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c146t_closed)⟩
noncomputable def c147M : Machine 4 := unpackMachine4 727959227
noncomputable def c147tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c310cc7f0c00c4c31c300cc00003000cc03c0c
noncomputable def c147tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf3f3ccccef338333fcf40c2fcc433d3cf40ce
noncomputable def c147t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3889) c147tl c147tr
noncomputable def c147S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c147t⟩
theorem c147tl_closed : every (GhostNGram.checkLocal c147M c147S 1) c147tl.values = true := by
  decide +kernel
theorem c147tr_closed : every (GhostNGram.checkLocal c147M c147S 1) c147tr.values = true := by
  decide +kernel
theorem c147t_closed : every (GhostNGram.checkLocal c147M c147S 1) c147t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3889) c147tl c147tr (by decide +kernel) c147tl_closed c147tr_closed
noncomputable def c147 : VerifiedNonhalting4 := ⟨c147M,
  GhostNGram.check_neverHalts c147M c147S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c147t_closed)⟩
noncomputable def c148M : Machine 4 := unpackMachine4 731159227
noncomputable def c148tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf303f00c300cc0f00330000030003000f00
noncomputable def c148tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf403d30f7c3df0c4f31fc3003130c7f31
noncomputable def c148tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15372) c148tll c148tlr
noncomputable def c148trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc3bc0e0c38f0e030800efcf40020c08c0e
noncomputable def c148trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3ccf33fccccf330cfc33333bcce00cc333
noncomputable def c148tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 206) c148trl c148trr
noncomputable def c148t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3901) c148tl c148tr
noncomputable def c148S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c148t⟩
theorem c148tll_closed : every (GhostNGram.checkLocal c148M c148S 1) c148tll.values = true := by
  decide +kernel
theorem c148tlr_closed : every (GhostNGram.checkLocal c148M c148S 1) c148tlr.values = true := by
  decide +kernel
theorem c148tl_closed : every (GhostNGram.checkLocal c148M c148S 1) c148tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15372) c148tll c148tlr (by decide +kernel) c148tll_closed c148tlr_closed
theorem c148trl_closed : every (GhostNGram.checkLocal c148M c148S 1) c148trl.values = true := by
  decide +kernel
theorem c148trr_closed : every (GhostNGram.checkLocal c148M c148S 1) c148trr.values = true := by
  decide +kernel
theorem c148tr_closed : every (GhostNGram.checkLocal c148M c148S 1) c148tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 206) c148trl c148trr (by decide +kernel) c148trl_closed c148trr_closed
theorem c148t_closed : every (GhostNGram.checkLocal c148M c148S 1) c148t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3901) c148tl c148tr (by decide +kernel) c148tl_closed c148tr_closed
noncomputable def c148 : VerifiedNonhalting4 := ⟨c148M,
  GhostNGram.check_neverHalts c148M c148S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c148t_closed)⟩
noncomputable def c149M : Machine 4 := unpackMachine4 740759227
noncomputable def c149t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcf3f3f833303f833d0308cfe30c7c0c00c4cc000030003033c31
noncomputable def c149S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c149t⟩
theorem c149t_closed : every (GhostNGram.checkLocal c149M c149S 1) c149t.values = true := by
  decide +kernel
noncomputable def c149 : VerifiedNonhalting4 := ⟨c149M,
  GhostNGram.check_neverHalts c149M c149S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c149t_closed)⟩
noncomputable def c150M : Machine 4 := unpackMachine4 743959227
noncomputable def c150tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3d00c4c31f0c4cc00003000f003c0c
noncomputable def c150tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33cfc330ccccfe0cf40c203fbcfe
noncomputable def c150t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c150tl c150tr
noncomputable def c150S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c150t⟩
theorem c150tl_closed : every (GhostNGram.checkLocal c150M c150S 1) c150tl.values = true := by
  decide +kernel
theorem c150tr_closed : every (GhostNGram.checkLocal c150M c150S 1) c150tr.values = true := by
  decide +kernel
theorem c150t_closed : every (GhostNGram.checkLocal c150M c150S 1) c150t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c150tl c150tr (by decide +kernel) c150tl_closed c150tr_closed
noncomputable def c150 : VerifiedNonhalting4 := ⟨c150M,
  GhostNGram.check_neverHalts c150M c150S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c150t_closed)⟩
noncomputable def c151M : Machine 4 := unpackMachine4 756759227
noncomputable def c151t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xccc30f300308f03100cf430fe00f30f00c0033030c000003c000000300031
noncomputable def c151S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0xf0c0), c151t⟩
theorem c151t_closed : every (GhostNGram.checkLocal c151M c151S 2) c151t.values = true := by
  decide +kernel
noncomputable def c151 : VerifiedNonhalting4 := ⟨c151M,
  GhostNGram.check_neverHalts c151M c151S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c151t_closed)⟩
noncomputable def c152M : Machine 4 := unpackMachine4 763159227
noncomputable def c152tlll : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 13 0x115e3a6e6472400069a115d5a6e648640006922e7002a4544577e9b990026964e1872400048a115c008c140000000801730000a080090853861c90001a48
noncomputable def c152tllr : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 12 0x5ee2957291cb8a55ca4b617e9ba32e723a6e8cb618e9ba32e715a6e8cb61569ba32e7006a47cb9c01291f2d8404a47cb6101a91f2e71fa6e8c
noncomputable def c152tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 144149846632) c152tlll c152tllr
noncomputable def c152tlrl : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 12 0x72749fab0219d27eac072ea6372921ba98dca45e749fab01cb9a7dca486e69f72921b927dca45ee49f7291cb927dca45ee69f72917ba98dca4
noncomputable def c152tlrr : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 12 0xb9c01a7e46d84069f9100064e449515c029531b9c0127e4619e98eac0000002140579e98eac072769fab0219da7eac0727a63ab00000539125
noncomputable def c152tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 101429275328) c152tlrl c152tlrr
noncomputable def c152tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 144831765668) c152tll c152tlr
noncomputable def c152trll : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 12 0x11a63a5797b927f07200056965180023a5946011295a57ad863aad9d000085180915e3aad9db9c7eab676d85faad9db9c8eab674002964602
noncomputable def c152trlr : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 12 0x5eda63a619cb698e9865ed69fa619cb5a7e98686d69fa6197ba98f07272ea63c1c9cb9a7f07286e49fc1c97b9a7f07286e69fc1ca1ba98f072
noncomputable def c152trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 123365486706) c152trll c152trlr
noncomputable def c152trrl : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 12 0x5ed49f86adcb527e1ab000646240c04421573b011a595ceee723a63b6b618e98edad85fa63b64577e98edae71fa63b64578e98ed8000518903
noncomputable def c152trrr : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 12 0xb9c8f09eeed863c27bbb9c7f09eeed85fc27bb4578f09eedcb698e1ab86da6386ae1b5a7e1ab5ed69f86adcb5a7e1ab5eda6386ad15dfc27bb
noncomputable def c152trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 144773210539) c152trrl c152trrr
noncomputable def c152tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 144797395334) c152trl c152trr
noncomputable def c152t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 74591153565) c152tl c152tr
noncomputable def c152S : GhostNGram.Certificate 4 := ⟨(unpackWindows 14 2 6 0x8e97e9569a6369f49f01aa5929501200a085002000), (unpackWindows 11 2 6 0x86e72e5ee86d72d5edb61b9c457011000), c152t⟩
theorem c152tlll_closed : every (GhostNGram.checkLocal c152M c152S 1) c152tlll.values = true := by
  decide +kernel
theorem c152tllr_closed : every (GhostNGram.checkLocal c152M c152S 1) c152tllr.values = true := by
  decide +kernel
theorem c152tll_closed : every (GhostNGram.checkLocal c152M c152S 1) c152tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 144149846632) c152tlll c152tllr (by decide +kernel) c152tlll_closed c152tllr_closed
theorem c152tlrl_closed : every (GhostNGram.checkLocal c152M c152S 1) c152tlrl.values = true := by
  decide +kernel
theorem c152tlrr_closed : every (GhostNGram.checkLocal c152M c152S 1) c152tlrr.values = true := by
  decide +kernel
theorem c152tlr_closed : every (GhostNGram.checkLocal c152M c152S 1) c152tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 101429275328) c152tlrl c152tlrr (by decide +kernel) c152tlrl_closed c152tlrr_closed
theorem c152tl_closed : every (GhostNGram.checkLocal c152M c152S 1) c152tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 144831765668) c152tll c152tlr (by decide +kernel) c152tll_closed c152tlr_closed
theorem c152trll_closed : every (GhostNGram.checkLocal c152M c152S 1) c152trll.values = true := by
  decide +kernel
theorem c152trlr_closed : every (GhostNGram.checkLocal c152M c152S 1) c152trlr.values = true := by
  decide +kernel
theorem c152trl_closed : every (GhostNGram.checkLocal c152M c152S 1) c152trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 123365486706) c152trll c152trlr (by decide +kernel) c152trll_closed c152trlr_closed
theorem c152trrl_closed : every (GhostNGram.checkLocal c152M c152S 1) c152trrl.values = true := by
  decide +kernel
theorem c152trrr_closed : every (GhostNGram.checkLocal c152M c152S 1) c152trrr.values = true := by
  decide +kernel
theorem c152trr_closed : every (GhostNGram.checkLocal c152M c152S 1) c152trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 144773210539) c152trrl c152trrr (by decide +kernel) c152trrl_closed c152trrr_closed
theorem c152tr_closed : every (GhostNGram.checkLocal c152M c152S 1) c152tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 144797395334) c152trl c152trr (by decide +kernel) c152trl_closed c152trr_closed
theorem c152t_closed : every (GhostNGram.checkLocal c152M c152S 1) c152t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 74591153565) c152tl c152tr (by decide +kernel) c152tl_closed c152tr_closed
noncomputable def c152 : VerifiedNonhalting4 := ⟨c152M,
  GhostNGram.check_neverHalts c152M c152S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c152t_closed)⟩
noncomputable def c153M : Machine 4 := unpackMachine4 4545559247
noncomputable def c153tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30833d3cf7f3df0300310000cc0f303031
noncomputable def c153tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc3fcf30c3cf0f3ccff33330bcc20ccccf3
noncomputable def c153t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12482) c153tl c153tr
noncomputable def c153S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c153t⟩
theorem c153tl_closed : every (GhostNGram.checkLocal c153M c153S 1) c153tl.values = true := by
  decide +kernel
theorem c153tr_closed : every (GhostNGram.checkLocal c153M c153S 1) c153tr.values = true := by
  decide +kernel
theorem c153t_closed : every (GhostNGram.checkLocal c153M c153S 1) c153t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12482) c153tl c153tr (by decide +kernel) c153tl_closed c153tr_closed
noncomputable def c153 : VerifiedNonhalting4 := ⟨c153M,
  GhostNGram.check_neverHalts c153M c153S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c153t_closed)⟩
noncomputable def c154M : Machine 4 := unpackMachine4 8385559247
noncomputable def c154tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3c0f1f33c40331000c7c03103cc40c0c3cc303cc00000030c03c030ff0c
noncomputable def c154tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcc3c3f0f00ccc30f30f3cc0cc23cf0800c2f3fc4033d3c308ffc2
noncomputable def c154t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246769) c154tl c154tr
noncomputable def c154S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0xf0c0), c154t⟩
theorem c154tl_closed : every (GhostNGram.checkLocal c154M c154S 2) c154tl.values = true := by
  decide +kernel
theorem c154tr_closed : every (GhostNGram.checkLocal c154M c154S 2) c154tr.values = true := by
  decide +kernel
theorem c154t_closed : every (GhostNGram.checkLocal c154M c154S 2) c154t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246769) c154tl c154tr (by decide +kernel) c154tl_closed c154tr_closed
noncomputable def c154 : VerifiedNonhalting4 := ⟨c154M,
  GhostNGram.check_neverHalts c154M c154S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c154t_closed)⟩
noncomputable def c155M : Machine 4 := unpackMachine4 9665559247
noncomputable def c155tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcf4333d3f0f40c3d0f0f7fc3d000c4f00cfc030f0c00000030c0fc303c031
noncomputable def c155tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3cc3ff30ffc3cc30f33c3cc330f3cccc03330ccccf0c2fccf400c2fc30bf333
noncomputable def c155t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62269) c155tl c155tr
noncomputable def c155S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xfcf0c0), c155t⟩
theorem c155tl_closed : every (GhostNGram.checkLocal c155M c155S 2) c155tl.values = true := by
  decide +kernel
theorem c155tr_closed : every (GhostNGram.checkLocal c155M c155S 2) c155tr.values = true := by
  decide +kernel
theorem c155t_closed : every (GhostNGram.checkLocal c155M c155S 2) c155t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62269) c155tl c155tr (by decide +kernel) c155tl_closed c155tr_closed
noncomputable def c155 : VerifiedNonhalting4 := ⟨c155M,
  GhostNGram.check_neverHalts c155M c155S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c155t_closed)⟩
noncomputable def c156M : Machine 4 := unpackMachine4 17345559247
noncomputable def c156t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cfff3f33cfcc20ccc33f030b0310cf7c0c0000cc000c4cc2
noncomputable def c156S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c156t⟩
theorem c156t_closed : every (GhostNGram.checkLocal c156M c156S 1) c156t.values = true := by
  decide +kernel
noncomputable def c156 : VerifiedNonhalting4 := ⟨c156M,
  GhostNGram.check_neverHalts c156M c156S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c156t_closed)⟩
noncomputable def c157M : Machine 4 := unpackMachine4 21185559247
noncomputable def c157t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc3cc333f00308f0c200ccc0031f00c4f00c0000030c003330033d
noncomputable def c157S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 3 3 2 0xf0c0), c157t⟩
theorem c157t_closed : every (GhostNGram.checkLocal c157M c157S 2) c157t.values = true := by
  decide +kernel
noncomputable def c157 : VerifiedNonhalting4 := ⟨c157M,
  GhostNGram.check_neverHalts c157M c157S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c157t_closed)⟩
noncomputable def c158M : Machine 4 := unpackMachine4 22465559247
noncomputable def c158t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc3cc333f00308f0c200ccfc03100cf4f00c0000030c0000c40cfd
noncomputable def c158S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 3 3 2 0xf0c0), c158t⟩
theorem c158t_closed : every (GhostNGram.checkLocal c158M c158S 2) c158t.values = true := by
  decide +kernel
noncomputable def c158 : VerifiedNonhalting4 := ⟨c158M,
  GhostNGram.check_neverHalts c158M c158S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c158t_closed)⟩
noncomputable def c159M : Machine 4 := unpackMachine4 705559267
noncomputable def c159t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xccccf330cf002030bc33f0f403130f4cc00003c00f03033d
noncomputable def c159S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c159t⟩
theorem c159t_closed : every (GhostNGram.checkLocal c159M c159S 1) c159t.values = true := by
  decide +kernel
noncomputable def c159 : VerifiedNonhalting4 := ⟨c159M,
  GhostNGram.check_neverHalts c159M c159S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c159t_closed)⟩
noncomputable def c160M : Machine 4 := unpackMachine4 705559287
noncomputable def c160tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcc0f40031f00f4303dfc00030c00000330003c000f00c
noncomputable def c160tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30f33c0cff03300ccfc033fc0f4033d0030b3033
noncomputable def c160t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61501) c160tl c160tr
noncomputable def c160S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 6 3 2 0xfcfcc3f00), c160t⟩
theorem c160tl_closed : every (GhostNGram.checkLocal c160M c160S 2) c160tl.values = true := by
  decide +kernel
theorem c160tr_closed : every (GhostNGram.checkLocal c160M c160S 2) c160tr.values = true := by
  decide +kernel
theorem c160t_closed : every (GhostNGram.checkLocal c160M c160S 2) c160t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61501) c160tl c160tr (by decide +kernel) c160tl_closed c160tr_closed
noncomputable def c160 : VerifiedNonhalting4 := ⟨c160M,
  GhostNGram.check_neverHalts c160M c160S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c160t_closed)⟩
noncomputable def c161M : Machine 4 := unpackMachine4 705559327
noncomputable def c161t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33cc33d03083333033c0c0000cc00030031
noncomputable def c161S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c161t⟩
theorem c161t_closed : every (GhostNGram.checkLocal c161M c161S 1) c161t.values = true := by
  decide +kernel
noncomputable def c161 : VerifiedNonhalting4 := ⟨c161M,
  GhostNGram.check_neverHalts c161M c161S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c161t_closed)⟩
noncomputable def c162M : Machine 4 := unpackMachine4 708759367
noncomputable def c162tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf4303d3c03000310c0c7f0000c300300000000c0003c000000c
noncomputable def c162tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xccc30f30c0ccf033fc0cc300e003380002fc0f4033d003080033
noncomputable def c162t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61501) c162tl c162tr
noncomputable def c162S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0xfcf0c0), c162t⟩
theorem c162tl_closed : every (GhostNGram.checkLocal c162M c162S 2) c162tl.values = true := by
  decide +kernel
theorem c162tr_closed : every (GhostNGram.checkLocal c162M c162S 2) c162tr.values = true := by
  decide +kernel
theorem c162t_closed : every (GhostNGram.checkLocal c162M c162S 2) c162t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61501) c162tl c162tr (by decide +kernel) c162tl_closed c162tr_closed
noncomputable def c162 : VerifiedNonhalting4 := ⟨c162M,
  GhostNGram.check_neverHalts c162M c162S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c162t_closed)⟩
noncomputable def c163M : Machine 4 := unpackMachine4 724759367
noncomputable def c163tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3df0f7c0c00c403d330000c0000c00f000c0c
noncomputable def c163tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33ccc33f0cc333303bc0e00080c20038033
noncomputable def c163t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c163tl c163tr
noncomputable def c163S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c163t⟩
theorem c163tl_closed : every (GhostNGram.checkLocal c163M c163S 1) c163tl.values = true := by
  decide +kernel
theorem c163tr_closed : every (GhostNGram.checkLocal c163M c163S 1) c163tr.values = true := by
  decide +kernel
theorem c163t_closed : every (GhostNGram.checkLocal c163M c163S 1) c163t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c163tl c163tr (by decide +kernel) c163tl_closed c163tr_closed
noncomputable def c163 : VerifiedNonhalting4 := ⟨c163M,
  GhostNGram.check_neverHalts c163M c163S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c163t_closed)⟩
noncomputable def c164M : Machine 4 := unpackMachine4 727959367
noncomputable def c164t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x33cfc330ccfc0e0308c0e30cfc3d00f4c3df030000f000cc000c433d
noncomputable def c164S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c164t⟩
theorem c164t_closed : every (GhostNGram.checkLocal c164M c164S 1) c164t.values = true := by
  decide +kernel
noncomputable def c164 : VerifiedNonhalting4 := ⟨c164M,
  GhostNGram.check_neverHalts c164M c164S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c164t_closed)⟩
noncomputable def c165M : Machine 4 := unpackMachine4 731159367
noncomputable def c165tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf403d30f7c3d3303c0c0000c00f000031
noncomputable def c165tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf330cfc330ccfc0e030800e3038033
noncomputable def c165t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 2) c165tl c165tr
noncomputable def c165S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c165t⟩
theorem c165tl_closed : every (GhostNGram.checkLocal c165M c165S 1) c165tl.values = true := by
  decide +kernel
theorem c165tr_closed : every (GhostNGram.checkLocal c165M c165S 1) c165tr.values = true := by
  decide +kernel
theorem c165t_closed : every (GhostNGram.checkLocal c165M c165S 1) c165t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 2) c165tl c165tr (by decide +kernel) c165tl_closed c165tr_closed
noncomputable def c165 : VerifiedNonhalting4 := ⟨c165M,
  GhostNGram.check_neverHalts c165M c165S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c165t_closed)⟩
noncomputable def c166M : Machine 4 := unpackMachine4 743959367
noncomputable def c166tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0f7c3130f7c0c0003c003300031
noncomputable def c166tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33cfc330ccccfe0308c3ef0fbcfe
noncomputable def c166t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c166tl c166tr
noncomputable def c166S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c166t⟩
theorem c166tl_closed : every (GhostNGram.checkLocal c166M c166S 1) c166tl.values = true := by
  decide +kernel
theorem c166tr_closed : every (GhostNGram.checkLocal c166M c166S 1) c166tr.values = true := by
  decide +kernel
theorem c166t_closed : every (GhostNGram.checkLocal c166M c166S 1) c166t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c166tl c166tr (by decide +kernel) c166tl_closed c166tr_closed
noncomputable def c166 : VerifiedNonhalting4 := ⟨c166M,
  GhostNGram.check_neverHalts c166M c166S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c166t_closed)⟩
noncomputable def c167M : Machine 4 := unpackMachine4 756759367
noncomputable def c167tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0c0300cc0f300f000000c00f003f00
noncomputable def c167tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0f403d30f40310330cccf330331
noncomputable def c167tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16140) c167tll c167tlr
noncomputable def c167trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cfbc3e0cf80c23cf7f3d0c08c3e
noncomputable def c167trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3cff3333cc33300ccc33f0ccf33
noncomputable def c167tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16190) c167trl c167trr
noncomputable def c167t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c167tl c167tr
noncomputable def c167S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c167t⟩
theorem c167tll_closed : every (GhostNGram.checkLocal c167M c167S 1) c167tll.values = true := by
  decide +kernel
theorem c167tlr_closed : every (GhostNGram.checkLocal c167M c167S 1) c167tlr.values = true := by
  decide +kernel
theorem c167tl_closed : every (GhostNGram.checkLocal c167M c167S 1) c167tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16140) c167tll c167tlr (by decide +kernel) c167tll_closed c167tlr_closed
theorem c167trl_closed : every (GhostNGram.checkLocal c167M c167S 1) c167trl.values = true := by
  decide +kernel
theorem c167trr_closed : every (GhostNGram.checkLocal c167M c167S 1) c167trr.values = true := by
  decide +kernel
theorem c167tr_closed : every (GhostNGram.checkLocal c167M c167S 1) c167tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16190) c167trl c167trr (by decide +kernel) c167trl_closed c167trr_closed
theorem c167t_closed : every (GhostNGram.checkLocal c167M c167S 1) c167t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c167tl c167tr (by decide +kernel) c167tl_closed c167tr_closed
noncomputable def c167 : VerifiedNonhalting4 := ⟨c167M,
  GhostNGram.check_neverHalts c167M c167S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c167t_closed)⟩
noncomputable def c168M : Machine 4 := unpackMachine4 763159367
noncomputable def c168tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc7cccff33c0c0000cc03f03f0c
noncomputable def c168tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcc33333ccf3e03083c230f80fe
noncomputable def c168t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c168tl c168tr
noncomputable def c168S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c168t⟩
theorem c168tl_closed : every (GhostNGram.checkLocal c168M c168S 1) c168tl.values = true := by
  decide +kernel
theorem c168tr_closed : every (GhostNGram.checkLocal c168M c168S 1) c168tr.values = true := by
  decide +kernel
theorem c168t_closed : every (GhostNGram.checkLocal c168M c168S 1) c168t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c168tl c168tr (by decide +kernel) c168tl_closed c168tr_closed
noncomputable def c168 : VerifiedNonhalting4 := ⟨c168M,
  GhostNGram.check_neverHalts c168M c168S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c168t_closed)⟩
noncomputable def c169M : Machine 4 := unpackMachine4 8385559387
noncomputable def c169tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30f7c0c00c403d330000c0000c00f000c0c
noncomputable def c169tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf03ccf3003cc0f30cfc330cf40c200cc333
noncomputable def c169t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c169tl c169tr
noncomputable def c169S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c169t⟩
theorem c169tl_closed : every (GhostNGram.checkLocal c169M c169S 1) c169tl.values = true := by
  decide +kernel
theorem c169tr_closed : every (GhostNGram.checkLocal c169M c169S 1) c169tr.values = true := by
  decide +kernel
theorem c169t_closed : every (GhostNGram.checkLocal c169M c169S 1) c169t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c169tl c169tr (by decide +kernel) c169tl_closed c169tr_closed
noncomputable def c169 : VerifiedNonhalting4 := ⟨c169M,
  GhostNGram.check_neverHalts c169M c169S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c169t_closed)⟩
noncomputable def c170M : Machine 4 := unpackMachine4 9665559387
noncomputable def c170t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf03ccf3303fc330308c330ccfc3d00f4c3df030000f000cc000c433d
noncomputable def c170S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c170t⟩
theorem c170t_closed : every (GhostNGram.checkLocal c170M c170S 1) c170t.values = true := by
  decide +kernel
noncomputable def c170 : VerifiedNonhalting4 := ⟨c170M,
  GhostNGram.check_neverHalts c170M c170S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c170t_closed)⟩
noncomputable def c171M : Machine 4 := unpackMachine4 21185559387
noncomputable def c171t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30fc0c20ccccf303300310000cc0f03033d
noncomputable def c171S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c171t⟩
theorem c171t_closed : every (GhostNGram.checkLocal c171M c171S 1) c171t.values = true := by
  decide +kernel
noncomputable def c171 : VerifiedNonhalting4 := ⟨c171M,
  GhostNGram.check_neverHalts c171M c171S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c171t_closed)⟩
noncomputable def c172M : Machine 4 := unpackMachine4 22465559387
noncomputable def c172t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30fc0c20ccccf300c433d0000cc0f0300fd
noncomputable def c172S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c172t⟩
theorem c172t_closed : every (GhostNGram.checkLocal c172M c172S 1) c172t.values = true := by
  decide +kernel
noncomputable def c172 : VerifiedNonhalting4 := ⟨c172M,
  GhostNGram.check_neverHalts c172M c172S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c172t_closed)⟩
noncomputable def c173M : Machine 4 := unpackMachine4 708759447
noncomputable def c173tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c0f3003cf00f3f0c00000030c0cc300003c
noncomputable def c173tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf0cf4033dc0cf73031000c700310c0c7f031
noncomputable def c173tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258108) c173tll c173tlr
noncomputable def c173trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c33b00cef033bc0c2fccf400c2c030800ce
noncomputable def c173trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc3cc30f3cc3ccf33300ccf0333f0ccff333
noncomputable def c173tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258254) c173trl c173trr
noncomputable def c173t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62269) c173tl c173tr
noncomputable def c173S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 7 3 2 0x3f3f30fcc00), c173t⟩
theorem c173tll_closed : every (GhostNGram.checkLocal c173M c173S 2) c173tll.values = true := by
  decide +kernel
theorem c173tlr_closed : every (GhostNGram.checkLocal c173M c173S 2) c173tlr.values = true := by
  decide +kernel
theorem c173tl_closed : every (GhostNGram.checkLocal c173M c173S 2) c173tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258108) c173tll c173tlr (by decide +kernel) c173tll_closed c173tlr_closed
theorem c173trl_closed : every (GhostNGram.checkLocal c173M c173S 2) c173trl.values = true := by
  decide +kernel
theorem c173trr_closed : every (GhostNGram.checkLocal c173M c173S 2) c173trr.values = true := by
  decide +kernel
theorem c173tr_closed : every (GhostNGram.checkLocal c173M c173S 2) c173tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258254) c173trl c173trr (by decide +kernel) c173trl_closed c173trr_closed
theorem c173t_closed : every (GhostNGram.checkLocal c173M c173S 2) c173t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62269) c173tl c173tr (by decide +kernel) c173tl_closed c173tr_closed
noncomputable def c173 : VerifiedNonhalting4 := ⟨c173M,
  GhostNGram.check_neverHalts c173M c173S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c173t_closed)⟩
noncomputable def c174M : Machine 4 := unpackMachine4 711959447
noncomputable def c174tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcc0f7f031f00f4303d0c300f03c00000f000fc0000031
noncomputable def c174tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc3ccf033fc0cc03333c33bf0cefc0f4033d0030b3033
noncomputable def c174t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61501) c174tl c174tr
noncomputable def c174S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 6 3 2 0xfcfcc3f00), c174t⟩
theorem c174tl_closed : every (GhostNGram.checkLocal c174M c174S 2) c174tl.values = true := by
  decide +kernel
theorem c174tr_closed : every (GhostNGram.checkLocal c174M c174S 2) c174tr.values = true := by
  decide +kernel
theorem c174t_closed : every (GhostNGram.checkLocal c174M c174S 2) c174t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61501) c174tl c174tr (by decide +kernel) c174tl_closed c174tr_closed
noncomputable def c174 : VerifiedNonhalting4 := ⟨c174M,
  GhostNGram.check_neverHalts c174M c174S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c174t_closed)⟩
noncomputable def c175M : Machine 4 := unpackMachine4 715159447
noncomputable def c175tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcc0f4f03dfc0c7c03d0c0f430c03c0f0f000000033000fc0000031
noncomputable def c175tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xccc30f3cc0ccf033fc0ccf0cefc33800c200cf70002f003bc033
noncomputable def c175t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258109) c175tl c175tr
noncomputable def c175S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 6 3 2 0xfcfcc3f00), c175t⟩
theorem c175tl_closed : every (GhostNGram.checkLocal c175M c175S 2) c175tl.values = true := by
  decide +kernel
theorem c175tr_closed : every (GhostNGram.checkLocal c175M c175S 2) c175tr.values = true := by
  decide +kernel
theorem c175t_closed : every (GhostNGram.checkLocal c175M c175S 2) c175t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258109) c175tl c175tr (by decide +kernel) c175tl_closed c175tr_closed
noncomputable def c175 : VerifiedNonhalting4 := ⟨c175M,
  GhostNGram.check_neverHalts c175M c175S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c175t_closed)⟩
noncomputable def c176M : Machine 4 := unpackMachine4 724759447
noncomputable def c176tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3cf0fc3c0ccf03cc0000000f000c300f03c
noncomputable def c176tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3f3c7ff313c3c40c313fcf00031fc0c7fc31
noncomputable def c176tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16188) c176tll c176tlr
noncomputable def c176tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xf3cc03330c3cc3fce0cf380fce3ff38f0ce00cf400c23ffc4f3f1fcfc43ff1fffc4fcce
noncomputable def c176t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13297) c176tl c176tr
noncomputable def c176S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 3 3 2 0xf0c0), c176t⟩
theorem c176tll_closed : every (GhostNGram.checkLocal c176M c176S 2) c176tll.values = true := by
  decide +kernel
theorem c176tlr_closed : every (GhostNGram.checkLocal c176M c176S 2) c176tlr.values = true := by
  decide +kernel
theorem c176tl_closed : every (GhostNGram.checkLocal c176M c176S 2) c176tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16188) c176tll c176tlr (by decide +kernel) c176tll_closed c176tlr_closed
theorem c176tr_closed : every (GhostNGram.checkLocal c176M c176S 2) c176tr.values = true := by
  decide +kernel
theorem c176t_closed : every (GhostNGram.checkLocal c176M c176S 2) c176t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13297) c176tl c176tr (by decide +kernel) c176tl_closed c176tr_closed
noncomputable def c176 : VerifiedNonhalting4 := ⟨c176M,
  GhostNGram.check_neverHalts c176M c176S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c176t_closed)⟩
noncomputable def c177M : Machine 4 := unpackMachine4 727959447
noncomputable def c177t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33cfcf3f3380c233383333cf7c310cf7c3c0000cc000c7f3d
noncomputable def c177S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c177t⟩
theorem c177t_closed : every (GhostNGram.checkLocal c177M c177S 1) c177t.values = true := by
  decide +kernel
noncomputable def c177 : VerifiedNonhalting4 := ⟨c177M,
  GhostNGram.check_neverHalts c177M c177S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c177t_closed)⟩
noncomputable def c178M : Machine 4 := unpackMachine4 731159447
noncomputable def c178tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x65b294ad23396ca52b48ce5a00022b33968005b38ce5a002ece0004ca52a180013a94a860196800289400000000403396800089400120116860004bb52a18
noncomputable def c178tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x8a072d88000589ce5a02bada3396816eb68cb620000a0739695dab48065ab76ad23396bb52b48ce5ba94ad20196bb52b48065a576ad23396addab48
noncomputable def c178tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 109230500680) c178tlll c178tllr
noncomputable def c178tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x33295b2d419cca56cb5ce72575b2d419cadd6cb5ce72b75b2d419c8176cb5ce7205db2d419c80b6cb5000129532940006a54ca5ce7202db2d419c95d6cb5
noncomputable def c178tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x3b52302003202bb4d8000004530200012948c080006a523020032ed5b2d419cbb56cb50033a95b2d419cea56cb5ce73a95b2d739cbb56cb5
noncomputable def c178tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3546781412533) c178tlrl c178tlrr
noncomputable def c178tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 9129125) c178tll c178tlr
noncomputable def c178trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x673294a59b39cca52966ce5a002dd180004a529660033294a5981968005746ce5a0015d1819c816ed36ce7202bb4d800c816ed36ce7205bb4d8196800b746
noncomputable def c178trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x19c95da966ce72576a59b39cbb529660000576a59800c95da9660000ed4a59800cbb529660033a94a59819cea52966ce73a94a59819cbb52966
noncomputable def c178trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 111487334) c178trll c178trlr
noncomputable def c178trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xce720015b6f39c800b6db00332949b4c00cea526d30032ed49b4c0004a464830001a91920f39cadda9660032b76a59819cadda9660000229920c00c80456d3
noncomputable def c178trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x19cadda6dbce72b769b6f39cbb526db06725769b6f39c95da6db0673a949b6f39cea526dbce7205b9b6c19cca526dbce732949b6c19cbb526db
noncomputable def c178trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3546704176859) c178trrl c178trrr
noncomputable def c178tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 48081254) c178trl c178trr
noncomputable def c178t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 110730341686) c178tl c178tr
noncomputable def c178S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0x5bb45769da96a5294a405b8057000b008a00140010000), (unpackWindows 6 3 5 0x339c833900339cb41968000), c178t⟩
theorem c178tlll_closed : every (GhostNGram.checkLocal c178M c178S 2) c178tlll.values = true := by
  decide +kernel
theorem c178tllr_closed : every (GhostNGram.checkLocal c178M c178S 2) c178tllr.values = true := by
  decide +kernel
theorem c178tll_closed : every (GhostNGram.checkLocal c178M c178S 2) c178tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 109230500680) c178tlll c178tllr (by decide +kernel) c178tlll_closed c178tllr_closed
theorem c178tlrl_closed : every (GhostNGram.checkLocal c178M c178S 2) c178tlrl.values = true := by
  decide +kernel
theorem c178tlrr_closed : every (GhostNGram.checkLocal c178M c178S 2) c178tlrr.values = true := by
  decide +kernel
theorem c178tlr_closed : every (GhostNGram.checkLocal c178M c178S 2) c178tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3546781412533) c178tlrl c178tlrr (by decide +kernel) c178tlrl_closed c178tlrr_closed
theorem c178tl_closed : every (GhostNGram.checkLocal c178M c178S 2) c178tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 9129125) c178tll c178tlr (by decide +kernel) c178tll_closed c178tlr_closed
theorem c178trll_closed : every (GhostNGram.checkLocal c178M c178S 2) c178trll.values = true := by
  decide +kernel
theorem c178trlr_closed : every (GhostNGram.checkLocal c178M c178S 2) c178trlr.values = true := by
  decide +kernel
theorem c178trl_closed : every (GhostNGram.checkLocal c178M c178S 2) c178trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 111487334) c178trll c178trlr (by decide +kernel) c178trll_closed c178trlr_closed
theorem c178trrl_closed : every (GhostNGram.checkLocal c178M c178S 2) c178trrl.values = true := by
  decide +kernel
theorem c178trrr_closed : every (GhostNGram.checkLocal c178M c178S 2) c178trrr.values = true := by
  decide +kernel
theorem c178trr_closed : every (GhostNGram.checkLocal c178M c178S 2) c178trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3546704176859) c178trrl c178trrr (by decide +kernel) c178trrl_closed c178trrr_closed
theorem c178tr_closed : every (GhostNGram.checkLocal c178M c178S 2) c178tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 48081254) c178trl c178trr (by decide +kernel) c178trl_closed c178trr_closed
theorem c178t_closed : every (GhostNGram.checkLocal c178M c178S 2) c178t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 110730341686) c178tl c178tr (by decide +kernel) c178tl_closed c178tr_closed
noncomputable def c178 : VerifiedNonhalting4 := ⟨c178M,
  GhostNGram.check_neverHalts c178M c178S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c178t_closed)⟩
noncomputable def c179M : Machine 4 := unpackMachine4 740759447
noncomputable def c179t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33333cc0c233fbcfe00c7c310000cc0f0f033d
noncomputable def c179S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c179t⟩
theorem c179t_closed : every (GhostNGram.checkLocal c179M c179S 1) c179t.values = true := by
  decide +kernel
noncomputable def c179 : VerifiedNonhalting4 := ⟨c179M,
  GhostNGram.check_neverHalts c179M c179S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c179t_closed)⟩
noncomputable def c180M : Machine 4 := unpackMachine4 743959447
noncomputable def c180t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcf3f0cc33333f833d030bcfe30f4031f0c4cc00003c00f0f3c3d
noncomputable def c180S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c180t⟩
theorem c180t_closed : every (GhostNGram.checkLocal c180M c180S 1) c180t.values = true := by
  decide +kernel
noncomputable def c180 : VerifiedNonhalting4 := ⟨c180M,
  GhostNGram.check_neverHalts c180M c180S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c180t_closed)⟩
noncomputable def c181M : Machine 4 := unpackMachine4 4545559467
noncomputable def c181tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf4c3df0f7c3c0003c003300031
noncomputable def c181tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03ccf3303fc33f0080c230cc333
noncomputable def c181t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12290) c181tl c181tr
noncomputable def c181S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c181t⟩
theorem c181tl_closed : every (GhostNGram.checkLocal c181M c181S 1) c181tl.values = true := by
  decide +kernel
theorem c181tr_closed : every (GhostNGram.checkLocal c181M c181S 1) c181tr.values = true := by
  decide +kernel
theorem c181t_closed : every (GhostNGram.checkLocal c181M c181S 1) c181t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12290) c181tl c181tr (by decide +kernel) c181tl_closed c181tr_closed
noncomputable def c181 : VerifiedNonhalting4 := ⟨c181M,
  GhostNGram.check_neverHalts c181M c181S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c181t_closed)⟩
noncomputable def c182M : Machine 4 := unpackMachine4 5825559467
noncomputable def c182tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303130f3c3c00c4cc00000c00f003cc0
noncomputable def c182tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc23cf7f3df00833dc0f4c3df0f733d
noncomputable def c182tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c182tll c182tlr
noncomputable def c182trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f330ccf3333cccc33330bcc2c0cfc33
noncomputable def c182trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f0f0c3f30f3c3cc0fc3cccf3f3cfc0f
noncomputable def c182tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 243) c182trl c182trr
noncomputable def c182t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12482) c182tl c182tr
noncomputable def c182S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c182t⟩
theorem c182tll_closed : every (GhostNGram.checkLocal c182M c182S 1) c182tll.values = true := by
  decide +kernel
theorem c182tlr_closed : every (GhostNGram.checkLocal c182M c182S 1) c182tlr.values = true := by
  decide +kernel
theorem c182tl_closed : every (GhostNGram.checkLocal c182M c182S 1) c182tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c182tll c182tlr (by decide +kernel) c182tll_closed c182tlr_closed
theorem c182trl_closed : every (GhostNGram.checkLocal c182M c182S 1) c182trl.values = true := by
  decide +kernel
theorem c182trr_closed : every (GhostNGram.checkLocal c182M c182S 1) c182trr.values = true := by
  decide +kernel
theorem c182tr_closed : every (GhostNGram.checkLocal c182M c182S 1) c182tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 243) c182trl c182trr (by decide +kernel) c182trl_closed c182trr_closed
theorem c182t_closed : every (GhostNGram.checkLocal c182M c182S 1) c182t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12482) c182tl c182tr (by decide +kernel) c182tl_closed c182tr_closed
noncomputable def c182 : VerifiedNonhalting4 := ⟨c182M,
  GhostNGram.check_neverHalts c182M c182S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c182t_closed)⟩
noncomputable def c183M : Machine 4 := unpackMachine4 8385559467
noncomputable def c183t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c0f003cc0f0ccfc020308cf30cf7c3c00c403c0000cc030f0c02
noncomputable def c183S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c183t⟩
theorem c183t_closed : every (GhostNGram.checkLocal c183M c183S 1) c183t.values = true := by
  decide +kernel
noncomputable def c183 : VerifiedNonhalting4 := ⟨c183M,
  GhostNGram.check_neverHalts c183M c183S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c183t_closed)⟩
noncomputable def c184M : Machine 4 := unpackMachine4 9665559467
noncomputable def c184tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0f403d30f7c3c0003c003300031
noncomputable def c184tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03ccf3303fc33f0080c230cc333
noncomputable def c184t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c184tl c184tr
noncomputable def c184S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c184t⟩
theorem c184tl_closed : every (GhostNGram.checkLocal c184M c184S 1) c184tl.values = true := by
  decide +kernel
theorem c184tr_closed : every (GhostNGram.checkLocal c184M c184S 1) c184tr.values = true := by
  decide +kernel
theorem c184t_closed : every (GhostNGram.checkLocal c184M c184S 1) c184t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c184tl c184tr (by decide +kernel) c184tl_closed c184tr_closed
noncomputable def c184 : VerifiedNonhalting4 := ⟨c184M,
  GhostNGram.check_neverHalts c184M c184S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c184t_closed)⟩
noncomputable def c185M : Machine 4 := unpackMachine4 12225559467
noncomputable def c185tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf403d30f7c3d3303c3c0000c00f000031
noncomputable def c185tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0f33cc00f303fc33030803330cc333
noncomputable def c185t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c185tl c185tr
noncomputable def c185S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c185t⟩
theorem c185tl_closed : every (GhostNGram.checkLocal c185M c185S 1) c185tl.values = true := by
  decide +kernel
theorem c185tr_closed : every (GhostNGram.checkLocal c185M c185S 1) c185tr.values = true := by
  decide +kernel
theorem c185t_closed : every (GhostNGram.checkLocal c185M c185S 1) c185t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c185tl c185tr (by decide +kernel) c185tl_closed c185tr_closed
noncomputable def c185 : VerifiedNonhalting4 := ⟨c185M,
  GhostNGram.check_neverHalts c185M c185S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c185t_closed)⟩
noncomputable def c186M : Machine 4 := unpackMachine4 14785559467
noncomputable def c186t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c3f33ccc3ff0cfc020308333f0f403130f4cc00003c00f0f033d
noncomputable def c186S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c186t⟩
theorem c186t_closed : every (GhostNGram.checkLocal c186M c186S 1) c186t.values = true := by
  decide +kernel
noncomputable def c186 : VerifiedNonhalting4 := ⟨c186M,
  GhostNGram.check_neverHalts c186M c186S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c186t_closed)⟩
noncomputable def c187M : Machine 4 := unpackMachine4 17345559467
noncomputable def c187t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3ff0fc0c20ccccf300c433d0000cc0f0f3c02
noncomputable def c187S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c187t⟩
theorem c187t_closed : every (GhostNGram.checkLocal c187M c187S 1) c187t.values = true := by
  decide +kernel
noncomputable def c187 : VerifiedNonhalting4 := ⟨c187M,
  GhostNGram.check_neverHalts c187M c187S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c187t_closed)⟩
noncomputable def c188M : Machine 4 := unpackMachine4 18625559467
noncomputable def c188t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c3f33ccc3ff0cfc020308333f0f403130f4cc00003c00f0f033d
noncomputable def c188S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c188t⟩
theorem c188t_closed : every (GhostNGram.checkLocal c188M c188S 1) c188t.values = true := by
  decide +kernel
noncomputable def c188 : VerifiedNonhalting4 := ⟨c188M,
  GhostNGram.check_neverHalts c188M c188S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c188t_closed)⟩
noncomputable def c189M : Machine 4 := unpackMachine4 22465559467
noncomputable def c189t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30ffc3f0ccfc020308cf333f433d03f7c3c0000cc000c7cfd
noncomputable def c189S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c189t⟩
theorem c189t_closed : every (GhostNGram.checkLocal c189M c189S 1) c189t.values = true := by
  decide +kernel
noncomputable def c189 : VerifiedNonhalting4 := ⟨c189M,
  GhostNGram.check_neverHalts c189M c189S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c189t_closed)⟩
noncomputable def c190M : Machine 4 := unpackMachine4 705559487
noncomputable def c190t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xccccf30cf40c2f0cc03130f4cc00003c00f0f3c3d
noncomputable def c190S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c190t⟩
theorem c190t_closed : every (GhostNGram.checkLocal c190M c190S 1) c190t.values = true := by
  decide +kernel
noncomputable def c190 : VerifiedNonhalting4 := ⟨c190M,
  GhostNGram.check_neverHalts c190M c190S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c190t_closed)⟩
noncomputable def c191M : Machine 4 := unpackMachine4 705559527
noncomputable def c191tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcfcf0cfcf3f0fc00000cc00f03c3c
noncomputable def c191tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcc33333cc33dfff00310cc40c2
noncomputable def c191t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4092) c191tl c191tr
noncomputable def c191S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c191t⟩
theorem c191tl_closed : every (GhostNGram.checkLocal c191M c191S 1) c191tl.values = true := by
  decide +kernel
theorem c191tr_closed : every (GhostNGram.checkLocal c191M c191S 1) c191tr.values = true := by
  decide +kernel
theorem c191t_closed : every (GhostNGram.checkLocal c191M c191S 1) c191t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4092) c191tl c191tr (by decide +kernel) c191tl_closed c191tr_closed
noncomputable def c191 : VerifiedNonhalting4 := ⟨c191M,
  GhostNGram.check_neverHalts c191M c191S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c191t_closed)⟩
noncomputable def c192M : Machine 4 := unpackMachine4 4545559547
noncomputable def c192tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf4c3df0f7c3c0003c003300031
noncomputable def c192tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03c33333ccc33f3f7002030bc33
noncomputable def c192t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c192tl c192tr
noncomputable def c192S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c192t⟩
theorem c192tl_closed : every (GhostNGram.checkLocal c192M c192S 1) c192tl.values = true := by
  decide +kernel
theorem c192tr_closed : every (GhostNGram.checkLocal c192M c192S 1) c192tr.values = true := by
  decide +kernel
theorem c192t_closed : every (GhostNGram.checkLocal c192M c192S 1) c192t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c192tl c192tr (by decide +kernel) c192tl_closed c192tr_closed
noncomputable def c192 : VerifiedNonhalting4 := ⟨c192M,
  GhostNGram.check_neverHalts c192M c192S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c192t_closed)⟩
noncomputable def c193M : Machine 4 := unpackMachine4 8385559547
noncomputable def c193tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf10cf7ffcfcf3cfc00c4c3cf0f0fc00000cc000f0f3c
noncomputable def c193tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ccfff3cf0f303fc0ffc3c33333cc0c233f4ffd0f08ff3
noncomputable def c193t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c193tl c193tr
noncomputable def c193S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c193t⟩
theorem c193tl_closed : every (GhostNGram.checkLocal c193M c193S 1) c193tl.values = true := by
  decide +kernel
theorem c193tr_closed : every (GhostNGram.checkLocal c193M c193S 1) c193tr.values = true := by
  decide +kernel
theorem c193t_closed : every (GhostNGram.checkLocal c193M c193S 1) c193t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c193tl c193tr (by decide +kernel) c193tl_closed c193tr_closed
noncomputable def c193 : VerifiedNonhalting4 := ⟨c193M,
  GhostNGram.check_neverHalts c193M c193S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c193t_closed)⟩
noncomputable def c194M : Machine 4 := unpackMachine4 17345559547
noncomputable def c194t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3ff0fc333f0080c233cc33d33f7c3c0000cc000c7cfd
noncomputable def c194S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c194t⟩
theorem c194t_closed : every (GhostNGram.checkLocal c194M c194S 1) c194t.values = true := by
  decide +kernel
noncomputable def c194 : VerifiedNonhalting4 := ⟨c194M,
  GhostNGram.check_neverHalts c194M c194S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c194t_closed)⟩
noncomputable def c195M : Machine 4 := unpackMachine4 21185559547
noncomputable def c195tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfc433d3ff3ffc00c4cfcf3f0fc00000cc0f0f03fc
noncomputable def c195tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fffffff0fccfff3fc33333cc0c20ff4ffd0f08ff3
noncomputable def c195t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c195tl c195tr
noncomputable def c195S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c195t⟩
theorem c195tl_closed : every (GhostNGram.checkLocal c195M c195S 1) c195tl.values = true := by
  decide +kernel
theorem c195tr_closed : every (GhostNGram.checkLocal c195M c195S 1) c195tr.values = true := by
  decide +kernel
theorem c195t_closed : every (GhostNGram.checkLocal c195M c195S 1) c195t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c195tl c195tr (by decide +kernel) c195tl_closed c195tr_closed
noncomputable def c195 : VerifiedNonhalting4 := ⟨c195M,
  GhostNGram.check_neverHalts c195M c195S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c195t_closed)⟩
noncomputable def c196M : Machine 4 := unpackMachine4 711959567
noncomputable def c196tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c0f4c03d0c0f7303d0c300f03c00000f000fc0000031
noncomputable def c196tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30f33c0cff03300ccf30ce00cf400c20c33b3033
noncomputable def c196t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258109) c196tl c196tr
noncomputable def c196S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 6 3 2 0xfcfcc3300), c196t⟩
theorem c196tl_closed : every (GhostNGram.checkLocal c196M c196S 2) c196tl.values = true := by
  decide +kernel
theorem c196tr_closed : every (GhostNGram.checkLocal c196M c196S 2) c196tr.values = true := by
  decide +kernel
theorem c196t_closed : every (GhostNGram.checkLocal c196M c196S 2) c196t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258109) c196tl c196tr (by decide +kernel) c196tl_closed c196tr_closed
noncomputable def c196 : VerifiedNonhalting4 := ⟨c196M,
  GhostNGram.check_neverHalts c196M c196S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c196t_closed)⟩
noncomputable def c197M : Machine 4 := unpackMachine4 724759567
noncomputable def c197t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33333cc33d0308cce0cf3f3c0000cc0f0f0031
noncomputable def c197S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c197t⟩
theorem c197t_closed : every (GhostNGram.checkLocal c197M c197S 1) c197t.values = true := by
  decide +kernel
noncomputable def c197 : VerifiedNonhalting4 := ⟨c197M,
  GhostNGram.check_neverHalts c197M c197S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c197t_closed)⟩
noncomputable def c198M : Machine 4 := unpackMachine4 727959567
noncomputable def c198t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf30308cce0ccc0310000cc0f0f033d
noncomputable def c198S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c198t⟩
theorem c198t_closed : every (GhostNGram.checkLocal c198M c198S 1) c198t.values = true := by
  decide +kernel
noncomputable def c198 : VerifiedNonhalting4 := ⟨c198M,
  GhostNGram.check_neverHalts c198M c198S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c198t_closed)⟩
noncomputable def c199M : Machine 4 := unpackMachine4 731159567
noncomputable def c199tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0f0cc0f300f000000c00f003f00
noncomputable def c199tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x8f3dfcf7c3d00c403d30f433d
noncomputable def c199tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16188) c199tll c199tlr
noncomputable def c199tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3cff3333cc33330cfc333ccfccefc38cce0c3800e303bc0e3c38033
noncomputable def c199t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c199tl c199tr
noncomputable def c199S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c199t⟩
theorem c199tll_closed : every (GhostNGram.checkLocal c199M c199S 1) c199tll.values = true := by
  decide +kernel
theorem c199tlr_closed : every (GhostNGram.checkLocal c199M c199S 1) c199tlr.values = true := by
  decide +kernel
theorem c199tl_closed : every (GhostNGram.checkLocal c199M c199S 1) c199tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16188) c199tll c199tlr (by decide +kernel) c199tll_closed c199tlr_closed
theorem c199tr_closed : every (GhostNGram.checkLocal c199M c199S 1) c199tr.values = true := by
  decide +kernel
theorem c199t_closed : every (GhostNGram.checkLocal c199M c199S 1) c199t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c199tl c199tr (by decide +kernel) c199tl_closed c199tr_closed
noncomputable def c199 : VerifiedNonhalting4 := ⟨c199M,
  GhostNGram.check_neverHalts c199M c199S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c199t_closed)⟩
noncomputable def c200M : Machine 4 := unpackMachine4 743959567
noncomputable def c200t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xccccf3f3f80c233fbc33f0f403130f4cc00003c00f0f033d
noncomputable def c200S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c200t⟩
theorem c200t_closed : every (GhostNGram.checkLocal c200M c200S 1) c200t.values = true := by
  decide +kernel
noncomputable def c200 : VerifiedNonhalting4 := ⟨c200M,
  GhostNGram.check_neverHalts c200M c200S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c200t_closed)⟩
noncomputable def c201M : Machine 4 := unpackMachine4 756759567
noncomputable def c201t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3fcc33333cccfe03083c23ff80310ff3ffcf0f00003300fc0f3f033d
noncomputable def c201S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c201t⟩
theorem c201t_closed : every (GhostNGram.checkLocal c201M c201S 1) c201t.values = true := by
  decide +kernel
noncomputable def c201 : VerifiedNonhalting4 := ⟨c201M,
  GhostNGram.check_neverHalts c201M c201S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c201t_closed)⟩
noncomputable def c202M : Machine 4 := unpackMachine4 763159567
noncomputable def c202t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3fcc33333cc3fe0f08cfe3ff833dfff0031f0f00003300fc0f3f00c2
noncomputable def c202S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c202t⟩
theorem c202t_closed : every (GhostNGram.checkLocal c202M c202S 1) c202t.values = true := by
  decide +kernel
noncomputable def c202 : VerifiedNonhalting4 := ⟨c202M,
  GhostNGram.check_neverHalts c202M c202S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c202t_closed)⟩
noncomputable def c203M : Machine 4 := unpackMachine4 8385559587
noncomputable def c203t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x333ccf3033c3330cf40c203cff3c0cf0f3c30f00000c00cc0f0f0031
noncomputable def c203S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c203t⟩
theorem c203t_closed : every (GhostNGram.checkLocal c203M c203S 1) c203t.values = true := by
  decide +kernel
noncomputable def c203 : VerifiedNonhalting4 := ⟨c203M,
  GhostNGram.check_neverHalts c203M c203S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c203t_closed)⟩
noncomputable def c204M : Machine 4 := unpackMachine4 9665559587
noncomputable def c204t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccf030833333cc0310000cc0f0f033d
noncomputable def c204S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c204t⟩
theorem c204t_closed : every (GhostNGram.checkLocal c204M c204S 1) c204t.values = true := by
  decide +kernel
noncomputable def c204 : VerifiedNonhalting4 := ⟨c204M,
  GhostNGram.check_neverHalts c204M c204S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c204t_closed)⟩
noncomputable def c205M : Machine 4 := unpackMachine4 16065559587
noncomputable def c205t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33ffcff0ccc0c2f0cccf3f0f403130f4cc00003c00f0f033d
noncomputable def c205S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c205t⟩
theorem c205t_closed : every (GhostNGram.checkLocal c205M c205S 1) c205t.values = true := by
  decide +kernel
noncomputable def c205 : VerifiedNonhalting4 := ⟨c205M,
  GhostNGram.check_neverHalts c205M c205S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c205t_closed)⟩
noncomputable def c206M : Machine 4 := unpackMachine4 21185559587
noncomputable def c206tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffcfff0cfcf3f03fc3f03c3c0000cc00f03f3c
noncomputable def c206tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ffcff333fc3ff0ccccf30cc433d03083f3
noncomputable def c206t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 49) c206tl c206tr
noncomputable def c206S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c206t⟩
theorem c206tl_closed : every (GhostNGram.checkLocal c206M c206S 1) c206tl.values = true := by
  decide +kernel
theorem c206tr_closed : every (GhostNGram.checkLocal c206M c206S 1) c206tr.values = true := by
  decide +kernel
theorem c206t_closed : every (GhostNGram.checkLocal c206M c206S 1) c206t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 49) c206tl c206tr (by decide +kernel) c206tl_closed c206tr_closed
noncomputable def c206 : VerifiedNonhalting4 := ⟨c206M,
  GhostNGram.check_neverHalts c206M c206S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c206t_closed)⟩
noncomputable def c207M : Machine 4 := unpackMachine4 22465559587
noncomputable def c207t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33fc0c20ccccf300c433d0000cc0f0f03fd
noncomputable def c207S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c207t⟩
theorem c207t_closed : every (GhostNGram.checkLocal c207M c207S 1) c207t.values = true := by
  decide +kernel
noncomputable def c207 : VerifiedNonhalting4 := ⟨c207M,
  GhostNGram.check_neverHalts c207M c207S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c207t_closed)⟩
noncomputable def c208M : Machine 4 := unpackMachine4 708799227
noncomputable def c208tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc30cc00030c0ccc000c000030000c030c0
noncomputable def c208tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf303080ce0cccf3100c4c310cc433d
noncomputable def c208t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3852) c208tl c208tr
noncomputable def c208S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c208t⟩
theorem c208tl_closed : every (GhostNGram.checkLocal c208M c208S 1) c208tl.values = true := by
  decide +kernel
theorem c208tr_closed : every (GhostNGram.checkLocal c208M c208S 1) c208tr.values = true := by
  decide +kernel
theorem c208t_closed : every (GhostNGram.checkLocal c208M c208S 1) c208t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3852) c208tl c208tr (by decide +kernel) c208tl_closed c208tr_closed
noncomputable def c208 : VerifiedNonhalting4 := ⟨c208M,
  GhostNGram.check_neverHalts c208M c208S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c208t_closed)⟩
noncomputable def c209M : Machine 4 := unpackMachine4 711999227
noncomputable def c209t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3cc0ce0ccc33d3cc403d03080313030f0cc300000c0033003300c31
noncomputable def c209S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c209t⟩
theorem c209t_closed : every (GhostNGram.checkLocal c209M c209S 1) c209t.values = true := by
  decide +kernel
noncomputable def c209 : VerifiedNonhalting4 := ⟨c209M,
  GhostNGram.check_neverHalts c209M c209S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c209t_closed)⟩
noncomputable def c210M : Machine 4 := unpackMachine4 715199227
noncomputable def c210tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3130c4cc03030f0ccc00f00000300030030c0
noncomputable def c210tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33303cc30e03380330c080c200f433d000800e
noncomputable def c210t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3889) c210tl c210tr
noncomputable def c210S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c210t⟩
theorem c210tl_closed : every (GhostNGram.checkLocal c210M c210S 1) c210tl.values = true := by
  decide +kernel
theorem c210tr_closed : every (GhostNGram.checkLocal c210M c210S 1) c210tr.values = true := by
  decide +kernel
theorem c210t_closed : every (GhostNGram.checkLocal c210M c210S 1) c210t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3889) c210tl c210tr (by decide +kernel) c210tl_closed c210tr_closed
noncomputable def c210 : VerifiedNonhalting4 := ⟨c210M,
  GhostNGram.check_neverHalts c210M c210S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c210t_closed)⟩
noncomputable def c211M : Machine 4 := unpackMachine4 724799227
noncomputable def c211t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3cc0ce0ccc33d30c4f310308f0c3300c0ccc00000c000300c300031
noncomputable def c211S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c211t⟩
theorem c211t_closed : every (GhostNGram.checkLocal c211M c211S 1) c211t.values = true := by
  decide +kernel
noncomputable def c211 : VerifiedNonhalting4 := ⟨c211M,
  GhostNGram.check_neverHalts c211M c211S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c211t_closed)⟩
noncomputable def c212M : Machine 4 := unpackMachine4 727999227
noncomputable def c212t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3cc0ce0ccc33d0cc4f3103080313030f0cc300000c0033003300c31
noncomputable def c212S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c212t⟩
theorem c212t_closed : every (GhostNGram.checkLocal c212M c212S 1) c212t.values = true := by
  decide +kernel
noncomputable def c212 : VerifiedNonhalting4 := ⟨c212M,
  GhostNGram.check_neverHalts c212M c212S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c212t_closed)⟩
noncomputable def c213M : Machine 4 := unpackMachine4 731199227
noncomputable def c213tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc4cc03030f0ccc00f00000300030030c0
noncomputable def c213tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf303380330ccc3023cc403d0cf40c2
noncomputable def c213t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3121) c213tl c213tr
noncomputable def c213S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c213t⟩
theorem c213tl_closed : every (GhostNGram.checkLocal c213M c213S 1) c213tl.values = true := by
  decide +kernel
theorem c213tr_closed : every (GhostNGram.checkLocal c213M c213S 1) c213tr.values = true := by
  decide +kernel
theorem c213t_closed : every (GhostNGram.checkLocal c213M c213S 1) c213t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3121) c213tl c213tr (by decide +kernel) c213tl_closed c213tr_closed
noncomputable def c213 : VerifiedNonhalting4 := ⟨c213M,
  GhostNGram.check_neverHalts c213M c213S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c213t_closed)⟩
noncomputable def c214M : Machine 4 := unpackMachine4 734399227
noncomputable def c214t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf303383330cf4c313cc40c23c30cc030333000003000c300031
noncomputable def c214S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c214t⟩
theorem c214t_closed : every (GhostNGram.checkLocal c214M c214S 1) c214t.values = true := by
  decide +kernel
noncomputable def c214 : VerifiedNonhalting4 := ⟨c214M,
  GhostNGram.check_neverHalts c214M c214S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c214t_closed)⟩
noncomputable def c215M : Machine 4 := unpackMachine4 740799227
noncomputable def c215t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf303f83330cf4c313cc40c23c30cc030333000003000c300031
noncomputable def c215S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c215t⟩
theorem c215t_closed : every (GhostNGram.checkLocal c215M c215S 1) c215t.values = true := by
  decide +kernel
noncomputable def c215 : VerifiedNonhalting4 := ⟨c215M,
  GhostNGram.check_neverHalts c215M c215S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c215t_closed)⟩
noncomputable def c216M : Machine 4 := unpackMachine4 756799227
noncomputable def c216tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0c0f033c03f030c00003000cc00cc0
noncomputable def c216tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf303080fe0cccf3100c4c310cc433d
noncomputable def c216t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3852) c216tl c216tr
noncomputable def c216S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c216t⟩
theorem c216tl_closed : every (GhostNGram.checkLocal c216M c216S 1) c216tl.values = true := by
  decide +kernel
theorem c216tr_closed : every (GhostNGram.checkLocal c216M c216S 1) c216tr.values = true := by
  decide +kernel
theorem c216t_closed : every (GhostNGram.checkLocal c216M c216S 1) c216t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3852) c216tl c216tr (by decide +kernel) c216tl_closed c216tr_closed
noncomputable def c216 : VerifiedNonhalting4 := ⟨c216M,
  GhostNGram.check_neverHalts c216M c216S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c216t_closed)⟩
noncomputable def c217M : Machine 4 := unpackMachine4 759999227
noncomputable def c217tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf0ccf00fc030330c00003000cc00cc0
noncomputable def c217tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf30f080fe0ccc33d30c4f310fc40c2
noncomputable def c217t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 49) c217tl c217tr
noncomputable def c217S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c217t⟩
theorem c217tl_closed : every (GhostNGram.checkLocal c217M c217S 1) c217tl.values = true := by
  decide +kernel
theorem c217tr_closed : every (GhostNGram.checkLocal c217M c217S 1) c217tr.values = true := by
  decide +kernel
theorem c217t_closed : every (GhostNGram.checkLocal c217M c217S 1) c217t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 49) c217tl c217tr (by decide +kernel) c217tl_closed c217tr_closed
noncomputable def c217 : VerifiedNonhalting4 := ⟨c217M,
  GhostNGram.check_neverHalts c217M c217S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c217t_closed)⟩
noncomputable def c218M : Machine 4 := unpackMachine4 763199227
noncomputable def c218tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf0ccf00fc030330c00003000cc00cc0
noncomputable def c218tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cc0fe0ccc0c230c4f310cf43c2
noncomputable def c218t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 49) c218tl c218tr
noncomputable def c218S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c218t⟩
theorem c218tl_closed : every (GhostNGram.checkLocal c218M c218S 1) c218tl.values = true := by
  decide +kernel
theorem c218tr_closed : every (GhostNGram.checkLocal c218M c218S 1) c218tr.values = true := by
  decide +kernel
theorem c218t_closed : every (GhostNGram.checkLocal c218M c218S 1) c218t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 49) c218tl c218tr (by decide +kernel) c218tl_closed c218tr_closed
noncomputable def c218 : VerifiedNonhalting4 := ⟨c218M,
  GhostNGram.check_neverHalts c218M c218S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c218t_closed)⟩
noncomputable def c219M : Machine 4 := unpackMachine4 1985599247
noncomputable def c219tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc4f0c00c70310f00fc000000c03300c0c
noncomputable def c219tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f3f0833303cc0c2c3c73f10cf4cc2
noncomputable def c219t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13105) c219tl c219tr
noncomputable def c219S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c219t⟩
theorem c219tl_closed : every (GhostNGram.checkLocal c219M c219S 1) c219tl.values = true := by
  decide +kernel
theorem c219tr_closed : every (GhostNGram.checkLocal c219M c219S 1) c219tr.values = true := by
  decide +kernel
theorem c219t_closed : every (GhostNGram.checkLocal c219M c219S 1) c219t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13105) c219tl c219tr (by decide +kernel) c219tl_closed c219tr_closed
noncomputable def c219 : VerifiedNonhalting4 := ⟨c219M,
  GhostNGram.check_neverHalts c219M c219S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c219t_closed)⟩
noncomputable def c220M : Machine 4 := unpackMachine4 4545599247
noncomputable def c220tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f100c7031ccc4c0c0000cc03f00f0c
noncomputable def c220tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3c33303cc3c20cf40c23308fc2
noncomputable def c220t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13297) c220tl c220tr
noncomputable def c220S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c220t⟩
theorem c220tl_closed : every (GhostNGram.checkLocal c220M c220S 1) c220tl.values = true := by
  decide +kernel
theorem c220tr_closed : every (GhostNGram.checkLocal c220M c220S 1) c220tr.values = true := by
  decide +kernel
theorem c220t_closed : every (GhostNGram.checkLocal c220M c220S 1) c220t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13297) c220tl c220tr (by decide +kernel) c220tl_closed c220tr_closed
noncomputable def c220 : VerifiedNonhalting4 := ⟨c220M,
  GhostNGram.check_neverHalts c220M c220S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c220t_closed)⟩
noncomputable def c221M : Machine 4 := unpackMachine4 8385599247
noncomputable def c221tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xccc4031c0c4c0c0000cc03f00f0c
noncomputable def c221tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3c33303cccc2cfc433d0308fc2
noncomputable def c221t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c221tl c221tr
noncomputable def c221S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c221t⟩
theorem c221tl_closed : every (GhostNGram.checkLocal c221M c221S 1) c221tl.values = true := by
  decide +kernel
theorem c221tr_closed : every (GhostNGram.checkLocal c221M c221S 1) c221tr.values = true := by
  decide +kernel
theorem c221t_closed : every (GhostNGram.checkLocal c221M c221S 1) c221t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c221tl c221tr (by decide +kernel) c221tl_closed c221tr_closed
noncomputable def c221 : VerifiedNonhalting4 := ⟨c221M,
  GhostNGram.check_neverHalts c221M c221S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c221t_closed)⟩
noncomputable def c222M : Machine 4 := unpackMachine4 9665599247
noncomputable def c222tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xccc4031c0c4c0c0000cc03f00f0c
noncomputable def c222tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3c33303cccc2cfc433d0308fc2
noncomputable def c222t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c222tl c222tr
noncomputable def c222S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c222t⟩
theorem c222tl_closed : every (GhostNGram.checkLocal c222M c222S 1) c222tl.values = true := by
  decide +kernel
theorem c222tr_closed : every (GhostNGram.checkLocal c222M c222S 1) c222tr.values = true := by
  decide +kernel
theorem c222t_closed : every (GhostNGram.checkLocal c222M c222S 1) c222t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c222tl c222tr (by decide +kernel) c222tl_closed c222tr_closed
noncomputable def c222 : VerifiedNonhalting4 := ⟨c222M,
  GhostNGram.check_neverHalts c222M c222S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c222t_closed)⟩
noncomputable def c223M : Machine 4 := unpackMachine4 10945599247
noncomputable def c223tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3331c3c4f0c00c70313300fc00000c003c00c0c
noncomputable def c223tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3c0330ccc0f30308cc200f433d0008fc2
noncomputable def c223t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13297) c223tl c223tr
noncomputable def c223S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c223t⟩
theorem c223tl_closed : every (GhostNGram.checkLocal c223M c223S 1) c223tl.values = true := by
  decide +kernel
theorem c223tr_closed : every (GhostNGram.checkLocal c223M c223S 1) c223tr.values = true := by
  decide +kernel
theorem c223t_closed : every (GhostNGram.checkLocal c223M c223S 1) c223t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13297) c223tl c223tr (by decide +kernel) c223tl_closed c223tr_closed
noncomputable def c223 : VerifiedNonhalting4 := ⟨c223M,
  GhostNGram.check_neverHalts c223M c223S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c223t_closed)⟩
noncomputable def c224M : Machine 4 := unpackMachine4 17345599247
noncomputable def c224tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xccc4031c0c4c0c0000cc03f00f0c
noncomputable def c224tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfc33303cccc2cfc433d0308fc2
noncomputable def c224t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c224tl c224tr
noncomputable def c224S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c224t⟩
theorem c224tl_closed : every (GhostNGram.checkLocal c224M c224S 1) c224tl.values = true := by
  decide +kernel
theorem c224tr_closed : every (GhostNGram.checkLocal c224M c224S 1) c224tr.values = true := by
  decide +kernel
theorem c224t_closed : every (GhostNGram.checkLocal c224M c224S 1) c224t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c224tl c224tr (by decide +kernel) c224tl_closed c224tr_closed
noncomputable def c224 : VerifiedNonhalting4 := ⟨c224M,
  GhostNGram.check_neverHalts c224M c224S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c224t_closed)⟩
noncomputable def c225M : Machine 4 := unpackMachine4 21185599247
noncomputable def c225tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3313c30031c0c4fc000000c03300c0c
noncomputable def c225tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f3f0833303cc0c2c3c73f10cf4cc2
noncomputable def c225t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13105) c225tl c225tr
noncomputable def c225S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c225t⟩
theorem c225tl_closed : every (GhostNGram.checkLocal c225M c225S 1) c225tl.values = true := by
  decide +kernel
theorem c225tr_closed : every (GhostNGram.checkLocal c225M c225S 1) c225tr.values = true := by
  decide +kernel
theorem c225t_closed : every (GhostNGram.checkLocal c225M c225S 1) c225t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13105) c225tl c225tr (by decide +kernel) c225tl_closed c225tr_closed
noncomputable def c225 : VerifiedNonhalting4 := ⟨c225M,
  GhostNGram.check_neverHalts c225M c225S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c225t_closed)⟩
noncomputable def c226M : Machine 4 := unpackMachine4 22465599247
noncomputable def c226tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf100c7031ccc4c0c0000cc03f00f0c
noncomputable def c226tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f3f0833303cccc2cfc433d03083c2
noncomputable def c226t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c226tl c226tr
noncomputable def c226S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c226t⟩
theorem c226tl_closed : every (GhostNGram.checkLocal c226M c226S 1) c226tl.values = true := by
  decide +kernel
theorem c226tr_closed : every (GhostNGram.checkLocal c226M c226S 1) c226tr.values = true := by
  decide +kernel
theorem c226t_closed : every (GhostNGram.checkLocal c226M c226S 1) c226t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c226tl c226tr (by decide +kernel) c226tl_closed c226tr_closed
noncomputable def c226 : VerifiedNonhalting4 := ⟨c226M,
  GhostNGram.check_neverHalts c226M c226S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c226t_closed)⟩
noncomputable def c227M : Machine 4 := unpackMachine4 23745599247
noncomputable def c227tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xccc4031c0c4c0c0000cc03f00f0c
noncomputable def c227tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfc33303cccc2cfc433d0308fc2
noncomputable def c227t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c227tl c227tr
noncomputable def c227S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c227t⟩
theorem c227tl_closed : every (GhostNGram.checkLocal c227M c227S 1) c227tl.values = true := by
  decide +kernel
theorem c227tr_closed : every (GhostNGram.checkLocal c227M c227S 1) c227tr.values = true := by
  decide +kernel
theorem c227t_closed : every (GhostNGram.checkLocal c227M c227S 1) c227t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c227tl c227tr (by decide +kernel) c227tl_closed c227tr_closed
noncomputable def c227 : VerifiedNonhalting4 := ⟨c227M,
  GhostNGram.check_neverHalts c227M c227S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c227t_closed)⟩
noncomputable def c228M : Machine 4 := unpackMachine4 1985599267
noncomputable def c228tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf4c3d3c30c0c0c30031f303f003303c000000c003c0000c
noncomputable def c228tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf3033c33300ccc333ccf302030b0023cf40020c0b0c2
noncomputable def c228t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c228tl c228tr
noncomputable def c228S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c228t⟩
theorem c228tl_closed : every (GhostNGram.checkLocal c228M c228S 1) c228tl.values = true := by
  decide +kernel
theorem c228tr_closed : every (GhostNGram.checkLocal c228M c228S 1) c228tr.values = true := by
  decide +kernel
theorem c228t_closed : every (GhostNGram.checkLocal c228M c228S 1) c228t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c228tl c228tr (by decide +kernel) c228tl_closed c228tr_closed
noncomputable def c228 : VerifiedNonhalting4 := ⟨c228M,
  GhostNGram.check_neverHalts c228M c228S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c228t_closed)⟩
noncomputable def c229M : Machine 4 := unpackMachine4 3265599267
noncomputable def c229tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30f4f0c00c403d3303cc00003c00fc00c0c
noncomputable def c229tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c3333ccc0f3030b0c23cf7002cc08c33
noncomputable def c229t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c229tl c229tr
noncomputable def c229S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c229t⟩
theorem c229tl_closed : every (GhostNGram.checkLocal c229M c229S 1) c229tl.values = true := by
  decide +kernel
theorem c229tr_closed : every (GhostNGram.checkLocal c229M c229S 1) c229tr.values = true := by
  decide +kernel
theorem c229t_closed : every (GhostNGram.checkLocal c229M c229S 1) c229t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c229tl c229tr (by decide +kernel) c229tl_closed c229tr_closed
noncomputable def c229 : VerifiedNonhalting4 := ⟨c229M,
  GhostNGram.check_neverHalts c229M c229S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c229t_closed)⟩
noncomputable def c230M : Machine 4 := unpackMachine4 5825599267
noncomputable def c230tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3d0cf40313030f0c00f7f003303c000000c003c03cc0
noncomputable def c230tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3c0cf3ccc0f3003c03330cc0c2c00b302c308333
noncomputable def c230t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3901) c230tl c230tr
noncomputable def c230S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c230t⟩
theorem c230tl_closed : every (GhostNGram.checkLocal c230M c230S 1) c230tl.values = true := by
  decide +kernel
theorem c230tr_closed : every (GhostNGram.checkLocal c230M c230S 1) c230tr.values = true := by
  decide +kernel
theorem c230t_closed : every (GhostNGram.checkLocal c230M c230S 1) c230t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3901) c230tl c230tr (by decide +kernel) c230tl_closed c230tr_closed
noncomputable def c230 : VerifiedNonhalting4 := ⟨c230M,
  GhostNGram.check_neverHalts c230M c230S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c230t_closed)⟩
noncomputable def c231M : Machine 4 := unpackMachine4 8385599267
noncomputable def c231tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30f4c0c3c30031fc00cc00003c000c03cc0
noncomputable def c231tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c3333ccc0f3030b0c23cf7002cc08c33
noncomputable def c231t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c231tl c231tr
noncomputable def c231S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c231t⟩
theorem c231tl_closed : every (GhostNGram.checkLocal c231M c231S 1) c231tl.values = true := by
  decide +kernel
theorem c231tr_closed : every (GhostNGram.checkLocal c231M c231S 1) c231tr.values = true := by
  decide +kernel
theorem c231t_closed : every (GhostNGram.checkLocal c231M c231S 1) c231t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c231tl c231tr (by decide +kernel) c231tl_closed c231tr_closed
noncomputable def c231 : VerifiedNonhalting4 := ⟨c231M,
  GhostNGram.check_neverHalts c231M c231S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c231t_closed)⟩
noncomputable def c232M : Machine 4 := unpackMachine4 9665599267
noncomputable def c232tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30f4f0c00c43313303cc00003c00fc00c0c
noncomputable def c232tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c3333ccc0f3030b0c23cf7002cc08c33
noncomputable def c232t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c232tl c232tr
noncomputable def c232S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c232t⟩
theorem c232tl_closed : every (GhostNGram.checkLocal c232M c232S 1) c232tl.values = true := by
  decide +kernel
theorem c232tr_closed : every (GhostNGram.checkLocal c232M c232S 1) c232tr.values = true := by
  decide +kernel
theorem c232t_closed : every (GhostNGram.checkLocal c232M c232S 1) c232t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c232tl c232tr (by decide +kernel) c232tl_closed c232tr_closed
noncomputable def c232 : VerifiedNonhalting4 := ⟨c232M,
  GhostNGram.check_neverHalts c232M c232S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c232t_closed)⟩
noncomputable def c233M : Machine 4 := unpackMachine4 10945599267
noncomputable def c233tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf4c3d3030f0c00c7f003303c000000c003c03cc0
noncomputable def c233tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cc0cf30cc3333ccc0c2c3083023cf7002cc08033
noncomputable def c233t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c233tl c233tr
noncomputable def c233S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c233t⟩
theorem c233tl_closed : every (GhostNGram.checkLocal c233M c233S 1) c233tl.values = true := by
  decide +kernel
theorem c233tr_closed : every (GhostNGram.checkLocal c233M c233S 1) c233tr.values = true := by
  decide +kernel
theorem c233t_closed : every (GhostNGram.checkLocal c233M c233S 1) c233t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c233tl c233tr (by decide +kernel) c233tl_closed c233tr_closed
noncomputable def c233 : VerifiedNonhalting4 := ⟨c233M,
  GhostNGram.check_neverHalts c233M c233S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c233t_closed)⟩
noncomputable def c234M : Machine 4 := unpackMachine4 12225599267
noncomputable def c234tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf4f0c00c4c3d3303cc00003c00fc00c0c
noncomputable def c234tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf0cccf3303cf0c2c00b3020308c33
noncomputable def c234t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3901) c234tl c234tr
noncomputable def c234S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c234t⟩
theorem c234tl_closed : every (GhostNGram.checkLocal c234M c234S 1) c234tl.values = true := by
  decide +kernel
theorem c234tr_closed : every (GhostNGram.checkLocal c234M c234S 1) c234tr.values = true := by
  decide +kernel
theorem c234t_closed : every (GhostNGram.checkLocal c234M c234S 1) c234t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3901) c234tl c234tr (by decide +kernel) c234tl_closed c234tr_closed
noncomputable def c234 : VerifiedNonhalting4 := ⟨c234M,
  GhostNGram.check_neverHalts c234M c234S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c234t_closed)⟩
noncomputable def c235M : Machine 4 := unpackMachine4 14785599267
noncomputable def c235tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf4f0c00c4c3d3303cc00003c00fc00c0c
noncomputable def c235tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff0cccf3303cf0c2c00b3020308c33
noncomputable def c235t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3901) c235tl c235tr
noncomputable def c235S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c235t⟩
theorem c235tl_closed : every (GhostNGram.checkLocal c235M c235S 1) c235tl.values = true := by
  decide +kernel
theorem c235tr_closed : every (GhostNGram.checkLocal c235M c235S 1) c235tr.values = true := by
  decide +kernel
theorem c235t_closed : every (GhostNGram.checkLocal c235M c235S 1) c235t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3901) c235tl c235tr (by decide +kernel) c235tl_closed c235tr_closed
noncomputable def c235 : VerifiedNonhalting4 := ⟨c235M,
  GhostNGram.check_neverHalts c235M c235S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c235t_closed)⟩
noncomputable def c236M : Machine 4 := unpackMachine4 16065599267
noncomputable def c236tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf4f0c00c4c3d3303cc00003c00fc00c0c
noncomputable def c236tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff0cccf3303cf0c2c00b3020308c33
noncomputable def c236t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3901) c236tl c236tr
noncomputable def c236S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c236t⟩
theorem c236tl_closed : every (GhostNGram.checkLocal c236M c236S 1) c236tl.values = true := by
  decide +kernel
theorem c236tr_closed : every (GhostNGram.checkLocal c236M c236S 1) c236tr.values = true := by
  decide +kernel
theorem c236t_closed : every (GhostNGram.checkLocal c236M c236S 1) c236t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3901) c236tl c236tr (by decide +kernel) c236tl_closed c236tr_closed
noncomputable def c236 : VerifiedNonhalting4 := ⟨c236M,
  GhostNGram.check_neverHalts c236M c236S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c236t_closed)⟩
noncomputable def c237M : Machine 4 := unpackMachine4 18625599267
noncomputable def c237tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc008f3dfcf7c3d00c4c3d0cf4f0c3033c0c3300000f003f00f303f0c
noncomputable def c237tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3fc0ff33fcf3f30ffc3ffcfc0f33ccff33f0cc0c2c308c330ccfcf3
noncomputable def c237t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13058) c237tl c237tr
noncomputable def c237S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c237t⟩
theorem c237tl_closed : every (GhostNGram.checkLocal c237M c237S 1) c237tl.values = true := by
  decide +kernel
theorem c237tr_closed : every (GhostNGram.checkLocal c237M c237S 1) c237tr.values = true := by
  decide +kernel
theorem c237t_closed : every (GhostNGram.checkLocal c237M c237S 1) c237t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13058) c237tl c237tr (by decide +kernel) c237tl_closed c237tr_closed
noncomputable def c237 : VerifiedNonhalting4 := ⟨c237M,
  GhostNGram.check_neverHalts c237M c237S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c237t_closed)⟩
noncomputable def c238M : Machine 4 := unpackMachine4 21185599267
noncomputable def c238tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc4331ff00c0c3c33cc00f03f000003c003300fc0
noncomputable def c238tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cc0ff30cc3333ccc0c2c30b0020cf4f3dcc0b3c2
noncomputable def c238t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c238tl c238tr
noncomputable def c238S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c238t⟩
theorem c238tl_closed : every (GhostNGram.checkLocal c238M c238S 1) c238tl.values = true := by
  decide +kernel
theorem c238tr_closed : every (GhostNGram.checkLocal c238M c238S 1) c238tr.values = true := by
  decide +kernel
theorem c238t_closed : every (GhostNGram.checkLocal c238M c238S 1) c238t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c238tl c238tr (by decide +kernel) c238tl_closed c238tr_closed
noncomputable def c238 : VerifiedNonhalting4 := ⟨c238M,
  GhostNGram.check_neverHalts c238M c238S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c238t_closed)⟩
noncomputable def c239M : Machine 4 := unpackMachine4 22465599267
noncomputable def c239tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfc4c3d3030f0c00c7cc03f03f000003c003303fc0
noncomputable def c239tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cc0ff30cc3333ccf0c20f0b3023cf7002030b3c2
noncomputable def c239t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c239tl c239tr
noncomputable def c239S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c239t⟩
theorem c239tl_closed : every (GhostNGram.checkLocal c239M c239S 1) c239tl.values = true := by
  decide +kernel
theorem c239tr_closed : every (GhostNGram.checkLocal c239M c239S 1) c239tr.values = true := by
  decide +kernel
theorem c239t_closed : every (GhostNGram.checkLocal c239M c239S 1) c239t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c239tl c239tr (by decide +kernel) c239tl_closed c239tr_closed
noncomputable def c239 : VerifiedNonhalting4 := ⟨c239M,
  GhostNGram.check_neverHalts c239M c239S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c239t_closed)⟩
noncomputable def c240M : Machine 4 := unpackMachine4 23745599267
noncomputable def c240tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30f433d3030f0c00c7cc03f03f000003c003303fc0
noncomputable def c240tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf303fcc330cccf33c3083c2c00b302030b3c2
noncomputable def c240t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3901) c240tl c240tr
noncomputable def c240S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c240t⟩
theorem c240tl_closed : every (GhostNGram.checkLocal c240M c240S 1) c240tl.values = true := by
  decide +kernel
theorem c240tr_closed : every (GhostNGram.checkLocal c240M c240S 1) c240tr.values = true := by
  decide +kernel
theorem c240t_closed : every (GhostNGram.checkLocal c240M c240S 1) c240t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3901) c240tl c240tr (by decide +kernel) c240tl_closed c240tr_closed
noncomputable def c240 : VerifiedNonhalting4 := ⟨c240M,
  GhostNGram.check_neverHalts c240M c240S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c240t_closed)⟩
noncomputable def c241M : Machine 4 := unpackMachine4 705599287
noncomputable def c241tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf00f4330c000c4c03dcc030f00c0000330000c303f00c
noncomputable def c241tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33cf30f33c3cff0f300cccc0f300308c033f00cc30f3
noncomputable def c241t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 829) c241tl c241tr
noncomputable def c241S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 7 3 2 0x3f3f30fc300), c241t⟩
theorem c241tl_closed : every (GhostNGram.checkLocal c241M c241S 2) c241tl.values = true := by
  decide +kernel
theorem c241tr_closed : every (GhostNGram.checkLocal c241M c241S 2) c241tr.values = true := by
  decide +kernel
theorem c241t_closed : every (GhostNGram.checkLocal c241M c241S 2) c241t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 829) c241tl c241tr (by decide +kernel) c241tl_closed c241tr_closed
noncomputable def c241 : VerifiedNonhalting4 := ⟨c241M,
  GhostNGram.check_neverHalts c241M c241S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c241t_closed)⟩
noncomputable def c242M : Machine 4 := unpackMachine4 8385599427
noncomputable def c242t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x33c33303ccf3d30f433d0308f3cf300c3cfc00000f0003003300031
noncomputable def c242S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c242t⟩
theorem c242t_closed : every (GhostNGram.checkLocal c242M c242S 1) c242t.values = true := by
  decide +kernel
noncomputable def c242 : VerifiedNonhalting4 := ⟨c242M,
  GhostNGram.check_neverHalts c242M c242S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c242t_closed)⟩
noncomputable def c243M : Machine 4 := unpackMachine4 9665599427
noncomputable def c243t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x33c33303ccf3d30f433d030803130f0f3c3300000f003f00f300331
noncomputable def c243S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c243t⟩
theorem c243t_closed : every (GhostNGram.checkLocal c243M c243S 1) c243t.values = true := by
  decide +kernel
noncomputable def c243 : VerifiedNonhalting4 := ⟨c243M,
  GhostNGram.check_neverHalts c243M c243S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c243t_closed)⟩
noncomputable def c244M : Machine 4 := unpackMachine4 10945599427
noncomputable def c244tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc7cc030f0f3c3c03f000000c00f000cc0
noncomputable def c244tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf00cc33303cc30230f433d3cf40c2
noncomputable def c244t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c244tl c244tr
noncomputable def c244S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c244t⟩
theorem c244tl_closed : every (GhostNGram.checkLocal c244M c244S 1) c244tl.values = true := by
  decide +kernel
theorem c244tr_closed : every (GhostNGram.checkLocal c244M c244S 1) c244tr.values = true := by
  decide +kernel
theorem c244t_closed : every (GhostNGram.checkLocal c244M c244S 1) c244t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c244tl c244tr (by decide +kernel) c244tl_closed c244tr_closed
noncomputable def c244 : VerifiedNonhalting4 := ⟨c244M,
  GhostNGram.check_neverHalts c244M c244S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c244t_closed)⟩
noncomputable def c245M : Machine 4 := unpackMachine4 21185599427
noncomputable def c245tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3c0f00fc0ff00cc00003c00fc03cc0
noncomputable def c245tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff030833303cc33d00c433130f4f3d
noncomputable def c245t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3900) c245tl c245tr
noncomputable def c245S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c245t⟩
theorem c245tl_closed : every (GhostNGram.checkLocal c245M c245S 1) c245tl.values = true := by
  decide +kernel
theorem c245tr_closed : every (GhostNGram.checkLocal c245M c245S 1) c245tr.values = true := by
  decide +kernel
theorem c245t_closed : every (GhostNGram.checkLocal c245M c245S 1) c245t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3900) c245tl c245tr (by decide +kernel) c245tl_closed c245tr_closed
noncomputable def c245 : VerifiedNonhalting4 := ⟨c245M,
  GhostNGram.check_neverHalts c245M c245S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c245t_closed)⟩
noncomputable def c246M : Machine 4 := unpackMachine4 22465599427
noncomputable def c246tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3c3f03fc030f0cc00003c00fc03cc0
noncomputable def c246tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff0f0833303ccf3d0fc4c3d0cf40c2
noncomputable def c246t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 49) c246tl c246tr
noncomputable def c246S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c246t⟩
theorem c246tl_closed : every (GhostNGram.checkLocal c246M c246S 1) c246tl.values = true := by
  decide +kernel
theorem c246tr_closed : every (GhostNGram.checkLocal c246M c246S 1) c246tr.values = true := by
  decide +kernel
theorem c246t_closed : every (GhostNGram.checkLocal c246M c246S 1) c246t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 49) c246tl c246tr (by decide +kernel) c246tl_closed c246tr_closed
noncomputable def c246 : VerifiedNonhalting4 := ⟨c246M,
  GhostNGram.check_neverHalts c246M c246S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c246t_closed)⟩
noncomputable def c247M : Machine 4 := unpackMachine4 23745599427
noncomputable def c247tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3c3f03fc030f0cc00003c00fc03cc0
noncomputable def c247tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc33303cc0c230f433d3cf43c2
noncomputable def c247t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 49) c247tl c247tr
noncomputable def c247S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c247t⟩
theorem c247tl_closed : every (GhostNGram.checkLocal c247M c247S 1) c247tl.values = true := by
  decide +kernel
theorem c247tr_closed : every (GhostNGram.checkLocal c247M c247S 1) c247tr.values = true := by
  decide +kernel
theorem c247t_closed : every (GhostNGram.checkLocal c247M c247S 1) c247t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 49) c247tl c247tr (by decide +kernel) c247tl_closed c247tr_closed
noncomputable def c247 : VerifiedNonhalting4 := ⟨c247M,
  GhostNGram.check_neverHalts c247M c247S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c247t_closed)⟩
noncomputable def c248M : Machine 4 := unpackMachine4 715199447
noncomputable def c248tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x228175ee0052792f7b80149e4001222d2791d0b8000a3000000000402eeb8000a18001201168612eb80149e4
noncomputable def c248tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x114c092e80014cddbba00000c09d770014cdd75e60001746f7980005d102660115746f770014cdd
noncomputable def c248tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 9129125) c248tll c248tlr
noncomputable def c248trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x1222add39d7b800b74ebdee002dd38097004582e4ba0000a059d77000082ebddc00020b92eb800b74e
noncomputable def c248trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x25c0a66f0ef770006bc34ba00032f0ef7b8299bbb00005a6520d2eb8299bbb75ee0a66eedd770006bc3
noncomputable def c248tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 9069699) c248trl c248trr
noncomputable def c248t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1995012310538) c248tl c248tr
noncomputable def c248S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x8b4002801140010000), (unpackWindows 9 3 5 0x5ef775ee975d2e85eee75dc04b80048000), c248t⟩
theorem c248tll_closed : every (GhostNGram.checkLocal c248M c248S 2) c248tll.values = true := by
  decide +kernel
theorem c248tlr_closed : every (GhostNGram.checkLocal c248M c248S 2) c248tlr.values = true := by
  decide +kernel
theorem c248tl_closed : every (GhostNGram.checkLocal c248M c248S 2) c248tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 9129125) c248tll c248tlr (by decide +kernel) c248tll_closed c248tlr_closed
theorem c248trl_closed : every (GhostNGram.checkLocal c248M c248S 2) c248trl.values = true := by
  decide +kernel
theorem c248trr_closed : every (GhostNGram.checkLocal c248M c248S 2) c248trr.values = true := by
  decide +kernel
theorem c248tr_closed : every (GhostNGram.checkLocal c248M c248S 2) c248tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 9069699) c248trl c248trr (by decide +kernel) c248trl_closed c248trr_closed
theorem c248t_closed : every (GhostNGram.checkLocal c248M c248S 2) c248t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1995012310538) c248tl c248tr (by decide +kernel) c248tl_closed c248tr_closed
noncomputable def c248 : VerifiedNonhalting4 := ⟨c248M,
  GhostNGram.check_neverHalts c248M c248S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c248t_closed)⟩
noncomputable def c249M : Machine 4 := unpackMachine4 724799447
noncomputable def c249tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcc4f3c00c7c313f00c3c0000300330033c
noncomputable def c249tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cc3ce3f383330cf40c2f3c4ff1ffc4cce
noncomputable def c249t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3313) c249tl c249tr
noncomputable def c249S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c249t⟩
theorem c249tl_closed : every (GhostNGram.checkLocal c249M c249S 1) c249tl.values = true := by
  decide +kernel
theorem c249tr_closed : every (GhostNGram.checkLocal c249M c249S 1) c249tr.values = true := by
  decide +kernel
theorem c249t_closed : every (GhostNGram.checkLocal c249M c249S 1) c249t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3313) c249tl c249tr (by decide +kernel) c249tl_closed c249tr_closed
noncomputable def c249 : VerifiedNonhalting4 := ⟨c249M,
  GhostNGram.check_neverHalts c249M c249S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c249t_closed)⟩
noncomputable def c250M : Machine 4 := unpackMachine4 727999447
noncomputable def c250t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ccfce0ccc0c2ffc433d333bf3100c7c3130f00003300fc03cf3cf1
noncomputable def c250S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c250t⟩
theorem c250t_closed : every (GhostNGram.checkLocal c250M c250S 1) c250t.values = true := by
  decide +kernel
noncomputable def c250 : VerifiedNonhalting4 := ⟨c250M,
  GhostNGram.check_neverHalts c250M c250S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c250t_closed)⟩
noncomputable def c251M : Machine 4 := unpackMachine4 731199447
noncomputable def c251tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f31f3c4f3c00c7c313300fc00000c003c00c3c
noncomputable def c251tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ccfce00cc333030830e00f433d0008cce
noncomputable def c251t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c251tl c251tr
noncomputable def c251S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c251t⟩
theorem c251tl_closed : every (GhostNGram.checkLocal c251M c251S 1) c251tl.values = true := by
  decide +kernel
theorem c251tr_closed : every (GhostNGram.checkLocal c251M c251S 1) c251tr.values = true := by
  decide +kernel
theorem c251t_closed : every (GhostNGram.checkLocal c251M c251S 1) c251t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c251tl c251tr (by decide +kernel) c251tl_closed c251tr_closed
noncomputable def c251 : VerifiedNonhalting4 := ⟨c251M,
  GhostNGram.check_neverHalts c251M c251S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c251t_closed)⟩
noncomputable def c252M : Machine 4 := unpackMachine4 763199447
noncomputable def c252tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf100c7c31fcc4c3c0000cc03f00f3c
noncomputable def c252tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ccffe0ccccfe0cf40c20f083fe
noncomputable def c252t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c252tl c252tr
noncomputable def c252S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c252t⟩
theorem c252tl_closed : every (GhostNGram.checkLocal c252M c252S 1) c252tl.values = true := by
  decide +kernel
theorem c252tr_closed : every (GhostNGram.checkLocal c252M c252S 1) c252tr.values = true := by
  decide +kernel
theorem c252t_closed : every (GhostNGram.checkLocal c252M c252S 1) c252t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c252tl c252tr (by decide +kernel) c252tl_closed c252tr_closed
noncomputable def c252 : VerifiedNonhalting4 := ⟨c252M,
  GhostNGram.check_neverHalts c252M c252S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c252t_closed)⟩
noncomputable def c253M : Machine 4 := unpackMachine4 3265599467
noncomputable def c253tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33f10cf70f1ccc40f10fc4f3c00c4fc00000cc030f3031
noncomputable def c253tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3cf0f0ccc0f3303c3c23f08cc2fc080c2f30bfc2
noncomputable def c253t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c253tl c253tr
noncomputable def c253S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c253t⟩
theorem c253tl_closed : every (GhostNGram.checkLocal c253M c253S 1) c253tl.values = true := by
  decide +kernel
theorem c253tr_closed : every (GhostNGram.checkLocal c253M c253S 1) c253tr.values = true := by
  decide +kernel
theorem c253t_closed : every (GhostNGram.checkLocal c253M c253S 1) c253t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c253tl c253tr (by decide +kernel) c253tl_closed c253tr_closed
noncomputable def c253 : VerifiedNonhalting4 := ⟨c253M,
  GhostNGram.check_neverHalts c253M c253S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c253t_closed)⟩
noncomputable def c254M : Machine 4 := unpackMachine4 5825599467
noncomputable def c254tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x31c0c7c3c3cf3f3c3303cc00000c003c00c3c
noncomputable def c254tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x330bf02030b0c23cf7f3dc0f433dccf7c02
noncomputable def c254tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c254tll c254tlr
noncomputable def c254trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cf3003c0f3c3cccf3ccccf3300cf0330ccff33
noncomputable def c254trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf33c0cfc33cccfcc3cf0f303fc0f0c3ff0f
noncomputable def c254tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12303) c254trl c254trr
noncomputable def c254t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15554) c254tl c254tr
noncomputable def c254S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c254t⟩
theorem c254tll_closed : every (GhostNGram.checkLocal c254M c254S 1) c254tll.values = true := by
  decide +kernel
theorem c254tlr_closed : every (GhostNGram.checkLocal c254M c254S 1) c254tlr.values = true := by
  decide +kernel
theorem c254tl_closed : every (GhostNGram.checkLocal c254M c254S 1) c254tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c254tll c254tlr (by decide +kernel) c254tll_closed c254tlr_closed
theorem c254trl_closed : every (GhostNGram.checkLocal c254M c254S 1) c254trl.values = true := by
  decide +kernel
theorem c254trr_closed : every (GhostNGram.checkLocal c254M c254S 1) c254trr.values = true := by
  decide +kernel
theorem c254tr_closed : every (GhostNGram.checkLocal c254M c254S 1) c254tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12303) c254trl c254trr (by decide +kernel) c254trl_closed c254trr_closed
theorem c254t_closed : every (GhostNGram.checkLocal c254M c254S 1) c254t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15554) c254tl c254tr (by decide +kernel) c254tl_closed c254tr_closed
noncomputable def c254 : VerifiedNonhalting4 := ⟨c254M,
  GhostNGram.check_neverHalts c254M c254S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c254t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part075
