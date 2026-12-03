import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part016
noncomputable def c124M : Machine 4 := unpackMachine4 1189993447
noncomputable def c124tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f0c100f0400c13c007f0013c304f03cfc0f330000000030000c0f00001
noncomputable def c124tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf033fc0cff0fe0c3f8f0fe000cc003ef00fbc032f00340032003c800fe
noncomputable def c124t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13) c124tl c124tr
noncomputable def c124S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 5 3 2 0x3f3c3f00), c124t⟩
theorem c124tl_closed : every (GhostNGram.checkLocal c124M c124S 2) c124tl.values = true := by
  decide +kernel
theorem c124tr_closed : every (GhostNGram.checkLocal c124M c124S 2) c124tr.values = true := by
  decide +kernel
theorem c124t_closed : every (GhostNGram.checkLocal c124M c124S 2) c124t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13) c124tl c124tr (by decide +kernel) c124tl_closed c124tr_closed
noncomputable def c124 : VerifiedNonhalting4 := ⟨c124M,
  GhostNGram.check_neverHalts c124M c124S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c124t_closed)⟩
noncomputable def c125M : Machine 4 := unpackMachine4 1189993487
noncomputable def c125t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0cfcfe00cc0fe03c803e33f800d03043c1f0f00003000c3c0004032
noncomputable def c125S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c125t⟩
theorem c125t_closed : every (GhostNGram.checkLocal c125M c125S 1) c125t.values = true := by
  decide +kernel
noncomputable def c125 : VerifiedNonhalting4 := ⟨c125M,
  GhostNGram.check_neverHalts c125M c125S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c125t_closed)⟩
noncomputable def c126M : Machine 4 := unpackMachine4 422033587
noncomputable def c126tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc100f033c0004f000000c000c00cc0
noncomputable def c126tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcc3300cf03030c03e0cf40320cc833e
noncomputable def c126t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c126tl c126tr
noncomputable def c126S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c126t⟩
theorem c126tl_closed : every (GhostNGram.checkLocal c126M c126S 1) c126tl.values = true := by
  decide +kernel
theorem c126tr_closed : every (GhostNGram.checkLocal c126M c126S 1) c126tr.values = true := by
  decide +kernel
theorem c126t_closed : every (GhostNGram.checkLocal c126M c126S 1) c126t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c126tl c126tr (by decide +kernel) c126tl_closed c126tr_closed
noncomputable def c126 : VerifiedNonhalting4 := ⟨c126M,
  GhostNGram.check_neverHalts c126M c126S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c126t_closed)⟩
noncomputable def c127M : Machine 4 := unpackMachine4 8934033207
noncomputable def c127tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf4001030403d3c00cc00000c000c00fc0
noncomputable def c127tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf33ccff3033cc330cc803e0cf8f33
noncomputable def c127t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c127tl c127tr
noncomputable def c127S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c127t⟩
theorem c127tl_closed : every (GhostNGram.checkLocal c127M c127S 1) c127tl.values = true := by
  decide +kernel
theorem c127tr_closed : every (GhostNGram.checkLocal c127M c127S 1) c127tr.values = true := by
  decide +kernel
theorem c127t_closed : every (GhostNGram.checkLocal c127M c127S 1) c127t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c127tl c127tr (by decide +kernel) c127tl_closed c127tr_closed
noncomputable def c127 : VerifiedNonhalting4 := ⟨c127M,
  GhostNGram.check_neverHalts c127M c127S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c127t_closed)⟩
noncomputable def c128M : Machine 4 := unpackMachine4 11494033207
noncomputable def c128tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33d00040c100f4cc00000c003c00fc0
noncomputable def c128tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf33ccff3033cc330cc803e0cf8f33
noncomputable def c128t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c128tl c128tr
noncomputable def c128S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c128t⟩
theorem c128tl_closed : every (GhostNGram.checkLocal c128M c128S 1) c128tl.values = true := by
  decide +kernel
theorem c128tr_closed : every (GhostNGram.checkLocal c128M c128S 1) c128tr.values = true := by
  decide +kernel
theorem c128t_closed : every (GhostNGram.checkLocal c128M c128S 1) c128t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c128tl c128tr (by decide +kernel) c128tl_closed c128tr_closed
noncomputable def c128 : VerifiedNonhalting4 := ⟨c128M,
  GhostNGram.check_neverHalts c128M c128S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c128t_closed)⟩
noncomputable def c129M : Machine 4 := unpackMachine4 102049287
noncomputable def c129tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0cc300cc00030f000000c000c000c0
noncomputable def c129tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c13c040c1c3043013c30001c007301
noncomputable def c129tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 780) c129tll c129tlr
noncomputable def c129trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f200c833203c833d3f0403dc0f733d
noncomputable def c129trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30c30c0f303030c0030cf80fec3fb003
noncomputable def c129tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c129trl c129trr
noncomputable def c129t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13249) c129tl c129tr
noncomputable def c129S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c129t⟩
theorem c129tll_closed : every (GhostNGram.checkLocal c129M c129S 1) c129tll.values = true := by
  decide +kernel
theorem c129tlr_closed : every (GhostNGram.checkLocal c129M c129S 1) c129tlr.values = true := by
  decide +kernel
theorem c129tl_closed : every (GhostNGram.checkLocal c129M c129S 1) c129tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 780) c129tll c129tlr (by decide +kernel) c129tll_closed c129tlr_closed
theorem c129trl_closed : every (GhostNGram.checkLocal c129M c129S 1) c129trl.values = true := by
  decide +kernel
theorem c129trr_closed : every (GhostNGram.checkLocal c129M c129S 1) c129trr.values = true := by
  decide +kernel
theorem c129tr_closed : every (GhostNGram.checkLocal c129M c129S 1) c129tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c129trl c129trr (by decide +kernel) c129trl_closed c129trr_closed
theorem c129t_closed : every (GhostNGram.checkLocal c129M c129S 1) c129t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13249) c129tl c129tr (by decide +kernel) c129tl_closed c129tr_closed
noncomputable def c129 : VerifiedNonhalting4 := ⟨c129M,
  GhostNGram.check_neverHalts c129M c129S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c129t_closed)⟩
noncomputable def c130M : Machine 4 := unpackMachine4 166049287
noncomputable def c130tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf040c1c307301c0043013c04f0c3300c0c03000003000f00c300001
noncomputable def c130tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc30f003cc0c0fe00f833ec3f80f200c83320cf4fc100f703dccf70f2
noncomputable def c130t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13249) c130tl c130tr
noncomputable def c130S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c130t⟩
theorem c130tl_closed : every (GhostNGram.checkLocal c130M c130S 1) c130tl.values = true := by
  decide +kernel
theorem c130tr_closed : every (GhostNGram.checkLocal c130M c130S 1) c130tr.values = true := by
  decide +kernel
theorem c130t_closed : every (GhostNGram.checkLocal c130M c130S 1) c130t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13249) c130tl c130tr (by decide +kernel) c130tl_closed c130tr_closed
noncomputable def c130 : VerifiedNonhalting4 := ⟨c130M,
  GhostNGram.check_neverHalts c130M c130S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c130t_closed)⟩
noncomputable def c131M : Machine 4 := unpackMachine4 230049287
noncomputable def c131tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf040c1c307301c0043013c04f0c3300c0c03000003000f00c300001
noncomputable def c131tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc30f003cc0c0fe00f833ec3f80f200c83320cf4fc100f703dccf70f2
noncomputable def c131t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13249) c131tl c131tr
noncomputable def c131S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c131t⟩
theorem c131tl_closed : every (GhostNGram.checkLocal c131M c131S 1) c131tl.values = true := by
  decide +kernel
theorem c131tr_closed : every (GhostNGram.checkLocal c131M c131S 1) c131tr.values = true := by
  decide +kernel
theorem c131t_closed : every (GhostNGram.checkLocal c131M c131S 1) c131t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13249) c131tl c131tr (by decide +kernel) c131tl_closed c131tr_closed
noncomputable def c131 : VerifiedNonhalting4 := ⟨c131M,
  GhostNGram.check_neverHalts c131M c131S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c131t_closed)⟩
noncomputable def c132M : Machine 4 := unpackMachine4 294049287
noncomputable def c132tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x4300ccc03300c000000300000300c0c0
noncomputable def c132tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf0400c1c0304330100c07030130c073301
noncomputable def c132tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196609) c132tll c132tlr
noncomputable def c132tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3000c0003c000f00fe000f800fe303fb00f2000c800f2000f4c3c10cf0733c1c00f4c0f2
noncomputable def c132t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197569) c132tl c132tr
noncomputable def c132S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 5 3 2 0x330ccc00), c132t⟩
theorem c132tll_closed : every (GhostNGram.checkLocal c132M c132S 2) c132tll.values = true := by
  decide +kernel
theorem c132tlr_closed : every (GhostNGram.checkLocal c132M c132S 2) c132tlr.values = true := by
  decide +kernel
theorem c132tl_closed : every (GhostNGram.checkLocal c132M c132S 2) c132tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196609) c132tll c132tlr (by decide +kernel) c132tll_closed c132tlr_closed
theorem c132tr_closed : every (GhostNGram.checkLocal c132M c132S 2) c132tr.values = true := by
  decide +kernel
theorem c132t_closed : every (GhostNGram.checkLocal c132M c132S 2) c132t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197569) c132tl c132tr (by decide +kernel) c132tl_closed c132tr_closed
noncomputable def c132 : VerifiedNonhalting4 := ⟨c132M,
  GhostNGram.check_neverHalts c132M c132S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c132t_closed)⟩
noncomputable def c133M : Machine 4 := unpackMachine4 422049287
noncomputable def c133t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fb00303c803d00c803e03040010c040c00000c0030303c1
noncomputable def c133S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c133t⟩
theorem c133t_closed : every (GhostNGram.checkLocal c133M c133S 1) c133t.values = true := by
  decide +kernel
noncomputable def c133 : VerifiedNonhalting4 := ⟨c133M,
  GhostNGram.check_neverHalts c133M c133S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c133t_closed)⟩
noncomputable def c134M : Machine 4 := unpackMachine4 486049287
noncomputable def c134tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x13300c0c3c300c00000c003c030c0
noncomputable def c134tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33c1c304cc10f04f013004301cc040c1
noncomputable def c134tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12289) c134tll c134tlr
noncomputable def c134trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf2c0c8332cccb33d00f703d0cf4032
noncomputable def c134trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30c3c3fb003cc0f33e00fb03e0cf80fe
noncomputable def c134tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c134trl c134trr
noncomputable def c134t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c134tl c134tr
noncomputable def c134S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c134t⟩
theorem c134tll_closed : every (GhostNGram.checkLocal c134M c134S 1) c134tll.values = true := by
  decide +kernel
theorem c134tlr_closed : every (GhostNGram.checkLocal c134M c134S 1) c134tlr.values = true := by
  decide +kernel
theorem c134tl_closed : every (GhostNGram.checkLocal c134M c134S 1) c134tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12289) c134tll c134tlr (by decide +kernel) c134tll_closed c134tlr_closed
theorem c134trl_closed : every (GhostNGram.checkLocal c134M c134S 1) c134trl.values = true := by
  decide +kernel
theorem c134trr_closed : every (GhostNGram.checkLocal c134M c134S 1) c134trr.values = true := by
  decide +kernel
theorem c134tr_closed : every (GhostNGram.checkLocal c134M c134S 1) c134tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c134trl c134trr (by decide +kernel) c134trl_closed c134trr_closed
theorem c134t_closed : every (GhostNGram.checkLocal c134M c134S 1) c134t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c134tl c134tr (by decide +kernel) c134tl_closed c134tr_closed
noncomputable def c134 : VerifiedNonhalting4 := ⟨c134M,
  GhostNGram.check_neverHalts c134M c134S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c134t_closed)⟩
noncomputable def c135M : Machine 4 := unpackMachine4 742049287
noncomputable def c135tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf040c1c307301c0043013c04f0c3300c0c03000003000f00c300001
noncomputable def c135tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3cf033cccc0fe00f833ec3f80f200c83320cf4fc100f703dccf70f2
noncomputable def c135t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13249) c135tl c135tr
noncomputable def c135S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c135t⟩
theorem c135tl_closed : every (GhostNGram.checkLocal c135M c135S 1) c135tl.values = true := by
  decide +kernel
theorem c135tr_closed : every (GhostNGram.checkLocal c135M c135S 1) c135tr.values = true := by
  decide +kernel
theorem c135t_closed : every (GhostNGram.checkLocal c135M c135S 1) c135t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13249) c135tl c135tr (by decide +kernel) c135tl_closed c135tr_closed
noncomputable def c135 : VerifiedNonhalting4 := ⟨c135M,
  GhostNGram.check_neverHalts c135M c135S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c135t_closed)⟩
noncomputable def c136M : Machine 4 := unpackMachine4 934049287
noncomputable def c136tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf04030100304300c000003000003000001
noncomputable def c136tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc0cf30333c0cc00fe000c800f2000f8c033
noncomputable def c136t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61) c136tl c136tr
noncomputable def c136S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 6 3 2 0xfcfcc3300), c136t⟩
theorem c136tl_closed : every (GhostNGram.checkLocal c136M c136S 2) c136tl.values = true := by
  decide +kernel
theorem c136tr_closed : every (GhostNGram.checkLocal c136M c136S 2) c136tr.values = true := by
  decide +kernel
theorem c136t_closed : every (GhostNGram.checkLocal c136M c136S 2) c136t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61) c136tl c136tr (by decide +kernel) c136tl_closed c136tr_closed
noncomputable def c136 : VerifiedNonhalting4 := ⟨c136M,
  GhostNGram.check_neverHalts c136M c136S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c136t_closed)⟩
noncomputable def c137M : Machine 4 := unpackMachine4 1062049287
noncomputable def c137tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x30403c100004330c0fc3003010ff000cc00cf0000c00000030000c300300c
noncomputable def c137tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc3f333fccc0f3033f8c033333cc0cf2000f8003200cf40f3d003c800fe
noncomputable def c137t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61) c137tl c137tr
noncomputable def c137S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 2 3 2 0xc0), c137t⟩
theorem c137tl_closed : every (GhostNGram.checkLocal c137M c137S 2) c137tl.values = true := by
  decide +kernel
theorem c137tr_closed : every (GhostNGram.checkLocal c137M c137S 2) c137tr.values = true := by
  decide +kernel
theorem c137t_closed : every (GhostNGram.checkLocal c137M c137S 2) c137t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61) c137tl c137tr (by decide +kernel) c137tl_closed c137tr_closed
noncomputable def c137 : VerifiedNonhalting4 := ⟨c137M,
  GhostNGram.check_neverHalts c137M c137S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c137t_closed)⟩
noncomputable def c138M : Machine 4 := unpackMachine4 1126049287
noncomputable def c138tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x13300c0c3c300c00000c003c030c0
noncomputable def c138tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf04cc10f040c10c073013c070c1
noncomputable def c138tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12289) c138tll c138tlr
noncomputable def c138trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3c833203cb33d00f703d0cf4032
noncomputable def c138trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3cf033cccc0fec0f833eccfb0fe
noncomputable def c138tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c138trl c138trr
noncomputable def c138t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c138tl c138tr
noncomputable def c138S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c138t⟩
theorem c138tll_closed : every (GhostNGram.checkLocal c138M c138S 1) c138tll.values = true := by
  decide +kernel
theorem c138tlr_closed : every (GhostNGram.checkLocal c138M c138S 1) c138tlr.values = true := by
  decide +kernel
theorem c138tl_closed : every (GhostNGram.checkLocal c138M c138S 1) c138tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12289) c138tll c138tlr (by decide +kernel) c138tll_closed c138tlr_closed
theorem c138trl_closed : every (GhostNGram.checkLocal c138M c138S 1) c138trl.values = true := by
  decide +kernel
theorem c138trr_closed : every (GhostNGram.checkLocal c138M c138S 1) c138trr.values = true := by
  decide +kernel
theorem c138tr_closed : every (GhostNGram.checkLocal c138M c138S 1) c138tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c138trl c138trr (by decide +kernel) c138trl_closed c138trr_closed
theorem c138t_closed : every (GhostNGram.checkLocal c138M c138S 1) c138t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c138tl c138tr (by decide +kernel) c138tl_closed c138tr_closed
noncomputable def c138 : VerifiedNonhalting4 := ⟨c138M,
  GhostNGram.check_neverHalts c138M c138S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c138t_closed)⟩
noncomputable def c139M : Machine 4 := unpackMachine4 15398049387
noncomputable def c139tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x13300c0c3c300c00000c003c030c0
noncomputable def c139tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33c1c304cc10f04f013004301cc040c1
noncomputable def c139tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12289) c139tll c139tlr
noncomputable def c139trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf2c0c8332cccb33d00f703d0cf4032
noncomputable def c139trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0ff0fe00ff33e00fb03e0cf80fe
noncomputable def c139tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c139trl c139trr
noncomputable def c139t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c139tl c139tr
noncomputable def c139S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c139t⟩
theorem c139tll_closed : every (GhostNGram.checkLocal c139M c139S 1) c139tll.values = true := by
  decide +kernel
theorem c139tlr_closed : every (GhostNGram.checkLocal c139M c139S 1) c139tlr.values = true := by
  decide +kernel
theorem c139tl_closed : every (GhostNGram.checkLocal c139M c139S 1) c139tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12289) c139tll c139tlr (by decide +kernel) c139tll_closed c139tlr_closed
theorem c139trl_closed : every (GhostNGram.checkLocal c139M c139S 1) c139trl.values = true := by
  decide +kernel
theorem c139trr_closed : every (GhostNGram.checkLocal c139M c139S 1) c139trr.values = true := by
  decide +kernel
theorem c139tr_closed : every (GhostNGram.checkLocal c139M c139S 1) c139tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c139trl c139trr (by decide +kernel) c139trl_closed c139trr_closed
theorem c139t_closed : every (GhostNGram.checkLocal c139M c139S 1) c139t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c139tl c139tr (by decide +kernel) c139tl_closed c139tr_closed
noncomputable def c139 : VerifiedNonhalting4 := ⟨c139M,
  GhostNGram.check_neverHalts c139M c139S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c139t_closed)⟩
noncomputable def c140M : Machine 4 := unpackMachine4 166049487
noncomputable def c140tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x4303ccc0f300c000000300000303c0c0
noncomputable def c140tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf030400c1c0307c301f00040301c0c04f301
noncomputable def c140tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196609) c140tll c140tlr
noncomputable def c140tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3c00f00fef03fb003ef03c8003e003f800f2000cb0032000f703c1f0f04f3c1c00f700f2
noncomputable def c140t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 961) c140tl c140tr
noncomputable def c140S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 6 3 2 0x3f30fcc00), c140t⟩
theorem c140tll_closed : every (GhostNGram.checkLocal c140M c140S 2) c140tll.values = true := by
  decide +kernel
theorem c140tlr_closed : every (GhostNGram.checkLocal c140M c140S 2) c140tlr.values = true := by
  decide +kernel
theorem c140tl_closed : every (GhostNGram.checkLocal c140M c140S 2) c140tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196609) c140tll c140tlr (by decide +kernel) c140tll_closed c140tlr_closed
theorem c140tr_closed : every (GhostNGram.checkLocal c140M c140S 2) c140tr.values = true := by
  decide +kernel
theorem c140t_closed : every (GhostNGram.checkLocal c140M c140S 2) c140t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 961) c140tl c140tr (by decide +kernel) c140tl_closed c140tr_closed
noncomputable def c140 : VerifiedNonhalting4 := ⟨c140M,
  GhostNGram.check_neverHalts c140M c140S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c140t_closed)⟩
noncomputable def c141M : Machine 4 := unpackMachine4 294049487
noncomputable def c141tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xf0400c1c0307c30100c0703013cc0400010c0f3303cc030000000c00000c0f03030001
noncomputable def c141tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3c00f0003f000fc0fe003fb00fe0000fc0f2003cb00f2c00f7c3c13cf04003d000c8003e
noncomputable def c141t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197569) c141tl c141tr
noncomputable def c141S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 6 3 2 0x3f30fcc00), c141t⟩
theorem c141tl_closed : every (GhostNGram.checkLocal c141M c141S 2) c141tl.values = true := by
  decide +kernel
theorem c141tr_closed : every (GhostNGram.checkLocal c141M c141S 2) c141tr.values = true := by
  decide +kernel
theorem c141t_closed : every (GhostNGram.checkLocal c141M c141S 2) c141t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197569) c141tl c141tr (by decide +kernel) c141tl_closed c141tr_closed
noncomputable def c141 : VerifiedNonhalting4 := ⟨c141M,
  GhostNGram.check_neverHalts c141M c141S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c141t_closed)⟩
noncomputable def c142M : Machine 4 := unpackMachine4 422049487
noncomputable def c142t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fbc0303c803d00c803e03040010c040c00000c0030f03c1
noncomputable def c142S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c142t⟩
theorem c142t_closed : every (GhostNGram.checkLocal c142M c142S 1) c142t.values = true := by
  decide +kernel
noncomputable def c142 : VerifiedNonhalting4 := ⟨c142M,
  GhostNGram.check_neverHalts c142M c142S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c142t_closed)⟩
noncomputable def c143M : Machine 4 := unpackMachine4 934049487
noncomputable def c143t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fbc3303c803d00c803e03040010c040c00000c0030f03c1
noncomputable def c143S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c143t⟩
theorem c143t_closed : every (GhostNGram.checkLocal c143M c143S 1) c143t.values = true := by
  decide +kernel
noncomputable def c143 : VerifiedNonhalting4 := ⟨c143M,
  GhostNGram.check_neverHalts c143M c143S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c143t_closed)⟩
noncomputable def c144M : Machine 4 := unpackMachine4 1190049487
noncomputable def c144tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3040010c04c3c0000c000303c3c
noncomputable def c144tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cccfef3f803e00f403203c80fe
noncomputable def c144t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c144tl c144tr
noncomputable def c144S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c144t⟩
theorem c144tl_closed : every (GhostNGram.checkLocal c144M c144S 1) c144tl.values = true := by
  decide +kernel
theorem c144tr_closed : every (GhostNGram.checkLocal c144M c144S 1) c144tr.values = true := by
  decide +kernel
theorem c144t_closed : every (GhostNGram.checkLocal c144M c144S 1) c144t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c144tl c144tr (by decide +kernel) c144tl_closed c144tr_closed
noncomputable def c144 : VerifiedNonhalting4 := ⟨c144M,
  GhostNGram.check_neverHalts c144M c144S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c144t_closed)⟩
noncomputable def c145M : Machine 4 := unpackMachine4 102065287
noncomputable def c145tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc0f04c3c13030400c1c030403c1c0007300c0000430000000300000c030c001
noncomputable def c145tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x303f8c003003f8003ec00fb00fec03cb0032003cb003dccf04003d000c8c0f2
noncomputable def c145t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13249) c145tl c145tr
noncomputable def c145S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 5 3 2 0x330ccc00), c145t⟩
theorem c145tl_closed : every (GhostNGram.checkLocal c145M c145S 2) c145tl.values = true := by
  decide +kernel
theorem c145tr_closed : every (GhostNGram.checkLocal c145M c145S 2) c145tr.values = true := by
  decide +kernel
theorem c145t_closed : every (GhostNGram.checkLocal c145M c145S 2) c145t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13249) c145tl c145tr (by decide +kernel) c145tl_closed c145tr_closed
noncomputable def c145 : VerifiedNonhalting4 := ⟨c145M,
  GhostNGram.check_neverHalts c145M c145S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c145t_closed)⟩
noncomputable def c146M : Machine 4 := unpackMachine4 166065287
noncomputable def c146tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x30f0433c1c030403c1c0f040001c0004300c000003000cc03000c1
noncomputable def c146tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc0fe3000c003e003fb00fe003cb00f2000f7003d000c8c0f2
noncomputable def c146t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209857) c146tl c146tr
noncomputable def c146S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 5 3 2 0x330ccc00), c146t⟩
theorem c146tl_closed : every (GhostNGram.checkLocal c146M c146S 2) c146tl.values = true := by
  decide +kernel
theorem c146tr_closed : every (GhostNGram.checkLocal c146M c146S 2) c146tr.values = true := by
  decide +kernel
theorem c146t_closed : every (GhostNGram.checkLocal c146M c146S 2) c146t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209857) c146tl c146tr (by decide +kernel) c146tl_closed c146tr_closed
noncomputable def c146 : VerifiedNonhalting4 := ⟨c146M,
  GhostNGram.check_neverHalts c146M c146S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c146t_closed)⟩
noncomputable def c147M : Machine 4 := unpackMachine4 230065287
noncomputable def c147tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc3c10cf0403c1c0304c0c1c0f040001c0004300c000003000cc03000c1
noncomputable def c147tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc0fe3000c00fe000fb003ec03f800f2c03c80032000f7003dc00c8c0f2
noncomputable def c147t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209857) c147tl c147tr
noncomputable def c147S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 5 3 2 0x330ccc00), c147t⟩
theorem c147tl_closed : every (GhostNGram.checkLocal c147M c147S 2) c147tl.values = true := by
  decide +kernel
theorem c147tr_closed : every (GhostNGram.checkLocal c147M c147S 2) c147tr.values = true := by
  decide +kernel
theorem c147t_closed : every (GhostNGram.checkLocal c147M c147S 2) c147t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209857) c147tl c147tr (by decide +kernel) c147tl_closed c147tr_closed
noncomputable def c147 : VerifiedNonhalting4 := ⟨c147M,
  GhostNGram.check_neverHalts c147M c147S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c147t_closed)⟩
noncomputable def c148M : Machine 4 := unpackMachine4 294065287
noncomputable def c148tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33c1ccf0703c1c030403c130f040001c0004300c000003000cc03000c1
noncomputable def c148tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc000cc003c03f8c0fe0000cc0f2000f800f2c00f40032c03c800fe
noncomputable def c148t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61) c148tl c148tr
noncomputable def c148S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 5 3 2 0x330ccc00), c148t⟩
theorem c148tl_closed : every (GhostNGram.checkLocal c148M c148S 2) c148tl.values = true := by
  decide +kernel
theorem c148tr_closed : every (GhostNGram.checkLocal c148M c148S 2) c148tr.values = true := by
  decide +kernel
theorem c148t_closed : every (GhostNGram.checkLocal c148M c148S 2) c148t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61) c148tl c148tr (by decide +kernel) c148tl_closed c148tr_closed
noncomputable def c148 : VerifiedNonhalting4 := ⟨c148M,
  GhostNGram.check_neverHalts c148M c148S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c148t_closed)⟩
noncomputable def c149M : Machine 4 := unpackMachine4 422065287
noncomputable def c149t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fb00300c80f200f80c10f04c0c0000c00000403d
noncomputable def c149S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c149t⟩
theorem c149t_closed : every (GhostNGram.checkLocal c149M c149S 1) c149t.values = true := by
  decide +kernel
noncomputable def c149 : VerifiedNonhalting4 := ⟨c149M,
  GhostNGram.check_neverHalts c149M c149S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c149t_closed)⟩
noncomputable def c150M : Machine 4 := unpackMachine4 934065287
noncomputable def c150t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3f033cc0ccf033003f800f2000f8c033000f400c100f04300c000003000000040032
noncomputable def c150S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 6 3 2 0xfcfcc3300), c150t⟩
theorem c150t_closed : every (GhostNGram.checkLocal c150M c150S 2) c150t.values = true := by
  decide +kernel
noncomputable def c150 : VerifiedNonhalting4 := ⟨c150M,
  GhostNGram.check_neverHalts c150M c150S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c150t_closed)⟩
noncomputable def c151M : Machine 4 := unpackMachine4 1062065287
noncomputable def c151tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf04003d0fc300001003043fc00c03030c00000030000cf00330c
noncomputable def c151tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x30fcccff3300ccc0f3333cc003e003f800f203cf40032033c80cfe
noncomputable def c151t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 829) c151tl c151tr
noncomputable def c151S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 2 3 2 0xc0), c151t⟩
theorem c151tl_closed : every (GhostNGram.checkLocal c151M c151S 2) c151tl.values = true := by
  decide +kernel
theorem c151tr_closed : every (GhostNGram.checkLocal c151M c151S 2) c151tr.values = true := by
  decide +kernel
theorem c151t_closed : every (GhostNGram.checkLocal c151M c151S 2) c151t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 829) c151tl c151tr (by decide +kernel) c151tl_closed c151tr_closed
noncomputable def c151 : VerifiedNonhalting4 := ⟨c151M,
  GhostNGram.check_neverHalts c151M c151S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c151t_closed)⟩
noncomputable def c152M : Machine 4 := unpackMachine4 166065487
noncomputable def c152tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x303c1f0f07c0c10030700c100f040001c0004303c000003000cc0f3c001
noncomputable def c152tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3c0fe3c00c00fe000fb003ec03f800f2c03c80032000f7003dc00cbc0f2
noncomputable def c152t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62401) c152tl c152tr
noncomputable def c152S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 6 3 2 0x3f30fcc00), c152t⟩
theorem c152tl_closed : every (GhostNGram.checkLocal c152M c152S 2) c152tl.values = true := by
  decide +kernel
theorem c152tr_closed : every (GhostNGram.checkLocal c152M c152S 2) c152tr.values = true := by
  decide +kernel
theorem c152t_closed : every (GhostNGram.checkLocal c152M c152S 2) c152t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62401) c152tl c152tr (by decide +kernel) c152tl_closed c152tr_closed
noncomputable def c152 : VerifiedNonhalting4 := ⟨c152M,
  GhostNGram.check_neverHalts c152M c152S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c152t_closed)⟩
noncomputable def c153M : Machine 4 := unpackMachine4 294065487
noncomputable def c153tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf3c1000f703c1c030403c1f0f040001c0004303c000003000cc0f000c1
noncomputable def c153tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf000cf003f03f80003c000c003e003fb00f2000c800f2f03cb00fe
noncomputable def c153t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196669) c153tl c153tr
noncomputable def c153S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 6 3 2 0x3f30fcc00), c153t⟩
theorem c153tl_closed : every (GhostNGram.checkLocal c153M c153S 2) c153tl.values = true := by
  decide +kernel
theorem c153tr_closed : every (GhostNGram.checkLocal c153M c153S 2) c153tr.values = true := by
  decide +kernel
theorem c153t_closed : every (GhostNGram.checkLocal c153M c153S 2) c153t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196669) c153tl c153tr (by decide +kernel) c153tl_closed c153tr_closed
noncomputable def c153 : VerifiedNonhalting4 := ⟨c153M,
  GhostNGram.check_neverHalts c153M c153S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c153t_closed)⟩
noncomputable def c154M : Machine 4 := unpackMachine4 422065487
noncomputable def c154t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fbc0300c80f200f80c10f04c3c0000c00000403d
noncomputable def c154S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c154t⟩
theorem c154t_closed : every (GhostNGram.checkLocal c154M c154S 1) c154t.values = true := by
  decide +kernel
noncomputable def c154 : VerifiedNonhalting4 := ⟨c154M,
  GhostNGram.check_neverHalts c154M c154S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c154t_closed)⟩
noncomputable def c155M : Machine 4 := unpackMachine4 486065487
noncomputable def c155t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfef00c0f230f403200f80c10f04c3c0000c00000403d
noncomputable def c155S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c155t⟩
theorem c155t_closed : every (GhostNGram.checkLocal c155M c155S 1) c155t.values = true := by
  decide +kernel
noncomputable def c155 : VerifiedNonhalting4 := ⟨c155M,
  GhostNGram.check_neverHalts c155M c155S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c155t_closed)⟩
noncomputable def c156M : Machine 4 := unpackMachine4 550065487
noncomputable def c156t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c0330f80fe03c8c3d00c803e0f040010307c000000c0030f003d
noncomputable def c156S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c156t⟩
theorem c156t_closed : every (GhostNGram.checkLocal c156M c156S 1) c156t.values = true := by
  decide +kernel
noncomputable def c156 : VerifiedNonhalting4 := ⟨c156M,
  GhostNGram.check_neverHalts c156M c156S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c156t_closed)⟩
noncomputable def c157M : Machine 4 := unpackMachine4 742065487
noncomputable def c157tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3d00040c10f04c3c0000c00f003c3c
noncomputable def c157tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cccfef3f803ef0f403203c80fe
noncomputable def c157t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c157tl c157tr
noncomputable def c157S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c157t⟩
theorem c157tl_closed : every (GhostNGram.checkLocal c157M c157S 1) c157tl.values = true := by
  decide +kernel
theorem c157tr_closed : every (GhostNGram.checkLocal c157M c157S 1) c157tr.values = true := by
  decide +kernel
theorem c157t_closed : every (GhostNGram.checkLocal c157M c157S 1) c157t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c157tl c157tr (by decide +kernel) c157tl_closed c157tr_closed
noncomputable def c157 : VerifiedNonhalting4 := ⟨c157M,
  GhostNGram.check_neverHalts c157M c157S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c157t_closed)⟩
noncomputable def c158M : Machine 4 := unpackMachine4 934065487
noncomputable def c158t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fbc3300c80f200f80c10f04c3c0000c00000403d
noncomputable def c158S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c158t⟩
theorem c158t_closed : every (GhostNGram.checkLocal c158M c158S 1) c158t.values = true := by
  decide +kernel
noncomputable def c158 : VerifiedNonhalting4 := ⟨c158M,
  GhostNGram.check_neverHalts c158M c158S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c158t_closed)⟩
noncomputable def c159M : Machine 4 := unpackMachine4 1190065487
noncomputable def c159t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c3333fbcfe00f803203c80fe0f040010304c3c0000c00f0f003d
noncomputable def c159S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c159t⟩
theorem c159t_closed : every (GhostNGram.checkLocal c159M c159S 1) c159t.values = true := by
  decide +kernel
noncomputable def c159 : VerifiedNonhalting4 := ⟨c159M,
  GhostNGram.check_neverHalts c159M c159S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c159t_closed)⟩
noncomputable def c160M : Machine 4 := unpackMachine4 102073447
noncomputable def c160tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30c1c004c01030703c0000c0000f0001
noncomputable def c160tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcc3c0f80c3c30f03200f703d00c803e
noncomputable def c160t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3265) c160tl c160tr
noncomputable def c160S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c160t⟩
theorem c160tl_closed : every (GhostNGram.checkLocal c160M c160S 1) c160tl.values = true := by
  decide +kernel
theorem c160tr_closed : every (GhostNGram.checkLocal c160M c160S 1) c160tr.values = true := by
  decide +kernel
theorem c160t_closed : every (GhostNGram.checkLocal c160M c160S 1) c160t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3265) c160tl c160tr (by decide +kernel) c160tl_closed c160tr_closed
noncomputable def c160 : VerifiedNonhalting4 := ⟨c160M,
  GhostNGram.check_neverHalts c160M c160S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c160t_closed)⟩
noncomputable def c161M : Machine 4 := unpackMachine4 102073487
noncomputable def c161tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc30700130040c100f303c00030003000001
noncomputable def c161tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x330cc03030f0c3c0c803e00f703d00cb03e
noncomputable def c161t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3265) c161tl c161tr
noncomputable def c161S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c161t⟩
theorem c161tl_closed : every (GhostNGram.checkLocal c161M c161S 1) c161tl.values = true := by
  decide +kernel
theorem c161tr_closed : every (GhostNGram.checkLocal c161M c161S 1) c161tr.values = true := by
  decide +kernel
theorem c161t_closed : every (GhostNGram.checkLocal c161M c161S 1) c161t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3265) c161tl c161tr (by decide +kernel) c161tl_closed c161tr_closed
noncomputable def c161 : VerifiedNonhalting4 := ⟨c161M,
  GhostNGram.check_neverHalts c161M c161S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c161t_closed)⟩
noncomputable def c162M : Machine 4 := unpackMachine4 16934073207
noncomputable def c162t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3fc3c300fcc3e30c803e030c0fd00f4c3d00040003003c000304032
noncomputable def c162S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c162t⟩
theorem c162t_closed : every (GhostNGram.checkLocal c162M c162S 1) c162t.values = true := by
  decide +kernel
noncomputable def c162 : VerifiedNonhalting4 := ⟨c162M,
  GhostNGram.check_neverHalts c162M c162S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c162t_closed)⟩
noncomputable def c163M : Machine 4 := unpackMachine4 422073207
noncomputable def c163t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcf80c30cc833d00c803e0304cc000043000000c003c0003d
noncomputable def c163S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c163t⟩
theorem c163t_closed : every (GhostNGram.checkLocal c163M c163S 1) c163t.values = true := by
  decide +kernel
noncomputable def c163 : VerifiedNonhalting4 := ⟨c163M,
  GhostNGram.check_neverHalts c163M c163S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c163t_closed)⟩
noncomputable def c164M : Machine 4 := unpackMachine4 486073227
noncomputable def c164tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x4cc03030f0ccc00f00000300030030c0
noncomputable def c164tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33c1c304cc10f04f013004301cc040c1
noncomputable def c164tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12289) c164tll c164tlr
noncomputable def c164trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf2c0c8332cccb33d00f703d0cf4032
noncomputable def c164trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcc3c3f80c3c30f33e00fb03e0cf80fe
noncomputable def c164tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c164trl c164trr
noncomputable def c164t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c164tl c164tr
noncomputable def c164S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c164t⟩
theorem c164tll_closed : every (GhostNGram.checkLocal c164M c164S 1) c164tll.values = true := by
  decide +kernel
theorem c164tlr_closed : every (GhostNGram.checkLocal c164M c164S 1) c164tlr.values = true := by
  decide +kernel
theorem c164tl_closed : every (GhostNGram.checkLocal c164M c164S 1) c164tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12289) c164tll c164tlr (by decide +kernel) c164tll_closed c164tlr_closed
theorem c164trl_closed : every (GhostNGram.checkLocal c164M c164S 1) c164trl.values = true := by
  decide +kernel
theorem c164trr_closed : every (GhostNGram.checkLocal c164M c164S 1) c164trr.values = true := by
  decide +kernel
theorem c164tr_closed : every (GhostNGram.checkLocal c164M c164S 1) c164tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c164trl c164trr (by decide +kernel) c164trl_closed c164trr_closed
theorem c164t_closed : every (GhostNGram.checkLocal c164M c164S 1) c164t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c164tl c164tr (by decide +kernel) c164tl_closed c164tr_closed
noncomputable def c164 : VerifiedNonhalting4 := ⟨c164M,
  GhostNGram.check_neverHalts c164M c164S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c164t_closed)⟩
noncomputable def c165M : Machine 4 := unpackMachine4 486073247
noncomputable def c165tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33c1c3043c13c04301cc040c10004c0c3c30f000000c003303001
noncomputable def c165tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcc3030f0c303f803e0cfb0fe03c80320cc833d00f703dccf70f2
noncomputable def c165t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c165tl c165tr
noncomputable def c165S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c165t⟩
theorem c165tl_closed : every (GhostNGram.checkLocal c165M c165S 1) c165tl.values = true := by
  decide +kernel
theorem c165tr_closed : every (GhostNGram.checkLocal c165M c165S 1) c165tr.values = true := by
  decide +kernel
theorem c165t_closed : every (GhostNGram.checkLocal c165M c165S 1) c165t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c165tl c165tr (by decide +kernel) c165tl_closed c165tr_closed
noncomputable def c165 : VerifiedNonhalting4 := ⟨c165M,
  GhostNGram.check_neverHalts c165M c165S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c165t_closed)⟩
noncomputable def c166M : Machine 4 := unpackMachine4 486073267
noncomputable def c166tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3013c30001c004cc00000c003c00c0c
noncomputable def c166tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf73c13f04cc13c040c1c3043c1
noncomputable def c166tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13057) c166tll c166tlr
noncomputable def c166trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3cb33203cb0320cf733d00c8332
noncomputable def c166trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x330c0c3c30c0fec0f833eccfb0fe
noncomputable def c166tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c166trl c166trr
noncomputable def c166t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12349) c166tl c166tr
noncomputable def c166S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c166t⟩
theorem c166tll_closed : every (GhostNGram.checkLocal c166M c166S 1) c166tll.values = true := by
  decide +kernel
theorem c166tlr_closed : every (GhostNGram.checkLocal c166M c166S 1) c166tlr.values = true := by
  decide +kernel
theorem c166tl_closed : every (GhostNGram.checkLocal c166M c166S 1) c166tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13057) c166tll c166tlr (by decide +kernel) c166tll_closed c166tlr_closed
theorem c166trl_closed : every (GhostNGram.checkLocal c166M c166S 1) c166trl.values = true := by
  decide +kernel
theorem c166trr_closed : every (GhostNGram.checkLocal c166M c166S 1) c166trr.values = true := by
  decide +kernel
theorem c166tr_closed : every (GhostNGram.checkLocal c166M c166S 1) c166tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c166trl c166trr (by decide +kernel) c166trl_closed c166trr_closed
theorem c166t_closed : every (GhostNGram.checkLocal c166M c166S 1) c166t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12349) c166tl c166tr (by decide +kernel) c166tl_closed c166tr_closed
noncomputable def c166 : VerifiedNonhalting4 := ⟨c166M,
  GhostNGram.check_neverHalts c166M c166S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c166t_closed)⟩
noncomputable def c167M : Machine 4 := unpackMachine4 486073287
noncomputable def c167tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc013c30001c004cc00000c003c00c0c
noncomputable def c167tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3d0f073c13f070c1cc04f010304cc1
noncomputable def c167tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 769) c167tll c167tlr
noncomputable def c167trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3eccc80f2c3cb0320cf733d00c8332
noncomputable def c167trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcc3cc0c0c3c30f0fe0cfb33e03fb003
noncomputable def c167tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12350) c167trl c167trr
noncomputable def c167t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12349) c167tl c167tr
noncomputable def c167S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c167t⟩
theorem c167tll_closed : every (GhostNGram.checkLocal c167M c167S 1) c167tll.values = true := by
  decide +kernel
theorem c167tlr_closed : every (GhostNGram.checkLocal c167M c167S 1) c167tlr.values = true := by
  decide +kernel
theorem c167tl_closed : every (GhostNGram.checkLocal c167M c167S 1) c167tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 769) c167tll c167tlr (by decide +kernel) c167tll_closed c167tlr_closed
theorem c167trl_closed : every (GhostNGram.checkLocal c167M c167S 1) c167trl.values = true := by
  decide +kernel
theorem c167trr_closed : every (GhostNGram.checkLocal c167M c167S 1) c167trr.values = true := by
  decide +kernel
theorem c167tr_closed : every (GhostNGram.checkLocal c167M c167S 1) c167tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12350) c167trl c167trr (by decide +kernel) c167trl_closed c167trr_closed
theorem c167t_closed : every (GhostNGram.checkLocal c167M c167S 1) c167t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12349) c167tl c167tr (by decide +kernel) c167tl_closed c167tr_closed
noncomputable def c167 : VerifiedNonhalting4 := ⟨c167M,
  GhostNGram.check_neverHalts c167M c167S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c167t_closed)⟩
noncomputable def c168M : Machine 4 := unpackMachine4 550073207
noncomputable def c168t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33e030c3320cf403200f80010304f000000c00330003d
noncomputable def c168S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c168t⟩
theorem c168t_closed : every (GhostNGram.checkLocal c168M c168S 1) c168t.values = true := by
  decide +kernel
noncomputable def c168 : VerifiedNonhalting4 := ⟨c168M,
  GhostNGram.check_neverHalts c168M c168S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c168t_closed)⟩
noncomputable def c169M : Machine 4 := unpackMachine4 742073227
noncomputable def c169tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc1c3070013007c013033c0c00030003000001
noncomputable def c169tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf3f3cf03e03cf0f300cb032f30403dc0f403e
noncomputable def c169t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3265) c169tl c169tr
noncomputable def c169S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c169t⟩
theorem c169tl_closed : every (GhostNGram.checkLocal c169M c169S 1) c169tl.values = true := by
  decide +kernel
theorem c169tr_closed : every (GhostNGram.checkLocal c169M c169S 1) c169tr.values = true := by
  decide +kernel
theorem c169t_closed : every (GhostNGram.checkLocal c169M c169S 1) c169t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3265) c169tl c169tr (by decide +kernel) c169tl_closed c169tr_closed
noncomputable def c169 : VerifiedNonhalting4 := ⟨c169M,
  GhostNGram.check_neverHalts c169M c169S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c169t_closed)⟩
noncomputable def c170M : Machine 4 := unpackMachine4 742073247
noncomputable def c170t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3cf0f333cc03ec0f403203cf0c1c0040c1f0300003000c0c000403d
noncomputable def c170S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c170t⟩
theorem c170t_closed : every (GhostNGram.checkLocal c170M c170S 1) c170t.values = true := by
  decide +kernel
noncomputable def c170 : VerifiedNonhalting4 := ⟨c170M,
  GhostNGram.check_neverHalts c170M c170S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c170t_closed)⟩
noncomputable def c171M : Machine 4 := unpackMachine4 742073267
noncomputable def c171tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3040c1c304cc1f0300010000c003033001
noncomputable def c171tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf303cf0f333cc03ec0f4032c0cb03e
noncomputable def c171t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c171tl c171tr
noncomputable def c171S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c171t⟩
theorem c171tl_closed : every (GhostNGram.checkLocal c171M c171S 1) c171tl.values = true := by
  decide +kernel
theorem c171tr_closed : every (GhostNGram.checkLocal c171M c171S 1) c171tr.values = true := by
  decide +kernel
theorem c171t_closed : every (GhostNGram.checkLocal c171M c171S 1) c171t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c171tl c171tr (by decide +kernel) c171tl_closed c171tr_closed
noncomputable def c171 : VerifiedNonhalting4 := ⟨c171M,
  GhostNGram.check_neverHalts c171M c171S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c171t_closed)⟩
noncomputable def c172M : Machine 4 := unpackMachine4 742073287
noncomputable def c172tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3070010307c0c0000c003030001
noncomputable def c172tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3cf0f333cf033c0f403200f80f3
noncomputable def c172t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c172tl c172tr
noncomputable def c172S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c172t⟩
theorem c172tl_closed : every (GhostNGram.checkLocal c172M c172S 1) c172tl.values = true := by
  decide +kernel
theorem c172tr_closed : every (GhostNGram.checkLocal c172M c172S 1) c172tr.values = true := by
  decide +kernel
theorem c172t_closed : every (GhostNGram.checkLocal c172M c172S 1) c172t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c172tl c172tr (by decide +kernel) c172tl_closed c172tr_closed
noncomputable def c172 : VerifiedNonhalting4 := ⟨c172M,
  GhostNGram.check_neverHalts c172M c172S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c172t_closed)⟩
noncomputable def c173M : Machine 4 := unpackMachine4 742073447
noncomputable def c173tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3307c0103070c1f0f00010000c0030f3001
noncomputable def c173tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3cc0f3c3cccf3c0c803e00f703d00cb03e
noncomputable def c173t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15553) c173tl c173tr
noncomputable def c173S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c173t⟩
theorem c173tl_closed : every (GhostNGram.checkLocal c173M c173S 1) c173tl.values = true := by
  decide +kernel
theorem c173tr_closed : every (GhostNGram.checkLocal c173M c173S 1) c173tr.values = true := by
  decide +kernel
theorem c173t_closed : every (GhostNGram.checkLocal c173M c173S 1) c173t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15553) c173tl c173tr (by decide +kernel) c173tl_closed c173tr_closed
noncomputable def c173 : VerifiedNonhalting4 := ⟨c173M,
  GhostNGram.check_neverHalts c173M c173S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c173t_closed)⟩
noncomputable def c174M : Machine 4 := unpackMachine4 8486073207
noncomputable def c174tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf40010304f000000c000c00cc0
noncomputable def c174tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c33e03cc3320cf4f3d00c803e
noncomputable def c174t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c174tl c174tr
noncomputable def c174S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c174t⟩
theorem c174tl_closed : every (GhostNGram.checkLocal c174M c174S 1) c174tl.values = true := by
  decide +kernel
theorem c174tr_closed : every (GhostNGram.checkLocal c174M c174S 1) c174tr.values = true := by
  decide +kernel
theorem c174t_closed : every (GhostNGram.checkLocal c174M c174S 1) c174t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c174tl c174tr (by decide +kernel) c174tl_closed c174tr_closed
noncomputable def c174 : VerifiedNonhalting4 := ⟨c174M,
  GhostNGram.check_neverHalts c174M c174S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c174t_closed)⟩
noncomputable def c175M : Machine 4 := unpackMachine4 11046073207
noncomputable def c175t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x33c33e03cc3323cf403200f8c3d030403d33000003000f00000433d
noncomputable def c175S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c175t⟩
theorem c175t_closed : every (GhostNGram.checkLocal c175M c175S 1) c175t.values = true := by
  decide +kernel
noncomputable def c175 : VerifiedNonhalting4 := ⟨c175M,
  GhostNGram.check_neverHalts c175M c175S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c175t_closed)⟩
noncomputable def c176M : Machine 4 := unpackMachine4 8550073207
noncomputable def c176tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc100f4cc0f3000010c00f000000c00f003f00
noncomputable def c176tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c33e3cf80f30cc803e0cf4f3d00c8c3e
noncomputable def c176t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c176tl c176tr
noncomputable def c176S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c176t⟩
theorem c176tl_closed : every (GhostNGram.checkLocal c176M c176S 1) c176tl.values = true := by
  decide +kernel
theorem c176tr_closed : every (GhostNGram.checkLocal c176M c176S 1) c176tr.values = true := by
  decide +kernel
theorem c176t_closed : every (GhostNGram.checkLocal c176M c176S 1) c176t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c176tl c176tr (by decide +kernel) c176tl_closed c176tr_closed
noncomputable def c176 : VerifiedNonhalting4 := ⟨c176M,
  GhostNGram.check_neverHalts c176M c176S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c176t_closed)⟩
noncomputable def c177M : Machine 4 := unpackMachine4 11110073207
noncomputable def c177tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf7cc000040c13c03f000000c00f000cc0
noncomputable def c177tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c33e3cf80f30cc803e0cf4f3d00c8c3e
noncomputable def c177t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c177tl c177tr
noncomputable def c177S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c177t⟩
theorem c177tl_closed : every (GhostNGram.checkLocal c177M c177S 1) c177tl.values = true := by
  decide +kernel
theorem c177tr_closed : every (GhostNGram.checkLocal c177M c177S 1) c177tr.values = true := by
  decide +kernel
theorem c177t_closed : every (GhostNGram.checkLocal c177M c177S 1) c177t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c177tl c177tr (by decide +kernel) c177tl_closed c177tr_closed
noncomputable def c177 : VerifiedNonhalting4 := ⟨c177M,
  GhostNGram.check_neverHalts c177M c177S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c177t_closed)⟩
noncomputable def c178M : Machine 4 := unpackMachine4 18790073207
noncomputable def c178tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcbc32f0f4cfdf3f40c100f7c000000c000004c3d
noncomputable def c178tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffccfff3fc3ff30ffc3f30fbc3303cc0ff
noncomputable def c178t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c178tl c178tr
noncomputable def c178S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c178t⟩
theorem c178tl_closed : every (GhostNGram.checkLocal c178M c178S 1) c178tl.values = true := by
  decide +kernel
theorem c178tr_closed : every (GhostNGram.checkLocal c178M c178S 1) c178tr.values = true := by
  decide +kernel
theorem c178t_closed : every (GhostNGram.checkLocal c178M c178S 1) c178t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c178tl c178tr (by decide +kernel) c178tl_closed c178tr_closed
noncomputable def c178 : VerifiedNonhalting4 := ⟨c178M,
  GhostNGram.check_neverHalts c178M c178S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c178t_closed)⟩
noncomputable def c179M : Machine 4 := unpackMachine4 2214073207
noncomputable def c179tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcc1f307c0103070c1000700100030003000c01
noncomputable def c179tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0ff03f0f333cfcf300fb03ec0f4032c0c80f3
noncomputable def c179t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c179tl c179tr
noncomputable def c179S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c179t⟩
theorem c179tl_closed : every (GhostNGram.checkLocal c179M c179S 1) c179tl.values = true := by
  decide +kernel
theorem c179tr_closed : every (GhostNGram.checkLocal c179M c179S 1) c179tr.values = true := by
  decide +kernel
theorem c179t_closed : every (GhostNGram.checkLocal c179M c179S 1) c179t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c179tl c179tr (by decide +kernel) c179tl_closed c179tr_closed
noncomputable def c179 : VerifiedNonhalting4 := ⟨c179M,
  GhostNGram.check_neverHalts c179M c179S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c179t_closed)⟩
noncomputable def c180M : Machine 4 := unpackMachine4 1062073227
noncomputable def c180tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3300ccf00cc00f00fc003033003c00c0000030000c030c0
noncomputable def c180tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc07301c004fcc0004c010f330cc3330f0c0c3330c03333cc
noncomputable def c180tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3084) c180tll c180tlr
noncomputable def c180trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xccb33200c833dccf703200f73c13f04cc103070c10f0703d
noncomputable def c180trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc3cccf3cffb0fe0ff80f3ccfb03e0cfb3f2c3c83f200f80fe
noncomputable def c180tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c180trl c180trr
noncomputable def c180t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3841) c180tl c180tr
noncomputable def c180S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c180t⟩
theorem c180tll_closed : every (GhostNGram.checkLocal c180M c180S 1) c180tll.values = true := by
  decide +kernel
theorem c180tlr_closed : every (GhostNGram.checkLocal c180M c180S 1) c180tlr.values = true := by
  decide +kernel
theorem c180tl_closed : every (GhostNGram.checkLocal c180M c180S 1) c180tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3084) c180tll c180tlr (by decide +kernel) c180tll_closed c180tlr_closed
theorem c180trl_closed : every (GhostNGram.checkLocal c180M c180S 1) c180trl.values = true := by
  decide +kernel
theorem c180trr_closed : every (GhostNGram.checkLocal c180M c180S 1) c180trr.values = true := by
  decide +kernel
theorem c180tr_closed : every (GhostNGram.checkLocal c180M c180S 1) c180tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c180trl c180trr (by decide +kernel) c180trl_closed c180trr_closed
theorem c180t_closed : every (GhostNGram.checkLocal c180M c180S 1) c180t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3841) c180tl c180tr (by decide +kernel) c180tl_closed c180tr_closed
noncomputable def c180 : VerifiedNonhalting4 := ⟨c180M,
  GhostNGram.check_neverHalts c180M c180S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c180t_closed)⟩
noncomputable def c181M : Machine 4 := unpackMachine4 1062073247
noncomputable def c181tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf333cc3030f0c33303c0cf00f000000c003300fc0
noncomputable def c181tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfc100f70c10f073c1cc04f0100070010c040c1
noncomputable def c181tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4044) c181tll c181tlr
noncomputable def c181trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfcb3f20cc80f2c3c83fdcff40fd0cf733dc3f4032
noncomputable def c181trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33f33fcf0f333cc3f30ffb3fe0cf80fec3f80f3
noncomputable def c181tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c181trl c181trr
noncomputable def c181t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12349) c181tl c181tr
noncomputable def c181S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c181t⟩
theorem c181tll_closed : every (GhostNGram.checkLocal c181M c181S 1) c181tll.values = true := by
  decide +kernel
theorem c181tlr_closed : every (GhostNGram.checkLocal c181M c181S 1) c181tlr.values = true := by
  decide +kernel
theorem c181tl_closed : every (GhostNGram.checkLocal c181M c181S 1) c181tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4044) c181tll c181tlr (by decide +kernel) c181tll_closed c181tlr_closed
theorem c181trl_closed : every (GhostNGram.checkLocal c181M c181S 1) c181trl.values = true := by
  decide +kernel
theorem c181trr_closed : every (GhostNGram.checkLocal c181M c181S 1) c181trr.values = true := by
  decide +kernel
theorem c181tr_closed : every (GhostNGram.checkLocal c181M c181S 1) c181tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c181trl c181trr (by decide +kernel) c181trl_closed c181trr_closed
theorem c181t_closed : every (GhostNGram.checkLocal c181M c181S 1) c181t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12349) c181tl c181tr (by decide +kernel) c181tl_closed c181tr_closed
noncomputable def c181 : VerifiedNonhalting4 := ⟨c181M,
  GhostNGram.check_neverHalts c181M c181S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c181t_closed)⟩
noncomputable def c182M : Machine 4 := unpackMachine4 1062073267
noncomputable def c182tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccc0f30fc03030f0c33003c00000c003c033c0
noncomputable def c182tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c1cf040c1c304cc10c073013f30001c004f01
noncomputable def c182tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13260) c182tll c182tlr
noncomputable def c182trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30f20fc8332ccc80f2ccf403200f703d0cf7032
noncomputable def c182trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30f333cc3fecff80f3ccf80fe00fb03e0cfb0fe
noncomputable def c182tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c182trl c182trr
noncomputable def c182t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c182tl c182tr
noncomputable def c182S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c182t⟩
theorem c182tll_closed : every (GhostNGram.checkLocal c182M c182S 1) c182tll.values = true := by
  decide +kernel
theorem c182tlr_closed : every (GhostNGram.checkLocal c182M c182S 1) c182tlr.values = true := by
  decide +kernel
theorem c182tl_closed : every (GhostNGram.checkLocal c182M c182S 1) c182tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13260) c182tll c182tlr (by decide +kernel) c182tll_closed c182tlr_closed
theorem c182trl_closed : every (GhostNGram.checkLocal c182M c182S 1) c182trl.values = true := by
  decide +kernel
theorem c182trr_closed : every (GhostNGram.checkLocal c182M c182S 1) c182trr.values = true := by
  decide +kernel
theorem c182tr_closed : every (GhostNGram.checkLocal c182M c182S 1) c182tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c182trl c182trr (by decide +kernel) c182trl_closed c182trr_closed
theorem c182t_closed : every (GhostNGram.checkLocal c182M c182S 1) c182t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c182tl c182tr (by decide +kernel) c182tl_closed c182tr_closed
noncomputable def c182 : VerifiedNonhalting4 := ⟨c182M,
  GhostNGram.check_neverHalts c182M c182S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c182t_closed)⟩
noncomputable def c183M : Machine 4 := unpackMachine4 1126073227
noncomputable def c183tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccc30300ccc33000c0003000300300c
noncomputable def c183tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c103070c13307001cf30fcc0004c01
noncomputable def c183tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 972) c183tll c183tlr
noncomputable def c183trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303e00cb03200f83fd3f0403dc0f73fd
noncomputable def c183trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff333cc3f3cfcc0f3c3f83fecffb0f3
noncomputable def c183tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c183trl c183trr
noncomputable def c183t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13249) c183tl c183tr
noncomputable def c183S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c183t⟩
theorem c183tll_closed : every (GhostNGram.checkLocal c183M c183S 1) c183tll.values = true := by
  decide +kernel
theorem c183tlr_closed : every (GhostNGram.checkLocal c183M c183S 1) c183tlr.values = true := by
  decide +kernel
theorem c183tl_closed : every (GhostNGram.checkLocal c183M c183S 1) c183tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 972) c183tll c183tlr (by decide +kernel) c183tll_closed c183tlr_closed
theorem c183trl_closed : every (GhostNGram.checkLocal c183M c183S 1) c183trl.values = true := by
  decide +kernel
theorem c183trr_closed : every (GhostNGram.checkLocal c183M c183S 1) c183trr.values = true := by
  decide +kernel
theorem c183tr_closed : every (GhostNGram.checkLocal c183M c183S 1) c183tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c183trl c183trr (by decide +kernel) c183trl_closed c183trr_closed
theorem c183t_closed : every (GhostNGram.checkLocal c183M c183S 1) c183t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13249) c183tl c183tr (by decide +kernel) c183tl_closed c183tr_closed
noncomputable def c183 : VerifiedNonhalting4 := ⟨c183M,
  GhostNGram.check_neverHalts c183M c183S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c183t_closed)⟩
noncomputable def c184M : Machine 4 := unpackMachine4 1126073247
noncomputable def c184tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf703dcf070c10f04fc1c004fcc0004c0c0000c0033300c1
noncomputable def c184tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcfccff333cc0f3c3cc3f30ff80fec3f80320ff73fd00fb3fe
noncomputable def c184t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c184tl c184tr
noncomputable def c184S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c184t⟩
theorem c184tl_closed : every (GhostNGram.checkLocal c184M c184S 1) c184tl.values = true := by
  decide +kernel
theorem c184tr_closed : every (GhostNGram.checkLocal c184M c184S 1) c184tr.values = true := by
  decide +kernel
theorem c184t_closed : every (GhostNGram.checkLocal c184M c184S 1) c184t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c184tl c184tr (by decide +kernel) c184tl_closed c184tr_closed
noncomputable def c184 : VerifiedNonhalting4 := ⟨c184M,
  GhostNGram.check_neverHalts c184M c184S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c184t_closed)⟩
noncomputable def c185M : Machine 4 := unpackMachine4 1126073267
noncomputable def c185tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x303d3f0403d0f070c133073c1c004fcc0004c0c0000c0033300c1
noncomputable def c185tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xff30fcf3f3c3cf3fe03cccf3c3fb03e03fb032cff403200f83fe
noncomputable def c185t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c185tl c185tr
noncomputable def c185S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c185t⟩
theorem c185tl_closed : every (GhostNGram.checkLocal c185M c185S 1) c185tl.values = true := by
  decide +kernel
theorem c185tr_closed : every (GhostNGram.checkLocal c185M c185S 1) c185tr.values = true := by
  decide +kernel
theorem c185t_closed : every (GhostNGram.checkLocal c185M c185S 1) c185t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c185tl c185tr (by decide +kernel) c185tl_closed c185tr_closed
noncomputable def c185 : VerifiedNonhalting4 := ⟨c185M,
  GhostNGram.check_neverHalts c185M c185S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c185t_closed)⟩
noncomputable def c186M : Machine 4 := unpackMachine4 1190073227
noncomputable def c186tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf300ccc330ccc003300c00030003000c0c
noncomputable def c186tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f04cc10f073c130040c13f30001c0070c1
noncomputable def c186tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13260) c186tll c186tlr
noncomputable def c186trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0fb3f23fc803e00cb032c0f43fdcff43f2
noncomputable def c186trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff333cc3f3cfcc0f3c3f83fecffb0f3
noncomputable def c186tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c186trl c186trr
noncomputable def c186t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c186tl c186tr
noncomputable def c186S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c186t⟩
theorem c186tll_closed : every (GhostNGram.checkLocal c186M c186S 1) c186tll.values = true := by
  decide +kernel
theorem c186tlr_closed : every (GhostNGram.checkLocal c186M c186S 1) c186tlr.values = true := by
  decide +kernel
theorem c186tl_closed : every (GhostNGram.checkLocal c186M c186S 1) c186tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13260) c186tll c186tlr (by decide +kernel) c186tll_closed c186tlr_closed
theorem c186trl_closed : every (GhostNGram.checkLocal c186M c186S 1) c186trl.values = true := by
  decide +kernel
theorem c186trr_closed : every (GhostNGram.checkLocal c186M c186S 1) c186trr.values = true := by
  decide +kernel
theorem c186tr_closed : every (GhostNGram.checkLocal c186M c186S 1) c186tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c186trl c186trr (by decide +kernel) c186trl_closed c186trr_closed
theorem c186t_closed : every (GhostNGram.checkLocal c186M c186S 1) c186t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c186tl c186tr (by decide +kernel) c186tl_closed c186tr_closed
noncomputable def c186 : VerifiedNonhalting4 := ⟨c186M,
  GhostNGram.check_neverHalts c186M c186S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c186t_closed)⟩
noncomputable def c187M : Machine 4 := unpackMachine4 1190073247
noncomputable def c187tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff703dc3f4fc10f073c100f40c1000700133300003000c0c3f330c1
noncomputable def c187tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xff30fcf3f3c3cf3fe03cccf3c3f803e03fb3f200c83f23fc83fe
noncomputable def c187t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c187tl c187tr
noncomputable def c187S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c187t⟩
theorem c187tl_closed : every (GhostNGram.checkLocal c187M c187S 1) c187tl.values = true := by
  decide +kernel
theorem c187tr_closed : every (GhostNGram.checkLocal c187M c187S 1) c187tr.values = true := by
  decide +kernel
theorem c187t_closed : every (GhostNGram.checkLocal c187M c187S 1) c187t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c187tl c187tr (by decide +kernel) c187tl_closed c187tr_closed
noncomputable def c187 : VerifiedNonhalting4 := ⟨c187M,
  GhostNGram.check_neverHalts c187M c187S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c187t_closed)⟩
noncomputable def c188M : Machine 4 := unpackMachine4 1190073267
noncomputable def c188tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x304001c004ccc0000c003030fcc
noncomputable def c188tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcff703d0ff4fc133043c1cf0403d
noncomputable def c188tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12481) c188tll c188tlr
noncomputable def c188tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3fcc3f3cfcf0f3cff80f333cf0fec0f80fe3fcb0320fcb3f200f83fe
noncomputable def c188t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c188tl c188tr
noncomputable def c188S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c188t⟩
theorem c188tll_closed : every (GhostNGram.checkLocal c188M c188S 1) c188tll.values = true := by
  decide +kernel
theorem c188tlr_closed : every (GhostNGram.checkLocal c188M c188S 1) c188tlr.values = true := by
  decide +kernel
theorem c188tl_closed : every (GhostNGram.checkLocal c188M c188S 1) c188tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12481) c188tll c188tlr (by decide +kernel) c188tll_closed c188tlr_closed
theorem c188tr_closed : every (GhostNGram.checkLocal c188M c188S 1) c188tr.values = true := by
  decide +kernel
theorem c188t_closed : every (GhostNGram.checkLocal c188M c188S 1) c188t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c188tl c188tr (by decide +kernel) c188tl_closed c188tr_closed
noncomputable def c188 : VerifiedNonhalting4 := ⟨c188M,
  GhostNGram.check_neverHalts c188M c188S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c188t_closed)⟩
noncomputable def c189M : Machine 4 := unpackMachine4 1068329287
noncomputable def c189tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf073c103073013c070c1c00700c00070c000000c00030301
noncomputable def c189tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30fe00ccc3ec3c803e03f8c32f0c8ccd03370cd00c80f2
noncomputable def c189t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c189tl c189tr
noncomputable def c189S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c189t⟩
theorem c189tl_closed : every (GhostNGram.checkLocal c189M c189S 1) c189tl.values = true := by
  decide +kernel
theorem c189tr_closed : every (GhostNGram.checkLocal c189M c189S 1) c189tr.values = true := by
  decide +kernel
theorem c189t_closed : every (GhostNGram.checkLocal c189M c189S 1) c189t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c189tl c189tr (by decide +kernel) c189tl_closed c189tr_closed
noncomputable def c189 : VerifiedNonhalting4 := ⟨c189M,
  GhostNGram.check_neverHalts c189M c189S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c189t_closed)⟩
noncomputable def c190M : Machine 4 := unpackMachine4 1196329287
noncomputable def c190tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfc103370c10f073c10007001000000cc0300c1
noncomputable def c190tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30fe00cc03e30f80fef0c80f2333403230cb0f2
noncomputable def c190t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c190tl c190tr
noncomputable def c190S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c190t⟩
theorem c190tl_closed : every (GhostNGram.checkLocal c190M c190S 1) c190tl.values = true := by
  decide +kernel
theorem c190tr_closed : every (GhostNGram.checkLocal c190M c190S 1) c190tr.values = true := by
  decide +kernel
theorem c190t_closed : every (GhostNGram.checkLocal c190M c190S 1) c190t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c190tl c190tr (by decide +kernel) c190tl_closed c190tr_closed
noncomputable def c190 : VerifiedNonhalting4 := ⟨c190M,
  GhostNGram.check_neverHalts c190M c190S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c190t_closed)⟩
noncomputable def c191M : Machine 4 := unpackMachine4 1068329387
noncomputable def c191tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc33330c033300c00000c0003030c
noncomputable def c191tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc83cd3f340cd0c040c10f04ccd
noncomputable def c191tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1) c191tll c191tlr
noncomputable def c191tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3cccc330ccc0fe0cf8f3e00cc03e33cbcf2fccbc320cc8f3203c8c3e
noncomputable def c191t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c191tl c191tr
noncomputable def c191S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c191t⟩
theorem c191tll_closed : every (GhostNGram.checkLocal c191M c191S 1) c191tll.values = true := by
  decide +kernel
theorem c191tlr_closed : every (GhostNGram.checkLocal c191M c191S 1) c191tlr.values = true := by
  decide +kernel
theorem c191tl_closed : every (GhostNGram.checkLocal c191M c191S 1) c191tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1) c191tll c191tlr (by decide +kernel) c191tll_closed c191tlr_closed
theorem c191tr_closed : every (GhostNGram.checkLocal c191M c191S 1) c191tr.values = true := by
  decide +kernel
theorem c191t_closed : every (GhostNGram.checkLocal c191M c191S 1) c191t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c191tl c191tr (by decide +kernel) c191tl_closed c191tr_closed
noncomputable def c191 : VerifiedNonhalting4 := ⟨c191M,
  GhostNGram.check_neverHalts c191M c191S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c191t_closed)⟩
noncomputable def c192M : Machine 4 := unpackMachine4 428329587
noncomputable def c192tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3400103040cd0cf00fc000030000f03fc
noncomputable def c192tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c300f833e030ccf230c83323cc8ff2
noncomputable def c192t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c192tl c192tr
noncomputable def c192S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c192t⟩
theorem c192tl_closed : every (GhostNGram.checkLocal c192M c192S 1) c192tl.values = true := by
  decide +kernel
theorem c192tr_closed : every (GhostNGram.checkLocal c192M c192S 1) c192tr.values = true := by
  decide +kernel
theorem c192t_closed : every (GhostNGram.checkLocal c192M c192S 1) c192t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c192tl c192tr (by decide +kernel) c192tl_closed c192tr_closed
noncomputable def c192 : VerifiedNonhalting4 := ⟨c192M,
  GhostNGram.check_neverHalts c192M c192S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c192t_closed)⟩
noncomputable def c193M : Machine 4 := unpackMachine4 15148353207
noncomputable def c193tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xdcf04fc1c304f0103043c10c04001c0040c00000c00c303301
noncomputable def c193tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x303f00cc03f03f803e30fb0fe03c8c32f0c8ccd03370cd00cb0f2
noncomputable def c193t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12301) c193tl c193tr
noncomputable def c193S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c193t⟩
theorem c193tl_closed : every (GhostNGram.checkLocal c193M c193S 1) c193tl.values = true := by
  decide +kernel
theorem c193tr_closed : every (GhostNGram.checkLocal c193M c193S 1) c193tr.values = true := by
  decide +kernel
theorem c193t_closed : every (GhostNGram.checkLocal c193M c193S 1) c193t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12301) c193tl c193tr (by decide +kernel) c193tl_closed c193tr_closed
noncomputable def c193 : VerifiedNonhalting4 := ⟨c193M,
  GhostNGram.check_neverHalts c193M c193S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c193t_closed)⟩
noncomputable def c194M : Machine 4 := unpackMachine4 15276353207
noncomputable def c194tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcdc33400dcf04fc1c0340c1c3040010000c00c0043c1
noncomputable def c194tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xff03f03fb0fe00cf0f200fbc3200c8c3203c8c3e
noncomputable def c194t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c194tl c194tr
noncomputable def c194S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c194t⟩
theorem c194tl_closed : every (GhostNGram.checkLocal c194M c194S 1) c194tl.values = true := by
  decide +kernel
theorem c194tr_closed : every (GhostNGram.checkLocal c194M c194S 1) c194tr.values = true := by
  decide +kernel
theorem c194t_closed : every (GhostNGram.checkLocal c194M c194S 1) c194t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c194tl c194tr (by decide +kernel) c194tl_closed c194tr_closed
noncomputable def c194 : VerifiedNonhalting4 := ⟨c194M,
  GhostNGram.check_neverHalts c194M c194S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c194t_closed)⟩
noncomputable def c195M : Machine 4 := unpackMachine4 21100353207
noncomputable def c195tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x30cd03c3400cd00f04030100304030d0ff003cc00cf0030c00000000c0033000001
noncomputable def c195tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xf0f23fcc800f23ccc8fc320ccc83f32030c830323c0c83fcd0f33433cd000c83c32
noncomputable def c195tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3277) c195tll c195tlr
noncomputable def c195trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xf030300c0303033f83f3e003f800030f0f8303e030f8fff23f3c8f3f2000f8333e
noncomputable def c195trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xcfff333fcc3ff33cfcc33f03cfcc0ff330fcc03f030fc0fc30330c03c3000fc033f
noncomputable def c195tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 195) c195trl c195trr
noncomputable def c195t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3314) c195tl c195tr
noncomputable def c195S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c195t⟩
theorem c195tll_closed : every (GhostNGram.checkLocal c195M c195S 2) c195tll.values = true := by
  decide +kernel
theorem c195tlr_closed : every (GhostNGram.checkLocal c195M c195S 2) c195tlr.values = true := by
  decide +kernel
theorem c195tl_closed : every (GhostNGram.checkLocal c195M c195S 2) c195tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3277) c195tll c195tlr (by decide +kernel) c195tll_closed c195tlr_closed
theorem c195trl_closed : every (GhostNGram.checkLocal c195M c195S 2) c195trl.values = true := by
  decide +kernel
theorem c195trr_closed : every (GhostNGram.checkLocal c195M c195S 2) c195trr.values = true := by
  decide +kernel
theorem c195tr_closed : every (GhostNGram.checkLocal c195M c195S 2) c195tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 195) c195trl c195trr (by decide +kernel) c195trl_closed c195trr_closed
theorem c195t_closed : every (GhostNGram.checkLocal c195M c195S 2) c195t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3314) c195tl c195tr (by decide +kernel) c195tl_closed c195tr_closed
noncomputable def c195 : VerifiedNonhalting4 := ⟨c195M,
  GhostNGram.check_neverHalts c195M c195S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c195t_closed)⟩
noncomputable def c196M : Machine 4 := unpackMachine4 21740353207
noncomputable def c196tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30cd000c803c100c3400cd0000403010000000c00c30000c1
noncomputable def c196tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x300fc03f303fcc003f0c0f800fe3c0c800f2000f800f3
noncomputable def c196t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12338) c196tl c196tr
noncomputable def c196S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 2 3 2 0xc0), c196t⟩
theorem c196tl_closed : every (GhostNGram.checkLocal c196M c196S 2) c196tl.values = true := by
  decide +kernel
theorem c196tr_closed : every (GhostNGram.checkLocal c196M c196S 2) c196tr.values = true := by
  decide +kernel
theorem c196t_closed : every (GhostNGram.checkLocal c196M c196S 2) c196t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12338) c196tl c196tr (by decide +kernel) c196tl_closed c196tr_closed
noncomputable def c196 : VerifiedNonhalting4 := ⟨c196M,
  GhostNGram.check_neverHalts c196M c196S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c196t_closed)⟩
noncomputable def c197M : Machine 4 := unpackMachine4 24748353207
noncomputable def c197tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cc803230c833203040cd000030000043cd
noncomputable def c197tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff00fc33f03fc0c33fc803e0cf83c3
noncomputable def c197t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c197tl c197tr
noncomputable def c197S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c197t⟩
theorem c197tl_closed : every (GhostNGram.checkLocal c197M c197S 1) c197tl.values = true := by
  decide +kernel
theorem c197tr_closed : every (GhostNGram.checkLocal c197M c197S 1) c197tr.values = true := by
  decide +kernel
theorem c197t_closed : every (GhostNGram.checkLocal c197M c197S 1) c197t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c197tl c197tr (by decide +kernel) c197tl_closed c197tr_closed
noncomputable def c197 : VerifiedNonhalting4 := ⟨c197M,
  GhostNGram.check_neverHalts c197M c197S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c197t_closed)⟩
noncomputable def c198M : Machine 4 := unpackMachine4 44369207
noncomputable def c198t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf833e33c83323cc8ff200c80cd0f3400100003000304c32
noncomputable def c198S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c198t⟩
theorem c198t_closed : every (GhostNGram.checkLocal c198M c198S 1) c198t.values = true := by
  decide +kernel
noncomputable def c198 : VerifiedNonhalting4 := ⟨c198M,
  GhostNGram.check_neverHalts c198M c198S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c198t_closed)⟩
noncomputable def c199M : Machine 4 := unpackMachine4 7788393207
noncomputable def c199tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc33400c100f0400cd033000001000000c00003000301
noncomputable def c199tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfc323c0c80c320f0c800320f33433cd0ff343032
noncomputable def c199tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3277) c199tll c199tlr
noncomputable def c199trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf8fcf23cfc8fff2003c8f0f23ccc83f323fcc80cf2
noncomputable def c199trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf0f033f8030300c3c3f3e030f83c3e0ccf800fe
noncomputable def c199tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12350) c199trl c199trr
noncomputable def c199t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13106) c199tl c199tr
noncomputable def c199S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c199t⟩
theorem c199tll_closed : every (GhostNGram.checkLocal c199M c199S 2) c199tll.values = true := by
  decide +kernel
theorem c199tlr_closed : every (GhostNGram.checkLocal c199M c199S 2) c199tlr.values = true := by
  decide +kernel
theorem c199tl_closed : every (GhostNGram.checkLocal c199M c199S 2) c199tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3277) c199tll c199tlr (by decide +kernel) c199tll_closed c199tlr_closed
theorem c199trl_closed : every (GhostNGram.checkLocal c199M c199S 2) c199trl.values = true := by
  decide +kernel
theorem c199trr_closed : every (GhostNGram.checkLocal c199M c199S 2) c199trr.values = true := by
  decide +kernel
theorem c199tr_closed : every (GhostNGram.checkLocal c199M c199S 2) c199tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12350) c199trl c199trr (by decide +kernel) c199trl_closed c199trr_closed
theorem c199t_closed : every (GhostNGram.checkLocal c199M c199S 2) c199t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13106) c199tl c199tr (by decide +kernel) c199tl_closed c199tr_closed
noncomputable def c199 : VerifiedNonhalting4 := ⟨c199M,
  GhostNGram.check_neverHalts c199M c199S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c199t_closed)⟩
noncomputable def c200M : Machine 4 := unpackMachine4 20588393207
noncomputable def c200tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc0c8f0320ff3430cd0cf34003200f040301003040cc00000000c00000400cd
noncomputable def c200tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcfc0f3f033f83f3e003f803030c0f8fff2000f8fcf23c3c80cf23cfc8333e
noncomputable def c200t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 242) c200tl c200tr
noncomputable def c200S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 2 3 2 0xc0), c200t⟩
theorem c200tl_closed : every (GhostNGram.checkLocal c200M c200S 2) c200tl.values = true := by
  decide +kernel
theorem c200tr_closed : every (GhostNGram.checkLocal c200M c200S 2) c200tr.values = true := by
  decide +kernel
theorem c200t_closed : every (GhostNGram.checkLocal c200M c200S 2) c200t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 242) c200tl c200tr (by decide +kernel) c200tl_closed c200tr_closed
noncomputable def c200 : VerifiedNonhalting4 := ⟨c200M,
  GhostNGram.check_neverHalts c200M c200S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c200t_closed)⟩
noncomputable def c201M : Machine 4 := unpackMachine4 172393207
noncomputable def c201t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0cc3200f80cd00000010304032
noncomputable def c201S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c201t⟩
theorem c201t_closed : every (GhostNGram.checkLocal c201M c201S 1) c201t.values = true := by
  decide +kernel
noncomputable def c201 : VerifiedNonhalting4 := ⟨c201M,
  GhostNGram.check_neverHalts c201M c201S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c201t_closed)⟩
noncomputable def c202M : Machine 4 := unpackMachine4 7916393207
noncomputable def c202tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3ccd0033430cd0333400c1000000c000000403c1
noncomputable def c202tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf3320f0c8fc320ccc8f0320ff3400320c0c80c32
noncomputable def c202tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13261) c202tll c202tlr
noncomputable def c202trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x303e3cfc8fff2000f80cf23fcc800f23c3c8fcf2
noncomputable def c202trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c3c030300c3c00fe0f0f8333e0fcf80cfe
noncomputable def c202tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3134) c202trl c202trr
noncomputable def c202t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16178) c202tl c202tr
noncomputable def c202S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c202t⟩
theorem c202tll_closed : every (GhostNGram.checkLocal c202M c202S 2) c202tll.values = true := by
  decide +kernel
theorem c202tlr_closed : every (GhostNGram.checkLocal c202M c202S 2) c202tlr.values = true := by
  decide +kernel
theorem c202tl_closed : every (GhostNGram.checkLocal c202M c202S 2) c202tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13261) c202tll c202tlr (by decide +kernel) c202tll_closed c202tlr_closed
theorem c202trl_closed : every (GhostNGram.checkLocal c202M c202S 2) c202trl.values = true := by
  decide +kernel
theorem c202trr_closed : every (GhostNGram.checkLocal c202M c202S 2) c202trr.values = true := by
  decide +kernel
theorem c202tr_closed : every (GhostNGram.checkLocal c202M c202S 2) c202tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3134) c202trl c202trr (by decide +kernel) c202trl_closed c202trr_closed
theorem c202t_closed : every (GhostNGram.checkLocal c202M c202S 2) c202t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16178) c202tl c202tr (by decide +kernel) c202tl_closed c202tr_closed
noncomputable def c202 : VerifiedNonhalting4 := ⟨c202M,
  GhostNGram.check_neverHalts c202M c202S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c202t_closed)⟩
noncomputable def c203M : Machine 4 := unpackMachine4 20716393207
noncomputable def c203tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3c0c800f2000c833cd0ff3430320033400c100f040001000000cc000c0430cd
noncomputable def c203tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33f03cfc0cfe0fcf800fe00c0c003e0c0f8f3f2033c8fcf23ffc8333e
noncomputable def c203t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61682) c203tl c203tr
noncomputable def c203S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 2 3 2 0xc0), c203t⟩
theorem c203tl_closed : every (GhostNGram.checkLocal c203M c203S 2) c203tl.values = true := by
  decide +kernel
theorem c203tr_closed : every (GhostNGram.checkLocal c203M c203S 2) c203tr.values = true := by
  decide +kernel
theorem c203t_closed : every (GhostNGram.checkLocal c203M c203S 2) c203t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61682) c203tl c203tr (by decide +kernel) c203tl_closed c203tr_closed
noncomputable def c203 : VerifiedNonhalting4 := ⟨c203M,
  GhostNGram.check_neverHalts c203M c203S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c203t_closed)⟩
noncomputable def c204M : Machine 4 := unpackMachine4 1580393207
noncomputable def c204t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c03e0c0c0c3033403200000010304c32
noncomputable def c204S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c204t⟩
theorem c204t_closed : every (GhostNGram.checkLocal c204M c204S 1) c204t.values = true := by
  decide +kernel
noncomputable def c204 : VerifiedNonhalting4 := ⟨c204M,
  GhostNGram.check_neverHalts c204M c204S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c204t_closed)⟩
noncomputable def c205M : Machine 4 := unpackMachine4 7980393207
noncomputable def c205t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c03e0c0c0c3033403200000010304c32
noncomputable def c205S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c205t⟩
theorem c205t_closed : every (GhostNGram.checkLocal c205M c205S 1) c205t.values = true := by
  decide +kernel
noncomputable def c205 : VerifiedNonhalting4 := ⟨c205M,
  GhostNGram.check_neverHalts c205M c205S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c205t_closed)⟩
noncomputable def c206M : Machine 4 := unpackMachine4 14380393207
noncomputable def c206t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc300fc00330c803e0c0c00d03340010000c000304032
noncomputable def c206S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c206t⟩
theorem c206t_closed : every (GhostNGram.checkLocal c206M c206S 1) c206t.values = true := by
  decide +kernel
noncomputable def c206 : VerifiedNonhalting4 := ⟨c206M,
  GhostNGram.check_neverHalts c206M c206S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c206t_closed)⟩
noncomputable def c207M : Machine 4 := unpackMachine4 20780393207
noncomputable def c207tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3c3c8f032003c800320cf343fcd0c0c800cd0030403c1000040000003000cc000c0430cd
noncomputable def c207tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xf3f000fc033f0030c0cfe00c0c0cc30fcf8303e0ccf8fff23f3c8f3f2000f800fe
noncomputable def c207t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3314) c207tl c207tr
noncomputable def c207S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 2 3 2 0xc0), c207t⟩
theorem c207tl_closed : every (GhostNGram.checkLocal c207M c207S 2) c207tl.values = true := by
  decide +kernel
theorem c207tr_closed : every (GhostNGram.checkLocal c207M c207S 2) c207tr.values = true := by
  decide +kernel
theorem c207t_closed : every (GhostNGram.checkLocal c207M c207S 2) c207t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3314) c207tl c207tr (by decide +kernel) c207tl_closed c207tr_closed
noncomputable def c207 : VerifiedNonhalting4 := ⟨c207M,
  GhostNGram.check_neverHalts c207M c207S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c207t_closed)⟩
noncomputable def c208M : Machine 4 := unpackMachine4 428393207
noncomputable def c208t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcf83033fc8f3233c803e30c83cd00c80c100000010334332
noncomputable def c208S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c208t⟩
theorem c208t_closed : every (GhostNGram.checkLocal c208M c208S 1) c208t.values = true := by
  decide +kernel
noncomputable def c208 : VerifiedNonhalting4 := ⟨c208M,
  GhostNGram.check_neverHalts c208M c208S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c208t_closed)⟩
noncomputable def c209M : Machine 4 := unpackMachine4 492393207
noncomputable def c209t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcf83033fc8f3233c803e30c83cd00c80c100000010334332
noncomputable def c209S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c209t⟩
theorem c209t_closed : every (GhostNGram.checkLocal c209M c209S 1) c209t.values = true := by
  decide +kernel
noncomputable def c209 : VerifiedNonhalting4 := ⟨c209M,
  GhostNGram.check_neverHalts c209M c209S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c209t_closed)⟩
noncomputable def c210M : Machine 4 := unpackMachine4 556393207
noncomputable def c210t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcf83033fc8f3233c803e30c83cd00c80c100000010334332
noncomputable def c210S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c210t⟩
theorem c210t_closed : every (GhostNGram.checkLocal c210M c210S 1) c210t.values = true := by
  decide +kernel
noncomputable def c210 : VerifiedNonhalting4 := ⟨c210M,
  GhostNGram.check_neverHalts c210M c210S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c210t_closed)⟩
noncomputable def c211M : Machine 4 := unpackMachine4 812393207
noncomputable def c211tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x334cc1f3040c10000001c0070c1
noncomputable def c211tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfccf3333ccf03e00c8c3200f8333
noncomputable def c211t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c211tl c211tr
noncomputable def c211S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c211t⟩
theorem c211tl_closed : every (GhostNGram.checkLocal c211M c211S 1) c211tl.values = true := by
  decide +kernel
theorem c211tr_closed : every (GhostNGram.checkLocal c211M c211S 1) c211tr.values = true := by
  decide +kernel
theorem c211t_closed : every (GhostNGram.checkLocal c211M c211S 1) c211t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c211tl c211tr (by decide +kernel) c211tl_closed c211tr_closed
noncomputable def c211 : VerifiedNonhalting4 := ⟨c211M,
  GhostNGram.check_neverHalts c211M c211S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c211t_closed)⟩
noncomputable def c212M : Machine 4 := unpackMachine4 2220393207
noncomputable def c212tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3370cdc304cc1f304c01f0040010003000c0040c1
noncomputable def c212tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cf3f03cf33fccccf3c0f8333c0c8c3200fb333
noncomputable def c212t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c212tl c212tr
noncomputable def c212S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c212t⟩
theorem c212tl_closed : every (GhostNGram.checkLocal c212M c212S 1) c212tl.values = true := by
  decide +kernel
theorem c212tr_closed : every (GhostNGram.checkLocal c212M c212S 1) c212tr.values = true := by
  decide +kernel
theorem c212t_closed : every (GhostNGram.checkLocal c212M c212S 1) c212t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c212tl c212tr (by decide +kernel) c212tl_closed c212tr_closed
noncomputable def c212 : VerifiedNonhalting4 := ⟨c212M,
  GhostNGram.check_neverHalts c212M c212S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c212t_closed)⟩
noncomputable def c213M : Machine 4 := unpackMachine4 15020393207
noncomputable def c213tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc8c0df0340cd00040c10000c00f00000d
noncomputable def c213tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3f33cc03f30ffc3300f803330cc333
noncomputable def c213t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c213tl c213tr
noncomputable def c213S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c213t⟩
theorem c213tl_closed : every (GhostNGram.checkLocal c213M c213S 1) c213tl.values = true := by
  decide +kernel
theorem c213tr_closed : every (GhostNGram.checkLocal c213M c213S 1) c213tr.values = true := by
  decide +kernel
theorem c213t_closed : every (GhostNGram.checkLocal c213M c213S 1) c213t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c213tl c213tr (by decide +kernel) c213tl_closed c213tr_closed
noncomputable def c213 : VerifiedNonhalting4 := ⟨c213M,
  GhostNGram.check_neverHalts c213M c213S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c213t_closed)⟩
noncomputable def c214M : Machine 4 := unpackMachine4 2348393207
noncomputable def c214tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2201000146888040ab00f175052ac03c5d426ab00f175052ac001dd426ab0007750000000004000001e8d10002ac001dd4153b0007750
noncomputable def c214tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x9a9403bb56400500eed59029403bb5654a500eed5952a6001e9366a98007a4d000146a54440050007a4d02a6001e9355398007a4d
noncomputable def c214tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 38161) c214tlll c214tllr
noncomputable def c214tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x52a603c69966a51e2ed5954d478bb5640a980f1a65001478bb5640a51e2ed5902a603bb5654a980eed599aa603bb5654a51e2ed59
noncomputable def c214tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x29478a55a54a980e95699aa603a55a40051e295699a9403a55a553500e9569001403a55a40a500e9569529403a55a40a980e9569
noncomputable def c214tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2656840915557) c214tlrl c214tlrr
noncomputable def c214tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1457337068889) c214tll c214tlr
noncomputable def c214trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x54e600026780021e8d48a52a6000267a6a9800099e54e60000e0a73980003829a9478a55a55351e2956902a60000e08002000048a
noncomputable def c214trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x2b4001d2e94a500f19a69a9403c66980a980f4cb654d4001e6980051e8d9a60294001e6994a500079a69a94001e6980a500f19a6
noncomputable def c214trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1342179750) c214trll c214trlr
noncomputable def c214trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x29403d2d3d53c80078d2000003d1aac00500f4b4f52b403c52ea6ad00f14ba9ab4001d2e953d00074ba02b403c52e94a980079c6
noncomputable def c214trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x54d478d2d3c0a51e34b4f529478d2d3e6a51e34b4f52a603d2d3e6a980f4b4f9a9403d2d3d53500f4b4f02a603d2d3c0051e34b4f
noncomputable def c214trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1418682387279) c214trrl c214trrr
noncomputable def c214tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1420828898490) c214trl c214trr
noncomputable def c214t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1418713011561) c214tl c214tr
noncomputable def c214S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0xf401e27a340038000), (unpackWindows 10 3 5 0x1539cd5352a6054d5354d4a529405280050000), c214t⟩
theorem c214tlll_closed : every (GhostNGram.checkLocal c214M c214S 2) c214tlll.values = true := by
  decide +kernel
theorem c214tllr_closed : every (GhostNGram.checkLocal c214M c214S 2) c214tllr.values = true := by
  decide +kernel
theorem c214tll_closed : every (GhostNGram.checkLocal c214M c214S 2) c214tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 38161) c214tlll c214tllr (by decide +kernel) c214tlll_closed c214tllr_closed
theorem c214tlrl_closed : every (GhostNGram.checkLocal c214M c214S 2) c214tlrl.values = true := by
  decide +kernel
theorem c214tlrr_closed : every (GhostNGram.checkLocal c214M c214S 2) c214tlrr.values = true := by
  decide +kernel
theorem c214tlr_closed : every (GhostNGram.checkLocal c214M c214S 2) c214tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2656840915557) c214tlrl c214tlrr (by decide +kernel) c214tlrl_closed c214tlrr_closed
theorem c214tl_closed : every (GhostNGram.checkLocal c214M c214S 2) c214tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1457337068889) c214tll c214tlr (by decide +kernel) c214tll_closed c214tlr_closed
theorem c214trll_closed : every (GhostNGram.checkLocal c214M c214S 2) c214trll.values = true := by
  decide +kernel
theorem c214trlr_closed : every (GhostNGram.checkLocal c214M c214S 2) c214trlr.values = true := by
  decide +kernel
theorem c214trl_closed : every (GhostNGram.checkLocal c214M c214S 2) c214trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1342179750) c214trll c214trlr (by decide +kernel) c214trll_closed c214trlr_closed
theorem c214trrl_closed : every (GhostNGram.checkLocal c214M c214S 2) c214trrl.values = true := by
  decide +kernel
theorem c214trrr_closed : every (GhostNGram.checkLocal c214M c214S 2) c214trrr.values = true := by
  decide +kernel
theorem c214trr_closed : every (GhostNGram.checkLocal c214M c214S 2) c214trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1418682387279) c214trrl c214trrr (by decide +kernel) c214trrl_closed c214trrr_closed
theorem c214tr_closed : every (GhostNGram.checkLocal c214M c214S 2) c214tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1420828898490) c214trl c214trr (by decide +kernel) c214trl_closed c214trr_closed
theorem c214t_closed : every (GhostNGram.checkLocal c214M c214S 2) c214t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1418713011561) c214tl c214tr (by decide +kernel) c214tl_closed c214tr_closed
noncomputable def c214 : VerifiedNonhalting4 := ⟨c214M,
  GhostNGram.check_neverHalts c214M c214S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c214t_closed)⟩
noncomputable def c215M : Machine 4 := unpackMachine4 3628393207
noncomputable def c215tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x2ad46a54a6cab51a9529000146a544400051a22010000002544400051a9529759c7a37561d651e8dd58559c7a375600051e8dd58000000004000001e8d10055947a375600000002201
noncomputable def c215tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x2ac03c5d46cab00f1751b3a6001e9355670007a4d759c001e936ceb0007751b3ad46e94e40ab51ba539b2ad46e94e6cab51ba529000146e94a40ab51ba529b3ad46e94a40050007a4d
noncomputable def c215tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3086824936745) c215tll c215tlr
noncomputable def c215trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x2a603d32daca980f4cb655947a3669800500009a600147a36699d651e8d9a6759c0002678002000048a00087a3522ace98000382b2a603c69940a9800038274e60000e0ace9800099e
noncomputable def c215trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x15651e34b4f759478d2d3dd6700f4b4fb3ac03d1aed56700f4b4f001478d2d3c00000f46ab02ac03d1aed5651e8d4ea54f2001e3480051e8d4ea75947a353aacab00f46bb
noncomputable def c215tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1470757894598) c215trl c215trr
noncomputable def c215t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 45500799589) c215tl c215tr
noncomputable def c215S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0xf401e27a340038000), (unpackWindows 12 3 5 0xb3ad65580ab59d3b2a6054dd672ace7594ab280050000), c215t⟩
theorem c215tll_closed : every (GhostNGram.checkLocal c215M c215S 2) c215tll.values = true := by
  decide +kernel
theorem c215tlr_closed : every (GhostNGram.checkLocal c215M c215S 2) c215tlr.values = true := by
  decide +kernel
theorem c215tl_closed : every (GhostNGram.checkLocal c215M c215S 2) c215tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3086824936745) c215tll c215tlr (by decide +kernel) c215tll_closed c215tlr_closed
theorem c215trl_closed : every (GhostNGram.checkLocal c215M c215S 2) c215trl.values = true := by
  decide +kernel
theorem c215trr_closed : every (GhostNGram.checkLocal c215M c215S 2) c215trr.values = true := by
  decide +kernel
theorem c215tr_closed : every (GhostNGram.checkLocal c215M c215S 2) c215tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1470757894598) c215trl c215trr (by decide +kernel) c215trl_closed c215trr_closed
theorem c215t_closed : every (GhostNGram.checkLocal c215M c215S 2) c215t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 45500799589) c215tl c215tr (by decide +kernel) c215tl_closed c215tr_closed
noncomputable def c215 : VerifiedNonhalting4 := ⟨c215M,
  GhostNGram.check_neverHalts c215M c215S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c215t_closed)⟩
noncomputable def c216M : Machine 4 := unpackMachine4 4908393207
noncomputable def c216tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x158880efc518e2203bf1463888007945c462001e5155888007945c622001e5140000009511000126a54440000002201000000004000001e4d100000126888040050007945
noncomputable def c216tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x21e4d48ac462000227b118800038202a20000e0a31880003820008000122b18c00efc51001477bf14558c00efc5102b003bf14711c00efc518e3003bf1440a880ef95d
noncomputable def c216tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3403896781905) c216tll c216tlr
noncomputable def c216trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x158a00077ca8e28001df280ac00ef8be8e30001e2fb18c00078bec468001df2958880078bec470001e2f80051e4d8a6c622000227800500008a602a203caed958c00078be
noncomputable def c216trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xc63003ca91c0051df2a47c47003ca91d58c00f2a478e3003ca91e38880f2a47c62203ca91c00000f26ab546e001df280aa00ef7ca562203ca91c0ac00f2a47
noncomputable def c216tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3404298483658) c216trl c216trr
noncomputable def c216t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2441823127710) c216tl c216tr
noncomputable def c216S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0xf201de79340038000), (unpackWindows 12 3 5 0xc6311c6158c623802b18c46388ab11c46205440050000), c216t⟩
theorem c216tll_closed : every (GhostNGram.checkLocal c216M c216S 2) c216tll.values = true := by
  decide +kernel
theorem c216tlr_closed : every (GhostNGram.checkLocal c216M c216S 2) c216tlr.values = true := by
  decide +kernel
theorem c216tl_closed : every (GhostNGram.checkLocal c216M c216S 2) c216tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3403896781905) c216tll c216tlr (by decide +kernel) c216tll_closed c216tlr_closed
theorem c216trl_closed : every (GhostNGram.checkLocal c216M c216S 2) c216trl.values = true := by
  decide +kernel
theorem c216trr_closed : every (GhostNGram.checkLocal c216M c216S 2) c216trr.values = true := by
  decide +kernel
theorem c216tr_closed : every (GhostNGram.checkLocal c216M c216S 2) c216tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3404298483658) c216trl c216trr (by decide +kernel) c216trl_closed c216trr_closed
theorem c216t_closed : every (GhostNGram.checkLocal c216M c216S 2) c216t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2441823127710) c216tl c216tr (by decide +kernel) c216tl_closed c216tr_closed
noncomputable def c216 : VerifiedNonhalting4 := ⟨c216M,
  GhostNGram.check_neverHalts c216M c216S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c216t_closed)⟩
noncomputable def c217M : Machine 4 := unpackMachine4 6188393207
noncomputable def c217tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3c37f0d0f04301030430dff003c03f00cc000000c0f300001
noncomputable def c217tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33cbcf2fcc83323cc80f230cbfcd00c83cd3337ccd3f37c32
noncomputable def c217tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c217tll c217tlr
noncomputable def c217trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ffbffef3f80fe33f83fe3cfbc3e0cf803e3fcbff230fbf3e
noncomputable def c217trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf0ffc3fc0f003cc0f0c3f0f30fcf333c0cc33303cf3f3
noncomputable def c217tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 51) c217trl c217trr
noncomputable def c217t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c217tl c217tr
noncomputable def c217S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c217t⟩
theorem c217tll_closed : every (GhostNGram.checkLocal c217M c217S 1) c217tll.values = true := by
  decide +kernel
theorem c217tlr_closed : every (GhostNGram.checkLocal c217M c217S 1) c217tlr.values = true := by
  decide +kernel
theorem c217tl_closed : every (GhostNGram.checkLocal c217M c217S 1) c217tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c217tll c217tlr (by decide +kernel) c217tll_closed c217tlr_closed
theorem c217trl_closed : every (GhostNGram.checkLocal c217M c217S 1) c217trl.values = true := by
  decide +kernel
theorem c217trr_closed : every (GhostNGram.checkLocal c217M c217S 1) c217trr.values = true := by
  decide +kernel
theorem c217tr_closed : every (GhostNGram.checkLocal c217M c217S 1) c217tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 51) c217trl c217trr (by decide +kernel) c217trl_closed c217trr_closed
theorem c217t_closed : every (GhostNGram.checkLocal c217M c217S 1) c217t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c217tl c217tr (by decide +kernel) c217tl_closed c217tr_closed
noncomputable def c217 : VerifiedNonhalting4 := ⟨c217M,
  GhostNGram.check_neverHalts c217M c217S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c217t_closed)⟩
noncomputable def c218M : Machine 4 := unpackMachine4 8748393207
noncomputable def c218tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x333403c10033430cd000040301000000c000330000c1
noncomputable def c218tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3332030c83c323f0c830320cf343fcd000c8f032
noncomputable def c218tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15565) c218tll c218tlr
noncomputable def c218trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3e3f3c8f3f23ffc8f0f20fcc8ff32003c80cf2
noncomputable def c218trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf0f033f8033300c3c3f3e030f83c3e0ccf800fe
noncomputable def c218tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12350) c218trl c218trr
noncomputable def c218t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62258) c218tl c218tr
noncomputable def c218S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c218t⟩
theorem c218tll_closed : every (GhostNGram.checkLocal c218M c218S 2) c218tll.values = true := by
  decide +kernel
theorem c218tlr_closed : every (GhostNGram.checkLocal c218M c218S 2) c218tlr.values = true := by
  decide +kernel
theorem c218tl_closed : every (GhostNGram.checkLocal c218M c218S 2) c218tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15565) c218tll c218tlr (by decide +kernel) c218tll_closed c218tlr_closed
theorem c218trl_closed : every (GhostNGram.checkLocal c218M c218S 2) c218trl.values = true := by
  decide +kernel
theorem c218trr_closed : every (GhostNGram.checkLocal c218M c218S 2) c218trr.values = true := by
  decide +kernel
theorem c218tr_closed : every (GhostNGram.checkLocal c218M c218S 2) c218tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12350) c218trl c218trr (by decide +kernel) c218trl_closed c218trr_closed
theorem c218t_closed : every (GhostNGram.checkLocal c218M c218S 2) c218t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62258) c218tl c218tr (by decide +kernel) c218tl_closed c218tr_closed
noncomputable def c218 : VerifiedNonhalting4 := ⟨c218M,
  GhostNGram.check_neverHalts c218M c218S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c218t_closed)⟩
noncomputable def c219M : Machine 4 := unpackMachine4 10028393207
noncomputable def c219tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcd333400d3037c0d0c040c100000c000043c1
noncomputable def c219tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf233c83323ccbf3200c8c320f34fcdff37c32
noncomputable def c219tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c219tll c219tlr
noncomputable def c219trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfe33f833e3cfbf3e00f8c3e0fc8ff2ffcbc3e
noncomputable def c219trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf0ffc3cc0ff03c30f00cc3330ff8ffefff800f
noncomputable def c219tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15614) c219trl c219trr
noncomputable def c219t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c219tl c219tr
noncomputable def c219S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c219t⟩
theorem c219tll_closed : every (GhostNGram.checkLocal c219M c219S 1) c219tll.values = true := by
  decide +kernel
theorem c219tlr_closed : every (GhostNGram.checkLocal c219M c219S 1) c219tlr.values = true := by
  decide +kernel
theorem c219tl_closed : every (GhostNGram.checkLocal c219M c219S 1) c219tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c219tll c219tlr (by decide +kernel) c219tll_closed c219tlr_closed
theorem c219trl_closed : every (GhostNGram.checkLocal c219M c219S 1) c219trl.values = true := by
  decide +kernel
theorem c219trr_closed : every (GhostNGram.checkLocal c219M c219S 1) c219trr.values = true := by
  decide +kernel
theorem c219tr_closed : every (GhostNGram.checkLocal c219M c219S 1) c219tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15614) c219trl c219trr (by decide +kernel) c219trl_closed c219trr_closed
theorem c219t_closed : every (GhostNGram.checkLocal c219M c219S 1) c219t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c219tl c219tr (by decide +kernel) c219tl_closed c219tr_closed
noncomputable def c219 : VerifiedNonhalting4 := ⟨c219M,
  GhostNGram.check_neverHalts c219M c219S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c219t_closed)⟩
noncomputable def c220M : Machine 4 := unpackMachine4 11308393207
noncomputable def c220tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf340cd3337ccd0c040c100000c000043c1
noncomputable def c220tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf23ccbf3203cbc32ff3403230c8332
noncomputable def c220tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c220tll c220tlr
noncomputable def c220trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3ef0f833e3cf803e0fc8ff2ffc8c3e
noncomputable def c220trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f0f0ccc30f3c3cffe33fbcfe0ffbffe
noncomputable def c220tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c220trl c220trr
noncomputable def c220t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c220tl c220tr
noncomputable def c220S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c220t⟩
theorem c220tll_closed : every (GhostNGram.checkLocal c220M c220S 1) c220tll.values = true := by
  decide +kernel
theorem c220tlr_closed : every (GhostNGram.checkLocal c220M c220S 1) c220tlr.values = true := by
  decide +kernel
theorem c220tl_closed : every (GhostNGram.checkLocal c220M c220S 1) c220tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c220tll c220tlr (by decide +kernel) c220tll_closed c220tlr_closed
theorem c220trl_closed : every (GhostNGram.checkLocal c220M c220S 1) c220trl.values = true := by
  decide +kernel
theorem c220trr_closed : every (GhostNGram.checkLocal c220M c220S 1) c220trr.values = true := by
  decide +kernel
theorem c220tr_closed : every (GhostNGram.checkLocal c220M c220S 1) c220tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c220trl c220trr (by decide +kernel) c220trl_closed c220trr_closed
theorem c220t_closed : every (GhostNGram.checkLocal c220M c220S 1) c220t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c220tl c220tr (by decide +kernel) c220tl_closed c220tr_closed
noncomputable def c220 : VerifiedNonhalting4 := ⟨c220M,
  GhostNGram.check_neverHalts c220M c220S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c220t_closed)⟩
noncomputable def c221M : Machine 4 := unpackMachine4 12588393207
noncomputable def c221tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cd3f340cd3337ccd0c040c100000c000043c1
noncomputable def c221tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc80f233cbcf20cc8f3200c8c32f0cbf32
noncomputable def c221tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16333) c221tll c221tlr
noncomputable def c221trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3fbf3e03f8cfef0f833effc803e30f8f3e
noncomputable def c221trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc3fc0f0c3cf0f0ccc00f3ffbffe00ccc0f
noncomputable def c221tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1022) c221trl c221trr
noncomputable def c221t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c221tl c221tr
noncomputable def c221S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c221t⟩
theorem c221tll_closed : every (GhostNGram.checkLocal c221M c221S 1) c221tll.values = true := by
  decide +kernel
theorem c221tlr_closed : every (GhostNGram.checkLocal c221M c221S 1) c221tlr.values = true := by
  decide +kernel
theorem c221tl_closed : every (GhostNGram.checkLocal c221M c221S 1) c221tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16333) c221tll c221tlr (by decide +kernel) c221tll_closed c221tlr_closed
theorem c221trl_closed : every (GhostNGram.checkLocal c221M c221S 1) c221trl.values = true := by
  decide +kernel
theorem c221trr_closed : every (GhostNGram.checkLocal c221M c221S 1) c221trr.values = true := by
  decide +kernel
theorem c221tr_closed : every (GhostNGram.checkLocal c221M c221S 1) c221tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1022) c221trl c221trr (by decide +kernel) c221trl_closed c221trr_closed
theorem c221t_closed : every (GhostNGram.checkLocal c221M c221S 1) c221t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c221tl c221tr (by decide +kernel) c221tl_closed c221tr_closed
noncomputable def c221 : VerifiedNonhalting4 := ⟨c221M,
  GhostNGram.check_neverHalts c221M c221S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c221t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part016
