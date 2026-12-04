import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part076
noncomputable def c274M : Machine 4 := unpackMachine4 1214567227
noncomputable def c274tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xb61e002a4d316900005283e1e002a4d1f87800a934000ea6d7090003d635c24000000004000790000508000e000a4530f90000528
noncomputable def c274tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xf87d635c443e2ca6d7111f8b29b5c44b62ca6d7111f87a9b5c447e2c002a4d2d8b000a9343e1ea6d7112d87a9b5c44
noncomputable def c274tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1068104722740) c274tlll c274tllr
noncomputable def c274tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xc5b0dac6d5316c014db5401f0dac6d530fc36b1b54b62d58d711007c014db54b61f58d7110f8b5635c447e2d58d71130fc014db54
noncomputable def c274tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x1f8b000a6c97e1e0029b26d87800a6c93e2c0029b24003800a6c9c3f11ac6d5316c46b1b5400000008a04f87800a6c9
noncomputable def c274tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 33360124756) c274tlrl c274tlrr
noncomputable def c274tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2166767180868) c274tll c274tlr
noncomputable def c274trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x1f0dac6af807c014dabec3f00536afb16c014dabe00000536a7800036b1a9e00000114e0800036a938200011aa4e0800046b1a9e
noncomputable def c274trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x30fc36b17dac3f00535f6b16c014d7da01f0dac5f6b16c46b1abec5b0dac6af807c46b1abec3f11ac6af807c014d7da
noncomputable def c274trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3366237969086) c274trll c274trlr
noncomputable def c274trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2d87a9b58e3000ea6d638cf87a9b58e37e1ea6d638c00029b548301f11ac5f6b0fc46b17dac5b11ac5f680005635483
noncomputable def c274trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2d8b56358e3b61f58d638cf8b56358e37e2d58d638cf87d6358e37e2ca6d638ed8b29b58e3000f58d638df87d6358e3
noncomputable def c274trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1068148414691) c274trrl c274trrr
noncomputable def c274tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3396302739418) c274trl c274trr
noncomputable def c274t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3129689024201) c274tl c274tr
noncomputable def c274S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0xac6aa6d6358b6b1029a00280010000), (unpackWindows 11 3 5 0x18b630fc00f8b62cfc58f8b5b0f7e1e7c3c0038000), c274t⟩
theorem c274tlll_closed : every (GhostNGram.checkLocal c274M c274S 2) c274tlll.values = true := by
  decide +kernel
theorem c274tllr_closed : every (GhostNGram.checkLocal c274M c274S 2) c274tllr.values = true := by
  decide +kernel
theorem c274tll_closed : every (GhostNGram.checkLocal c274M c274S 2) c274tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1068104722740) c274tlll c274tllr (by decide +kernel) c274tlll_closed c274tllr_closed
theorem c274tlrl_closed : every (GhostNGram.checkLocal c274M c274S 2) c274tlrl.values = true := by
  decide +kernel
theorem c274tlrr_closed : every (GhostNGram.checkLocal c274M c274S 2) c274tlrr.values = true := by
  decide +kernel
theorem c274tlr_closed : every (GhostNGram.checkLocal c274M c274S 2) c274tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 33360124756) c274tlrl c274tlrr (by decide +kernel) c274tlrl_closed c274tlrr_closed
theorem c274tl_closed : every (GhostNGram.checkLocal c274M c274S 2) c274tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2166767180868) c274tll c274tlr (by decide +kernel) c274tll_closed c274tlr_closed
theorem c274trll_closed : every (GhostNGram.checkLocal c274M c274S 2) c274trll.values = true := by
  decide +kernel
theorem c274trlr_closed : every (GhostNGram.checkLocal c274M c274S 2) c274trlr.values = true := by
  decide +kernel
theorem c274trl_closed : every (GhostNGram.checkLocal c274M c274S 2) c274trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3366237969086) c274trll c274trlr (by decide +kernel) c274trll_closed c274trlr_closed
theorem c274trrl_closed : every (GhostNGram.checkLocal c274M c274S 2) c274trrl.values = true := by
  decide +kernel
theorem c274trrr_closed : every (GhostNGram.checkLocal c274M c274S 2) c274trrr.values = true := by
  decide +kernel
theorem c274trr_closed : every (GhostNGram.checkLocal c274M c274S 2) c274trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1068148414691) c274trrl c274trrr (by decide +kernel) c274trrl_closed c274trrr_closed
theorem c274tr_closed : every (GhostNGram.checkLocal c274M c274S 2) c274tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3396302739418) c274trl c274trr (by decide +kernel) c274trl_closed c274trr_closed
theorem c274t_closed : every (GhostNGram.checkLocal c274M c274S 2) c274t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3129689024201) c274tl c274tr (by decide +kernel) c274tl_closed c274tr_closed
noncomputable def c274 : VerifiedNonhalting4 := ⟨c274M,
  GhostNGram.check_neverHalts c274M c274S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c274t_closed)⟩
noncomputable def c275M : Machine 4 := unpackMachine4 1278567227
noncomputable def c275t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcc0f203f803100030003030c31
noncomputable def c275S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c275t⟩
theorem c275t_closed : every (GhostNGram.checkLocal c275M c275S 1) c275t.values = true := by
  decide +kernel
noncomputable def c275 : VerifiedNonhalting4 := ⟨c275M,
  GhostNGram.check_neverHalts c275M c275S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c275t_closed)⟩
noncomputable def c276M : Machine 4 := unpackMachine4 1775267
noncomputable def c276t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcf2f3c80f2c037032c3c8031c0c4c0c0000c00f03000d
noncomputable def c276S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c276t⟩
theorem c276t_closed : every (GhostNGram.checkLocal c276M c276S 1) c276t.values = true := by
  decide +kernel
noncomputable def c276 : VerifiedNonhalting4 := ⟨c276M,
  GhostNGram.check_neverHalts c276M c276S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c276t_closed)⟩
noncomputable def c277M : Machine 4 := unpackMachine4 65799267
noncomputable def c277t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3c8003c3cb03203c8cf20034031c0c4c0c0000c00f03300d
noncomputable def c277S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c277t⟩
theorem c277t_closed : every (GhostNGram.checkLocal c277M c277S 1) c277t.values = true := by
  decide +kernel
noncomputable def c277 : VerifiedNonhalting4 := ⟨c277M,
  GhostNGram.check_neverHalts c277M c277S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c277t_closed)⟩
noncomputable def c278M : Machine 4 := unpackMachine4 414599267
noncomputable def c278tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x310c0c4300cccc0330c00f030cc00cf003300000000c00003000c300
noncomputable def c278tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x30303c030f0c030033b000300c0ccc3230cc8c30d30034cc0d300c800f2
noncomputable def c278t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15409) c278tl c278tr
noncomputable def c278S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xccc00), (unpackWindows 3 3 2 0x3300), c278t⟩
theorem c278tl_closed : every (GhostNGram.checkLocal c278M c278S 2) c278tl.values = true := by
  decide +kernel
theorem c278tr_closed : every (GhostNGram.checkLocal c278M c278S 2) c278tr.values = true := by
  decide +kernel
theorem c278t_closed : every (GhostNGram.checkLocal c278M c278S 2) c278t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15409) c278tl c278tr (by decide +kernel) c278tl_closed c278tr_closed
noncomputable def c278 : VerifiedNonhalting4 := ⟨c278M,
  GhostNGram.check_neverHalts c278M c278S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c278t_closed)⟩
noncomputable def c279M : Machine 4 := unpackMachine4 440199267
noncomputable def c279tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33f103fc400310c0c403f10c03033cc00000c000cc0003fcc
noncomputable def c279tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc000cc3fe03ff8cffe03fc800fe30034c032003c8c0fe
noncomputable def c279t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16369) c279tl c279tr
noncomputable def c279S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c279t⟩
theorem c279tl_closed : every (GhostNGram.checkLocal c279M c279S 2) c279tl.values = true := by
  decide +kernel
theorem c279tr_closed : every (GhostNGram.checkLocal c279M c279S 2) c279tr.values = true := by
  decide +kernel
theorem c279t_closed : every (GhostNGram.checkLocal c279M c279S 2) c279t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16369) c279tl c279tr (by decide +kernel) c279tl_closed c279tr_closed
noncomputable def c279 : VerifiedNonhalting4 := ⟨c279M,
  GhostNGram.check_neverHalts c279M c279S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c279t_closed)⟩
noncomputable def c280M : Machine 4 := unpackMachine4 446599267
noncomputable def c280tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc0c40c310f03333c00c030003133c033c0003c03300000000c000330033f00
noncomputable def c280tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3c3c0f0f0c03003fb0003c3c0ccc3233cc8cf0d30034cc0d300c800f2
noncomputable def c280t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15409) c280tl c280tr
noncomputable def c280S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xf0fcc00), (unpackWindows 3 3 2 0x3300), c280t⟩
theorem c280tl_closed : every (GhostNGram.checkLocal c280M c280S 2) c280tl.values = true := by
  decide +kernel
theorem c280tr_closed : every (GhostNGram.checkLocal c280M c280S 2) c280tr.values = true := by
  decide +kernel
theorem c280t_closed : every (GhostNGram.checkLocal c280M c280S 2) c280t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15409) c280tl c280tr (by decide +kernel) c280tl_closed c280tr_closed
noncomputable def c280 : VerifiedNonhalting4 := ⟨c280M,
  GhostNGram.check_neverHalts c280M c280S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c280t_closed)⟩
noncomputable def c281M : Machine 4 := unpackMachine4 449799267
noncomputable def c281t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3c8003c3cb03203c8cf20034031c0c4c0c0000c00f03300d
noncomputable def c281S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c281t⟩
theorem c281t_closed : every (GhostNGram.checkLocal c281M c281S 1) c281t.values = true := by
  decide +kernel
noncomputable def c281 : VerifiedNonhalting4 := ⟨c281M,
  GhostNGram.check_neverHalts c281M c281S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c281t_closed)⟩
noncomputable def c282M : Machine 4 := unpackMachine4 1857799267
noncomputable def c282t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30030003c00f2c000cc003000c4c00d0000330000c030c032
noncomputable def c282S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c282t⟩
theorem c282t_closed : every (GhostNGram.checkLocal c282M c282S 2) c282t.values = true := by
  decide +kernel
noncomputable def c282 : VerifiedNonhalting4 := ⟨c282M,
  GhostNGram.check_neverHalts c282M c282S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c282t_closed)⟩
noncomputable def c283M : Machine 4 := unpackMachine4 8257799267
noncomputable def c283t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30030003c00f2c000cc003000c4c00d0000330000c030c032
noncomputable def c283S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c283t⟩
theorem c283t_closed : every (GhostNGram.checkLocal c283M c283S 2) c283t.values = true := by
  decide +kernel
noncomputable def c283 : VerifiedNonhalting4 := ⟨c283M,
  GhostNGram.check_neverHalts c283M c283S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c283t_closed)⟩
noncomputable def c284M : Machine 4 := unpackMachine4 9537799267
noncomputable def c284t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30030003c00f2c000cc003000c4c00d0000330000c030c032
noncomputable def c284S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c284t⟩
theorem c284t_closed : every (GhostNGram.checkLocal c284M c284S 2) c284t.values = true := by
  decide +kernel
noncomputable def c284 : VerifiedNonhalting4 := ⟨c284M,
  GhostNGram.check_neverHalts c284M c284S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c284t_closed)⟩
noncomputable def c285M : Machine 4 := unpackMachine4 10817799267
noncomputable def c285t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xf3000c30030000cc032003cb00033003400310003730000000030000c0300032
noncomputable def c285S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c285t⟩
theorem c285t_closed : every (GhostNGram.checkLocal c285M c285S 2) c285t.values = true := by
  decide +kernel
noncomputable def c285 : VerifiedNonhalting4 := ⟨c285M,
  GhostNGram.check_neverHalts c285M c285S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c285t_closed)⟩
noncomputable def c286M : Machine 4 := unpackMachine4 21057799267
noncomputable def c286tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf03330c00c033300cccc0000c0000033000cf00030c0
noncomputable def c286tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcc3200c34c30d300c8c00d0cc30003100cc4cc0d
noncomputable def c286tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 211980) c286tll c286tlr
noncomputable def c286trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc300c3003cc00c0c030000f0003003c8c0f2033c8c003
noncomputable def c286trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc03f0030f00c3000ff03030f00f3c0300c0cc303
noncomputable def c286tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52227) c286trl c286trr
noncomputable def c286t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49970) c286tl c286tr
noncomputable def c286S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xccc00), (unpackWindows 4 3 2 0xcc3300), c286t⟩
theorem c286tll_closed : every (GhostNGram.checkLocal c286M c286S 2) c286tll.values = true := by
  decide +kernel
theorem c286tlr_closed : every (GhostNGram.checkLocal c286M c286S 2) c286tlr.values = true := by
  decide +kernel
theorem c286tl_closed : every (GhostNGram.checkLocal c286M c286S 2) c286tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 211980) c286tll c286tlr (by decide +kernel) c286tll_closed c286tlr_closed
theorem c286trl_closed : every (GhostNGram.checkLocal c286M c286S 2) c286trl.values = true := by
  decide +kernel
theorem c286trr_closed : every (GhostNGram.checkLocal c286M c286S 2) c286trr.values = true := by
  decide +kernel
theorem c286tr_closed : every (GhostNGram.checkLocal c286M c286S 2) c286tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52227) c286trl c286trr (by decide +kernel) c286trl_closed c286trr_closed
theorem c286t_closed : every (GhostNGram.checkLocal c286M c286S 2) c286t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49970) c286tl c286tr (by decide +kernel) c286tl_closed c286tr_closed
noncomputable def c286 : VerifiedNonhalting4 := ⟨c286M,
  GhostNGram.check_neverHalts c286M c286S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c286t_closed)⟩
noncomputable def c287M : Machine 4 := unpackMachine4 23617799267
noncomputable def c287t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3003000fc00f2c000cc003000c4c00d0000330000c030c032
noncomputable def c287S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c287t⟩
theorem c287t_closed : every (GhostNGram.checkLocal c287M c287S 2) c287t.values = true := by
  decide +kernel
noncomputable def c287 : VerifiedNonhalting4 := ⟨c287M,
  GhostNGram.check_neverHalts c287M c287S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c287t_closed)⟩
noncomputable def c288M : Machine 4 := unpackMachine4 792199267
noncomputable def c288tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x30034c331f0cc40331c00c43031c0cc7f30cccc30f30ccc0300000cc000300c0cc300031
noncomputable def c288tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xc00cc00cec0338fcf20f3cb3cf2ff3c8ccf2033cb0cf2303c8c032003cb00f2f03cbccf2
noncomputable def c288t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245773) c288tl c288tr
noncomputable def c288S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c288t⟩
theorem c288tl_closed : every (GhostNGram.checkLocal c288M c288S 2) c288tl.values = true := by
  decide +kernel
theorem c288tr_closed : every (GhostNGram.checkLocal c288M c288S 2) c288tr.values = true := by
  decide +kernel
theorem c288t_closed : every (GhostNGram.checkLocal c288M c288S 2) c288t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245773) c288tl c288tr (by decide +kernel) c288tl_closed c288tr_closed
noncomputable def c288 : VerifiedNonhalting4 := ⟨c288M,
  GhostNGram.check_neverHalts c288M c288S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c288t_closed)⟩
noncomputable def c289M : Machine 4 := unpackMachine4 795399267
noncomputable def c289tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf0d0c3730dc034c310034c0d00c4c0cf030cc00000c00f303031
noncomputable def c289tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30f3c0cc0f3c33bcf20338033c3cbf3203cb332c0c83323cc8cf2
noncomputable def c289t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16141) c289tl c289tr
noncomputable def c289S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c289t⟩
theorem c289tl_closed : every (GhostNGram.checkLocal c289M c289S 1) c289tl.values = true := by
  decide +kernel
theorem c289tr_closed : every (GhostNGram.checkLocal c289M c289S 1) c289tr.values = true := by
  decide +kernel
theorem c289t_closed : every (GhostNGram.checkLocal c289M c289S 1) c289t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16141) c289tl c289tr (by decide +kernel) c289tl_closed c289tr_closed
noncomputable def c289 : VerifiedNonhalting4 := ⟨c289M,
  GhostNGram.check_neverHalts c289M c289S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c289t_closed)⟩
noncomputable def c290M : Machine 4 := unpackMachine4 827399267
noncomputable def c290tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc037032c0c4c310034cccf330c0c0000c00f030031
noncomputable def c290tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30fe00cfff2c0f80fe0fcb3f2c3c8cf2f3c8ff2
noncomputable def c290t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c290tl c290tr
noncomputable def c290S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c290t⟩
theorem c290tl_closed : every (GhostNGram.checkLocal c290M c290S 1) c290tl.values = true := by
  decide +kernel
theorem c290tr_closed : every (GhostNGram.checkLocal c290M c290S 1) c290tr.values = true := by
  decide +kernel
theorem c290t_closed : every (GhostNGram.checkLocal c290M c290S 1) c290t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c290tl c290tr (by decide +kernel) c290tl_closed c290tr_closed
noncomputable def c290 : VerifiedNonhalting4 := ⟨c290M,
  GhostNGram.check_neverHalts c290M c290S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c290t_closed)⟩
noncomputable def c291M : Machine 4 := unpackMachine4 1032199267
noncomputable def c291tll : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 11 0x74000002d45825e75000000b516093d02400002de2c0000180002cb5121025e60000b2d44840979d000000405000001c0000090140000000000000801e7501c000000200007409000000080001d02400002de2c
noncomputable def c291tlr : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 10 0x40979d0002d43504000060000b512354097980002d448d400001c000b50d410000000000021404979d4000000961d1d024f00b2d441b0f4093c02cb5106c4097a00000001404000740000009625
noncomputable def c291tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 1924895412332) c291tll c291tlr
noncomputable def c291trl : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 10 0x1d00002cb254800000002d43581e1d025e00000080b8f4097800000202e0000000000851c08000000b2d46c7021d025e00b2d46d84f4097802cb51b6125e7500000001c0800074000000090a
noncomputable def c291trr : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 10 0x25e61200000b2d4c01d058000000b0b79d4160000002c2c00184800002cb5324f4092cb51b3de8740978000015d821d025e00b50d61d8f4097802d4358760074092cb51b3de8f40978000015d82
noncomputable def c291tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 1163322884617324882) c291trl c291trr
noncomputable def c291t : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 750066529) c291tl c291tr
noncomputable def c291S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 4 6 0xb2d40002d40002cb00000b000002000000), (unpackWindows 14 4 6 0x3d025e1d025e40979d40979800001825e7504093d00001d03d024f1d024f24f409007409000007000000), c291t⟩
theorem c291tll_closed : every (GhostNGram.checkLocal c291M c291S 3) c291tll.values = true := by
  decide +kernel
theorem c291tlr_closed : every (GhostNGram.checkLocal c291M c291S 3) c291tlr.values = true := by
  decide +kernel
theorem c291tl_closed : every (GhostNGram.checkLocal c291M c291S 3) c291tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 1924895412332) c291tll c291tlr (by decide +kernel) c291tll_closed c291tlr_closed
theorem c291trl_closed : every (GhostNGram.checkLocal c291M c291S 3) c291trl.values = true := by
  decide +kernel
theorem c291trr_closed : every (GhostNGram.checkLocal c291M c291S 3) c291trr.values = true := by
  decide +kernel
theorem c291tr_closed : every (GhostNGram.checkLocal c291M c291S 3) c291tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 1163322884617324882) c291trl c291trr (by decide +kernel) c291trl_closed c291trr_closed
theorem c291t_closed : every (GhostNGram.checkLocal c291M c291S 3) c291t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 750066529) c291tl c291tr (by decide +kernel) c291tl_closed c291tr_closed
noncomputable def c291 : VerifiedNonhalting4 := ⟨c291M,
  GhostNGram.check_neverHalts c291M c291S 3
    (ghost_check_of_parts _ _ _ (by decide +kernel) c291t_closed)⟩
noncomputable def c292M : Machine 4 := unpackMachine4 1054599267
noncomputable def c292tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xcc033300c0c00c30330c0ccc033f00000033000cf00000c0
noncomputable def c292tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x330cccc33300c0f0333c0c33f033fc000f00c3c0ccf00300c
noncomputable def c292tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212160) c292tlll c292tllr
noncomputable def c292tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3100cc73cccccf333fcccc3300ccccfc3000cc30330cccc
noncomputable def c292tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc032330c8030d30c34cf0dcfcc4c00dcccc40f310fcc4cc0d
noncomputable def c292tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13105) c292tlrl c292tlrr
noncomputable def c292tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16140) c292tll c292tlr
noncomputable def c292trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc00e03038cff20003b000e033c8ccf233cc800f2303c8c3f2
noncomputable def c292trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xccce30f38cf0e303380cce30c380f0e33038030ec0c3b0f0e
noncomputable def c292trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 199694) c292trll c292trlr
noncomputable def c292trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33c3300ccf0c33330cc3c330c0cf3033000cf0033300cc0c33
noncomputable def c292trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x303f3c3fcf00f3033cf0cf30fccf3f330cccf3333c3ccc00f3
noncomputable def c292trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197427) c292trrl c292trrr
noncomputable def c292tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53198) c292trl c292trr
noncomputable def c292t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49970) c292tl c292tr
noncomputable def c292S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 4 3 2 0xcc3300), c292t⟩
theorem c292tlll_closed : every (GhostNGram.checkLocal c292M c292S 2) c292tlll.values = true := by
  decide +kernel
theorem c292tllr_closed : every (GhostNGram.checkLocal c292M c292S 2) c292tllr.values = true := by
  decide +kernel
theorem c292tll_closed : every (GhostNGram.checkLocal c292M c292S 2) c292tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212160) c292tlll c292tllr (by decide +kernel) c292tlll_closed c292tllr_closed
theorem c292tlrl_closed : every (GhostNGram.checkLocal c292M c292S 2) c292tlrl.values = true := by
  decide +kernel
theorem c292tlrr_closed : every (GhostNGram.checkLocal c292M c292S 2) c292tlrr.values = true := by
  decide +kernel
theorem c292tlr_closed : every (GhostNGram.checkLocal c292M c292S 2) c292tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13105) c292tlrl c292tlrr (by decide +kernel) c292tlrl_closed c292tlrr_closed
theorem c292tl_closed : every (GhostNGram.checkLocal c292M c292S 2) c292tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16140) c292tll c292tlr (by decide +kernel) c292tll_closed c292tlr_closed
theorem c292trll_closed : every (GhostNGram.checkLocal c292M c292S 2) c292trll.values = true := by
  decide +kernel
theorem c292trlr_closed : every (GhostNGram.checkLocal c292M c292S 2) c292trlr.values = true := by
  decide +kernel
theorem c292trl_closed : every (GhostNGram.checkLocal c292M c292S 2) c292trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 199694) c292trll c292trlr (by decide +kernel) c292trll_closed c292trlr_closed
theorem c292trrl_closed : every (GhostNGram.checkLocal c292M c292S 2) c292trrl.values = true := by
  decide +kernel
theorem c292trrr_closed : every (GhostNGram.checkLocal c292M c292S 2) c292trrr.values = true := by
  decide +kernel
theorem c292trr_closed : every (GhostNGram.checkLocal c292M c292S 2) c292trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197427) c292trrl c292trrr (by decide +kernel) c292trrl_closed c292trrr_closed
theorem c292tr_closed : every (GhostNGram.checkLocal c292M c292S 2) c292tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53198) c292trl c292trr (by decide +kernel) c292trl_closed c292trr_closed
theorem c292t_closed : every (GhostNGram.checkLocal c292M c292S 2) c292t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49970) c292tl c292tr (by decide +kernel) c292tl_closed c292tr_closed
noncomputable def c292 : VerifiedNonhalting4 := ⟨c292M,
  GhostNGram.check_neverHalts c292M c292S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c292t_closed)⟩
noncomputable def c293M : Machine 4 := unpackMachine4 1080199267
noncomputable def c293tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33f103fc400310ccc403f10c03033cc000033000303003fcc
noncomputable def c293tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xcffec00ccccfe30ff80ffe03fc8c0fe30034c032003c80cfe
noncomputable def c293t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16369) c293tl c293tr
noncomputable def c293S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3300), (unpackWindows 3 3 2 0x3300), c293t⟩
theorem c293tl_closed : every (GhostNGram.checkLocal c293M c293S 2) c293tl.values = true := by
  decide +kernel
theorem c293tr_closed : every (GhostNGram.checkLocal c293M c293S 2) c293tr.values = true := by
  decide +kernel
theorem c293t_closed : every (GhostNGram.checkLocal c293M c293S 2) c293t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16369) c293tl c293tr (by decide +kernel) c293tl_closed c293tr_closed
noncomputable def c293 : VerifiedNonhalting4 := ⟨c293M,
  GhostNGram.check_neverHalts c293M c293S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c293t_closed)⟩
noncomputable def c294M : Machine 4 := unpackMachine4 1086599267
noncomputable def c294tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xf3330cccf3303f0c0cc33330ccfc30300c0ff033fc003f000000cc000c0c033f03300c
noncomputable def c294tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x303c8c032003c80f0dcfcc4c00d33c340f310ccc73331cff3333cc03f30cfcc000c43f31
noncomputable def c294tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50124) c294tll c294tlr
noncomputable def c294trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3ffb03fe30ff8ccfe033fb0cfe00ffb00fe33cf800fe300f8ccf230fc8cff230cf8c0fe
noncomputable def c294trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xcffcccff30ffcc0ff30cfcf33f3c3fcf03f3cf3cc03f3cc3cccffec00cc30f30f3ccc3f3
noncomputable def c294tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 200702) c294trl c294trr
noncomputable def c294t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3314) c294tl c294tr
noncomputable def c294S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 4 3 2 0xcc3300), c294t⟩
theorem c294tll_closed : every (GhostNGram.checkLocal c294M c294S 2) c294tll.values = true := by
  decide +kernel
theorem c294tlr_closed : every (GhostNGram.checkLocal c294M c294S 2) c294tlr.values = true := by
  decide +kernel
theorem c294tl_closed : every (GhostNGram.checkLocal c294M c294S 2) c294tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50124) c294tll c294tlr (by decide +kernel) c294tll_closed c294tlr_closed
theorem c294trl_closed : every (GhostNGram.checkLocal c294M c294S 2) c294trl.values = true := by
  decide +kernel
theorem c294trr_closed : every (GhostNGram.checkLocal c294M c294S 2) c294trr.values = true := by
  decide +kernel
theorem c294tr_closed : every (GhostNGram.checkLocal c294M c294S 2) c294tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 200702) c294trl c294trr (by decide +kernel) c294trl_closed c294trr_closed
theorem c294t_closed : every (GhostNGram.checkLocal c294M c294S 2) c294t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3314) c294tl c294tr (by decide +kernel) c294tl_closed c294tr_closed
noncomputable def c294 : VerifiedNonhalting4 := ⟨c294M,
  GhostNGram.check_neverHalts c294M c294S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c294t_closed)⟩
noncomputable def c295M : Machine 4 := unpackMachine4 1096199267
noncomputable def c295tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30f10034031c0c40f1f030ccc0000c003033ccc
noncomputable def c295tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x300e00cf3f23fcbff233cbcf2c0c80f2c3c83f2
noncomputable def c295t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12301) c295tl c295tr
noncomputable def c295S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c295t⟩
theorem c295tl_closed : every (GhostNGram.checkLocal c295M c295S 1) c295tl.values = true := by
  decide +kernel
theorem c295tr_closed : every (GhostNGram.checkLocal c295M c295S 1) c295tr.values = true := by
  decide +kernel
theorem c295t_closed : every (GhostNGram.checkLocal c295M c295S 1) c295t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12301) c295tl c295tr (by decide +kernel) c295tl_closed c295tr_closed
noncomputable def c295 : VerifiedNonhalting4 := ⟨c295M,
  GhostNGram.check_neverHalts c295M c295S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c295t_closed)⟩
noncomputable def c296M : Machine 4 := unpackMachine4 1102599267
noncomputable def c296tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30f10034031c0c40f1f030ccc0000c003033ccc
noncomputable def c296tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x300e00cf3f23fcbff233cbcf2c0c80f2c3c83f2
noncomputable def c296t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12301) c296tl c296tr
noncomputable def c296S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c296t⟩
theorem c296tl_closed : every (GhostNGram.checkLocal c296M c296S 1) c296tl.values = true := by
  decide +kernel
theorem c296tr_closed : every (GhostNGram.checkLocal c296M c296S 1) c296tr.values = true := by
  decide +kernel
theorem c296t_closed : every (GhostNGram.checkLocal c296M c296S 1) c296t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12301) c296tl c296tr (by decide +kernel) c296tl_closed c296tr_closed
noncomputable def c296 : VerifiedNonhalting4 := ⟨c296M,
  GhostNGram.check_neverHalts c296M c296S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c296t_closed)⟩
noncomputable def c297M : Machine 4 := unpackMachine4 3777799267
noncomputable def c297tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30f2c0c80f20f340cdc3373cd0034031c0c4c0c0000c00f03300d
noncomputable def c297tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f3ffcf0f3c00f033f3cf3fcc3f3cfcc0f3f3c8033c3cfff3
noncomputable def c297t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c297tl c297tr
noncomputable def c297S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c297t⟩
theorem c297tl_closed : every (GhostNGram.checkLocal c297M c297S 1) c297tl.values = true := by
  decide +kernel
theorem c297tr_closed : every (GhostNGram.checkLocal c297M c297S 1) c297tr.values = true := by
  decide +kernel
theorem c297t_closed : every (GhostNGram.checkLocal c297M c297S 1) c297t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c297tl c297tr (by decide +kernel) c297tl_closed c297tr_closed
noncomputable def c297 : VerifiedNonhalting4 := ⟨c297M,
  GhostNGram.check_neverHalts c297M c297S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c297t_closed)⟩
noncomputable def c298M : Machine 4 := unpackMachine4 8897799267
noncomputable def c298tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x33034cf0d030c43c0c000c4c00dcff033f00ccf033c0000003300003c00300c
noncomputable def c298tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xffcc0fcfc3fcf03f30cfcccff3303cf0c33c3ccc00f2330c8cf32c00ccccf3
noncomputable def c298t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49202) c298tl c298tr
noncomputable def c298S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 3 3 2 0x3300), c298t⟩
theorem c298tl_closed : every (GhostNGram.checkLocal c298M c298S 2) c298tl.values = true := by
  decide +kernel
theorem c298tr_closed : every (GhostNGram.checkLocal c298M c298S 2) c298tr.values = true := by
  decide +kernel
theorem c298t_closed : every (GhostNGram.checkLocal c298M c298S 2) c298t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49202) c298tl c298tr (by decide +kernel) c298tl_closed c298tr_closed
noncomputable def c298 : VerifiedNonhalting4 := ⟨c298M,
  GhostNGram.check_neverHalts c298M c298S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c298t_closed)⟩
noncomputable def c299M : Machine 4 := unpackMachine4 11457799267
noncomputable def c299tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c340031300343fc00000330000cf00300c
noncomputable def c299tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3f3c33f303fccc0f303cc800f2c00cc03f3
noncomputable def c299t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49202) c299tl c299tr
noncomputable def c299S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c299t⟩
theorem c299tl_closed : every (GhostNGram.checkLocal c299M c299S 2) c299tl.values = true := by
  decide +kernel
theorem c299tr_closed : every (GhostNGram.checkLocal c299M c299S 2) c299tr.values = true := by
  decide +kernel
theorem c299t_closed : every (GhostNGram.checkLocal c299M c299S 2) c299t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49202) c299tl c299tr (by decide +kernel) c299tl_closed c299tr_closed
noncomputable def c299 : VerifiedNonhalting4 := ⟨c299M,
  GhostNGram.check_neverHalts c299M c299S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c299t_closed)⟩
noncomputable def c300M : Machine 4 := unpackMachine4 1815267
noncomputable def c300t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf200034c00d300c8300c000003000cc0000031
noncomputable def c300S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c300t⟩
theorem c300t_closed : every (GhostNGram.checkLocal c300M c300S 2) c300t.values = true := by
  decide +kernel
noncomputable def c300 : VerifiedNonhalting4 := ⟨c300M,
  GhostNGram.check_neverHalts c300M c300S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c300t_closed)⟩
noncomputable def c301M : Machine 4 := unpackMachine4 20494623267
noncomputable def c301tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c33cc03033c0c03030c00000c003c00cc0
noncomputable def c301tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xdccc4f31fcc7c3100c703130c4331
noncomputable def c301tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16140) c301tll c301tlr
noncomputable def c301trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3cb032ccc80f2cc34f0d3037c0d0c37f0d
noncomputable def c301trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x333f00ff03f0cfcccef3c80cec33bcce
noncomputable def c301tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c301trl c301trr
noncomputable def c301t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12301) c301tl c301tr
noncomputable def c301S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c301t⟩
theorem c301tll_closed : every (GhostNGram.checkLocal c301M c301S 1) c301tll.values = true := by
  decide +kernel
theorem c301tlr_closed : every (GhostNGram.checkLocal c301M c301S 1) c301tlr.values = true := by
  decide +kernel
theorem c301tl_closed : every (GhostNGram.checkLocal c301M c301S 1) c301tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16140) c301tll c301tlr (by decide +kernel) c301tll_closed c301tlr_closed
theorem c301trl_closed : every (GhostNGram.checkLocal c301M c301S 1) c301trl.values = true := by
  decide +kernel
theorem c301trr_closed : every (GhostNGram.checkLocal c301M c301S 1) c301trr.values = true := by
  decide +kernel
theorem c301tr_closed : every (GhostNGram.checkLocal c301M c301S 1) c301tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c301trl c301trr (by decide +kernel) c301trl_closed c301trr_closed
theorem c301t_closed : every (GhostNGram.checkLocal c301M c301S 1) c301t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12301) c301tl c301tr (by decide +kernel) c301tl_closed c301tr_closed
noncomputable def c301 : VerifiedNonhalting4 := ⟨c301M,
  GhostNGram.check_neverHalts c301M c301S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c301t_closed)⟩
noncomputable def c302M : Machine 4 := unpackMachine4 94623267
noncomputable def c302tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcc0c40331000c4330cccc3030310c0300cc03330000c000003300030303300c
noncomputable def c302tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcc0f330333338c0ce033380303333c8c0f2033c8c032cccc4c00d003c800ce
noncomputable def c302t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13105) c302tl c302tr
noncomputable def c302S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c302t⟩
theorem c302tl_closed : every (GhostNGram.checkLocal c302M c302S 2) c302tl.values = true := by
  decide +kernel
theorem c302tr_closed : every (GhostNGram.checkLocal c302M c302S 2) c302tr.values = true := by
  decide +kernel
theorem c302t_closed : every (GhostNGram.checkLocal c302M c302S 2) c302t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13105) c302tl c302tr (by decide +kernel) c302tl_closed c302tr_closed
noncomputable def c302 : VerifiedNonhalting4 := ⟨c302M,
  GhostNGram.check_neverHalts c302M c302S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c302t_closed)⟩
noncomputable def c303M : Machine 4 := unpackMachine4 222623267
noncomputable def c303t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc0cc032003c800ce000c430310000330000c030c00d
noncomputable def c303S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0x3300), c303t⟩
theorem c303t_closed : every (GhostNGram.checkLocal c303M c303S 2) c303t.values = true := by
  decide +kernel
noncomputable def c303 : VerifiedNonhalting4 := ⟨c303M,
  GhostNGram.check_neverHalts c303M c303S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c303t_closed)⟩
noncomputable def c304M : Machine 4 := unpackMachine4 414623267
noncomputable def c304tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc0c4300c0f0300031cf00333000000330000300330c0
noncomputable def c304tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30330cc800f200338c03230034cc0d30c34cc32
noncomputable def c304t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15409) c304tl c304tr
noncomputable def c304S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xccc00), (unpackWindows 3 3 2 0x3300), c304t⟩
theorem c304tl_closed : every (GhostNGram.checkLocal c304M c304S 2) c304tl.values = true := by
  decide +kernel
theorem c304tr_closed : every (GhostNGram.checkLocal c304M c304S 2) c304tr.values = true := by
  decide +kernel
theorem c304t_closed : every (GhostNGram.checkLocal c304M c304S 2) c304t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15409) c304tl c304tr (by decide +kernel) c304tl_closed c304tr_closed
noncomputable def c304 : VerifiedNonhalting4 := ⟨c304M,
  GhostNGram.check_neverHalts c304M c304S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c304t_closed)⟩
noncomputable def c305M : Machine 4 := unpackMachine4 478623267
noncomputable def c305tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x30c43c0c000c43031ccc0330c0000033000cf000300c
noncomputable def c305tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30330cc800f200338c03230034cc0d30c34cc32
noncomputable def c305t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15409) c305tl c305tr
noncomputable def c305S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xccc00), (unpackWindows 3 3 2 0x3300), c305t⟩
theorem c305tl_closed : every (GhostNGram.checkLocal c305M c305S 2) c305tl.values = true := by
  decide +kernel
theorem c305tr_closed : every (GhostNGram.checkLocal c305M c305S 2) c305tr.values = true := by
  decide +kernel
theorem c305t_closed : every (GhostNGram.checkLocal c305M c305S 2) c305t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15409) c305tl c305tr (by decide +kernel) c305tl_closed c305tr_closed
noncomputable def c305 : VerifiedNonhalting4 := ⟨c305M,
  GhostNGram.check_neverHalts c305M c305S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c305t_closed)⟩
noncomputable def c306M : Machine 4 := unpackMachine4 542623267
noncomputable def c306tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30310f0c4300c0f03000310cc033300000033000cf00330c0
noncomputable def c306tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc0cc332003c800ce300c80c3203034cc0d30c34cc32
noncomputable def c306t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49165) c306tl c306tr
noncomputable def c306S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xccc00), (unpackWindows 3 3 2 0x3300), c306t⟩
theorem c306tl_closed : every (GhostNGram.checkLocal c306M c306S 2) c306tl.values = true := by
  decide +kernel
theorem c306tr_closed : every (GhostNGram.checkLocal c306M c306S 2) c306tr.values = true := by
  decide +kernel
theorem c306t_closed : every (GhostNGram.checkLocal c306M c306S 2) c306t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49165) c306tl c306tr (by decide +kernel) c306tl_closed c306tr_closed
noncomputable def c306 : VerifiedNonhalting4 := ⟨c306M,
  GhostNGram.check_neverHalts c306M c306S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c306t_closed)⟩
noncomputable def c307M : Machine 4 := unpackMachine4 606623267
noncomputable def c307tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf0c43c0c000c43031ccc0330c0000033000cf000300c
noncomputable def c307tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc0c00ce0000c0c03330c8c33233034c30d300c800f2
noncomputable def c307t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49165) c307tl c307tr
noncomputable def c307S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xccc00), (unpackWindows 3 3 2 0x3300), c307t⟩
theorem c307tl_closed : every (GhostNGram.checkLocal c307M c307S 2) c307tl.values = true := by
  decide +kernel
theorem c307tr_closed : every (GhostNGram.checkLocal c307M c307S 2) c307tr.values = true := by
  decide +kernel
theorem c307t_closed : every (GhostNGram.checkLocal c307M c307S 2) c307t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49165) c307tl c307tr (by decide +kernel) c307tl_closed c307tr_closed
noncomputable def c307 : VerifiedNonhalting4 := ⟨c307M,
  GhostNGram.check_neverHalts c307M c307S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c307t_closed)⟩
noncomputable def c308M : Machine 4 := unpackMachine4 734623267
noncomputable def c308tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3031030c4300c0f0300031ccc0030c0000033000cf00330c0
noncomputable def c308tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcccc332003c800ce30c34c03230034cc0d00c34cc32
noncomputable def c308t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15409) c308tl c308tr
noncomputable def c308S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xccc00), (unpackWindows 3 3 2 0x3300), c308t⟩
theorem c308tl_closed : every (GhostNGram.checkLocal c308M c308S 2) c308tl.values = true := by
  decide +kernel
theorem c308tr_closed : every (GhostNGram.checkLocal c308M c308S 2) c308tr.values = true := by
  decide +kernel
theorem c308t_closed : every (GhostNGram.checkLocal c308M c308S 2) c308t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15409) c308tl c308tr (by decide +kernel) c308tl_closed c308tr_closed
noncomputable def c308 : VerifiedNonhalting4 := ⟨c308M,
  GhostNGram.check_neverHalts c308M c308S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c308t_closed)⟩
noncomputable def c309M : Machine 4 := unpackMachine4 798623267
noncomputable def c309t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3ccc0fce00ccc00ce300c800f200f383ff10c3c433f1000c40000cc000300c0c0c4c00d
noncomputable def c309S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c309t⟩
theorem c309t_closed : every (GhostNGram.checkLocal c309M c309S 2) c309t.values = true := by
  decide +kernel
noncomputable def c309 : VerifiedNonhalting4 := ⟨c309M,
  GhostNGram.check_neverHalts c309M c309S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c309t_closed)⟩
noncomputable def c310M : Machine 4 := unpackMachine4 1054623267
noncomputable def c310tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x300ccc03330c0033033cc0ccc0000c0000033000cf00030c0
noncomputable def c310tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf0c43031cc0c40c3103330cccccf030330cccc300031
noncomputable def c310tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15372) c310tll c310tlr
noncomputable def c310trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x303c8cc3230cc800f200c34c30d00cc4c00d33034c032
noncomputable def c310trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xccccccc3300ccc333300338c0ce333c8030ec0c380c33
noncomputable def c310tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3314) c310trl c310trr
noncomputable def c310t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212017) c310tl c310tr
noncomputable def c310S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 4 3 2 0xcc3300), c310t⟩
theorem c310tll_closed : every (GhostNGram.checkLocal c310M c310S 2) c310tll.values = true := by
  decide +kernel
theorem c310tlr_closed : every (GhostNGram.checkLocal c310M c310S 2) c310tlr.values = true := by
  decide +kernel
theorem c310tl_closed : every (GhostNGram.checkLocal c310M c310S 2) c310tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15372) c310tll c310tlr (by decide +kernel) c310tll_closed c310tlr_closed
theorem c310trl_closed : every (GhostNGram.checkLocal c310M c310S 2) c310trl.values = true := by
  decide +kernel
theorem c310trr_closed : every (GhostNGram.checkLocal c310M c310S 2) c310trr.values = true := by
  decide +kernel
theorem c310tr_closed : every (GhostNGram.checkLocal c310M c310S 2) c310tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3314) c310trl c310trr (by decide +kernel) c310trl_closed c310trr_closed
theorem c310t_closed : every (GhostNGram.checkLocal c310M c310S 2) c310t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212017) c310tl c310tr (by decide +kernel) c310tl_closed c310tr_closed
noncomputable def c310 : VerifiedNonhalting4 := ⟨c310M,
  GhostNGram.check_neverHalts c310M c310S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c310t_closed)⟩
noncomputable def c311M : Machine 4 := unpackMachine4 1118623267
noncomputable def c311tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3330c0c3333c0ccc0303c0c0cc3330c0cf3033c00000033000ccc00300c
noncomputable def c311tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x33034c30dcccc40cf1300373c3100cc73031000c430310f0c43331
noncomputable def c311tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15564) c311tll c311tlr
noncomputable def c311trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfc8c00e303c80cf2333c8cc3230cc8cccd303340ccd300c800f2
noncomputable def c311trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcccf33330f0cf3c3300cccccce0c0ccc0ce30c3800ce0333b3033
noncomputable def c311tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52238) c311trl c311trr
noncomputable def c311t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 205) c311tl c311tr
noncomputable def c311S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 4 3 2 0xcc3300), c311t⟩
theorem c311tll_closed : every (GhostNGram.checkLocal c311M c311S 2) c311tll.values = true := by
  decide +kernel
theorem c311tlr_closed : every (GhostNGram.checkLocal c311M c311S 2) c311tlr.values = true := by
  decide +kernel
theorem c311tl_closed : every (GhostNGram.checkLocal c311M c311S 2) c311tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15564) c311tll c311tlr (by decide +kernel) c311tll_closed c311tlr_closed
theorem c311trl_closed : every (GhostNGram.checkLocal c311M c311S 2) c311trl.values = true := by
  decide +kernel
theorem c311trr_closed : every (GhostNGram.checkLocal c311M c311S 2) c311trr.values = true := by
  decide +kernel
theorem c311tr_closed : every (GhostNGram.checkLocal c311M c311S 2) c311tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52238) c311trl c311trr (by decide +kernel) c311trl_closed c311trr_closed
theorem c311t_closed : every (GhostNGram.checkLocal c311M c311S 2) c311t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 205) c311tl c311tr (by decide +kernel) c311tl_closed c311tr_closed
noncomputable def c311 : VerifiedNonhalting4 := ⟨c311M,
  GhostNGram.check_neverHalts c311M c311S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c311t_closed)⟩
noncomputable def c312M : Machine 4 := unpackMachine4 1182623267
noncomputable def c312tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc00d300c800310c0c73031cc030330c0000330000c033330c
noncomputable def c312tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcccccccce00ccc333300338c0ce303c80cf2333c80cce
noncomputable def c312t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 242) c312tl c312tr
noncomputable def c312S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c312t⟩
theorem c312tl_closed : every (GhostNGram.checkLocal c312M c312S 2) c312tl.values = true := by
  decide +kernel
theorem c312tr_closed : every (GhostNGram.checkLocal c312M c312S 2) c312tr.values = true := by
  decide +kernel
theorem c312t_closed : every (GhostNGram.checkLocal c312M c312S 2) c312t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 242) c312tl c312tr (by decide +kernel) c312tl_closed c312tr_closed
noncomputable def c312 : VerifiedNonhalting4 := ⟨c312M,
  GhostNGram.check_neverHalts c312M c312S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c312t_closed)⟩
noncomputable def c313M : Machine 4 := unpackMachine4 1246623267
noncomputable def c313t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f303fcc0333003c800ce033cc303130034300c000033000000c4c032
noncomputable def c313S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3300), (unpackWindows 3 3 2 0x3300), c313t⟩
theorem c313t_closed : every (GhostNGram.checkLocal c313M c313S 2) c313t.values = true := by
  decide +kernel
noncomputable def c313 : VerifiedNonhalting4 := ⟨c313M,
  GhostNGram.check_neverHalts c313M c313S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c313t_closed)⟩
noncomputable def c314M : Machine 4 := unpackMachine4 21806623267
noncomputable def c314tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0c4f0cfc300313300c0c0000c003c03c0c
noncomputable def c314tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3700d3037c0d3cc7f31f0c4331ccc400d
noncomputable def c314tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3121) c314tll c314tlr
noncomputable def c314trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3cb032ccc80f2c334ccd3c37f0d0337ccd
noncomputable def c314trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3f30ffc3f3cfccfef3c80fec3fbcfe
noncomputable def c314tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c314trl c314trr
noncomputable def c314t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13069) c314tl c314tr
noncomputable def c314S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c314t⟩
theorem c314tll_closed : every (GhostNGram.checkLocal c314M c314S 1) c314tll.values = true := by
  decide +kernel
theorem c314tlr_closed : every (GhostNGram.checkLocal c314M c314S 1) c314tlr.values = true := by
  decide +kernel
theorem c314tl_closed : every (GhostNGram.checkLocal c314M c314S 1) c314tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3121) c314tll c314tlr (by decide +kernel) c314tll_closed c314tlr_closed
theorem c314trl_closed : every (GhostNGram.checkLocal c314M c314S 1) c314trl.values = true := by
  decide +kernel
theorem c314trr_closed : every (GhostNGram.checkLocal c314M c314S 1) c314trr.values = true := by
  decide +kernel
theorem c314tr_closed : every (GhostNGram.checkLocal c314M c314S 1) c314tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c314trl c314trr (by decide +kernel) c314trl_closed c314trr_closed
theorem c314t_closed : every (GhostNGram.checkLocal c314M c314S 1) c314t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13069) c314tl c314tr (by decide +kernel) c314tl_closed c314tr_closed
noncomputable def c314 : VerifiedNonhalting4 := ⟨c314M,
  GhostNGram.check_neverHalts c314M c314S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c314t_closed)⟩
noncomputable def c315M : Machine 4 := unpackMachine4 126623267
noncomputable def c315tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc0c400cc000c4000c000003000cc000300c
noncomputable def c315tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf0c00fe0030c00f2300340032300c8003e
noncomputable def c315t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13) c315tl c315tr
noncomputable def c315S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0x3300), c315t⟩
theorem c315tl_closed : every (GhostNGram.checkLocal c315M c315S 2) c315tl.values = true := by
  decide +kernel
theorem c315tr_closed : every (GhostNGram.checkLocal c315M c315S 2) c315tr.values = true := by
  decide +kernel
theorem c315t_closed : every (GhostNGram.checkLocal c315M c315S 2) c315t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13) c315tl c315tr (by decide +kernel) c315tl_closed c315tr_closed
noncomputable def c315 : VerifiedNonhalting4 := ⟨c315M,
  GhostNGram.check_neverHalts c315M c315S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c315t_closed)⟩
noncomputable def c316M : Machine 4 := unpackMachine4 190623267
noncomputable def c316tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3003400cd0ccc7303100cc73331000c4330cccc30300c000033000cc0303031
noncomputable def c316tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcf0f33c3333f8c0fe033f803c3333c8c0f2033c8c03203334cccd003c800fe
noncomputable def c316t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49357) c316tl c316tr
noncomputable def c316S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c316t⟩
theorem c316tl_closed : every (GhostNGram.checkLocal c316M c316S 2) c316tl.values = true := by
  decide +kernel
theorem c316tr_closed : every (GhostNGram.checkLocal c316M c316S 2) c316tr.values = true := by
  decide +kernel
theorem c316t_closed : every (GhostNGram.checkLocal c316M c316S 2) c316t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49357) c316tl c316tr (by decide +kernel) c316tl_closed c316tr_closed
noncomputable def c316 : VerifiedNonhalting4 := ⟨c316M,
  GhostNGram.check_neverHalts c316M c316S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c316t_closed)⟩
noncomputable def c317M : Machine 4 := unpackMachine4 254623267
noncomputable def c317t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf0cc032003c800fe000c430310000330000c030c00d
noncomputable def c317S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0x3300), c317t⟩
theorem c317t_closed : every (GhostNGram.checkLocal c317M c317S 2) c317t.values = true := by
  decide +kernel
noncomputable def c317 : VerifiedNonhalting4 := ⟨c317M,
  GhostNGram.check_neverHalts c317M c317S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c317t_closed)⟩
noncomputable def c318M : Machine 4 := unpackMachine4 446623267
noncomputable def c318tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc0c4300c0f030003103c033f00000033000cf00333c0
noncomputable def c318tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf0ccf32003c800fe33c34c0320f0c4c00d33034cc32
noncomputable def c318t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3121) c318tl c318tr
noncomputable def c318S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xf0fcc00), (unpackWindows 3 3 2 0x3300), c318t⟩
theorem c318tl_closed : every (GhostNGram.checkLocal c318M c318S 2) c318tl.values = true := by
  decide +kernel
theorem c318tr_closed : every (GhostNGram.checkLocal c318M c318S 2) c318tr.values = true := by
  decide +kernel
theorem c318t_closed : every (GhostNGram.checkLocal c318M c318S 2) c318t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3121) c318tl c318tr (by decide +kernel) c318tl_closed c318tr_closed
noncomputable def c318 : VerifiedNonhalting4 := ⟨c318M,
  GhostNGram.check_neverHalts c318M c318S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c318t_closed)⟩
noncomputable def c319M : Machine 4 := unpackMachine4 510623267
noncomputable def c319tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3c0ccf03333c00c033300cccc033f00000033000cf00330c0
noncomputable def c319tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x300343c31cf0c40f310c0c730310fc3330cc000c40c31
noncomputable def c319tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13068) c319tll c319tlr
noncomputable def c319trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x303c8c33233cc800f233c34c03200c34c30d03c34cc32
noncomputable def c319trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xccf0f30c300f0c33c3003f8c0fe30fc8c03e330f830c3
noncomputable def c319tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3314) c319trl c319trr
noncomputable def c319t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52237) c319tl c319tr
noncomputable def c319S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3c3f0cc00), (unpackWindows 4 3 2 0xcc3300), c319t⟩
theorem c319tll_closed : every (GhostNGram.checkLocal c319M c319S 2) c319tll.values = true := by
  decide +kernel
theorem c319tlr_closed : every (GhostNGram.checkLocal c319M c319S 2) c319tlr.values = true := by
  decide +kernel
theorem c319tl_closed : every (GhostNGram.checkLocal c319M c319S 2) c319tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13068) c319tll c319tlr (by decide +kernel) c319tll_closed c319tlr_closed
theorem c319trl_closed : every (GhostNGram.checkLocal c319M c319S 2) c319trl.values = true := by
  decide +kernel
theorem c319trr_closed : every (GhostNGram.checkLocal c319M c319S 2) c319trr.values = true := by
  decide +kernel
theorem c319tr_closed : every (GhostNGram.checkLocal c319M c319S 2) c319tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3314) c319trl c319trr (by decide +kernel) c319trl_closed c319trr_closed
theorem c319t_closed : every (GhostNGram.checkLocal c319M c319S 2) c319t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52237) c319tl c319tr (by decide +kernel) c319tl_closed c319tr_closed
noncomputable def c319 : VerifiedNonhalting4 := ⟨c319M,
  GhostNGram.check_neverHalts c319M c319S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c319t_closed)⟩
noncomputable def c320M : Machine 4 := unpackMachine4 574623267
noncomputable def c320tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3031030c4300c0f0300031cfc0033c0000033000cf00333c0
noncomputable def c320tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xfe00f0c0f3233cc800f233c34c03230034cc0d03c34cc32
noncomputable def c320t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15409) c320tl c320tr
noncomputable def c320S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xf0fcc00), (unpackWindows 3 3 2 0x3300), c320t⟩
theorem c320tl_closed : every (GhostNGram.checkLocal c320M c320S 2) c320tl.values = true := by
  decide +kernel
theorem c320tr_closed : every (GhostNGram.checkLocal c320M c320S 2) c320tr.values = true := by
  decide +kernel
theorem c320t_closed : every (GhostNGram.checkLocal c320M c320S 2) c320t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15409) c320tl c320tr (by decide +kernel) c320tl_closed c320tr_closed
noncomputable def c320 : VerifiedNonhalting4 := ⟨c320M,
  GhostNGram.check_neverHalts c320M c320S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c320t_closed)⟩
noncomputable def c321M : Machine 4 := unpackMachine4 638623267
noncomputable def c321tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3c31300343c0c000c43031cfc0333c0000033000cf000300c
noncomputable def c321tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf0c00030300c0f0333cc800f233c34c032330c800fe
noncomputable def c321t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52237) c321tl c321tr
noncomputable def c321S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xf0fcc00), (unpackWindows 3 3 2 0x3300), c321t⟩
theorem c321tl_closed : every (GhostNGram.checkLocal c321M c321S 2) c321tl.values = true := by
  decide +kernel
theorem c321tr_closed : every (GhostNGram.checkLocal c321M c321S 2) c321tr.values = true := by
  decide +kernel
theorem c321t_closed : every (GhostNGram.checkLocal c321M c321S 2) c321t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52237) c321tl c321tr (by decide +kernel) c321tl_closed c321tr_closed
noncomputable def c321 : VerifiedNonhalting4 := ⟨c321M,
  GhostNGram.check_neverHalts c321M c321S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c321t_closed)⟩
noncomputable def c322M : Machine 4 := unpackMachine4 830623267
noncomputable def c322tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc310f0c43c0c000c43031ccc0330c0000033000cf000300c
noncomputable def c322tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfccc332003c800fe0c334c03233034030d30c34cc32
noncomputable def c322t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49165) c322tl c322tr
noncomputable def c322S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xccc00), (unpackWindows 3 3 2 0x3300), c322t⟩
theorem c322tl_closed : every (GhostNGram.checkLocal c322M c322S 2) c322tl.values = true := by
  decide +kernel
theorem c322tr_closed : every (GhostNGram.checkLocal c322M c322S 2) c322tr.values = true := by
  decide +kernel
theorem c322t_closed : every (GhostNGram.checkLocal c322M c322S 2) c322t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49165) c322tl c322tr (by decide +kernel) c322tl_closed c322tr_closed
noncomputable def c322 : VerifiedNonhalting4 := ⟨c322M,
  GhostNGram.check_neverHalts c322M c322S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c322t_closed)⟩
noncomputable def c323M : Machine 4 := unpackMachine4 1086623267
noncomputable def c323tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf30c3cc0fc30300c0f03330cc0ff0333c003f033c00000033000cfc033fc0
noncomputable def c323tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xcc0d03c340f310f0c73c31300343031cc0c73fcc03f30cfcc000c40c31
noncomputable def c323tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209868) c323tll c323tlr
noncomputable def c323trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xffb03fec03f8cc3e003f8c0fe33fc80cf230fc8cf32300c8cc32003c8c03e
noncomputable def c323trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3ff3cffcc0ff30cfcf33f333fcf30f300fcccffe03ffb0ffe0c3ccc3f3
noncomputable def c323tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50174) c323trl c323trr
noncomputable def c323t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53005) c323tl c323tr
noncomputable def c323S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcf0fcc00), (unpackWindows 4 3 2 0xcc3300), c323t⟩
theorem c323tll_closed : every (GhostNGram.checkLocal c323M c323S 2) c323tll.values = true := by
  decide +kernel
theorem c323tlr_closed : every (GhostNGram.checkLocal c323M c323S 2) c323tlr.values = true := by
  decide +kernel
theorem c323tl_closed : every (GhostNGram.checkLocal c323M c323S 2) c323tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209868) c323tll c323tlr (by decide +kernel) c323tll_closed c323tlr_closed
theorem c323trl_closed : every (GhostNGram.checkLocal c323M c323S 2) c323trl.values = true := by
  decide +kernel
theorem c323trr_closed : every (GhostNGram.checkLocal c323M c323S 2) c323trr.values = true := by
  decide +kernel
theorem c323tr_closed : every (GhostNGram.checkLocal c323M c323S 2) c323tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50174) c323trl c323trr (by decide +kernel) c323trl_closed c323trr_closed
theorem c323t_closed : every (GhostNGram.checkLocal c323M c323S 2) c323t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53005) c323tl c323tr (by decide +kernel) c323tl_closed c323tr_closed
noncomputable def c323 : VerifiedNonhalting4 := ⟨c323M,
  GhostNGram.check_neverHalts c323M c323S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c323t_closed)⟩
noncomputable def c324M : Machine 4 := unpackMachine4 1150623267
noncomputable def c324tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33fcc000c433ccccf303fcc0fc3330cc0000330000c0333ccc
noncomputable def c324tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33f3403cd30f340fcdcfcc40ff1cc0c40f310fcc4c00d
noncomputable def c324tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12337) c324tll c324tlr
noncomputable def c324trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xcfe333f8cf3e003f8c0fe03fc8cff2003c80cf230fc8c03e
noncomputable def c324trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcffcc33f3ccfcc3ff30f3cf3cf333ff830f3cc3cc03f3
noncomputable def c324tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50174) c324trl c324trr
noncomputable def c324t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49202) c324tl c324tr
noncomputable def c324S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 4 3 2 0xcc3300), c324t⟩
theorem c324tll_closed : every (GhostNGram.checkLocal c324M c324S 2) c324tll.values = true := by
  decide +kernel
theorem c324tlr_closed : every (GhostNGram.checkLocal c324M c324S 2) c324tlr.values = true := by
  decide +kernel
theorem c324tl_closed : every (GhostNGram.checkLocal c324M c324S 2) c324tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12337) c324tll c324tlr (by decide +kernel) c324tll_closed c324tlr_closed
theorem c324trl_closed : every (GhostNGram.checkLocal c324M c324S 2) c324trl.values = true := by
  decide +kernel
theorem c324trr_closed : every (GhostNGram.checkLocal c324M c324S 2) c324trr.values = true := by
  decide +kernel
theorem c324tr_closed : every (GhostNGram.checkLocal c324M c324S 2) c324tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50174) c324trl c324trr (by decide +kernel) c324trl_closed c324trr_closed
theorem c324t_closed : every (GhostNGram.checkLocal c324M c324S 2) c324t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49202) c324tl c324tr (by decide +kernel) c324tl_closed c324tr_closed
noncomputable def c324 : VerifiedNonhalting4 := ⟨c324M,
  GhostNGram.check_neverHalts c324M c324S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c324t_closed)⟩
noncomputable def c325M : Machine 4 := unpackMachine4 1214623267
noncomputable def c325tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c8303130034c0320cf303fcc0000330000c0300031
noncomputable def c325tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3ff300fcc33f303fcc0ffe003f8c0fe30ff8cffe
noncomputable def c325t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4082) c325tl c325tr
noncomputable def c325S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c325t⟩
theorem c325tl_closed : every (GhostNGram.checkLocal c325M c325S 2) c325tl.values = true := by
  decide +kernel
theorem c325tr_closed : every (GhostNGram.checkLocal c325M c325S 2) c325tr.values = true := by
  decide +kernel
theorem c325t_closed : every (GhostNGram.checkLocal c325M c325S 2) c325t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4082) c325tl c325tr (by decide +kernel) c325tl_closed c325tr_closed
noncomputable def c325 : VerifiedNonhalting4 := ⟨c325M,
  GhostNGram.check_neverHalts c325M c325S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c325t_closed)⟩
noncomputable def c326M : Machine 4 := unpackMachine4 1278623267
noncomputable def c326t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f303fccc032003c800fe000c430310000330000c030c00d
noncomputable def c326S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c326t⟩
theorem c326t_closed : every (GhostNGram.checkLocal c326M c326S 2) c326t.values = true := by
  decide +kernel
noncomputable def c326 : VerifiedNonhalting4 := ⟨c326M,
  GhostNGram.check_neverHalts c326M c326S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c326t_closed)⟩
noncomputable def c327M : Machine 4 := unpackMachine4 78631267
noncomputable def c327tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf034032003700d3037c0c00c7c000000c003033031
noncomputable def c327tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf003c038c0ef038cf2f3c80f230cbc32c3c800e
noncomputable def c327t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c327tl c327tr
noncomputable def c327S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c327t⟩
theorem c327tl_closed : every (GhostNGram.checkLocal c327M c327S 1) c327tl.values = true := by
  decide +kernel
theorem c327tr_closed : every (GhostNGram.checkLocal c327M c327S 1) c327tr.values = true := by
  decide +kernel
theorem c327t_closed : every (GhostNGram.checkLocal c327M c327S 1) c327t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c327tl c327tr (by decide +kernel) c327tl_closed c327tr_closed
noncomputable def c327 : VerifiedNonhalting4 := ⟨c327M,
  GhostNGram.check_neverHalts c327M c327S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c327t_closed)⟩
noncomputable def c328M : Machine 4 := unpackMachine4 398631267
noncomputable def c328t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x380003300c83032003c8003130034f0000000330000c030300d
noncomputable def c328S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c328t⟩
theorem c328t_closed : every (GhostNGram.checkLocal c328M c328S 2) c328t.values = true := by
  decide +kernel
noncomputable def c328 : VerifiedNonhalting4 := ⟨c328M,
  GhostNGram.check_neverHalts c328M c328S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c328t_closed)⟩
noncomputable def c329M : Machine 4 := unpackMachine4 462631267
noncomputable def c329t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x380003300c83032003c8003130034f0000000330000c030300d
noncomputable def c329S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c329t⟩
theorem c329t_closed : every (GhostNGram.checkLocal c329M c329S 2) c329t.values = true := by
  decide +kernel
noncomputable def c329 : VerifiedNonhalting4 := ⟨c329M,
  GhostNGram.check_neverHalts c329M c329S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c329t_closed)⟩
noncomputable def c330M : Machine 4 := unpackMachine4 590631267
noncomputable def c330t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x380003300c83032003c8003130034f0000000330000c030300d
noncomputable def c330S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c330t⟩
theorem c330t_closed : every (GhostNGram.checkLocal c330M c330S 2) c330t.values = true := by
  decide +kernel
noncomputable def c330 : VerifiedNonhalting4 := ⟨c330M,
  GhostNGram.check_neverHalts c330M c330S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c330t_closed)⟩
noncomputable def c331M : Machine 4 := unpackMachine4 1102631267
noncomputable def c331tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x77804d86c7bde00261b0ef7800d86c7bde00361b0077800295800000000400f058000100000e000a050ef7800986c
noncomputable def c331tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x78004ddf17be000277c4ef8000ddf17be000377c40000a55de100000008a040780002b2d000e014acf4ef80009df1
noncomputable def c331tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 950360172) c331tll c331tlr
noncomputable def c331trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xef7813b7c23be0000b8d800380567c201de04edf09ef80000e2600012aece08078000058a0000295b079ef80000e36
noncomputable def c331trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xc0052adb7c38000120df0e000068b3c380009b2c00389bb7c201de06edf08ef781bb7c27bde06edf080780052e56
noncomputable def c331tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2128023369666) c331trl c331trr
noncomputable def c331t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 283522) c331tl c331tr
noncomputable def c331S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x2954029004d001a00240010000), (unpackWindows 8 3 5 0x7be077c00783def3bde03bc0038000), c331t⟩
theorem c331tll_closed : every (GhostNGram.checkLocal c331M c331S 2) c331tll.values = true := by
  decide +kernel
theorem c331tlr_closed : every (GhostNGram.checkLocal c331M c331S 2) c331tlr.values = true := by
  decide +kernel
theorem c331tl_closed : every (GhostNGram.checkLocal c331M c331S 2) c331tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 950360172) c331tll c331tlr (by decide +kernel) c331tll_closed c331tlr_closed
theorem c331trl_closed : every (GhostNGram.checkLocal c331M c331S 2) c331trl.values = true := by
  decide +kernel
theorem c331trr_closed : every (GhostNGram.checkLocal c331M c331S 2) c331trr.values = true := by
  decide +kernel
theorem c331tr_closed : every (GhostNGram.checkLocal c331M c331S 2) c331tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2128023369666) c331trl c331trr (by decide +kernel) c331trl_closed c331trr_closed
theorem c331t_closed : every (GhostNGram.checkLocal c331M c331S 2) c331t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 283522) c331tl c331tr (by decide +kernel) c331tl_closed c331tr_closed
noncomputable def c331 : VerifiedNonhalting4 := ⟨c331M,
  GhostNGram.check_neverHalts c331M c331S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c331t_closed)⟩
noncomputable def c332M : Machine 4 := unpackMachine4 1230631267
noncomputable def c332t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xff3003cc03f3000383032003c800330c034003130034f0000000330000c030c032
noncomputable def c332S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c332t⟩
theorem c332t_closed : every (GhostNGram.checkLocal c332M c332S 2) c332t.values = true := by
  decide +kernel
noncomputable def c332 : VerifiedNonhalting4 := ⟨c332M,
  GhostNGram.check_neverHalts c332M c332S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c332t_closed)⟩
noncomputable def c333M : Machine 4 := unpackMachine4 94631267
noncomputable def c333t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x380003300c83032003c8003130034f0000000330000c030300d
noncomputable def c333S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c333t⟩
theorem c333t_closed : every (GhostNGram.checkLocal c333M c333S 2) c333t.values = true := by
  decide +kernel
noncomputable def c333 : VerifiedNonhalting4 := ⟨c333M,
  GhostNGram.check_neverHalts c333M c333S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c333t_closed)⟩
noncomputable def c334M : Machine 4 := unpackMachine4 158631267
noncomputable def c334t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x380003300c83032003c8003130034f0000000330000c030300d
noncomputable def c334S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c334t⟩
theorem c334t_closed : every (GhostNGram.checkLocal c334M c334S 2) c334t.values = true := by
  decide +kernel
noncomputable def c334 : VerifiedNonhalting4 := ⟨c334M,
  GhostNGram.check_neverHalts c334M c334S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c334t_closed)⟩
noncomputable def c335M : Machine 4 := unpackMachine4 222631267
noncomputable def c335t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3003c8000e300c8300d000c8303200034300c000c730000000030003c000c00d
noncomputable def c335S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c335t⟩
theorem c335t_closed : every (GhostNGram.checkLocal c335M c335S 2) c335t.values = true := by
  decide +kernel
noncomputable def c335 : VerifiedNonhalting4 := ⟨c335M,
  GhostNGram.check_neverHalts c335M c335S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c335t_closed)⟩
noncomputable def c336M : Machine 4 := unpackMachine4 286631267
noncomputable def c336t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x380003300c83032003c8003130034f0000000330000c030300d
noncomputable def c336S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c336t⟩
theorem c336t_closed : every (GhostNGram.checkLocal c336M c336S 2) c336t.values = true := by
  decide +kernel
noncomputable def c336 : VerifiedNonhalting4 := ⟨c336M,
  GhostNGram.check_neverHalts c336M c336S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c336t_closed)⟩
noncomputable def c337M : Machine 4 := unpackMachine4 414631267
noncomputable def c337t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x380003300c83032003c8003130034f0000000330000c030300d
noncomputable def c337S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c337t⟩
theorem c337t_closed : every (GhostNGram.checkLocal c337M c337S 2) c337t.values = true := by
  decide +kernel
noncomputable def c337 : VerifiedNonhalting4 := ⟨c337M,
  GhostNGram.check_neverHalts c337M c337S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c337t_closed)⟩
noncomputable def c338M : Machine 4 := unpackMachine4 478631267
noncomputable def c338t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x380003300c83032003c8003130034f0000000330000c030300d
noncomputable def c338S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c338t⟩
theorem c338t_closed : every (GhostNGram.checkLocal c338M c338S 2) c338t.values = true := by
  decide +kernel
noncomputable def c338 : VerifiedNonhalting4 := ⟨c338M,
  GhostNGram.check_neverHalts c338M c338S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c338t_closed)⟩
noncomputable def c339M : Machine 4 := unpackMachine4 542631267
noncomputable def c339t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3003c8000e300c8300d000c8303200034300c000c730000000030003c000c00d
noncomputable def c339S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c339t⟩
theorem c339t_closed : every (GhostNGram.checkLocal c339M c339S 2) c339t.values = true := by
  decide +kernel
noncomputable def c339 : VerifiedNonhalting4 := ⟨c339M,
  GhostNGram.check_neverHalts c339M c339S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c339t_closed)⟩
noncomputable def c340M : Machine 4 := unpackMachine4 606631267
noncomputable def c340t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x380003300c83032003c8003130034f0000000330000c030300d
noncomputable def c340S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c340t⟩
theorem c340t_closed : every (GhostNGram.checkLocal c340M c340S 2) c340t.values = true := by
  decide +kernel
noncomputable def c340 : VerifiedNonhalting4 := ⟨c340M,
  GhostNGram.check_neverHalts c340M c340S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c340t_closed)⟩
noncomputable def c341M : Machine 4 := unpackMachine4 734631267
noncomputable def c341t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x33003c8000e300c8300d000c8303200034300c000c730000000030003c000c00d
noncomputable def c341S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c341t⟩
theorem c341t_closed : every (GhostNGram.checkLocal c341M c341S 2) c341t.values = true := by
  decide +kernel
noncomputable def c341 : VerifiedNonhalting4 := ⟨c341M,
  GhostNGram.check_neverHalts c341M c341S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c341t_closed)⟩
noncomputable def c342M : Machine 4 := unpackMachine4 798631267
noncomputable def c342tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3003430f10cfc43ff10c03000310000330003c0003031
noncomputable def c342tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3ccc0fce000cc03330003800ce300c83032003c803ce
noncomputable def c342t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12301) c342tl c342tr
noncomputable def c342S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c342t⟩
theorem c342tl_closed : every (GhostNGram.checkLocal c342M c342S 2) c342tl.values = true := by
  decide +kernel
theorem c342tr_closed : every (GhostNGram.checkLocal c342M c342S 2) c342tr.values = true := by
  decide +kernel
theorem c342t_closed : every (GhostNGram.checkLocal c342M c342S 2) c342t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12301) c342tl c342tr (by decide +kernel) c342tl_closed c342tr_closed
noncomputable def c342 : VerifiedNonhalting4 := ⟨c342M,
  GhostNGram.check_neverHalts c342M c342S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c342t_closed)⟩
noncomputable def c343M : Machine 4 := unpackMachine4 862631267
noncomputable def c343t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x380033300c83032003c8003130034f0000000330000c030300d
noncomputable def c343S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c343t⟩
theorem c343t_closed : every (GhostNGram.checkLocal c343M c343S 2) c343t.values = true := by
  decide +kernel
noncomputable def c343 : VerifiedNonhalting4 := ⟨c343M,
  GhostNGram.check_neverHalts c343M c343S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c343t_closed)⟩
noncomputable def c344M : Machine 4 := unpackMachine4 926631267
noncomputable def c344t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3f0330c0ccf033000383032003c800330c034003130034f0000000330000c030c032
noncomputable def c344S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 5 3 2 0x3f3c3300), c344t⟩
theorem c344t_closed : every (GhostNGram.checkLocal c344M c344S 2) c344t.values = true := by
  decide +kernel
noncomputable def c344 : VerifiedNonhalting4 := ⟨c344M,
  GhostNGram.check_neverHalts c344M c344S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c344t_closed)⟩
noncomputable def c345M : Machine 4 := unpackMachine4 1054631267
noncomputable def c345tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x30c0cc300f3000cc033300003003c00cf00330000000030003c000fc00
noncomputable def c345tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc037300d00cc4000d3003400cc303333c0ccc0303c0c0cc300031
noncomputable def c345tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12300) c345tll c345tlr
noncomputable def c345trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3c32cf0c80c320c0cb3032330c8c30d000cb3c0d330343c0d00c34c032
noncomputable def c345trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc0cf3033c30380033300cf000e300380cf2003c8c0f2000380c0e
noncomputable def c345tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49970) c345trl c345trr
noncomputable def c345t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3085) c345tl c345tr
noncomputable def c345S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xccc00), (unpackWindows 4 3 2 0xcc3300), c345t⟩
theorem c345tll_closed : every (GhostNGram.checkLocal c345M c345S 2) c345tll.values = true := by
  decide +kernel
theorem c345tlr_closed : every (GhostNGram.checkLocal c345M c345S 2) c345tlr.values = true := by
  decide +kernel
theorem c345tl_closed : every (GhostNGram.checkLocal c345M c345S 2) c345tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12300) c345tll c345tlr (by decide +kernel) c345tll_closed c345tlr_closed
theorem c345trl_closed : every (GhostNGram.checkLocal c345M c345S 2) c345trl.values = true := by
  decide +kernel
theorem c345trr_closed : every (GhostNGram.checkLocal c345M c345S 2) c345trr.values = true := by
  decide +kernel
theorem c345tr_closed : every (GhostNGram.checkLocal c345M c345S 2) c345tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49970) c345trl c345trr (by decide +kernel) c345trl_closed c345trr_closed
theorem c345t_closed : every (GhostNGram.checkLocal c345M c345S 2) c345t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3085) c345tl c345tr (by decide +kernel) c345tl_closed c345tr_closed
noncomputable def c345 : VerifiedNonhalting4 := ⟨c345M,
  GhostNGram.check_neverHalts c345M c345S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c345t_closed)⟩
noncomputable def c346M : Machine 4 := unpackMachine4 1118631267
noncomputable def c346tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3cc00fc000cc0333003c0003c00000003000cc0033c00
noncomputable def c346tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x300d003c4000d3003430cccc300300c0f0300031
noncomputable def c346tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12480) c346tll c346tlr
noncomputable def c346trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x330c8c0320c0c80c3230c3400cd330343c0d00c340032
noncomputable def c346trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x303330038cc0e000cc03f200cc8c332003c8000e
noncomputable def c346tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15410) c346trl c346trr
noncomputable def c346t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3085) c346tl c346tr
noncomputable def c346S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xccc00), (unpackWindows 3 3 2 0x3300), c346t⟩
theorem c346tll_closed : every (GhostNGram.checkLocal c346M c346S 2) c346tll.values = true := by
  decide +kernel
theorem c346tlr_closed : every (GhostNGram.checkLocal c346M c346S 2) c346tlr.values = true := by
  decide +kernel
theorem c346tl_closed : every (GhostNGram.checkLocal c346M c346S 2) c346tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12480) c346tll c346tlr (by decide +kernel) c346tll_closed c346tlr_closed
theorem c346trl_closed : every (GhostNGram.checkLocal c346M c346S 2) c346trl.values = true := by
  decide +kernel
theorem c346trr_closed : every (GhostNGram.checkLocal c346M c346S 2) c346trr.values = true := by
  decide +kernel
theorem c346tr_closed : every (GhostNGram.checkLocal c346M c346S 2) c346tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15410) c346trl c346trr (by decide +kernel) c346trl_closed c346trr_closed
theorem c346t_closed : every (GhostNGram.checkLocal c346M c346S 2) c346t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3085) c346tl c346tr (by decide +kernel) c346tl_closed c346tr_closed
noncomputable def c346 : VerifiedNonhalting4 := ⟨c346M,
  GhostNGram.check_neverHalts c346M c346S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c346t_closed)⟩
noncomputable def c347M : Machine 4 := unpackMachine4 1182631267
noncomputable def c347t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x380033300c83032003c8003130034f0000000330000c030300d
noncomputable def c347S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c347t⟩
theorem c347t_closed : every (GhostNGram.checkLocal c347M c347S 2) c347t.values = true := by
  decide +kernel
noncomputable def c347 : VerifiedNonhalting4 := ⟨c347M,
  GhostNGram.check_neverHalts c347M c347S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c347t_closed)⟩
noncomputable def c348M : Machine 4 := unpackMachine4 1246631267
noncomputable def c348t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xff3003cc03f3000383032003c800330c034003130034f0000000330000c030c032
noncomputable def c348S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c348t⟩
theorem c348t_closed : every (GhostNGram.checkLocal c348M c348S 2) c348t.values = true := by
  decide +kernel
noncomputable def c348 : VerifiedNonhalting4 := ⟨c348M,
  GhostNGram.check_neverHalts c348M c348S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c348t_closed)⟩
noncomputable def c349M : Machine 4 := unpackMachine4 126631267
noncomputable def c349t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x30c00f2000f8c0320c03400320c0c8000d0c03000313c00000000c003300000030c00d
noncomputable def c349S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c349t⟩
theorem c349t_closed : every (GhostNGram.checkLocal c349M c349S 2) c349t.values = true := by
  decide +kernel
noncomputable def c349 : VerifiedNonhalting4 := ⟨c349M,
  GhostNGram.check_neverHalts c349M c349S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c349t_closed)⟩
noncomputable def c350M : Machine 4 := unpackMachine4 190631267
noncomputable def c350t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xc3003c8003e300c8300d000c8303200034300c000c730000000030003c000c00d
noncomputable def c350S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c350t⟩
theorem c350t_closed : every (GhostNGram.checkLocal c350M c350S 2) c350t.values = true := by
  decide +kernel
noncomputable def c350 : VerifiedNonhalting4 := ⟨c350M,
  GhostNGram.check_neverHalts c350M c350S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c350t_closed)⟩
noncomputable def c351M : Machine 4 := unpackMachine4 254631267
noncomputable def c351t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf800c3300c83032003c8003130034f0000000330000c030300d
noncomputable def c351S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c351t⟩
theorem c351t_closed : every (GhostNGram.checkLocal c351M c351S 2) c351t.values = true := by
  decide +kernel
noncomputable def c351 : VerifiedNonhalting4 := ⟨c351M,
  GhostNGram.check_neverHalts c351M c351S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c351t_closed)⟩
noncomputable def c352M : Machine 4 := unpackMachine4 446631267
noncomputable def c352tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x31030c4300c3cc0330c00f030fc0000c00f000000033000cf0033300
noncomputable def c352tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf800c30f0c8c332003c8c0320c0c83c0d0c034cc0d30c34cc32
noncomputable def c352t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49165) c352tl c352tr
noncomputable def c352S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xccc00), (unpackWindows 3 3 2 0x3300), c352t⟩
theorem c352tl_closed : every (GhostNGram.checkLocal c352M c352S 2) c352tl.values = true := by
  decide +kernel
theorem c352tr_closed : every (GhostNGram.checkLocal c352M c352S 2) c352tr.values = true := by
  decide +kernel
theorem c352t_closed : every (GhostNGram.checkLocal c352M c352S 2) c352t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49165) c352tl c352tr (by decide +kernel) c352tl_closed c352tr_closed
noncomputable def c352 : VerifiedNonhalting4 := ⟨c352M,
  GhostNGram.check_neverHalts c352M c352S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c352t_closed)⟩
noncomputable def c353M : Machine 4 := unpackMachine4 510631267
noncomputable def c353tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf300cc300fc000cc0333003c0003c00000003000cc0033c00
noncomputable def c353tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcc034000d30034300d0cc300031cc0303c0ccf0300331
noncomputable def c353tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12300) c353tll c353tlr
noncomputable def c353trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc32330c8c0320c0cb303200c34c30d330343c0dcf0340032
noncomputable def c353trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcc30cc03e0030c30c3303c80cf2cf0c8c332003c8003e
noncomputable def c353tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15410) c353trl c353trr
noncomputable def c353t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3085) c353tl c353tr
noncomputable def c353S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xccc00), (unpackWindows 4 3 2 0xcc3300), c353t⟩
theorem c353tll_closed : every (GhostNGram.checkLocal c353M c353S 2) c353tll.values = true := by
  decide +kernel
theorem c353tlr_closed : every (GhostNGram.checkLocal c353M c353S 2) c353tlr.values = true := by
  decide +kernel
theorem c353tl_closed : every (GhostNGram.checkLocal c353M c353S 2) c353tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12300) c353tll c353tlr (by decide +kernel) c353tll_closed c353tlr_closed
theorem c353trl_closed : every (GhostNGram.checkLocal c353M c353S 2) c353trl.values = true := by
  decide +kernel
theorem c353trr_closed : every (GhostNGram.checkLocal c353M c353S 2) c353trr.values = true := by
  decide +kernel
theorem c353tr_closed : every (GhostNGram.checkLocal c353M c353S 2) c353tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15410) c353trl c353trr (by decide +kernel) c353trl_closed c353trr_closed
theorem c353t_closed : every (GhostNGram.checkLocal c353M c353S 2) c353t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3085) c353tl c353tr (by decide +kernel) c353tl_closed c353tr_closed
noncomputable def c353 : VerifiedNonhalting4 := ⟨c353M,
  GhostNGram.check_neverHalts c353M c353S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c353t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part076
