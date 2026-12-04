import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part175
noncomputable def c999M : Machine 4 := unpackMachine4 15973501217
noncomputable def c999tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x15e000e6c5f3780039b12be6000e0740005114415000a000e0766f9800381d000001c10540000e0828100008a20a05f3380001800000000060005380001800000000ca040004114415
noncomputable def c999tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x57c11444d7cdf0451134057807044d2be68a228f66f9a288a3d7cde01c1134af98e08a3d9be638228f5f37a2889b17cde38226c4057a2889b1000a38228f4002a288a3d
noncomputable def c999tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 23502817713) c999tll c999tlr
noncomputable def c999trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x9be74451688002806c7af000b4451688af9c1145a29be70451688af9d1145a29be601c168800280705a22be601c1688af9800038e7cdf4451134002800038e9be60000e38002c1145a2
noncomputable def c999trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x55a2886537cd68a2194c0558e086530156000d90df3580036437cd6382194c002d10c7af2be74431ebcaf9c10c7af9be601b1ebc002c10c7af9be70431ebe6f9d10c7af
noncomputable def c999tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 754169857967) c999trl c999trr
noncomputable def c999t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 23573120077) c999tl c999tr
noncomputable def c999S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x1445208a0070451038200018000), (unpackWindows 6 3 5 0x26f995f37cde02bc0028000), c999t⟩
theorem c999tll_closed : every (GhostNGram.checkLocal c999M c999S 2) c999tll.values = true := by
  decide +kernel
theorem c999tlr_closed : every (GhostNGram.checkLocal c999M c999S 2) c999tlr.values = true := by
  decide +kernel
theorem c999tl_closed : every (GhostNGram.checkLocal c999M c999S 2) c999tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 23502817713) c999tll c999tlr (by decide +kernel) c999tll_closed c999tlr_closed
theorem c999trl_closed : every (GhostNGram.checkLocal c999M c999S 2) c999trl.values = true := by
  decide +kernel
theorem c999trr_closed : every (GhostNGram.checkLocal c999M c999S 2) c999trr.values = true := by
  decide +kernel
theorem c999tr_closed : every (GhostNGram.checkLocal c999M c999S 2) c999tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 754169857967) c999trl c999trr (by decide +kernel) c999trl_closed c999trr_closed
theorem c999t_closed : every (GhostNGram.checkLocal c999M c999S 2) c999t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 23573120077) c999tl c999tr (by decide +kernel) c999tl_closed c999tr_closed
noncomputable def c999 : VerifiedNonhalting4 := ⟨c999M,
  GhostNGram.check_neverHalts c999M c999S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c999t_closed)⟩
noncomputable def c1000M : Machine 4 := unpackMachine4 17253501217
noncomputable def c1000t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x333f3c0fff03ffc00cf0f20c0f8f0c3fc0c8030d0c3340c31000c0f030003c43332
noncomputable def c1000S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xfcf0c0), c1000t⟩
theorem c1000t_closed : every (GhostNGram.checkLocal c1000M c1000S 2) c1000t.values = true := by
  decide +kernel
noncomputable def c1000 : VerifiedNonhalting4 := ⟨c1000M,
  GhostNGram.check_neverHalts c1000M c1000S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1000t_closed)⟩
noncomputable def c1001M : Machine 4 := unpackMachine4 22373501217
noncomputable def c1001tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30c8f32333430d0334fcd0cc7ff000c7f3000c3c30f3c00f1
noncomputable def c1001tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cfffffcf3f30ffc3ffcfff03f30cf3e3fc8c3ef00ffc3
noncomputable def c1001t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c1001tl c1001tr
noncomputable def c1001S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1001t⟩
theorem c1001tl_closed : every (GhostNGram.checkLocal c1001M c1001S 1) c1001tl.values = true := by
  decide +kernel
theorem c1001tr_closed : every (GhostNGram.checkLocal c1001M c1001S 1) c1001tr.values = true := by
  decide +kernel
theorem c1001t_closed : every (GhostNGram.checkLocal c1001M c1001S 1) c1001t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c1001tl c1001tr (by decide +kernel) c1001tl_closed c1001tr_closed
noncomputable def c1001 : VerifiedNonhalting4 := ⟨c1001M,
  GhostNGram.check_neverHalts c1001M c1001S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1001t_closed)⟩
noncomputable def c1002M : Machine 4 := unpackMachine4 741501237
noncomputable def c1002tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3300cf033ff00fc33f000330f0fcc00f00cc0030c0c3c30ccc3cf0
noncomputable def c1002tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cf1c3c4cf1f0c703130c40f1ff303cccf330ccfc300ccf330031
noncomputable def c1002tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13068) c1002tll c1002tlr
noncomputable def c1002trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fcdf334fcdfc3730d3c34ccdf03700d3037ff1cfc4ff1003430d
noncomputable def c1002trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff3fccfcf3fffbcfe3ffbc33fcfbc3e3cfbf32f0c8f3230f8cfe
noncomputable def c1002tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c1002trl c1002trr
noncomputable def c1002t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c1002tl c1002tr
noncomputable def c1002S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c1002t⟩
theorem c1002tll_closed : every (GhostNGram.checkLocal c1002M c1002S 1) c1002tll.values = true := by
  decide +kernel
theorem c1002tlr_closed : every (GhostNGram.checkLocal c1002M c1002S 1) c1002tlr.values = true := by
  decide +kernel
theorem c1002tl_closed : every (GhostNGram.checkLocal c1002M c1002S 1) c1002tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13068) c1002tll c1002tlr (by decide +kernel) c1002tll_closed c1002tlr_closed
theorem c1002trl_closed : every (GhostNGram.checkLocal c1002M c1002S 1) c1002trl.values = true := by
  decide +kernel
theorem c1002trr_closed : every (GhostNGram.checkLocal c1002M c1002S 1) c1002trr.values = true := by
  decide +kernel
theorem c1002tr_closed : every (GhostNGram.checkLocal c1002M c1002S 1) c1002tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c1002trl c1002trr (by decide +kernel) c1002trl_closed c1002trr_closed
theorem c1002t_closed : every (GhostNGram.checkLocal c1002M c1002S 1) c1002t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c1002tl c1002tr (by decide +kernel) c1002tl_closed c1002tr_closed
noncomputable def c1002 : VerifiedNonhalting4 := ⟨c1002M,
  GhostNGram.check_neverHalts c1002M c1002S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1002t_closed)⟩
noncomputable def c1003M : Machine 4 := unpackMachine4 741501257
noncomputable def c1003tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x7d6fcc427c1f5b80039f02d6fcc427c0b5b800050c00000000600a748000180015a0000600b5b80039f0
noncomputable def c1003tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x2d6f39ce7c0b5bc2739f07d6f09ce7c0b5b8e739f07d6e01ce7c0b5be2139f07d6f884e7c1f5b8e739f0
noncomputable def c1003tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 780476561904) c1003tlll c1003tllr
noncomputable def c1003tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x1ea054000439881500013e620540000f50281add40000a0400000032810001cc40a06b750f98815
noncomputable def c1003tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xb09f31540028e7cc55adde39f3154b5bcf9883d514e000f894b5bf3107a9000a000f4d4002e21cc55
noncomputable def c1003tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3204717202461) c1003tlrl c1003tlrr
noncomputable def c1003tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2154947885552) c1003tll c1003tlr
noncomputable def c1003trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x16a39cf97405ae213e5dbbeb884f97405a8073e5d000b39f3156b77ce7cc55016bcc43976efa8073e5d
noncomputable def c1003trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xadde3e62b08002800068e000a3e62b0aeface73e5d016b09cf976efac273e5d016b39cf976ea28000382
noncomputable def c1003trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3228354166365) c1003trll c1003trlr
noncomputable def c1003trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x16a000efac05ace7cbe3bbeb39f2f8c05ac27cbe3016a39f2f8eefa8e7cbe3bbeb09f2f8c05ae21cbe3016a01f2f8eefa807cbe3000a01eab0ab77c398ac2000b3e62b0ab77cf98ac2514e000120eefae21cbe3
noncomputable def c1003tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 741968578) c1003trl c1003trr
noncomputable def c1003t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2987085253717) c1003tl c1003tr
noncomputable def c1003S : GhostNGram.Certificate 4 := ⟨(unpackWindows 17 3 5 0x4e7c84f839f310e007c00f53e621cc0f989ce709cc739e21300e7cc400018000), (unpackWindows 9 3 5 0x16b7bbea02d6b77d6ea514f75140028000), c1003t⟩
theorem c1003tlll_closed : every (GhostNGram.checkLocal c1003M c1003S 2) c1003tlll.values = true := by
  decide +kernel
theorem c1003tllr_closed : every (GhostNGram.checkLocal c1003M c1003S 2) c1003tllr.values = true := by
  decide +kernel
theorem c1003tll_closed : every (GhostNGram.checkLocal c1003M c1003S 2) c1003tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 780476561904) c1003tlll c1003tllr (by decide +kernel) c1003tlll_closed c1003tllr_closed
theorem c1003tlrl_closed : every (GhostNGram.checkLocal c1003M c1003S 2) c1003tlrl.values = true := by
  decide +kernel
theorem c1003tlrr_closed : every (GhostNGram.checkLocal c1003M c1003S 2) c1003tlrr.values = true := by
  decide +kernel
theorem c1003tlr_closed : every (GhostNGram.checkLocal c1003M c1003S 2) c1003tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3204717202461) c1003tlrl c1003tlrr (by decide +kernel) c1003tlrl_closed c1003tlrr_closed
theorem c1003tl_closed : every (GhostNGram.checkLocal c1003M c1003S 2) c1003tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2154947885552) c1003tll c1003tlr (by decide +kernel) c1003tll_closed c1003tlr_closed
theorem c1003trll_closed : every (GhostNGram.checkLocal c1003M c1003S 2) c1003trll.values = true := by
  decide +kernel
theorem c1003trlr_closed : every (GhostNGram.checkLocal c1003M c1003S 2) c1003trlr.values = true := by
  decide +kernel
theorem c1003trl_closed : every (GhostNGram.checkLocal c1003M c1003S 2) c1003trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3228354166365) c1003trll c1003trlr (by decide +kernel) c1003trll_closed c1003trlr_closed
theorem c1003trr_closed : every (GhostNGram.checkLocal c1003M c1003S 2) c1003trr.values = true := by
  decide +kernel
theorem c1003tr_closed : every (GhostNGram.checkLocal c1003M c1003S 2) c1003tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 741968578) c1003trl c1003trr (by decide +kernel) c1003trl_closed c1003trr_closed
theorem c1003t_closed : every (GhostNGram.checkLocal c1003M c1003S 2) c1003t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2987085253717) c1003tl c1003tr (by decide +kernel) c1003tl_closed c1003tr_closed
noncomputable def c1003 : VerifiedNonhalting4 := ⟨c1003M,
  GhostNGram.check_neverHalts c1003M c1003S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1003t_closed)⟩
noncomputable def c1004M : Machine 4 := unpackMachine4 741501277
noncomputable def c1004tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c30dff0c400f100c340c31000c0f030fc030fc31
noncomputable def c1004tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc3cf30333c3cff332cc337c0320ccc8303e
noncomputable def c1004t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12493) c1004tl c1004tr
noncomputable def c1004S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 6 3 2 0xfcfcc3f00), c1004t⟩
theorem c1004tl_closed : every (GhostNGram.checkLocal c1004M c1004S 2) c1004tl.values = true := by
  decide +kernel
theorem c1004tr_closed : every (GhostNGram.checkLocal c1004M c1004S 2) c1004tr.values = true := by
  decide +kernel
theorem c1004t_closed : every (GhostNGram.checkLocal c1004M c1004S 2) c1004t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12493) c1004tl c1004tr (by decide +kernel) c1004tl_closed c1004tr_closed
noncomputable def c1004 : VerifiedNonhalting4 := ⟨c1004M,
  GhostNGram.check_neverHalts c1004M c1004S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1004t_closed)⟩
noncomputable def c1005M : Machine 4 := unpackMachine4 741501337
noncomputable def c1005tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x30340f10037fccfc33ccc00c7c0c0030c0cf3c0030f0c3f30ffc0f0c
noncomputable def c1005tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff3fccfcf33cf8f3230fbc33ff37ccd3f37f0d0c34f0d3334c32
noncomputable def c1005t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15373) c1005tl c1005tr
noncomputable def c1005S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1005t⟩
theorem c1005tl_closed : every (GhostNGram.checkLocal c1005M c1005S 1) c1005tl.values = true := by
  decide +kernel
theorem c1005tr_closed : every (GhostNGram.checkLocal c1005M c1005S 1) c1005tr.values = true := by
  decide +kernel
theorem c1005t_closed : every (GhostNGram.checkLocal c1005M c1005S 1) c1005t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15373) c1005tl c1005tr (by decide +kernel) c1005tl_closed c1005tr_closed
noncomputable def c1005 : VerifiedNonhalting4 := ⟨c1005M,
  GhostNGram.check_neverHalts c1005M c1005S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1005t_closed)⟩
noncomputable def c1006M : Machine 4 := unpackMachine4 741501357
noncomputable def c1006tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3037c0d03c7fcc00c400dfc33ff0f033f3000c3c30f3c3ccc
noncomputable def c1006tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3cfff3f0ccc3e3cfbf3330c8fcdff34ccd3c37f0df334f32
noncomputable def c1006t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 781) c1006tl c1006tr
noncomputable def c1006S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1006t⟩
theorem c1006tl_closed : every (GhostNGram.checkLocal c1006M c1006S 1) c1006tl.values = true := by
  decide +kernel
theorem c1006tr_closed : every (GhostNGram.checkLocal c1006M c1006S 1) c1006tr.values = true := by
  decide +kernel
theorem c1006t_closed : every (GhostNGram.checkLocal c1006M c1006S 1) c1006t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 781) c1006tl c1006tr (by decide +kernel) c1006tl_closed c1006tr_closed
noncomputable def c1006 : VerifiedNonhalting4 := ⟨c1006M,
  GhostNGram.check_neverHalts c1006M c1006S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1006t_closed)⟩
noncomputable def c1007M : Machine 4 := unpackMachine4 741501377
noncomputable def c1007tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30d3037c0d03c7fcc00c400dfc33ff0f033f3000c3c30f3c3ccc
noncomputable def c1007tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff3fccfcf3fcfbc3e3cfbc333ccbfcd30cbccdfc34ccd3f34c3e
noncomputable def c1007t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3853) c1007tl c1007tr
noncomputable def c1007S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1007t⟩
theorem c1007tl_closed : every (GhostNGram.checkLocal c1007M c1007S 1) c1007tl.values = true := by
  decide +kernel
theorem c1007tr_closed : every (GhostNGram.checkLocal c1007M c1007S 1) c1007tr.values = true := by
  decide +kernel
theorem c1007t_closed : every (GhostNGram.checkLocal c1007M c1007S 1) c1007t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3853) c1007tl c1007tr (by decide +kernel) c1007tl_closed c1007tr_closed
noncomputable def c1007 : VerifiedNonhalting4 := ⟨c1007M,
  GhostNGram.check_neverHalts c1007M c1007S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1007t_closed)⟩
noncomputable def c1008M : Machine 4 := unpackMachine4 741501437
noncomputable def c1008tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3037c0d03c7ffc00c400dfcf3ff0f0f3f3000c3c30f3c3cfc
noncomputable def c1008tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3cfff3f0ccc3e3cfbf3330c8fcdff34ccd3c37f0df334f32
noncomputable def c1008t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 781) c1008tl c1008tr
noncomputable def c1008S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1008t⟩
theorem c1008tl_closed : every (GhostNGram.checkLocal c1008M c1008S 1) c1008tl.values = true := by
  decide +kernel
theorem c1008tr_closed : every (GhostNGram.checkLocal c1008M c1008S 1) c1008tr.values = true := by
  decide +kernel
theorem c1008t_closed : every (GhostNGram.checkLocal c1008M c1008S 1) c1008t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 781) c1008tl c1008tr (by decide +kernel) c1008tl_closed c1008tr_closed
noncomputable def c1008 : VerifiedNonhalting4 := ⟨c1008M,
  GhostNGram.check_neverHalts c1008M c1008S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1008t_closed)⟩
noncomputable def c1009M : Machine 4 := unpackMachine4 741501457
noncomputable def c1009tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xb5bba739f02d6f39ce7c0b5b80739f02d6f074e7c0b5b8e739f02d6e0001630b5b80039f000000000600a748000180015a0000600b5be20e9f0
noncomputable def c1009tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xb5bf31072d000a000f4d4000007a815baca01f30756538003e25add63e620540003b988150000000ca04000731028100003d40a040004f98815
noncomputable def c1009tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2986478666369) c1009tll c1009tlr
noncomputable def c1009trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2eb28000382000a0001a3805a8e73e5d016ae9cf97405ace73e5d016b883b97405a8073e5d000a39f3154002ba7cc55000b39f315405ac1d3e5d
noncomputable def c1009trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x16a000efac05a8e7cbe3016ae9f2f8c05ace7cbe3594e000120c05a807cbe3000aee62b08002cf98ac2000a01eab0805ac1dcbe3
noncomputable def c1009tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 687442626) c1009trl c1009trr
noncomputable def c1009t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 740150357) c1009tl c1009tr
noncomputable def c1009S : GhostNGram.Certificate 4 := ⟨(unpackWindows 18 3 5 0x273e3a7c1cf9077003e007a9f30ee607cc4e7374e639ce0e98073e62188380018000), (unpackWindows 7 3 5 0x5adc05ad6eb594f75940028000), c1009t⟩
theorem c1009tll_closed : every (GhostNGram.checkLocal c1009M c1009S 2) c1009tll.values = true := by
  decide +kernel
theorem c1009tlr_closed : every (GhostNGram.checkLocal c1009M c1009S 2) c1009tlr.values = true := by
  decide +kernel
theorem c1009tl_closed : every (GhostNGram.checkLocal c1009M c1009S 2) c1009tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2986478666369) c1009tll c1009tlr (by decide +kernel) c1009tll_closed c1009tlr_closed
theorem c1009trl_closed : every (GhostNGram.checkLocal c1009M c1009S 2) c1009trl.values = true := by
  decide +kernel
theorem c1009trr_closed : every (GhostNGram.checkLocal c1009M c1009S 2) c1009trr.values = true := by
  decide +kernel
theorem c1009tr_closed : every (GhostNGram.checkLocal c1009M c1009S 2) c1009tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 687442626) c1009trl c1009trr (by decide +kernel) c1009trl_closed c1009trr_closed
theorem c1009t_closed : every (GhostNGram.checkLocal c1009M c1009S 2) c1009t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 740150357) c1009tl c1009tr (by decide +kernel) c1009tl_closed c1009tr_closed
noncomputable def c1009 : VerifiedNonhalting4 := ⟨c1009M,
  GhostNGram.check_neverHalts c1009M c1009S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1009t_closed)⟩
noncomputable def c1010M : Machine 4 := unpackMachine4 741501477
noncomputable def c1010tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xb5bba739f02d6f39ce7c0b5b80739f02d6f874e7c0b5b8e739f02d6e0001630b5b80039f0000000006016748000180015a0000600b5bf30e9f0
noncomputable def c1010tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xb8773156eb38003e252d6e3e61cb40028003d3500013e62054000007a8150001cc40a040000f502810000ee62056b75807cc1d
noncomputable def c1010tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 12929) c1010tll c1010tlr
noncomputable def c1010trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xa0001a3805aba73e5d016b39cf976b758000382016a01cf97405ae1d3e5d000ae9f3154002ce7cc55016bcc3b97405a8e73e5d
noncomputable def c1010trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x16a000efac05a8e7cbe3016ae9f2f8c05ace7cbe3bace000120c05a807cbe3000aee62b08002cf98ac2000a01eab0805ae1dcbe3
noncomputable def c1010tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 687442626) c1010trl c1010trr
noncomputable def c1010t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 686279765) c1010tl c1010tr
noncomputable def c1010S : GhostNGram.Certificate 4 := ⟨(unpackWindows 17 3 5 0x4e7c74f839f30ee007c00f53e61dcc0f989ce6e9cc739e1d300e7cc380018000), (unpackWindows 6 3 5 0xb5b80b5add7759c0028000), c1010t⟩
theorem c1010tll_closed : every (GhostNGram.checkLocal c1010M c1010S 2) c1010tll.values = true := by
  decide +kernel
theorem c1010tlr_closed : every (GhostNGram.checkLocal c1010M c1010S 2) c1010tlr.values = true := by
  decide +kernel
theorem c1010tl_closed : every (GhostNGram.checkLocal c1010M c1010S 2) c1010tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 12929) c1010tll c1010tlr (by decide +kernel) c1010tll_closed c1010tlr_closed
theorem c1010trl_closed : every (GhostNGram.checkLocal c1010M c1010S 2) c1010trl.values = true := by
  decide +kernel
theorem c1010trr_closed : every (GhostNGram.checkLocal c1010M c1010S 2) c1010trr.values = true := by
  decide +kernel
theorem c1010tr_closed : every (GhostNGram.checkLocal c1010M c1010S 2) c1010tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 687442626) c1010trl c1010trr (by decide +kernel) c1010trl_closed c1010trr_closed
theorem c1010t_closed : every (GhostNGram.checkLocal c1010M c1010S 2) c1010t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 686279765) c1010tl c1010tr (by decide +kernel) c1010tl_closed c1010tr_closed
noncomputable def c1010 : VerifiedNonhalting4 := ⟨c1010M,
  GhostNGram.check_neverHalts c1010M c1010S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1010t_closed)⟩
noncomputable def c1011M : Machine 4 := unpackMachine4 741501497
noncomputable def c1011tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x2cea01e989400000787159d52000f47400033567150001ab38a040000f0e28100011d59c54b3ac6318e82ceba6463a0b3ab2318e82cea00012300000000180aa4e000060005580001802cea3d323a00000003281
noncomputable def c1011tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x166000eb8c059b23aadb016718eab6e7548000383000b1d5a6e800280789ba0167a66ab6c002800058e0166c8c7554059c631d5501663d33554002e99ab4d000ac8ead34002c63ab4d0167a647554002b3569ba
noncomputable def c1011t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 671104045) c1011tl c1011tr
noncomputable def c1011S : GhostNGram.Certificate 4 := ⟨(unpackWindows 13 3 5 0x463a6475a66803d00788eaccd5a318b231d3223d300018000), (unpackWindows 5 3 5 0x167501673aa40028000), c1011t⟩
theorem c1011tl_closed : every (GhostNGram.checkLocal c1011M c1011S 2) c1011tl.values = true := by
  decide +kernel
theorem c1011tr_closed : every (GhostNGram.checkLocal c1011M c1011S 2) c1011tr.values = true := by
  decide +kernel
theorem c1011t_closed : every (GhostNGram.checkLocal c1011M c1011S 2) c1011t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 671104045) c1011tl c1011tr (by decide +kernel) c1011tl_closed c1011tr_closed
noncomputable def c1011 : VerifiedNonhalting4 := ⟨c1011M,
  GhostNGram.check_neverHalts c1011M c1011S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1011t_closed)⟩
noncomputable def c1012M : Machine 4 := unpackMachine4 741501537
noncomputable def c1012tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfcffc3c3cfcf3cf000c3c30fcc03f0
noncomputable def c1012tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30343f100340310ff0ffcfff00f1
noncomputable def c1012tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15612) c1012tll c1012tlr
noncomputable def c1012trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30c8fcdff34ccd0c34f0dfc37ccd
noncomputable def c1012trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcff33f3ccffe30f8f3e33fbc33
noncomputable def c1012tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c1012trl c1012trr
noncomputable def c1012t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15373) c1012tl c1012tr
noncomputable def c1012S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1012t⟩
theorem c1012tll_closed : every (GhostNGram.checkLocal c1012M c1012S 1) c1012tll.values = true := by
  decide +kernel
theorem c1012tlr_closed : every (GhostNGram.checkLocal c1012M c1012S 1) c1012tlr.values = true := by
  decide +kernel
theorem c1012tl_closed : every (GhostNGram.checkLocal c1012M c1012S 1) c1012tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15612) c1012tll c1012tlr (by decide +kernel) c1012tll_closed c1012tlr_closed
theorem c1012trl_closed : every (GhostNGram.checkLocal c1012M c1012S 1) c1012trl.values = true := by
  decide +kernel
theorem c1012trr_closed : every (GhostNGram.checkLocal c1012M c1012S 1) c1012trr.values = true := by
  decide +kernel
theorem c1012tr_closed : every (GhostNGram.checkLocal c1012M c1012S 1) c1012tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c1012trl c1012trr (by decide +kernel) c1012trl_closed c1012trr_closed
theorem c1012t_closed : every (GhostNGram.checkLocal c1012M c1012S 1) c1012t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15373) c1012tl c1012tr (by decide +kernel) c1012tl_closed c1012tr_closed
noncomputable def c1012 : VerifiedNonhalting4 := ⟨c1012M,
  GhostNGram.check_neverHalts c1012M c1012S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1012t_closed)⟩
noncomputable def c1013M : Machine 4 := unpackMachine4 741501557
noncomputable def c1013tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3037c0d03c7ffc00c400dfcf3ff0f0f3f3000c3c30f3c3cfc
noncomputable def c1013tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3cfff3f0ccc3e3cfbf3330c8fcdff34ccd3c37f0df334f32
noncomputable def c1013t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 781) c1013tl c1013tr
noncomputable def c1013S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1013t⟩
theorem c1013tl_closed : every (GhostNGram.checkLocal c1013M c1013S 1) c1013tl.values = true := by
  decide +kernel
theorem c1013tr_closed : every (GhostNGram.checkLocal c1013M c1013S 1) c1013tr.values = true := by
  decide +kernel
theorem c1013t_closed : every (GhostNGram.checkLocal c1013M c1013S 1) c1013t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 781) c1013tl c1013tr (by decide +kernel) c1013tl_closed c1013tr_closed
noncomputable def c1013 : VerifiedNonhalting4 := ⟨c1013M,
  GhostNGram.check_neverHalts c1013M c1013S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1013t_closed)⟩
noncomputable def c1014M : Machine 4 := unpackMachine4 741501577
noncomputable def c1014tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3c37c0d0c3400d00c40f13037cfcf0f3f3cf3c0030f0c3f30ffc3ffc
noncomputable def c1014tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffcff33f3cfffef3f8ffef0ccf3e3cc8c3eff34ccdf334fcd30c8cfe
noncomputable def c1014t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16141) c1014tl c1014tr
noncomputable def c1014S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1014t⟩
theorem c1014tl_closed : every (GhostNGram.checkLocal c1014M c1014S 1) c1014tl.values = true := by
  decide +kernel
theorem c1014tr_closed : every (GhostNGram.checkLocal c1014M c1014S 1) c1014tr.values = true := by
  decide +kernel
theorem c1014t_closed : every (GhostNGram.checkLocal c1014M c1014S 1) c1014t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16141) c1014tl c1014tr (by decide +kernel) c1014tl_closed c1014tr_closed
noncomputable def c1014 : VerifiedNonhalting4 := ⟨c1014M,
  GhostNGram.check_neverHalts c1014M c1014S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1014t_closed)⟩
noncomputable def c1015M : Machine 4 := unpackMachine4 805501217
noncomputable def c1015tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf00d003c4000d0c037f031000c0f030000c40c31
noncomputable def c1015tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf0f30c0f8f033fc0cff03200c3430cd0c0c83332
noncomputable def c1015t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258061) c1015tl c1015tr
noncomputable def c1015S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xfcf0c0), c1015t⟩
theorem c1015tl_closed : every (GhostNGram.checkLocal c1015M c1015S 2) c1015tl.values = true := by
  decide +kernel
theorem c1015tr_closed : every (GhostNGram.checkLocal c1015M c1015S 2) c1015tr.values = true := by
  decide +kernel
theorem c1015t_closed : every (GhostNGram.checkLocal c1015M c1015S 2) c1015t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258061) c1015tl c1015tr (by decide +kernel) c1015tl_closed c1015tr_closed
noncomputable def c1015 : VerifiedNonhalting4 := ⟨c1015M,
  GhostNGram.check_neverHalts c1015M c1015S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1015t_closed)⟩
noncomputable def c1016M : Machine 4 := unpackMachine4 869501217
noncomputable def c1016tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xa000e0740003a4e4150001093905400000704150000000ca0400049c82810000000060005380001805b4e00006000000e08281
noncomputable def c1016tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x157093a4d5ab68e1272d0156e93a4d56d5ba4e9356adb2749cb40028e1272d6ada000e074002c9d272d2adb2749cb4ab68e1272d
noncomputable def c1016tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 736184252445) c1016tll c1016tlr
noncomputable def c1016trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x6adae939728002c24e5a2000a01c1688ab6ba4e5ca2ada0000e39ab6800038e015601c24d56d58070935000a0000e38002ba4e5a2
noncomputable def c1016trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x16d580036c301563849aed6d58e126bb0156000db0c055c9d26bb6adb0939728ab680705ca6ada01c17296d5c9d26bb
noncomputable def c1016tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 736253765066) c1016trl c1016trr
noncomputable def c1016t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1569208985909) c1016tl c1016tr
noncomputable def c1016S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x384a4e90070849ce9380018000), (unpackWindows 6 3 5 0x1ab6956d5b5602ac0028000), c1016t⟩
theorem c1016tll_closed : every (GhostNGram.checkLocal c1016M c1016S 2) c1016tll.values = true := by
  decide +kernel
theorem c1016tlr_closed : every (GhostNGram.checkLocal c1016M c1016S 2) c1016tlr.values = true := by
  decide +kernel
theorem c1016tl_closed : every (GhostNGram.checkLocal c1016M c1016S 2) c1016tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 736184252445) c1016tll c1016tlr (by decide +kernel) c1016tll_closed c1016tlr_closed
theorem c1016trl_closed : every (GhostNGram.checkLocal c1016M c1016S 2) c1016trl.values = true := by
  decide +kernel
theorem c1016trr_closed : every (GhostNGram.checkLocal c1016M c1016S 2) c1016trr.values = true := by
  decide +kernel
theorem c1016tr_closed : every (GhostNGram.checkLocal c1016M c1016S 2) c1016tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 736253765066) c1016trl c1016trr (by decide +kernel) c1016trl_closed c1016trr_closed
theorem c1016t_closed : every (GhostNGram.checkLocal c1016M c1016S 2) c1016t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1569208985909) c1016tl c1016tr (by decide +kernel) c1016tl_closed c1016tr_closed
noncomputable def c1016 : VerifiedNonhalting4 := ⟨c1016M,
  GhostNGram.check_neverHalts c1016M c1016S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1016t_closed)⟩
noncomputable def c1017M : Machine 4 := unpackMachine4 2213501217
noncomputable def c1017tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x6bde000ee85efb800391d2b5e000ee84002800391d00014a4145400000725156bee000e4740000e4a2810000000ca04000520a2816bd000006000000000180014e0000601f7380001807bd000006000002a90515
noncomputable def c1017tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x15b4a528f5af7aa94a3d7bdeaa528f4056aa94a3d6bdf25528f5ef7c954a3d2b5eaa528f4056c954a3d6bde392a8f5ef78e4aa3d015a392a8f4002c954835000aaa520d4002d2948352b5e392a8f4ad7c954a3d
noncomputable def c1017tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2128022092705) c1017tll c1017tlr
noncomputable def c1017trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x15b2551f0daf780727ab7bde01c9eacad7800040f000b4a41aa800280726aa7bde000103defb800038e000a0000e39afb800038e6bde01c9575af7d294a3d7bdf4a528f4ad7807255d7bde01c9574002aa906aa
noncomputable def c1017trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x1ef7d2947d32b5f4a51f4daf7d2947d36bdeaa51f4def7c9547d32b5eaa51f4def7aa947d32b5f2551f4daf78e4a7d37bde3929f4def780037cb015b4a51f0c05680037cb2b5e3929f4daf7c9547d3
noncomputable def c1017tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 23264315331) c1017trl c1017trr
noncomputable def c1017t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 745129200189) c1017tl c1017tr
noncomputable def c1017S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x5294552925500395290552039280018000), (unpackWindows 8 3 5 0x7beed7ddef7b5ef2b5e02b40028000), c1017t⟩
theorem c1017tll_closed : every (GhostNGram.checkLocal c1017M c1017S 2) c1017tll.values = true := by
  decide +kernel
theorem c1017tlr_closed : every (GhostNGram.checkLocal c1017M c1017S 2) c1017tlr.values = true := by
  decide +kernel
theorem c1017tl_closed : every (GhostNGram.checkLocal c1017M c1017S 2) c1017tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2128022092705) c1017tll c1017tlr (by decide +kernel) c1017tll_closed c1017tlr_closed
theorem c1017trl_closed : every (GhostNGram.checkLocal c1017M c1017S 2) c1017trl.values = true := by
  decide +kernel
theorem c1017trr_closed : every (GhostNGram.checkLocal c1017M c1017S 2) c1017trr.values = true := by
  decide +kernel
theorem c1017tr_closed : every (GhostNGram.checkLocal c1017M c1017S 2) c1017tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 23264315331) c1017trl c1017trr (by decide +kernel) c1017trl_closed c1017trr_closed
theorem c1017t_closed : every (GhostNGram.checkLocal c1017M c1017S 2) c1017t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 745129200189) c1017tl c1017tr (by decide +kernel) c1017tl_closed c1017tr_closed
noncomputable def c1017 : VerifiedNonhalting4 := ⟨c1017M,
  GhostNGram.check_neverHalts c1017M c1017S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1017t_closed)⟩
noncomputable def c1018M : Machine 4 := unpackMachine4 3493501217
noncomputable def c1018tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc33400f100c37c30d030c4fc31000c0f030f00c7fc31
noncomputable def c1018tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f00ffc0ccf0f3fc3cc303ecc0c83332fccc8f033
noncomputable def c1018t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209101) c1018tl c1018tr
noncomputable def c1018S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 6 3 2 0xfcfcc3f00), c1018t⟩
theorem c1018tl_closed : every (GhostNGram.checkLocal c1018M c1018S 2) c1018tl.values = true := by
  decide +kernel
theorem c1018tr_closed : every (GhostNGram.checkLocal c1018M c1018S 2) c1018tr.values = true := by
  decide +kernel
theorem c1018t_closed : every (GhostNGram.checkLocal c1018M c1018S 2) c1018t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209101) c1018tl c1018tr (by decide +kernel) c1018tl_closed c1018tr_closed
noncomputable def c1018 : VerifiedNonhalting4 := ⟨c1018M,
  GhostNGram.check_neverHalts c1018M c1018S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1018t_closed)⟩
noncomputable def c1019M : Machine 4 := unpackMachine4 4773501217
noncomputable def c1019tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcc334030df0c3430cd3f0c7fc31000c0f030030c400f1
noncomputable def c1019tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f00ffc0ccf0f3fc3cf30330cccbf3320c0f8f033
noncomputable def c1019t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245810) c1019tl c1019tr
noncomputable def c1019S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 6 3 2 0xfcfcc3f00), c1019t⟩
theorem c1019tl_closed : every (GhostNGram.checkLocal c1019M c1019S 2) c1019tl.values = true := by
  decide +kernel
theorem c1019tr_closed : every (GhostNGram.checkLocal c1019M c1019S 2) c1019tr.values = true := by
  decide +kernel
theorem c1019t_closed : every (GhostNGram.checkLocal c1019M c1019S 2) c1019t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245810) c1019tl c1019tr (by decide +kernel) c1019tl_closed c1019tr_closed
noncomputable def c1019 : VerifiedNonhalting4 := ⟨c1019M,
  GhostNGram.check_neverHalts c1019M c1019S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1019t_closed)⟩
noncomputable def c1020M : Machine 4 := unpackMachine4 15013501217
noncomputable def c1020tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x6bde000ec95ef78003b25000a000e4740005a90515000001c9454ad78003b2500003928a04000000328100014828a05af480001800000000060005380001807bd200006000005290515
noncomputable def c1020tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0xad78ed4a3d6bde3b528f5ef7da94a3d2b5f6a528f5af7da94a3d015a3b528f5af7d294a3d7bdf4a528f4056d294a3d000b6a520d40028ed48352b5f4a528f4056da94a3d
noncomputable def c1020tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 757680181) c1020tll c1020tlr
noncomputable def c1020trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x15a3b51f0c05680037cb015b4a51f0cad7800048f7bde000123c056da947c3000b6a41aa8002800038e000b4a41aa9af78076a3d015a01da8f4ad78076a3d7bde01da8f400280726aa
noncomputable def c1020trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x1af780037db7bde000df6daf780767d37bde3b51f4cad780767d37bde01d9f4def7da947d32b5e3b51f4cad7da947d36bdf4a51f4def7d2947d36bdf6a51f4daf78ed47d3
noncomputable def c1020tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 745129199571) c1020trl c1020trr
noncomputable def c1020t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2128037628477) c1020tl c1020tr
noncomputable def c1020S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x761da96a5294a0072b5214a400018000), (unpackWindows 6 3 5 0x1ef7b5ef2b5e02b40028000), c1020t⟩
theorem c1020tll_closed : every (GhostNGram.checkLocal c1020M c1020S 2) c1020tll.values = true := by
  decide +kernel
theorem c1020tlr_closed : every (GhostNGram.checkLocal c1020M c1020S 2) c1020tlr.values = true := by
  decide +kernel
theorem c1020tl_closed : every (GhostNGram.checkLocal c1020M c1020S 2) c1020tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 757680181) c1020tll c1020tlr (by decide +kernel) c1020tll_closed c1020tlr_closed
theorem c1020trl_closed : every (GhostNGram.checkLocal c1020M c1020S 2) c1020trl.values = true := by
  decide +kernel
theorem c1020trr_closed : every (GhostNGram.checkLocal c1020M c1020S 2) c1020trr.values = true := by
  decide +kernel
theorem c1020tr_closed : every (GhostNGram.checkLocal c1020M c1020S 2) c1020tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 745129199571) c1020trl c1020trr (by decide +kernel) c1020trl_closed c1020trr_closed
theorem c1020t_closed : every (GhostNGram.checkLocal c1020M c1020S 2) c1020t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2128037628477) c1020tl c1020tr (by decide +kernel) c1020tl_closed c1020tr_closed
noncomputable def c1020 : VerifiedNonhalting4 := ⟨c1020M,
  GhostNGram.check_neverHalts c1020M c1020S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1020t_closed)⟩
noncomputable def c1021M : Machine 4 := unpackMachine4 16293501217
noncomputable def c1021t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf0f3fc0fc303efc0c83332fc0cc00f100c37f031000c0f030030c430cd
noncomputable def c1021S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xfcf0c0), c1021t⟩
theorem c1021t_closed : every (GhostNGram.checkLocal c1021M c1021S 2) c1021t.values = true := by
  decide +kernel
noncomputable def c1021 : VerifiedNonhalting4 := ⟨c1021M,
  GhostNGram.check_neverHalts c1021M c1021S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1021t_closed)⟩
noncomputable def c1022M : Machine 4 := unpackMachine4 17573501217
noncomputable def c1022t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c3cff03f0ccc8303efc0cc030d0c3340c31000c0f030003c7f032
noncomputable def c1022S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xfcf0c0), c1022t⟩
theorem c1022t_closed : every (GhostNGram.checkLocal c1022M c1022S 2) c1022t.values = true := by
  decide +kernel
noncomputable def c1022 : VerifiedNonhalting4 := ⟨c1022M,
  GhostNGram.check_neverHalts c1022M c1022S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1022t_closed)⟩
noncomputable def c1023M : Machine 4 := unpackMachine4 1061501237
noncomputable def c1023tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3300cf033ff00fc33f000330f0fcc00f00cc0030c0c3c30ccc3cf0
noncomputable def c1023tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x33c40f1c3c4c3100c7031f0c4fcc0f333cc3333f0c03330ccf333fcc
noncomputable def c1023tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13068) c1023tll c1023tlr
noncomputable def c1023trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff37ccd3f37f0dcc34f0d3337c0dc034c0dffc43f1cfc4ff1003430d
noncomputable def c1023trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff3fccfcf3fffbcfe3ffbc33fcfbc3e3cfbf32f0c8f3230f8cfe
noncomputable def c1023tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c1023trl c1023trr
noncomputable def c1023t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c1023tl c1023tr
noncomputable def c1023S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c1023t⟩
theorem c1023tll_closed : every (GhostNGram.checkLocal c1023M c1023S 1) c1023tll.values = true := by
  decide +kernel
theorem c1023tlr_closed : every (GhostNGram.checkLocal c1023M c1023S 1) c1023tlr.values = true := by
  decide +kernel
theorem c1023tl_closed : every (GhostNGram.checkLocal c1023M c1023S 1) c1023tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13068) c1023tll c1023tlr (by decide +kernel) c1023tll_closed c1023tlr_closed
theorem c1023trl_closed : every (GhostNGram.checkLocal c1023M c1023S 1) c1023trl.values = true := by
  decide +kernel
theorem c1023trr_closed : every (GhostNGram.checkLocal c1023M c1023S 1) c1023trr.values = true := by
  decide +kernel
theorem c1023tr_closed : every (GhostNGram.checkLocal c1023M c1023S 1) c1023tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c1023trl c1023trr (by decide +kernel) c1023trl_closed c1023trr_closed
theorem c1023t_closed : every (GhostNGram.checkLocal c1023M c1023S 1) c1023t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c1023tl c1023tr (by decide +kernel) c1023tl_closed c1023tr_closed
noncomputable def c1023 : VerifiedNonhalting4 := ⟨c1023M,
  GhostNGram.check_neverHalts c1023M c1023S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1023t_closed)⟩
noncomputable def c1024M : Machine 4 := unpackMachine4 1061501337
noncomputable def c1024tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c4ccc3f30031f3c3ff000c3c30fcc030c
noncomputable def c1024tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffcfc33fccfcf33cc8c3e3334fcd30c8f3e
noncomputable def c1024t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 781) c1024tl c1024tr
noncomputable def c1024S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1024t⟩
theorem c1024tl_closed : every (GhostNGram.checkLocal c1024M c1024S 1) c1024tl.values = true := by
  decide +kernel
theorem c1024tr_closed : every (GhostNGram.checkLocal c1024M c1024S 1) c1024tr.values = true := by
  decide +kernel
theorem c1024t_closed : every (GhostNGram.checkLocal c1024M c1024S 1) c1024t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 781) c1024tl c1024tr (by decide +kernel) c1024tl_closed c1024tr_closed
noncomputable def c1024 : VerifiedNonhalting4 := ⟨c1024M,
  GhostNGram.check_neverHalts c1024M c1024S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1024t_closed)⟩
noncomputable def c1025M : Machine 4 := unpackMachine4 1061501357
noncomputable def c1025tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc34fcc00c40f1f3c3ff000c3c30fcc0ccc
noncomputable def c1025tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff3f0cff33f3ccc3e3f34c323cc8f3e
noncomputable def c1025t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c1025tl c1025tr
noncomputable def c1025S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1025t⟩
theorem c1025tl_closed : every (GhostNGram.checkLocal c1025M c1025S 1) c1025tl.values = true := by
  decide +kernel
theorem c1025tr_closed : every (GhostNGram.checkLocal c1025M c1025S 1) c1025tr.values = true := by
  decide +kernel
theorem c1025t_closed : every (GhostNGram.checkLocal c1025M c1025S 1) c1025t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c1025tl c1025tr (by decide +kernel) c1025tl_closed c1025tr_closed
noncomputable def c1025 : VerifiedNonhalting4 := ⟨c1025M,
  GhostNGram.check_neverHalts c1025M c1025S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1025t_closed)⟩
noncomputable def c1026M : Machine 4 := unpackMachine4 1061501437
noncomputable def c1026tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc0d03c400dfff3cfc3ff0031fcf3ff0f0f3f3000c3c30f3c0cfc
noncomputable def c1026tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff3fccfcf33cf8f3230fbc33ff37ccd3f37f0d0c34f0d3334c32
noncomputable def c1026t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15373) c1026tl c1026tr
noncomputable def c1026S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1026t⟩
theorem c1026tl_closed : every (GhostNGram.checkLocal c1026M c1026S 1) c1026tl.values = true := by
  decide +kernel
theorem c1026tr_closed : every (GhostNGram.checkLocal c1026M c1026S 1) c1026tr.values = true := by
  decide +kernel
theorem c1026t_closed : every (GhostNGram.checkLocal c1026M c1026S 1) c1026t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15373) c1026tl c1026tr (by decide +kernel) c1026tl_closed c1026tr_closed
noncomputable def c1026 : VerifiedNonhalting4 := ⟨c1026M,
  GhostNGram.check_neverHalts c1026M c1026S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1026t_closed)⟩
noncomputable def c1027M : Machine 4 := unpackMachine4 1061501457
noncomputable def c1027tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c0d0c3400d00c40f13037ff033f3f3000c3c30f3c0ffc
noncomputable def c1027tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cf3ffcfc3330f8f3efccffcd30cbccdfc34ccd3f34f32
noncomputable def c1027t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3853) c1027tl c1027tr
noncomputable def c1027S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1027t⟩
theorem c1027tl_closed : every (GhostNGram.checkLocal c1027M c1027S 1) c1027tl.values = true := by
  decide +kernel
theorem c1027tr_closed : every (GhostNGram.checkLocal c1027M c1027S 1) c1027tr.values = true := by
  decide +kernel
theorem c1027t_closed : every (GhostNGram.checkLocal c1027M c1027S 1) c1027t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3853) c1027tl c1027tr (by decide +kernel) c1027tl_closed c1027tr_closed
noncomputable def c1027 : VerifiedNonhalting4 := ⟨c1027M,
  GhostNGram.check_neverHalts c1027M c1027S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1027t_closed)⟩
noncomputable def c1028M : Machine 4 := unpackMachine4 1061501477
noncomputable def c1028tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x2e7ae74e7a0b9e8e739e82e7ba73a7a0002cf57cd42e7a000e7a0b9e80739e8000a3d5f3533d58009c9c000a01df35179e80001800000000060005680001802e7a0001630002bb57cd4
noncomputable def c1028tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x28e7a765000ae9e9d973d5807a7652e7a3d39cb40028003d35000ae769d940003b4e81500013d3a05400069d02812e7b39ce7a0000000328100003d40a04000007a815
noncomputable def c1028tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 798522554856) c1028tll c1028tlr
noncomputable def c1028trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x2bb4eac2000b3d3ab0babc8000ea6cf560000e08002800068e000a3d3ab0805c8e73d750172e9cf5d405c8073d75eaf2000f5d405ce9ced750172e74f5d405cce73d75
noncomputable def c1028trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x5ace7abbb016a000efac05a8e7abbb016a01eaeec05ab9dabbb016ae9eaeec05cba7aede017339ebb7805cb9daede0172000fb7805c807aede017239ebb7bab38000483
noncomputable def c1028tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 671591106) c1028trl c1028trr
noncomputable def c1028t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 753379173) c1028tl c1028tr
noncomputable def c1028S : GhostNGram.Certificate 4 := ⟨(unpackWindows 16 3 5 0x9cf4e9e873d39da00f539cdd398e7373a601ce7a73b4e1e9da7380018000), (unpackWindows 6 3 5 0xb9ef57901739eac0028000), c1028t⟩
theorem c1028tll_closed : every (GhostNGram.checkLocal c1028M c1028S 2) c1028tll.values = true := by
  decide +kernel
theorem c1028tlr_closed : every (GhostNGram.checkLocal c1028M c1028S 2) c1028tlr.values = true := by
  decide +kernel
theorem c1028tl_closed : every (GhostNGram.checkLocal c1028M c1028S 2) c1028tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 798522554856) c1028tll c1028tlr (by decide +kernel) c1028tll_closed c1028tlr_closed
theorem c1028trl_closed : every (GhostNGram.checkLocal c1028M c1028S 2) c1028trl.values = true := by
  decide +kernel
theorem c1028trr_closed : every (GhostNGram.checkLocal c1028M c1028S 2) c1028trr.values = true := by
  decide +kernel
theorem c1028tr_closed : every (GhostNGram.checkLocal c1028M c1028S 2) c1028tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 671591106) c1028trl c1028trr (by decide +kernel) c1028trl_closed c1028trr_closed
theorem c1028t_closed : every (GhostNGram.checkLocal c1028M c1028S 2) c1028t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 753379173) c1028tl c1028tr (by decide +kernel) c1028tl_closed c1028tr_closed
noncomputable def c1028 : VerifiedNonhalting4 := ⟨c1028M,
  GhostNGram.check_neverHalts c1028M c1028S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1028t_closed)⟩
noncomputable def c1029M : Machine 4 := unpackMachine4 1061501537
noncomputable def c1029tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfff00310ff0cfcf3f0ffcf0f03f0ffc3f3000c3c30f3c3f3c
noncomputable def c1029tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3cfff3f0cccfe3ffbf3330f8c323cc8ccd0fc430d3f34f3e
noncomputable def c1029t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c1029tl c1029tr
noncomputable def c1029S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1029t⟩
theorem c1029tl_closed : every (GhostNGram.checkLocal c1029M c1029S 1) c1029tl.values = true := by
  decide +kernel
theorem c1029tr_closed : every (GhostNGram.checkLocal c1029M c1029S 1) c1029tr.values = true := by
  decide +kernel
theorem c1029t_closed : every (GhostNGram.checkLocal c1029M c1029S 1) c1029t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c1029tl c1029tr (by decide +kernel) c1029tl_closed c1029tr_closed
noncomputable def c1029 : VerifiedNonhalting4 := ⟨c1029M,
  GhostNGram.check_neverHalts c1029M c1029S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1029t_closed)⟩
noncomputable def c1030M : Machine 4 := unpackMachine4 1061501577
noncomputable def c1030tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc34ffc00c40f1f3c3ff000c3c30fcc0cfc
noncomputable def c1030tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffcfc33fccfcf330f8f3e3f34c323cc83fe
noncomputable def c1030t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c1030tl c1030tr
noncomputable def c1030S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1030t⟩
theorem c1030tl_closed : every (GhostNGram.checkLocal c1030M c1030S 1) c1030tl.values = true := by
  decide +kernel
theorem c1030tr_closed : every (GhostNGram.checkLocal c1030M c1030S 1) c1030tr.values = true := by
  decide +kernel
theorem c1030t_closed : every (GhostNGram.checkLocal c1030M c1030S 1) c1030t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c1030tl c1030tr (by decide +kernel) c1030tl_closed c1030tr_closed
noncomputable def c1030 : VerifiedNonhalting4 := ⟨c1030M,
  GhostNGram.check_neverHalts c1030M c1030S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1030t_closed)⟩
noncomputable def c1031M : Machine 4 := unpackMachine4 1125501217
noncomputable def c1031tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccd00c40f10c37cf000c3c30fcc3ff0
noncomputable def c1031tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcff33f3ccf3e30c8f3230fbc33
noncomputable def c1031t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c1031tl c1031tr
noncomputable def c1031S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1031t⟩
theorem c1031tl_closed : every (GhostNGram.checkLocal c1031M c1031S 1) c1031tl.values = true := by
  decide +kernel
theorem c1031tr_closed : every (GhostNGram.checkLocal c1031M c1031S 1) c1031tr.values = true := by
  decide +kernel
theorem c1031t_closed : every (GhostNGram.checkLocal c1031M c1031S 1) c1031t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c1031tl c1031tr (by decide +kernel) c1031tl_closed c1031tr_closed
noncomputable def c1031 : VerifiedNonhalting4 := ⟨c1031M,
  GhostNGram.check_neverHalts c1031M c1031S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1031t_closed)⟩
noncomputable def c1032M : Machine 4 := unpackMachine4 1189501237
noncomputable def c1032tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3300cf033ff00fc33f000330f0fcc00f00cc0030c0c3c30ccc3cf0
noncomputable def c1032tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cf1c3c4cf1f0c703130c40f1ff303cccf330ccfc300ccf330031
noncomputable def c1032tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13068) c1032tll c1032tlr
noncomputable def c1032trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fcdf334fcdfc3730d3c34ccdf03700d3037ff1cfc4ff1003430d
noncomputable def c1032trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff3fccfcf3fffbcfe3ffbc33fcfbc3e3cfbf32f0c8f3230f8cfe
noncomputable def c1032tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c1032trl c1032trr
noncomputable def c1032t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c1032tl c1032tr
noncomputable def c1032S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c1032t⟩
theorem c1032tll_closed : every (GhostNGram.checkLocal c1032M c1032S 1) c1032tll.values = true := by
  decide +kernel
theorem c1032tlr_closed : every (GhostNGram.checkLocal c1032M c1032S 1) c1032tlr.values = true := by
  decide +kernel
theorem c1032tl_closed : every (GhostNGram.checkLocal c1032M c1032S 1) c1032tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13068) c1032tll c1032tlr (by decide +kernel) c1032tll_closed c1032tlr_closed
theorem c1032trl_closed : every (GhostNGram.checkLocal c1032M c1032S 1) c1032trl.values = true := by
  decide +kernel
theorem c1032trr_closed : every (GhostNGram.checkLocal c1032M c1032S 1) c1032trr.values = true := by
  decide +kernel
theorem c1032tr_closed : every (GhostNGram.checkLocal c1032M c1032S 1) c1032tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c1032trl c1032trr (by decide +kernel) c1032trl_closed c1032trr_closed
theorem c1032t_closed : every (GhostNGram.checkLocal c1032M c1032S 1) c1032t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c1032tl c1032tr (by decide +kernel) c1032tl_closed c1032tr_closed
noncomputable def c1032 : VerifiedNonhalting4 := ⟨c1032M,
  GhostNGram.check_neverHalts c1032M c1032S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1032t_closed)⟩
noncomputable def c1033M : Machine 4 := unpackMachine4 1189501257
noncomputable def c1033tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c0c7f0ccf00c7f00c000c0f0303c030f0cc
noncomputable def c1033tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc334030df0c3400f1030c4fc31ff0c7c00d
noncomputable def c1033tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258097) c1033tll c1033tlr
noncomputable def c1033trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c3f830fecc3fbf332cc0cbf0320ccc8303e
noncomputable def c1033trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc3cff0333c3cff3fe0cffb33fe3cff8f033
noncomputable def c1033tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258302) c1033trl c1033trr
noncomputable def c1033t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209101) c1033tl c1033tr
noncomputable def c1033S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 6 3 2 0xfcfcc3f00), c1033t⟩
theorem c1033tll_closed : every (GhostNGram.checkLocal c1033M c1033S 2) c1033tll.values = true := by
  decide +kernel
theorem c1033tlr_closed : every (GhostNGram.checkLocal c1033M c1033S 2) c1033tlr.values = true := by
  decide +kernel
theorem c1033tl_closed : every (GhostNGram.checkLocal c1033M c1033S 2) c1033tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258097) c1033tll c1033tlr (by decide +kernel) c1033tll_closed c1033tlr_closed
theorem c1033trl_closed : every (GhostNGram.checkLocal c1033M c1033S 2) c1033trl.values = true := by
  decide +kernel
theorem c1033trr_closed : every (GhostNGram.checkLocal c1033M c1033S 2) c1033trr.values = true := by
  decide +kernel
theorem c1033tr_closed : every (GhostNGram.checkLocal c1033M c1033S 2) c1033tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258302) c1033trl c1033trr (by decide +kernel) c1033trl_closed c1033trr_closed
theorem c1033t_closed : every (GhostNGram.checkLocal c1033M c1033S 2) c1033t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209101) c1033tl c1033tr (by decide +kernel) c1033tl_closed c1033tr_closed
noncomputable def c1033 : VerifiedNonhalting4 := ⟨c1033M,
  GhostNGram.check_neverHalts c1033M c1033S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1033t_closed)⟩
noncomputable def c1034M : Machine 4 := unpackMachine4 1189501337
noncomputable def c1034tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3fcc00c7f0cf030f0cf333ff00033f3000c3c30f3c0c0c
noncomputable def c1034tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cf3ffcfc3333f8ffefcccf3230f8fcd0c34ccd30c8f3e
noncomputable def c1034t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c1034tl c1034tr
noncomputable def c1034S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1034t⟩
theorem c1034tl_closed : every (GhostNGram.checkLocal c1034M c1034S 1) c1034tl.values = true := by
  decide +kernel
theorem c1034tr_closed : every (GhostNGram.checkLocal c1034M c1034S 1) c1034tr.values = true := by
  decide +kernel
theorem c1034t_closed : every (GhostNGram.checkLocal c1034M c1034S 1) c1034t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c1034tl c1034tr (by decide +kernel) c1034tl_closed c1034tr_closed
noncomputable def c1034 : VerifiedNonhalting4 := ⟨c1034M,
  GhostNGram.check_neverHalts c1034M c1034S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1034t_closed)⟩
noncomputable def c1035M : Machine 4 := unpackMachine4 1189501357
noncomputable def c1035tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xd3034031f333fcc03c7ff0f033f3000c3c30f3c3f0c
noncomputable def c1035tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cf3ffcfc3333f8ffefcccf3230f8fcd3c34ccd30c8f3e
noncomputable def c1035t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 781) c1035tl c1035tr
noncomputable def c1035S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1035t⟩
theorem c1035tl_closed : every (GhostNGram.checkLocal c1035M c1035S 1) c1035tl.values = true := by
  decide +kernel
theorem c1035tr_closed : every (GhostNGram.checkLocal c1035M c1035S 1) c1035tr.values = true := by
  decide +kernel
theorem c1035t_closed : every (GhostNGram.checkLocal c1035M c1035S 1) c1035t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 781) c1035tl c1035tr (by decide +kernel) c1035tl_closed c1035tr_closed
noncomputable def c1035 : VerifiedNonhalting4 := ⟨c1035M,
  GhostNGram.check_neverHalts c1035M c1035S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1035t_closed)⟩
noncomputable def c1036M : Machine 4 := unpackMachine4 1189501377
noncomputable def c1036tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c430df333fcc00c7ff0f033f3000c3c30f3c3f0c
noncomputable def c1036tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cf3ffccffef0cff3330f8f3e3f34c323cc8cfe
noncomputable def c1036t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c1036tl c1036tr
noncomputable def c1036S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1036t⟩
theorem c1036tl_closed : every (GhostNGram.checkLocal c1036M c1036S 1) c1036tl.values = true := by
  decide +kernel
theorem c1036tr_closed : every (GhostNGram.checkLocal c1036M c1036S 1) c1036tr.values = true := by
  decide +kernel
theorem c1036t_closed : every (GhostNGram.checkLocal c1036M c1036S 1) c1036t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c1036tl c1036tr (by decide +kernel) c1036tl_closed c1036tr_closed
noncomputable def c1036 : VerifiedNonhalting4 := ⟨c1036M,
  GhostNGram.check_neverHalts c1036M c1036S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1036t_closed)⟩
noncomputable def c1037M : Machine 4 := unpackMachine4 1189501437
noncomputable def c1037tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3c37c0d0c3400d00c40f13037cfcf0f3f3cf3c0030f0c3f30ffc3ffc
noncomputable def c1037tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffcff33f3cfffef3f8ffef0ccf3e3cc8c3eff34ccdf334fcd30c8cfe
noncomputable def c1037t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16141) c1037tl c1037tr
noncomputable def c1037S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1037t⟩
theorem c1037tl_closed : every (GhostNGram.checkLocal c1037M c1037S 1) c1037tl.values = true := by
  decide +kernel
theorem c1037tr_closed : every (GhostNGram.checkLocal c1037M c1037S 1) c1037tr.values = true := by
  decide +kernel
theorem c1037t_closed : every (GhostNGram.checkLocal c1037M c1037S 1) c1037t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16141) c1037tl c1037tr (by decide +kernel) c1037tl_closed c1037tr_closed
noncomputable def c1037 : VerifiedNonhalting4 := ⟨c1037M,
  GhostNGram.check_neverHalts c1037M c1037S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1037t_closed)⟩
noncomputable def c1038M : Machine 4 := unpackMachine4 1189501457
noncomputable def c1038tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf00dfc034000d030c400f10c034f0fc000c4f03c000c0f030fc0f3f031
noncomputable def c1038tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfc0ccf0f3fc3f833fe3c0cc303e0c3fbf0320c33430320ccc8f0fe
noncomputable def c1038t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 781) c1038tl c1038tr
noncomputable def c1038S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xfcf0c0), c1038t⟩
theorem c1038tl_closed : every (GhostNGram.checkLocal c1038M c1038S 2) c1038tl.values = true := by
  decide +kernel
theorem c1038tr_closed : every (GhostNGram.checkLocal c1038M c1038S 2) c1038tr.values = true := by
  decide +kernel
theorem c1038t_closed : every (GhostNGram.checkLocal c1038M c1038S 2) c1038t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 781) c1038tl c1038tr (by decide +kernel) c1038tl_closed c1038tr_closed
noncomputable def c1038 : VerifiedNonhalting4 := ⟨c1038M,
  GhostNGram.check_neverHalts c1038M c1038S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1038t_closed)⟩
noncomputable def c1039M : Machine 4 := unpackMachine4 1189501477
noncomputable def c1039tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x3928a04000224a28101628922af2358a248abc0000000ca063588003abc01623922af235380001800000000060005380001800162000eaf23588e48abc
noncomputable def c1039tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2b1aa248945016201c9156b1a8e48945000a8922514b1aa248945ac6a000e4740028e4894500012449454002800391d2c6a000e474b1a8e48945
noncomputable def c1039tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 468245) c1039tll c1039tlr
noncomputable def c1039trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x280726aa000b2449aaab1a80726a22c6b2449a8ab1ac9126a22c6a0000e3ab1a800038e01632449156358c912455000a0000e38b1a80726a2
noncomputable def c1039trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x56a2487cb8d5a8921f2e35680037cb015a3921f2e3568e487cb2c6b243e2dab1ac90f8b62c6a01be2dab1a806f8b6000b243e2d805680037cb
noncomputable def c1039tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 671545526) c1039trl c1039trr
noncomputable def c1039t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2428938691669) c1039tl c1039tr
noncomputable def c1039S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x24890072449039200018000), (unpackWindows 6 3 5 0x2b1a96358d6202c40028000), c1039t⟩
theorem c1039tll_closed : every (GhostNGram.checkLocal c1039M c1039S 2) c1039tll.values = true := by
  decide +kernel
theorem c1039tlr_closed : every (GhostNGram.checkLocal c1039M c1039S 2) c1039tlr.values = true := by
  decide +kernel
theorem c1039tl_closed : every (GhostNGram.checkLocal c1039M c1039S 2) c1039tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 468245) c1039tll c1039tlr (by decide +kernel) c1039tll_closed c1039tlr_closed
theorem c1039trl_closed : every (GhostNGram.checkLocal c1039M c1039S 2) c1039trl.values = true := by
  decide +kernel
theorem c1039trr_closed : every (GhostNGram.checkLocal c1039M c1039S 2) c1039trr.values = true := by
  decide +kernel
theorem c1039tr_closed : every (GhostNGram.checkLocal c1039M c1039S 2) c1039tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 671545526) c1039trl c1039trr (by decide +kernel) c1039trl_closed c1039trr_closed
theorem c1039t_closed : every (GhostNGram.checkLocal c1039M c1039S 2) c1039t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2428938691669) c1039tl c1039tr (by decide +kernel) c1039tl_closed c1039tr_closed
noncomputable def c1039 : VerifiedNonhalting4 := ⟨c1039M,
  GhostNGram.check_neverHalts c1039M c1039S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1039t_closed)⟩
noncomputable def c1040M : Machine 4 := unpackMachine4 1189501537
noncomputable def c1040tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfff00310ff0cfcf3f0ffcf0f03f0ffc3f3000c3c30f3c3f3c
noncomputable def c1040tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3cfff3f0cccfe3ffbf3330f8c323cc8ccd0fc430d3f34f3e
noncomputable def c1040t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c1040tl c1040tr
noncomputable def c1040S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1040t⟩
theorem c1040tl_closed : every (GhostNGram.checkLocal c1040M c1040S 1) c1040tl.values = true := by
  decide +kernel
theorem c1040tr_closed : every (GhostNGram.checkLocal c1040M c1040S 1) c1040tr.values = true := by
  decide +kernel
theorem c1040t_closed : every (GhostNGram.checkLocal c1040M c1040S 1) c1040t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c1040tl c1040tr (by decide +kernel) c1040tl_closed c1040tr_closed
noncomputable def c1040 : VerifiedNonhalting4 := ⟨c1040M,
  GhostNGram.check_neverHalts c1040M c1040S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1040t_closed)⟩
noncomputable def c1041M : Machine 4 := unpackMachine4 1189501557
noncomputable def c1041tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c430df3f3ffc00c7ff0f0f3f3000c3c30f3c3f3c
noncomputable def c1041tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cf3ffccffef0cff3330f8f3e3f34c323cc8cfe
noncomputable def c1041t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c1041tl c1041tr
noncomputable def c1041S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1041t⟩
theorem c1041tl_closed : every (GhostNGram.checkLocal c1041M c1041S 1) c1041tl.values = true := by
  decide +kernel
theorem c1041tr_closed : every (GhostNGram.checkLocal c1041M c1041S 1) c1041tr.values = true := by
  decide +kernel
theorem c1041t_closed : every (GhostNGram.checkLocal c1041M c1041S 1) c1041t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c1041tl c1041tr (by decide +kernel) c1041tl_closed c1041tr_closed
noncomputable def c1041 : VerifiedNonhalting4 := ⟨c1041M,
  GhostNGram.check_neverHalts c1041M c1041S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1041t_closed)⟩
noncomputable def c1042M : Machine 4 := unpackMachine4 1189501577
noncomputable def c1042tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c430df3f3ffc00c7ff0f0f3f3000c3c30f3c3f3c
noncomputable def c1042tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cf3ffccffef0cff3330f8f3e3f34c323cc8cfe
noncomputable def c1042t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c1042tl c1042tr
noncomputable def c1042S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1042t⟩
theorem c1042tl_closed : every (GhostNGram.checkLocal c1042M c1042S 1) c1042tl.values = true := by
  decide +kernel
theorem c1042tr_closed : every (GhostNGram.checkLocal c1042M c1042S 1) c1042tr.values = true := by
  decide +kernel
theorem c1042t_closed : every (GhostNGram.checkLocal c1042M c1042S 1) c1042t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c1042tl c1042tr (by decide +kernel) c1042tl_closed c1042tr_closed
noncomputable def c1042 : VerifiedNonhalting4 := ⟨c1042M,
  GhostNGram.check_neverHalts c1042M c1042S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1042t_closed)⟩
noncomputable def c1043M : Machine 4 := unpackMachine4 3813501217
noncomputable def c1043tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3fc310ccc7f031030c4fc310c0c73031000c0f030f00c4f031
noncomputable def c1043tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc337c30d30337c0cd30037c00d3ccc7f331003c4030d
noncomputable def c1043tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209713) c1043tll c1043tlr
noncomputable def c1043trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc0cff0f20c0f8f0330cccbf332cc0c8f032fc0c8f0f2
noncomputable def c1043trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfcf3c33cfccf3cf3cfcc33cf0cffc3cff00f0c33ff0cf
noncomputable def c1043tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61683) c1043trl c1043trr
noncomputable def c1043t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209101) c1043tl c1043tr
noncomputable def c1043S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 6 3 2 0xfcfcc3f00), c1043t⟩
theorem c1043tll_closed : every (GhostNGram.checkLocal c1043M c1043S 2) c1043tll.values = true := by
  decide +kernel
theorem c1043tlr_closed : every (GhostNGram.checkLocal c1043M c1043S 2) c1043tlr.values = true := by
  decide +kernel
theorem c1043tl_closed : every (GhostNGram.checkLocal c1043M c1043S 2) c1043tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209713) c1043tll c1043tlr (by decide +kernel) c1043tll_closed c1043tlr_closed
theorem c1043trl_closed : every (GhostNGram.checkLocal c1043M c1043S 2) c1043trl.values = true := by
  decide +kernel
theorem c1043trr_closed : every (GhostNGram.checkLocal c1043M c1043S 2) c1043trr.values = true := by
  decide +kernel
theorem c1043tr_closed : every (GhostNGram.checkLocal c1043M c1043S 2) c1043tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61683) c1043trl c1043trr (by decide +kernel) c1043trl_closed c1043trr_closed
theorem c1043t_closed : every (GhostNGram.checkLocal c1043M c1043S 2) c1043t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209101) c1043tl c1043tr (by decide +kernel) c1043tl_closed c1043tr_closed
noncomputable def c1043 : VerifiedNonhalting4 := ⟨c1043M,
  GhostNGram.check_neverHalts c1043M c1043S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1043t_closed)⟩
noncomputable def c1044M : Machine 4 := unpackMachine4 16613501217
noncomputable def c1044tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf0dfc37c0d0034c0d0c37ff000c7f3000c3c30f3c00f1
noncomputable def c1044tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcff3fffcf3f0cff33ffccf3230fbfcdf334fcd30c8f3e
noncomputable def c1044t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c1044tl c1044tr
noncomputable def c1044S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1044t⟩
theorem c1044tl_closed : every (GhostNGram.checkLocal c1044M c1044S 1) c1044tl.values = true := by
  decide +kernel
theorem c1044tr_closed : every (GhostNGram.checkLocal c1044M c1044S 1) c1044tr.values = true := by
  decide +kernel
theorem c1044t_closed : every (GhostNGram.checkLocal c1044M c1044S 1) c1044t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c1044tl c1044tr (by decide +kernel) c1044tl_closed c1044tr_closed
noncomputable def c1044 : VerifiedNonhalting4 := ⟨c1044M,
  GhostNGram.check_neverHalts c1044M c1044S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1044t_closed)⟩
noncomputable def c1045M : Machine 4 := unpackMachine4 23013501217
noncomputable def c1045tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30c8f320f3430d3334fcd0cc7ff000c7f3000c3c30f3c00f1
noncomputable def c1045tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffffffccfff0fff3ff3fff33f3ccf3e3fc8c3ef0cfff3
noncomputable def c1045t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c1045tl c1045tr
noncomputable def c1045S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1045t⟩
theorem c1045tl_closed : every (GhostNGram.checkLocal c1045M c1045S 1) c1045tl.values = true := by
  decide +kernel
theorem c1045tr_closed : every (GhostNGram.checkLocal c1045M c1045S 1) c1045tr.values = true := by
  decide +kernel
theorem c1045t_closed : every (GhostNGram.checkLocal c1045M c1045S 1) c1045t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c1045tl c1045tr (by decide +kernel) c1045tl_closed c1045tr_closed
noncomputable def c1045 : VerifiedNonhalting4 := ⟨c1045M,
  GhostNGram.check_neverHalts c1045M c1045S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1045t_closed)⟩
noncomputable def c1046M : Machine 4 := unpackMachine4 2597821297
noncomputable def c1046t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc3c30cd0ccc8303e030c400f1000c0f03003330030d
noncomputable def c1046S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 2 3 2 0xc0), c1046t⟩
theorem c1046t_closed : every (GhostNGram.checkLocal c1046M c1046S 2) c1046t.values = true := by
  decide +kernel
noncomputable def c1046 : VerifiedNonhalting4 := ⟨c1046M,
  GhostNGram.check_neverHalts c1046M c1046S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1046t_closed)⟩
noncomputable def c1047M : Machine 4 := unpackMachine4 7717821297
noncomputable def c1047tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c40cc00c7cf000c3c30fcc3ff0
noncomputable def c1047tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3cf3e003cf323334fcd30c8c3e
noncomputable def c1047t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 781) c1047tl c1047tr
noncomputable def c1047S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1047t⟩
theorem c1047tl_closed : every (GhostNGram.checkLocal c1047M c1047S 1) c1047tl.values = true := by
  decide +kernel
theorem c1047tr_closed : every (GhostNGram.checkLocal c1047M c1047S 1) c1047tr.values = true := by
  decide +kernel
theorem c1047t_closed : every (GhostNGram.checkLocal c1047M c1047S 1) c1047t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 781) c1047tl c1047tr (by decide +kernel) c1047tl_closed c1047tr_closed
noncomputable def c1047 : VerifiedNonhalting4 := ⟨c1047M,
  GhostNGram.check_neverHalts c1047M c1047S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1047t_closed)⟩
noncomputable def c1048M : Machine 4 := unpackMachine4 15397821297
noncomputable def c1048tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xbbaf8855cd00eb800774cbbae0455cd0000621573403af8855cd2eeb800771400003c55c52f35800018000000000600055800018003ae001dc500eb8115734
noncomputable def c1048tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x3ae0469ae6eeb811a6b9bbae00026840028003c2d75e6000f0b40000f10281bbae0001036eeb800028103ae01d5d32eeb807574c0000000ca040000078815
noncomputable def c1048tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3224312510284) c1048tll c1048tlr
noncomputable def c1048trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x75ca0000e09d798000382001c3c43575d770f10d5d03ae000e7840eb807884dbbae01e21340eb80789c103af8869ae6eebe21a6b9bbae01e2705d770008d5d
noncomputable def c1048trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x75dc3c42f5c0070078bd775dc000ef5dd770008bd7001c3c42f5c0068f10aea75da3c42ba9d798003ae275e600016380028078ac275da0022ba9d770000b9f
noncomputable def c1048tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 671090062) c1048trl c1048trr
noncomputable def c1048t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 102868665) c1048tl c1048tr
noncomputable def c1048S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x781e2000200018000), (unpackWindows 7 3 5 0x1775c0ebbaf375dc00380028000), c1048t⟩
theorem c1048tll_closed : every (GhostNGram.checkLocal c1048M c1048S 2) c1048tll.values = true := by
  decide +kernel
theorem c1048tlr_closed : every (GhostNGram.checkLocal c1048M c1048S 2) c1048tlr.values = true := by
  decide +kernel
theorem c1048tl_closed : every (GhostNGram.checkLocal c1048M c1048S 2) c1048tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3224312510284) c1048tll c1048tlr (by decide +kernel) c1048tll_closed c1048tlr_closed
theorem c1048trl_closed : every (GhostNGram.checkLocal c1048M c1048S 2) c1048trl.values = true := by
  decide +kernel
theorem c1048trr_closed : every (GhostNGram.checkLocal c1048M c1048S 2) c1048trr.values = true := by
  decide +kernel
theorem c1048tr_closed : every (GhostNGram.checkLocal c1048M c1048S 2) c1048tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 671090062) c1048trl c1048trr (by decide +kernel) c1048trl_closed c1048trr_closed
theorem c1048t_closed : every (GhostNGram.checkLocal c1048M c1048S 2) c1048t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 102868665) c1048tl c1048tr (by decide +kernel) c1048tl_closed c1048tr_closed
noncomputable def c1048 : VerifiedNonhalting4 := ⟨c1048M,
  GhostNGram.check_neverHalts c1048M c1048S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1048t_closed)⟩
noncomputable def c1049M : Machine 4 := unpackMachine4 16677821297
noncomputable def c1049t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33f003fc30f20c33433320c0f80c31003c40ccc000c0f03000f30030d
noncomputable def c1049S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 2 3 2 0xc0), c1049t⟩
theorem c1049t_closed : every (GhostNGram.checkLocal c1049M c1049S 2) c1049t.values = true := by
  decide +kernel
noncomputable def c1049 : VerifiedNonhalting4 := ⟨c1049M,
  GhostNGram.check_neverHalts c1049M c1049S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1049t_closed)⟩
noncomputable def c1050M : Machine 4 := unpackMachine4 21797821297
noncomputable def c1050tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c40cc00c7cf000c3c30fcc3ff0
noncomputable def c1050tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfcf3e00fcf323334fcd30c8c3e
noncomputable def c1050t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 781) c1050tl c1050tr
noncomputable def c1050S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1050t⟩
theorem c1050tl_closed : every (GhostNGram.checkLocal c1050M c1050S 1) c1050tl.values = true := by
  decide +kernel
theorem c1050tr_closed : every (GhostNGram.checkLocal c1050M c1050S 1) c1050tr.values = true := by
  decide +kernel
theorem c1050t_closed : every (GhostNGram.checkLocal c1050M c1050S 1) c1050t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 781) c1050tl c1050tr (by decide +kernel) c1050tl_closed c1050tr_closed
noncomputable def c1050 : VerifiedNonhalting4 := ⟨c1050M,
  GhostNGram.check_neverHalts c1050M c1050S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1050t_closed)⟩
noncomputable def c1051M : Machine 4 := unpackMachine4 23077821297
noncomputable def c1051tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3f30fccc0cf30f3cc03fc0f0cc000c0f03000fc00ccc
noncomputable def c1051tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3f3c833323c3c80cf203fc4030d3ff300c31003c430cd
noncomputable def c1051tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16332) c1051tll c1051tlr
noncomputable def c1051trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf0cfc3ffef00fc033f3ffc8303e3cfc80ff20ffc833fe
noncomputable def c1051trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3cffff0ffc0fff33ffc03fff03fcccfff33fcc3ff
noncomputable def c1051tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49407) c1051trl c1051trr
noncomputable def c1051t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13298) c1051tl c1051tr
noncomputable def c1051S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3300), (unpackWindows 3 3 2 0xf0c0), c1051t⟩
theorem c1051tll_closed : every (GhostNGram.checkLocal c1051M c1051S 2) c1051tll.values = true := by
  decide +kernel
theorem c1051tlr_closed : every (GhostNGram.checkLocal c1051M c1051S 2) c1051tlr.values = true := by
  decide +kernel
theorem c1051tl_closed : every (GhostNGram.checkLocal c1051M c1051S 2) c1051tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16332) c1051tll c1051tlr (by decide +kernel) c1051tll_closed c1051tlr_closed
theorem c1051trl_closed : every (GhostNGram.checkLocal c1051M c1051S 2) c1051trl.values = true := by
  decide +kernel
theorem c1051trr_closed : every (GhostNGram.checkLocal c1051M c1051S 2) c1051trr.values = true := by
  decide +kernel
theorem c1051tr_closed : every (GhostNGram.checkLocal c1051M c1051S 2) c1051tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49407) c1051trl c1051trr (by decide +kernel) c1051trl_closed c1051trr_closed
theorem c1051t_closed : every (GhostNGram.checkLocal c1051M c1051S 2) c1051t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13298) c1051tl c1051tr (by decide +kernel) c1051tl_closed c1051tr_closed
noncomputable def c1051 : VerifiedNonhalting4 := ⟨c1051M,
  GhostNGram.check_neverHalts c1051M c1051S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1051t_closed)⟩
noncomputable def c1052M : Machine 4 := unpackMachine4 165821397
noncomputable def c1052tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33c40ccc030c400f13f3c0f3f0000c0f0303c3c0fff0
noncomputable def c1052tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc0c303e0ccf83f3e0ff34333203c3430cd0cf343f32
noncomputable def c1052t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 781) c1052tl c1052tr
noncomputable def c1052S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 2 3 2 0xc0), c1052t⟩
theorem c1052tl_closed : every (GhostNGram.checkLocal c1052M c1052S 2) c1052tl.values = true := by
  decide +kernel
theorem c1052tr_closed : every (GhostNGram.checkLocal c1052M c1052S 2) c1052tr.values = true := by
  decide +kernel
theorem c1052t_closed : every (GhostNGram.checkLocal c1052M c1052S 2) c1052t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 781) c1052tl c1052tr (by decide +kernel) c1052tl_closed c1052tr_closed
noncomputable def c1052 : VerifiedNonhalting4 := ⟨c1052M,
  GhostNGram.check_neverHalts c1052M c1052S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1052t_closed)⟩
noncomputable def c1053M : Machine 4 := unpackMachine4 421821397
noncomputable def c1053t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0cc3e3cf8c323334fcd3cc80f10330031f3c0030f0c3f30ffc030d
noncomputable def c1053S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1053t⟩
theorem c1053t_closed : every (GhostNGram.checkLocal c1053M c1053S 1) c1053t.values = true := by
  decide +kernel
noncomputable def c1053 : VerifiedNonhalting4 := ⟨c1053M,
  GhostNGram.check_neverHalts c1053M c1053S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1053t_closed)⟩
noncomputable def c1054M : Machine 4 := unpackMachine4 485821397
noncomputable def c1054t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0cc3e3cf8c323334fcd3cc80f10330031f3c0030f0c3f30ffc030d
noncomputable def c1054S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1054t⟩
theorem c1054t_closed : every (GhostNGram.checkLocal c1054M c1054S 1) c1054t.values = true := by
  decide +kernel
noncomputable def c1054 : VerifiedNonhalting4 := ⟨c1054M,
  GhostNGram.check_neverHalts c1054M c1054S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1054t_closed)⟩
noncomputable def c1055M : Machine 4 := unpackMachine4 613821397
noncomputable def c1055tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c40cc00c7cf000c3c30fcc3ff0
noncomputable def c1055tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0cf3e000cf323334fcd30c8c3e
noncomputable def c1055t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 781) c1055tl c1055tr
noncomputable def c1055S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1055t⟩
theorem c1055tl_closed : every (GhostNGram.checkLocal c1055M c1055S 1) c1055tl.values = true := by
  decide +kernel
theorem c1055tr_closed : every (GhostNGram.checkLocal c1055M c1055S 1) c1055tr.values = true := by
  decide +kernel
theorem c1055t_closed : every (GhostNGram.checkLocal c1055M c1055S 1) c1055t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 781) c1055tl c1055tr (by decide +kernel) c1055tl_closed c1055tr_closed
noncomputable def c1055 : VerifiedNonhalting4 := ⟨c1055M,
  GhostNGram.check_neverHalts c1055M c1055S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1055t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part175
