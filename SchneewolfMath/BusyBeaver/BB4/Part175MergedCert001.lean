import SchneewolfMath.BusyBeaver.BB4Partition

set_option Elab.async false

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part175
noncomputable def c832M : Machine 4 := unpackMachine4 1123901457
noncomputable def c832tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xb9e8e739e82e7b083a7a0b9e80739e82e7b074e7a0b9e800058c0000000060005680001802e7a0000600b9e80039e8
noncomputable def c832tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xed420540000f50815cf563d420540006a102812e7b39ce7a33d580002810000000ca040000f50281
noncomputable def c832tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 798522554856) c832tlll c832tllr
noncomputable def c832tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xa3d5f3440028003d35000a01df347ab28009c9900013d420573d5cf50815000001ea054b9eea1072d
noncomputable def c832tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xae9ea1940028e7a865eaca39ea194002c1da865000b3d5f344002807a865eaca01ea197ab2c1da865
noncomputable def c832tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 733314257) c832tlrl c832tlrr
noncomputable def c832tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3562066479125) c832tll c832tlr
noncomputable def c832trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x5cc1d3d755973083b5d405c8073d75597201cf5d565c8003d75000b39ea197ab2ce7a8650172000f5d405cc20ed75
noncomputable def c832trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xa0001a3965cce73d75eaca0000c0965cba73d75017239cf5d565c8e73d750172e9cf5d405cce73d75
noncomputable def c832trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1536727793013) c832trll c832trlr
noncomputable def c832trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x17239ebb7805c807aede0173076bb78002807aa42000a3d42908002bb50a42000b3d4290805c8003ede
noncomputable def c832trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x168000efac05a3a7abc3016939eaf0c05a41dabc3017339ebb796530000483016801eaf0c05a0e7abc3
noncomputable def c832trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 24891600606) c832trrl c832trrr
noncomputable def c832tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1536658771622) c832trl c832trr
noncomputable def c832t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 4033706698853) c832tl c832tr
noncomputable def c832S : GhostNGram.Certificate 4 := ⟨(unpackWindows 17 3 5 0x4e7a74f439ea0ed007a9ce6e9cc739c1d300e73d41da80f50d42108380018000), (unpackWindows 7 3 5 0x5cf565c80b9cf57d5940028000), c832t⟩
theorem c832tlll_closed : every (GhostNGram.checkLocal c832M c832S 2) c832tlll.values = true := by
  decide +kernel
theorem c832tllr_closed : every (GhostNGram.checkLocal c832M c832S 2) c832tllr.values = true := by
  decide +kernel
theorem c832tll_closed : every (GhostNGram.checkLocal c832M c832S 2) c832tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 798522554856) c832tlll c832tllr (by decide +kernel) c832tlll_closed c832tllr_closed
theorem c832tlrl_closed : every (GhostNGram.checkLocal c832M c832S 2) c832tlrl.values = true := by
  decide +kernel
theorem c832tlrr_closed : every (GhostNGram.checkLocal c832M c832S 2) c832tlrr.values = true := by
  decide +kernel
theorem c832tlr_closed : every (GhostNGram.checkLocal c832M c832S 2) c832tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 733314257) c832tlrl c832tlrr (by decide +kernel) c832tlrl_closed c832tlrr_closed
theorem c832tl_closed : every (GhostNGram.checkLocal c832M c832S 2) c832tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3562066479125) c832tll c832tlr (by decide +kernel) c832tll_closed c832tlr_closed
theorem c832trll_closed : every (GhostNGram.checkLocal c832M c832S 2) c832trll.values = true := by
  decide +kernel
theorem c832trlr_closed : every (GhostNGram.checkLocal c832M c832S 2) c832trlr.values = true := by
  decide +kernel
theorem c832trl_closed : every (GhostNGram.checkLocal c832M c832S 2) c832trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1536727793013) c832trll c832trlr (by decide +kernel) c832trll_closed c832trlr_closed
theorem c832trrl_closed : every (GhostNGram.checkLocal c832M c832S 2) c832trrl.values = true := by
  decide +kernel
theorem c832trrr_closed : every (GhostNGram.checkLocal c832M c832S 2) c832trrr.values = true := by
  decide +kernel
theorem c832trr_closed : every (GhostNGram.checkLocal c832M c832S 2) c832trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 24891600606) c832trrl c832trrr (by decide +kernel) c832trrl_closed c832trrr_closed
theorem c832tr_closed : every (GhostNGram.checkLocal c832M c832S 2) c832tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1536658771622) c832trl c832trr (by decide +kernel) c832trl_closed c832trr_closed
theorem c832t_closed : every (GhostNGram.checkLocal c832M c832S 2) c832t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 4033706698853) c832tl c832tr (by decide +kernel) c832tl_closed c832tr_closed
noncomputable def c832 : VerifiedNonhalting4 := ⟨c832M,
  GhostNGram.check_neverHalts c832M c832S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c832t_closed)⟩
noncomputable def c833M : Machine 4 := unpackMachine4 1123901477
noncomputable def c833tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x1a840a040000f502812e7b39ce7a0b9e8e739e82e7ae9ce7a000000032812e7a01ce7a0b9e80039e82e7ba83a7a179e80001800000000060005680001802e7a0001630b9ec1d39e8
noncomputable def c833tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x28e7a865000ae9ea1973d5807a865000aed5f344002cf57cd1000b076a1940028003d35000a01df3473d58009c9900013d42054000007a8152e7a3d41cb40028f57cd1
noncomputable def c833tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 62195733) c833tll c833tlr
noncomputable def c833trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x2bb50a42000b3d4290babc8000ea6cf560000c08002800068e000a3d4290805c8e73d750172e9cf5d405c8073d75eaf2000f5d405cea0ed750173074f5d405cce73d75
noncomputable def c833trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x5a4e7abc30168000efac05a0e7abc3016801eaf0c05a41dabc30168e9eaf0c05cba7aede017339ebb7805cc1daede0172000fb7805c807aede017239ebb7bab30000483
noncomputable def c833tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 671590978) c833trl c833trr
noncomputable def c833t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 753379429) c833tl c833tr
noncomputable def c833S : GhostNGram.Certificate 4 := ⟨(unpackWindows 16 3 5 0x9cf4e9e873d41da00f539cdd398e7383a601ce7a83b501ea1a8380018000), (unpackWindows 6 3 5 0xb9ef57901739eac0028000), c833t⟩
theorem c833tll_closed : every (GhostNGram.checkLocal c833M c833S 2) c833tll.values = true := by
  decide +kernel
theorem c833tlr_closed : every (GhostNGram.checkLocal c833M c833S 2) c833tlr.values = true := by
  decide +kernel
theorem c833tl_closed : every (GhostNGram.checkLocal c833M c833S 2) c833tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 62195733) c833tll c833tlr (by decide +kernel) c833tll_closed c833tlr_closed
theorem c833trl_closed : every (GhostNGram.checkLocal c833M c833S 2) c833trl.values = true := by
  decide +kernel
theorem c833trr_closed : every (GhostNGram.checkLocal c833M c833S 2) c833trr.values = true := by
  decide +kernel
theorem c833tr_closed : every (GhostNGram.checkLocal c833M c833S 2) c833tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 671590978) c833trl c833trr (by decide +kernel) c833trl_closed c833trr_closed
theorem c833t_closed : every (GhostNGram.checkLocal c833M c833S 2) c833t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 753379429) c833tl c833tr (by decide +kernel) c833tl_closed c833tr_closed
noncomputable def c833 : VerifiedNonhalting4 := ⟨c833M,
  GhostNGram.check_neverHalts c833M c833S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c833t_closed)⟩
noncomputable def c834M : Machine 4 := unpackMachine4 1123901497
noncomputable def c834tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x61ce2812df6c8c6380b7dc6318e00000000ca04b7d80ec8e00000000060005580001802df60001230b7d9d918e0
noncomputable def c834tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x29d9875d000a01d6f24002b315bc9000b1c56f24b7d80076250000cc39c54000470e715000001e1c540028003c2d
noncomputable def c834tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 15786625) c834tll c834tlr
noncomputable def c834trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2807893a000a0001638002b30e93a000b1c3a4e805bb231c6d000b18e1d7405b80ecc6d016e76471b405bc631c6d
noncomputable def c834trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x164000eb8c0593238abb016518e2aeefb48000383016e766375805bb238dd6016f18e37580591d98abb
noncomputable def c834tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 24561860054) c834trl c834trr
noncomputable def c834t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 723748701) c834tl c834tr
noncomputable def c834S : GhostNGram.Certificate 4 := ⟨(unpackWindows 13 3 5 0x46386470766003c463164627646387330e01d8001c0018000), (unpackWindows 4 3 5 0x2df602dc0028000), c834t⟩
theorem c834tll_closed : every (GhostNGram.checkLocal c834M c834S 2) c834tll.values = true := by
  decide +kernel
theorem c834tlr_closed : every (GhostNGram.checkLocal c834M c834S 2) c834tlr.values = true := by
  decide +kernel
theorem c834tl_closed : every (GhostNGram.checkLocal c834M c834S 2) c834tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 15786625) c834tll c834tlr (by decide +kernel) c834tll_closed c834tlr_closed
theorem c834trl_closed : every (GhostNGram.checkLocal c834M c834S 2) c834trl.values = true := by
  decide +kernel
theorem c834trr_closed : every (GhostNGram.checkLocal c834M c834S 2) c834trr.values = true := by
  decide +kernel
theorem c834tr_closed : every (GhostNGram.checkLocal c834M c834S 2) c834tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 24561860054) c834trl c834trr (by decide +kernel) c834trl_closed c834trr_closed
theorem c834t_closed : every (GhostNGram.checkLocal c834M c834S 2) c834t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 723748701) c834tl c834tr (by decide +kernel) c834tl_closed c834tr_closed
noncomputable def c834 : VerifiedNonhalting4 := ⟨c834M,
  GhostNGram.check_neverHalts c834M c834S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c834t_closed)⟩
noncomputable def c835M : Machine 4 := unpackMachine4 1123901537
noncomputable def c835tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfc0ff3c3cfcf0cfcf3c03f000c3c30fcc3ff0
noncomputable def c835tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3034ff1ffc400d33c7cf1fff003103c43f1
noncomputable def c835tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4092) c835tll c835tlr
noncomputable def c835trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30fbfcd3008f023337ccd0c34f0dfc34fcd
noncomputable def c835trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfcf033cccf0f3f3f8ffe3cfbf3e33fbffe
noncomputable def c835tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c835trl c835trr
noncomputable def c835t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15373) c835tl c835tr
noncomputable def c835S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c835t⟩
theorem c835tll_closed : every (GhostNGram.checkLocal c835M c835S 1) c835tll.values = true := by
  decide +kernel
theorem c835tlr_closed : every (GhostNGram.checkLocal c835M c835S 1) c835tlr.values = true := by
  decide +kernel
theorem c835tl_closed : every (GhostNGram.checkLocal c835M c835S 1) c835tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4092) c835tll c835tlr (by decide +kernel) c835tll_closed c835tlr_closed
theorem c835trl_closed : every (GhostNGram.checkLocal c835M c835S 1) c835trl.values = true := by
  decide +kernel
theorem c835trr_closed : every (GhostNGram.checkLocal c835M c835S 1) c835trr.values = true := by
  decide +kernel
theorem c835tr_closed : every (GhostNGram.checkLocal c835M c835S 1) c835tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c835trl c835trr (by decide +kernel) c835trl_closed c835trr_closed
theorem c835t_closed : every (GhostNGram.checkLocal c835M c835S 1) c835t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15373) c835tl c835tr (by decide +kernel) c835tl_closed c835tr_closed
noncomputable def c835 : VerifiedNonhalting4 := ⟨c835M,
  GhostNGram.check_neverHalts c835M c835S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c835t_closed)⟩
noncomputable def c836M : Machine 4 := unpackMachine4 1123901557
noncomputable def c836tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffcf0f3f3cf3f3cf000c3c30fcc3ff0
noncomputable def c836tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03400d3034ff103c4cf1f3c7ff1
noncomputable def c836tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 49) c836tll c836tlr
noncomputable def c836trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3eff34c023c0bccd3c37f0d3334fcd
noncomputable def c836trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfcf333c3cfffe3cfbf3ef3fb033
noncomputable def c836tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c836trl c836trr
noncomputable def c836t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 781) c836tl c836tr
noncomputable def c836S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c836t⟩
theorem c836tll_closed : every (GhostNGram.checkLocal c836M c836S 1) c836tll.values = true := by
  decide +kernel
theorem c836tlr_closed : every (GhostNGram.checkLocal c836M c836S 1) c836tlr.values = true := by
  decide +kernel
theorem c836tl_closed : every (GhostNGram.checkLocal c836M c836S 1) c836tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 49) c836tll c836tlr (by decide +kernel) c836tll_closed c836tlr_closed
theorem c836trl_closed : every (GhostNGram.checkLocal c836M c836S 1) c836trl.values = true := by
  decide +kernel
theorem c836trr_closed : every (GhostNGram.checkLocal c836M c836S 1) c836trr.values = true := by
  decide +kernel
theorem c836tr_closed : every (GhostNGram.checkLocal c836M c836S 1) c836tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c836trl c836trr (by decide +kernel) c836trl_closed c836trr_closed
theorem c836t_closed : every (GhostNGram.checkLocal c836M c836S 1) c836t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 781) c836tl c836tr (by decide +kernel) c836tl_closed c836tr_closed
noncomputable def c836 : VerifiedNonhalting4 := ⟨c836M,
  GhostNGram.check_neverHalts c836M c836S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c836t_closed)⟩
noncomputable def c837M : Machine 4 := unpackMachine4 1123901577
noncomputable def c837tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffcf0f3f3cf3f3cf000c3c30fcc3ff0
noncomputable def c837tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30d0034c0df034ff103c4cf1f3c7ff1
noncomputable def c837tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 49) c837tll c837tlr
noncomputable def c837trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3e3008f0230f8fcdfc34ccdf337fcd
noncomputable def c837trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f3c0cf333c3ccffefcf8cfef3fbffe
noncomputable def c837tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3902) c837trl c837trr
noncomputable def c837t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3853) c837tl c837tr
noncomputable def c837S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c837t⟩
theorem c837tll_closed : every (GhostNGram.checkLocal c837M c837S 1) c837tll.values = true := by
  decide +kernel
theorem c837tlr_closed : every (GhostNGram.checkLocal c837M c837S 1) c837tlr.values = true := by
  decide +kernel
theorem c837tl_closed : every (GhostNGram.checkLocal c837M c837S 1) c837tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 49) c837tll c837tlr (by decide +kernel) c837tll_closed c837tlr_closed
theorem c837trl_closed : every (GhostNGram.checkLocal c837M c837S 1) c837trl.values = true := by
  decide +kernel
theorem c837trr_closed : every (GhostNGram.checkLocal c837M c837S 1) c837trr.values = true := by
  decide +kernel
theorem c837tr_closed : every (GhostNGram.checkLocal c837M c837S 1) c837tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3902) c837trl c837trr (by decide +kernel) c837trl_closed c837trr_closed
theorem c837t_closed : every (GhostNGram.checkLocal c837M c837S 1) c837t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3853) c837tl c837tr (by decide +kernel) c837tl_closed c837tr_closed
noncomputable def c837 : VerifiedNonhalting4 := ⟨c837M,
  GhostNGram.check_neverHalts c837M c837S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c837t_closed)⟩
noncomputable def c838M : Machine 4 := unpackMachine4 3747901217
noncomputable def c838tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf0c70c31330c7cc31300c7c031000c0f030c00c40c31
noncomputable def c838tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c30d00c37030d30c3700f13f0c7fc31003c7000d
noncomputable def c838tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212017) c838tll c838tlr
noncomputable def c838trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcf0bf3020c30b30c20cc0b3302cc3343002cc008f302
noncomputable def c838trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c0cff03ccc00f3033cc0333cf0bf3c20c0f8c0f3
noncomputable def c838tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209858) c838trl c838trr
noncomputable def c838t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12493) c838tl c838tr
noncomputable def c838S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c838t⟩
theorem c838tll_closed : every (GhostNGram.checkLocal c838M c838S 2) c838tll.values = true := by
  decide +kernel
theorem c838tlr_closed : every (GhostNGram.checkLocal c838M c838S 2) c838tlr.values = true := by
  decide +kernel
theorem c838tl_closed : every (GhostNGram.checkLocal c838M c838S 2) c838tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212017) c838tll c838tlr (by decide +kernel) c838tll_closed c838tlr_closed
theorem c838trl_closed : every (GhostNGram.checkLocal c838M c838S 2) c838trl.values = true := by
  decide +kernel
theorem c838trr_closed : every (GhostNGram.checkLocal c838M c838S 2) c838trr.values = true := by
  decide +kernel
theorem c838tr_closed : every (GhostNGram.checkLocal c838M c838S 2) c838tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209858) c838trl c838trr (by decide +kernel) c838trl_closed c838trr_closed
theorem c838t_closed : every (GhostNGram.checkLocal c838M c838S 2) c838t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12493) c838tl c838tr (by decide +kernel) c838tl_closed c838tr_closed
noncomputable def c838 : VerifiedNonhalting4 := ⟨c838M,
  GhostNGram.check_neverHalts c838M c838S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c838t_closed)⟩
noncomputable def c839M : Machine 4 := unpackMachine4 5027901217
noncomputable def c839tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xff0c403310f0c73c313f0c70c31330c4f030000c03030030c7cc31
noncomputable def c839tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x300cd0c334c30df0c3400cdc03c4030d30cc7c331003c7030d
noncomputable def c839tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197425) c839tll c839tlr
noncomputable def c839trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x330c20cf0800c2c030830c2ccc08f3020000b00020cc0bf302
noncomputable def c839trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc0cff033fc0f30003cc00f0c0f800333cf0bf3c2c00f8c0f3
noncomputable def c839tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209858) c839trl c839trr
noncomputable def c839t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209101) c839tl c839tr
noncomputable def c839S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c839t⟩
theorem c839tll_closed : every (GhostNGram.checkLocal c839M c839S 2) c839tll.values = true := by
  decide +kernel
theorem c839tlr_closed : every (GhostNGram.checkLocal c839M c839S 2) c839tlr.values = true := by
  decide +kernel
theorem c839tl_closed : every (GhostNGram.checkLocal c839M c839S 2) c839tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197425) c839tll c839tlr (by decide +kernel) c839tll_closed c839tlr_closed
theorem c839trl_closed : every (GhostNGram.checkLocal c839M c839S 2) c839trl.values = true := by
  decide +kernel
theorem c839trr_closed : every (GhostNGram.checkLocal c839M c839S 2) c839trr.values = true := by
  decide +kernel
theorem c839tr_closed : every (GhostNGram.checkLocal c839M c839S 2) c839tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209858) c839trl c839trr (by decide +kernel) c839trl_closed c839trr_closed
theorem c839t_closed : every (GhostNGram.checkLocal c839M c839S 2) c839t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209101) c839tl c839tr (by decide +kernel) c839tl_closed c839tr_closed
noncomputable def c839 : VerifiedNonhalting4 := ⟨c839M,
  GhostNGram.check_neverHalts c839M c839S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c839t_closed)⟩
noncomputable def c840M : Machine 4 := unpackMachine4 8867901217
noncomputable def c840tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3334fcd0c3433103c40cdffc3f30f3c3c3000c0c303cc0031
noncomputable def c840tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30cfcf3f00fc3cf3f3cc3cf3ec0ccfc23c08cc230fb333
noncomputable def c840t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c840tl c840tr
noncomputable def c840S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c840t⟩
theorem c840tl_closed : every (GhostNGram.checkLocal c840M c840S 1) c840tl.values = true := by
  decide +kernel
theorem c840tr_closed : every (GhostNGram.checkLocal c840M c840S 1) c840tr.values = true := by
  decide +kernel
theorem c840t_closed : every (GhostNGram.checkLocal c840M c840S 1) c840t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c840tl c840tr (by decide +kernel) c840tl_closed c840tr_closed
noncomputable def c840 : VerifiedNonhalting4 := ⟨c840M,
  GhostNGram.check_neverHalts c840M c840S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c840t_closed)⟩
noncomputable def c841M : Machine 4 := unpackMachine4 16547901217
noncomputable def c841tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33c31fc0c40c310f0c73031000c0f0300c0c4f031
noncomputable def c841tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30cd00c34c30df0c37c00dff0c400f130037300d
noncomputable def c841tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64561) c841tll c841tlr
noncomputable def c841trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x333c23c30bf0c20cf08f3023c00bf0020cc0bf302
noncomputable def c841trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf03ffc03f303fcc0f3fcf08303ef00cfc0f3
noncomputable def c841tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62402) c841trl c841trr
noncomputable def c841t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209101) c841tl c841tr
noncomputable def c841S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 7 3 2 0x3f3f30fc300), c841t⟩
theorem c841tll_closed : every (GhostNGram.checkLocal c841M c841S 2) c841tll.values = true := by
  decide +kernel
theorem c841tlr_closed : every (GhostNGram.checkLocal c841M c841S 2) c841tlr.values = true := by
  decide +kernel
theorem c841tl_closed : every (GhostNGram.checkLocal c841M c841S 2) c841tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64561) c841tll c841tlr (by decide +kernel) c841tll_closed c841tlr_closed
theorem c841trl_closed : every (GhostNGram.checkLocal c841M c841S 2) c841trl.values = true := by
  decide +kernel
theorem c841trr_closed : every (GhostNGram.checkLocal c841M c841S 2) c841trr.values = true := by
  decide +kernel
theorem c841tr_closed : every (GhostNGram.checkLocal c841M c841S 2) c841tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62402) c841trl c841trr (by decide +kernel) c841trl_closed c841trr_closed
theorem c841t_closed : every (GhostNGram.checkLocal c841M c841S 2) c841t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209101) c841tl c841tr (by decide +kernel) c841tl_closed c841tr_closed
noncomputable def c841 : VerifiedNonhalting4 := ⟨c841M,
  GhostNGram.check_neverHalts c841M c841S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c841t_closed)⟩
noncomputable def c842M : Machine 4 := unpackMachine4 17827901217
noncomputable def c842tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x30cdcc334c30d003c4030df0c373c313f0c40c31000c0f0300f0c7fc31
noncomputable def c842tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x303ffc0ffcc0f8c0f3f03ccf3c2fcf0833c23cc0bf302ccf08303e
noncomputable def c842t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13058) c842tl c842tr
noncomputable def c842S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 7 3 2 0x3f3f30fc300), c842t⟩
theorem c842tl_closed : every (GhostNGram.checkLocal c842M c842S 2) c842tl.values = true := by
  decide +kernel
theorem c842tr_closed : every (GhostNGram.checkLocal c842M c842S 2) c842tr.values = true := by
  decide +kernel
theorem c842t_closed : every (GhostNGram.checkLocal c842M c842S 2) c842t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13058) c842tl c842tr (by decide +kernel) c842tl_closed c842tr_closed
noncomputable def c842 : VerifiedNonhalting4 := ⟨c842M,
  GhostNGram.check_neverHalts c842M c842S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c842t_closed)⟩
noncomputable def c843M : Machine 4 := unpackMachine4 21667901217
noncomputable def c843tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf34fcd0c3433103c4ccdffc3cf03fc3f3000c3c3033c0031
noncomputable def c843tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30ffcfff03fc3cf3f3ccfcf3ec0ccfc23c08cc230fb333
noncomputable def c843t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c843tl c843tr
noncomputable def c843S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c843t⟩
theorem c843tl_closed : every (GhostNGram.checkLocal c843M c843S 1) c843tl.values = true := by
  decide +kernel
theorem c843tr_closed : every (GhostNGram.checkLocal c843M c843S 1) c843tr.values = true := by
  decide +kernel
theorem c843t_closed : every (GhostNGram.checkLocal c843M c843S 1) c843t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c843tl c843tr (by decide +kernel) c843tl_closed c843tr_closed
noncomputable def c843 : VerifiedNonhalting4 := ⟨c843M,
  GhostNGram.check_neverHalts c843M c843S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c843t_closed)⟩
noncomputable def c844M : Machine 4 := unpackMachine4 3811901217
noncomputable def c844tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3cc31030c70c31330c4c031000c0f030c00c7c031
noncomputable def c844tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30f3130cc7c33103cc40331cf0c4fc31ff0c70331
noncomputable def c844tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15409) c844tlll c844tllr
noncomputable def c844tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30d003c700f1c0034ff31f3cc43f31cfcc7ff31
noncomputable def c844tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc0f3730cd00f3700cd30c37c30d0033430cd
noncomputable def c844tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197389) c844tlrl c844tlrr
noncomputable def c844tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53041) c844tll c844tlr
noncomputable def c844trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x330c23cc0bf3020c3083302f0f343002cc00b3302
noncomputable def c844trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x330f3303cfc0f30c3cc303eccf08f3c2fcf08c033
noncomputable def c844trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13250) c844trll c844trlr
noncomputable def c844trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc3cff033c03cfc0f3cc00fccfccf3f3fcfccc0cf
noncomputable def c844trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfff3f3fcf3ff3fcfcf03f3f0fcf33f3c3fcf
noncomputable def c844trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246735) c844trrl c844trrr
noncomputable def c844tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13299) c844trl c844trr
noncomputable def c844t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50125) c844tl c844tr
noncomputable def c844S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0x3c3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c844t⟩
theorem c844tlll_closed : every (GhostNGram.checkLocal c844M c844S 2) c844tlll.values = true := by
  decide +kernel
theorem c844tllr_closed : every (GhostNGram.checkLocal c844M c844S 2) c844tllr.values = true := by
  decide +kernel
theorem c844tll_closed : every (GhostNGram.checkLocal c844M c844S 2) c844tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15409) c844tlll c844tllr (by decide +kernel) c844tlll_closed c844tllr_closed
theorem c844tlrl_closed : every (GhostNGram.checkLocal c844M c844S 2) c844tlrl.values = true := by
  decide +kernel
theorem c844tlrr_closed : every (GhostNGram.checkLocal c844M c844S 2) c844tlrr.values = true := by
  decide +kernel
theorem c844tlr_closed : every (GhostNGram.checkLocal c844M c844S 2) c844tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197389) c844tlrl c844tlrr (by decide +kernel) c844tlrl_closed c844tlrr_closed
theorem c844tl_closed : every (GhostNGram.checkLocal c844M c844S 2) c844tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53041) c844tll c844tlr (by decide +kernel) c844tll_closed c844tlr_closed
theorem c844trll_closed : every (GhostNGram.checkLocal c844M c844S 2) c844trll.values = true := by
  decide +kernel
theorem c844trlr_closed : every (GhostNGram.checkLocal c844M c844S 2) c844trlr.values = true := by
  decide +kernel
theorem c844trl_closed : every (GhostNGram.checkLocal c844M c844S 2) c844trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13250) c844trll c844trlr (by decide +kernel) c844trll_closed c844trlr_closed
theorem c844trrl_closed : every (GhostNGram.checkLocal c844M c844S 2) c844trrl.values = true := by
  decide +kernel
theorem c844trrr_closed : every (GhostNGram.checkLocal c844M c844S 2) c844trrr.values = true := by
  decide +kernel
theorem c844trr_closed : every (GhostNGram.checkLocal c844M c844S 2) c844trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246735) c844trrl c844trrr (by decide +kernel) c844trrl_closed c844trrr_closed
theorem c844tr_closed : every (GhostNGram.checkLocal c844M c844S 2) c844tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13299) c844trl c844trr (by decide +kernel) c844trl_closed c844trr_closed
theorem c844t_closed : every (GhostNGram.checkLocal c844M c844S 2) c844t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50125) c844tl c844tr (by decide +kernel) c844tl_closed c844tr_closed
noncomputable def c844 : VerifiedNonhalting4 := ⟨c844M,
  GhostNGram.check_neverHalts c844M c844S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c844t_closed)⟩
noncomputable def c845M : Machine 4 := unpackMachine4 8931901217
noncomputable def c845tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccd3f3403103c430dfcc3cf000c3c300cc3ff0
noncomputable def c845tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3ccf3cfccff3c0cf3333c08c3e3cfb0f3
noncomputable def c845t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c845tl c845tr
noncomputable def c845S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c845t⟩
theorem c845tl_closed : every (GhostNGram.checkLocal c845M c845S 1) c845tl.values = true := by
  decide +kernel
theorem c845tr_closed : every (GhostNGram.checkLocal c845M c845S 1) c845tr.values = true := by
  decide +kernel
theorem c845t_closed : every (GhostNGram.checkLocal c845M c845S 1) c845t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c845tl c845tr (by decide +kernel) c845tl_closed c845tr_closed
noncomputable def c845 : VerifiedNonhalting4 := ⟨c845M,
  GhostNGram.check_neverHalts c845M c845S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c845t_closed)⟩
noncomputable def c846M : Machine 4 := unpackMachine4 16611901217
noncomputable def c846tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f340f10c34ccdf3c3ff000c3c30fcc0031
noncomputable def c846tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffccf3cfccff3c0cf3333c08c3e3cfb0f3
noncomputable def c846t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c846tl c846tr
noncomputable def c846S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c846t⟩
theorem c846tl_closed : every (GhostNGram.checkLocal c846M c846S 1) c846tl.values = true := by
  decide +kernel
theorem c846tr_closed : every (GhostNGram.checkLocal c846M c846S 1) c846tr.values = true := by
  decide +kernel
theorem c846t_closed : every (GhostNGram.checkLocal c846M c846S 1) c846t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c846tl c846tr (by decide +kernel) c846tl_closed c846tr_closed
noncomputable def c846 : VerifiedNonhalting4 := ⟨c846M,
  GhostNGram.check_neverHalts c846M c846S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c846t_closed)⟩
noncomputable def c847M : Machine 4 := unpackMachine4 24291901217
noncomputable def c847tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfcd30080f10c34ccdf3c3ff000c3c30fcc0031
noncomputable def c847tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff0ffccf3cfccff3c0cf3330f08c3e3cfb0f3
noncomputable def c847t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3842) c847tl c847tr
noncomputable def c847S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c847t⟩
theorem c847tl_closed : every (GhostNGram.checkLocal c847M c847S 1) c847tl.values = true := by
  decide +kernel
theorem c847tr_closed : every (GhostNGram.checkLocal c847M c847S 1) c847tr.values = true := by
  decide +kernel
theorem c847t_closed : every (GhostNGram.checkLocal c847M c847S 1) c847t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3842) c847tl c847tr (by decide +kernel) c847tl_closed c847tr_closed
noncomputable def c847 : VerifiedNonhalting4 := ⟨c847M,
  GhostNGram.check_neverHalts c847M c847S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c847t_closed)⟩
noncomputable def c848M : Machine 4 := unpackMachine4 100221297
noncomputable def c848tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3c0f100fc4fc313f0300c31003c700f03c030f030000c30030003c00c0c
noncomputable def c848tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x303f0c0f30fecc0f830fef000c3302fcc0830cd00c37c30dcc334303e
noncomputable def c848t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246769) c848tl c848tr
noncomputable def c848S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 5 3 2 0xfcc3f00), c848t⟩
theorem c848tl_closed : every (GhostNGram.checkLocal c848M c848S 2) c848tl.values = true := by
  decide +kernel
theorem c848tr_closed : every (GhostNGram.checkLocal c848M c848S 2) c848tr.values = true := by
  decide +kernel
theorem c848t_closed : every (GhostNGram.checkLocal c848M c848S 2) c848t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246769) c848tl c848tr (by decide +kernel) c848tl_closed c848tr_closed
noncomputable def c848 : VerifiedNonhalting4 := ⟨c848M,
  GhostNGram.check_neverHalts c848M c848S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c848t_closed)⟩
noncomputable def c849M : Machine 4 := unpackMachine4 164221297
noncomputable def c849t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc0c30cd0cc08303e030c400f1000c0f03003030030d
noncomputable def c849S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 2 3 2 0xc0), c849t⟩
theorem c849t_closed : every (GhostNGram.checkLocal c849M c849S 2) c849t.values = true := by
  decide +kernel
noncomputable def c849 : VerifiedNonhalting4 := ⟨c849M,
  GhostNGram.check_neverHalts c849M c849S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c849t_closed)⟩
noncomputable def c850M : Machine 4 := unpackMachine4 228221297
noncomputable def c850tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30d333400c00c40f1fcc3cf000c3c300cc3ff0
noncomputable def c850tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0cc3e3cf80033c080c20008c020c083c2
noncomputable def c850t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c850tl c850tr
noncomputable def c850S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c850t⟩
theorem c850tl_closed : every (GhostNGram.checkLocal c850M c850S 1) c850tl.values = true := by
  decide +kernel
theorem c850tr_closed : every (GhostNGram.checkLocal c850M c850S 1) c850tr.values = true := by
  decide +kernel
theorem c850t_closed : every (GhostNGram.checkLocal c850M c850S 1) c850t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c850tl c850tr (by decide +kernel) c850tl_closed c850tr_closed
noncomputable def c850 : VerifiedNonhalting4 := ⟨c850M,
  GhostNGram.check_neverHalts c850M c850S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c850t_closed)⟩
noncomputable def c851M : Machine 4 := unpackMachine4 420221297
noncomputable def c851tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c400c00c7cf000c3c30fcc3ff0
noncomputable def c851tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0cf3e000cf023334fcd3008c3e
noncomputable def c851t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 781) c851tl c851tr
noncomputable def c851S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c851t⟩
theorem c851tl_closed : every (GhostNGram.checkLocal c851M c851S 1) c851tl.values = true := by
  decide +kernel
theorem c851tr_closed : every (GhostNGram.checkLocal c851M c851S 1) c851tr.values = true := by
  decide +kernel
theorem c851t_closed : every (GhostNGram.checkLocal c851M c851S 1) c851t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 781) c851tl c851tr (by decide +kernel) c851tl_closed c851tr_closed
noncomputable def c851 : VerifiedNonhalting4 := ⟨c851M,
  GhostNGram.check_neverHalts c851M c851S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c851t_closed)⟩
noncomputable def c852M : Machine 4 := unpackMachine4 548221297
noncomputable def c852tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30d003003103c7cf000c3c30fcc3ff0
noncomputable def c852tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0cf3e000cf023f340023008c3e
noncomputable def c852t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c852tl c852tr
noncomputable def c852S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c852t⟩
theorem c852tl_closed : every (GhostNGram.checkLocal c852M c852S 1) c852tl.values = true := by
  decide +kernel
theorem c852tr_closed : every (GhostNGram.checkLocal c852M c852S 1) c852tr.values = true := by
  decide +kernel
theorem c852t_closed : every (GhostNGram.checkLocal c852M c852S 1) c852t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c852tl c852tr (by decide +kernel) c852tl_closed c852tr_closed
noncomputable def c852 : VerifiedNonhalting4 := ⟨c852M,
  GhostNGram.check_neverHalts c852M c852S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c852t_closed)⟩
noncomputable def c853M : Machine 4 := unpackMachine4 612221297
noncomputable def c853tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c400c00c7cf000c3c30fcc3ff0
noncomputable def c853tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0cf3e000cf023334fcd3008c3e
noncomputable def c853t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 781) c853tl c853tr
noncomputable def c853S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c853t⟩
theorem c853tl_closed : every (GhostNGram.checkLocal c853M c853S 1) c853tl.values = true := by
  decide +kernel
theorem c853tr_closed : every (GhostNGram.checkLocal c853M c853S 1) c853tr.values = true := by
  decide +kernel
theorem c853t_closed : every (GhostNGram.checkLocal c853M c853S 1) c853t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 781) c853tl c853tr (by decide +kernel) c853tl_closed c853tr_closed
noncomputable def c853 : VerifiedNonhalting4 := ⟨c853M,
  GhostNGram.check_neverHalts c853M c853S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c853t_closed)⟩
noncomputable def c854M : Machine 4 := unpackMachine4 804221297
noncomputable def c854tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xbbaf8851cd00eb800674cbbae0451cd0000621473403af8851cd2eeb800671400003c51c52f35800018000000000600055800018003ae0019c500eb8114734
noncomputable def c854tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x3ae0469ae6eeb811a6b9bbae00026840028003c2d75e6000f0b40000f10281bbae0001036eeb800028103ae01d1d32eeb807474c0000000ca040000078815
noncomputable def c854tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3224312506188) c854tll c854tlr
noncomputable def c854trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x75ca0000c09d798000302001c3c43575d770f10d5d03ae000e7840eb807884dbbae01e21340eb80789c103af8869ae6eebe21a6b9bbae01e2705d770008d5d
noncomputable def c854trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x75dc3c42f4c0070078bd375dc000ef4dd770008bd3001c3c42f4c0068f10a6a75da3c429a9d798003a6275e600016380028078a4275da00229a9d770000b9b
noncomputable def c854tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 671090062) c854trl c854trr
noncomputable def c854t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 102868665) c854tl c854tr
noncomputable def c854S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x781e2000200018000), (unpackWindows 7 3 5 0x1775c0ebbaf375dc00380028000), c854t⟩
theorem c854tll_closed : every (GhostNGram.checkLocal c854M c854S 2) c854tll.values = true := by
  decide +kernel
theorem c854tlr_closed : every (GhostNGram.checkLocal c854M c854S 2) c854tlr.values = true := by
  decide +kernel
theorem c854tl_closed : every (GhostNGram.checkLocal c854M c854S 2) c854tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3224312506188) c854tll c854tlr (by decide +kernel) c854tll_closed c854tlr_closed
theorem c854trl_closed : every (GhostNGram.checkLocal c854M c854S 2) c854trl.values = true := by
  decide +kernel
theorem c854trr_closed : every (GhostNGram.checkLocal c854M c854S 2) c854trr.values = true := by
  decide +kernel
theorem c854tr_closed : every (GhostNGram.checkLocal c854M c854S 2) c854tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 671090062) c854trl c854trr (by decide +kernel) c854trl_closed c854trr_closed
theorem c854t_closed : every (GhostNGram.checkLocal c854M c854S 2) c854t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 102868665) c854tl c854tr (by decide +kernel) c854tl_closed c854tr_closed
noncomputable def c854 : VerifiedNonhalting4 := ⟨c854M,
  GhostNGram.check_neverHalts c854M c854S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c854t_closed)⟩
noncomputable def c855M : Machine 4 := unpackMachine4 868221297
noncomputable def c855t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x333003cc30c20c33433020c0f80c31003c40c0c000c0f03000c30030d
noncomputable def c855S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 2 3 2 0xc0), c855t⟩
theorem c855t_closed : every (GhostNGram.checkLocal c855M c855S 2) c855t.values = true := by
  decide +kernel
noncomputable def c855 : VerifiedNonhalting4 := ⟨c855M,
  GhostNGram.check_neverHalts c855M c855S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c855t_closed)⟩
noncomputable def c856M : Machine 4 := unpackMachine4 1060221297
noncomputable def c856tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xf0d00fc4030d030c4f30c3fc3000f13c030f3f03ffc0f0f0000c0f030033c00c0c
noncomputable def c856tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf0fcfcff3f03cc033303ccfccf30f3f8303e0c3f833020cf343fcd0fc0bc033
noncomputable def c856t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12493) c856tl c856tr
noncomputable def c856S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0xf0c0), c856t⟩
theorem c856tl_closed : every (GhostNGram.checkLocal c856M c856S 2) c856tl.values = true := by
  decide +kernel
theorem c856tr_closed : every (GhostNGram.checkLocal c856M c856S 2) c856tr.values = true := by
  decide +kernel
theorem c856t_closed : every (GhostNGram.checkLocal c856M c856S 2) c856t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12493) c856tl c856tr (by decide +kernel) c856tl_closed c856tr_closed
noncomputable def c856 : VerifiedNonhalting4 := ⟨c856M,
  GhostNGram.check_neverHalts c856M c856S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c856t_closed)⟩
noncomputable def c857M : Machine 4 := unpackMachine4 1124221297
noncomputable def c857tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c400c00c7cf000c3c30fcc3ff0
noncomputable def c857tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcccf3e00ccf023334fcd3008c3e
noncomputable def c857t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 781) c857tl c857tr
noncomputable def c857S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c857t⟩
theorem c857tl_closed : every (GhostNGram.checkLocal c857M c857S 1) c857tl.values = true := by
  decide +kernel
theorem c857tr_closed : every (GhostNGram.checkLocal c857M c857S 1) c857tr.values = true := by
  decide +kernel
theorem c857t_closed : every (GhostNGram.checkLocal c857M c857S 1) c857t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 781) c857tl c857tr (by decide +kernel) c857tl_closed c857tr_closed
noncomputable def c857 : VerifiedNonhalting4 := ⟨c857M,
  GhostNGram.check_neverHalts c857M c857S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c857t_closed)⟩
noncomputable def c858M : Machine 4 := unpackMachine4 1188221297
noncomputable def c858tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf1ffc000c00c7f3000c3c300cc3cf0
noncomputable def c858tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33330f8f3e00ccf023334fcd30080c2
noncomputable def c858t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 781) c858tl c858tr
noncomputable def c858S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c858t⟩
theorem c858tl_closed : every (GhostNGram.checkLocal c858M c858S 1) c858tl.values = true := by
  decide +kernel
theorem c858tr_closed : every (GhostNGram.checkLocal c858M c858S 1) c858tr.values = true := by
  decide +kernel
theorem c858t_closed : every (GhostNGram.checkLocal c858M c858S 1) c858t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 781) c858tl c858tr (by decide +kernel) c858tl_closed c858tr_closed
noncomputable def c858 : VerifiedNonhalting4 := ⟨c858M,
  GhostNGram.check_neverHalts c858M c858S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c858t_closed)⟩
noncomputable def c859M : Machine 4 := unpackMachine4 1252221297
noncomputable def c859tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30d003003103c7cf000c3c30fcc3ff0
noncomputable def c859tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f300cc33303ccc3e3f34c023c08f3e
noncomputable def c859t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c859tl c859tr
noncomputable def c859S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c859t⟩
theorem c859tl_closed : every (GhostNGram.checkLocal c859M c859S 1) c859tl.values = true := by
  decide +kernel
theorem c859tr_closed : every (GhostNGram.checkLocal c859M c859S 1) c859tr.values = true := by
  decide +kernel
theorem c859t_closed : every (GhostNGram.checkLocal c859M c859S 1) c859t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c859tl c859tr (by decide +kernel) c859tl_closed c859tr_closed
noncomputable def c859 : VerifiedNonhalting4 := ⟨c859M,
  GhostNGram.check_neverHalts c859M c859S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c859t_closed)⟩
noncomputable def c860M : Machine 4 := unpackMachine4 100221397
noncomputable def c860tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc7ff00033f3000c3c300cc3cf0
noncomputable def c860tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc3e3cf8c020c34ccd3f34f02
noncomputable def c860t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c860tl c860tr
noncomputable def c860S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c860t⟩
theorem c860tl_closed : every (GhostNGram.checkLocal c860M c860S 1) c860tl.values = true := by
  decide +kernel
theorem c860tr_closed : every (GhostNGram.checkLocal c860M c860S 1) c860tr.values = true := by
  decide +kernel
theorem c860t_closed : every (GhostNGram.checkLocal c860M c860S 1) c860t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c860tl c860tr (by decide +kernel) c860tl_closed c860tr_closed
noncomputable def c860 : VerifiedNonhalting4 := ⟨c860M,
  GhostNGram.check_neverHalts c860M c860S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c860t_closed)⟩
noncomputable def c861M : Machine 4 := unpackMachine4 164221397
noncomputable def c861tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c430c00c4331f3c3ff000c3c30fcc000c
noncomputable def c861tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f08c3e3cf8f023334fcd3008cc2
noncomputable def c861t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 781) c861tl c861tr
noncomputable def c861S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c861t⟩
theorem c861tl_closed : every (GhostNGram.checkLocal c861M c861S 1) c861tl.values = true := by
  decide +kernel
theorem c861tr_closed : every (GhostNGram.checkLocal c861M c861S 1) c861tr.values = true := by
  decide +kernel
theorem c861t_closed : every (GhostNGram.checkLocal c861M c861S 1) c861t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 781) c861tl c861tr (by decide +kernel) c861tl_closed c861tr_closed
noncomputable def c861 : VerifiedNonhalting4 := ⟨c861M,
  GhostNGram.check_neverHalts c861M c861S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c861t_closed)⟩
noncomputable def c862M : Machine 4 := unpackMachine4 228221397
noncomputable def c862tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30d003003103c7cf000c3c30fcc3ff0
noncomputable def c862tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc3e3cf83023f340023008f02
noncomputable def c862t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c862tl c862tr
noncomputable def c862S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c862t⟩
theorem c862tl_closed : every (GhostNGram.checkLocal c862M c862S 1) c862tl.values = true := by
  decide +kernel
theorem c862tr_closed : every (GhostNGram.checkLocal c862M c862S 1) c862tr.values = true := by
  decide +kernel
theorem c862t_closed : every (GhostNGram.checkLocal c862M c862S 1) c862t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c862tl c862tr (by decide +kernel) c862tl_closed c862tr_closed
noncomputable def c862 : VerifiedNonhalting4 := ⟨c862M,
  GhostNGram.check_neverHalts c862M c862S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c862t_closed)⟩
noncomputable def c863M : Machine 4 := unpackMachine4 420221397
noncomputable def c863t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcc3e3cf8c023334fcd3c080f10030031f3c0030f0c3f30ffc030d
noncomputable def c863S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c863t⟩
theorem c863t_closed : every (GhostNGram.checkLocal c863M c863S 1) c863t.values = true := by
  decide +kernel
noncomputable def c863 : VerifiedNonhalting4 := ⟨c863M,
  GhostNGram.check_neverHalts c863M c863S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c863t_closed)⟩
noncomputable def c864M : Machine 4 := unpackMachine4 484221397
noncomputable def c864t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcc3e3cf8c023334fcd3c080f10030031f3c0030f0c3f30ffc030d
noncomputable def c864S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c864t⟩
theorem c864t_closed : every (GhostNGram.checkLocal c864M c864S 1) c864t.values = true := by
  decide +kernel
noncomputable def c864 : VerifiedNonhalting4 := ⟨c864M,
  GhostNGram.check_neverHalts c864M c864S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c864t_closed)⟩
noncomputable def c865M : Machine 4 := unpackMachine4 548221397
noncomputable def c865tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c400c00c7cf000c3c30fcc3ff0
noncomputable def c865tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc3e3cf8c023334fcd0008f02
noncomputable def c865t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 781) c865tl c865tr
noncomputable def c865S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c865t⟩
theorem c865tl_closed : every (GhostNGram.checkLocal c865M c865S 1) c865tl.values = true := by
  decide +kernel
theorem c865tr_closed : every (GhostNGram.checkLocal c865M c865S 1) c865tr.values = true := by
  decide +kernel
theorem c865t_closed : every (GhostNGram.checkLocal c865M c865S 1) c865t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 781) c865tl c865tr (by decide +kernel) c865tl_closed c865tr_closed
noncomputable def c865 : VerifiedNonhalting4 := ⟨c865M,
  GhostNGram.check_neverHalts c865M c865S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c865t_closed)⟩
noncomputable def c866M : Machine 4 := unpackMachine4 612221397
noncomputable def c866t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcc3e3cf8c023334fcd3c080f10030031f3c0030f0c3f30ffc030d
noncomputable def c866S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c866t⟩
theorem c866t_closed : every (GhostNGram.checkLocal c866M c866S 1) c866t.values = true := by
  decide +kernel
noncomputable def c866 : VerifiedNonhalting4 := ⟨c866M,
  GhostNGram.check_neverHalts c866M c866S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c866t_closed)⟩
noncomputable def c867M : Machine 4 := unpackMachine4 740221397
noncomputable def c867tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x310cc7ff0003030c3cc3f3000c0c30f0c3cf0
noncomputable def c867tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3e00cccc23f08c3e3f34c020c340cd3334f02
noncomputable def c867t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c867tl c867tr
noncomputable def c867S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c867t⟩
theorem c867tl_closed : every (GhostNGram.checkLocal c867M c867S 1) c867tl.values = true := by
  decide +kernel
theorem c867tr_closed : every (GhostNGram.checkLocal c867M c867S 1) c867tr.values = true := by
  decide +kernel
theorem c867t_closed : every (GhostNGram.checkLocal c867M c867S 1) c867t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c867tl c867tr (by decide +kernel) c867tl_closed c867tr_closed
noncomputable def c867 : VerifiedNonhalting4 := ⟨c867M,
  GhostNGram.check_neverHalts c867M c867S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c867t_closed)⟩
noncomputable def c868M : Machine 4 := unpackMachine4 868221397
noncomputable def c868t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xccc3e3cf8c023334fcd3c080f10030031f3c0030f0c3f30ffc030d
noncomputable def c868S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c868t⟩
theorem c868t_closed : every (GhostNGram.checkLocal c868M c868S 1) c868t.values = true := by
  decide +kernel
noncomputable def c868 : VerifiedNonhalting4 := ⟨c868M,
  GhostNGram.check_neverHalts c868M c868S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c868t_closed)⟩
noncomputable def c869M : Machine 4 := unpackMachine4 1124221397
noncomputable def c869t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xccc3e3cf8c023334fcd3c080f10030031f3c0030f0c3f30ffc030d
noncomputable def c869S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c869t⟩
theorem c869t_closed : every (GhostNGram.checkLocal c869M c869S 1) c869t.values = true := by
  decide +kernel
noncomputable def c869 : VerifiedNonhalting4 := ⟨c869M,
  GhostNGram.check_neverHalts c869M c869S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c869t_closed)⟩
noncomputable def c870M : Machine 4 := unpackMachine4 1188221397
noncomputable def c870tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf1ffc000c00c7f3000c3c300cc3cf0
noncomputable def c870tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xccc3e3cf8f023334fcd30080c2
noncomputable def c870t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 781) c870tl c870tr
noncomputable def c870S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c870t⟩
theorem c870tl_closed : every (GhostNGram.checkLocal c870M c870S 1) c870tl.values = true := by
  decide +kernel
theorem c870tr_closed : every (GhostNGram.checkLocal c870M c870S 1) c870tr.values = true := by
  decide +kernel
theorem c870t_closed : every (GhostNGram.checkLocal c870M c870S 1) c870t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 781) c870tl c870tr (by decide +kernel) c870tl_closed c870tr_closed
noncomputable def c870 : VerifiedNonhalting4 := ⟨c870M,
  GhostNGram.check_neverHalts c870M c870S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c870t_closed)⟩
noncomputable def c871M : Machine 4 := unpackMachine4 1252221397
noncomputable def c871tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30d003003103c7cf000c3c30fcc3ff0
noncomputable def c871tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcc03303ccc3e3f34c023c08f3e
noncomputable def c871t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c871tl c871tr
noncomputable def c871S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c871t⟩
theorem c871tl_closed : every (GhostNGram.checkLocal c871M c871S 1) c871tl.values = true := by
  decide +kernel
theorem c871tr_closed : every (GhostNGram.checkLocal c871M c871S 1) c871tr.values = true := by
  decide +kernel
theorem c871t_closed : every (GhostNGram.checkLocal c871M c871S 1) c871t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c871tl c871tr (by decide +kernel) c871tl_closed c871tr_closed
noncomputable def c871 : VerifiedNonhalting4 := ⟨c871M,
  GhostNGram.check_neverHalts c871M c871S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c871t_closed)⟩
noncomputable def c872M : Machine 4 := unpackMachine4 100221497
noncomputable def c872tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x1fb5e20c9e07ed6000e7800fb00039e003ecc9e27000fb41989c003ec39e27000fb4e789c000003c51e51fb5800048c00018851e5005580001800000000060169300001804ed600006000fb00789c0
noncomputable def c872tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0xfdc193c2d03f788330b40fd8073c2d000a000f0b76b48003d997ed63c4189569d8003c2d00003c40a04000000328100018830a05fb5b2739e07ed7064e781fb58e739e07ed739ce7800000078815
noncomputable def c872tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2179025287648) c872tll c872tlr
noncomputable def c872trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x169d800058e001f39e21b4002800058e001e39e21b76b4807886d001f06621b4007b27886d001ecc4f7640078073dd9001e3c4f764000331063d03f6c9cf0b40fdce73c2d00013c418f4007cf13dd9
noncomputable def c872trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x1f3c42d4c0078078b53001e3c42d4c0fdce785cedad20000c0c007b310b5303f639e17380fd80785ce03f706617380028078a42000acc428c8002cf10a3203f6000d7380fdb2785ce
noncomputable def c872tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 686885426) c872trl c872trr
noncomputable def c872t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 68063542317) c872tl c872tr
noncomputable def c872S : GhostNGram.Certificate 4 := ⟨(unpackWindows 16 3 5 0x9cf0c9e073c419800f139cd9398e73832601ce78833101e2188300018000), (unpackWindows 7 3 5 0x7ed69d800f7ed7b5a40028000), c872t⟩
theorem c872tll_closed : every (GhostNGram.checkLocal c872M c872S 2) c872tll.values = true := by
  decide +kernel
theorem c872tlr_closed : every (GhostNGram.checkLocal c872M c872S 2) c872tlr.values = true := by
  decide +kernel
theorem c872tl_closed : every (GhostNGram.checkLocal c872M c872S 2) c872tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2179025287648) c872tll c872tlr (by decide +kernel) c872tll_closed c872tlr_closed
theorem c872trl_closed : every (GhostNGram.checkLocal c872M c872S 2) c872trl.values = true := by
  decide +kernel
theorem c872trr_closed : every (GhostNGram.checkLocal c872M c872S 2) c872trr.values = true := by
  decide +kernel
theorem c872tr_closed : every (GhostNGram.checkLocal c872M c872S 2) c872tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 686885426) c872trl c872trr (by decide +kernel) c872trl_closed c872trr_closed
theorem c872t_closed : every (GhostNGram.checkLocal c872M c872S 2) c872t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 68063542317) c872tl c872tr (by decide +kernel) c872tl_closed c872tr_closed
noncomputable def c872 : VerifiedNonhalting4 := ⟨c872M,
  GhostNGram.check_neverHalts c872M c872S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c872t_closed)⟩
noncomputable def c873M : Machine 4 := unpackMachine4 164221497
noncomputable def c873tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3c4c0f13f0c43c31cf0c7fc31ff0f33c3c3f0f00c3c000c0f0300f0f00c31
noncomputable def c873tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf303fcc0f303efcc08303e0cc0f30cd0cc0bc30d00c34c30d0c334f302
noncomputable def c873t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246001) c873tl c873tr
noncomputable def c873S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 7 3 2 0x3f3f30fc300), c873t⟩
theorem c873tl_closed : every (GhostNGram.checkLocal c873M c873S 2) c873tl.values = true := by
  decide +kernel
theorem c873tr_closed : every (GhostNGram.checkLocal c873M c873S 2) c873tr.values = true := by
  decide +kernel
theorem c873t_closed : every (GhostNGram.checkLocal c873M c873S 2) c873t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246001) c873tl c873tr (by decide +kernel) c873tl_closed c873tr_closed
noncomputable def c873 : VerifiedNonhalting4 := ⟨c873M,
  GhostNGram.check_neverHalts c873M c873S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c873t_closed)⟩
noncomputable def c874M : Machine 4 := unpackMachine4 228221497
noncomputable def c874tllll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3fc300f0c33c303f0c0f030000c03030cc0c3f030
noncomputable def c874tlllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcc0f0003c0c0f330f0cccc0f330fccc33cf0
noncomputable def c874tlll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13104) c874tllll c874tlllr
noncomputable def c874tllrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xccf3fc3c00cf33c3cfc0f00c3c0f0f0fc3c
noncomputable def c874tllrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc0c7ff3c000c73f3c3ccf3f33c0fcf0ff3c
noncomputable def c874tllr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209724) c874tllrl c874tllrr
noncomputable def c874tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61500) c874tlll c874tllr
noncomputable def c874tlrll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcc4fc31ff0c43c313c0c7f031030c73c31
noncomputable def c874tlrlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c4ff31ffcc43f31cccc4f331fccc73f31
noncomputable def c874tlrl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13105) c874tlrll c874tlrlr
noncomputable def c874tlrrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33037f00d03037300d30037c00d0c034f00d
noncomputable def c874tlrrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcc34c30df0c37fc0d0f0373c0d3f034030d
noncomputable def c874tlrr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 248845) c874tlrrl c874tlrrr
noncomputable def c874tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13) c874tlrl c874tlrr
noncomputable def c874tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208945) c874tll c874tlr
noncomputable def c874trlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f0cd0c33730cd3c334c0cd3cc37f30d00337c0cd
noncomputable def c874trllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf0f37fccd30f373ccd33337cccd0f334fccd
noncomputable def c874trll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3277) c874trlll c874trllr
noncomputable def c874trlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3f00bcc020f00bf002f000830023c008cc02
noncomputable def c874trlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc308c0c2f0308f30230c0bc3020cc0bf302
noncomputable def c874trlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261122) c874trlrl c874trlrr
noncomputable def c874trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49154) c874trll c874trlr
noncomputable def c874trrll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfcf0bfcc23cf083cc2fc308ccc2f3308fcc2
noncomputable def c874trrlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf03f8c33ef0cfbcc3ef00f8303e330f83c3e
noncomputable def c874trrl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49214) c874trrll c874trrlr
noncomputable def c874trrrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3cc0ffc030cc0c3c030c00cf003fc00cfc03
noncomputable def c874trrrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfcf0ffcc33cf0c3cc30c30cf0c3fc30cfcc3
noncomputable def c874trrr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258819) c874trrrl c874trrrr
noncomputable def c874trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 249086) c874trrl c874trrr
noncomputable def c874tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61634) c874trl c874trr
noncomputable def c874t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209677) c874tl c874tr
noncomputable def c874S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30ccc00), (unpackWindows 7 3 2 0x3f3f30fc300), c874t⟩
theorem c874tllll_closed : every (GhostNGram.checkLocal c874M c874S 2) c874tllll.values = true := by
  decide +kernel
theorem c874tlllr_closed : every (GhostNGram.checkLocal c874M c874S 2) c874tlllr.values = true := by
  decide +kernel
theorem c874tlll_closed : every (GhostNGram.checkLocal c874M c874S 2) c874tlll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13104) c874tllll c874tlllr (by decide +kernel) c874tllll_closed c874tlllr_closed
theorem c874tllrl_closed : every (GhostNGram.checkLocal c874M c874S 2) c874tllrl.values = true := by
  decide +kernel
theorem c874tllrr_closed : every (GhostNGram.checkLocal c874M c874S 2) c874tllrr.values = true := by
  decide +kernel
theorem c874tllr_closed : every (GhostNGram.checkLocal c874M c874S 2) c874tllr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209724) c874tllrl c874tllrr (by decide +kernel) c874tllrl_closed c874tllrr_closed
theorem c874tll_closed : every (GhostNGram.checkLocal c874M c874S 2) c874tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61500) c874tlll c874tllr (by decide +kernel) c874tlll_closed c874tllr_closed
theorem c874tlrll_closed : every (GhostNGram.checkLocal c874M c874S 2) c874tlrll.values = true := by
  decide +kernel
theorem c874tlrlr_closed : every (GhostNGram.checkLocal c874M c874S 2) c874tlrlr.values = true := by
  decide +kernel
theorem c874tlrl_closed : every (GhostNGram.checkLocal c874M c874S 2) c874tlrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13105) c874tlrll c874tlrlr (by decide +kernel) c874tlrll_closed c874tlrlr_closed
theorem c874tlrrl_closed : every (GhostNGram.checkLocal c874M c874S 2) c874tlrrl.values = true := by
  decide +kernel
theorem c874tlrrr_closed : every (GhostNGram.checkLocal c874M c874S 2) c874tlrrr.values = true := by
  decide +kernel
theorem c874tlrr_closed : every (GhostNGram.checkLocal c874M c874S 2) c874tlrr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 248845) c874tlrrl c874tlrrr (by decide +kernel) c874tlrrl_closed c874tlrrr_closed
theorem c874tlr_closed : every (GhostNGram.checkLocal c874M c874S 2) c874tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13) c874tlrl c874tlrr (by decide +kernel) c874tlrl_closed c874tlrr_closed
theorem c874tl_closed : every (GhostNGram.checkLocal c874M c874S 2) c874tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208945) c874tll c874tlr (by decide +kernel) c874tll_closed c874tlr_closed
theorem c874trlll_closed : every (GhostNGram.checkLocal c874M c874S 2) c874trlll.values = true := by
  decide +kernel
theorem c874trllr_closed : every (GhostNGram.checkLocal c874M c874S 2) c874trllr.values = true := by
  decide +kernel
theorem c874trll_closed : every (GhostNGram.checkLocal c874M c874S 2) c874trll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3277) c874trlll c874trllr (by decide +kernel) c874trlll_closed c874trllr_closed
theorem c874trlrl_closed : every (GhostNGram.checkLocal c874M c874S 2) c874trlrl.values = true := by
  decide +kernel
theorem c874trlrr_closed : every (GhostNGram.checkLocal c874M c874S 2) c874trlrr.values = true := by
  decide +kernel
theorem c874trlr_closed : every (GhostNGram.checkLocal c874M c874S 2) c874trlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261122) c874trlrl c874trlrr (by decide +kernel) c874trlrl_closed c874trlrr_closed
theorem c874trl_closed : every (GhostNGram.checkLocal c874M c874S 2) c874trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49154) c874trll c874trlr (by decide +kernel) c874trll_closed c874trlr_closed
theorem c874trrll_closed : every (GhostNGram.checkLocal c874M c874S 2) c874trrll.values = true := by
  decide +kernel
theorem c874trrlr_closed : every (GhostNGram.checkLocal c874M c874S 2) c874trrlr.values = true := by
  decide +kernel
theorem c874trrl_closed : every (GhostNGram.checkLocal c874M c874S 2) c874trrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49214) c874trrll c874trrlr (by decide +kernel) c874trrll_closed c874trrlr_closed
theorem c874trrrl_closed : every (GhostNGram.checkLocal c874M c874S 2) c874trrrl.values = true := by
  decide +kernel
theorem c874trrrr_closed : every (GhostNGram.checkLocal c874M c874S 2) c874trrrr.values = true := by
  decide +kernel
theorem c874trrr_closed : every (GhostNGram.checkLocal c874M c874S 2) c874trrr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258819) c874trrrl c874trrrr (by decide +kernel) c874trrrl_closed c874trrrr_closed
theorem c874trr_closed : every (GhostNGram.checkLocal c874M c874S 2) c874trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 249086) c874trrl c874trrr (by decide +kernel) c874trrl_closed c874trrr_closed
theorem c874tr_closed : every (GhostNGram.checkLocal c874M c874S 2) c874tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61634) c874trl c874trr (by decide +kernel) c874trl_closed c874trr_closed
theorem c874t_closed : every (GhostNGram.checkLocal c874M c874S 2) c874t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209677) c874tl c874tr (by decide +kernel) c874tl_closed c874tr_closed
noncomputable def c874 : VerifiedNonhalting4 := ⟨c874M,
  GhostNGram.check_neverHalts c874M c874S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c874t_closed)⟩
noncomputable def c875M : Machine 4 := unpackMachine4 740221497
noncomputable def c875tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c403c00c7cf000c3c30fcc3ff0
noncomputable def c875tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cccf3e30ccf023334fcd3008c3e
noncomputable def c875t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 781) c875tl c875tr
noncomputable def c875S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c875t⟩
theorem c875tl_closed : every (GhostNGram.checkLocal c875M c875S 1) c875tl.values = true := by
  decide +kernel
theorem c875tr_closed : every (GhostNGram.checkLocal c875M c875S 1) c875tr.values = true := by
  decide +kernel
theorem c875t_closed : every (GhostNGram.checkLocal c875M c875S 1) c875t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 781) c875tl c875tr (by decide +kernel) c875tl_closed c875tr_closed
noncomputable def c875 : VerifiedNonhalting4 := ⟨c875M,
  GhostNGram.check_neverHalts c875M c875S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c875t_closed)⟩
noncomputable def c876M : Machine 4 := unpackMachine4 804221497
noncomputable def c876tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x26b9b2d05bc0000000ca066b9a2d05bc9ae63a416f00b9a2d05bc02e6cb416f000022d05940000cb416526f3800018000000000600053800018000003a416500b98e905bc
noncomputable def c876tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0xb9807463d9ae601d18f40b9d19642d9ae764590b4000519642d9ae746590b57378003a1d000164590b400000746150000cb20a040000e8c281000a000e8740b9d91642d
noncomputable def c876tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 36471425) c876tll c876tlr
noncomputable def c876trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0xb98e8c7d99ae63a31f640b9b2c87d902e68b21f666b9a2c87d99ae6cb21f657358e8cb4d02e6000df45735b2c8b4d5cd68b22d34005b2c8b4d00163a32d366b980037d1
noncomputable def c876trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x5d1969c35cd7465a70c005d9169c3001601d270d73580749c35cd7645a70d737d196822000a01d20c9737d9168225cde0000e38002d916822000b465a0897378074832
noncomputable def c876tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 671089550) c876trl c876trr
noncomputable def c876t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1512868685) c876tl c876tr
noncomputable def c876S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0xa32d645803a0e8c65908b200018000), (unpackWindows 7 3 5 0x135cc0b9ae6f5cd6002c0028000), c876t⟩
theorem c876tll_closed : every (GhostNGram.checkLocal c876M c876S 2) c876tll.values = true := by
  decide +kernel
theorem c876tlr_closed : every (GhostNGram.checkLocal c876M c876S 2) c876tlr.values = true := by
  decide +kernel
theorem c876tl_closed : every (GhostNGram.checkLocal c876M c876S 2) c876tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 36471425) c876tll c876tlr (by decide +kernel) c876tll_closed c876tlr_closed
theorem c876trl_closed : every (GhostNGram.checkLocal c876M c876S 2) c876trl.values = true := by
  decide +kernel
theorem c876trr_closed : every (GhostNGram.checkLocal c876M c876S 2) c876trr.values = true := by
  decide +kernel
theorem c876tr_closed : every (GhostNGram.checkLocal c876M c876S 2) c876tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 671089550) c876trl c876trr (by decide +kernel) c876trl_closed c876trr_closed
theorem c876t_closed : every (GhostNGram.checkLocal c876M c876S 2) c876t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1512868685) c876tl c876tr (by decide +kernel) c876tl_closed c876tr_closed
noncomputable def c876 : VerifiedNonhalting4 := ⟨c876M,
  GhostNGram.check_neverHalts c876M c876S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c876t_closed)⟩
noncomputable def c877M : Machine 4 := unpackMachine4 868221497
noncomputable def c877tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x2ea843ab1175aa10eac45d6a01bab12b5a806eac40016843ab10000590e59400003939652b13800018000000000600053800018000008439650005806eac4
noncomputable def c877tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x175acaceac4ad6b2b3ab12b5a8e4eac400172b3ab100bacaceac4ad6b643ab100ba8e4eac40017643ab100bad90eac45d6b643ab1175a8e4eac4
noncomputable def c877tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2979265571524) c877tlll c877tllr
noncomputable def c877tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x4ac842d02ea01cad16b58800391d000084210b4000590842d000001c9854002800391d00008420a04000590828100003930a05758800391d
noncomputable def c877tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x5cac845502eb2b211540bad9084555d6b6421156b5ad9084555d6a8421156b5aa108455ad6a01cad14005a10845502ea8421154005d908455
noncomputable def c877tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1604841843525) c877tlrl c877tlrr
noncomputable def c877tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 12929) c877tll c877tlr
noncomputable def c877trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x5d628421c8ab58a108722ad620000e38002a10872202e28421c8ab5a8e56455000a0000e380ba8e56455ad6b2b211540058e564555d6a3959155758800038e
noncomputable def c877trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2b588e56722000a01c9ccab58cac872202e23959c897588e56722000b2b21c880b8cac872202e36421c89758d908722ad636421c89758cac8722
noncomputable def c877trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 764446498) c877trll c877trlr
noncomputable def c877trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x5d9088bb02eb64222ec0baa1088bb5d6a84222eeb5aa1088bb02ea000e2eeb5a80038bbad62000dd29758807275aad6201c9d68005a1088bb
noncomputable def c877trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x175a8e568bbad6a395a2ed75a80728bbad6a01ca2ec0ba8e568bb5d6b2b222eeb5acac88bbad6b64222ec005cac88bb02eb2b222ec00580728bb
noncomputable def c877trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1604934731963) c877trrl c877trrr
noncomputable def c877tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 49526355786) c877trl c877trr
noncomputable def c877t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1604919788629) c877tl c877tr
noncomputable def c877S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x39580394ac8b21084200018000), (unpackWindows 8 3 5 0xad6abad40bad6b15d62002c0028000), c877t⟩
theorem c877tlll_closed : every (GhostNGram.checkLocal c877M c877S 2) c877tlll.values = true := by
  decide +kernel
theorem c877tllr_closed : every (GhostNGram.checkLocal c877M c877S 2) c877tllr.values = true := by
  decide +kernel
theorem c877tll_closed : every (GhostNGram.checkLocal c877M c877S 2) c877tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2979265571524) c877tlll c877tllr (by decide +kernel) c877tlll_closed c877tllr_closed
theorem c877tlrl_closed : every (GhostNGram.checkLocal c877M c877S 2) c877tlrl.values = true := by
  decide +kernel
theorem c877tlrr_closed : every (GhostNGram.checkLocal c877M c877S 2) c877tlrr.values = true := by
  decide +kernel
theorem c877tlr_closed : every (GhostNGram.checkLocal c877M c877S 2) c877tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1604841843525) c877tlrl c877tlrr (by decide +kernel) c877tlrl_closed c877tlrr_closed
theorem c877tl_closed : every (GhostNGram.checkLocal c877M c877S 2) c877tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 12929) c877tll c877tlr (by decide +kernel) c877tll_closed c877tlr_closed
theorem c877trll_closed : every (GhostNGram.checkLocal c877M c877S 2) c877trll.values = true := by
  decide +kernel
theorem c877trlr_closed : every (GhostNGram.checkLocal c877M c877S 2) c877trlr.values = true := by
  decide +kernel
theorem c877trl_closed : every (GhostNGram.checkLocal c877M c877S 2) c877trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 764446498) c877trll c877trlr (by decide +kernel) c877trll_closed c877trlr_closed
theorem c877trrl_closed : every (GhostNGram.checkLocal c877M c877S 2) c877trrl.values = true := by
  decide +kernel
theorem c877trrr_closed : every (GhostNGram.checkLocal c877M c877S 2) c877trrr.values = true := by
  decide +kernel
theorem c877trr_closed : every (GhostNGram.checkLocal c877M c877S 2) c877trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1604934731963) c877trrl c877trrr (by decide +kernel) c877trrl_closed c877trrr_closed
theorem c877tr_closed : every (GhostNGram.checkLocal c877M c877S 2) c877tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 49526355786) c877trl c877trr (by decide +kernel) c877trl_closed c877trr_closed
theorem c877t_closed : every (GhostNGram.checkLocal c877M c877S 2) c877t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1604919788629) c877tl c877tr (by decide +kernel) c877tl_closed c877tr_closed
noncomputable def c877 : VerifiedNonhalting4 := ⟨c877M,
  GhostNGram.check_neverHalts c877M c877S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c877t_closed)⟩
noncomputable def c878M : Machine 4 := unpackMachine4 100221597
noncomputable def c878tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc403c0cf3cf000c3c30fcc3ff0
noncomputable def c878tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30cc3e3cf8c020c34ccd3f34f02
noncomputable def c878t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c878tl c878tr
noncomputable def c878S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c878t⟩
theorem c878tl_closed : every (GhostNGram.checkLocal c878M c878S 1) c878tl.values = true := by
  decide +kernel
theorem c878tr_closed : every (GhostNGram.checkLocal c878M c878S 1) c878tr.values = true := by
  decide +kernel
theorem c878t_closed : every (GhostNGram.checkLocal c878M c878S 1) c878t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c878tl c878tr (by decide +kernel) c878tl_closed c878tr_closed
noncomputable def c878 : VerifiedNonhalting4 := ⟨c878M,
  GhostNGram.check_neverHalts c878M c878S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c878t_closed)⟩
noncomputable def c879M : Machine 4 := unpackMachine4 164221597
noncomputable def c879tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c403c00c7cf000c3c30fcc3ff0
noncomputable def c879tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30cc3e3cf8c020c34ccd3f34f02
noncomputable def c879t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13) c879tl c879tr
noncomputable def c879S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c879t⟩
theorem c879tl_closed : every (GhostNGram.checkLocal c879M c879S 1) c879tl.values = true := by
  decide +kernel
theorem c879tr_closed : every (GhostNGram.checkLocal c879M c879S 1) c879tr.values = true := by
  decide +kernel
theorem c879t_closed : every (GhostNGram.checkLocal c879M c879S 1) c879t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13) c879tl c879tr (by decide +kernel) c879tl_closed c879tr_closed
noncomputable def c879 : VerifiedNonhalting4 := ⟨c879M,
  GhostNGram.check_neverHalts c879M c879S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c879t_closed)⟩
noncomputable def c880M : Machine 4 := unpackMachine4 228221597
noncomputable def c880tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcc40f10cf3ff000f0031f3c3f3033c3c3000c0c303cc0ff0
noncomputable def c880tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf3e030cc3e3f0803e0cf8c023c083cd0334ccd3f34cc2
noncomputable def c880t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 781) c880tl c880tr
noncomputable def c880S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c880t⟩
theorem c880tl_closed : every (GhostNGram.checkLocal c880M c880S 1) c880tl.values = true := by
  decide +kernel
theorem c880tr_closed : every (GhostNGram.checkLocal c880M c880S 1) c880tr.values = true := by
  decide +kernel
theorem c880t_closed : every (GhostNGram.checkLocal c880M c880S 1) c880t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 781) c880tl c880tr (by decide +kernel) c880tl_closed c880tr_closed
noncomputable def c880 : VerifiedNonhalting4 := ⟨c880M,
  GhostNGram.check_neverHalts c880M c880S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c880t_closed)⟩
noncomputable def c881M : Machine 4 := unpackMachine4 420221597
noncomputable def c881tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc7ff000f3f3000c3c300cc3cf0
noncomputable def c881tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30cc3e3cf8c020c34ccd3f34f02
noncomputable def c881t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c881tl c881tr
noncomputable def c881S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c881t⟩
theorem c881tl_closed : every (GhostNGram.checkLocal c881M c881S 1) c881tl.values = true := by
  decide +kernel
theorem c881tr_closed : every (GhostNGram.checkLocal c881M c881S 1) c881tr.values = true := by
  decide +kernel
theorem c881t_closed : every (GhostNGram.checkLocal c881M c881S 1) c881t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c881tl c881tr (by decide +kernel) c881tl_closed c881tr_closed
noncomputable def c881 : VerifiedNonhalting4 := ⟨c881M,
  GhostNGram.check_neverHalts c881M c881S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c881t_closed)⟩
noncomputable def c882M : Machine 4 := unpackMachine4 484221597
noncomputable def c882tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c433c00c4331f3c3ff000c3c30fcc003c
noncomputable def c882tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc33f08c3e3cf8f023334fcd3008cc2
noncomputable def c882t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 781) c882tl c882tr
noncomputable def c882S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c882t⟩
theorem c882tl_closed : every (GhostNGram.checkLocal c882M c882S 1) c882tl.values = true := by
  decide +kernel
theorem c882tr_closed : every (GhostNGram.checkLocal c882M c882S 1) c882tr.values = true := by
  decide +kernel
theorem c882t_closed : every (GhostNGram.checkLocal c882M c882S 1) c882t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 781) c882tl c882tr (by decide +kernel) c882tl_closed c882tr_closed
noncomputable def c882 : VerifiedNonhalting4 := ⟨c882M,
  GhostNGram.check_neverHalts c882M c882S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c882t_closed)⟩
noncomputable def c883M : Machine 4 := unpackMachine4 548221597
noncomputable def c883tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c403c00c7cf000c3c30fcc3ff0
noncomputable def c883tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30cc3e3cf83023334fcd3008f02
noncomputable def c883t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 781) c883tl c883tr
noncomputable def c883S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c883t⟩
theorem c883tl_closed : every (GhostNGram.checkLocal c883M c883S 1) c883tl.values = true := by
  decide +kernel
theorem c883tr_closed : every (GhostNGram.checkLocal c883M c883S 1) c883tr.values = true := by
  decide +kernel
theorem c883t_closed : every (GhostNGram.checkLocal c883M c883S 1) c883t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 781) c883tl c883tr (by decide +kernel) c883tl_closed c883tr_closed
noncomputable def c883 : VerifiedNonhalting4 := ⟨c883M,
  GhostNGram.check_neverHalts c883M c883S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c883t_closed)⟩
noncomputable def c884M : Machine 4 := unpackMachine4 612221597
noncomputable def c884tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30d00f003103c7cf000c3c30fcc3ff0
noncomputable def c884tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30c0030c0cc3e3f34c023c08f3e
noncomputable def c884t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c884tl c884tr
noncomputable def c884S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c884t⟩
theorem c884tl_closed : every (GhostNGram.checkLocal c884M c884S 1) c884tl.values = true := by
  decide +kernel
theorem c884tr_closed : every (GhostNGram.checkLocal c884M c884S 1) c884tr.values = true := by
  decide +kernel
theorem c884t_closed : every (GhostNGram.checkLocal c884M c884S 1) c884t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c884tl c884tr (by decide +kernel) c884tl_closed c884tr_closed
noncomputable def c884 : VerifiedNonhalting4 := ⟨c884M,
  GhostNGram.check_neverHalts c884M c884S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c884t_closed)⟩
noncomputable def c885M : Machine 4 := unpackMachine4 804221597
noncomputable def c885tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xd00f003103c7cf000c3c30fcc3ff0
noncomputable def c885tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf33c08c3e3cf8fcd0c34f0d3334c02
noncomputable def c885t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c885tl c885tr
noncomputable def c885S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c885t⟩
theorem c885tl_closed : every (GhostNGram.checkLocal c885M c885S 1) c885tl.values = true := by
  decide +kernel
theorem c885tr_closed : every (GhostNGram.checkLocal c885M c885S 1) c885tr.values = true := by
  decide +kernel
theorem c885t_closed : every (GhostNGram.checkLocal c885M c885S 1) c885t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c885tl c885tr (by decide +kernel) c885tl_closed c885tr_closed
noncomputable def c885 : VerifiedNonhalting4 := ⟨c885M,
  GhostNGram.check_neverHalts c885M c885S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c885t_closed)⟩
noncomputable def c886M : Machine 4 := unpackMachine4 868221597
noncomputable def c886t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ccc3e3cf8c023334fcd3c080f100f0031f3c0030f0c3f30ffc030d
noncomputable def c886S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c886t⟩
theorem c886t_closed : every (GhostNGram.checkLocal c886M c886S 1) c886t.values = true := by
  decide +kernel
noncomputable def c886 : VerifiedNonhalting4 := ⟨c886M,
  GhostNGram.check_neverHalts c886M c886S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c886t_closed)⟩
noncomputable def c887M : Machine 4 := unpackMachine4 1188221597
noncomputable def c887tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf1ffc003c00c7f3000c3c300cc3cf0
noncomputable def c887tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ccc3e3cf8f023334fcd30083c2
noncomputable def c887t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 781) c887tl c887tr
noncomputable def c887S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c887t⟩
theorem c887tl_closed : every (GhostNGram.checkLocal c887M c887S 1) c887tl.values = true := by
  decide +kernel
theorem c887tr_closed : every (GhostNGram.checkLocal c887M c887S 1) c887tr.values = true := by
  decide +kernel
theorem c887t_closed : every (GhostNGram.checkLocal c887M c887S 1) c887t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 781) c887tl c887tr (by decide +kernel) c887tl_closed c887tr_closed
noncomputable def c887 : VerifiedNonhalting4 := ⟨c887M,
  GhostNGram.check_neverHalts c887M c887S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c887t_closed)⟩
noncomputable def c888M : Machine 4 := unpackMachine4 1252221597
noncomputable def c888tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c403c00c7cf000c3c30fcc3ff0
noncomputable def c888tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfccf3e03ccf023334fcd3008c3e
noncomputable def c888t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 781) c888tl c888tr
noncomputable def c888S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c888t⟩
theorem c888tl_closed : every (GhostNGram.checkLocal c888M c888S 1) c888tl.values = true := by
  decide +kernel
theorem c888tr_closed : every (GhostNGram.checkLocal c888M c888S 1) c888tr.values = true := by
  decide +kernel
theorem c888t_closed : every (GhostNGram.checkLocal c888M c888S 1) c888t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 781) c888tl c888tr (by decide +kernel) c888tl_closed c888tr_closed
noncomputable def c888 : VerifiedNonhalting4 := ⟨c888M,
  GhostNGram.check_neverHalts c888M c888S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c888t_closed)⟩
noncomputable def c889M : Machine 4 := unpackMachine4 1316701217
noncomputable def c889t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3cc3e3cf8c023334fcd3c080f1ffc0031fcc0030f0c0330f3c030d
noncomputable def c889S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c889t⟩
theorem c889t_closed : every (GhostNGram.checkLocal c889M c889S 1) c889t.values = true := by
  decide +kernel
noncomputable def c889 : VerifiedNonhalting4 := ⟨c889M,
  GhostNGram.check_neverHalts c889M c889S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c889t_closed)⟩
noncomputable def c890M : Machine 4 := unpackMachine4 2596701217
noncomputable def c890t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x303c030f0cc0830c20c0f800f100c340c31000c0f03000cc430cd
noncomputable def c890S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 2 3 2 0xc0), c890t⟩
theorem c890t_closed : every (GhostNGram.checkLocal c890M c890S 2) c890t.values = true := by
  decide +kernel
noncomputable def c890 : VerifiedNonhalting4 := ⟨c890M,
  GhostNGram.check_neverHalts c890M c890S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c890t_closed)⟩
noncomputable def c891M : Machine 4 := unpackMachine4 3940701217
noncomputable def c891tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30dffc003103c7f3000c3c300cc3cf0
noncomputable def c891tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf30f8f3e000c3023f340023008f02
noncomputable def c891t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c891tl c891tr
noncomputable def c891S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c891t⟩
theorem c891tl_closed : every (GhostNGram.checkLocal c891M c891S 1) c891tl.values = true := by
  decide +kernel
theorem c891tr_closed : every (GhostNGram.checkLocal c891M c891S 1) c891tr.values = true := by
  decide +kernel
theorem c891t_closed : every (GhostNGram.checkLocal c891M c891S 1) c891t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c891tl c891tr (by decide +kernel) c891tl_closed c891tr_closed
noncomputable def c891 : VerifiedNonhalting4 := ⟨c891M,
  GhostNGram.check_neverHalts c891M c891S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c891t_closed)⟩
noncomputable def c892M : Machine 4 := unpackMachine4 4004701217
noncomputable def c892t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xc3c03030303c303e0030830c20300c030200c3430cd00cc400303c0c00c31003c43302
noncomputable def c892S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 2 3 2 0xc0), c892t⟩
theorem c892t_closed : every (GhostNGram.checkLocal c892M c892S 2) c892t.values = true := by
  decide +kernel
noncomputable def c892 : VerifiedNonhalting4 := ⟨c892M,
  GhostNGram.check_neverHalts c892M c892S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c892t_closed)⟩
noncomputable def c893M : Machine 4 := unpackMachine4 4132701217
noncomputable def c893t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x303c00c30003c0c030c0f8000300c0c03020c3340002003c400303c0c00c3100c343302
noncomputable def c893S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 2 3 2 0xc0), c893t⟩
theorem c893t_closed : every (GhostNGram.checkLocal c893M c893S 2) c893t.values = true := by
  decide +kernel
noncomputable def c893 : VerifiedNonhalting4 := ⟨c893M,
  GhostNGram.check_neverHalts c893M c893S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c893t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part175

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part175
noncomputable def c894M : Machine 4 := unpackMachine4 4260701217
noncomputable def c894tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccd00c40f10c37cf000c3c30fcc3ff0
noncomputable def c894tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cf3e000cf020008c020c08c3e
noncomputable def c894t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c894tl c894tr
noncomputable def c894S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c894t⟩
theorem c894tl_closed : every (GhostNGram.checkLocal c894M c894S 1) c894tl.values = true := by
  decide +kernel
theorem c894tr_closed : every (GhostNGram.checkLocal c894M c894S 1) c894tr.values = true := by
  decide +kernel
theorem c894t_closed : every (GhostNGram.checkLocal c894M c894S 1) c894t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c894tl c894tr (by decide +kernel) c894tl_closed c894tr_closed
noncomputable def c894 : VerifiedNonhalting4 := ⟨c894M,
  GhostNGram.check_neverHalts c894M c894S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c894t_closed)⟩
noncomputable def c895M : Machine 4 := unpackMachine4 4644701217
noncomputable def c895tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x2f7b807243d05ee000df06f77800391d000001c9054002800391d05ee01c90f40000e4828100008a50a06ef380001800000000060005380001800000000ca040005294281
noncomputable def c895tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x17bd2947c1bdef4a51f06f7ba2947c1002e8a51f0417ba2947c1002f4a51f0400bc9147c105ef2451f0400b80727c105ee3921f06f7b8e487c1bdee01c9f06f7bc9147c1
noncomputable def c895tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3262967199681) c895tlll c895tllr
noncomputable def c895tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0xbd294a5d05ef4a52976f7ba294a5d002e8a5297417ba294a5d00014a5297417bc914a5dbdef24529740004914a5d05ee3922976f7b8e48a5d002f24529740002294a5d
noncomputable def c895tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x1524520c81754914832bdd439220c80050072832bdd401ca0c81750003832bdd4000e0c80028072622000a0000e3af77800038ebdde01c98881750e48832
noncomputable def c895tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3263053777501) c895tlrl c895tlrr
noncomputable def c895tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3101985373) c895tll c895tlr
noncomputable def c895trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x177c914652bddf245194af778e48652bdde000d9281778e48652000b24519481755294832bdd54a520caf75229483200148a520c8175229483200154a520c8177800364a
noncomputable def c895trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xbdee01c2eac00bc910bab00014a3145c00b8070bab05ee01c2eaef77d2946520000393145c002d29465205de8a5194af77a29465205df4a51948000228c517
noncomputable def c895trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 707348050) c895trll c895trlr
noncomputable def c895trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x2f7bd290bab002e01b14fc00bd290babbdee8a42eac0005290bab05ef4a42eac0002290bab002e8a42eac17b8e50babbdef2442eac0000e50babbdee3942eac17ba290bab
noncomputable def c895trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x5ef4a314fef7bd28c53f05ee8a314fef7ba28c53f002f4a314fc17b8e4c53fbdee39314fc17bc90c53fbdee01b14fc00bc90c53fbdef24314fc00ba28c53f
noncomputable def c895trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 101871699263) c895trrl c895trrr
noncomputable def c895tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 101947870123) c895trl c895trr
noncomputable def c895t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3261298985010) c895tl c895tr
noncomputable def c895S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x14a5114a491400e439200018000), (unpackWindows 6 3 5 0x2f7b82f7002f7bbc0028000), c895t⟩
theorem c895tlll_closed : every (GhostNGram.checkLocal c895M c895S 2) c895tlll.values = true := by
  decide +kernel
theorem c895tllr_closed : every (GhostNGram.checkLocal c895M c895S 2) c895tllr.values = true := by
  decide +kernel
theorem c895tll_closed : every (GhostNGram.checkLocal c895M c895S 2) c895tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3262967199681) c895tlll c895tllr (by decide +kernel) c895tlll_closed c895tllr_closed
theorem c895tlrl_closed : every (GhostNGram.checkLocal c895M c895S 2) c895tlrl.values = true := by
  decide +kernel
theorem c895tlrr_closed : every (GhostNGram.checkLocal c895M c895S 2) c895tlrr.values = true := by
  decide +kernel
theorem c895tlr_closed : every (GhostNGram.checkLocal c895M c895S 2) c895tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3263053777501) c895tlrl c895tlrr (by decide +kernel) c895tlrl_closed c895tlrr_closed
theorem c895tl_closed : every (GhostNGram.checkLocal c895M c895S 2) c895tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3101985373) c895tll c895tlr (by decide +kernel) c895tll_closed c895tlr_closed
theorem c895trll_closed : every (GhostNGram.checkLocal c895M c895S 2) c895trll.values = true := by
  decide +kernel
theorem c895trlr_closed : every (GhostNGram.checkLocal c895M c895S 2) c895trlr.values = true := by
  decide +kernel
theorem c895trl_closed : every (GhostNGram.checkLocal c895M c895S 2) c895trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 707348050) c895trll c895trlr (by decide +kernel) c895trll_closed c895trlr_closed
theorem c895trrl_closed : every (GhostNGram.checkLocal c895M c895S 2) c895trrl.values = true := by
  decide +kernel
theorem c895trrr_closed : every (GhostNGram.checkLocal c895M c895S 2) c895trrr.values = true := by
  decide +kernel
theorem c895trr_closed : every (GhostNGram.checkLocal c895M c895S 2) c895trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 101871699263) c895trrl c895trrr (by decide +kernel) c895trrl_closed c895trrr_closed
theorem c895tr_closed : every (GhostNGram.checkLocal c895M c895S 2) c895tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 101947870123) c895trl c895trr (by decide +kernel) c895trl_closed c895trr_closed
theorem c895t_closed : every (GhostNGram.checkLocal c895M c895S 2) c895t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3261298985010) c895tl c895tr (by decide +kernel) c895tl_closed c895tr_closed
noncomputable def c895 : VerifiedNonhalting4 := ⟨c895M,
  GhostNGram.check_neverHalts c895M c895S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c895t_closed)⟩
noncomputable def c896M : Machine 4 := unpackMachine4 4772701217
noncomputable def c896tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc0830cdf000800f1000c0f030030c4030d
noncomputable def c896tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x303cf0f3fc03c0c330c0f8f033fc0cc3333
noncomputable def c896t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13058) c896tl c896tr
noncomputable def c896S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xfcf0c0), c896t⟩
theorem c896tl_closed : every (GhostNGram.checkLocal c896M c896S 2) c896tl.values = true := by
  decide +kernel
theorem c896tr_closed : every (GhostNGram.checkLocal c896M c896S 2) c896tr.values = true := by
  decide +kernel
theorem c896t_closed : every (GhostNGram.checkLocal c896M c896S 2) c896t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13058) c896tl c896tr (by decide +kernel) c896tl_closed c896tr_closed
noncomputable def c896 : VerifiedNonhalting4 := ⟨c896M,
  GhostNGram.check_neverHalts c896M c896S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c896t_closed)⟩
noncomputable def c897M : Machine 4 := unpackMachine4 4964701217
noncomputable def c897tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccd00c40f10c37cf000c3c30fcc3ff0
noncomputable def c897tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cf3e00ccf020008c020c08c3e
noncomputable def c897t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c897tl c897tr
noncomputable def c897S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c897t⟩
theorem c897tl_closed : every (GhostNGram.checkLocal c897M c897S 1) c897tl.values = true := by
  decide +kernel
theorem c897tr_closed : every (GhostNGram.checkLocal c897M c897S 1) c897tr.values = true := by
  decide +kernel
theorem c897t_closed : every (GhostNGram.checkLocal c897M c897S 1) c897t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c897tl c897tr (by decide +kernel) c897tl_closed c897tr_closed
noncomputable def c897 : VerifiedNonhalting4 := ⟨c897M,
  GhostNGram.check_neverHalts c897M c897S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c897t_closed)⟩
noncomputable def c898M : Machine 4 := unpackMachine4 5028701217
noncomputable def c898tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f340f10c34ccdf3c3ff000c3c30fcc0031
noncomputable def c898tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3cf80330ccc0c230083023c08c3e
noncomputable def c898t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 2) c898tl c898tr
noncomputable def c898S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c898t⟩
theorem c898tl_closed : every (GhostNGram.checkLocal c898M c898S 1) c898tl.values = true := by
  decide +kernel
theorem c898tr_closed : every (GhostNGram.checkLocal c898M c898S 1) c898tr.values = true := by
  decide +kernel
theorem c898t_closed : every (GhostNGram.checkLocal c898M c898S 1) c898t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 2) c898tl c898tr (by decide +kernel) c898tl_closed c898tr_closed
noncomputable def c898 : VerifiedNonhalting4 := ⟨c898M,
  GhostNGram.check_neverHalts c898M c898S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c898t_closed)⟩
noncomputable def c899M : Machine 4 := unpackMachine4 5092701217
noncomputable def c899tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f340f10c34ccdf3c3ff000c3c30fcc0031
noncomputable def c899tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf00cc0f30fccc3e30083023c08f3e
noncomputable def c899t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 2) c899tl c899tr
noncomputable def c899S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c899t⟩
theorem c899tl_closed : every (GhostNGram.checkLocal c899M c899S 1) c899tl.values = true := by
  decide +kernel
theorem c899tr_closed : every (GhostNGram.checkLocal c899M c899S 1) c899tr.values = true := by
  decide +kernel
theorem c899t_closed : every (GhostNGram.checkLocal c899M c899S 1) c899t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 2) c899tl c899tr (by decide +kernel) c899tl_closed c899tr_closed
noncomputable def c899 : VerifiedNonhalting4 := ⟨c899M,
  GhostNGram.check_neverHalts c899M c899S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c899t_closed)⟩
noncomputable def c900M : Machine 4 := unpackMachine4 5284701217
noncomputable def c900t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x303c33020c0f80303003c4030d000c0f030030c430cd
noncomputable def c900S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 2 3 2 0xc0), c900t⟩
theorem c900t_closed : every (GhostNGram.checkLocal c900M c900S 2) c900t.values = true := by
  decide +kernel
noncomputable def c900 : VerifiedNonhalting4 := ⟨c900M,
  GhostNGram.check_neverHalts c900M c900S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c900t_closed)⟩
noncomputable def c901M : Machine 4 := unpackMachine4 5348701217
noncomputable def c901tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f340f10c34ccdf3c3ff000c3c30fcc0031
noncomputable def c901tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cf3e000c30303083c230083023c08c3e
noncomputable def c901t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 2) c901tl c901tr
noncomputable def c901S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c901t⟩
theorem c901tl_closed : every (GhostNGram.checkLocal c901M c901S 1) c901tl.values = true := by
  decide +kernel
theorem c901tr_closed : every (GhostNGram.checkLocal c901M c901S 1) c901tr.values = true := by
  decide +kernel
theorem c901t_closed : every (GhostNGram.checkLocal c901M c901S 1) c901t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 2) c901tl c901tr (by decide +kernel) c901tl_closed c901tr_closed
noncomputable def c901 : VerifiedNonhalting4 := ⟨c901M,
  GhostNGram.check_neverHalts c901M c901S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c901t_closed)⟩
noncomputable def c902M : Machine 4 := unpackMachine4 5540701217
noncomputable def c902tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3403103c7cf000c3c30fcc3ff0
noncomputable def c902tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c0030c0cc3e3f34c023c08f3e
noncomputable def c902t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c902tl c902tr
noncomputable def c902S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c902t⟩
theorem c902tl_closed : every (GhostNGram.checkLocal c902M c902S 1) c902tl.values = true := by
  decide +kernel
theorem c902tr_closed : every (GhostNGram.checkLocal c902M c902S 1) c902tr.values = true := by
  decide +kernel
theorem c902t_closed : every (GhostNGram.checkLocal c902M c902S 1) c902t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c902tl c902tr (by decide +kernel) c902tl_closed c902tr_closed
noncomputable def c902 : VerifiedNonhalting4 := ⟨c902M,
  GhostNGram.check_neverHalts c902M c902S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c902t_closed)⟩
noncomputable def c903M : Machine 4 := unpackMachine4 5924701217
noncomputable def c903tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x7562000ecb40ea80768b1000001d9856aea80008a1000a000ecb4000000328100003b30a06b158000180000000006000558000180abaa0000a06aea800040d
noncomputable def c903tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x3aa000e365d528000302755c00231540070eccc55755c3b33156aead998db903aa01d99140005998db903aa04636e6aea8118db903ab66636e6aea8076645
noncomputable def c903tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2949166622897) c903tll c903tlr
noncomputable def c903trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x755c0002a6c0ea800674703aa0019c5eaea800671700003b49c5dd5d800896200363b325880028076932000a0001639d58800058e7562000e569d5d8ecc962
noncomputable def c903trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x3ab6649dbeaead99276f03aa0449dbeaea811276f00016649dbc0070eccacb755c3b32b2dd570003acb03aa01c9d1eaea8072747755c0022b2c0070076acb
noncomputable def c903tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2949166163783) c903trl c903trr
noncomputable def c903t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2016621363970) c903tl c903tr
noncomputable def c903S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x761d9800200018000), (unpackWindows 7 3 5 0x157540eabab1755c00380028000), c903t⟩
theorem c903tll_closed : every (GhostNGram.checkLocal c903M c903S 2) c903tll.values = true := by
  decide +kernel
theorem c903tlr_closed : every (GhostNGram.checkLocal c903M c903S 2) c903tlr.values = true := by
  decide +kernel
theorem c903tl_closed : every (GhostNGram.checkLocal c903M c903S 2) c903tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2949166622897) c903tll c903tlr (by decide +kernel) c903tll_closed c903tlr_closed
theorem c903trl_closed : every (GhostNGram.checkLocal c903M c903S 2) c903trl.values = true := by
  decide +kernel
theorem c903trr_closed : every (GhostNGram.checkLocal c903M c903S 2) c903trr.values = true := by
  decide +kernel
theorem c903tr_closed : every (GhostNGram.checkLocal c903M c903S 2) c903tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2949166163783) c903trl c903trr (by decide +kernel) c903trl_closed c903trr_closed
theorem c903t_closed : every (GhostNGram.checkLocal c903M c903S 2) c903t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2016621363970) c903tl c903tr (by decide +kernel) c903tl_closed c903tr_closed
noncomputable def c903 : VerifiedNonhalting4 := ⟨c903M,
  GhostNGram.check_neverHalts c903M c903S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c903t_closed)⟩
noncomputable def c904M : Machine 4 := unpackMachine4 5988701217
noncomputable def c904t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc0f00c3c03330c308303e003cc030d0c3340c31000c0f030003c43302
noncomputable def c904S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 2 3 2 0xc0), c904t⟩
theorem c904t_closed : every (GhostNGram.checkLocal c904M c904S 2) c904t.values = true := by
  decide +kernel
noncomputable def c904 : VerifiedNonhalting4 := ⟨c904M,
  GhostNGram.check_neverHalts c904M c904S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c904t_closed)⟩
noncomputable def c905M : Machine 4 := unpackMachine4 6244701217
noncomputable def c905tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3403103c7cf000c3c30fcc3ff0
noncomputable def c905tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c0330cccc3e3f34c023c08f3e
noncomputable def c905t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c905tl c905tr
noncomputable def c905S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c905t⟩
theorem c905tl_closed : every (GhostNGram.checkLocal c905M c905S 1) c905tl.values = true := by
  decide +kernel
theorem c905tr_closed : every (GhostNGram.checkLocal c905M c905S 1) c905tr.values = true := by
  decide +kernel
theorem c905t_closed : every (GhostNGram.checkLocal c905M c905S 1) c905t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c905tl c905tr (by decide +kernel) c905tl_closed c905tr_closed
noncomputable def c905 : VerifiedNonhalting4 := ⟨c905M,
  GhostNGram.check_neverHalts c905M c905S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c905t_closed)⟩
noncomputable def c906M : Machine 4 := unpackMachine4 6308701217
noncomputable def c906tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccd00c40f10c37cf000c3c30fcc3ff0
noncomputable def c906tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c0330cccc3e3008f020308f3e
noncomputable def c906t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c906tl c906tr
noncomputable def c906S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c906t⟩
theorem c906tl_closed : every (GhostNGram.checkLocal c906M c906S 1) c906tl.values = true := by
  decide +kernel
theorem c906tr_closed : every (GhostNGram.checkLocal c906M c906S 1) c906tr.values = true := by
  decide +kernel
theorem c906t_closed : every (GhostNGram.checkLocal c906M c906S 1) c906t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c906tl c906tr (by decide +kernel) c906tl_closed c906tr_closed
noncomputable def c906 : VerifiedNonhalting4 := ⟨c906M,
  GhostNGram.check_neverHalts c906M c906S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c906t_closed)⟩
noncomputable def c907M : Machine 4 := unpackMachine4 7716701217
noncomputable def c907t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf30f8f3e3008ccd3f34f0203c7ff000c7f3000c3c30f3c030d
noncomputable def c907S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c907t⟩
theorem c907t_closed : every (GhostNGram.checkLocal c907M c907S 1) c907t.values = true := by
  decide +kernel
noncomputable def c907 : VerifiedNonhalting4 := ⟨c907M,
  GhostNGram.check_neverHalts c907M c907S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c907t_closed)⟩
noncomputable def c908M : Machine 4 := unpackMachine4 10340701217
noncomputable def c908tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30dffc003103c7f3000c3c300cc3cf0
noncomputable def c908tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cf3e000cf023f340023008c3e
noncomputable def c908t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c908tl c908tr
noncomputable def c908S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c908t⟩
theorem c908tl_closed : every (GhostNGram.checkLocal c908M c908S 1) c908tl.values = true := by
  decide +kernel
theorem c908tr_closed : every (GhostNGram.checkLocal c908M c908S 1) c908tr.values = true := by
  decide +kernel
theorem c908t_closed : every (GhostNGram.checkLocal c908M c908S 1) c908t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c908tl c908tr (by decide +kernel) c908tl_closed c908tr_closed
noncomputable def c908 : VerifiedNonhalting4 := ⟨c908M,
  GhostNGram.check_neverHalts c908M c908S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c908t_closed)⟩
noncomputable def c909M : Machine 4 := unpackMachine4 10404701217
noncomputable def c909tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x333433103c430df3c3ff000c3c30fcc0031
noncomputable def c909tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3cf3e000c00f3308fc20008c023c08c3e
noncomputable def c909t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c909tl c909tr
noncomputable def c909S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c909t⟩
theorem c909tl_closed : every (GhostNGram.checkLocal c909M c909S 1) c909tl.values = true := by
  decide +kernel
theorem c909tr_closed : every (GhostNGram.checkLocal c909M c909S 1) c909tr.values = true := by
  decide +kernel
theorem c909t_closed : every (GhostNGram.checkLocal c909M c909S 1) c909t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c909tl c909tr (by decide +kernel) c909tl_closed c909tr_closed
noncomputable def c909 : VerifiedNonhalting4 := ⟨c909M,
  GhostNGram.check_neverHalts c909M c909S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c909t_closed)⟩
noncomputable def c910M : Machine 4 := unpackMachine4 10660701217
noncomputable def c910tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3403103c7cf000c3c30fcc3ff0
noncomputable def c910tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cf3e000cf023f340023008c3e
noncomputable def c910t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c910tl c910tr
noncomputable def c910S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c910t⟩
theorem c910tl_closed : every (GhostNGram.checkLocal c910M c910S 1) c910tl.values = true := by
  decide +kernel
theorem c910tr_closed : every (GhostNGram.checkLocal c910M c910S 1) c910tr.values = true := by
  decide +kernel
theorem c910t_closed : every (GhostNGram.checkLocal c910M c910S 1) c910t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c910tl c910tr (by decide +kernel) c910tl_closed c910tr_closed
noncomputable def c910 : VerifiedNonhalting4 := ⟨c910M,
  GhostNGram.check_neverHalts c910M c910S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c910t_closed)⟩
noncomputable def c911M : Machine 4 := unpackMachine4 11044701217
noncomputable def c911tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3f340cd33340f10cc4f310c34031f3c3ff03cc003030c3c30fcc0c31
noncomputable def c911tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3c3cc0f0c3c03330f8f3e003ffc2f308fc2fc08c02f008f02330803e
noncomputable def c911t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 2) c911tl c911tr
noncomputable def c911S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c911t⟩
theorem c911tl_closed : every (GhostNGram.checkLocal c911M c911S 1) c911tl.values = true := by
  decide +kernel
theorem c911tr_closed : every (GhostNGram.checkLocal c911M c911S 1) c911tr.values = true := by
  decide +kernel
theorem c911t_closed : every (GhostNGram.checkLocal c911M c911S 1) c911t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 2) c911tl c911tr (by decide +kernel) c911tl_closed c911tr_closed
noncomputable def c911 : VerifiedNonhalting4 := ⟨c911M,
  GhostNGram.check_neverHalts c911M c911S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c911t_closed)⟩
noncomputable def c912M : Machine 4 := unpackMachine4 11364701217
noncomputable def c912tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3403103c7cf000c3c30fcc3ff0
noncomputable def c912tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cf3e00ccf023f340023008c3e
noncomputable def c912t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c912tl c912tr
noncomputable def c912S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c912t⟩
theorem c912tl_closed : every (GhostNGram.checkLocal c912M c912S 1) c912tl.values = true := by
  decide +kernel
theorem c912tr_closed : every (GhostNGram.checkLocal c912M c912S 1) c912tr.values = true := by
  decide +kernel
theorem c912t_closed : every (GhostNGram.checkLocal c912M c912S 1) c912t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c912tl c912tr (by decide +kernel) c912tl_closed c912tr_closed
noncomputable def c912 : VerifiedNonhalting4 := ⟨c912M,
  GhostNGram.check_neverHalts c912M c912S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c912t_closed)⟩
noncomputable def c913M : Machine 4 := unpackMachine4 11428701217
noncomputable def c913tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccd00c40f10c37cf000c3c30fcc3ff0
noncomputable def c913tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3cf80330ccc0c20008c023c08c3e
noncomputable def c913t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c913tl c913tr
noncomputable def c913S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c913t⟩
theorem c913tl_closed : every (GhostNGram.checkLocal c913M c913S 1) c913tl.values = true := by
  decide +kernel
theorem c913tr_closed : every (GhostNGram.checkLocal c913M c913S 1) c913tr.values = true := by
  decide +kernel
theorem c913t_closed : every (GhostNGram.checkLocal c913M c913S 1) c913t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c913tl c913tr (by decide +kernel) c913tl_closed c913tr_closed
noncomputable def c913 : VerifiedNonhalting4 := ⟨c913M,
  GhostNGram.check_neverHalts c913M c913S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c913t_closed)⟩
noncomputable def c914M : Machine 4 := unpackMachine4 11620701217
noncomputable def c914tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c7ff000c7f3000c3c300cc3cf0
noncomputable def c914tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cf3e000cf023334fcd3008c3e
noncomputable def c914t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 781) c914tl c914tr
noncomputable def c914S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c914t⟩
theorem c914tl_closed : every (GhostNGram.checkLocal c914M c914S 1) c914tl.values = true := by
  decide +kernel
theorem c914tr_closed : every (GhostNGram.checkLocal c914M c914S 1) c914tr.values = true := by
  decide +kernel
theorem c914t_closed : every (GhostNGram.checkLocal c914M c914S 1) c914t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 781) c914tl c914tr (by decide +kernel) c914tl_closed c914tr_closed
noncomputable def c914 : VerifiedNonhalting4 := ⟨c914M,
  GhostNGram.check_neverHalts c914M c914S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c914t_closed)⟩
noncomputable def c915M : Machine 4 := unpackMachine4 11684701217
noncomputable def c915tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x333433103c430df3c3ff000c3c30fcc0031
noncomputable def c915tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f3cf8003003cfc23008f023308c3e
noncomputable def c915t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c915tl c915tr
noncomputable def c915S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c915t⟩
theorem c915tl_closed : every (GhostNGram.checkLocal c915M c915S 1) c915tl.values = true := by
  decide +kernel
theorem c915tr_closed : every (GhostNGram.checkLocal c915M c915S 1) c915tr.values = true := by
  decide +kernel
theorem c915t_closed : every (GhostNGram.checkLocal c915M c915S 1) c915t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c915tl c915tr (by decide +kernel) c915tl_closed c915tr_closed
noncomputable def c915 : VerifiedNonhalting4 := ⟨c915M,
  GhostNGram.check_neverHalts c915M c915S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c915t_closed)⟩
noncomputable def c916M : Machine 4 := unpackMachine4 11940701217
noncomputable def c916t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3cf3e000cf023f34c0230f830d00c40f1f3c0030f0c3f30ffc0ccd
noncomputable def c916S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c916t⟩
theorem c916t_closed : every (GhostNGram.checkLocal c916M c916S 1) c916t.values = true := by
  decide +kernel
noncomputable def c916 : VerifiedNonhalting4 := ⟨c916M,
  GhostNGram.check_neverHalts c916M c916S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c916t_closed)⟩
noncomputable def c917M : Machine 4 := unpackMachine4 12324701217
noncomputable def c917tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3334fcd3cc40f10c37ff000c7f3000c3c30f3c0c31
noncomputable def c917tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0f3c3cf3e00cc00ff30bfc2f008f02fc08c3e
noncomputable def c917t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c917tl c917tr
noncomputable def c917S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c917t⟩
theorem c917tl_closed : every (GhostNGram.checkLocal c917M c917S 1) c917tl.values = true := by
  decide +kernel
theorem c917tr_closed : every (GhostNGram.checkLocal c917M c917S 1) c917tr.values = true := by
  decide +kernel
theorem c917t_closed : every (GhostNGram.checkLocal c917M c917S 1) c917t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c917tl c917tr (by decide +kernel) c917tl_closed c917tr_closed
noncomputable def c917 : VerifiedNonhalting4 := ⟨c917M,
  GhostNGram.check_neverHalts c917M c917S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c917t_closed)⟩
noncomputable def c918M : Machine 4 := unpackMachine4 12644701217
noncomputable def c918t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3cf3e00ccf023f34c0230f830d00c40f1f3c0030f0c3f30ffc0ccd
noncomputable def c918S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c918t⟩
theorem c918t_closed : every (GhostNGram.checkLocal c918M c918S 1) c918t.values = true := by
  decide +kernel
noncomputable def c918 : VerifiedNonhalting4 := ⟨c918M,
  GhostNGram.check_neverHalts c918M c918S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c918t_closed)⟩
noncomputable def c919M : Machine 4 := unpackMachine4 12708701217
noncomputable def c919tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccd00c40f10c37cf000c3c30fcc3ff0
noncomputable def c919tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c0330cccc3e3008f020308f3e
noncomputable def c919t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c919tl c919tr
noncomputable def c919S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c919t⟩
theorem c919tl_closed : every (GhostNGram.checkLocal c919M c919S 1) c919tl.values = true := by
  decide +kernel
theorem c919tr_closed : every (GhostNGram.checkLocal c919M c919S 1) c919tr.values = true := by
  decide +kernel
theorem c919t_closed : every (GhostNGram.checkLocal c919M c919S 1) c919t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c919tl c919tr (by decide +kernel) c919tl_closed c919tr_closed
noncomputable def c919 : VerifiedNonhalting4 := ⟨c919M,
  GhostNGram.check_neverHalts c919M c919S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c919t_closed)⟩
noncomputable def c920M : Machine 4 := unpackMachine4 15396701217
noncomputable def c920tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2800381d00008948a040004a52281000001c105400000032810000000060005380001805bce00006000000e08281
noncomputable def c920tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x5a25292d02d7044a4b56b5c11292d0000894a4b4000411292d001638224b40b58e0892d5ad638224b4005c11292d
noncomputable def c920tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1561086408733) c920tlll c920tllr
noncomputable def c920tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x16b58e087b102d6000dec56b580037b102d63821ec40b5ca5292d5ad6894a4b40004a5292d0017294a4b56b5ca5292d
noncomputable def c920tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x172949ec40b5a2527b15ad68949ec56b5c1127b15ad601c1ec4005c1127b102d70449ec4005a2527b1
noncomputable def c920tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1476855729) c920tlrl c920tlrr
noncomputable def c920tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 48757025069) c920tll c920tlr
noncomputable def c920trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x16b78003642000a01c18896b7807062202de000d908002800038e5ad72949ec40b5807043d5ad601c10f56b7800038e
noncomputable def c920trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xb29499280b7a25264a5ade89499296b7c11264a5ade3821928002c11264a02df0449928002a25264a
noncomputable def c920trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 49272620618) c920trll c920trlr
noncomputable def c920trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xb5c10c5bf02d601b16fd6b5806c5bf001704316fc0004a4c5975adf29499280000e0c5970000893165c005806c5bf
noncomputable def c920trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x5ad729316fc005ca4c5bf02d729316fc0b5a24c5bf02d638316fd6b58e0c5bf001689316fd6b5a24c5bf
noncomputable def c920trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1560617731519) c920trrl c920trrr
noncomputable def c920tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 49335838282) c920trl c920trr
noncomputable def c920t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 48798967729) c920tl c920tr
noncomputable def c920S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x12949129411200e038200018000), (unpackWindows 6 3 5 0x16b7ad6b02d6002c0028000), c920t⟩
theorem c920tlll_closed : every (GhostNGram.checkLocal c920M c920S 2) c920tlll.values = true := by
  decide +kernel
theorem c920tllr_closed : every (GhostNGram.checkLocal c920M c920S 2) c920tllr.values = true := by
  decide +kernel
theorem c920tll_closed : every (GhostNGram.checkLocal c920M c920S 2) c920tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1561086408733) c920tlll c920tllr (by decide +kernel) c920tlll_closed c920tllr_closed
theorem c920tlrl_closed : every (GhostNGram.checkLocal c920M c920S 2) c920tlrl.values = true := by
  decide +kernel
theorem c920tlrr_closed : every (GhostNGram.checkLocal c920M c920S 2) c920tlrr.values = true := by
  decide +kernel
theorem c920tlr_closed : every (GhostNGram.checkLocal c920M c920S 2) c920tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1476855729) c920tlrl c920tlrr (by decide +kernel) c920tlrl_closed c920tlrr_closed
theorem c920tl_closed : every (GhostNGram.checkLocal c920M c920S 2) c920tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 48757025069) c920tll c920tlr (by decide +kernel) c920tll_closed c920tlr_closed
theorem c920trll_closed : every (GhostNGram.checkLocal c920M c920S 2) c920trll.values = true := by
  decide +kernel
theorem c920trlr_closed : every (GhostNGram.checkLocal c920M c920S 2) c920trlr.values = true := by
  decide +kernel
theorem c920trl_closed : every (GhostNGram.checkLocal c920M c920S 2) c920trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 49272620618) c920trll c920trlr (by decide +kernel) c920trll_closed c920trlr_closed
theorem c920trrl_closed : every (GhostNGram.checkLocal c920M c920S 2) c920trrl.values = true := by
  decide +kernel
theorem c920trrr_closed : every (GhostNGram.checkLocal c920M c920S 2) c920trrr.values = true := by
  decide +kernel
theorem c920trr_closed : every (GhostNGram.checkLocal c920M c920S 2) c920trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1560617731519) c920trrl c920trrr (by decide +kernel) c920trrl_closed c920trrr_closed
theorem c920tr_closed : every (GhostNGram.checkLocal c920M c920S 2) c920tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 49335838282) c920trl c920trr (by decide +kernel) c920trl_closed c920trr_closed
theorem c920t_closed : every (GhostNGram.checkLocal c920M c920S 2) c920t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 48798967729) c920tl c920tr (by decide +kernel) c920tl_closed c920tr_closed
noncomputable def c920 : VerifiedNonhalting4 := ⟨c920M,
  GhostNGram.check_neverHalts c920M c920S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c920t_closed)⟩
noncomputable def c921M : Machine 4 := unpackMachine4 18084701217
noncomputable def c921tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf0c3430cd00c34c0f1f03c4c30dff0c73c313f0c40c31000c0f0300f0c400f1
noncomputable def c921tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xfc3fff0fc3c3ffcc0c0c3fcf0ff303e0cc0ff3020cc08f3020c0f8f303
noncomputable def c921t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209101) c921tl c921tr
noncomputable def c921S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 7 3 2 0x3f3f30fc300), c921t⟩
theorem c921tl_closed : every (GhostNGram.checkLocal c921M c921S 2) c921tl.values = true := by
  decide +kernel
theorem c921tr_closed : every (GhostNGram.checkLocal c921M c921S 2) c921tr.values = true := by
  decide +kernel
theorem c921t_closed : every (GhostNGram.checkLocal c921M c921S 2) c921t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209101) c921tl c921tr (by decide +kernel) c921tl_closed c921tr_closed
noncomputable def c921 : VerifiedNonhalting4 := ⟨c921M,
  GhostNGram.check_neverHalts c921M c921S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c921t_closed)⟩
noncomputable def c922M : Machine 4 := unpackMachine4 18148701217
noncomputable def c922tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f340f10c34ccdf3c3ff000c3c30fcc0031
noncomputable def c922tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcf3e300cf03c30b3c2300b3023c08c3e
noncomputable def c922t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12290) c922tl c922tr
noncomputable def c922S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c922t⟩
theorem c922tl_closed : every (GhostNGram.checkLocal c922M c922S 1) c922tl.values = true := by
  decide +kernel
theorem c922tr_closed : every (GhostNGram.checkLocal c922M c922S 1) c922tr.values = true := by
  decide +kernel
theorem c922t_closed : every (GhostNGram.checkLocal c922M c922S 1) c922t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12290) c922tl c922tr (by decide +kernel) c922tl_closed c922tr_closed
noncomputable def c922 : VerifiedNonhalting4 := ⟨c922M,
  GhostNGram.check_neverHalts c922M c922S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c922t_closed)⟩
noncomputable def c923M : Machine 4 := unpackMachine4 18660701217
noncomputable def c923tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3403103c7cf000c3c30fcc3ff0
noncomputable def c923tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcc333cccc3e3f34c023c08f3e
noncomputable def c923t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c923tl c923tr
noncomputable def c923S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c923t⟩
theorem c923tl_closed : every (GhostNGram.checkLocal c923M c923S 1) c923tl.values = true := by
  decide +kernel
theorem c923tr_closed : every (GhostNGram.checkLocal c923M c923S 1) c923tr.values = true := by
  decide +kernel
theorem c923t_closed : every (GhostNGram.checkLocal c923M c923S 1) c923t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c923tl c923tr (by decide +kernel) c923tl_closed c923tr_closed
noncomputable def c923 : VerifiedNonhalting4 := ⟨c923M,
  GhostNGram.check_neverHalts c923M c923S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c923t_closed)⟩
noncomputable def c924M : Machine 4 := unpackMachine4 18724701217
noncomputable def c924tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0xb8c914b2d8ae32452cb5716800391d000001c9054002800391d00012452cb40000e4828100008a58a062d380001800000000060005380001800000000ca040005a96281
noncomputable def c924tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x22b880036c902e23921b45715da96a455c568a5a914005da96a4502e2000db240058e48a455c5639229140b8807243502e34b52cb62b8d2d4b2d8ae201c90d4005a296a45
noncomputable def c924tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 86854445) c924tll c924tlr
noncomputable def c924trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x1716d2d475a0000393965d716c91475a5c5a01c9c88002c91475a000b4b51d68002800038e5c5a0000e380b8da966d102e28a59b462b8a2966d18ae36a59b440028072722
noncomputable def c924trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x5d2d48bb5c574b522ec005c9148bb001601ca2ed71580728bb5c5724522ee2b8a28e5b702e36a396de2b88e4e5b700016a3965c0b88e4e5b702e28a396de2b8da8e5b7
noncomputable def c924tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 36234647) c924trl c924trr
noncomputable def c924t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2386003527377) c924tl c924tr
noncomputable def c924S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0xb52c8a5a96a491400e439200018000), (unpackWindows 7 3 5 0x115c40b8ae2d5c56002c0028000), c924t⟩
theorem c924tll_closed : every (GhostNGram.checkLocal c924M c924S 2) c924tll.values = true := by
  decide +kernel
theorem c924tlr_closed : every (GhostNGram.checkLocal c924M c924S 2) c924tlr.values = true := by
  decide +kernel
theorem c924tl_closed : every (GhostNGram.checkLocal c924M c924S 2) c924tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 86854445) c924tll c924tlr (by decide +kernel) c924tll_closed c924tlr_closed
theorem c924trl_closed : every (GhostNGram.checkLocal c924M c924S 2) c924trl.values = true := by
  decide +kernel
theorem c924trr_closed : every (GhostNGram.checkLocal c924M c924S 2) c924trr.values = true := by
  decide +kernel
theorem c924tr_closed : every (GhostNGram.checkLocal c924M c924S 2) c924tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 36234647) c924trl c924trr (by decide +kernel) c924trl_closed c924trr_closed
theorem c924t_closed : every (GhostNGram.checkLocal c924M c924S 2) c924t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2386003527377) c924tl c924tr (by decide +kernel) c924tl_closed c924tr_closed
noncomputable def c924 : VerifiedNonhalting4 := ⟨c924M,
  GhostNGram.check_neverHalts c924M c924S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c924t_closed)⟩
noncomputable def c925M : Machine 4 := unpackMachine4 18788701217
noncomputable def c925tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xad5e000e0740004256b2d000001c1054002800381d5d5e000e0740000e0828100012b58a06af380001800000000060005380001800000000ca040005ad6281
noncomputable def c925tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xbac256b555d6b095ad5575a8e12b55ad6a384ad54005c256b55ad6a01c24f40058e12b5500016b5acb40ba807093d5d6a01c24f40ba8e12b55
noncomputable def c925tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 78474029) c925tlll c925tllr
noncomputable def c925tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x1757800038ead5e0000e3975adad6b55ad6b6b5ad54002800038ead6b2b5ad54005dad6b5500172b5ad540bacad6b555d6b2b5ad540badad6b55
noncomputable def c925tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x1757c25665aad5f095996ab578e1265a000b09599680b7c25665aad5e01c19280b78e1265a02de000d90ab5780036425d5e01c19297578e1265a
noncomputable def c925tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 671548962) c925tlrl c925tlrr
noncomputable def c925tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2979300469589) c925tll c925tlr
noncomputable def c925trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x2ea000deceb5a80037b30000383165c0004acc59700016b3165c0b7dad665a5d5f6b5996ab57cad665a02df2b59969757cad665a000b6b5996ab57dad665a
noncomputable def c925trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x5cad67b302eb2b59ecc0bac2567b35d6b0959eceb5ac2567b35d6a3849eceb5a8e127b35d6a01c1eceb5a80707b302ea3849ecc005c2567b3
noncomputable def c925trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1476855731) c925trll c925trlr
noncomputable def c925trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x175a8e0cabfad6a3832afd75a806cabfad6a01b2afc0ba8e0cabf5d6b6b59eceb5adad67b3ad6b2b59ecc005dad67b302eb6b59ecc005806cabf
noncomputable def c925trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x175adaccabfad6b6b32afeb5acaccabf00176b32afc0badaccabf00172b32afc0bacaccabf02eb0932afd75ac24cabfad6b0932afd75acaccabf
noncomputable def c925trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1545915071) c925trrl c925trrr
noncomputable def c925tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1604919846835) c925trl c925trr
noncomputable def c925t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 749561434) c925tl c925tr
noncomputable def c925S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x16b5a56b42561c2401c00018000), (unpackWindows 8 3 5 0xad6abad40bad6af5d5e002c0028000), c925t⟩
theorem c925tlll_closed : every (GhostNGram.checkLocal c925M c925S 2) c925tlll.values = true := by
  decide +kernel
theorem c925tllr_closed : every (GhostNGram.checkLocal c925M c925S 2) c925tllr.values = true := by
  decide +kernel
theorem c925tll_closed : every (GhostNGram.checkLocal c925M c925S 2) c925tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 78474029) c925tlll c925tllr (by decide +kernel) c925tlll_closed c925tllr_closed
theorem c925tlrl_closed : every (GhostNGram.checkLocal c925M c925S 2) c925tlrl.values = true := by
  decide +kernel
theorem c925tlrr_closed : every (GhostNGram.checkLocal c925M c925S 2) c925tlrr.values = true := by
  decide +kernel
theorem c925tlr_closed : every (GhostNGram.checkLocal c925M c925S 2) c925tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 671548962) c925tlrl c925tlrr (by decide +kernel) c925tlrl_closed c925tlrr_closed
theorem c925tl_closed : every (GhostNGram.checkLocal c925M c925S 2) c925tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2979300469589) c925tll c925tlr (by decide +kernel) c925tll_closed c925tlr_closed
theorem c925trll_closed : every (GhostNGram.checkLocal c925M c925S 2) c925trll.values = true := by
  decide +kernel
theorem c925trlr_closed : every (GhostNGram.checkLocal c925M c925S 2) c925trlr.values = true := by
  decide +kernel
theorem c925trl_closed : every (GhostNGram.checkLocal c925M c925S 2) c925trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1476855731) c925trll c925trlr (by decide +kernel) c925trll_closed c925trlr_closed
theorem c925trrl_closed : every (GhostNGram.checkLocal c925M c925S 2) c925trrl.values = true := by
  decide +kernel
theorem c925trrr_closed : every (GhostNGram.checkLocal c925M c925S 2) c925trrr.values = true := by
  decide +kernel
theorem c925trr_closed : every (GhostNGram.checkLocal c925M c925S 2) c925trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1545915071) c925trrl c925trrr (by decide +kernel) c925trrl_closed c925trrr_closed
theorem c925tr_closed : every (GhostNGram.checkLocal c925M c925S 2) c925tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1604919846835) c925trl c925trr (by decide +kernel) c925trl_closed c925trr_closed
theorem c925t_closed : every (GhostNGram.checkLocal c925M c925S 2) c925t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 749561434) c925tl c925tr (by decide +kernel) c925tl_closed c925tr_closed
noncomputable def c925 : VerifiedNonhalting4 := ⟨c925M,
  GhostNGram.check_neverHalts c925M c925S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c925t_closed)⟩
noncomputable def c926M : Machine 4 := unpackMachine4 20516701377
noncomputable def c926tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fcc00c7c0cfc33ccc03c3cf000c3c30fcc3ff0
noncomputable def c926tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffe00fcc3e3cf8cfe3f34c020fc430d3334f02
noncomputable def c926t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c926tl c926tr
noncomputable def c926S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c926t⟩
theorem c926tl_closed : every (GhostNGram.checkLocal c926M c926S 1) c926tl.values = true := by
  decide +kernel
theorem c926tr_closed : every (GhostNGram.checkLocal c926M c926S 1) c926tr.values = true := by
  decide +kernel
theorem c926t_closed : every (GhostNGram.checkLocal c926M c926S 1) c926t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c926tl c926tr (by decide +kernel) c926tl_closed c926tr_closed
noncomputable def c926 : VerifiedNonhalting4 := ⟨c926M,
  GhostNGram.check_neverHalts c926M c926S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c926t_closed)⟩
noncomputable def c927M : Machine 4 := unpackMachine4 20516701577
noncomputable def c927tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffc00c7c3cfcf3cfc03c3cf000c3c30fcc3ff0
noncomputable def c927tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffe00fcc3e3cf8cfe3f34c020fc430d3334f02
noncomputable def c927t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c927tl c927tr
noncomputable def c927S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c927t⟩
theorem c927tl_closed : every (GhostNGram.checkLocal c927M c927S 1) c927tl.values = true := by
  decide +kernel
theorem c927tr_closed : every (GhostNGram.checkLocal c927M c927S 1) c927tr.values = true := by
  decide +kernel
theorem c927t_closed : every (GhostNGram.checkLocal c927M c927S 1) c927t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c927tl c927tr (by decide +kernel) c927tl_closed c927tr_closed
noncomputable def c927 : VerifiedNonhalting4 := ⟨c927M,
  GhostNGram.check_neverHalts c927M c927S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c927t_closed)⟩
noncomputable def c928M : Machine 4 := unpackMachine4 21796701217
noncomputable def c928t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f30f8f3e3008ccd3f34f0203c7ff000c7f3000c3c30f3c030d
noncomputable def c928S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c928t⟩
theorem c928t_closed : every (GhostNGram.checkLocal c928M c928S 1) c928t.values = true := by
  decide +kernel
noncomputable def c928 : VerifiedNonhalting4 := ⟨c928M,
  GhostNGram.check_neverHalts c928M c928S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c928t_closed)⟩
noncomputable def c929M : Machine 4 := unpackMachine4 23204701217
noncomputable def c929tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xcf100c340c313cfc0fff0003c4ff303c3c0fc30000c0f0303ccc0fcf0
noncomputable def c929tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x303030fc333e0c0f83c3e0fcf833020fc0833cd0c3343ccd0ff3400c2
noncomputable def c929t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3853) c929tl c929tr
noncomputable def c929S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c929t⟩
theorem c929tl_closed : every (GhostNGram.checkLocal c929M c929S 2) c929tl.values = true := by
  decide +kernel
theorem c929tr_closed : every (GhostNGram.checkLocal c929M c929S 2) c929tr.values = true := by
  decide +kernel
theorem c929t_closed : every (GhostNGram.checkLocal c929M c929S 2) c929t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3853) c929tl c929tr (by decide +kernel) c929tl_closed c929tr_closed
noncomputable def c929 : VerifiedNonhalting4 := ⟨c929M,
  GhostNGram.check_neverHalts c929M c929S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c929t_closed)⟩
noncomputable def c930M : Machine 4 := unpackMachine4 23268701217
noncomputable def c930tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccd00c40f10c37cf000c3c30fcc3ff0
noncomputable def c930tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcf3e0c0c3c23008f020308c3e
noncomputable def c930t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c930tl c930tr
noncomputable def c930S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c930t⟩
theorem c930tl_closed : every (GhostNGram.checkLocal c930M c930S 1) c930tl.values = true := by
  decide +kernel
theorem c930tr_closed : every (GhostNGram.checkLocal c930M c930S 1) c930tr.values = true := by
  decide +kernel
theorem c930t_closed : every (GhostNGram.checkLocal c930M c930S 1) c930t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c930tl c930tr (by decide +kernel) c930tl_closed c930tr_closed
noncomputable def c930 : VerifiedNonhalting4 := ⟨c930M,
  GhostNGram.check_neverHalts c930M c930S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c930t_closed)⟩
noncomputable def c931M : Machine 4 := unpackMachine4 23332701217
noncomputable def c931tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfcd30080f10c34ccdf3c3ff000c3c30fcc0031
noncomputable def c931tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff0ffc3c300fc33f3cf830303083c230f80c3
noncomputable def c931t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3842) c931tl c931tr
noncomputable def c931S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c931t⟩
theorem c931tl_closed : every (GhostNGram.checkLocal c931M c931S 1) c931tl.values = true := by
  decide +kernel
theorem c931tr_closed : every (GhostNGram.checkLocal c931M c931S 1) c931tr.values = true := by
  decide +kernel
theorem c931t_closed : every (GhostNGram.checkLocal c931M c931S 1) c931t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3842) c931tl c931tr (by decide +kernel) c931tl_closed c931tr_closed
noncomputable def c931 : VerifiedNonhalting4 := ⟨c931M,
  GhostNGram.check_neverHalts c931M c931S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c931t_closed)⟩
noncomputable def c932M : Machine 4 := unpackMachine4 23460701217
noncomputable def c932tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3403103c7cf000c3c30fcc3ff0
noncomputable def c932tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcf3e0c0c0c23f34c023c08c3e
noncomputable def c932t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c932tl c932tr
noncomputable def c932S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c932t⟩
theorem c932tl_closed : every (GhostNGram.checkLocal c932M c932S 1) c932tl.values = true := by
  decide +kernel
theorem c932tr_closed : every (GhostNGram.checkLocal c932M c932S 1) c932tr.values = true := by
  decide +kernel
theorem c932t_closed : every (GhostNGram.checkLocal c932M c932S 1) c932t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c932tl c932tr (by decide +kernel) c932tl_closed c932tr_closed
noncomputable def c932 : VerifiedNonhalting4 := ⟨c932M,
  GhostNGram.check_neverHalts c932M c932S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c932t_closed)⟩
noncomputable def c933M : Machine 4 := unpackMachine4 23524701217
noncomputable def c933tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3403103c7cf000c3c30fcc3ff0
noncomputable def c933tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcf3e0c0c0c23f34c023c08c3e
noncomputable def c933t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c933tl c933tr
noncomputable def c933S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c933t⟩
theorem c933tl_closed : every (GhostNGram.checkLocal c933M c933S 1) c933tl.values = true := by
  decide +kernel
theorem c933tr_closed : every (GhostNGram.checkLocal c933M c933S 1) c933tr.values = true := by
  decide +kernel
theorem c933t_closed : every (GhostNGram.checkLocal c933M c933S 1) c933t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c933tl c933tr (by decide +kernel) c933tl_closed c933tr_closed
noncomputable def c933 : VerifiedNonhalting4 := ⟨c933M,
  GhostNGram.check_neverHalts c933M c933S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c933t_closed)⟩
noncomputable def c934M : Machine 4 := unpackMachine4 23588701217
noncomputable def c934tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccd00c40f10c37cf000c3c30fcc3ff0
noncomputable def c934tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3cf80030c0c0c20008c023c08c3e
noncomputable def c934t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c934tl c934tr
noncomputable def c934S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c934t⟩
theorem c934tl_closed : every (GhostNGram.checkLocal c934M c934S 1) c934tl.values = true := by
  decide +kernel
theorem c934tr_closed : every (GhostNGram.checkLocal c934M c934S 1) c934tr.values = true := by
  decide +kernel
theorem c934t_closed : every (GhostNGram.checkLocal c934M c934S 1) c934t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c934tl c934tr (by decide +kernel) c934tl_closed c934tr_closed
noncomputable def c934 : VerifiedNonhalting4 := ⟨c934M,
  GhostNGram.check_neverHalts c934M c934S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c934t_closed)⟩
noncomputable def c935M : Machine 4 := unpackMachine4 23652701217
noncomputable def c935tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccd00c40f10c37cf000c3c30fcc3ff0
noncomputable def c935tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc0030c0cc3e3008f020308f3e
noncomputable def c935t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c935tl c935tr
noncomputable def c935S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c935t⟩
theorem c935tl_closed : every (GhostNGram.checkLocal c935M c935S 1) c935tl.values = true := by
  decide +kernel
theorem c935tr_closed : every (GhostNGram.checkLocal c935M c935S 1) c935tr.values = true := by
  decide +kernel
theorem c935t_closed : every (GhostNGram.checkLocal c935M c935S 1) c935t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c935tl c935tr (by decide +kernel) c935tl_closed c935tr_closed
noncomputable def c935 : VerifiedNonhalting4 := ⟨c935M,
  GhostNGram.check_neverHalts c935M c935S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c935t_closed)⟩
noncomputable def c936M : Machine 4 := unpackMachine4 23780701217
noncomputable def c936tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc34ccd00c433103c7cf03fc3f3000c3c3033c3ff0
noncomputable def c936tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f0cfcc3e3cf83330308cc23f34c023c08fc2
noncomputable def c936t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c936tl c936tr
noncomputable def c936S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c936t⟩
theorem c936tl_closed : every (GhostNGram.checkLocal c936M c936S 1) c936tl.values = true := by
  decide +kernel
theorem c936tr_closed : every (GhostNGram.checkLocal c936M c936S 1) c936tr.values = true := by
  decide +kernel
theorem c936t_closed : every (GhostNGram.checkLocal c936M c936S 1) c936t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c936tl c936tr (by decide +kernel) c936tl_closed c936tr_closed
noncomputable def c936 : VerifiedNonhalting4 := ⟨c936M,
  GhostNGram.check_neverHalts c936M c936S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c936t_closed)⟩
noncomputable def c937M : Machine 4 := unpackMachine4 23844701217
noncomputable def c937tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc3c3f3303fcc3ff303f0c3fc30000c0f030fc0c0f330
noncomputable def c937tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcc343cf103034030d030c400f1fcfc3fff0000c430f1
noncomputable def c937tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261360) c937tll c937tlr
noncomputable def c937trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc0830020f00833023f334f3cd0c334f0cd0f334ffcd
noncomputable def c937trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc3f3fcf80333000fcfc3e0c0f8f03e0f0f8f33e
noncomputable def c937tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 194) c937trl c937trr
noncomputable def c937t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16141) c937tl c937tr
noncomputable def c937S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c937t⟩
theorem c937tll_closed : every (GhostNGram.checkLocal c937M c937S 2) c937tll.values = true := by
  decide +kernel
theorem c937tlr_closed : every (GhostNGram.checkLocal c937M c937S 2) c937tlr.values = true := by
  decide +kernel
theorem c937tl_closed : every (GhostNGram.checkLocal c937M c937S 2) c937tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261360) c937tll c937tlr (by decide +kernel) c937tll_closed c937tlr_closed
theorem c937trl_closed : every (GhostNGram.checkLocal c937M c937S 2) c937trl.values = true := by
  decide +kernel
theorem c937trr_closed : every (GhostNGram.checkLocal c937M c937S 2) c937trr.values = true := by
  decide +kernel
theorem c937tr_closed : every (GhostNGram.checkLocal c937M c937S 2) c937tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 194) c937trl c937trr (by decide +kernel) c937trl_closed c937trr_closed
theorem c937t_closed : every (GhostNGram.checkLocal c937M c937S 2) c937t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16141) c937tl c937tr (by decide +kernel) c937tl_closed c937tr_closed
noncomputable def c937 : VerifiedNonhalting4 := ⟨c937M,
  GhostNGram.check_neverHalts c937M c937S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c937t_closed)⟩
noncomputable def c938M : Machine 4 := unpackMachine4 23908701217
noncomputable def c938tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f340f10c34ccdf3c3ff000c3c30fcc0031
noncomputable def c938tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f3cf833300fcfc23c080c23308c3e
noncomputable def c938t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c938tl c938tr
noncomputable def c938S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c938t⟩
theorem c938tl_closed : every (GhostNGram.checkLocal c938M c938S 1) c938tl.values = true := by
  decide +kernel
theorem c938tr_closed : every (GhostNGram.checkLocal c938M c938S 1) c938tr.values = true := by
  decide +kernel
theorem c938t_closed : every (GhostNGram.checkLocal c938M c938S 1) c938t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c938tl c938tr (by decide +kernel) c938tl_closed c938tr_closed
noncomputable def c938 : VerifiedNonhalting4 := ⟨c938M,
  GhostNGram.check_neverHalts c938M c938S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c938t_closed)⟩
noncomputable def c939M : Machine 4 := unpackMachine4 24164701217
noncomputable def c939tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3403103c7cf000c3c30fcc3ff0
noncomputable def c939tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcf3e0ccc0c23f34c023c08c3e
noncomputable def c939t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c939tl c939tr
noncomputable def c939S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c939t⟩
theorem c939tl_closed : every (GhostNGram.checkLocal c939M c939S 1) c939tl.values = true := by
  decide +kernel
theorem c939tr_closed : every (GhostNGram.checkLocal c939M c939S 1) c939tr.values = true := by
  decide +kernel
theorem c939t_closed : every (GhostNGram.checkLocal c939M c939S 1) c939t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c939tl c939tr (by decide +kernel) c939tl_closed c939tr_closed
noncomputable def c939 : VerifiedNonhalting4 := ⟨c939M,
  GhostNGram.check_neverHalts c939M c939S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c939t_closed)⟩
noncomputable def c940M : Machine 4 := unpackMachine4 24228701217
noncomputable def c940tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3403103c7cf000c3c30fcc3ff0
noncomputable def c940tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcf3e0ccc0c23f34c023c08c3e
noncomputable def c940t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c940tl c940tr
noncomputable def c940S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c940t⟩
theorem c940tl_closed : every (GhostNGram.checkLocal c940M c940S 1) c940tl.values = true := by
  decide +kernel
theorem c940tr_closed : every (GhostNGram.checkLocal c940M c940S 1) c940tr.values = true := by
  decide +kernel
theorem c940t_closed : every (GhostNGram.checkLocal c940M c940S 1) c940t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c940tl c940tr (by decide +kernel) c940tl_closed c940tr_closed
noncomputable def c940 : VerifiedNonhalting4 := ⟨c940M,
  GhostNGram.check_neverHalts c940M c940S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c940t_closed)⟩
noncomputable def c941M : Machine 4 := unpackMachine4 24292701217
noncomputable def c941tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccd00c40f10c37cf000c3c30fcc3ff0
noncomputable def c941tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f0ccc0f30fccc3e3008f020308f3e
noncomputable def c941t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c941tl c941tr
noncomputable def c941S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c941t⟩
theorem c941tl_closed : every (GhostNGram.checkLocal c941M c941S 1) c941tl.values = true := by
  decide +kernel
theorem c941tr_closed : every (GhostNGram.checkLocal c941M c941S 1) c941tr.values = true := by
  decide +kernel
theorem c941t_closed : every (GhostNGram.checkLocal c941M c941S 1) c941t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c941tl c941tr (by decide +kernel) c941tl_closed c941tr_closed
noncomputable def c941 : VerifiedNonhalting4 := ⟨c941M,
  GhostNGram.check_neverHalts c941M c941S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c941t_closed)⟩
noncomputable def c942M : Machine 4 := unpackMachine4 24548701217
noncomputable def c942tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc340cd0cc7ff000c40f1f3c3f3033c3c3000c0c303cc0ff0
noncomputable def c942tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f0cfcf3e30f833e030ccc23f08c020f34fcd3c0803e
noncomputable def c942t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c942tl c942tr
noncomputable def c942S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c942t⟩
theorem c942tl_closed : every (GhostNGram.checkLocal c942M c942S 1) c942tl.values = true := by
  decide +kernel
theorem c942tr_closed : every (GhostNGram.checkLocal c942M c942S 1) c942tr.values = true := by
  decide +kernel
theorem c942t_closed : every (GhostNGram.checkLocal c942M c942S 1) c942t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c942tl c942tr (by decide +kernel) c942tl_closed c942tr_closed
noncomputable def c942 : VerifiedNonhalting4 := ⟨c942M,
  GhostNGram.check_neverHalts c942M c942S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c942t_closed)⟩
noncomputable def c943M : Machine 4 := unpackMachine4 24740701217
noncomputable def c943tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c7ff000c7f3000c3c300cc3cf0
noncomputable def c943tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcf3e030cf023334fcd3008c3e
noncomputable def c943t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 781) c943tl c943tr
noncomputable def c943S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c943t⟩
theorem c943tl_closed : every (GhostNGram.checkLocal c943M c943S 1) c943tl.values = true := by
  decide +kernel
theorem c943tr_closed : every (GhostNGram.checkLocal c943M c943S 1) c943tr.values = true := by
  decide +kernel
theorem c943t_closed : every (GhostNGram.checkLocal c943M c943S 1) c943t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 781) c943tl c943tr (by decide +kernel) c943tl_closed c943tr_closed
noncomputable def c943 : VerifiedNonhalting4 := ⟨c943M,
  GhostNGram.check_neverHalts c943M c943S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c943t_closed)⟩
noncomputable def c944M : Machine 4 := unpackMachine4 25188701217
noncomputable def c944t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcf3e03ccf023f34c0230f830d00c40f1f3c0030f0c3f30ffc0ccd
noncomputable def c944S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c944t⟩
theorem c944t_closed : every (GhostNGram.checkLocal c944M c944S 1) c944t.values = true := by
  decide +kernel
noncomputable def c944 : VerifiedNonhalting4 := ⟨c944M,
  GhostNGram.check_neverHalts c944M c944S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c944t_closed)⟩
noncomputable def c945M : Machine 4 := unpackMachine4 25508701217
noncomputable def c945tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccd00c40f10c37cf000c3c30fcc3ff0
noncomputable def c945tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3cf833303cc3c23008f020308c3e
noncomputable def c945t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c945tl c945tr
noncomputable def c945S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c945t⟩
theorem c945tl_closed : every (GhostNGram.checkLocal c945M c945S 1) c945tl.values = true := by
  decide +kernel
theorem c945tr_closed : every (GhostNGram.checkLocal c945M c945S 1) c945tr.values = true := by
  decide +kernel
theorem c945t_closed : every (GhostNGram.checkLocal c945M c945S 1) c945t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c945tl c945tr (by decide +kernel) c945tl_closed c945tr_closed
noncomputable def c945 : VerifiedNonhalting4 := ⟨c945M,
  GhostNGram.check_neverHalts c945M c945S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c945t_closed)⟩
noncomputable def c946M : Machine 4 := unpackMachine4 37021217
noncomputable def c946t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30f8f3e30c8ccd3f34f3203c7ff000c7f3000c3c30f3c030d
noncomputable def c946S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c946t⟩
theorem c946t_closed : every (GhostNGram.checkLocal c946M c946S 1) c946t.values = true := by
  decide +kernel
noncomputable def c946 : VerifiedNonhalting4 := ⟨c946M,
  GhostNGram.check_neverHalts c946M c946S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c946t_closed)⟩
noncomputable def c947M : Machine 4 := unpackMachine4 37181217
noncomputable def c947tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xa000e074000390e4150001043905400000704150000000ca0400021c82810000000060005380001806ace00006000000e08281
noncomputable def c947tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x5b568721cd5ab6807042d000a8721cd4ad5a1c8735015b04390b5ab6c10e42d5b56000e074056b90e42d6adae4390b4056807042d
noncomputable def c947tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 744505751581) c947tll c947tlr
noncomputable def c947trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x2b560000e3805680035c16ada000d704002800038e6ada87216e40568e085b92b563821cd56d58e08735015a87216e5ab68e085b9
noncomputable def c947trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x16d580706a25b570439a8800280706a22b5601c1a88002c10e6a2000ae439a88ad5b90e6a25b56e439a88ad5c10e6a2
noncomputable def c947tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1569139458958) c947trl c947trr
noncomputable def c947t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 685803317) c947tl c947tr
noncomputable def c947S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x1c2087390e1c1087200018000), (unpackWindows 6 3 5 0x1ab680ad5b5656ac0028000), c947t⟩
theorem c947tll_closed : every (GhostNGram.checkLocal c947M c947S 2) c947tll.values = true := by
  decide +kernel
theorem c947tlr_closed : every (GhostNGram.checkLocal c947M c947S 2) c947tlr.values = true := by
  decide +kernel
theorem c947tl_closed : every (GhostNGram.checkLocal c947M c947S 2) c947tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 744505751581) c947tll c947tlr (by decide +kernel) c947tll_closed c947tlr_closed
theorem c947trl_closed : every (GhostNGram.checkLocal c947M c947S 2) c947trl.values = true := by
  decide +kernel
theorem c947trr_closed : every (GhostNGram.checkLocal c947M c947S 2) c947trr.values = true := by
  decide +kernel
theorem c947tr_closed : every (GhostNGram.checkLocal c947M c947S 2) c947tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1569139458958) c947trl c947trr (by decide +kernel) c947trl_closed c947trr_closed
theorem c947t_closed : every (GhostNGram.checkLocal c947M c947S 2) c947t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 685803317) c947tl c947tr (by decide +kernel) c947tl_closed c947tr_closed
noncomputable def c947 : VerifiedNonhalting4 := ⟨c947M,
  GhostNGram.check_neverHalts c947M c947S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c947t_closed)⟩
noncomputable def c948M : Machine 4 := unpackMachine4 37341217
noncomputable def c948tll : GhostNGram.LocalTree 4 := unpackTree4 3 4 4 11 0x1400f9d5bb003e7400333215000ecc8540000fa150000035040033214100000030015c000c0bb7000300000fa141
noncomputable def c948tlr : GhostNGram.LocalTree 4 := unpackTree4 3 4 4 11 0x16cfb32d5bb3eccb56efb332dbbbecccb4014fb32dbbbccccb4017b332d005ccccb416f3332d5bbccccb416fb332d
noncomputable def c948tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 4 12595498909) c948tll c948tlr
noncomputable def c948trl : GhostNGram.LocalTree 4 := unpackTree4 3 4 4 11 0x16f332f25bbcccbc8017332e2005eccb880140fae20050007396ec001ce05b03ecb56ec0fb2dbbb03ecb6eec001ce
noncomputable def c948trr : GhostNGram.LocalTree 4 := unpackTree4 3 4 4 10 0xbbb003be96ec0faf2bbb03ebc816c00efa05b3ecbc96ecfb2f205beccbc96efb32f2bbbeccbcaeecfb2f2
noncomputable def c948tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 4 12598850290) c948trl c948trr
noncomputable def c948t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 4 12596523821) c948tl c948tr
noncomputable def c948S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 4 0x3e3ececcccc003000), (unpackWindows 5 3 4 0xbbb5bb05b005000), c948t⟩
theorem c948tll_closed : every (GhostNGram.checkLocal c948M c948S 2) c948tll.values = true := by
  decide +kernel
theorem c948tlr_closed : every (GhostNGram.checkLocal c948M c948S 2) c948tlr.values = true := by
  decide +kernel
theorem c948tl_closed : every (GhostNGram.checkLocal c948M c948S 2) c948tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 4 12595498909) c948tll c948tlr (by decide +kernel) c948tll_closed c948tlr_closed
theorem c948trl_closed : every (GhostNGram.checkLocal c948M c948S 2) c948trl.values = true := by
  decide +kernel
theorem c948trr_closed : every (GhostNGram.checkLocal c948M c948S 2) c948trr.values = true := by
  decide +kernel
theorem c948tr_closed : every (GhostNGram.checkLocal c948M c948S 2) c948tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 4 12598850290) c948trl c948trr (by decide +kernel) c948trl_closed c948trr_closed
theorem c948t_closed : every (GhostNGram.checkLocal c948M c948S 2) c948t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 4 12596523821) c948tl c948tr (by decide +kernel) c948tl_closed c948tr_closed
noncomputable def c948 : VerifiedNonhalting4 := ⟨c948M,
  GhostNGram.check_neverHalts c948M c948S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c948t_closed)⟩
noncomputable def c949M : Machine 4 := unpackMachine4 101501237
noncomputable def c949tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3300cf033ff00fc33f000330f0fcc00f00cc0030c0c3c30ccc3cf0
noncomputable def c949tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cf1c3c4cf1f0c703130c40f1ff303cccf330ccfc300ccf330031
noncomputable def c949tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13068) c949tll c949tlr
noncomputable def c949trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fcdf334fcdfc3730d3c34ccdf03700d3037ff1cfc4ff1003430d
noncomputable def c949trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fc3fc0fcc3fffbcfe3ffbc03fcfbc3e3cfbf32f0c8f3230f8cfe
noncomputable def c949tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c949trl c949trr
noncomputable def c949t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c949tl c949tr
noncomputable def c949S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c949t⟩
theorem c949tll_closed : every (GhostNGram.checkLocal c949M c949S 1) c949tll.values = true := by
  decide +kernel
theorem c949tlr_closed : every (GhostNGram.checkLocal c949M c949S 1) c949tlr.values = true := by
  decide +kernel
theorem c949tl_closed : every (GhostNGram.checkLocal c949M c949S 1) c949tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13068) c949tll c949tlr (by decide +kernel) c949tll_closed c949tlr_closed
theorem c949trl_closed : every (GhostNGram.checkLocal c949M c949S 1) c949trl.values = true := by
  decide +kernel
theorem c949trr_closed : every (GhostNGram.checkLocal c949M c949S 1) c949trr.values = true := by
  decide +kernel
theorem c949tr_closed : every (GhostNGram.checkLocal c949M c949S 1) c949tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c949trl c949trr (by decide +kernel) c949trl_closed c949trr_closed
theorem c949t_closed : every (GhostNGram.checkLocal c949M c949S 1) c949t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c949tl c949tr (by decide +kernel) c949tl_closed c949tr_closed
noncomputable def c949 : VerifiedNonhalting4 := ⟨c949M,
  GhostNGram.check_neverHalts c949M c949S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c949t_closed)⟩
noncomputable def c950M : Machine 4 := unpackMachine4 101501257
noncomputable def c950tllll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xed6d8862700b5b62189c07d6d8862700fd6800018000000000600a740000180015a0000600b5b000050c
noncomputable def c950tlllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xed6c39ea700b5b0e7a9c07d6c39ea701f5b007a9c07d6da862703b5b6a189c02d6c01ea703b5b007a9c0
noncomputable def c950tlll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 780453120448) c950tllll c950tlllr
noncomputable def c950tllrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xaf5b3d42782bd6c3109e0af5a3d42781f5b4e7a9c07d6d09ea703b5b427a9c02d6d39ea703b5b4e7a9c0
noncomputable def c950tllrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xca06bd6ce739e8ad940000a06bd68e739e8af5a01ce7a2bd6e2139e8af5ba84e7a2bd6c2739e8
noncomputable def c950tllr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3012516919784) c950tllrl c950tllrr
noncomputable def c950tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 780411578816) c950tlll c950tllr
noncomputable def c950tlrll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x2d6d0c41ea6ca28f50c1d514e000fa86b656a1881500003d40a0400062188150001a862054000007a815
noncomputable def c950tlrlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x2d7ba84f4d5f5ee213d35ed7b884f4d7b5e8073d3529fa000f4d4b5e8073d357d7a01cf4d4b5ee213d35
noncomputable def c950tlrl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 671104309) c950tlrll c950tlrlr
noncomputable def c950tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x7d7b0c43156b67c310c552d7b0c43154b5b6a1883ded7b39cf4d4b5b621883d000b0c43154b5ece73d357d7b09cf4d7b5ec273d35ed7a39cf4d7b5eea13d352d7a39cf4d5f5e8e73d352d7b09cf4d5f5ece73d35
noncomputable def c950tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2155782159669) c950tlrl c950tlrr
noncomputable def c950tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 70320769) c950tll c950tlr
noncomputable def c950trlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xb3eb0c4fb6405ac310ed9016b0c4fb65f5ecf50c55000b3d43156b67cf50c552d7b3d43157b5ecf50c55
noncomputable def c950trllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xb3eb88621d6bdacf53ed9016b88621d405acf53ed9016a3d4fb66cfa8f53ed9af6a3d4fb66cfacf53ed9
noncomputable def c950trll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3013660983001) c950trlll c950trllr
noncomputable def c950trlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x16b09ea1d6cfa8e7a875af6a39ea1d5453807a875016ba8621d6cfaea18875af6ba8621d405a8e7a875
noncomputable def c950trlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xb8862b08002800068e29fa0001a3abdace7a875af6b09ea1d405ace7a875b3eb39ea1d6ca28000382
noncomputable def c950trlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3090969766005) c950trlrl c950trlrr
noncomputable def c950trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3013693507701) c950trll c950trlr
noncomputable def c950trrll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xed7b8861b38b5ee2186ce7d7b8861b38b5eea18ac22d7b8862b08002ea18ac2ad9fa862b08002807aac2
noncomputable def c950trrlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xed7a39e9b38b5e8e7a6ce7d7a39e9b39f5e807a6ce7d7ba861b3bb5eea186ce2d7a01e9b3bb5e807a6ce
noncomputable def c950trrl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 781392643790) c950trrll c950trrlr
noncomputable def c950trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x16a000edaecfacf50b63af6b3d42d8ebda8f50b63016a3d42d8ecfa8f50b63016b3d42d8ecfac310b63514e000100c05ac310b637d7b39e9b39f5ec27a6ceed7b09e9b38b5ece7a6ceed7b39e9b3abdac310b63
noncomputable def c950trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 781351102158) c950trrl c950trrr
noncomputable def c950tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2982823430850) c950trl c950trr
noncomputable def c950t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 4079886601301) c950tl c950tr
noncomputable def c950S : GhostNGram.Certificate 4 := ⟨(unpackWindows 17 3 5 0x4e7a84f439e803d6a18c43139ce1398e73d427884c039cf501ea10c400018000), (unpackWindows 14 3 5 0x3b5ebebd2d7a53f4b5b57b5b3ea02d6b67d6ca514f65140028000), c950t⟩
theorem c950tllll_closed : every (GhostNGram.checkLocal c950M c950S 2) c950tllll.values = true := by
  decide +kernel
theorem c950tlllr_closed : every (GhostNGram.checkLocal c950M c950S 2) c950tlllr.values = true := by
  decide +kernel
theorem c950tlll_closed : every (GhostNGram.checkLocal c950M c950S 2) c950tlll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 780453120448) c950tllll c950tlllr (by decide +kernel) c950tllll_closed c950tlllr_closed
theorem c950tllrl_closed : every (GhostNGram.checkLocal c950M c950S 2) c950tllrl.values = true := by
  decide +kernel
theorem c950tllrr_closed : every (GhostNGram.checkLocal c950M c950S 2) c950tllrr.values = true := by
  decide +kernel
theorem c950tllr_closed : every (GhostNGram.checkLocal c950M c950S 2) c950tllr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3012516919784) c950tllrl c950tllrr (by decide +kernel) c950tllrl_closed c950tllrr_closed
theorem c950tll_closed : every (GhostNGram.checkLocal c950M c950S 2) c950tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 780411578816) c950tlll c950tllr (by decide +kernel) c950tlll_closed c950tllr_closed
theorem c950tlrll_closed : every (GhostNGram.checkLocal c950M c950S 2) c950tlrll.values = true := by
  decide +kernel
theorem c950tlrlr_closed : every (GhostNGram.checkLocal c950M c950S 2) c950tlrlr.values = true := by
  decide +kernel
theorem c950tlrl_closed : every (GhostNGram.checkLocal c950M c950S 2) c950tlrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 671104309) c950tlrll c950tlrlr (by decide +kernel) c950tlrll_closed c950tlrlr_closed
theorem c950tlrr_closed : every (GhostNGram.checkLocal c950M c950S 2) c950tlrr.values = true := by
  decide +kernel
theorem c950tlr_closed : every (GhostNGram.checkLocal c950M c950S 2) c950tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2155782159669) c950tlrl c950tlrr (by decide +kernel) c950tlrl_closed c950tlrr_closed
theorem c950tl_closed : every (GhostNGram.checkLocal c950M c950S 2) c950tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 70320769) c950tll c950tlr (by decide +kernel) c950tll_closed c950tlr_closed
theorem c950trlll_closed : every (GhostNGram.checkLocal c950M c950S 2) c950trlll.values = true := by
  decide +kernel
theorem c950trllr_closed : every (GhostNGram.checkLocal c950M c950S 2) c950trllr.values = true := by
  decide +kernel
theorem c950trll_closed : every (GhostNGram.checkLocal c950M c950S 2) c950trll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3013660983001) c950trlll c950trllr (by decide +kernel) c950trlll_closed c950trllr_closed
theorem c950trlrl_closed : every (GhostNGram.checkLocal c950M c950S 2) c950trlrl.values = true := by
  decide +kernel
theorem c950trlrr_closed : every (GhostNGram.checkLocal c950M c950S 2) c950trlrr.values = true := by
  decide +kernel
theorem c950trlr_closed : every (GhostNGram.checkLocal c950M c950S 2) c950trlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3090969766005) c950trlrl c950trlrr (by decide +kernel) c950trlrl_closed c950trlrr_closed
theorem c950trl_closed : every (GhostNGram.checkLocal c950M c950S 2) c950trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3013693507701) c950trll c950trlr (by decide +kernel) c950trll_closed c950trlr_closed
theorem c950trrll_closed : every (GhostNGram.checkLocal c950M c950S 2) c950trrll.values = true := by
  decide +kernel
theorem c950trrlr_closed : every (GhostNGram.checkLocal c950M c950S 2) c950trrlr.values = true := by
  decide +kernel
theorem c950trrl_closed : every (GhostNGram.checkLocal c950M c950S 2) c950trrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 781392643790) c950trrll c950trrlr (by decide +kernel) c950trrll_closed c950trrlr_closed
theorem c950trrr_closed : every (GhostNGram.checkLocal c950M c950S 2) c950trrr.values = true := by
  decide +kernel
theorem c950trr_closed : every (GhostNGram.checkLocal c950M c950S 2) c950trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 781351102158) c950trrl c950trrr (by decide +kernel) c950trrl_closed c950trrr_closed
theorem c950tr_closed : every (GhostNGram.checkLocal c950M c950S 2) c950tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2982823430850) c950trl c950trr (by decide +kernel) c950trl_closed c950trr_closed
theorem c950t_closed : every (GhostNGram.checkLocal c950M c950S 2) c950t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 4079886601301) c950tl c950tr (by decide +kernel) c950tl_closed c950tr_closed
noncomputable def c950 : VerifiedNonhalting4 := ⟨c950M,
  GhostNGram.check_neverHalts c950M c950S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c950t_closed)⟩
noncomputable def c951M : Machine 4 := unpackMachine4 101501277
noncomputable def c951tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xca04b5b000050c7d6c000e7a0fd68000180000000006014740000180015a0000602bd6800050c
noncomputable def c951tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xa000f4d6bd6ea187a92d6da861ea5aa38003ea1000001ea057ad50f50c1dad943d43076ca38003ea1
noncomputable def c951tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 16056961) c951tll c951tlr
noncomputable def c951trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x51fa0001a3ab650000382000a0001a3aca3807a8756bea01cfb66cfa8073ed96a8e01ea1d7ad50000382
noncomputable def c951trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x16a000edadafa807ab43b3ea01ead0daa380004037d7a000db3bad78f50ae2ad9e3d42b8aca38000403
noncomputable def c951tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 671591106) c951trl c951trr
noncomputable def c951t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1408346635573) c951tl c951tr
noncomputable def c951S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0xf43d400018000), (unpackWindows 15 3 5 0xfaf547e96b6b3ead7d405ad6cfeb5f5eb6b6575aab28ed51c0028000), c951t⟩
theorem c951tll_closed : every (GhostNGram.checkLocal c951M c951S 2) c951tll.values = true := by
  decide +kernel
theorem c951tlr_closed : every (GhostNGram.checkLocal c951M c951S 2) c951tlr.values = true := by
  decide +kernel
theorem c951tl_closed : every (GhostNGram.checkLocal c951M c951S 2) c951tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 16056961) c951tll c951tlr (by decide +kernel) c951tll_closed c951tlr_closed
theorem c951trl_closed : every (GhostNGram.checkLocal c951M c951S 2) c951trl.values = true := by
  decide +kernel
theorem c951trr_closed : every (GhostNGram.checkLocal c951M c951S 2) c951trr.values = true := by
  decide +kernel
theorem c951tr_closed : every (GhostNGram.checkLocal c951M c951S 2) c951tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 671591106) c951trl c951trr (by decide +kernel) c951trl_closed c951trr_closed
theorem c951t_closed : every (GhostNGram.checkLocal c951M c951S 2) c951t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1408346635573) c951tl c951tr (by decide +kernel) c951tl_closed c951tr_closed
noncomputable def c951 : VerifiedNonhalting4 := ⟨c951M,
  GhostNGram.check_neverHalts c951M c951S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c951t_closed)⟩
noncomputable def c952M : Machine 4 := unpackMachine4 101501297
noncomputable def c952tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x300f100c34fc31ff0c400f1030c70c31000c0f030f0033cc31
noncomputable def c952tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc30c303ec000cf0c30cccb3332f0c3430cdcc337f332
noncomputable def c952t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197389) c952tl c952tr
noncomputable def c952S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 7 3 2 0x3f3f30fcc00), c952t⟩
theorem c952tl_closed : every (GhostNGram.checkLocal c952M c952S 2) c952tl.values = true := by
  decide +kernel
theorem c952tr_closed : every (GhostNGram.checkLocal c952M c952S 2) c952tr.values = true := by
  decide +kernel
theorem c952t_closed : every (GhostNGram.checkLocal c952M c952S 2) c952t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197389) c952tl c952tr (by decide +kernel) c952tl_closed c952tr_closed
noncomputable def c952 : VerifiedNonhalting4 := ⟨c952M,
  GhostNGram.check_neverHalts c952M c952S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c952t_closed)⟩
noncomputable def c953M : Machine 4 := unpackMachine4 101501337
noncomputable def c953t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c30c30cd0ccc8303e030c400f1000c0f030f0030030d
noncomputable def c953S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 3 3 2 0xf0c0), c953t⟩
theorem c953t_closed : every (GhostNGram.checkLocal c953M c953S 2) c953t.values = true := by
  decide +kernel
noncomputable def c953 : VerifiedNonhalting4 := ⟨c953M,
  GhostNGram.check_neverHalts c953M c953S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c953t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part175

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part175
noncomputable def c954M : Machine 4 := unpackMachine4 101501357
noncomputable def c954tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x9ed601c63827b5c70e8d89ed6000e3827b5bace8d82ce8e8e22e0b3a46388b89ed63c3a360b3a00788b82ce9675a2e0b3a61d68b86ed600006000000000180db4c000060005580001802ce80001030b3a0e388b8
noncomputable def c954tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0xb3dd9d1c2ddb76000f0b4b3d8071c2d9eda000f66400061d6715000001e1c540028003c2d00003c38a0400000032810000eb38a067b5ba318e09ed787463827b58e318e09ed718c638000059d6715
noncomputable def c954tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2728874809568) c954tll c954tlr
noncomputable def c954trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0xa0001638059ba3876d016718e1db67b6807876d01671c47744059e1d676d016638e1db4059bad1dd1000b1c3ad340598008dd12cf63c3acd4b3d8e31c2d2cf6e8c70b4b3dc631c2d000aeb3ad340598f11dd1
noncomputable def c954trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x598003a6301663c3a96c059c70ea5b9eda0000c0cb3dba385c62cf718e1718059bacea5b2cf601e1718b3dd9d65c62cf78759718002e1d69ba2cf60001a88002d9d69ba000a01e26e8b3d8e385c6
noncomputable def c954tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3770310198670) c954trl c954trr
noncomputable def c954t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 772525595693) c954tl c954tr
noncomputable def c954S : GhostNGram.Certificate 4 := ⟨(unpackWindows 17 3 5 0x4638747038e003c61d6b3ad18c5d188e31c3a36744038c70e1e1ceb380018000), (unpackWindows 6 3 5 0xb3dedbb01673db40028000), c954t⟩
theorem c954tll_closed : every (GhostNGram.checkLocal c954M c954S 2) c954tll.values = true := by
  decide +kernel
theorem c954tlr_closed : every (GhostNGram.checkLocal c954M c954S 2) c954tlr.values = true := by
  decide +kernel
theorem c954tl_closed : every (GhostNGram.checkLocal c954M c954S 2) c954tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2728874809568) c954tll c954tlr (by decide +kernel) c954tll_closed c954tlr_closed
theorem c954trl_closed : every (GhostNGram.checkLocal c954M c954S 2) c954trl.values = true := by
  decide +kernel
theorem c954trr_closed : every (GhostNGram.checkLocal c954M c954S 2) c954trr.values = true := by
  decide +kernel
theorem c954tr_closed : every (GhostNGram.checkLocal c954M c954S 2) c954tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3770310198670) c954trl c954trr (by decide +kernel) c954trl_closed c954trr_closed
theorem c954t_closed : every (GhostNGram.checkLocal c954M c954S 2) c954t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 772525595693) c954tl c954tr (by decide +kernel) c954tl_closed c954tr_closed
noncomputable def c954 : VerifiedNonhalting4 := ⟨c954M,
  GhostNGram.check_neverHalts c954M c954S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c954t_closed)⟩
noncomputable def c955M : Machine 4 := unpackMachine4 101501377
noncomputable def c955tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x300cf033cf0cfc3ff0ccc3f3000c3030f0c30f0
noncomputable def c955tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff1ffc40f133c7cf1cf33fccfc330ccf330031
noncomputable def c955tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13068) c955tll c955tlr
noncomputable def c955trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc32f0cbccd3f37fcd3c37f0d3037c0d0c34ccd
noncomputable def c955trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cc3ff0fffef00ff033cfbf3efcc8c3ef0fbcfe
noncomputable def c955tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c955trl c955trr
noncomputable def c955t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13) c955tl c955tr
noncomputable def c955S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c955t⟩
theorem c955tll_closed : every (GhostNGram.checkLocal c955M c955S 1) c955tll.values = true := by
  decide +kernel
theorem c955tlr_closed : every (GhostNGram.checkLocal c955M c955S 1) c955tlr.values = true := by
  decide +kernel
theorem c955tl_closed : every (GhostNGram.checkLocal c955M c955S 1) c955tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13068) c955tll c955tlr (by decide +kernel) c955tll_closed c955tlr_closed
theorem c955trl_closed : every (GhostNGram.checkLocal c955M c955S 1) c955trl.values = true := by
  decide +kernel
theorem c955trr_closed : every (GhostNGram.checkLocal c955M c955S 1) c955trr.values = true := by
  decide +kernel
theorem c955tr_closed : every (GhostNGram.checkLocal c955M c955S 1) c955tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c955trl c955trr (by decide +kernel) c955trl_closed c955trr_closed
theorem c955t_closed : every (GhostNGram.checkLocal c955M c955S 1) c955t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13) c955tl c955tr (by decide +kernel) c955tl_closed c955tr_closed
noncomputable def c955 : VerifiedNonhalting4 := ⟨c955M,
  GhostNGram.check_neverHalts c955M c955S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c955t_closed)⟩
noncomputable def c956M : Machine 4 := unpackMachine4 101501397
noncomputable def c956tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x8e5201bdf60b190df67b02c64f7d9ec239480037d82c640000c30b1d00005980000000060005480001808e520000600b1900767b0
noncomputable def c956tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xb1c806fb25000001d98540028003b252c72000ec940000ecc2818e52f7bdf6000000032810000ca30a040005994615
noncomputable def c956tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2445058963416) c956tll c956tlr
noncomputable def c956trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xa00012380588df66650162f7d9994058800bce901623b3f324058becfcc92c72f7bec940028ecca45000afb329140588076665
noncomputable def c956trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x58800395b0162001b52c0588ecc9530162fb3254cb1c8df64be000b66522c800280768b22c7201d92f8b1cbdf64be
noncomputable def c956tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 763564655790) c956trl c956trr
noncomputable def c956t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 763579267877) c956tl c956tr
noncomputable def c956S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0xf7d86fb0076b328f7bc6f7806f7d983b300018000), (unpackWindows 4 3 5 0x2c7202c40028000), c956t⟩
theorem c956tll_closed : every (GhostNGram.checkLocal c956M c956S 2) c956tll.values = true := by
  decide +kernel
theorem c956tlr_closed : every (GhostNGram.checkLocal c956M c956S 2) c956tlr.values = true := by
  decide +kernel
theorem c956tl_closed : every (GhostNGram.checkLocal c956M c956S 2) c956tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2445058963416) c956tll c956tlr (by decide +kernel) c956tll_closed c956tlr_closed
theorem c956trl_closed : every (GhostNGram.checkLocal c956M c956S 2) c956trl.values = true := by
  decide +kernel
theorem c956trr_closed : every (GhostNGram.checkLocal c956M c956S 2) c956trr.values = true := by
  decide +kernel
theorem c956tr_closed : every (GhostNGram.checkLocal c956M c956S 2) c956tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 763564655790) c956trl c956trr (by decide +kernel) c956trl_closed c956trr_closed
theorem c956t_closed : every (GhostNGram.checkLocal c956M c956S 2) c956t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 763579267877) c956tl c956tr (by decide +kernel) c956tl_closed c956tr_closed
noncomputable def c956 : VerifiedNonhalting4 := ⟨c956M,
  GhostNGram.check_neverHalts c956M c956S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c956t_closed)⟩
noncomputable def c957M : Machine 4 := unpackMachine4 101501457
noncomputable def c957tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0xb5b427a9c02d6c39ea702bd6c27a9c02d6c01ea700b5b6a189c0af5a01ea702bd68e7a9c02d6d8862700b5b000058caf5b8862700056800018000000000600a7400001803f5a0000602bd6ea189c0
noncomputable def c957tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x2bd6ea139e8af5a01ce7a2bd6e2139e8ed6d3d42783b5b0f509e0af5b3d42782bd680039e8ed6d0c42780b5b6a7a9c0af5b0c42780b5b627a9c02d6d39ea702bd6e27a9c0af5ba9ea702bd68f509e0
noncomputable def c957tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3012599196096) c957tlll c957tllr
noncomputable def c957tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x7a8150001a862056b65ea1881500003d40a04000000328100010c40a040006218815af5b3d4e7a2bd6c3139e8af5a3d4e7a2bd6e2739e8af5b09ce7a2bd6ce739e8af5ba9ce7a2b658000281
noncomputable def c957tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0xb5ece73d352d7b09cf4d7b5ec273d352d7a39cf4d4b5eea13d35ed7ba84f4d7b5e8e73d352d7b884f4d4b5e8073d35ed7a01cf4d40028003d35594e000fa84b5b431072d29fa000f4d7b5ee213d35
noncomputable def c957tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3071588764701) c957tlrl c957tlrr
noncomputable def c957tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3012532058600) c957tll c957tlr
noncomputable def c957trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0xb5ecf50c55ed7b0c43154002cf50c55000b0c43154b5ecf53d35ed7b3d4f4d4b5ec310c552d7a3d4f4d4b5ec313d35ed7b0c4f4d4b5eea73d352d7b89cf4d7b5ee273d35ed7ba9cf4d7b5e8f53d35
noncomputable def c957trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x2bdac27a875af6a39ea1d405ac27a875594e01ea1d405aea18875af6ba8621d405a8e7a875016b88621d405a8f53ed9016b3d4fb66bdaea13ed9016b883bb66bdae213ed9016b0c4fb66bdae218875
noncomputable def c957trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 4079899446357) c957trll c957trlr
noncomputable def c957trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x3b5ecf506ceed7b0c41b3bb5e8f506ce000ba862b08b5ec310aba000b8862b08002807aac2000a0001a3abdaea7a875b2ca0000e0abdae27a875af6b39ea1d405ae27a875016ba9ea1d4a7e800068e
noncomputable def c957trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x16b3d42d8c05a8003b6b016b0c42d8ebdae218b43af6ba862d0c05a8f50b632d7ba9e9b38b5ece7a6ce2d7b89e9b38b5e8e7a6ce2d7ba861b38b5e807a6ce2d7b09e9b396538000403
noncomputable def c957trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 781384255182) c957trrl c957trrr
noncomputable def c957tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 24375699573) c957trl c957trr
noncomputable def c957t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 4079898541365) c957tl c957tr
noncomputable def c957S : GhostNGram.Certificate 4 := ⟨(unpackWindows 24 3 5 0xd4f589ea73d427a1cf401eb50c62189ea63d4e189ea73c4e739ce1398e73d427884c039cf501ea10c400018000), (unpackWindows 11 3 5 0x1daf4b5e94fd2d6d5ed405ad6cb594f65940028000), c957t⟩
theorem c957tlll_closed : every (GhostNGram.checkLocal c957M c957S 2) c957tlll.values = true := by
  decide +kernel
theorem c957tllr_closed : every (GhostNGram.checkLocal c957M c957S 2) c957tllr.values = true := by
  decide +kernel
theorem c957tll_closed : every (GhostNGram.checkLocal c957M c957S 2) c957tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3012599196096) c957tlll c957tllr (by decide +kernel) c957tlll_closed c957tllr_closed
theorem c957tlrl_closed : every (GhostNGram.checkLocal c957M c957S 2) c957tlrl.values = true := by
  decide +kernel
theorem c957tlrr_closed : every (GhostNGram.checkLocal c957M c957S 2) c957tlrr.values = true := by
  decide +kernel
theorem c957tlr_closed : every (GhostNGram.checkLocal c957M c957S 2) c957tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3071588764701) c957tlrl c957tlrr (by decide +kernel) c957tlrl_closed c957tlrr_closed
theorem c957tl_closed : every (GhostNGram.checkLocal c957M c957S 2) c957tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3012532058600) c957tll c957tlr (by decide +kernel) c957tll_closed c957tlr_closed
theorem c957trll_closed : every (GhostNGram.checkLocal c957M c957S 2) c957trll.values = true := by
  decide +kernel
theorem c957trlr_closed : every (GhostNGram.checkLocal c957M c957S 2) c957trlr.values = true := by
  decide +kernel
theorem c957trl_closed : every (GhostNGram.checkLocal c957M c957S 2) c957trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 4079899446357) c957trll c957trlr (by decide +kernel) c957trll_closed c957trlr_closed
theorem c957trrl_closed : every (GhostNGram.checkLocal c957M c957S 2) c957trrl.values = true := by
  decide +kernel
theorem c957trrr_closed : every (GhostNGram.checkLocal c957M c957S 2) c957trrr.values = true := by
  decide +kernel
theorem c957trr_closed : every (GhostNGram.checkLocal c957M c957S 2) c957trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 781384255182) c957trrl c957trrr (by decide +kernel) c957trrl_closed c957trrr_closed
theorem c957tr_closed : every (GhostNGram.checkLocal c957M c957S 2) c957tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 24375699573) c957trl c957trr (by decide +kernel) c957trl_closed c957trr_closed
theorem c957t_closed : every (GhostNGram.checkLocal c957M c957S 2) c957t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 4079898541365) c957tl c957tr (by decide +kernel) c957tl_closed c957tr_closed
noncomputable def c957 : VerifiedNonhalting4 := ⟨c957M,
  GhostNGram.check_neverHalts c957M c957S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c957t_closed)⟩
noncomputable def c958M : Machine 4 := unpackMachine4 101501477
noncomputable def c958tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xed6c01ea700b5b0e7a9c02d6da862703b5b6a189c02d6c01ea700b5b000058c2d6d886270005680001800000000060167400001803f5a0000603b5b62189c0
noncomputable def c958tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xaf5ba84e7a2bd68e739e8af5a000e7a2bd680739e8af5b884e7a2bd6c3109e0af5a3d42780b5b4e7a9c02d6d09ea703b5b427a9c0ed6d39ea702bd6cf509e0
noncomputable def c958tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 4078891936192) c958tlll c958tllr
noncomputable def c958tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xa000f4d567e8003d35ad963d43076cb38003ea12d6da861cb400062188150001a8620540004310281af5b39ce7a0000000328100003d40a04000007a815
noncomputable def c958tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xed7b39cf4d4002c310c552d7b09cf4d7b5ec273d352d7b39cf4d7b5eea13d352d7a39cf4d7b5ee213d35ed7a01cf4d4b5ee213d352d7ba84f4d7b5e8e73d35
noncomputable def c958tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 781281869109) c958tlrl c958tlrr
noncomputable def c958tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3012586584552) c958tll c958tlr
noncomputable def c958trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xaf6b3d4fb6405ae218875016a3d4fb66bda8f53ed9016b3d4fb6405ac30eed9016b0c4fb64b5ecf50c55ed7b0c43154002cf50c55ed7b3d43156bdac313ed9
noncomputable def c958trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xa0001a3967e800068e016b39ea1d6bdace7a875ad960000e0abda8e7a875016b09ea1d6cb3807a875016ba8621d6bdaea18875016a39ea1d6bdac27a875
noncomputable def c958trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3013693507701) c958trll c958trlr
noncomputable def c958trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x2d7a39e9b3bb5e8e7a6ceed7ba861b38b5e807a6ceed7a01e9b38b5ee2186ceed7b8861b38002ea18ac22d7ba862ae8002e218ac2000a01eab08b5eea186ce
noncomputable def c958trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2bdacf50b63016a000edac05a8f50b63af6a3d42d8c05acf50b63b2ce000100c05ac310b63ed7b09e9b38b5ece7a6ceed7b39e9b3abdac310b63
noncomputable def c958trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 781351102158) c958trrl c958trrr
noncomputable def c958tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 781384256186) c958trl c958trr
noncomputable def c958t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 781351717973) c958tl c958tr
noncomputable def c958S : GhostNGram.Certificate 4 := ⟨(unpackWindows 17 3 5 0x4e7a84f439e803d6a18c43139ce1398e73d427884c039cf501ea10c400018000), (unpackWindows 10 3 5 0x3b5e96bd59fa5adabda80b5ad97659c0028000), c958t⟩
theorem c958tlll_closed : every (GhostNGram.checkLocal c958M c958S 2) c958tlll.values = true := by
  decide +kernel
theorem c958tllr_closed : every (GhostNGram.checkLocal c958M c958S 2) c958tllr.values = true := by
  decide +kernel
theorem c958tll_closed : every (GhostNGram.checkLocal c958M c958S 2) c958tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 4078891936192) c958tlll c958tllr (by decide +kernel) c958tlll_closed c958tllr_closed
theorem c958tlrl_closed : every (GhostNGram.checkLocal c958M c958S 2) c958tlrl.values = true := by
  decide +kernel
theorem c958tlrr_closed : every (GhostNGram.checkLocal c958M c958S 2) c958tlrr.values = true := by
  decide +kernel
theorem c958tlr_closed : every (GhostNGram.checkLocal c958M c958S 2) c958tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 781281869109) c958tlrl c958tlrr (by decide +kernel) c958tlrl_closed c958tlrr_closed
theorem c958tl_closed : every (GhostNGram.checkLocal c958M c958S 2) c958tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3012586584552) c958tll c958tlr (by decide +kernel) c958tll_closed c958tlr_closed
theorem c958trll_closed : every (GhostNGram.checkLocal c958M c958S 2) c958trll.values = true := by
  decide +kernel
theorem c958trlr_closed : every (GhostNGram.checkLocal c958M c958S 2) c958trlr.values = true := by
  decide +kernel
theorem c958trl_closed : every (GhostNGram.checkLocal c958M c958S 2) c958trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3013693507701) c958trll c958trlr (by decide +kernel) c958trll_closed c958trlr_closed
theorem c958trrl_closed : every (GhostNGram.checkLocal c958M c958S 2) c958trrl.values = true := by
  decide +kernel
theorem c958trrr_closed : every (GhostNGram.checkLocal c958M c958S 2) c958trrr.values = true := by
  decide +kernel
theorem c958trr_closed : every (GhostNGram.checkLocal c958M c958S 2) c958trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 781351102158) c958trrl c958trrr (by decide +kernel) c958trrl_closed c958trrr_closed
theorem c958tr_closed : every (GhostNGram.checkLocal c958M c958S 2) c958tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 781384256186) c958trl c958trr (by decide +kernel) c958trl_closed c958trr_closed
theorem c958t_closed : every (GhostNGram.checkLocal c958M c958S 2) c958t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 781351717973) c958tl c958tr (by decide +kernel) c958tl_closed c958tr_closed
noncomputable def c958 : VerifiedNonhalting4 := ⟨c958M,
  GhostNGram.check_neverHalts c958M c958S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c958t_closed)⟩
noncomputable def c959M : Machine 4 := unpackMachine4 101501497
noncomputable def c959tlll : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 12 0x1674c39988b801674732388b8016740000048c01674661d68b8016748e1d68b85a76b00000180a276b000001809d126000001800000000000180dad2600000180000ab00000180dcf6b0000048c
noncomputable def c959tllr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 12 0x2cf6b661d18e02cf6b8e1d18e09ee74000038e02cf6b1e1cc8e02cf6bc39918e02cf6b6470e8d82cf6b7470e8d8016748c6388b801674646388b801674746388b82cf6b7330e8d82cf6b8c70e8d8
noncomputable def c959tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 24690754291896) c959tlll c959tllr
noncomputable def c959tlrl : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 12 0x787159ed6900003d990000000f0e28100000759d6715000008e1d6715000000000328100000b3ace2812cf6b746318e02cf6bc3a318e02cf6b646318e02cf6b8c6318e000000c3ace281
noncomputable def c959tlrr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 11 0x167b73231c2d0167bc3a31c2d0167bc3991c2d0167b661d1c2d0167b8e1d1c2ddad3b00003c2d9d13b00003c2ddcf6b00f0e6250167400f0e6250000500003c2d9ee7b1e1ccc2d
noncomputable def c959tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 790037759278489) c959tlrl c959tlrr
noncomputable def c959tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 791010353551584) c959tll c959tlr
noncomputable def c959trll : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 12 0xb373311dd1000b364711dd1000b31e1ccdd12cf7300071dd1000b3c3ad1dd1000056470eb4d000057470eb4d00005c3aceb4d0167b74631c2d0167b8c631c2d0167b7330eb4d000058c70eb4d
noncomputable def c959trlr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 11 0xb38c63876d000050000058e000b3c3a3876d000b36463876d000b37463876d2ce890007876d2cf73c399876d000b38c711dd1000b3661d676d9ed690007876d000b37323876d
noncomputable def c959trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 770752716241) c959trll c959trlr
noncomputable def c959trrl : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 12 0x167b732385c60167bc3a385c60167b661d65c60167b8e1d65c60167bc39985c6000058e1d69ba00005000789ba00005759d69ba9d13b0000058e0167b00f0e9b200005661d69ba9ee7b000035c6
noncomputable def c959trrr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 11 0xb38c70ea5b000b300003a63000b37330ea5b000b36470ea5b000b37470ea5b2ce89000003032cf7300078a3b0167b746385c60167b8c6385c69ed6900000303000b3c3acea5b
noncomputable def c959trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 24719221032390) c959trrl c959trrr
noncomputable def c959tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 3849643611915662) c959trl c959trr
noncomputable def c959t : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 24719221005357) c959tl c959tr
noncomputable def c959S : GhostNGram.Certificate 4 := ⟨(unpackWindows 27 4 5 0x8c6387463864638c3a3873238c3998000788e1d6661d6759d68c6317463164631c3a31732318e1d1661d1c39918c70e7470e6470e7330e00f0ec3ace1e1cc0000300000), (unpackWindows 12 4 5 0x9ee7b0167b9d13bdad3b016742cf73000b3dcf6b2ce899ed690000500000), c959t⟩
theorem c959tlll_closed : every (GhostNGram.checkLocal c959M c959S 3) c959tlll.values = true := by
  decide +kernel
theorem c959tllr_closed : every (GhostNGram.checkLocal c959M c959S 3) c959tllr.values = true := by
  decide +kernel
theorem c959tll_closed : every (GhostNGram.checkLocal c959M c959S 3) c959tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 24690754291896) c959tlll c959tllr (by decide +kernel) c959tlll_closed c959tllr_closed
theorem c959tlrl_closed : every (GhostNGram.checkLocal c959M c959S 3) c959tlrl.values = true := by
  decide +kernel
theorem c959tlrr_closed : every (GhostNGram.checkLocal c959M c959S 3) c959tlrr.values = true := by
  decide +kernel
theorem c959tlr_closed : every (GhostNGram.checkLocal c959M c959S 3) c959tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 790037759278489) c959tlrl c959tlrr (by decide +kernel) c959tlrl_closed c959tlrr_closed
theorem c959tl_closed : every (GhostNGram.checkLocal c959M c959S 3) c959tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 791010353551584) c959tll c959tlr (by decide +kernel) c959tll_closed c959tlr_closed
theorem c959trll_closed : every (GhostNGram.checkLocal c959M c959S 3) c959trll.values = true := by
  decide +kernel
theorem c959trlr_closed : every (GhostNGram.checkLocal c959M c959S 3) c959trlr.values = true := by
  decide +kernel
theorem c959trl_closed : every (GhostNGram.checkLocal c959M c959S 3) c959trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 770752716241) c959trll c959trlr (by decide +kernel) c959trll_closed c959trlr_closed
theorem c959trrl_closed : every (GhostNGram.checkLocal c959M c959S 3) c959trrl.values = true := by
  decide +kernel
theorem c959trrr_closed : every (GhostNGram.checkLocal c959M c959S 3) c959trrr.values = true := by
  decide +kernel
theorem c959trr_closed : every (GhostNGram.checkLocal c959M c959S 3) c959trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 24719221032390) c959trrl c959trrr (by decide +kernel) c959trrl_closed c959trrr_closed
theorem c959tr_closed : every (GhostNGram.checkLocal c959M c959S 3) c959tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 3849643611915662) c959trl c959trr (by decide +kernel) c959trl_closed c959trr_closed
theorem c959t_closed : every (GhostNGram.checkLocal c959M c959S 3) c959t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 24719221005357) c959tl c959tr (by decide +kernel) c959tl_closed c959tr_closed
noncomputable def c959 : VerifiedNonhalting4 := ⟨c959M,
  GhostNGram.check_neverHalts c959M c959S 3
    (ghost_check_of_parts _ _ _ (by decide +kernel) c959t_closed)⟩
noncomputable def c960M : Machine 4 := unpackMachine4 101501537
noncomputable def c960tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc31003c7c0fcf0ff3cffc3cfc0fff0000c0f0303c3c3c03c
noncomputable def c960tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3ff0c303e3c30cf3c30ff34333203c3430cd0cf343f32
noncomputable def c960t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 781) c960tl c960tr
noncomputable def c960S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcf0fc300), (unpackWindows 3 3 2 0xf0c0), c960t⟩
theorem c960tl_closed : every (GhostNGram.checkLocal c960M c960S 2) c960tl.values = true := by
  decide +kernel
theorem c960tr_closed : every (GhostNGram.checkLocal c960M c960S 2) c960tr.values = true := by
  decide +kernel
theorem c960t_closed : every (GhostNGram.checkLocal c960M c960S 2) c960t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 781) c960tl c960tr (by decide +kernel) c960tl_closed c960tr_closed
noncomputable def c960 : VerifiedNonhalting4 := ⟨c960M,
  GhostNGram.check_neverHalts c960M c960S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c960t_closed)⟩
noncomputable def c961M : Machine 4 := unpackMachine4 101501557
noncomputable def c961tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x303cf0f3cf0cfc3ff0ccc3f3000c3030f0c30f0
noncomputable def c961tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fc40f133c7cf1cff3ffcfcf30fcf3f0031
noncomputable def c961tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13116) c961tll c961tlr
noncomputable def c961trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fcd30c8ccdf334fcd0c34f0d0034c0df037f0d
noncomputable def c961trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff0fc03fc0fcc3fcfbcfe30fbc3e3cfbffe
noncomputable def c961tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c961trl c961trr
noncomputable def c961t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c961tl c961tr
noncomputable def c961S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c961t⟩
theorem c961tll_closed : every (GhostNGram.checkLocal c961M c961S 1) c961tll.values = true := by
  decide +kernel
theorem c961tlr_closed : every (GhostNGram.checkLocal c961M c961S 1) c961tlr.values = true := by
  decide +kernel
theorem c961tl_closed : every (GhostNGram.checkLocal c961M c961S 1) c961tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13116) c961tll c961tlr (by decide +kernel) c961tll_closed c961tlr_closed
theorem c961trl_closed : every (GhostNGram.checkLocal c961M c961S 1) c961trl.values = true := by
  decide +kernel
theorem c961trr_closed : every (GhostNGram.checkLocal c961M c961S 1) c961trr.values = true := by
  decide +kernel
theorem c961tr_closed : every (GhostNGram.checkLocal c961M c961S 1) c961tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c961trl c961trr (by decide +kernel) c961trl_closed c961trr_closed
theorem c961t_closed : every (GhostNGram.checkLocal c961M c961S 1) c961t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c961tl c961tr (by decide +kernel) c961tl_closed c961tr_closed
noncomputable def c961 : VerifiedNonhalting4 := ⟨c961M,
  GhostNGram.check_neverHalts c961M c961S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c961t_closed)⟩
noncomputable def c962M : Machine 4 := unpackMachine4 101501597
noncomputable def c962t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c30c30cd0ccc8303e030c400f1000c0f030f00f0030d
noncomputable def c962S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 3 3 2 0xf0c0), c962t⟩
theorem c962t_closed : every (GhostNGram.checkLocal c962M c962S 2) c962t.values = true := by
  decide +kernel
noncomputable def c962 : VerifiedNonhalting4 := ⟨c962M,
  GhostNGram.check_neverHalts c962M c962S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c962t_closed)⟩
noncomputable def c963M : Machine 4 := unpackMachine4 165501217
noncomputable def c963tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3c00d00c34fc31ff0c400f13c0c7f031000c0f030f00c40c31
noncomputable def c963tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf0c3fc30c303e3c00ff003fc0c833320c33730cdcc0cbf332
noncomputable def c963t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246541) c963tl c963tr
noncomputable def c963S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 6 3 2 0xfcfcc3f00), c963t⟩
theorem c963tl_closed : every (GhostNGram.checkLocal c963M c963S 2) c963tl.values = true := by
  decide +kernel
theorem c963tr_closed : every (GhostNGram.checkLocal c963M c963S 2) c963tr.values = true := by
  decide +kernel
theorem c963t_closed : every (GhostNGram.checkLocal c963M c963S 2) c963t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246541) c963tl c963tr (by decide +kernel) c963tl_closed c963tr_closed
noncomputable def c963 : VerifiedNonhalting4 := ⟨c963M,
  GhostNGram.check_neverHalts c963M c963S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c963t_closed)⟩
noncomputable def c964M : Machine 4 := unpackMachine4 1509501217
noncomputable def c964tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x4150515000001c945400000032810000a828a040000e4a2816dce0000601cd400001800000000060005380001806b8e0000602ad40000180
noncomputable def c964tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x1cd72a0a835ab5ca82a0d5b568003ba1000aa82a0d4ad72a0a835736e000e476adb800391d2b5c000e475cd7000391dab5c000e475ae68003ba1
noncomputable def c964tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 671103261) c964tlll c964tllr
noncomputable def c964tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x1ae6c150ab96d5b0542ae5cda8e4a835ab6a392a0d4056c150ab9735c392a0d6ad70e4a835736aa82a0d6adaaa0a8352b5c392a0d4ada8e4a835
noncomputable def c964tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x6b9b2541555ae6c1505556d5b0541554056c9505556b9a01caae5b568072ab96b9b2542ae5b56c950ab9015a01caae4056c150555
noncomputable def c964tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 23296543417) c964tlrl c964tlrr
noncomputable def c964tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 745891997749) c964tll c964tlr
noncomputable def c964trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x1cd741506aa000b2541aaaadb800038e000b0541aa8ad741506aa2b5c0000e39cd7000038e6b9a01c9575b56807255d000a0000e39cdb800038e
noncomputable def c964trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x735c3929b08adaaa0a6c2736aa829b0aadaaa0a6c2735c01c9aa9cd72a0a6c2735d2541aa800280726aa2b5c01c9aaaad72a0a6c2
noncomputable def c964trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 744985265834) c964trll c964trlr
noncomputable def c964trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x1b56800040f6b9b0541cadcda80036caab6a000db29ae6800040f735c000db2aad700036ca2b6a3929b09cda8e4a6c2ab6a3929b08ada80036ca
noncomputable def c964trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x6b9a000dd2c0568e4a7436b9a3929d0c056800374b6d5a01c9cac056aa0a7436b9b2541cadb56c95072b6b9a01c9cadae6aa0a743
noncomputable def c964trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1878714025771) c964trrl c964trrr
noncomputable def c964tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2943946630850) c964trl c964trr
noncomputable def c964t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1878722413909) c964tl c964tr
noncomputable def c964S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x1ca4a841501c94a8280018000), (unpackWindows 13 3 5 0x55b7736f56d5cda95b5ab5ce6b8ad736ad6b9a02b40028000), c964t⟩
theorem c964tlll_closed : every (GhostNGram.checkLocal c964M c964S 2) c964tlll.values = true := by
  decide +kernel
theorem c964tllr_closed : every (GhostNGram.checkLocal c964M c964S 2) c964tllr.values = true := by
  decide +kernel
theorem c964tll_closed : every (GhostNGram.checkLocal c964M c964S 2) c964tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 671103261) c964tlll c964tllr (by decide +kernel) c964tlll_closed c964tllr_closed
theorem c964tlrl_closed : every (GhostNGram.checkLocal c964M c964S 2) c964tlrl.values = true := by
  decide +kernel
theorem c964tlrr_closed : every (GhostNGram.checkLocal c964M c964S 2) c964tlrr.values = true := by
  decide +kernel
theorem c964tlr_closed : every (GhostNGram.checkLocal c964M c964S 2) c964tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 23296543417) c964tlrl c964tlrr (by decide +kernel) c964tlrl_closed c964tlrr_closed
theorem c964tl_closed : every (GhostNGram.checkLocal c964M c964S 2) c964tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 745891997749) c964tll c964tlr (by decide +kernel) c964tll_closed c964tlr_closed
theorem c964trll_closed : every (GhostNGram.checkLocal c964M c964S 2) c964trll.values = true := by
  decide +kernel
theorem c964trlr_closed : every (GhostNGram.checkLocal c964M c964S 2) c964trlr.values = true := by
  decide +kernel
theorem c964trl_closed : every (GhostNGram.checkLocal c964M c964S 2) c964trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 744985265834) c964trll c964trlr (by decide +kernel) c964trll_closed c964trlr_closed
theorem c964trrl_closed : every (GhostNGram.checkLocal c964M c964S 2) c964trrl.values = true := by
  decide +kernel
theorem c964trrr_closed : every (GhostNGram.checkLocal c964M c964S 2) c964trrr.values = true := by
  decide +kernel
theorem c964trr_closed : every (GhostNGram.checkLocal c964M c964S 2) c964trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1878714025771) c964trrl c964trrr (by decide +kernel) c964trrl_closed c964trrr_closed
theorem c964tr_closed : every (GhostNGram.checkLocal c964M c964S 2) c964tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2943946630850) c964trl c964trr (by decide +kernel) c964trl_closed c964trr_closed
theorem c964t_closed : every (GhostNGram.checkLocal c964M c964S 2) c964t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1878722413909) c964tl c964tr (by decide +kernel) c964tl_closed c964tr_closed
noncomputable def c964 : VerifiedNonhalting4 := ⟨c964M,
  GhostNGram.check_neverHalts c964M c964S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c964t_closed)⟩
noncomputable def c965M : Machine 4 := unpackMachine4 2789501217
noncomputable def c965tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3fc310f0c73c313f0c7c031000c330303c0c00c31
noncomputable def c965tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30334c30df0c3400f1cccc4f331fccc4030d
noncomputable def c965tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13105) c965tll c965tlr
noncomputable def c965trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfccc833323cccbc0320c33730cd300cb3032
noncomputable def c965trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc03cf0c3fc30f3003fc3cbc03e0c0f8f003
noncomputable def c965tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61682) c965trl c965trr
noncomputable def c965t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245965) c965tl c965tr
noncomputable def c965S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 7 3 2 0x3f3f30fc300), c965t⟩
theorem c965tll_closed : every (GhostNGram.checkLocal c965M c965S 2) c965tll.values = true := by
  decide +kernel
theorem c965tlr_closed : every (GhostNGram.checkLocal c965M c965S 2) c965tlr.values = true := by
  decide +kernel
theorem c965tl_closed : every (GhostNGram.checkLocal c965M c965S 2) c965tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13105) c965tll c965tlr (by decide +kernel) c965tll_closed c965tlr_closed
theorem c965trl_closed : every (GhostNGram.checkLocal c965M c965S 2) c965trl.values = true := by
  decide +kernel
theorem c965trr_closed : every (GhostNGram.checkLocal c965M c965S 2) c965trr.values = true := by
  decide +kernel
theorem c965tr_closed : every (GhostNGram.checkLocal c965M c965S 2) c965tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61682) c965trl c965trr (by decide +kernel) c965trl_closed c965trr_closed
theorem c965t_closed : every (GhostNGram.checkLocal c965M c965S 2) c965t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245965) c965tl c965tr (by decide +kernel) c965tl_closed c965tr_closed
noncomputable def c965 : VerifiedNonhalting4 := ⟨c965M,
  GhostNGram.check_neverHalts c965M c965S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c965t_closed)⟩
noncomputable def c966M : Machine 4 := unpackMachine4 4069501217
noncomputable def c966tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xf0c34030d30c37f331cccc4f331003c7fc31cf0c4fc31030c40030cc0c0f0300f0c43331
noncomputable def c966tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfc03cf0c3fc30c303efc3cbc03ecc00ff3320ccc8f332300cbc0cd0c33730cdf00c8f0f2
noncomputable def c966t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49357) c966tl c966tr
noncomputable def c966S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 7 3 2 0x3f3f30fc300), c966t⟩
theorem c966tl_closed : every (GhostNGram.checkLocal c966M c966S 2) c966tl.values = true := by
  decide +kernel
theorem c966tr_closed : every (GhostNGram.checkLocal c966M c966S 2) c966tr.values = true := by
  decide +kernel
theorem c966t_closed : every (GhostNGram.checkLocal c966M c966S 2) c966t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49357) c966tl c966tr (by decide +kernel) c966tl_closed c966tr_closed
noncomputable def c966 : VerifiedNonhalting4 := ⟨c966M,
  GhostNGram.check_neverHalts c966M c966S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c966t_closed)⟩
noncomputable def c967M : Machine 4 := unpackMachine4 5349501217
noncomputable def c967tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3f0c7cc310f0c73c31030c70c31000c330303c0c0cc31
noncomputable def c967tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc30dc03c4030dc0c37f3310ccc733313ccc400f1
noncomputable def c967tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261169) c967tll c967tlr
noncomputable def c967trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfccc83332cccc8f332cc337003230337c0cd0c334c032
noncomputable def c967trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f00fcc00cf0c3fc30fc003fc3cbc03e0c0f83003
noncomputable def c967tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61682) c967trl c967trr
noncomputable def c967t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246541) c967tl c967tr
noncomputable def c967S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c967t⟩
theorem c967tll_closed : every (GhostNGram.checkLocal c967M c967S 2) c967tll.values = true := by
  decide +kernel
theorem c967tlr_closed : every (GhostNGram.checkLocal c967M c967S 2) c967tlr.values = true := by
  decide +kernel
theorem c967tl_closed : every (GhostNGram.checkLocal c967M c967S 2) c967tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261169) c967tll c967tlr (by decide +kernel) c967tll_closed c967tlr_closed
theorem c967trl_closed : every (GhostNGram.checkLocal c967M c967S 2) c967trl.values = true := by
  decide +kernel
theorem c967trr_closed : every (GhostNGram.checkLocal c967M c967S 2) c967trr.values = true := by
  decide +kernel
theorem c967tr_closed : every (GhostNGram.checkLocal c967M c967S 2) c967tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61682) c967trl c967trr (by decide +kernel) c967trl_closed c967trr_closed
theorem c967t_closed : every (GhostNGram.checkLocal c967M c967S 2) c967t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246541) c967tl c967tr (by decide +kernel) c967tl_closed c967tr_closed
noncomputable def c967 : VerifiedNonhalting4 := ⟨c967M,
  GhostNGram.check_neverHalts c967M c967S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c967t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part175

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part175
noncomputable def c968M : Machine 4 := unpackMachine4 9189501217
noncomputable def c968tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcf0c4fc31fc0c40c310f0c43031cc0c4f030000c33030000c4f031
noncomputable def c968tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c037f00df0034300dcc03400f100034f3310ccc73331fccc4c00d
noncomputable def c968tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261169) c968tll c968tlr
noncomputable def c968trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfc0c83332f00c830323c0c830cdcc334c0cd30c37c30df0334c032
noncomputable def c968trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f0c3fc03cf003fc00cf0c3f00f8303efccc8f0f2fc3cb3003
noncomputable def c968tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62258) c968trl c968trr
noncomputable def c968t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 781) c968tl c968tr
noncomputable def c968S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 7 3 2 0x3f3f30fc300), c968t⟩
theorem c968tll_closed : every (GhostNGram.checkLocal c968M c968S 2) c968tll.values = true := by
  decide +kernel
theorem c968tlr_closed : every (GhostNGram.checkLocal c968M c968S 2) c968tlr.values = true := by
  decide +kernel
theorem c968tl_closed : every (GhostNGram.checkLocal c968M c968S 2) c968tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261169) c968tll c968tlr (by decide +kernel) c968tll_closed c968tlr_closed
theorem c968trl_closed : every (GhostNGram.checkLocal c968M c968S 2) c968trl.values = true := by
  decide +kernel
theorem c968trr_closed : every (GhostNGram.checkLocal c968M c968S 2) c968trr.values = true := by
  decide +kernel
theorem c968tr_closed : every (GhostNGram.checkLocal c968M c968S 2) c968tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62258) c968trl c968trr (by decide +kernel) c968trl_closed c968trr_closed
theorem c968t_closed : every (GhostNGram.checkLocal c968M c968S 2) c968t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 781) c968tl c968tr (by decide +kernel) c968tl_closed c968tr_closed
noncomputable def c968 : VerifiedNonhalting4 := ⟨c968M,
  GhostNGram.check_neverHalts c968M c968S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c968t_closed)⟩
noncomputable def c969M : Machine 4 := unpackMachine4 10469501217
noncomputable def c969tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x28003a1d2b5c000e874000515051500003a28a040004150515000001d1455b798000ca00000000ca05ae380001800000000060005380001806ba600032800002a0a281
noncomputable def c969tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x735d9a2a0d6ed7668a835bb6ea82a0d4002e68a8352b5d9a2a0d6ed72a0a8352b6ea82a0d4ad72a0a835bb5c000e874002aa0a835735ca82a0d5cdbaa0a835
noncomputable def c969tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1981858986525) c969tlll c969tllr
noncomputable def c969tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x568334bb96b9a0cd2ee5ae68074bb96ddb4542ee40568074bb96dda01d2ee5b76c150bb9015b4542ee4056c150bb9736f9a2a0d6edbe68a8356b9b0542ee5ae6d150bb9
noncomputable def c969tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x6b9b4541575b76d15055d6b9b0541575b76c15055d015b4541575cdb8019a4dbb6e0066936ed70019a4d2b5c0066935cd70019a4d2b6e0066934056c15055d
noncomputable def c969tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1887238835129) c969tlrl c969tlrr
noncomputable def c969tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 746223872053) c969tll c969tlr
noncomputable def c969trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0xad703346aa735c0cd1aa9cd751506aa000b4541aa8ad751506aa000a01d1aa8002c1506aa2b5d0541aa8002800038e6b9a0cd1575b76833455d2b5c0000e39cd741506aa
noncomputable def c969trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x735d9a29b0aed7668a6c22b6ea829b09cdbaa0a6c2bb6ea829b0aedb80089b6735ca829b08adb80089b6735c00226daed700089b6736e00226daed72a0a6c2
noncomputable def c969trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 744908425654) c969trll c969trlr
noncomputable def c969trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x1b76800040f6b9b0541caeedb80196d22b6e0065b49cdb80196d2735c0000f9aedb80036d2735c0065b48adb80036d2736f9a29b0aedbe68a6c2736e000db4aed700196d2
noncomputable def c969trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x6b9a000119db7680004676b9b9a29d0c05680037536b9a0065d4c056aa0a7436b9aa829d0dae6833472b6b9b4541cadb76d15072b6dda0cd1cac056e68a743
noncomputable def c969trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1887303960363) c969trrl c969trrr
noncomputable def c969tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 746223871682) c969trl c969trr
noncomputable def c969t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 23223027037) c969tl c969tr
noncomputable def c969S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x19066801d28a84150cd14a8280018000), (unpackWindows 11 3 5 0x176ddcdb95b7bb5ce6b8ad736ed6b9a02b40028000), c969t⟩
theorem c969tlll_closed : every (GhostNGram.checkLocal c969M c969S 2) c969tlll.values = true := by
  decide +kernel
theorem c969tllr_closed : every (GhostNGram.checkLocal c969M c969S 2) c969tllr.values = true := by
  decide +kernel
theorem c969tll_closed : every (GhostNGram.checkLocal c969M c969S 2) c969tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1981858986525) c969tlll c969tllr (by decide +kernel) c969tlll_closed c969tllr_closed
theorem c969tlrl_closed : every (GhostNGram.checkLocal c969M c969S 2) c969tlrl.values = true := by
  decide +kernel
theorem c969tlrr_closed : every (GhostNGram.checkLocal c969M c969S 2) c969tlrr.values = true := by
  decide +kernel
theorem c969tlr_closed : every (GhostNGram.checkLocal c969M c969S 2) c969tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1887238835129) c969tlrl c969tlrr (by decide +kernel) c969tlrl_closed c969tlrr_closed
theorem c969tl_closed : every (GhostNGram.checkLocal c969M c969S 2) c969tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 746223872053) c969tll c969tlr (by decide +kernel) c969tll_closed c969tlr_closed
theorem c969trll_closed : every (GhostNGram.checkLocal c969M c969S 2) c969trll.values = true := by
  decide +kernel
theorem c969trlr_closed : every (GhostNGram.checkLocal c969M c969S 2) c969trlr.values = true := by
  decide +kernel
theorem c969trl_closed : every (GhostNGram.checkLocal c969M c969S 2) c969trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 744908425654) c969trll c969trlr (by decide +kernel) c969trll_closed c969trlr_closed
theorem c969trrl_closed : every (GhostNGram.checkLocal c969M c969S 2) c969trrl.values = true := by
  decide +kernel
theorem c969trrr_closed : every (GhostNGram.checkLocal c969M c969S 2) c969trrr.values = true := by
  decide +kernel
theorem c969trr_closed : every (GhostNGram.checkLocal c969M c969S 2) c969trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1887303960363) c969trrl c969trrr (by decide +kernel) c969trrl_closed c969trrr_closed
theorem c969tr_closed : every (GhostNGram.checkLocal c969M c969S 2) c969tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 746223871682) c969trl c969trr (by decide +kernel) c969trl_closed c969trr_closed
theorem c969t_closed : every (GhostNGram.checkLocal c969M c969S 2) c969t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 23223027037) c969tl c969tr (by decide +kernel) c969tl_closed c969tr_closed
noncomputable def c969 : VerifiedNonhalting4 := ⟨c969M,
  GhostNGram.check_neverHalts c969M c969S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c969t_closed)⟩
noncomputable def c970M : Machine 4 := unpackMachine4 11749501217
noncomputable def c970tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x333313ccc4fc31ff0c43331030c43c31000c330303c0c33c31
noncomputable def c970tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x300c830cdcc3340032f0c34c0cd003c4030d30c37c0cd
noncomputable def c970tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258865) c970tll c970tlr
noncomputable def c970trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcc00c303e0000c30033c3cbf0f20ccc8f332fcccbc03e
noncomputable def c970trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc03c300fcc03cf00f0003cc00ffc00cf0c3fc30fc00f
noncomputable def c970tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61443) c970trl c970trr
noncomputable def c970t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245810) c970tl c970tr
noncomputable def c970S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 7 3 2 0x3f3f30fc300), c970t⟩
theorem c970tll_closed : every (GhostNGram.checkLocal c970M c970S 2) c970tll.values = true := by
  decide +kernel
theorem c970tlr_closed : every (GhostNGram.checkLocal c970M c970S 2) c970tlr.values = true := by
  decide +kernel
theorem c970tl_closed : every (GhostNGram.checkLocal c970M c970S 2) c970tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258865) c970tll c970tlr (by decide +kernel) c970tll_closed c970tlr_closed
theorem c970trl_closed : every (GhostNGram.checkLocal c970M c970S 2) c970trl.values = true := by
  decide +kernel
theorem c970trr_closed : every (GhostNGram.checkLocal c970M c970S 2) c970trr.values = true := by
  decide +kernel
theorem c970tr_closed : every (GhostNGram.checkLocal c970M c970S 2) c970tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61443) c970trl c970trr (by decide +kernel) c970trl_closed c970trr_closed
theorem c970t_closed : every (GhostNGram.checkLocal c970M c970S 2) c970t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245810) c970tl c970tr (by decide +kernel) c970tl_closed c970tr_closed
noncomputable def c970 : VerifiedNonhalting4 := ⟨c970M,
  GhostNGram.check_neverHalts c970M c970S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c970t_closed)⟩
noncomputable def c971M : Machine 4 := unpackMachine4 14309501217
noncomputable def c971tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x72515000a000e4740002a0a28100003928a04000415051573520000602ad480001800000000060005380001806b8e00006000000003281
noncomputable def c971tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x1cdaaa0a835ab6aa82a0d5cd72a0a835ab5ca82a0d4adaaa0a8356d5a000ec94002aa0a835735c000e476ad7000391d6b9a000ec94ad72a0a835
noncomputable def c971tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 744908405021) c971tlll c971tllr
noncomputable def c971tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xada8076835736a01da0d4ad70076835735c01da0d6ad700768352b6b682a0d5cdada0a8352b5d682a0d5cd75a0a835ab5d682a0d6adada0a835
noncomputable def c971tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x56c1505556b9b05415540568072ab96b9a01caae5b568072ab9015a3b42ae5ae68ed0ab9015b0542ae5ae6c150ab96d5b0542ae5b568ed0ab9
noncomputable def c971tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2944871655477) c971tlrl c971tlrr
noncomputable def c971tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 765503541) c971tll c971tlr
noncomputable def c971trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x1cd741506aa2b5c3b41aaaad7000038e000b0541aa8ad741506aa000a0000e38ad7000038e015a3b41555ae68ed05556d5a3b41555cd7000038e
noncomputable def c971trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x1cdada0a6c2ab6b6829b09cd75a0a6c2ab5d6829b08adada0a6c22b6aa829b09cdaaa0a6c2000a01c9aa9cd72a0a6c2ab5ca829b0aadaaa0a6c2
noncomputable def c971trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1981874505386) c971trll c971trlr
noncomputable def c971trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x1b56800048f6b9b0541caeada80036ca735c000db69ae6800048fab6a01d9b08ada80036caab5c01d9b08ada80766c2736a01d9b09cda80036ca
noncomputable def c971trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x6d5a000dd6dae68076743015a000dd2dae6800375b6b9aa829d0c056da0a7436b9a3b41cadb568ed072b015aa829d0dae6da0a743
noncomputable def c971trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1878714025771) c971trrl c971trrr
noncomputable def c971tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1981859456706) c971trl c971trr
noncomputable def c971t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1878714025301) c971tl c971tr
noncomputable def c971S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0xec01c87684150b414a8280018000), (unpackWindows 11 3 5 0x156d5cda95b5ab5ce6b8ad736ad6b9a02b40028000), c971t⟩
theorem c971tlll_closed : every (GhostNGram.checkLocal c971M c971S 2) c971tlll.values = true := by
  decide +kernel
theorem c971tllr_closed : every (GhostNGram.checkLocal c971M c971S 2) c971tllr.values = true := by
  decide +kernel
theorem c971tll_closed : every (GhostNGram.checkLocal c971M c971S 2) c971tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 744908405021) c971tlll c971tllr (by decide +kernel) c971tlll_closed c971tllr_closed
theorem c971tlrl_closed : every (GhostNGram.checkLocal c971M c971S 2) c971tlrl.values = true := by
  decide +kernel
theorem c971tlrr_closed : every (GhostNGram.checkLocal c971M c971S 2) c971tlrr.values = true := by
  decide +kernel
theorem c971tlr_closed : every (GhostNGram.checkLocal c971M c971S 2) c971tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2944871655477) c971tlrl c971tlrr (by decide +kernel) c971tlrl_closed c971tlrr_closed
theorem c971tl_closed : every (GhostNGram.checkLocal c971M c971S 2) c971tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 765503541) c971tll c971tlr (by decide +kernel) c971tll_closed c971tlr_closed
theorem c971trll_closed : every (GhostNGram.checkLocal c971M c971S 2) c971trll.values = true := by
  decide +kernel
theorem c971trlr_closed : every (GhostNGram.checkLocal c971M c971S 2) c971trlr.values = true := by
  decide +kernel
theorem c971trl_closed : every (GhostNGram.checkLocal c971M c971S 2) c971trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1981874505386) c971trll c971trlr (by decide +kernel) c971trll_closed c971trlr_closed
theorem c971trrl_closed : every (GhostNGram.checkLocal c971M c971S 2) c971trrl.values = true := by
  decide +kernel
theorem c971trrr_closed : every (GhostNGram.checkLocal c971M c971S 2) c971trrr.values = true := by
  decide +kernel
theorem c971trr_closed : every (GhostNGram.checkLocal c971M c971S 2) c971trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1878714025771) c971trrl c971trrr (by decide +kernel) c971trrl_closed c971trrr_closed
theorem c971tr_closed : every (GhostNGram.checkLocal c971M c971S 2) c971tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1981859456706) c971trl c971trr (by decide +kernel) c971trl_closed c971trr_closed
theorem c971t_closed : every (GhostNGram.checkLocal c971M c971S 2) c971t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1878714025301) c971tl c971tr (by decide +kernel) c971tl_closed c971tr_closed
noncomputable def c971 : VerifiedNonhalting4 := ⟨c971M,
  GhostNGram.check_neverHalts c971M c971S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c971t_closed)⟩
noncomputable def c972M : Machine 4 := unpackMachine4 15589501217
noncomputable def c972tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3fc310f0c73c313f0c7f031000c330303c0c00c31
noncomputable def c972tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30334c30df0c3400f1cccc4f331fccc4030d
noncomputable def c972tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13105) c972tll c972tlr
noncomputable def c972trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfccc833323cccbc0320c33730cd300cbf032
noncomputable def c972trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc0fcf0c3fc30f3003fc3cbc03e0c0fbf003
noncomputable def c972tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61682) c972trl c972trr
noncomputable def c972t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245965) c972tl c972tr
noncomputable def c972S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 7 3 2 0x3f3f30fc300), c972t⟩
theorem c972tll_closed : every (GhostNGram.checkLocal c972M c972S 2) c972tll.values = true := by
  decide +kernel
theorem c972tlr_closed : every (GhostNGram.checkLocal c972M c972S 2) c972tlr.values = true := by
  decide +kernel
theorem c972tl_closed : every (GhostNGram.checkLocal c972M c972S 2) c972tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13105) c972tll c972tlr (by decide +kernel) c972tll_closed c972tlr_closed
theorem c972trl_closed : every (GhostNGram.checkLocal c972M c972S 2) c972trl.values = true := by
  decide +kernel
theorem c972trr_closed : every (GhostNGram.checkLocal c972M c972S 2) c972trr.values = true := by
  decide +kernel
theorem c972tr_closed : every (GhostNGram.checkLocal c972M c972S 2) c972tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61682) c972trl c972trr (by decide +kernel) c972trl_closed c972trr_closed
theorem c972t_closed : every (GhostNGram.checkLocal c972M c972S 2) c972t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245965) c972tl c972tr (by decide +kernel) c972tl_closed c972tr_closed
noncomputable def c972 : VerifiedNonhalting4 := ⟨c972M,
  GhostNGram.check_neverHalts c972M c972S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c972t_closed)⟩
noncomputable def c973M : Machine 4 := unpackMachine4 16869501217
noncomputable def c973tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xff0c73c313f0c40c31000c330303c0c03c31
noncomputable def c973tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30334c30df0c3400f1cccc4f331fccc4030d
noncomputable def c973tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13105) c973tll c973tlr
noncomputable def c973trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfccc833323cccbc0320c33730cd300cbf032
noncomputable def c973trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc0fcf0c3fc30f3003fc3cbc03e0c0fbf003
noncomputable def c973tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61682) c973trl c973trr
noncomputable def c973t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245965) c973tl c973tr
noncomputable def c973S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 7 3 2 0x3f3f30fc300), c973t⟩
theorem c973tll_closed : every (GhostNGram.checkLocal c973M c973S 2) c973tll.values = true := by
  decide +kernel
theorem c973tlr_closed : every (GhostNGram.checkLocal c973M c973S 2) c973tlr.values = true := by
  decide +kernel
theorem c973tl_closed : every (GhostNGram.checkLocal c973M c973S 2) c973tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13105) c973tll c973tlr (by decide +kernel) c973tll_closed c973tlr_closed
theorem c973trl_closed : every (GhostNGram.checkLocal c973M c973S 2) c973trl.values = true := by
  decide +kernel
theorem c973trr_closed : every (GhostNGram.checkLocal c973M c973S 2) c973trr.values = true := by
  decide +kernel
theorem c973tr_closed : every (GhostNGram.checkLocal c973M c973S 2) c973tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61682) c973trl c973trr (by decide +kernel) c973trl_closed c973trr_closed
theorem c973t_closed : every (GhostNGram.checkLocal c973M c973S 2) c973t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245965) c973tl c973tr (by decide +kernel) c973tl_closed c973tr_closed
noncomputable def c973 : VerifiedNonhalting4 := ⟨c973M,
  GhostNGram.check_neverHalts c973M c973S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c973t_closed)⟩
noncomputable def c974M : Machine 4 := unpackMachine4 18149501217
noncomputable def c974tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xff0c73c313f0c40c31000c330303c0c03c31
noncomputable def c974tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30334c30df0c3400f1cccc4f331fccc4030d
noncomputable def c974tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13105) c974tll c974tlr
noncomputable def c974tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfc0fcf0c3fc30f3003f00f8303efc00cf0f23cccbf332f00c830cdcc334c0320cccbf0f2
noncomputable def c974t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245965) c974tl c974tr
noncomputable def c974S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 7 3 2 0x3f3f30fc300), c974t⟩
theorem c974tll_closed : every (GhostNGram.checkLocal c974M c974S 2) c974tll.values = true := by
  decide +kernel
theorem c974tlr_closed : every (GhostNGram.checkLocal c974M c974S 2) c974tlr.values = true := by
  decide +kernel
theorem c974tl_closed : every (GhostNGram.checkLocal c974M c974S 2) c974tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13105) c974tll c974tlr (by decide +kernel) c974tll_closed c974tlr_closed
theorem c974tr_closed : every (GhostNGram.checkLocal c974M c974S 2) c974tr.values = true := by
  decide +kernel
theorem c974t_closed : every (GhostNGram.checkLocal c974M c974S 2) c974t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245965) c974tl c974tr (by decide +kernel) c974tl_closed c974tr_closed
noncomputable def c974 : VerifiedNonhalting4 := ⟨c974M,
  GhostNGram.check_neverHalts c974M c974S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c974t_closed)⟩
noncomputable def c975M : Machine 4 := unpackMachine4 21989501217
noncomputable def c975tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x1cda8009835ab5c000e474ada80098352b5c000e4740000072515000a000e475cd7000391d00003928a0400000032810000a828a05ae380001800000000060005380001806bae00006000004150515
noncomputable def c975tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x736aa82a0d6adaaa0a835ab5ca82a0d4ad72a0a835735ca82a0d4adaaa0a835ab6a982a0d4adaa60a835736a982a0d5cd7260a835000a982a0d4ad7260a835ab5c982a0d4002aa0a835
noncomputable def c975tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2944871209013) c975tlll c975tllr
noncomputable def c975tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x15b0542ae5ae6c150ab9736a00660d6ad700198352b6a00660d6ada80198352b5c00660d5cdae60a835ab6b982a0d6ad7660a8352b5d982a0d5cd7660a8352b6b982a0d5cd70019835
noncomputable def c975tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x15a0cc1555ae683305556b9b0541555b568130555015b0541555b56c150555015a04c1555ae68072ab96d5a01caae5b568330ab9015a0cc2ae5ae68330ab9015a01caae5ae68130555
noncomputable def c975tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1878714026681) c975tlrl c975tlrr
noncomputable def c975tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 778086453) c975tll c975tlr
noncomputable def c975trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x735c0cc1aa800280726aa735d0541aa8002c1506aa2b5d0541aa8ad703306aa2b5c04c1aa8ad7000038e735c0002e9aad7000395d2b5c000e575cd7000395d000a0000e39cd701306aa
noncomputable def c975trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xab5d9829b08adae60a6c2ab6aa829b08adaaa0a6c2736aa829b09cd7660a6c2735ca829b09cdaa60a6c2ab6a9829b0aad7260a6c2ab5c0025b09cd7260a6c22b6a9829b0aad72a0a6c2
noncomputable def c975trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1981859010242) c975trll c975trlr
noncomputable def c975trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x6b9a04c1cadb56813072b6d5a000123eada80036ca735c0002f99ae68000ca72b6a000db29cda80196c2ab6a0065b0aad700196c2ab6b9829b09cd700196c22b6a0065b09cda80036ca
noncomputable def c975trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x6b9a000339db568000ce76b9a0065d0c056e60a7436b9b9829d0c056800374b015aa829d0c056a60a7436b9a9829d0db56833072b6d5b0541cadae6833072b6b9a0025d0dae6aa0a743
noncomputable def c975trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1848649254699) c975trrl c975trrr
noncomputable def c975tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1982905493186) c975trl c975trr
noncomputable def c975t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1878648882517) c975tl c975tr
noncomputable def c975S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x64039033082a004c33052a0a4c1400240018000), (unpackWindows 11 3 5 0x156d5cda95b5ab5ce6b8ad736ad6b9a02b40028000), c975t⟩
theorem c975tlll_closed : every (GhostNGram.checkLocal c975M c975S 2) c975tlll.values = true := by
  decide +kernel
theorem c975tllr_closed : every (GhostNGram.checkLocal c975M c975S 2) c975tllr.values = true := by
  decide +kernel
theorem c975tll_closed : every (GhostNGram.checkLocal c975M c975S 2) c975tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2944871209013) c975tlll c975tllr (by decide +kernel) c975tlll_closed c975tllr_closed
theorem c975tlrl_closed : every (GhostNGram.checkLocal c975M c975S 2) c975tlrl.values = true := by
  decide +kernel
theorem c975tlrr_closed : every (GhostNGram.checkLocal c975M c975S 2) c975tlrr.values = true := by
  decide +kernel
theorem c975tlr_closed : every (GhostNGram.checkLocal c975M c975S 2) c975tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1878714026681) c975tlrl c975tlrr (by decide +kernel) c975tlrl_closed c975tlrr_closed
theorem c975tl_closed : every (GhostNGram.checkLocal c975M c975S 2) c975tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 778086453) c975tll c975tlr (by decide +kernel) c975tll_closed c975tlr_closed
theorem c975trll_closed : every (GhostNGram.checkLocal c975M c975S 2) c975trll.values = true := by
  decide +kernel
theorem c975trlr_closed : every (GhostNGram.checkLocal c975M c975S 2) c975trlr.values = true := by
  decide +kernel
theorem c975trl_closed : every (GhostNGram.checkLocal c975M c975S 2) c975trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1981859010242) c975trll c975trlr (by decide +kernel) c975trll_closed c975trlr_closed
theorem c975trrl_closed : every (GhostNGram.checkLocal c975M c975S 2) c975trrl.values = true := by
  decide +kernel
theorem c975trrr_closed : every (GhostNGram.checkLocal c975M c975S 2) c975trrr.values = true := by
  decide +kernel
theorem c975trr_closed : every (GhostNGram.checkLocal c975M c975S 2) c975trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1848649254699) c975trrl c975trrr (by decide +kernel) c975trrl_closed c975trrr_closed
theorem c975tr_closed : every (GhostNGram.checkLocal c975M c975S 2) c975tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1982905493186) c975trl c975trr (by decide +kernel) c975trl_closed c975trr_closed
theorem c975t_closed : every (GhostNGram.checkLocal c975M c975S 2) c975t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1878648882517) c975tl c975tr (by decide +kernel) c975tl_closed c975tr_closed
noncomputable def c975 : VerifiedNonhalting4 := ⟨c975M,
  GhostNGram.check_neverHalts c975M c975S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c975t_closed)⟩
noncomputable def c976M : Machine 4 := unpackMachine4 1573501217
noncomputable def c976tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30dff0c400f1f03c40c31000c300303c0c0fc31
noncomputable def c976tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c00fcc0f8f0c3fc30ff3320c33730cd0ccc8303e
noncomputable def c976t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246541) c976tl c976tr
noncomputable def c976S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 6 3 2 0xfcfcc3f00), c976t⟩
theorem c976tl_closed : every (GhostNGram.checkLocal c976M c976S 2) c976tl.values = true := by
  decide +kernel
theorem c976tr_closed : every (GhostNGram.checkLocal c976M c976S 2) c976tr.values = true := by
  decide +kernel
theorem c976t_closed : every (GhostNGram.checkLocal c976M c976S 2) c976t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246541) c976tl c976tr (by decide +kernel) c976tl_closed c976tr_closed
noncomputable def c976 : VerifiedNonhalting4 := ⟨c976M,
  GhostNGram.check_neverHalts c976M c976S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c976t_closed)⟩
noncomputable def c977M : Machine 4 := unpackMachine4 2853501217
noncomputable def c977tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3030df0c3700f1ff0c400f100c370c31f30c70031000c0f030030c4fc31
noncomputable def c977tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f0c3f003cf003c000fc0033c30ff3320c0f83332cc3343032cccc80003
noncomputable def c977t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12493) c977tl c977tr
noncomputable def c977S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 7 3 2 0x3f3f30fcc00), c977t⟩
theorem c977tl_closed : every (GhostNGram.checkLocal c977M c977S 2) c977tl.values = true := by
  decide +kernel
theorem c977tr_closed : every (GhostNGram.checkLocal c977M c977S 2) c977tr.values = true := by
  decide +kernel
theorem c977t_closed : every (GhostNGram.checkLocal c977M c977S 2) c977t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12493) c977tl c977tr (by decide +kernel) c977tl_closed c977tr_closed
noncomputable def c977 : VerifiedNonhalting4 := ⟨c977M,
  GhostNGram.check_neverHalts c977M c977S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c977t_closed)⟩
noncomputable def c978M : Machine 4 := unpackMachine4 4133501217
noncomputable def c978tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xc30d00c37030d003c4fc31ff0c700f10f0c4cc31f30c40c31000c0f030c30c73c31
noncomputable def c978tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3c00f3c30ff0c33000c0003c000c3003fcccb33323cccb00320c33730cd0ccc8303e
noncomputable def c978t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246541) c978tl c978tr
noncomputable def c978S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c978t⟩
theorem c978tl_closed : every (GhostNGram.checkLocal c978M c978S 2) c978tl.values = true := by
  decide +kernel
theorem c978tr_closed : every (GhostNGram.checkLocal c978M c978S 2) c978tr.values = true := by
  decide +kernel
theorem c978t_closed : every (GhostNGram.checkLocal c978M c978S 2) c978t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246541) c978tl c978tr (by decide +kernel) c978tl_closed c978tr_closed
noncomputable def c978 : VerifiedNonhalting4 := ⟨c978M,
  GhostNGram.check_neverHalts c978M c978S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c978t_closed)⟩
noncomputable def c979M : Machine 4 := unpackMachine4 7973501217
noncomputable def c979t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf003c33320c0f8f0c3003c4030d000c0f030030c430cd
noncomputable def c979S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 3 3 2 0xf0c0), c979t⟩
theorem c979t_closed : every (GhostNGram.checkLocal c979M c979S 2) c979t.values = true := by
  decide +kernel
noncomputable def c979 : VerifiedNonhalting4 := ⟨c979M,
  GhostNGram.check_neverHalts c979M c979S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c979t_closed)⟩
noncomputable def c980M : Machine 4 := unpackMachine4 14373501217
noncomputable def c980tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x1b568003b25755a000ec94000007251500003928a040004150515000a000e475ce480001800000000ca06ad480001800000000060005380001806b9200006000002a0a281
noncomputable def c980tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x1aeada0a83573ab682a0d4adada0a83573aaa82a0d4002da0a835ab6b682a0d4adaaa0a835ab6aa82a0d5ce70003b25ab5c000ec95ae70003b25000aa82a0d5aeaaa0a835
noncomputable def c980tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 744908405541) c980tlll c980tllr
noncomputable def c980tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x1b56da0aab9755b682aae5ce72a0aab9ab5ca82aae5ae72a0aab9015b682aae5b56aa0aab9755aa82aae5cea8076835ab6a01da0d5aea8076835015aa82aae4ad72a0aab9
noncomputable def c980tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x15b0541555b56c150555ab5c01daae5ae70076ab9739c01daae5b568076ab9755a01daae5ce75a0aab9ab5d682aae5ae75a0aab9015a01daae4ad70076ab9
noncomputable def c980tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 745002805945) c980tlrl c980tlrr
noncomputable def c980tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 745848399925) c980tll c980tlr
noncomputable def c980trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x2800038e000b0541aa9ae70ed05552b5c3b41556ad70ed0555739c3b415540568ed05556d5a3b41555ae741505552b5d0541556ad74150555739d0541555d568ed0555
noncomputable def c980trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x1cea80036da6d5a000123eada80036da000a01c9aa8ada80036da6baa000db6aada8ed06aa6baa3b41aa9ceac1506aaab6b0541aa9aeac1506aa2b6a3b41aa9cea8ed06aa
noncomputable def c980trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 745916401322) c980trll c980trlr
noncomputable def c980trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x1d56aa0a7436b9ca829d0c056aa0a743ab5c3b41cadce70ed072b6d5aa829d0ead7415072b739d0541cadce7000048f2b5c000123dae7000048f2b5d0541cacad70ed072b
noncomputable def c980trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xab5c000dd6dce7000375b6b9c01d9d0dce70076743015a000dd2dce75a0a7436d5a01d9d0dd56da0a743015b6829d0db56da0a7436b9d6829d0dd568076743
noncomputable def c980trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1986198021955) c980trrl c980trrr
noncomputable def c980tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2016084493455) c980trl c980trr
noncomputable def c980t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2016152978773) c980tl c980tr
noncomputable def c980S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0xec01c87684150b414a8280018000), (unpackWindows 13 3 5 0x39d56bab56d4adab9ce6b9d56b8ad73aad6d5a02b40028000), c980t⟩
theorem c980tlll_closed : every (GhostNGram.checkLocal c980M c980S 2) c980tlll.values = true := by
  decide +kernel
theorem c980tllr_closed : every (GhostNGram.checkLocal c980M c980S 2) c980tllr.values = true := by
  decide +kernel
theorem c980tll_closed : every (GhostNGram.checkLocal c980M c980S 2) c980tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 744908405541) c980tlll c980tllr (by decide +kernel) c980tlll_closed c980tllr_closed
theorem c980tlrl_closed : every (GhostNGram.checkLocal c980M c980S 2) c980tlrl.values = true := by
  decide +kernel
theorem c980tlrr_closed : every (GhostNGram.checkLocal c980M c980S 2) c980tlrr.values = true := by
  decide +kernel
theorem c980tlr_closed : every (GhostNGram.checkLocal c980M c980S 2) c980tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 745002805945) c980tlrl c980tlrr (by decide +kernel) c980tlrl_closed c980tlrr_closed
theorem c980tl_closed : every (GhostNGram.checkLocal c980M c980S 2) c980tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 745848399925) c980tll c980tlr (by decide +kernel) c980tll_closed c980tlr_closed
theorem c980trll_closed : every (GhostNGram.checkLocal c980M c980S 2) c980trll.values = true := by
  decide +kernel
theorem c980trlr_closed : every (GhostNGram.checkLocal c980M c980S 2) c980trlr.values = true := by
  decide +kernel
theorem c980trl_closed : every (GhostNGram.checkLocal c980M c980S 2) c980trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 745916401322) c980trll c980trlr (by decide +kernel) c980trll_closed c980trlr_closed
theorem c980trrl_closed : every (GhostNGram.checkLocal c980M c980S 2) c980trrl.values = true := by
  decide +kernel
theorem c980trrr_closed : every (GhostNGram.checkLocal c980M c980S 2) c980trrr.values = true := by
  decide +kernel
theorem c980trr_closed : every (GhostNGram.checkLocal c980M c980S 2) c980trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1986198021955) c980trrl c980trrr (by decide +kernel) c980trrl_closed c980trrr_closed
theorem c980tr_closed : every (GhostNGram.checkLocal c980M c980S 2) c980tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2016084493455) c980trl c980trr (by decide +kernel) c980trl_closed c980trr_closed
theorem c980t_closed : every (GhostNGram.checkLocal c980M c980S 2) c980t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2016152978773) c980tl c980tr (by decide +kernel) c980tl_closed c980tr_closed
noncomputable def c980 : VerifiedNonhalting4 := ⟨c980M,
  GhostNGram.check_neverHalts c980M c980S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c980t_closed)⟩
noncomputable def c981M : Machine 4 := unpackMachine4 15653501217
noncomputable def c981tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3030df0c3700f1ff0c400f100c370c31f30c73031000c0f030030c4fc31
noncomputable def c981tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f0c3f00fff003c000fc0033c30ff3320c0f83332cc334f032cccc80003
noncomputable def c981t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12493) c981tl c981tr
noncomputable def c981S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 7 3 2 0x3f3f30fcc00), c981t⟩
theorem c981tl_closed : every (GhostNGram.checkLocal c981M c981S 2) c981tl.values = true := by
  decide +kernel
theorem c981tr_closed : every (GhostNGram.checkLocal c981M c981S 2) c981tr.values = true := by
  decide +kernel
theorem c981t_closed : every (GhostNGram.checkLocal c981M c981S 2) c981t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12493) c981tl c981tr (by decide +kernel) c981tl_closed c981tr_closed
noncomputable def c981 : VerifiedNonhalting4 := ⟨c981M,
  GhostNGram.check_neverHalts c981M c981S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c981t_closed)⟩
noncomputable def c982M : Machine 4 := unpackMachine4 16933501217
noncomputable def c982tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3c30d0c334030d003c700f1c0c37cc313f0c40c31000c0f030c30c7fc31
noncomputable def c982tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfc30fc03ff000cf0033c30c303e0000f3332cc0c83332fcccb0003
noncomputable def c982t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209101) c982tl c982tr
noncomputable def c982S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 7 3 2 0x3f3f30fcc00), c982t⟩
theorem c982tl_closed : every (GhostNGram.checkLocal c982M c982S 2) c982tl.values = true := by
  decide +kernel
theorem c982tr_closed : every (GhostNGram.checkLocal c982M c982S 2) c982tr.values = true := by
  decide +kernel
theorem c982t_closed : every (GhostNGram.checkLocal c982M c982S 2) c982t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209101) c982tl c982tr (by decide +kernel) c982tl_closed c982tr_closed
noncomputable def c982 : VerifiedNonhalting4 := ⟨c982M,
  GhostNGram.check_neverHalts c982M c982S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c982t_closed)⟩
noncomputable def c983M : Machine 4 := unpackMachine4 20773501217
noncomputable def c983tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30cd0cf3400f100c340f0d3cfc0fff0000c0f0303c3c00c31
noncomputable def c983tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf3fffc03ff03ffc3ff3c30cf3c30ccc83f320c0f8ffc3
noncomputable def c983t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16333) c983tl c983tr
noncomputable def c983S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcf0fc300), (unpackWindows 3 3 2 0xf0c0), c983t⟩
theorem c983tl_closed : every (GhostNGram.checkLocal c983M c983S 2) c983tl.values = true := by
  decide +kernel
theorem c983tr_closed : every (GhostNGram.checkLocal c983M c983S 2) c983tr.values = true := by
  decide +kernel
theorem c983t_closed : every (GhostNGram.checkLocal c983M c983S 2) c983t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16333) c983tl c983tr (by decide +kernel) c983tl_closed c983tr_closed
noncomputable def c983 : VerifiedNonhalting4 := ⟨c983M,
  GhostNGram.check_neverHalts c983M c983S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c983t_closed)⟩
noncomputable def c984M : Machine 4 := unpackMachine4 22053501217
noncomputable def c984tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x2aa0a8352b6aa82a0d40000072515000105414540004950515000a000e47400000032810000a828a05b5b8000180000000006000538000180756e00006000000e4a281
noncomputable def c984tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x1ce70009ab9015aa82aae5d568009ab9015a0026ae5b568009ab96b9c0026ae6ada8e4a8356baa392a0d40028e4a8356baaa82a0d5ceaaa0a8352b6a392a0d5cea8e4a835
noncomputable def c984tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2944915253301) c984tlll c984tllr
noncomputable def c984tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x1ce70e4aab9015b0541556ad70e4aab9755a392aae4ad70e4aab96b9c392aae5ce72a0aab9015a392aae6ad72a0aab9755aa82aae4ad72a0aab96b9ca82aae5b568e4aab9
noncomputable def c984tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x1ce74950555015a01c9556ad74950555755b2541554ad749505556b9d2541555ce74150555015b2541556ad74150555755b0541554ad741505556b9d0541555b56c950555
noncomputable def c984tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1878714025301) c984tlrl c984tlrr
noncomputable def c984tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1878689622713) c984tll c984tlr
noncomputable def c984trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x2ada8000ba673aa0002e98002800038e6baa000e575cea800395d2b6a0002e99ce700725552b6a000e576ad70072555755a01c9554ad700725556b9c01c9556ada800395d
noncomputable def c984trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x2ada80726aa6baa01c9aa800280726aa6bab2541aa9ceac9506aa2b6a01c9aa8002c9506aa2b6b2541aa9aeac1506aa2b6b0541aaaadac1506aa73ab0541aaaadac9506aa
noncomputable def c984trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 739575466) c984trll c984trlr
noncomputable def c984trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x1ce7007272b015aa829d0cad7007272bab5d2541cadce7495072bab5c01c9caead7415072b739d0541cadce7000048f2b5c000123ead7000048f2b5d0541cacad7495072b
noncomputable def c984trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x1ae7000374b739c000dd2db56800374b739c3929d0c056800374b755a000dd2db568e4a743755a3929d0dce72a0a743755aa829d0dae72a0a743015a3929d0dae70e4a743
noncomputable def c984trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1878689621827) c984trrl c984trrr
noncomputable def c984tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1987093931690) c984trl c984trr
noncomputable def c984t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1878646007125) c984tl c984tr
noncomputable def c984S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x1ca4a841501c94a8280018000), (unpackWindows 13 3 5 0x39d56bab56d4adab9ce6b9d56b8ad73aad6d5a02b40028000), c984t⟩
theorem c984tlll_closed : every (GhostNGram.checkLocal c984M c984S 2) c984tlll.values = true := by
  decide +kernel
theorem c984tllr_closed : every (GhostNGram.checkLocal c984M c984S 2) c984tllr.values = true := by
  decide +kernel
theorem c984tll_closed : every (GhostNGram.checkLocal c984M c984S 2) c984tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2944915253301) c984tlll c984tllr (by decide +kernel) c984tlll_closed c984tllr_closed
theorem c984tlrl_closed : every (GhostNGram.checkLocal c984M c984S 2) c984tlrl.values = true := by
  decide +kernel
theorem c984tlrr_closed : every (GhostNGram.checkLocal c984M c984S 2) c984tlrr.values = true := by
  decide +kernel
theorem c984tlr_closed : every (GhostNGram.checkLocal c984M c984S 2) c984tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1878714025301) c984tlrl c984tlrr (by decide +kernel) c984tlrl_closed c984tlrr_closed
theorem c984tl_closed : every (GhostNGram.checkLocal c984M c984S 2) c984tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1878689622713) c984tll c984tlr (by decide +kernel) c984tll_closed c984tlr_closed
theorem c984trll_closed : every (GhostNGram.checkLocal c984M c984S 2) c984trll.values = true := by
  decide +kernel
theorem c984trlr_closed : every (GhostNGram.checkLocal c984M c984S 2) c984trlr.values = true := by
  decide +kernel
theorem c984trl_closed : every (GhostNGram.checkLocal c984M c984S 2) c984trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 739575466) c984trll c984trlr (by decide +kernel) c984trll_closed c984trlr_closed
theorem c984trrl_closed : every (GhostNGram.checkLocal c984M c984S 2) c984trrl.values = true := by
  decide +kernel
theorem c984trrr_closed : every (GhostNGram.checkLocal c984M c984S 2) c984trrr.values = true := by
  decide +kernel
theorem c984trr_closed : every (GhostNGram.checkLocal c984M c984S 2) c984trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1878689621827) c984trrl c984trrr (by decide +kernel) c984trrl_closed c984trrr_closed
theorem c984tr_closed : every (GhostNGram.checkLocal c984M c984S 2) c984tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1987093931690) c984trl c984trr (by decide +kernel) c984trl_closed c984trr_closed
theorem c984t_closed : every (GhostNGram.checkLocal c984M c984S 2) c984t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1878646007125) c984tl c984tr (by decide +kernel) c984tl_closed c984tr_closed
noncomputable def c984 : VerifiedNonhalting4 := ⟨c984M,
  GhostNGram.check_neverHalts c984M c984S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c984t_closed)⟩
noncomputable def c985M : Machine 4 := unpackMachine4 421501237
noncomputable def c985tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf03300c3033ff00fc33f000330f0fcc00f00cc0030c0c3c30ccc3cf0
noncomputable def c985tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x33c40f1c3c4c3100c7031f0c73ccf3303cc033330c3c33f0cc333fcc
noncomputable def c985tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 780) c985tll c985tlr
noncomputable def c985trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff37ccd3f37f0dcc34f0d3337c0dc034c0dffc43f1cfc4ff1003430d
noncomputable def c985trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fc3fc0fcc3fffbcfe3ffbc03fcfbc3e3cfbf32f0c8f3230f8cfe
noncomputable def c985tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c985trl c985trr
noncomputable def c985t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c985tl c985tr
noncomputable def c985S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c985t⟩
theorem c985tll_closed : every (GhostNGram.checkLocal c985M c985S 1) c985tll.values = true := by
  decide +kernel
theorem c985tlr_closed : every (GhostNGram.checkLocal c985M c985S 1) c985tlr.values = true := by
  decide +kernel
theorem c985tl_closed : every (GhostNGram.checkLocal c985M c985S 1) c985tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 780) c985tll c985tlr (by decide +kernel) c985tll_closed c985tlr_closed
theorem c985trl_closed : every (GhostNGram.checkLocal c985M c985S 1) c985trl.values = true := by
  decide +kernel
theorem c985trr_closed : every (GhostNGram.checkLocal c985M c985S 1) c985trr.values = true := by
  decide +kernel
theorem c985tr_closed : every (GhostNGram.checkLocal c985M c985S 1) c985tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c985trl c985trr (by decide +kernel) c985trl_closed c985trr_closed
theorem c985t_closed : every (GhostNGram.checkLocal c985M c985S 1) c985t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c985tl c985tr (by decide +kernel) c985tl_closed c985tr_closed
noncomputable def c985 : VerifiedNonhalting4 := ⟨c985M,
  GhostNGram.check_neverHalts c985M c985S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c985t_closed)⟩
noncomputable def c986M : Machine 4 := unpackMachine4 421501257
noncomputable def c986tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf1303c4fc310f0c73c31ff0c4f30cfcc30330c000c0f030ccc300c31
noncomputable def c986tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c30ff0c3fccc8303ecc0fb30cd0cccbc30d00c34c30d0c334f332
noncomputable def c986t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246001) c986tl c986tr
noncomputable def c986S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 7 3 2 0x3f3f30fc300), c986t⟩
theorem c986tl_closed : every (GhostNGram.checkLocal c986M c986S 2) c986tl.values = true := by
  decide +kernel
theorem c986tr_closed : every (GhostNGram.checkLocal c986M c986S 2) c986tr.values = true := by
  decide +kernel
theorem c986t_closed : every (GhostNGram.checkLocal c986M c986S 2) c986t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246001) c986tl c986tr (by decide +kernel) c986tl_closed c986tr_closed
noncomputable def c986 : VerifiedNonhalting4 := ⟨c986M,
  GhostNGram.check_neverHalts c986M c986S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c986t_closed)⟩
noncomputable def c987M : Machine 4 := unpackMachine4 421501337
noncomputable def c987tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c4c0c3c30031f3c3ff000c3c30fcc000c
noncomputable def c987tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff0fc03fc0fcc33cc8c3e3334fcd30c8f3e
noncomputable def c987t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 781) c987tl c987tr
noncomputable def c987S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c987t⟩
theorem c987tl_closed : every (GhostNGram.checkLocal c987M c987S 1) c987tl.values = true := by
  decide +kernel
theorem c987tr_closed : every (GhostNGram.checkLocal c987M c987S 1) c987tr.values = true := by
  decide +kernel
theorem c987t_closed : every (GhostNGram.checkLocal c987M c987S 1) c987t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 781) c987tl c987tr (by decide +kernel) c987tl_closed c987tr_closed
noncomputable def c987 : VerifiedNonhalting4 := ⟨c987M,
  GhostNGram.check_neverHalts c987M c987S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c987t_closed)⟩
noncomputable def c988M : Machine 4 := unpackMachine4 421501357
noncomputable def c988tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x34f0c00c40f1f3c3ff000c3c30fcc0c0c
noncomputable def c988tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff0fc03fc0fcc33cc8c3e3334fcd30c8f3e
noncomputable def c988t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 781) c988tl c988tr
noncomputable def c988S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c988t⟩
theorem c988tl_closed : every (GhostNGram.checkLocal c988M c988S 1) c988tl.values = true := by
  decide +kernel
theorem c988tr_closed : every (GhostNGram.checkLocal c988M c988S 1) c988tr.values = true := by
  decide +kernel
theorem c988t_closed : every (GhostNGram.checkLocal c988M c988S 1) c988t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 781) c988tl c988tr (by decide +kernel) c988tl_closed c988tr_closed
noncomputable def c988 : VerifiedNonhalting4 := ⟨c988M,
  GhostNGram.check_neverHalts c988M c988S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c988t_closed)⟩
noncomputable def c989M : Machine 4 := unpackMachine4 421501437
noncomputable def c989tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc34f3c00c40f1f3c3ff000c3c30fcc0c3c
noncomputable def c989tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fc3f00ff03f30cc3e3f34c323cc8f3e
noncomputable def c989t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c989tl c989tr
noncomputable def c989S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c989t⟩
theorem c989tl_closed : every (GhostNGram.checkLocal c989M c989S 1) c989tl.values = true := by
  decide +kernel
theorem c989tr_closed : every (GhostNGram.checkLocal c989M c989S 1) c989tr.values = true := by
  decide +kernel
theorem c989t_closed : every (GhostNGram.checkLocal c989M c989S 1) c989t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c989tl c989tr (by decide +kernel) c989tl_closed c989tr_closed
noncomputable def c989 : VerifiedNonhalting4 := ⟨c989M,
  GhostNGram.check_neverHalts c989M c989S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c989t_closed)⟩
noncomputable def c990M : Machine 4 := unpackMachine4 421501457
noncomputable def c990tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xca04000290a2812c6b253a2d2b1aa14e8b4000b253a2d2b1ac94e8b4000a853a2d0b1a806e8b4ac6a01ba2d23538000180000000006000538000180000a01ba2d0b1aa14e8b4
noncomputable def c990tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x23588e4aab9000aa429116358a90aab98d62000eae4058a90aab90162392aae4b1a800391dac6a000e4740000072515000085214540004948515000a000e4740588003ab9
noncomputable def c990tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 14983809) c990tll c990tlr
noncomputable def c990trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xac6a0000e38002a1486aa000a0000e3805880725558d6201c9554b1a800038e01632521554058a1485558d628521554b1a8e4a445ac6aa4291140028e4a445ac6a3929116358c948555
noncomputable def c990trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x56800374b8d5a000dd2c0568e4a723015aa429c8e356a90a7238d5a3929c8c00280726aa2c6a01c9aa8b1ac9486aaac6a8521aa8002c9486aaac6b2521aaab1a80726aa
noncomputable def c990tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 763062683306) c990trl c990trr
noncomputable def c990t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 763070817349) c990tl c990tr
noncomputable def c990S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x1c8725290a929085200018000), (unpackWindows 6 3 5 0x2b1a96358d6202c40028000), c990t⟩
theorem c990tll_closed : every (GhostNGram.checkLocal c990M c990S 2) c990tll.values = true := by
  decide +kernel
theorem c990tlr_closed : every (GhostNGram.checkLocal c990M c990S 2) c990tlr.values = true := by
  decide +kernel
theorem c990tl_closed : every (GhostNGram.checkLocal c990M c990S 2) c990tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 14983809) c990tll c990tlr (by decide +kernel) c990tll_closed c990tlr_closed
theorem c990trl_closed : every (GhostNGram.checkLocal c990M c990S 2) c990trl.values = true := by
  decide +kernel
theorem c990trr_closed : every (GhostNGram.checkLocal c990M c990S 2) c990trr.values = true := by
  decide +kernel
theorem c990tr_closed : every (GhostNGram.checkLocal c990M c990S 2) c990tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 763062683306) c990trl c990trr (by decide +kernel) c990trl_closed c990trr_closed
theorem c990t_closed : every (GhostNGram.checkLocal c990M c990S 2) c990t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 763070817349) c990tl c990tr (by decide +kernel) c990tl_closed c990tr_closed
noncomputable def c990 : VerifiedNonhalting4 := ⟨c990M,
  GhostNGram.check_neverHalts c990M c990S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c990t_closed)⟩
noncomputable def c991M : Machine 4 := unpackMachine4 421501497
noncomputable def c991tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc34f3c00c40f1f3c3ff000c3c30fcc0c3c
noncomputable def c991tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fc3f00ff03f30cc3e3f34c323cc8f3e
noncomputable def c991t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c991tl c991tr
noncomputable def c991S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c991t⟩
theorem c991tl_closed : every (GhostNGram.checkLocal c991M c991S 1) c991tl.values = true := by
  decide +kernel
theorem c991tr_closed : every (GhostNGram.checkLocal c991M c991S 1) c991tr.values = true := by
  decide +kernel
theorem c991t_closed : every (GhostNGram.checkLocal c991M c991S 1) c991t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c991tl c991tr (by decide +kernel) c991tl_closed c991tr_closed
noncomputable def c991 : VerifiedNonhalting4 := ⟨c991M,
  GhostNGram.check_neverHalts c991M c991S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c991t_closed)⟩
noncomputable def c992M : Machine 4 := unpackMachine4 421501537
noncomputable def c992tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfff03fc3ff0cfcfcf00fcf3f3c3cffc0c3cf3c0030f0c3f300fc0f3c
noncomputable def c992tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fc3fc0fcc33ff8f3e33fbc033cc8fcd30c830d03c43f13334c3e
noncomputable def c992t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 49) c992tl c992tr
noncomputable def c992S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c992t⟩
theorem c992tl_closed : every (GhostNGram.checkLocal c992M c992S 1) c992tl.values = true := by
  decide +kernel
theorem c992tr_closed : every (GhostNGram.checkLocal c992M c992S 1) c992tr.values = true := by
  decide +kernel
theorem c992t_closed : every (GhostNGram.checkLocal c992M c992S 1) c992t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 49) c992tl c992tr (by decide +kernel) c992tl_closed c992tr_closed
noncomputable def c992 : VerifiedNonhalting4 := ⟨c992M,
  GhostNGram.check_neverHalts c992M c992S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c992t_closed)⟩
noncomputable def c993M : Machine 4 := unpackMachine4 421501577
noncomputable def c993tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc34f3c00c40f1f3c3ff000c3c30fcc0c3c
noncomputable def c993tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff0fc03fc0fcc330f8f3e3f34c323cc80fe
noncomputable def c993t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c993tl c993tr
noncomputable def c993S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c993t⟩
theorem c993tl_closed : every (GhostNGram.checkLocal c993M c993S 1) c993tl.values = true := by
  decide +kernel
theorem c993tr_closed : every (GhostNGram.checkLocal c993M c993S 1) c993tr.values = true := by
  decide +kernel
theorem c993t_closed : every (GhostNGram.checkLocal c993M c993S 1) c993t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c993tl c993tr (by decide +kernel) c993tl_closed c993tr_closed
noncomputable def c993 : VerifiedNonhalting4 := ⟨c993M,
  GhostNGram.check_neverHalts c993M c993S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c993t_closed)⟩
noncomputable def c994M : Machine 4 := unpackMachine4 485501217
noncomputable def c994tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc340f10034c0df3c3ff000c3c30fcc0031
noncomputable def c994tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff0fc03fc0fcc33cc8c3e3334fcd30c8f3e
noncomputable def c994t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3853) c994tl c994tr
noncomputable def c994S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c994t⟩
theorem c994tl_closed : every (GhostNGram.checkLocal c994M c994S 1) c994tl.values = true := by
  decide +kernel
theorem c994tr_closed : every (GhostNGram.checkLocal c994M c994S 1) c994tr.values = true := by
  decide +kernel
theorem c994t_closed : every (GhostNGram.checkLocal c994M c994S 1) c994t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3853) c994tl c994tr (by decide +kernel) c994tl_closed c994tr_closed
noncomputable def c994 : VerifiedNonhalting4 := ⟨c994M,
  GhostNGram.check_neverHalts c994M c994S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c994t_closed)⟩
noncomputable def c995M : Machine 4 := unpackMachine4 549501217
noncomputable def c995tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccd00c40f10c37cf000c3c30fcc3ff0
noncomputable def c995tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff0ff03f30cf3e30c8f3230fbc03
noncomputable def c995t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c995tl c995tr
noncomputable def c995S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c995t⟩
theorem c995tl_closed : every (GhostNGram.checkLocal c995M c995S 1) c995tl.values = true := by
  decide +kernel
theorem c995tr_closed : every (GhostNGram.checkLocal c995M c995S 1) c995tr.values = true := by
  decide +kernel
theorem c995t_closed : every (GhostNGram.checkLocal c995M c995S 1) c995t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c995tl c995tr (by decide +kernel) c995tl_closed c995tr_closed
noncomputable def c995 : VerifiedNonhalting4 := ⟨c995M,
  GhostNGram.check_neverHalts c995M c995S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c995t_closed)⟩
noncomputable def c996M : Machine 4 := unpackMachine4 3173501217
noncomputable def c996tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc30df0c37c0f1003c4c0f100c373c313f0c40c31000c0f0300f0c7fc31
noncomputable def c996tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3cc3ff30ffc30c330fccc3c303ecc0f8f332cc3343332fccc8f0c3
noncomputable def c996t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12493) c996tl c996tr
noncomputable def c996S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 7 3 2 0x3f3f30fc300), c996t⟩
theorem c996tl_closed : every (GhostNGram.checkLocal c996M c996S 2) c996tl.values = true := by
  decide +kernel
theorem c996tr_closed : every (GhostNGram.checkLocal c996M c996S 2) c996tr.values = true := by
  decide +kernel
theorem c996t_closed : every (GhostNGram.checkLocal c996M c996S 2) c996t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12493) c996tl c996tr (by decide +kernel) c996tl_closed c996tr_closed
noncomputable def c996 : VerifiedNonhalting4 := ⟨c996M,
  GhostNGram.check_neverHalts c996M c996S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c996t_closed)⟩
noncomputable def c997M : Machine 4 := unpackMachine4 4453501217
noncomputable def c997tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xff0c43c31cf0c4fc31c30c4cc31000c0f030030c7cc31
noncomputable def c997tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x300320c33730cd000c8c30dc03c4030dc0c37c30d
noncomputable def c997tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c997tll c997tlr
noncomputable def c997trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c30c303e0c00f3003fccc8c0f20cccb33323cccbc0f2
noncomputable def c997trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f30f0cc3f330f3cc3fc00f0003f000f3003f300f
noncomputable def c997tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258243) c997trl c997trr
noncomputable def c997t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49202) c997tl c997tr
noncomputable def c997S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c997t⟩
theorem c997tll_closed : every (GhostNGram.checkLocal c997M c997S 2) c997tll.values = true := by
  decide +kernel
theorem c997tlr_closed : every (GhostNGram.checkLocal c997M c997S 2) c997tlr.values = true := by
  decide +kernel
theorem c997tl_closed : every (GhostNGram.checkLocal c997M c997S 2) c997tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c997tll c997tlr (by decide +kernel) c997tll_closed c997tlr_closed
theorem c997trl_closed : every (GhostNGram.checkLocal c997M c997S 2) c997trl.values = true := by
  decide +kernel
theorem c997trr_closed : every (GhostNGram.checkLocal c997M c997S 2) c997trr.values = true := by
  decide +kernel
theorem c997tr_closed : every (GhostNGram.checkLocal c997M c997S 2) c997tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258243) c997trl c997trr (by decide +kernel) c997trl_closed c997trr_closed
theorem c997t_closed : every (GhostNGram.checkLocal c997M c997S 2) c997t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49202) c997tl c997tr (by decide +kernel) c997tl_closed c997tr_closed
noncomputable def c997 : VerifiedNonhalting4 := ⟨c997M,
  GhostNGram.check_neverHalts c997M c997S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c997t_closed)⟩
noncomputable def c998M : Machine 4 := unpackMachine4 14693501217
noncomputable def c998tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f340f10c34ccdf3c3ff000c3c30fcc0031
noncomputable def c998tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3ff30ffc330ffc033cc8c3e3cfbf03
noncomputable def c998t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c998tl c998tr
noncomputable def c998S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c998t⟩
theorem c998tl_closed : every (GhostNGram.checkLocal c998M c998S 1) c998tl.values = true := by
  decide +kernel
theorem c998tr_closed : every (GhostNGram.checkLocal c998M c998S 1) c998tr.values = true := by
  decide +kernel
theorem c998t_closed : every (GhostNGram.checkLocal c998M c998S 1) c998t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c998tl c998tr (by decide +kernel) c998tl_closed c998tr_closed
noncomputable def c998 : VerifiedNonhalting4 := ⟨c998M,
  GhostNGram.check_neverHalts c998M c998S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c998t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part175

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

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part175
noncomputable def c1056M : Machine 4 := unpackMachine4 741821397
noncomputable def c1056tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x310cc7ff003303cc33c3cf000c3c30fcc0ff0
noncomputable def c1056tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3e0ccccf23fc8c3e3f34c320c34ccd0f34f32
noncomputable def c1056t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c1056tl c1056tr
noncomputable def c1056S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1056t⟩
theorem c1056tl_closed : every (GhostNGram.checkLocal c1056M c1056S 1) c1056tl.values = true := by
  decide +kernel
theorem c1056tr_closed : every (GhostNGram.checkLocal c1056M c1056S 1) c1056tr.values = true := by
  decide +kernel
theorem c1056t_closed : every (GhostNGram.checkLocal c1056M c1056S 1) c1056t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c1056tl c1056tr (by decide +kernel) c1056tl_closed c1056tr_closed
noncomputable def c1056 : VerifiedNonhalting4 := ⟨c1056M,
  GhostNGram.check_neverHalts c1056M c1056S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1056t_closed)⟩
noncomputable def c1057M : Machine 4 := unpackMachine4 805821397
noncomputable def c1057tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc3c3f3303fcc3ff303f0c3fc30000c0f030fc0c0f330
noncomputable def c1057tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3cf1030c400f10c3c40cccfcfc3fff0003300031
noncomputable def c1057tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261360) c1057tll c1057tlr
noncomputable def c1057trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc0c8fccd3cf34ffcd0c334f0cd00c34330d0fc343ccd
noncomputable def c1057trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3333f0f8f33e3fcf8f03e0ccc83f320c0f83c3e
noncomputable def c1057tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15410) c1057trl c1057trr
noncomputable def c1057t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3085) c1057tl c1057tr
noncomputable def c1057S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c1057t⟩
theorem c1057tll_closed : every (GhostNGram.checkLocal c1057M c1057S 2) c1057tll.values = true := by
  decide +kernel
theorem c1057tlr_closed : every (GhostNGram.checkLocal c1057M c1057S 2) c1057tlr.values = true := by
  decide +kernel
theorem c1057tl_closed : every (GhostNGram.checkLocal c1057M c1057S 2) c1057tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261360) c1057tll c1057tlr (by decide +kernel) c1057tll_closed c1057tlr_closed
theorem c1057trl_closed : every (GhostNGram.checkLocal c1057M c1057S 2) c1057trl.values = true := by
  decide +kernel
theorem c1057trr_closed : every (GhostNGram.checkLocal c1057M c1057S 2) c1057trr.values = true := by
  decide +kernel
theorem c1057tr_closed : every (GhostNGram.checkLocal c1057M c1057S 2) c1057tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15410) c1057trl c1057trr (by decide +kernel) c1057trl_closed c1057trr_closed
theorem c1057t_closed : every (GhostNGram.checkLocal c1057M c1057S 2) c1057t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3085) c1057tl c1057tr (by decide +kernel) c1057tl_closed c1057tr_closed
noncomputable def c1057 : VerifiedNonhalting4 := ⟨c1057M,
  GhostNGram.check_neverHalts c1057M c1057S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1057t_closed)⟩
noncomputable def c1058M : Machine 4 := unpackMachine4 869821397
noncomputable def c1058tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf103303cc00c7cf000c3c30fcc3ff0
noncomputable def c1058tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3333fc8c3e3cf8f323334fcd30c8cf2
noncomputable def c1058t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 781) c1058tl c1058tr
noncomputable def c1058S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1058t⟩
theorem c1058tl_closed : every (GhostNGram.checkLocal c1058M c1058S 1) c1058tl.values = true := by
  decide +kernel
theorem c1058tr_closed : every (GhostNGram.checkLocal c1058M c1058S 1) c1058tr.values = true := by
  decide +kernel
theorem c1058t_closed : every (GhostNGram.checkLocal c1058M c1058S 1) c1058t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 781) c1058tl c1058tr (by decide +kernel) c1058tl_closed c1058tr_closed
noncomputable def c1058 : VerifiedNonhalting4 := ⟨c1058M,
  GhostNGram.check_neverHalts c1058M c1058S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1058t_closed)⟩
noncomputable def c1059M : Machine 4 := unpackMachine4 1125821397
noncomputable def c1059t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcccc3e3cf8c323334fcd3cc80f10330031f3c0030f0c3f30ffc030d
noncomputable def c1059S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1059t⟩
theorem c1059t_closed : every (GhostNGram.checkLocal c1059M c1059S 1) c1059t.values = true := by
  decide +kernel
noncomputable def c1059 : VerifiedNonhalting4 := ⟨c1059M,
  GhostNGram.check_neverHalts c1059M c1059S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1059t_closed)⟩
noncomputable def c1060M : Machine 4 := unpackMachine4 1253821397
noncomputable def c1060tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30d033003103c7cf000c3c30fcc3ff0
noncomputable def c1060tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcc33303ccc3e3f34c323cc8f3e
noncomputable def c1060t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c1060tl c1060tr
noncomputable def c1060S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1060t⟩
theorem c1060tl_closed : every (GhostNGram.checkLocal c1060M c1060S 1) c1060tl.values = true := by
  decide +kernel
theorem c1060tr_closed : every (GhostNGram.checkLocal c1060M c1060S 1) c1060tr.values = true := by
  decide +kernel
theorem c1060t_closed : every (GhostNGram.checkLocal c1060M c1060S 1) c1060t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c1060tl c1060tr (by decide +kernel) c1060tl_closed c1060tr_closed
noncomputable def c1060 : VerifiedNonhalting4 := ⟨c1060M,
  GhostNGram.check_neverHalts c1060M c1060S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1060t_closed)⟩
noncomputable def c1061M : Machine 4 := unpackMachine4 2597821497
noncomputable def c1061tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3c4c0f13f0c43c31cf0c7fc31ff3f33cfc3f3f00cfc000c0f0300f3f00c31
noncomputable def c1061tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf30ffcc3f303efccc8303e0cc3f30cd0cccbc30d00c34c30d0c334f332
noncomputable def c1061t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246001) c1061tl c1061tr
noncomputable def c1061S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 7 3 2 0x3f3f30fc300), c1061t⟩
theorem c1061tl_closed : every (GhostNGram.checkLocal c1061M c1061S 2) c1061tl.values = true := by
  decide +kernel
theorem c1061tr_closed : every (GhostNGram.checkLocal c1061M c1061S 2) c1061tr.values = true := by
  decide +kernel
theorem c1061t_closed : every (GhostNGram.checkLocal c1061M c1061S 2) c1061t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246001) c1061tl c1061tr (by decide +kernel) c1061tl_closed c1061tr_closed
noncomputable def c1061 : VerifiedNonhalting4 := ⟨c1061M,
  GhostNGram.check_neverHalts c1061M c1061S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1061t_closed)⟩
noncomputable def c1062M : Machine 4 := unpackMachine4 14117821497
noncomputable def c1062tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c40fc00c7cf000c3c30fcc3ff0
noncomputable def c1062tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cfcf3e30fcf323334fcd30c8c3e
noncomputable def c1062t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 781) c1062tl c1062tr
noncomputable def c1062S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1062t⟩
theorem c1062tl_closed : every (GhostNGram.checkLocal c1062M c1062S 1) c1062tl.values = true := by
  decide +kernel
theorem c1062tr_closed : every (GhostNGram.checkLocal c1062M c1062S 1) c1062tr.values = true := by
  decide +kernel
theorem c1062t_closed : every (GhostNGram.checkLocal c1062M c1062S 1) c1062t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 781) c1062tl c1062tr (by decide +kernel) c1062tl_closed c1062tr_closed
noncomputable def c1062 : VerifiedNonhalting4 := ⟨c1062M,
  GhostNGram.check_neverHalts c1062M c1062S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1062t_closed)⟩
noncomputable def c1063M : Machine 4 := unpackMachine4 15397821497
noncomputable def c1063tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x26b9b2d15bc0000000ca066b9a2d15bc9ae63a456f00b9a2d15bc02e6cb456f000022d15940000cb456526f3800018000000000600053800018000003a456500b98e915bc
noncomputable def c1063tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0xb9807463d9ae601d18f40b9d19642d9ae764590b4000519642d9ae746590b57378003a1d000164590b400000746150000cb20a040000e8c281000a000e8740b9d91642d
noncomputable def c1063tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 36471425) c1063tll c1063tlr
noncomputable def c1063trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0xb98e8c7d99ae63a31f640b9b2c87d902e68b21f666b9a2c87d99ae6cb21f657358e8cb4d02e6000df45735b2c8b4d5cd68b22d34005b2c8b4d00163a32d366b980037d1
noncomputable def c1063trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x5d1969c75cd7465a71c005d9169c7001601d271d73580749c75cd7645a71d737d1968a2000a01d22c9737d9168a25cde0000e38002d9168a2000b465a28973780748b2
noncomputable def c1063tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 671089550) c1063trl c1063trr
noncomputable def c1063t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1512868685) c1063tl c1063tr
noncomputable def c1063S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0xa32d645803a0e8c65908b200018000), (unpackWindows 7 3 5 0x135cc0b9ae6f5cd6002c0028000), c1063t⟩
theorem c1063tll_closed : every (GhostNGram.checkLocal c1063M c1063S 2) c1063tll.values = true := by
  decide +kernel
theorem c1063tlr_closed : every (GhostNGram.checkLocal c1063M c1063S 2) c1063tlr.values = true := by
  decide +kernel
theorem c1063tl_closed : every (GhostNGram.checkLocal c1063M c1063S 2) c1063tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 36471425) c1063tll c1063tlr (by decide +kernel) c1063tll_closed c1063tlr_closed
theorem c1063trl_closed : every (GhostNGram.checkLocal c1063M c1063S 2) c1063trl.values = true := by
  decide +kernel
theorem c1063trr_closed : every (GhostNGram.checkLocal c1063M c1063S 2) c1063trr.values = true := by
  decide +kernel
theorem c1063tr_closed : every (GhostNGram.checkLocal c1063M c1063S 2) c1063tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 671089550) c1063trl c1063trr (by decide +kernel) c1063trl_closed c1063trr_closed
theorem c1063t_closed : every (GhostNGram.checkLocal c1063M c1063S 2) c1063t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1512868685) c1063tl c1063tr (by decide +kernel) c1063tl_closed c1063tr_closed
noncomputable def c1063 : VerifiedNonhalting4 := ⟨c1063M,
  GhostNGram.check_neverHalts c1063M c1063S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1063t_closed)⟩
noncomputable def c1064M : Machine 4 := unpackMachine4 16677821497
noncomputable def c1064tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x2ea843eb1175aa10fac45d6a01beb12b5a806fac40016843eb10000590f5940000393d652b1380001800000000060005380001800000843d650005806fac4
noncomputable def c1064tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x175acacfac4ad6b2b3eb12b5a8e4fac400172b3eb100bacacfac4ad6b643eb100ba8e4fac40017643eb100bad90fac45d6b643eb1175a8e4fac4
noncomputable def c1064tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2979265575620) c1064tlll c1064tllr
noncomputable def c1064tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x4ac842d02ea01cad16b58800391d000084210b4000590842d000001c9854002800391d00008420a04000590828100003930a05758800391d
noncomputable def c1064tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x5cac845502eb2b211540bad9084555d6b6421156b5ad9084555d6a8421156b5aa108455ad6a01cad14005a10845502ea8421154005d908455
noncomputable def c1064tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1604841843525) c1064tlrl c1064tlrr
noncomputable def c1064tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 12929) c1064tll c1064tlr
noncomputable def c1064trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x5d628421e8ab58a1087a2ad620000e38002a1087a202e28421e8ab5a8e56455000a0000e380ba8e56455ad6b2b211540058e564555d6a3959155758800038e
noncomputable def c1064trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2b588e567a2000a01c9ecab58cac87a202e23959e897588e567a2000b2b21e880b8cac87a202e36421e89758d9087a2ad636421e89758cac87a2
noncomputable def c1064trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 764446626) c1064trll c1064trlr
noncomputable def c1064trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x5d9088bf02eb64222fc0baa1088bf5d6a84222feb5aa1088bf02ea000e2feb5a80038bfad62000df2975880727daad6201c9f68005a1088bf
noncomputable def c1064trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x175a8e568bfad6a395a2fd75a80728bfad6a01ca2fc0ba8e568bf5d6b2b222feb5acac88bfad6b64222fc005cac88bf02eb2b222fc00580728bf
noncomputable def c1064trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1604934731967) c1064trrl c1064trrr
noncomputable def c1064tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 49526355914) c1064trl c1064trr
noncomputable def c1064t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1604919788629) c1064tl c1064tr
noncomputable def c1064S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x39580394ac8b21084200018000), (unpackWindows 8 3 5 0xad6abad40bad6b15d62002c0028000), c1064t⟩
theorem c1064tlll_closed : every (GhostNGram.checkLocal c1064M c1064S 2) c1064tlll.values = true := by
  decide +kernel
theorem c1064tllr_closed : every (GhostNGram.checkLocal c1064M c1064S 2) c1064tllr.values = true := by
  decide +kernel
theorem c1064tll_closed : every (GhostNGram.checkLocal c1064M c1064S 2) c1064tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2979265575620) c1064tlll c1064tllr (by decide +kernel) c1064tlll_closed c1064tllr_closed
theorem c1064tlrl_closed : every (GhostNGram.checkLocal c1064M c1064S 2) c1064tlrl.values = true := by
  decide +kernel
theorem c1064tlrr_closed : every (GhostNGram.checkLocal c1064M c1064S 2) c1064tlrr.values = true := by
  decide +kernel
theorem c1064tlr_closed : every (GhostNGram.checkLocal c1064M c1064S 2) c1064tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1604841843525) c1064tlrl c1064tlrr (by decide +kernel) c1064tlrl_closed c1064tlrr_closed
theorem c1064tl_closed : every (GhostNGram.checkLocal c1064M c1064S 2) c1064tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 12929) c1064tll c1064tlr (by decide +kernel) c1064tll_closed c1064tlr_closed
theorem c1064trll_closed : every (GhostNGram.checkLocal c1064M c1064S 2) c1064trll.values = true := by
  decide +kernel
theorem c1064trlr_closed : every (GhostNGram.checkLocal c1064M c1064S 2) c1064trlr.values = true := by
  decide +kernel
theorem c1064trl_closed : every (GhostNGram.checkLocal c1064M c1064S 2) c1064trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 764446626) c1064trll c1064trlr (by decide +kernel) c1064trll_closed c1064trlr_closed
theorem c1064trrl_closed : every (GhostNGram.checkLocal c1064M c1064S 2) c1064trrl.values = true := by
  decide +kernel
theorem c1064trrr_closed : every (GhostNGram.checkLocal c1064M c1064S 2) c1064trrr.values = true := by
  decide +kernel
theorem c1064trr_closed : every (GhostNGram.checkLocal c1064M c1064S 2) c1064trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1604934731967) c1064trrl c1064trrr (by decide +kernel) c1064trrl_closed c1064trrr_closed
theorem c1064tr_closed : every (GhostNGram.checkLocal c1064M c1064S 2) c1064tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 49526355914) c1064trl c1064trr (by decide +kernel) c1064trl_closed c1064trr_closed
theorem c1064t_closed : every (GhostNGram.checkLocal c1064M c1064S 2) c1064t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1604919788629) c1064tl c1064tr (by decide +kernel) c1064tl_closed c1064tr_closed
noncomputable def c1064 : VerifiedNonhalting4 := ⟨c1064M,
  GhostNGram.check_neverHalts c1064M c1064S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1064t_closed)⟩
noncomputable def c1065M : Machine 4 := unpackMachine4 101821597
noncomputable def c1065tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc40fc0ff3cf000c3c30fcc3ff0
noncomputable def c1065tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cc3e3cf8c320c34ccd3f34f32
noncomputable def c1065t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c1065tl c1065tr
noncomputable def c1065S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1065t⟩
theorem c1065tl_closed : every (GhostNGram.checkLocal c1065M c1065S 1) c1065tl.values = true := by
  decide +kernel
theorem c1065tr_closed : every (GhostNGram.checkLocal c1065M c1065S 1) c1065tr.values = true := by
  decide +kernel
theorem c1065t_closed : every (GhostNGram.checkLocal c1065M c1065S 1) c1065t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c1065tl c1065tr (by decide +kernel) c1065tl_closed c1065tr_closed
noncomputable def c1065 : VerifiedNonhalting4 := ⟨c1065M,
  GhostNGram.check_neverHalts c1065M c1065S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1065t_closed)⟩
noncomputable def c1066M : Machine 4 := unpackMachine4 165821597
noncomputable def c1066tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf10c343fc00c4331f3c3ff000c3c30fcc00fc
noncomputable def c1066tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0cff230f8f3e30c8f3233343cd3f34cf2
noncomputable def c1066t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c1066tl c1066tr
noncomputable def c1066S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1066t⟩
theorem c1066tl_closed : every (GhostNGram.checkLocal c1066M c1066S 1) c1066tl.values = true := by
  decide +kernel
theorem c1066tr_closed : every (GhostNGram.checkLocal c1066M c1066S 1) c1066tr.values = true := by
  decide +kernel
theorem c1066t_closed : every (GhostNGram.checkLocal c1066M c1066S 1) c1066t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c1066tl c1066tr (by decide +kernel) c1066tl_closed c1066tr_closed
noncomputable def c1066 : VerifiedNonhalting4 := ⟨c1066M,
  GhostNGram.check_neverHalts c1066M c1066S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1066t_closed)⟩
noncomputable def c1067M : Machine 4 := unpackMachine4 421821597
noncomputable def c1067tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc7ff003f3f3000c3c300cc3cf0
noncomputable def c1067tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cc3e3cf8c320c34ccd3f34f32
noncomputable def c1067t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c1067tl c1067tr
noncomputable def c1067S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1067t⟩
theorem c1067tl_closed : every (GhostNGram.checkLocal c1067M c1067S 1) c1067tl.values = true := by
  decide +kernel
theorem c1067tr_closed : every (GhostNGram.checkLocal c1067M c1067S 1) c1067tr.values = true := by
  decide +kernel
theorem c1067t_closed : every (GhostNGram.checkLocal c1067M c1067S 1) c1067t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c1067tl c1067tr (by decide +kernel) c1067tl_closed c1067tr_closed
noncomputable def c1067 : VerifiedNonhalting4 := ⟨c1067M,
  GhostNGram.check_neverHalts c1067M c1067S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1067t_closed)⟩
noncomputable def c1068M : Machine 4 := unpackMachine4 485821597
noncomputable def c1068tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c43fc00c4331f3c3ff000c3c30fcc00fc
noncomputable def c1068tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c33fc8c3e3cf8f323334fcd30c8cf2
noncomputable def c1068t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 781) c1068tl c1068tr
noncomputable def c1068S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1068t⟩
theorem c1068tl_closed : every (GhostNGram.checkLocal c1068M c1068S 1) c1068tl.values = true := by
  decide +kernel
theorem c1068tr_closed : every (GhostNGram.checkLocal c1068M c1068S 1) c1068tr.values = true := by
  decide +kernel
theorem c1068t_closed : every (GhostNGram.checkLocal c1068M c1068S 1) c1068t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 781) c1068tl c1068tr (by decide +kernel) c1068tl_closed c1068tr_closed
noncomputable def c1068 : VerifiedNonhalting4 := ⟨c1068M,
  GhostNGram.check_neverHalts c1068M c1068S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1068t_closed)⟩
noncomputable def c1069M : Machine 4 := unpackMachine4 613821597
noncomputable def c1069tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30d03f003103c7cf000c3c30fcc3ff0
noncomputable def c1069tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0c0030c0cc3e3f34c323cc8f3e
noncomputable def c1069t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c1069tl c1069tr
noncomputable def c1069S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1069t⟩
theorem c1069tl_closed : every (GhostNGram.checkLocal c1069M c1069S 1) c1069tl.values = true := by
  decide +kernel
theorem c1069tr_closed : every (GhostNGram.checkLocal c1069M c1069S 1) c1069tr.values = true := by
  decide +kernel
theorem c1069t_closed : every (GhostNGram.checkLocal c1069M c1069S 1) c1069t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c1069tl c1069tr (by decide +kernel) c1069tl_closed c1069tr_closed
noncomputable def c1069 : VerifiedNonhalting4 := ⟨c1069M,
  GhostNGram.check_neverHalts c1069M c1069S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1069t_closed)⟩
noncomputable def c1070M : Machine 4 := unpackMachine4 805821597
noncomputable def c1070t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfccc3e3cf8c323334fcd3cc80f103f0031f3c0030f0c3f30ffc030d
noncomputable def c1070S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1070t⟩
theorem c1070t_closed : every (GhostNGram.checkLocal c1070M c1070S 1) c1070t.values = true := by
  decide +kernel
noncomputable def c1070 : VerifiedNonhalting4 := ⟨c1070M,
  GhostNGram.check_neverHalts c1070M c1070S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1070t_closed)⟩
noncomputable def c1071M : Machine 4 := unpackMachine4 1253821597
noncomputable def c1071t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfccc3e3cf8c323334fcd3cc80f103f0031f3c0030f0c3f30ffc030d
noncomputable def c1071S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1071t⟩
theorem c1071t_closed : every (GhostNGram.checkLocal c1071M c1071S 1) c1071t.values = true := by
  decide +kernel
noncomputable def c1071 : VerifiedNonhalting4 := ⟨c1071M,
  GhostNGram.check_neverHalts c1071M c1071S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1071t_closed)⟩
noncomputable def c1072M : Machine 4 := unpackMachine4 102141297
noncomputable def c1072tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30c313cc33f30c030c4330c000c0f030c0033330c
noncomputable def c1072tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3030d003c700f100c34fc31f30c43c31cf0c7fc31
noncomputable def c1072tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52273) c1072tll c1072tlr
noncomputable def c1072trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcfe3cccbf3320c0f83332f0c3430cdcc3373332
noncomputable def c1072trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c0c3ff3f800033030f3cfe333fbccfe0f3f8fcfe
noncomputable def c1072tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 199934) c1072trl c1072trr
noncomputable def c1072t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49933) c1072tl c1072tr
noncomputable def c1072S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1072t⟩
theorem c1072tll_closed : every (GhostNGram.checkLocal c1072M c1072S 2) c1072tll.values = true := by
  decide +kernel
theorem c1072tlr_closed : every (GhostNGram.checkLocal c1072M c1072S 2) c1072tlr.values = true := by
  decide +kernel
theorem c1072tl_closed : every (GhostNGram.checkLocal c1072M c1072S 2) c1072tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52273) c1072tll c1072tlr (by decide +kernel) c1072tll_closed c1072tlr_closed
theorem c1072trl_closed : every (GhostNGram.checkLocal c1072M c1072S 2) c1072trl.values = true := by
  decide +kernel
theorem c1072trr_closed : every (GhostNGram.checkLocal c1072M c1072S 2) c1072trr.values = true := by
  decide +kernel
theorem c1072tr_closed : every (GhostNGram.checkLocal c1072M c1072S 2) c1072tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 199934) c1072trl c1072trr (by decide +kernel) c1072trl_closed c1072trr_closed
theorem c1072t_closed : every (GhostNGram.checkLocal c1072M c1072S 2) c1072t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49933) c1072tl c1072tr (by decide +kernel) c1072tl_closed c1072tr_closed
noncomputable def c1072 : VerifiedNonhalting4 := ⟨c1072M,
  GhostNGram.check_neverHalts c1072M c1072S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1072t_closed)⟩
noncomputable def c1073M : Machine 4 := unpackMachine4 166141297
noncomputable def c1073tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf00c40c31fcc330031300c4330cccc30300c000c0f030cc030f30c
noncomputable def c1073tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc0c34c30dc03c7000d00c34fc31ff0c43c31330c7cc31cf0c400f1
noncomputable def c1073tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 199729) c1073tll c1073tlr
noncomputable def c1073trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc03f8c0fefccc8303e003f83332cccc830320c33730cdcc0c8f332
noncomputable def c1073trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc0c3f030cfcfeff3f8c003f33f83cfe033fb0cfe333fb3cfe
noncomputable def c1073tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246014) c1073trl c1073trr
noncomputable def c1073t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246541) c1073tl c1073tr
noncomputable def c1073S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1073t⟩
theorem c1073tll_closed : every (GhostNGram.checkLocal c1073M c1073S 2) c1073tll.values = true := by
  decide +kernel
theorem c1073tlr_closed : every (GhostNGram.checkLocal c1073M c1073S 2) c1073tlr.values = true := by
  decide +kernel
theorem c1073tl_closed : every (GhostNGram.checkLocal c1073M c1073S 2) c1073tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 199729) c1073tll c1073tlr (by decide +kernel) c1073tll_closed c1073tlr_closed
theorem c1073trl_closed : every (GhostNGram.checkLocal c1073M c1073S 2) c1073trl.values = true := by
  decide +kernel
theorem c1073trr_closed : every (GhostNGram.checkLocal c1073M c1073S 2) c1073trr.values = true := by
  decide +kernel
theorem c1073tr_closed : every (GhostNGram.checkLocal c1073M c1073S 2) c1073tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246014) c1073trl c1073trr (by decide +kernel) c1073trl_closed c1073trr_closed
theorem c1073t_closed : every (GhostNGram.checkLocal c1073M c1073S 2) c1073t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246541) c1073tl c1073tr (by decide +kernel) c1073tl_closed c1073tr_closed
noncomputable def c1073 : VerifiedNonhalting4 := ⟨c1073M,
  GhostNGram.check_neverHalts c1073M c1073S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1073t_closed)⟩
noncomputable def c1074M : Machine 4 := unpackMachine4 550141297
noncomputable def c1074tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc34f0c00c40f1f3c3ff000c3c30fcc0c0c
noncomputable def c1074tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf0f003cc0f0c330f8f3e3f34c323cc80fe
noncomputable def c1074t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c1074tl c1074tr
noncomputable def c1074S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1074t⟩
theorem c1074tl_closed : every (GhostNGram.checkLocal c1074M c1074S 1) c1074tl.values = true := by
  decide +kernel
theorem c1074tr_closed : every (GhostNGram.checkLocal c1074M c1074S 1) c1074tr.values = true := by
  decide +kernel
theorem c1074t_closed : every (GhostNGram.checkLocal c1074M c1074S 1) c1074t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c1074tl c1074tr (by decide +kernel) c1074tl_closed c1074tr_closed
noncomputable def c1074 : VerifiedNonhalting4 := ⟨c1074M,
  GhostNGram.check_neverHalts c1074M c1074S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1074t_closed)⟩
noncomputable def c1075M : Machine 4 := unpackMachine4 806141297
noncomputable def c1075tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c0c7f30c0c0c73031fc030330c000c0f0303c030f30c
noncomputable def c1075tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc34c00df0037300d3f0c7fc31030c43c31cf0c400f1
noncomputable def c1075tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258097) c1075tll c1075tlr
noncomputable def c1075trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc3f8f332fccc8303e3c0cbf032f0c3430cdcc3343332
noncomputable def c1075trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf03cffcfef00ccc0f30f3fb3cfe3c3fbf0fe033f8fcfe
noncomputable def c1075tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209150) c1075trl c1075trr
noncomputable def c1075t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49933) c1075tl c1075tr
noncomputable def c1075S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 7 3 2 0x3f3f30fc300), c1075t⟩
theorem c1075tll_closed : every (GhostNGram.checkLocal c1075M c1075S 2) c1075tll.values = true := by
  decide +kernel
theorem c1075tlr_closed : every (GhostNGram.checkLocal c1075M c1075S 2) c1075tlr.values = true := by
  decide +kernel
theorem c1075tl_closed : every (GhostNGram.checkLocal c1075M c1075S 2) c1075tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258097) c1075tll c1075tlr (by decide +kernel) c1075tll_closed c1075tlr_closed
theorem c1075trl_closed : every (GhostNGram.checkLocal c1075M c1075S 2) c1075trl.values = true := by
  decide +kernel
theorem c1075trr_closed : every (GhostNGram.checkLocal c1075M c1075S 2) c1075trr.values = true := by
  decide +kernel
theorem c1075tr_closed : every (GhostNGram.checkLocal c1075M c1075S 2) c1075tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209150) c1075trl c1075trr (by decide +kernel) c1075trl_closed c1075trr_closed
theorem c1075t_closed : every (GhostNGram.checkLocal c1075M c1075S 2) c1075t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49933) c1075tl c1075tr (by decide +kernel) c1075tl_closed c1075tr_closed
noncomputable def c1075 : VerifiedNonhalting4 := ⟨c1075M,
  GhostNGram.check_neverHalts c1075M c1075S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1075t_closed)⟩
noncomputable def c1076M : Machine 4 := unpackMachine4 870141297
noncomputable def c1076tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x30c37c30d003c4fc31ff0c4030d0f0c7f30c030c4330c000c0f0303cc333c31
noncomputable def c1076tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc0f3f03ccfcfe0f3fb3cfeff3f8303ecc0f8f332cc3343332fccc80cfe
noncomputable def c1076t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12493) c1076tl c1076tr
noncomputable def c1076S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 7 3 2 0x3f3f30fc300), c1076t⟩
theorem c1076tl_closed : every (GhostNGram.checkLocal c1076M c1076S 2) c1076tl.values = true := by
  decide +kernel
theorem c1076tr_closed : every (GhostNGram.checkLocal c1076M c1076S 2) c1076tr.values = true := by
  decide +kernel
theorem c1076t_closed : every (GhostNGram.checkLocal c1076M c1076S 2) c1076t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12493) c1076tl c1076tr (by decide +kernel) c1076tl_closed c1076tr_closed
noncomputable def c1076 : VerifiedNonhalting4 := ⟨c1076M,
  GhostNGram.check_neverHalts c1076M c1076S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1076t_closed)⟩
noncomputable def c1077M : Machine 4 := unpackMachine4 1126141297
noncomputable def c1077tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x22de8e739e88b7a01ce7a22dee9d39e88b7aed3a7a22de80039e88b7a3d3a7a22decf4e9e800233d3b1500088f4ec540022ed3b153ade80001800000000060005580001808b7a0001030008807ac54
noncomputable def c1077tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x880776e10000ed3b5140004f4ed450022e9e9cd4008e9da735002239e9cd4008ce7a735000a000f4b4000007a7158b7a001da840000f4e2818b7b39ce7a000000032810001a768a062de807a735
noncomputable def c1077tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2396250388968) c1077tll c1077tlr
noncomputable def c1077trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x1168003ede6f5a0003a78002807aaba0001a756258116ce73d75000a00016380000f55896045a39cf5d41168073d75045ba74f5d5bd68003d750022ed5db84008cf576e1045a3d3b5d4116ba73d75
noncomputable def c1077trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x47139eaeec11c0003beb047039eaeec11c007abbb0471a76aeec11c3a7abbb000b3d3aba80028f4eaea000aed3aba8116ba7aede045ba76bb781168e7aede045b39ebb79bd40000383
noncomputable def c1077tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 74759778014) c1077trl c1077trr
noncomputable def c1077t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2297788129) c1077tl c1077tr
noncomputable def c1077S : GhostNGram.Certificate 4 := ⟨(unpackWindows 15 3 5 0x139e9d3d0e7ad3b401ea739ba731ce7a74c039cf4e769c3d380018000), (unpackWindows 6 3 5 0x22de80116f5a08b40028000), c1077t⟩
theorem c1077tll_closed : every (GhostNGram.checkLocal c1077M c1077S 2) c1077tll.values = true := by
  decide +kernel
theorem c1077tlr_closed : every (GhostNGram.checkLocal c1077M c1077S 2) c1077tlr.values = true := by
  decide +kernel
theorem c1077tl_closed : every (GhostNGram.checkLocal c1077M c1077S 2) c1077tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2396250388968) c1077tll c1077tlr (by decide +kernel) c1077tll_closed c1077tlr_closed
theorem c1077trl_closed : every (GhostNGram.checkLocal c1077M c1077S 2) c1077trl.values = true := by
  decide +kernel
theorem c1077trr_closed : every (GhostNGram.checkLocal c1077M c1077S 2) c1077trr.values = true := by
  decide +kernel
theorem c1077tr_closed : every (GhostNGram.checkLocal c1077M c1077S 2) c1077tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 74759778014) c1077trl c1077trr (by decide +kernel) c1077trl_closed c1077trr_closed
theorem c1077t_closed : every (GhostNGram.checkLocal c1077M c1077S 2) c1077t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2297788129) c1077tl c1077tr (by decide +kernel) c1077tl_closed c1077tr_closed
noncomputable def c1077 : VerifiedNonhalting4 := ⟨c1077M,
  GhostNGram.check_neverHalts c1077M c1077S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1077t_closed)⟩
noncomputable def c1078M : Machine 4 := unpackMachine4 7718141397
noncomputable def c1078tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf13030f0c00c7cf000c3c30fcc3ff0
noncomputable def c1078tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cf3e03f8f323334fcd30c8c3e
noncomputable def c1078t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 781) c1078tl c1078tr
noncomputable def c1078S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1078t⟩
theorem c1078tl_closed : every (GhostNGram.checkLocal c1078M c1078S 1) c1078tl.values = true := by
  decide +kernel
theorem c1078tr_closed : every (GhostNGram.checkLocal c1078M c1078S 1) c1078tr.values = true := by
  decide +kernel
theorem c1078t_closed : every (GhostNGram.checkLocal c1078M c1078S 1) c1078t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 781) c1078tl c1078tr (by decide +kernel) c1078tl_closed c1078tr_closed
noncomputable def c1078 : VerifiedNonhalting4 := ⟨c1078M,
  GhostNGram.check_neverHalts c1078M c1078S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1078t_closed)⟩
noncomputable def c1079M : Machine 4 := unpackMachine4 102141497
noncomputable def c1079tllll : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 10 0x8e7ab7334e9b08e7ab0000048c047360000048c8e7ab00f4e9b0000ab000001805a7ab000001800000000000180ead2600000180cd92600000180b27ab00000180
noncomputable def c1079tlllr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 9 0x47361ce7a9b80473600e7a9b8047367327a9b804736d3a7a9b8047360007a9b88e7ab64f4e9b08e7ab74f4e9b08e7ab9cf4e9b004736d399a9b8
noncomputable def c1079tlll : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 2506521924921776) c1079tllll c1079tlllr
noncomputable def c1079tllrl : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 10 0xcc736000039e80473100f4ecd4000110007acd48e7ab000039e800011669cccd4000119e9cccd40473674e7a9b8047369ce7a9b8000111e9cccd4000117334ccd4
noncomputable def c1079tllrr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 9 0x8e7ab669d39e88e7ab000739e88e7abd39939e88e7ab1e9d39e88e7ab9e9cc9e8047361e9cc9e88e7ab669cc9e804736669cc9e8047369e9cc9e8
noncomputable def c1079tllr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 2506521952700904) c1079tllrl c1079tllrr
noncomputable def c1079tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 78298946709944) c1079tlll c1079tllr
noncomputable def c1079tlrll : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 10 0xd399a2818e7ab9ce739e800000000032810000000f4e2818e7ab1ce739e88e7ab64e739e88e7ab00e739e88e7ab732739e88e7abd3a739e88e7ab74e739e8
noncomputable def c1079tlrlr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 9 0x473d1e9ccd2d0000500003d2dead3d00003d2dcd93d00003d2d8e7ab00f4e625000000007a715cf56900003e998e6c900003e990473600f4e625
noncomputable def c1079tlrl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 1721344641) c1079tlrll c1079tlrlr
noncomputable def c1079tlrrl : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 10 0xcc73d9e9d3d2d0473d669d3d2dcc73d669d3d2d0473d9e9d3d2dcc73dd3993d2d0473d1e9d3d2d0473d00073d2dcc73d00073d2d0473dd3993d2dcc73d1e9d3d2d
noncomputable def c1079tlrrr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 9 0xcc73d64e73d2d0473d1ce73d2dcc73d1ce73d2d0473d64e73d2d0473dd3a73d2dcc73d00e73d2d0473d73273d2dcc73d73273d2dcc73dd3a73d2d
noncomputable def c1079tlrr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 78327333731629) c1079tlrrl c1079tlrrr
noncomputable def c1079tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 3596765041052973) c1079tlrl c1079tlrr
noncomputable def c1079tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 2506524100213224) c1079tll c1079tlr
noncomputable def c1079trlll : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 10 0x8e63900073ed9002399e9ccd45000007334cd45002391e9cced900000669ccd4500239669ccd45cc73d74e73d2d0473d9ce73d2dcc73d9ce73d2d000009e9ccd45
noncomputable def c1079trllr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 9 0x111cf4e665002399cf53ed9000117334e665047317334e6650023964f53ed90023900f53ed90023973353ed9002391cf53ed90023974f53ed9
noncomputable def c1079trll : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 2447386427097) c1079trlll c1079trllr
noncomputable def c1079trlrl : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 10 0x239d399a77500011d399a665cf5690007a7758e6c90007a7750473174f4e665000119cf4e6650001164f4e6650473164f4e6650001174f4e665047319cf4e665
noncomputable def c1079trlrr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 9 0x23964e7a7758e639d3a7a775002391ce7a7758e6391ce7a7758e6397327a7750023900e7a7758e63900e7a775002397327a77500239d3a7a775
noncomputable def c1079trlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 2504935851272053) c1079trlrl c1079trlrr
noncomputable def c1079trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 78276264781413) c1079trll c1079trlr
noncomputable def c1079trrll : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 10 0xf55896cd93d0000058e00000d399589600000669958968e6399ce7a775000050000058e0023974e7a7758e63974e7a775002399ce7a775ead3d0000058e
noncomputable def c1079trrlr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 9 0x473d7327a5ce0473d0007a5ce0473dd399a5ce0473d00e7a5ce0473d669cc5ce000050007aabacc73d000035ce0473d1e9cc5ce0473d9e9cc5ce
noncomputable def c1079trrl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 78327334628018) c1079trrll c1079trrlr
noncomputable def c1079trrrl : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 10 0xcf56900000303000059e9ccaea000057334caea002391e9d58f60473d9ce7a5ce000051e9ccaea0473d1ce7a5ce0473d64e7a5ce0473d74e7a5ce00005669ccaea
noncomputable def c1079trrrr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 9 0x23900003b6b002399cf4eb3300239d399ab338e6390007ab3b0023964f4eb330023900f4eb33002397334eb33002391cf4eb330023974f4eb33
noncomputable def c1079trrr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 2505550776500995) c1079trrrl c1079trrrr
noncomputable def c1079trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 78330869556686) c1079trrl c1079trrr
noncomputable def c1079tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 2504933994112885) c1079trl c1079trr
noncomputable def c1079t : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 78329279888685) c1079tl c1079tr
noncomputable def c1079S : GhostNGram.Certificate 4 := ⟨(unpackWindows 33 4 5 0x9ce7a74e7a64e7a1ce7ad3a7a7327a00e7ad399a0007a9ce7374e7364e731ce73d3a737327300e739e9d3669d31e9d3d3993000739cf4e74f4e64f4e1cf4e7334e00f4e7334c9e9cc669cc1e9cc0000300000), (unpackWindows 14 4 5 0xcc73d0473dcd93dead3d8e639002390473604731000118e7ab8e6c9cf5690000500000), c1079t⟩
theorem c1079tllll_closed : every (GhostNGram.checkLocal c1079M c1079S 3) c1079tllll.values = true := by
  decide +kernel
theorem c1079tlllr_closed : every (GhostNGram.checkLocal c1079M c1079S 3) c1079tlllr.values = true := by
  decide +kernel
theorem c1079tlll_closed : every (GhostNGram.checkLocal c1079M c1079S 3) c1079tlll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 2506521924921776) c1079tllll c1079tlllr (by decide +kernel) c1079tllll_closed c1079tlllr_closed
theorem c1079tllrl_closed : every (GhostNGram.checkLocal c1079M c1079S 3) c1079tllrl.values = true := by
  decide +kernel
theorem c1079tllrr_closed : every (GhostNGram.checkLocal c1079M c1079S 3) c1079tllrr.values = true := by
  decide +kernel
theorem c1079tllr_closed : every (GhostNGram.checkLocal c1079M c1079S 3) c1079tllr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 2506521952700904) c1079tllrl c1079tllrr (by decide +kernel) c1079tllrl_closed c1079tllrr_closed
theorem c1079tll_closed : every (GhostNGram.checkLocal c1079M c1079S 3) c1079tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 78298946709944) c1079tlll c1079tllr (by decide +kernel) c1079tlll_closed c1079tllr_closed
theorem c1079tlrll_closed : every (GhostNGram.checkLocal c1079M c1079S 3) c1079tlrll.values = true := by
  decide +kernel
theorem c1079tlrlr_closed : every (GhostNGram.checkLocal c1079M c1079S 3) c1079tlrlr.values = true := by
  decide +kernel
theorem c1079tlrl_closed : every (GhostNGram.checkLocal c1079M c1079S 3) c1079tlrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 1721344641) c1079tlrll c1079tlrlr (by decide +kernel) c1079tlrll_closed c1079tlrlr_closed
theorem c1079tlrrl_closed : every (GhostNGram.checkLocal c1079M c1079S 3) c1079tlrrl.values = true := by
  decide +kernel
theorem c1079tlrrr_closed : every (GhostNGram.checkLocal c1079M c1079S 3) c1079tlrrr.values = true := by
  decide +kernel
theorem c1079tlrr_closed : every (GhostNGram.checkLocal c1079M c1079S 3) c1079tlrr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 78327333731629) c1079tlrrl c1079tlrrr (by decide +kernel) c1079tlrrl_closed c1079tlrrr_closed
theorem c1079tlr_closed : every (GhostNGram.checkLocal c1079M c1079S 3) c1079tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 3596765041052973) c1079tlrl c1079tlrr (by decide +kernel) c1079tlrl_closed c1079tlrr_closed
theorem c1079tl_closed : every (GhostNGram.checkLocal c1079M c1079S 3) c1079tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 2506524100213224) c1079tll c1079tlr (by decide +kernel) c1079tll_closed c1079tlr_closed
theorem c1079trlll_closed : every (GhostNGram.checkLocal c1079M c1079S 3) c1079trlll.values = true := by
  decide +kernel
theorem c1079trllr_closed : every (GhostNGram.checkLocal c1079M c1079S 3) c1079trllr.values = true := by
  decide +kernel
theorem c1079trll_closed : every (GhostNGram.checkLocal c1079M c1079S 3) c1079trll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 2447386427097) c1079trlll c1079trllr (by decide +kernel) c1079trlll_closed c1079trllr_closed
theorem c1079trlrl_closed : every (GhostNGram.checkLocal c1079M c1079S 3) c1079trlrl.values = true := by
  decide +kernel
theorem c1079trlrr_closed : every (GhostNGram.checkLocal c1079M c1079S 3) c1079trlrr.values = true := by
  decide +kernel
theorem c1079trlr_closed : every (GhostNGram.checkLocal c1079M c1079S 3) c1079trlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 2504935851272053) c1079trlrl c1079trlrr (by decide +kernel) c1079trlrl_closed c1079trlrr_closed
theorem c1079trl_closed : every (GhostNGram.checkLocal c1079M c1079S 3) c1079trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 78276264781413) c1079trll c1079trlr (by decide +kernel) c1079trll_closed c1079trlr_closed
theorem c1079trrll_closed : every (GhostNGram.checkLocal c1079M c1079S 3) c1079trrll.values = true := by
  decide +kernel
theorem c1079trrlr_closed : every (GhostNGram.checkLocal c1079M c1079S 3) c1079trrlr.values = true := by
  decide +kernel
theorem c1079trrl_closed : every (GhostNGram.checkLocal c1079M c1079S 3) c1079trrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 78327334628018) c1079trrll c1079trrlr (by decide +kernel) c1079trrll_closed c1079trrlr_closed
theorem c1079trrrl_closed : every (GhostNGram.checkLocal c1079M c1079S 3) c1079trrrl.values = true := by
  decide +kernel
theorem c1079trrrr_closed : every (GhostNGram.checkLocal c1079M c1079S 3) c1079trrrr.values = true := by
  decide +kernel
theorem c1079trrr_closed : every (GhostNGram.checkLocal c1079M c1079S 3) c1079trrr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 2505550776500995) c1079trrrl c1079trrrr (by decide +kernel) c1079trrrl_closed c1079trrrr_closed
theorem c1079trr_closed : every (GhostNGram.checkLocal c1079M c1079S 3) c1079trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 78330869556686) c1079trrl c1079trrr (by decide +kernel) c1079trrl_closed c1079trrr_closed
theorem c1079tr_closed : every (GhostNGram.checkLocal c1079M c1079S 3) c1079tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 2504933994112885) c1079trl c1079trr (by decide +kernel) c1079trl_closed c1079trr_closed
theorem c1079t_closed : every (GhostNGram.checkLocal c1079M c1079S 3) c1079t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 78329279888685) c1079tl c1079tr (by decide +kernel) c1079tl_closed c1079tr_closed
noncomputable def c1079 : VerifiedNonhalting4 := ⟨c1079M,
  GhostNGram.check_neverHalts c1079M c1079S 3
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1079t_closed)⟩
noncomputable def c1080M : Machine 4 := unpackMachine4 166141497
noncomputable def c1080tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xf0c37c00d00c37fc31030c4fc31003c4f031fccf3c031fc0f000303c0c3303c0ccf3f031
noncomputable def c1080tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfc30ff0033c30ffcfe033f8fcfe3c00cf0fe0c0fbc0fe0cccb30cdcc0cbf032fcccbf0fe
noncomputable def c1080t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12493) c1080tl c1080tr
noncomputable def c1080S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 6 3 2 0xfcfcc3f00), c1080t⟩
theorem c1080tl_closed : every (GhostNGram.checkLocal c1080M c1080S 2) c1080tl.values = true := by
  decide +kernel
theorem c1080tr_closed : every (GhostNGram.checkLocal c1080M c1080S 2) c1080tr.values = true := by
  decide +kernel
theorem c1080t_closed : every (GhostNGram.checkLocal c1080M c1080S 2) c1080t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12493) c1080tl c1080tr (by decide +kernel) c1080tl_closed c1080tr_closed
noncomputable def c1080 : VerifiedNonhalting4 := ⟨c1080M,
  GhostNGram.check_neverHalts c1080M c1080S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1080t_closed)⟩
noncomputable def c1081M : Machine 4 := unpackMachine4 422141497
noncomputable def c1081tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc34f3c00c40f1f3c3ff000c3c30fcc0c3c
noncomputable def c1081tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff0fc03fc0fcc330f8f3e3f34c323cc80fe
noncomputable def c1081t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c1081tl c1081tr
noncomputable def c1081S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1081t⟩
theorem c1081tl_closed : every (GhostNGram.checkLocal c1081M c1081S 1) c1081tl.values = true := by
  decide +kernel
theorem c1081tr_closed : every (GhostNGram.checkLocal c1081M c1081S 1) c1081tr.values = true := by
  decide +kernel
theorem c1081t_closed : every (GhostNGram.checkLocal c1081M c1081S 1) c1081t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c1081tl c1081tr (by decide +kernel) c1081tl_closed c1081tr_closed
noncomputable def c1081 : VerifiedNonhalting4 := ⟨c1081M,
  GhostNGram.check_neverHalts c1081M c1081S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1081t_closed)⟩
noncomputable def c1082M : Machine 4 := unpackMachine4 486141497
noncomputable def c1082tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x303430d00c40f10037ff030f3f3000c3c30f3c0f3c
noncomputable def c1082tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cc3ff0c0fef00ff033cc8c3e3334fcd30c8f3e
noncomputable def c1082t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3853) c1082tl c1082tr
noncomputable def c1082S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1082t⟩
theorem c1082tl_closed : every (GhostNGram.checkLocal c1082M c1082S 1) c1082tl.values = true := by
  decide +kernel
theorem c1082tr_closed : every (GhostNGram.checkLocal c1082M c1082S 1) c1082tr.values = true := by
  decide +kernel
theorem c1082t_closed : every (GhostNGram.checkLocal c1082M c1082S 1) c1082t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3853) c1082tl c1082tr (by decide +kernel) c1082tl_closed c1082tr_closed
noncomputable def c1082 : VerifiedNonhalting4 := ⟨c1082M,
  GhostNGram.check_neverHalts c1082M c1082S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1082t_closed)⟩
noncomputable def c1083M : Machine 4 := unpackMachine4 550141497
noncomputable def c1083tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc34f3c00c40f1f3c3ff000c3c30fcc0c3c
noncomputable def c1083tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff0fc03fc0fcc330f8f3e3f34c323cc80fe
noncomputable def c1083t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c1083tl c1083tr
noncomputable def c1083S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1083t⟩
theorem c1083tl_closed : every (GhostNGram.checkLocal c1083M c1083S 1) c1083tl.values = true := by
  decide +kernel
theorem c1083tr_closed : every (GhostNGram.checkLocal c1083M c1083S 1) c1083tr.values = true := by
  decide +kernel
theorem c1083t_closed : every (GhostNGram.checkLocal c1083M c1083S 1) c1083t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c1083tl c1083tr (by decide +kernel) c1083tl_closed c1083tr_closed
noncomputable def c1083 : VerifiedNonhalting4 := ⟨c1083M,
  GhostNGram.check_neverHalts c1083M c1083S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1083t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part175

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part175
noncomputable def c1084M : Machine 4 := unpackMachine4 742141497
noncomputable def c1084tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x8e6ece327c239bcf8c9f0002201eb35239b80039f08e6e3e327c00088f8ccd40022ce33350055800018000000000602e9380001808e6e0001230008cf8ccd4
noncomputable def c1084tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xa000f4b4000338cd45000001e9c573748003e1d8e6e01f1894000000328100003d38a0639bb2739f08e6fc64e7c239b8e739f08e6f39ce7c0000719a281
noncomputable def c1084tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2446923872752) c1084tll c1084tlr
noncomputable def c1084trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xa00016380007195896002239f1994008b27c665002339f199411cb273e5d047339cf97411cf193e5d04723e3397411c8073e5d047239cf974008f19c665
noncomputable def c1084trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x11cce7cbb30472000efac11cf19cbb3047239f2ecc11cb27cbb3000b3e32bab3748000383000a01eaae80028f8caea000ace32ba811c807cbb3
noncomputable def c1084tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 16078998) c1084trl c1084trr
noncomputable def c1084t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 83414341) c1084tl c1084tr
noncomputable def c1084S : GhostNGram.Certificate 4 := ⟨(unpackWindows 16 3 5 0x9cf8c9f073e719c00f801ea739b2731ce7c64c039cf8c67183e300018000), (unpackWindows 6 3 5 0x11cc73700239ba40028000), c1084t⟩
theorem c1084tll_closed : every (GhostNGram.checkLocal c1084M c1084S 2) c1084tll.values = true := by
  decide +kernel
theorem c1084tlr_closed : every (GhostNGram.checkLocal c1084M c1084S 2) c1084tlr.values = true := by
  decide +kernel
theorem c1084tl_closed : every (GhostNGram.checkLocal c1084M c1084S 2) c1084tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2446923872752) c1084tll c1084tlr (by decide +kernel) c1084tll_closed c1084tlr_closed
theorem c1084trl_closed : every (GhostNGram.checkLocal c1084M c1084S 2) c1084trl.values = true := by
  decide +kernel
theorem c1084trr_closed : every (GhostNGram.checkLocal c1084M c1084S 2) c1084trr.values = true := by
  decide +kernel
theorem c1084tr_closed : every (GhostNGram.checkLocal c1084M c1084S 2) c1084tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 16078998) c1084trl c1084trr (by decide +kernel) c1084trl_closed c1084trr_closed
theorem c1084t_closed : every (GhostNGram.checkLocal c1084M c1084S 2) c1084t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 83414341) c1084tl c1084tr (by decide +kernel) c1084tl_closed c1084tr_closed
noncomputable def c1084 : VerifiedNonhalting4 := ⟨c1084M,
  GhostNGram.check_neverHalts c1084M c1084S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1084t_closed)⟩
noncomputable def c1085M : Machine 4 := unpackMachine4 806141497
noncomputable def c1085tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf00dfc034000d030c400f10c034333c000c4303c000c0f030fc0f3f031
noncomputable def c1085tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfc0ccf0f3fc3f80cfe3c0cc303e003fbf0320c33430320ccc8f0fe
noncomputable def c1085t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 781) c1085tl c1085tr
noncomputable def c1085S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xfcf0c0), c1085t⟩
theorem c1085tl_closed : every (GhostNGram.checkLocal c1085M c1085S 2) c1085tl.values = true := by
  decide +kernel
theorem c1085tr_closed : every (GhostNGram.checkLocal c1085M c1085S 2) c1085tr.values = true := by
  decide +kernel
theorem c1085t_closed : every (GhostNGram.checkLocal c1085M c1085S 2) c1085t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 781) c1085tl c1085tr (by decide +kernel) c1085tl_closed c1085tr_closed
noncomputable def c1085 : VerifiedNonhalting4 := ⟨c1085M,
  GhostNGram.check_neverHalts c1085M c1085S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1085t_closed)⟩
noncomputable def c1086M : Machine 4 := unpackMachine4 870141497
noncomputable def c1086tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x16450a040000e8a28100014450a0733c80749bc001a01d26f1b3c80749bc0000000ca05b3cd2c89bcccf28a226f0006d2c89bc001a8a226f00000000180014e000060271380001806cf28a226f333cd2c89bc
noncomputable def c1086tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0xccf23a591340068e9644d6cf23a59135b3cd91444dccf34451134006d91444dccf36451134006d11444d036601d2d167998074b4500008a228d40028003a1d6ce2000e8773388003a1d00014b228d5b3cd11444d
noncomputable def c1086tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 476437) c1086tll c1086tlr
noncomputable def c1086trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x9e663a3f31a799d90fcc603663a3f31a799d10fcc6000a01d1ea80d9d10fcc60367643f318000590f696cce20000e38000510f696000a0000e3a799a288a6503674b22996799d2c8a656ce20000e380000e8f696
noncomputable def c1086trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x279980038d39e663a5a28c0d980038d39e67645228e799d1148a30367645228c0d98e968a3cce201d1f6b338d2c87d26ce201d1f68002d2c87d26ce28a21f4b338a2887d26ce34b21f480d9d1148a3
noncomputable def c1086tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 707299282) c1086trl c1086trr
noncomputable def c1086t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 58420922981) c1086tl c1086tr
noncomputable def c1086S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0x1d2d645288a0074a5908a200018000), (unpackWindows 9 3 5 0x66796cf33ccc0d9e6716ce200340028000), c1086t⟩
theorem c1086tll_closed : every (GhostNGram.checkLocal c1086M c1086S 2) c1086tll.values = true := by
  decide +kernel
theorem c1086tlr_closed : every (GhostNGram.checkLocal c1086M c1086S 2) c1086tlr.values = true := by
  decide +kernel
theorem c1086tl_closed : every (GhostNGram.checkLocal c1086M c1086S 2) c1086tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 476437) c1086tll c1086tlr (by decide +kernel) c1086tll_closed c1086tlr_closed
theorem c1086trl_closed : every (GhostNGram.checkLocal c1086M c1086S 2) c1086trl.values = true := by
  decide +kernel
theorem c1086trr_closed : every (GhostNGram.checkLocal c1086M c1086S 2) c1086trr.values = true := by
  decide +kernel
theorem c1086tr_closed : every (GhostNGram.checkLocal c1086M c1086S 2) c1086tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 707299282) c1086trl c1086trr (by decide +kernel) c1086trl_closed c1086trr_closed
theorem c1086t_closed : every (GhostNGram.checkLocal c1086M c1086S 2) c1086t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 58420922981) c1086tl c1086tr (by decide +kernel) c1086tl_closed c1086tr_closed
noncomputable def c1086 : VerifiedNonhalting4 := ⟨c1086M,
  GhostNGram.check_neverHalts c1086M c1086S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1086t_closed)⟩
noncomputable def c1087M : Machine 4 := unpackMachine4 1126141497
noncomputable def c1087tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc34f3c00c40f1f3c3ff000c3c30fcc0c3c
noncomputable def c1087tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffcfc33fccfcf330f8f3e3f34c323cc80fe
noncomputable def c1087t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c1087tl c1087tr
noncomputable def c1087S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1087t⟩
theorem c1087tl_closed : every (GhostNGram.checkLocal c1087M c1087S 1) c1087tl.values = true := by
  decide +kernel
theorem c1087tr_closed : every (GhostNGram.checkLocal c1087M c1087S 1) c1087tr.values = true := by
  decide +kernel
theorem c1087t_closed : every (GhostNGram.checkLocal c1087M c1087S 1) c1087t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c1087tl c1087tr (by decide +kernel) c1087tl_closed c1087tr_closed
noncomputable def c1087 : VerifiedNonhalting4 := ⟨c1087M,
  GhostNGram.check_neverHalts c1087M c1087S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1087t_closed)⟩
noncomputable def c1088M : Machine 4 := unpackMachine4 7718141597
noncomputable def c1088tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x31ffc0c3c3cf3f3000c3c300cc3cf0
noncomputable def c1088tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf30f8f3e03f8c320c34ccd3f34f32
noncomputable def c1088t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c1088tl c1088tr
noncomputable def c1088S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1088t⟩
theorem c1088tl_closed : every (GhostNGram.checkLocal c1088M c1088S 1) c1088tl.values = true := by
  decide +kernel
theorem c1088tr_closed : every (GhostNGram.checkLocal c1088M c1088S 1) c1088tr.values = true := by
  decide +kernel
theorem c1088t_closed : every (GhostNGram.checkLocal c1088M c1088S 1) c1088t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c1088tl c1088tr (by decide +kernel) c1088tl_closed c1088tr_closed
noncomputable def c1088 : VerifiedNonhalting4 := ⟨c1088M,
  GhostNGram.check_neverHalts c1088M c1088S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1088t_closed)⟩
noncomputable def c1089M : Machine 4 := unpackMachine4 5286301217
noncomputable def c1089tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc334000d00c340c31000c0f030000c400f1
noncomputable def c1089tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x333c030f0033c00c30ccc8303e0000c000f
noncomputable def c1089t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12338) c1089tl c1089tr
noncomputable def c1089S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 2 3 2 0xc0), c1089t⟩
theorem c1089tl_closed : every (GhostNGram.checkLocal c1089M c1089S 2) c1089tl.values = true := by
  decide +kernel
theorem c1089tr_closed : every (GhostNGram.checkLocal c1089M c1089S 2) c1089tr.values = true := by
  decide +kernel
theorem c1089t_closed : every (GhostNGram.checkLocal c1089M c1089S 2) c1089t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12338) c1089tl c1089tr (by decide +kernel) c1089tl_closed c1089tr_closed
noncomputable def c1089 : VerifiedNonhalting4 := ⟨c1089M,
  GhostNGram.check_neverHalts c1089M c1089S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1089t_closed)⟩
noncomputable def c1090M : Machine 4 := unpackMachine4 5350301217
noncomputable def c1090tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc8030d0033430cd030c40331000c030303c0c000f1
noncomputable def c1090tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf3c030f0033c0ccf0000c00c30c3c8003e0c0f8000f
noncomputable def c1090t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13106) c1090tl c1090tr
noncomputable def c1090S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 2 3 2 0xc0), c1090t⟩
theorem c1090tl_closed : every (GhostNGram.checkLocal c1090M c1090S 2) c1090tl.values = true := by
  decide +kernel
theorem c1090tr_closed : every (GhostNGram.checkLocal c1090M c1090S 2) c1090tr.values = true := by
  decide +kernel
theorem c1090t_closed : every (GhostNGram.checkLocal c1090M c1090S 2) c1090t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13106) c1090tl c1090tr (by decide +kernel) c1090tl_closed c1090tr_closed
noncomputable def c1090 : VerifiedNonhalting4 := ⟨c1090M,
  GhostNGram.check_neverHalts c1090M c1090S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1090t_closed)⟩
noncomputable def c1091M : Machine 4 := unpackMachine4 5542301217
noncomputable def c1091tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccd3f3403103c430dfcc3cf000c3c300cc3ff0
noncomputable def c1091tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c3c3003c30f000c3033cc8c3e3cf80c3
noncomputable def c1091t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c1091tl c1091tr
noncomputable def c1091S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1091t⟩
theorem c1091tl_closed : every (GhostNGram.checkLocal c1091M c1091S 1) c1091tl.values = true := by
  decide +kernel
theorem c1091tr_closed : every (GhostNGram.checkLocal c1091M c1091S 1) c1091tr.values = true := by
  decide +kernel
theorem c1091t_closed : every (GhostNGram.checkLocal c1091M c1091S 1) c1091t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c1091tl c1091tr (by decide +kernel) c1091tl_closed c1091tr_closed
noncomputable def c1091 : VerifiedNonhalting4 := ⟨c1091M,
  GhostNGram.check_neverHalts c1091M c1091S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1091t_closed)⟩
noncomputable def c1092M : Machine 4 := unpackMachine4 5926301217
noncomputable def c1092tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcc310c0c40c31c30c70031000c0f030000c4c031
noncomputable def c1092tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33032c0c3430cd0c0c8300dc03c4000dc0034030d
noncomputable def c1092tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c1092tll c1092tlr
noncomputable def c1092trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc00f003cc000fc003c00330cccb33320c0fb0033
noncomputable def c1092trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3333c0ccfc333cc0cfc0c3c00cfc033c30cf
noncomputable def c1092tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 783) c1092trl c1092trr
noncomputable def c1092t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61490) c1092tl c1092tr
noncomputable def c1092S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xccc00), c1092t⟩
theorem c1092tll_closed : every (GhostNGram.checkLocal c1092M c1092S 2) c1092tll.values = true := by
  decide +kernel
theorem c1092tlr_closed : every (GhostNGram.checkLocal c1092M c1092S 2) c1092tlr.values = true := by
  decide +kernel
theorem c1092tl_closed : every (GhostNGram.checkLocal c1092M c1092S 2) c1092tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c1092tll c1092tlr (by decide +kernel) c1092tll_closed c1092tlr_closed
theorem c1092trl_closed : every (GhostNGram.checkLocal c1092M c1092S 2) c1092trl.values = true := by
  decide +kernel
theorem c1092trr_closed : every (GhostNGram.checkLocal c1092M c1092S 2) c1092trr.values = true := by
  decide +kernel
theorem c1092tr_closed : every (GhostNGram.checkLocal c1092M c1092S 2) c1092tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 783) c1092trl c1092trr (by decide +kernel) c1092trl_closed c1092trr_closed
theorem c1092t_closed : every (GhostNGram.checkLocal c1092M c1092S 2) c1092t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61490) c1092tl c1092tr (by decide +kernel) c1092tl_closed c1092tr_closed
noncomputable def c1092 : VerifiedNonhalting4 := ⟨c1092M,
  GhostNGram.check_neverHalts c1092M c1092S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1092t_closed)⟩
noncomputable def c1093M : Machine 4 := unpackMachine4 5990301217
noncomputable def c1093t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30f0333c33320c0f800f3003c4030d000c0f030030c430cd
noncomputable def c1093S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 2 3 2 0xc0), c1093t⟩
theorem c1093t_closed : every (GhostNGram.checkLocal c1093M c1093S 2) c1093t.values = true := by
  decide +kernel
noncomputable def c1093 : VerifiedNonhalting4 := ⟨c1093M,
  GhostNGram.check_neverHalts c1093M c1093S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1093t_closed)⟩
noncomputable def c1094M : Machine 4 := unpackMachine4 6310301217
noncomputable def c1094tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfcd30c80f10c34ccdf3c3ff000c3c30fcc0031
noncomputable def c1094tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30f033c0f30fcc00f3cf803303c83f230f8333
noncomputable def c1094t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c1094tl c1094tr
noncomputable def c1094S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1094t⟩
theorem c1094tl_closed : every (GhostNGram.checkLocal c1094M c1094S 1) c1094tl.values = true := by
  decide +kernel
theorem c1094tr_closed : every (GhostNGram.checkLocal c1094M c1094S 1) c1094tr.values = true := by
  decide +kernel
theorem c1094t_closed : every (GhostNGram.checkLocal c1094M c1094S 1) c1094t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c1094tl c1094tr (by decide +kernel) c1094tl_closed c1094tr_closed
noncomputable def c1094 : VerifiedNonhalting4 := ⟨c1094M,
  GhostNGram.check_neverHalts c1094M c1094S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1094t_closed)⟩
noncomputable def c1095M : Machine 4 := unpackMachine4 7718301217
noncomputable def c1095t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x33cc3e3cf8c323334fcd3cc80f1ffc0031fcc0030f0c0330f3c030d
noncomputable def c1095S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1095t⟩
theorem c1095t_closed : every (GhostNGram.checkLocal c1095M c1095S 1) c1095t.values = true := by
  decide +kernel
noncomputable def c1095 : VerifiedNonhalting4 := ⟨c1095M,
  GhostNGram.check_neverHalts c1095M c1095S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1095t_closed)⟩
noncomputable def c1096M : Machine 4 := unpackMachine4 10470301217
noncomputable def c1096tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc340cd0cc7ff000c40f1f3c3f3033c3c3000c0c303cc0ff0
noncomputable def c1096tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33c3cf3cf8c3e0cf80c33fc8f3233c8c320f34fcd0cc803e
noncomputable def c1096t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c1096tl c1096tr
noncomputable def c1096S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1096t⟩
theorem c1096tl_closed : every (GhostNGram.checkLocal c1096M c1096S 1) c1096tl.values = true := by
  decide +kernel
theorem c1096tr_closed : every (GhostNGram.checkLocal c1096M c1096S 1) c1096tr.values = true := by
  decide +kernel
theorem c1096t_closed : every (GhostNGram.checkLocal c1096M c1096S 1) c1096t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c1096tl c1096tr (by decide +kernel) c1096tl_closed c1096tr_closed
noncomputable def c1096 : VerifiedNonhalting4 := ⟨c1096M,
  GhostNGram.check_neverHalts c1096M c1096S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1096t_closed)⟩
noncomputable def c1097M : Machine 4 := unpackMachine4 10662301217
noncomputable def c1097tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30dffc003103c7f3000c3c300cc3cf0
noncomputable def c1097tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33cf3e030cf323f34c320cc8c3e
noncomputable def c1097t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c1097tl c1097tr
noncomputable def c1097S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1097t⟩
theorem c1097tl_closed : every (GhostNGram.checkLocal c1097M c1097S 1) c1097tl.values = true := by
  decide +kernel
theorem c1097tr_closed : every (GhostNGram.checkLocal c1097M c1097S 1) c1097tr.values = true := by
  decide +kernel
theorem c1097t_closed : every (GhostNGram.checkLocal c1097M c1097S 1) c1097t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c1097tl c1097tr (by decide +kernel) c1097tl_closed c1097tr_closed
noncomputable def c1097 : VerifiedNonhalting4 := ⟨c1097M,
  GhostNGram.check_neverHalts c1097M c1097S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1097t_closed)⟩
noncomputable def c1098M : Machine 4 := unpackMachine4 11110301217
noncomputable def c1098tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3403103c7cf000c3c30fcc3ff0
noncomputable def c1098tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33cf3e03ccf323f34c320cc8c3e
noncomputable def c1098t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c1098tl c1098tr
noncomputable def c1098S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1098t⟩
theorem c1098tl_closed : every (GhostNGram.checkLocal c1098M c1098S 1) c1098tl.values = true := by
  decide +kernel
theorem c1098tr_closed : every (GhostNGram.checkLocal c1098M c1098S 1) c1098tr.values = true := by
  decide +kernel
theorem c1098t_closed : every (GhostNGram.checkLocal c1098M c1098S 1) c1098t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c1098tl c1098tr (by decide +kernel) c1098tl_closed c1098tr_closed
noncomputable def c1098 : VerifiedNonhalting4 := ⟨c1098M,
  GhostNGram.check_neverHalts c1098M c1098S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1098t_closed)⟩
noncomputable def c1099M : Machine 4 := unpackMachine4 11430301217
noncomputable def c1099tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccd00c40f10c37cf000c3c30fcc3ff0
noncomputable def c1099tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf3cf80f30fcc3f230c83323cc8c3e
noncomputable def c1099t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c1099tl c1099tr
noncomputable def c1099S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1099t⟩
theorem c1099tl_closed : every (GhostNGram.checkLocal c1099M c1099S 1) c1099tl.values = true := by
  decide +kernel
theorem c1099tr_closed : every (GhostNGram.checkLocal c1099M c1099S 1) c1099tr.values = true := by
  decide +kernel
theorem c1099t_closed : every (GhostNGram.checkLocal c1099M c1099S 1) c1099t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c1099tl c1099tr (by decide +kernel) c1099tl_closed c1099tr_closed
noncomputable def c1099 : VerifiedNonhalting4 := ⟨c1099M,
  GhostNGram.check_neverHalts c1099M c1099S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1099t_closed)⟩
noncomputable def c1100M : Machine 4 := unpackMachine4 11686301217
noncomputable def c1100tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc340c31003c40cf13f3c0f3f0000c0f0303c3c0fff0
noncomputable def c1100tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x333c333e0fcf803030ccc83f320c33433cd0ff34303e
noncomputable def c1100t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3853) c1100tl c1100tr
noncomputable def c1100S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 2 3 2 0xc0), c1100t⟩
theorem c1100tl_closed : every (GhostNGram.checkLocal c1100M c1100S 2) c1100tl.values = true := by
  decide +kernel
theorem c1100tr_closed : every (GhostNGram.checkLocal c1100M c1100S 2) c1100tr.values = true := by
  decide +kernel
theorem c1100t_closed : every (GhostNGram.checkLocal c1100M c1100S 2) c1100t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3853) c1100tl c1100tr (by decide +kernel) c1100tl_closed c1100tr_closed
noncomputable def c1100 : VerifiedNonhalting4 := ⟨c1100M,
  GhostNGram.check_neverHalts c1100M c1100S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1100t_closed)⟩
noncomputable def c1101M : Machine 4 := unpackMachine4 11942301217
noncomputable def c1101t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x33cf3e0c0cf323f34c3230f830d00c40f1f3c0030f0c3f30ffc0ccd
noncomputable def c1101S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1101t⟩
theorem c1101t_closed : every (GhostNGram.checkLocal c1101M c1101S 1) c1101t.values = true := by
  decide +kernel
noncomputable def c1101 : VerifiedNonhalting4 := ⟨c1101M,
  GhostNGram.check_neverHalts c1101M c1101S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1101t_closed)⟩
noncomputable def c1102M : Machine 4 := unpackMachine4 12326301217
noncomputable def c1102tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc3c3f3303fcc3ff303f0c3fc30000c0f030fc0c0f330
noncomputable def c1102tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30d0c3c43cf1030340c31fcfc3fff0000c400f1
noncomputable def c1102tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261360) c1102tll c1102tlr
noncomputable def c1102trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xccc8ffcd0c0c83c320f334fccd0fc3430cd3c334f3cd
noncomputable def c1102trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xccf3fcf803330033cfc3e0c0f8f03e0f0f8f33e
noncomputable def c1102tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16178) c1102trl c1102trr
noncomputable def c1102t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13069) c1102tl c1102tr
noncomputable def c1102S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c1102t⟩
theorem c1102tll_closed : every (GhostNGram.checkLocal c1102M c1102S 2) c1102tll.values = true := by
  decide +kernel
theorem c1102tlr_closed : every (GhostNGram.checkLocal c1102M c1102S 2) c1102tlr.values = true := by
  decide +kernel
theorem c1102tl_closed : every (GhostNGram.checkLocal c1102M c1102S 2) c1102tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261360) c1102tll c1102tlr (by decide +kernel) c1102tll_closed c1102tlr_closed
theorem c1102trl_closed : every (GhostNGram.checkLocal c1102M c1102S 2) c1102trl.values = true := by
  decide +kernel
theorem c1102trr_closed : every (GhostNGram.checkLocal c1102M c1102S 2) c1102trr.values = true := by
  decide +kernel
theorem c1102tr_closed : every (GhostNGram.checkLocal c1102M c1102S 2) c1102tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16178) c1102trl c1102trr (by decide +kernel) c1102trl_closed c1102trr_closed
theorem c1102t_closed : every (GhostNGram.checkLocal c1102M c1102S 2) c1102t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13069) c1102tl c1102tr (by decide +kernel) c1102tl_closed c1102tr_closed
noncomputable def c1102 : VerifiedNonhalting4 := ⟨c1102M,
  GhostNGram.check_neverHalts c1102M c1102S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1102t_closed)⟩
noncomputable def c1103M : Machine 4 := unpackMachine4 12646301217
noncomputable def c1103t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x33cf3e0cccf323f34c3230f830d00c40f1f3c0030f0c3f30ffc0ccd
noncomputable def c1103S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1103t⟩
theorem c1103t_closed : every (GhostNGram.checkLocal c1103M c1103S 1) c1103t.values = true := by
  decide +kernel
noncomputable def c1103 : VerifiedNonhalting4 := ⟨c1103M,
  GhostNGram.check_neverHalts c1103M c1103S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1103t_closed)⟩
noncomputable def c1104M : Machine 4 := unpackMachine4 12710301217
noncomputable def c1104tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccd00c40f10c37cf000c3c30fcc3ff0
noncomputable def c1104tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf3cf83330fcc3f230c8f3203c8c3e
noncomputable def c1104t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c1104tl c1104tr
noncomputable def c1104S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1104t⟩
theorem c1104tl_closed : every (GhostNGram.checkLocal c1104M c1104S 1) c1104tl.values = true := by
  decide +kernel
theorem c1104tr_closed : every (GhostNGram.checkLocal c1104M c1104S 1) c1104tr.values = true := by
  decide +kernel
theorem c1104t_closed : every (GhostNGram.checkLocal c1104M c1104S 1) c1104t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c1104tl c1104tr (by decide +kernel) c1104tl_closed c1104tr_closed
noncomputable def c1104 : VerifiedNonhalting4 := ⟨c1104M,
  GhostNGram.check_neverHalts c1104M c1104S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1104t_closed)⟩
noncomputable def c1105M : Machine 4 := unpackMachine4 16678301217
noncomputable def c1105t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xff30f8f3e30c8ccd3f34f3203c7ff000c7f3000c3c30f3c030d
noncomputable def c1105S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1105t⟩
theorem c1105t_closed : every (GhostNGram.checkLocal c1105M c1105S 1) c1105t.values = true := by
  decide +kernel
noncomputable def c1105 : VerifiedNonhalting4 := ⟨c1105M,
  GhostNGram.check_neverHalts c1105M c1105S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1105t_closed)⟩
noncomputable def c1106M : Machine 4 := unpackMachine4 18086301217
noncomputable def c1106tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfc0cb30cdcc0cbc30df0034030d0c337fc31030c4fc313c0c400303c0c3c031fc0c400f1
noncomputable def c1106tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xff3fc0cff3f3fcf0fffccffc0fffc3fff03ffc30f303ffc00ff3320c0f8f0033c30c333f
noncomputable def c1106t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13106) c1106tl c1106tr
noncomputable def c1106S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 6 3 2 0xfcfcc3f00), c1106t⟩
theorem c1106tl_closed : every (GhostNGram.checkLocal c1106M c1106S 2) c1106tl.values = true := by
  decide +kernel
theorem c1106tr_closed : every (GhostNGram.checkLocal c1106M c1106S 2) c1106tr.values = true := by
  decide +kernel
theorem c1106t_closed : every (GhostNGram.checkLocal c1106M c1106S 2) c1106t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13106) c1106tl c1106tr (by decide +kernel) c1106tl_closed c1106tr_closed
noncomputable def c1106 : VerifiedNonhalting4 := ⟨c1106M,
  GhostNGram.check_neverHalts c1106M c1106S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1106t_closed)⟩
noncomputable def c1107M : Machine 4 := unpackMachine4 18150301217
noncomputable def c1107tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf00c8333200c37c0cd0c334f331fccc4f030000c33030030c400f1
noncomputable def c1107tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf3fffcffc333ffc3fc0cff3c30ff0c3f00f8303efc00ff03f
noncomputable def c1107t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258290) c1107tl c1107tr
noncomputable def c1107S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 5 3 2 0x3f3c3f00), c1107t⟩
theorem c1107tl_closed : every (GhostNGram.checkLocal c1107M c1107S 2) c1107tl.values = true := by
  decide +kernel
theorem c1107tr_closed : every (GhostNGram.checkLocal c1107M c1107S 2) c1107tr.values = true := by
  decide +kernel
theorem c1107t_closed : every (GhostNGram.checkLocal c1107M c1107S 2) c1107t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258290) c1107tl c1107tr (by decide +kernel) c1107tl_closed c1107tr_closed
noncomputable def c1107 : VerifiedNonhalting4 := ⟨c1107M,
  GhostNGram.check_neverHalts c1107M c1107S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1107t_closed)⟩
noncomputable def c1108M : Machine 4 := unpackMachine4 18726301217
noncomputable def c1108tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x30cd0c0cbf00d0c034f00d00c340c31003c40031000c0f030fc0c4000d
noncomputable def c1108tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfc3fc0cff0ccfc00ff3c3fcf0f30c0fcf0330ccc8303efc0cff03f
noncomputable def c1108t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258098) c1108tl c1108tr
noncomputable def c1108S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xfcf0c0), c1108t⟩
theorem c1108tl_closed : every (GhostNGram.checkLocal c1108M c1108S 2) c1108tl.values = true := by
  decide +kernel
theorem c1108tr_closed : every (GhostNGram.checkLocal c1108M c1108S 2) c1108tr.values = true := by
  decide +kernel
theorem c1108t_closed : every (GhostNGram.checkLocal c1108M c1108S 2) c1108t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258098) c1108tl c1108tr (by decide +kernel) c1108tl_closed c1108tr_closed
noncomputable def c1108 : VerifiedNonhalting4 := ⟨c1108M,
  GhostNGram.check_neverHalts c1108M c1108S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1108t_closed)⟩
noncomputable def c1109M : Machine 4 := unpackMachine4 18790301217
noncomputable def c1109tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xbf6faf7bcd5bdbfbdef35edea000f0b40028003c2d8dea000f0b5bdbebdef350001ef78a040000f0e2810001af78a06f5580001800000000060005580001800000000ca040000078715
noncomputable def c1109tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x237eebdef5dedfbaf7bd74008ebdef5d8dfa3c6bd77b7e8f1af5dbb7baf7bd76fdb8078d5500223c6bd7411b8078d5500018d7bd140007bdef456f6e01e3556ede8f1af5d
noncomputable def c1109tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3288866877237) c1109tlll c1109tllr
noncomputable def c1109tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x2ed48000382edd20000e09bdbfbdef75eddbef7bdd411bfbdef75bf6fef7bdd411be35ef756f6f8d7bdd7b7efbdef5dbb7bef7bd7637efbdef5deddb8d7bdd6fdbe35ef75
noncomputable def c1109tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x2ebde9fa8debaf7a7ea37ae35e9faedea3c6a7e8002e35e9faedeb8d7a7ea37a80789eaedea01e27a800280789ba8dea000163bb7a800058eedea000e78a37a8f1a9fa
noncomputable def c1109tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 671090062) c1109tlrl c1109tlrr
noncomputable def c1109tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2411589469) c1109tll c1109tlr
noncomputable def c1109trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x3b7e8000b9fedda001fa9c0007bd389700003c4e25c0006bd3897bb7a0002e7dbdb8000483bf6e000120fb7afbde9fa000bef7a7ea37afbde9faedda000120efdb800068f
noncomputable def c1109trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x237eebdebcfedfbaf7af3fb7ee35ebcf00238d7af3e37ee35ebcf0023af7af3fb7e8078bcf8dfa3c6af3c0088078bcfbf6e001fa9fb7e8003bcf8dfa01e2f3fb7e8f1abcf
noncomputable def c1109trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1914347486887) c1109trll c1109trlr
noncomputable def c1109trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x1bdbebd3ed7bf6faf4fb5efdbe353ed7046f8d4fb5dbdbe353ed7046faf4fb5c11b8f13ed76f6e3c4fb5dbdb8073ed78dfbef7af3fb7efbdebcfbf6e01cfb5efdb8f13ed7
noncomputable def c1109trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x11bfbdeafbbf6fef7abec11bebdeafb046f8d7abeefdbe35eafbbf6faf7abeefdb8078aeb046e3c6abec11b8003ae36f6fef4fb5efdbfbd3ed7bf6e000eb8efdb8f1aafb
noncomputable def c1109trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 76231294679) c1109trrl c1109trrr
noncomputable def c1109tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2411588559) c1109trl c1109trr
noncomputable def c1109t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 4087445580282) c1109tl c1109tr
noncomputable def c1109S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x1ef7b5ef635e1e3401e00018000), (unpackWindows 12 3 5 0xedfb1bf6ededfb76f6e08dfb7ac6f50023dbb40028000), c1109t⟩
theorem c1109tlll_closed : every (GhostNGram.checkLocal c1109M c1109S 2) c1109tlll.values = true := by
  decide +kernel
theorem c1109tllr_closed : every (GhostNGram.checkLocal c1109M c1109S 2) c1109tllr.values = true := by
  decide +kernel
theorem c1109tll_closed : every (GhostNGram.checkLocal c1109M c1109S 2) c1109tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3288866877237) c1109tlll c1109tllr (by decide +kernel) c1109tlll_closed c1109tllr_closed
theorem c1109tlrl_closed : every (GhostNGram.checkLocal c1109M c1109S 2) c1109tlrl.values = true := by
  decide +kernel
theorem c1109tlrr_closed : every (GhostNGram.checkLocal c1109M c1109S 2) c1109tlrr.values = true := by
  decide +kernel
theorem c1109tlr_closed : every (GhostNGram.checkLocal c1109M c1109S 2) c1109tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 671090062) c1109tlrl c1109tlrr (by decide +kernel) c1109tlrl_closed c1109tlrr_closed
theorem c1109tl_closed : every (GhostNGram.checkLocal c1109M c1109S 2) c1109tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2411589469) c1109tll c1109tlr (by decide +kernel) c1109tll_closed c1109tlr_closed
theorem c1109trll_closed : every (GhostNGram.checkLocal c1109M c1109S 2) c1109trll.values = true := by
  decide +kernel
theorem c1109trlr_closed : every (GhostNGram.checkLocal c1109M c1109S 2) c1109trlr.values = true := by
  decide +kernel
theorem c1109trl_closed : every (GhostNGram.checkLocal c1109M c1109S 2) c1109trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1914347486887) c1109trll c1109trlr (by decide +kernel) c1109trll_closed c1109trlr_closed
theorem c1109trrl_closed : every (GhostNGram.checkLocal c1109M c1109S 2) c1109trrl.values = true := by
  decide +kernel
theorem c1109trrr_closed : every (GhostNGram.checkLocal c1109M c1109S 2) c1109trrr.values = true := by
  decide +kernel
theorem c1109trr_closed : every (GhostNGram.checkLocal c1109M c1109S 2) c1109trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 76231294679) c1109trrl c1109trrr (by decide +kernel) c1109trrl_closed c1109trrr_closed
theorem c1109tr_closed : every (GhostNGram.checkLocal c1109M c1109S 2) c1109tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2411588559) c1109trl c1109trr (by decide +kernel) c1109trl_closed c1109trr_closed
theorem c1109t_closed : every (GhostNGram.checkLocal c1109M c1109S 2) c1109t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 4087445580282) c1109tl c1109tr (by decide +kernel) c1109tl_closed c1109tr_closed
noncomputable def c1109 : VerifiedNonhalting4 := ⟨c1109M,
  GhostNGram.check_neverHalts c1109M c1109S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1109t_closed)⟩
noncomputable def c1110M : Machine 4 := unpackMachine4 20518301297
noncomputable def c1110tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xff100c34fccc030c400f13f3c003f0000c0f0303c3c0f0cc
noncomputable def c1110tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33ffc03ff0cffcf3f0fcc8303e0c33433cd0ccc833fe
noncomputable def c1110t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3853) c1110tl c1110tr
noncomputable def c1110S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30fc300), (unpackWindows 3 3 2 0xf0c0), c1110t⟩
theorem c1110tl_closed : every (GhostNGram.checkLocal c1110M c1110S 2) c1110tl.values = true := by
  decide +kernel
theorem c1110tr_closed : every (GhostNGram.checkLocal c1110M c1110S 2) c1110tr.values = true := by
  decide +kernel
theorem c1110t_closed : every (GhostNGram.checkLocal c1110M c1110S 2) c1110t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3853) c1110tl c1110tr (by decide +kernel) c1110tl_closed c1110tr_closed
noncomputable def c1110 : VerifiedNonhalting4 := ⟨c1110M,
  GhostNGram.check_neverHalts c1110M c1110S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1110t_closed)⟩
noncomputable def c1111M : Machine 4 := unpackMachine4 20518301377
noncomputable def c1111tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fcc00c7c0cfc33cccf3c03f000c3c30fcc3ff0
noncomputable def c1111tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffe03fcc3e3cf8cfe3f34c320fc430d3334f32
noncomputable def c1111t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c1111tl c1111tr
noncomputable def c1111S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1111t⟩
theorem c1111tl_closed : every (GhostNGram.checkLocal c1111M c1111S 1) c1111tl.values = true := by
  decide +kernel
theorem c1111tr_closed : every (GhostNGram.checkLocal c1111M c1111S 1) c1111tr.values = true := by
  decide +kernel
theorem c1111t_closed : every (GhostNGram.checkLocal c1111M c1111S 1) c1111t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c1111tl c1111tr (by decide +kernel) c1111tl_closed c1111tr_closed
noncomputable def c1111 : VerifiedNonhalting4 := ⟨c1111M,
  GhostNGram.check_neverHalts c1111M c1111S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1111t_closed)⟩
noncomputable def c1112M : Machine 4 := unpackMachine4 20518301497
noncomputable def c1112t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x33fff03ffccfc303e0c33433320cff80ff1030c400f13c3f000303c0c003f03f3f0030d
noncomputable def c1112S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xfcc3300), (unpackWindows 3 3 2 0xf0c0), c1112t⟩
theorem c1112t_closed : every (GhostNGram.checkLocal c1112M c1112S 2) c1112t.values = true := by
  decide +kernel
noncomputable def c1112 : VerifiedNonhalting4 := ⟨c1112M,
  GhostNGram.check_neverHalts c1112M c1112S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1112t_closed)⟩
noncomputable def c1113M : Machine 4 := unpackMachine4 20518301577
noncomputable def c1113tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffc00c7c3cfcf3cfcf3c03f000c3c30fcc3ff0
noncomputable def c1113tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffe03fcc3e3cf8cfe3f34c320fc430d3334f32
noncomputable def c1113t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c1113tl c1113tr
noncomputable def c1113S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1113t⟩
theorem c1113tl_closed : every (GhostNGram.checkLocal c1113M c1113S 1) c1113tl.values = true := by
  decide +kernel
theorem c1113tr_closed : every (GhostNGram.checkLocal c1113M c1113S 1) c1113tr.values = true := by
  decide +kernel
theorem c1113t_closed : every (GhostNGram.checkLocal c1113M c1113S 1) c1113t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c1113tl c1113tr (by decide +kernel) c1113tl_closed c1113tr_closed
noncomputable def c1113 : VerifiedNonhalting4 := ⟨c1113M,
  GhostNGram.check_neverHalts c1113M c1113S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1113t_closed)⟩
noncomputable def c1114M : Machine 4 := unpackMachine4 23206301217
noncomputable def c1114tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcd333433103c430df3c3ff000c3c30fcc0031
noncomputable def c1114tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff0ffcc3e3cf83c333c83f23f34c323cc8ff2
noncomputable def c1114t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c1114tl c1114tr
noncomputable def c1114S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1114t⟩
theorem c1114tl_closed : every (GhostNGram.checkLocal c1114M c1114S 1) c1114tl.values = true := by
  decide +kernel
theorem c1114tr_closed : every (GhostNGram.checkLocal c1114M c1114S 1) c1114tr.values = true := by
  decide +kernel
theorem c1114t_closed : every (GhostNGram.checkLocal c1114M c1114S 1) c1114t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c1114tl c1114tr (by decide +kernel) c1114tl_closed c1114tr_closed
noncomputable def c1114 : VerifiedNonhalting4 := ⟨c1114M,
  GhostNGram.check_neverHalts c1114M c1114S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1114t_closed)⟩
noncomputable def c1115M : Machine 4 := unpackMachine4 23334301217
noncomputable def c1115tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccd00c40f10c37cf000c3c30fcc3ff0
noncomputable def c1115tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffc3c303fcc3e30c8f320fc8f3e
noncomputable def c1115t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c1115tl c1115tr
noncomputable def c1115S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1115t⟩
theorem c1115tl_closed : every (GhostNGram.checkLocal c1115M c1115S 1) c1115tl.values = true := by
  decide +kernel
theorem c1115tr_closed : every (GhostNGram.checkLocal c1115M c1115S 1) c1115tr.values = true := by
  decide +kernel
theorem c1115t_closed : every (GhostNGram.checkLocal c1115M c1115S 1) c1115t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c1115tl c1115tr (by decide +kernel) c1115tl_closed c1115tr_closed
noncomputable def c1115 : VerifiedNonhalting4 := ⟨c1115M,
  GhostNGram.check_neverHalts c1115M c1115S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1115t_closed)⟩
noncomputable def c1116M : Machine 4 := unpackMachine4 23462301217
noncomputable def c1116tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30dffc003103c7f3000c3c300cc3cf0
noncomputable def c1116tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcf3e0f0c3f23f34c323cc8c3e
noncomputable def c1116t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c1116tl c1116tr
noncomputable def c1116S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1116t⟩
theorem c1116tl_closed : every (GhostNGram.checkLocal c1116M c1116S 1) c1116tl.values = true := by
  decide +kernel
theorem c1116tr_closed : every (GhostNGram.checkLocal c1116M c1116S 1) c1116tr.values = true := by
  decide +kernel
theorem c1116t_closed : every (GhostNGram.checkLocal c1116M c1116S 1) c1116t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c1116tl c1116tr (by decide +kernel) c1116tl_closed c1116tr_closed
noncomputable def c1116 : VerifiedNonhalting4 := ⟨c1116M,
  GhostNGram.check_neverHalts c1116M c1116S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1116t_closed)⟩
noncomputable def c1117M : Machine 4 := unpackMachine4 23526301217
noncomputable def c1117tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x333433103c430df3c3ff000c3c30fcc0031
noncomputable def c1117tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffcf3e0f0c0ff0fc8ff230c8f3233c8c3e
noncomputable def c1117t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c1117tl c1117tr
noncomputable def c1117S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1117t⟩
theorem c1117tl_closed : every (GhostNGram.checkLocal c1117M c1117S 1) c1117tl.values = true := by
  decide +kernel
theorem c1117tr_closed : every (GhostNGram.checkLocal c1117M c1117S 1) c1117tr.values = true := by
  decide +kernel
theorem c1117t_closed : every (GhostNGram.checkLocal c1117M c1117S 1) c1117t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c1117tl c1117tr (by decide +kernel) c1117tl_closed c1117tr_closed
noncomputable def c1117 : VerifiedNonhalting4 := ⟨c1117M,
  GhostNGram.check_neverHalts c1117M c1117S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1117t_closed)⟩
noncomputable def c1118M : Machine 4 := unpackMachine4 23590301217
noncomputable def c1118tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccd00c40f10c37cf000c3c30fcc3ff0
noncomputable def c1118tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff3cf80c30f0c3f230c83323cc8c3e
noncomputable def c1118t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c1118tl c1118tr
noncomputable def c1118S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1118t⟩
theorem c1118tl_closed : every (GhostNGram.checkLocal c1118M c1118S 1) c1118tl.values = true := by
  decide +kernel
theorem c1118tr_closed : every (GhostNGram.checkLocal c1118M c1118S 1) c1118tr.values = true := by
  decide +kernel
theorem c1118t_closed : every (GhostNGram.checkLocal c1118M c1118S 1) c1118t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c1118tl c1118tr (by decide +kernel) c1118tl_closed c1118tr_closed
noncomputable def c1118 : VerifiedNonhalting4 := ⟨c1118M,
  GhostNGram.check_neverHalts c1118M c1118S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1118t_closed)⟩
noncomputable def c1119M : Machine 4 := unpackMachine4 23654301217
noncomputable def c1119tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccd00c40f10c37cf000c3c30fcc3ff0
noncomputable def c1119tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff000c3030f0cc3e30c8f320fc8f3e
noncomputable def c1119t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c1119tl c1119tr
noncomputable def c1119S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1119t⟩
theorem c1119tl_closed : every (GhostNGram.checkLocal c1119M c1119S 1) c1119tl.values = true := by
  decide +kernel
theorem c1119tr_closed : every (GhostNGram.checkLocal c1119M c1119S 1) c1119tr.values = true := by
  decide +kernel
theorem c1119t_closed : every (GhostNGram.checkLocal c1119M c1119S 1) c1119t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c1119tl c1119tr (by decide +kernel) c1119tl_closed c1119tr_closed
noncomputable def c1119 : VerifiedNonhalting4 := ⟨c1119M,
  GhostNGram.check_neverHalts c1119M c1119S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1119t_closed)⟩
noncomputable def c1120M : Machine 4 := unpackMachine4 23846301217
noncomputable def c1120tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3403103c7cf000c3c30fcc3ff0
noncomputable def c1120tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcf3e0fcc3f23f34c323cc8c3e
noncomputable def c1120t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c1120tl c1120tr
noncomputable def c1120S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1120t⟩
theorem c1120tl_closed : every (GhostNGram.checkLocal c1120M c1120S 1) c1120tl.values = true := by
  decide +kernel
theorem c1120tr_closed : every (GhostNGram.checkLocal c1120M c1120S 1) c1120tr.values = true := by
  decide +kernel
theorem c1120t_closed : every (GhostNGram.checkLocal c1120M c1120S 1) c1120t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c1120tl c1120tr (by decide +kernel) c1120tl_closed c1120tr_closed
noncomputable def c1120 : VerifiedNonhalting4 := ⟨c1120M,
  GhostNGram.check_neverHalts c1120M c1120S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1120t_closed)⟩
noncomputable def c1121M : Machine 4 := unpackMachine4 24230301217
noncomputable def c1121tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3403103c7cf000c3c30fcc3ff0
noncomputable def c1121tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcf3e0fcc3f23f34c323cc8c3e
noncomputable def c1121t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c1121tl c1121tr
noncomputable def c1121S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1121t⟩
theorem c1121tl_closed : every (GhostNGram.checkLocal c1121M c1121S 1) c1121tl.values = true := by
  decide +kernel
theorem c1121tr_closed : every (GhostNGram.checkLocal c1121M c1121S 1) c1121tr.values = true := by
  decide +kernel
theorem c1121t_closed : every (GhostNGram.checkLocal c1121M c1121S 1) c1121t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c1121tl c1121tr (by decide +kernel) c1121tl_closed c1121tr_closed
noncomputable def c1121 : VerifiedNonhalting4 := ⟨c1121M,
  GhostNGram.check_neverHalts c1121M c1121S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1121t_closed)⟩
noncomputable def c1122M : Machine 4 := unpackMachine4 24294301217
noncomputable def c1122tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3403103c7cf000c3c30fcc3ff0
noncomputable def c1122tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcf3e0fcc3f23f34c323cc8c3e
noncomputable def c1122t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c1122tl c1122tr
noncomputable def c1122S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1122t⟩
theorem c1122tl_closed : every (GhostNGram.checkLocal c1122M c1122S 1) c1122tl.values = true := by
  decide +kernel
theorem c1122tr_closed : every (GhostNGram.checkLocal c1122M c1122S 1) c1122tr.values = true := by
  decide +kernel
theorem c1122t_closed : every (GhostNGram.checkLocal c1122M c1122S 1) c1122t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c1122tl c1122tr (by decide +kernel) c1122tl_closed c1122tr_closed
noncomputable def c1122 : VerifiedNonhalting4 := ⟨c1122M,
  GhostNGram.check_neverHalts c1122M c1122S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1122t_closed)⟩
noncomputable def c1123M : Machine 4 := unpackMachine4 24742301217
noncomputable def c1123tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c7ff000c7f3000c3c300cc3cf0
noncomputable def c1123tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcf3e0f0cf323334fcd30c8c3e
noncomputable def c1123t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 781) c1123tl c1123tr
noncomputable def c1123S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1123t⟩
theorem c1123tl_closed : every (GhostNGram.checkLocal c1123M c1123S 1) c1123tl.values = true := by
  decide +kernel
theorem c1123tr_closed : every (GhostNGram.checkLocal c1123M c1123S 1) c1123tr.values = true := by
  decide +kernel
theorem c1123t_closed : every (GhostNGram.checkLocal c1123M c1123S 1) c1123t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 781) c1123tl c1123tr (by decide +kernel) c1123tl_closed c1123tr_closed
noncomputable def c1123 : VerifiedNonhalting4 := ⟨c1123M,
  GhostNGram.check_neverHalts c1123M c1123S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1123t_closed)⟩
noncomputable def c1124M : Machine 4 := unpackMachine4 25510301217
noncomputable def c1124tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3403103c7cf000c3c30fcc3ff0
noncomputable def c1124tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcf3e0fcc3f23f34c323cc8c3e
noncomputable def c1124t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c1124tl c1124tr
noncomputable def c1124S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1124t⟩
theorem c1124tl_closed : every (GhostNGram.checkLocal c1124M c1124S 1) c1124tl.values = true := by
  decide +kernel
theorem c1124tr_closed : every (GhostNGram.checkLocal c1124M c1124S 1) c1124tr.values = true := by
  decide +kernel
theorem c1124t_closed : every (GhostNGram.checkLocal c1124M c1124S 1) c1124t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c1124tl c1124tr (by decide +kernel) c1124tl_closed c1124tr_closed
noncomputable def c1124 : VerifiedNonhalting4 := ⟨c1124M,
  GhostNGram.check_neverHalts c1124M c1124S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1124t_closed)⟩
noncomputable def c1125M : Machine 4 := unpackMachine4 1315429297
noncomputable def c1125tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3ffc7fff1f03c7f0cc003c40ff1f0fc330f000fc0f030000c300300c3c0f0cc
noncomputable def c1125tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f3fef003fc33ecc0f8033e0cff8ff02ffc0bc3cdcc33403cd03c08303e
noncomputable def c1125t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12493) c1125tl c1125tr
noncomputable def c1125S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0xfcfcc3f00), c1125t⟩
theorem c1125tl_closed : every (GhostNGram.checkLocal c1125M c1125S 2) c1125tl.values = true := by
  decide +kernel
theorem c1125tr_closed : every (GhostNGram.checkLocal c1125M c1125S 2) c1125tr.values = true := by
  decide +kernel
theorem c1125t_closed : every (GhostNGram.checkLocal c1125M c1125S 2) c1125t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12493) c1125tl c1125tr (by decide +kernel) c1125tl_closed c1125tr_closed
noncomputable def c1125 : VerifiedNonhalting4 := ⟨c1125M,
  GhostNGram.check_neverHalts c1125M c1125S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1125t_closed)⟩
noncomputable def c1126M : Machine 4 := unpackMachine4 2595429297
noncomputable def c1126tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x1a898003ae0000c01d6b800098003ae06dda000d15117680754547166000eb8117680001806a340002aa0056800018000000000601c5300001802dda00006001768003454
noncomputable def c1126tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x5da3ad6f051768eb5bc1000a000f0d5c5b8003c356a2e000f0d5a87000050d438a000ee65a87000028143a601d6b81a8d0eb5ae00000000ca040000eb5b99
noncomputable def c1126tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3219078470368) c1126tll c1126tlr
noncomputable def c1126trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x1e2659a870eb899600003ae0c08002800068e716e0001a3aed40015be9bb515ad6fa6ed40075c4d000001d71350e28075c4d6a1c3ad71350e28000302
noncomputable def c1126trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xbb500001c3eed400037576a2e3ad5b590e280789debb5001e2779a8b80006d6002e01d5b5aed4000ad3a45da3ae2089b768eb8822bb515ae34eaedb80756d6
noncomputable def c1126tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 100544514082) c1126trl c1126trr
noncomputable def c1126t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1887250897857) c1126tl c1126tr
noncomputable def c1126S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x1d6a01d40018000), (unpackWindows 12 3 5 0xbb6ed45dc5b80176a1cdbb517682edbb5087140028000), c1126t⟩
theorem c1126tll_closed : every (GhostNGram.checkLocal c1126M c1126S 2) c1126tll.values = true := by
  decide +kernel
theorem c1126tlr_closed : every (GhostNGram.checkLocal c1126M c1126S 2) c1126tlr.values = true := by
  decide +kernel
theorem c1126tl_closed : every (GhostNGram.checkLocal c1126M c1126S 2) c1126tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3219078470368) c1126tll c1126tlr (by decide +kernel) c1126tll_closed c1126tlr_closed
theorem c1126trl_closed : every (GhostNGram.checkLocal c1126M c1126S 2) c1126trl.values = true := by
  decide +kernel
theorem c1126trr_closed : every (GhostNGram.checkLocal c1126M c1126S 2) c1126trr.values = true := by
  decide +kernel
theorem c1126tr_closed : every (GhostNGram.checkLocal c1126M c1126S 2) c1126tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 100544514082) c1126trl c1126trr (by decide +kernel) c1126trl_closed c1126trr_closed
theorem c1126t_closed : every (GhostNGram.checkLocal c1126M c1126S 2) c1126t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1887250897857) c1126tl c1126tr (by decide +kernel) c1126tl_closed c1126tr_closed
noncomputable def c1126 : VerifiedNonhalting4 := ⟨c1126M,
  GhostNGram.check_neverHalts c1126M c1126S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1126t_closed)⟩
noncomputable def c1127M : Machine 4 := unpackMachine4 3875429297
noncomputable def c1127tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c33303f0f0fc330f0000c0f0300c3c003f0
noncomputable def c1127tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc334fff1fffc70ff1003c700f103fc7cff1
noncomputable def c1127tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258252) c1127tll c1127tlr
noncomputable def c1127trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3fc0b0f02f3c0b000200f3703cdf0f340f02
noncomputable def c1127trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf003f33fefcffbc33e0c0f8033ec0cf833fe
noncomputable def c1127tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261890) c1127trl c1127trr
noncomputable def c1127t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209101) c1127tl c1127tr
noncomputable def c1127S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0x3f3f30fcc00), c1127t⟩
theorem c1127tll_closed : every (GhostNGram.checkLocal c1127M c1127S 2) c1127tll.values = true := by
  decide +kernel
theorem c1127tlr_closed : every (GhostNGram.checkLocal c1127M c1127S 2) c1127tlr.values = true := by
  decide +kernel
theorem c1127tl_closed : every (GhostNGram.checkLocal c1127M c1127S 2) c1127tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258252) c1127tll c1127tlr (by decide +kernel) c1127tll_closed c1127tlr_closed
theorem c1127trl_closed : every (GhostNGram.checkLocal c1127M c1127S 2) c1127trl.values = true := by
  decide +kernel
theorem c1127trr_closed : every (GhostNGram.checkLocal c1127M c1127S 2) c1127trr.values = true := by
  decide +kernel
theorem c1127tr_closed : every (GhostNGram.checkLocal c1127M c1127S 2) c1127tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261890) c1127trl c1127trr (by decide +kernel) c1127trl_closed c1127trr_closed
theorem c1127t_closed : every (GhostNGram.checkLocal c1127M c1127S 2) c1127t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209101) c1127tl c1127tr (by decide +kernel) c1127tl_closed c1127tr_closed
noncomputable def c1127 : VerifiedNonhalting4 := ⟨c1127M,
  GhostNGram.check_neverHalts c1127M c1127S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1127t_closed)⟩
noncomputable def c1128M : Machine 4 := unpackMachine4 7715429297
noncomputable def c1128t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcffbc00f0c0f803cd03c08033e03fc4f0cc003c430f0000c0f03000fc030cd
noncomputable def c1128S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0xf0c0), c1128t⟩
theorem c1128t_closed : every (GhostNGram.checkLocal c1128M c1128S 2) c1128t.values = true := by
  decide +kernel
noncomputable def c1128 : VerifiedNonhalting4 := ⟨c1128M,
  GhostNGram.check_neverHalts c1128M c1128S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1128t_closed)⟩
noncomputable def c1129M : Machine 4 := unpackMachine4 10275429297
noncomputable def c1129tlll : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 11 0x5db8f3707e16e3cdc001836e35065f003b1b0fbc00ec6c7e40004ca2f900013280000000c0052400030065f0000c0003400db40
noncomputable def c1129tllr : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 10 0xbe40dba700f9e3ce3a86778f38ea1f9036e9c03e70db8ea19dc36e3a8017ce3cdc1f8738f370be1ce3cdc001a3ce3a8
noncomputable def c1129tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 204106953584) c1129tlll c1129tllr
noncomputable def c1129tlrl : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 10 0xce33c66f8400dbd00000031404001b8cf1965fce3b330fbf38ecccbe48f3a70197db8eccc3ef6e3b331f8400dbd0
noncomputable def c1129tlrr : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 10 0x3ef013664597e3cea853ef8f3aa1597c04d991bd9003d1f597c36ea850000db50d40023cea5d7d9003d1f4fbc36ea85
noncomputable def c1129tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 335597605) c1129tlrl c1129tlrr
noncomputable def c1129tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 135597451712) c1129tll c1129tlr
noncomputable def c1129trll : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 11 0x1b50602000cea180af65b8dcdd7d9ce37376f6738dcdd00f6e3727403f38dc9d3ef6e9664597f3a59913efce96645f65b8dcdd
noncomputable def c1129trlr : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 10 0xbd96eaddf997c3d21663ef0f48599f65bab77ebd90007d3997e3721660000d0345800237173e7d90007d38fbe372166
noncomputable def c1129trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 335546638) c1129trll c1129trlr
noncomputable def c1129trrl : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 10 0x65f6f092caf663cdfa665f00a92c8fbc02a4b27d90db7e9af6436dfa6bd9ceaddf803c36ef8e00f8f3be39f663cdfa6
noncomputable def c1129trrr : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 10 0xbec8f3c23dfb036f08fbec0dbc23dfb23cf08f00fcea9ef9fb0000a0f65fcf092c8fbf3c24b200f6ea9efafb0000a0f
noncomputable def c1129trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 67607733426) c1129trrl c1129trrr
noncomputable def c1129tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 134875887486) c1129trl c1129trr
noncomputable def c1129t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 109483547025) c1129tl c1129tr
noncomputable def c1129S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 2 6 0x8f3ce36e30db003000), (unpackWindows 7 2 6 0x3ef65fbd97d900f005000), c1129t⟩
theorem c1129tlll_closed : every (GhostNGram.checkLocal c1129M c1129S 1) c1129tlll.values = true := by
  decide +kernel
theorem c1129tllr_closed : every (GhostNGram.checkLocal c1129M c1129S 1) c1129tllr.values = true := by
  decide +kernel
theorem c1129tll_closed : every (GhostNGram.checkLocal c1129M c1129S 1) c1129tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 204106953584) c1129tlll c1129tllr (by decide +kernel) c1129tlll_closed c1129tllr_closed
theorem c1129tlrl_closed : every (GhostNGram.checkLocal c1129M c1129S 1) c1129tlrl.values = true := by
  decide +kernel
theorem c1129tlrr_closed : every (GhostNGram.checkLocal c1129M c1129S 1) c1129tlrr.values = true := by
  decide +kernel
theorem c1129tlr_closed : every (GhostNGram.checkLocal c1129M c1129S 1) c1129tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 335597605) c1129tlrl c1129tlrr (by decide +kernel) c1129tlrl_closed c1129tlrr_closed
theorem c1129tl_closed : every (GhostNGram.checkLocal c1129M c1129S 1) c1129tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 135597451712) c1129tll c1129tlr (by decide +kernel) c1129tll_closed c1129tlr_closed
theorem c1129trll_closed : every (GhostNGram.checkLocal c1129M c1129S 1) c1129trll.values = true := by
  decide +kernel
theorem c1129trlr_closed : every (GhostNGram.checkLocal c1129M c1129S 1) c1129trlr.values = true := by
  decide +kernel
theorem c1129trl_closed : every (GhostNGram.checkLocal c1129M c1129S 1) c1129trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 335546638) c1129trll c1129trlr (by decide +kernel) c1129trll_closed c1129trlr_closed
theorem c1129trrl_closed : every (GhostNGram.checkLocal c1129M c1129S 1) c1129trrl.values = true := by
  decide +kernel
theorem c1129trrr_closed : every (GhostNGram.checkLocal c1129M c1129S 1) c1129trrr.values = true := by
  decide +kernel
theorem c1129trr_closed : every (GhostNGram.checkLocal c1129M c1129S 1) c1129trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 67607733426) c1129trrl c1129trrr (by decide +kernel) c1129trrl_closed c1129trrr_closed
theorem c1129tr_closed : every (GhostNGram.checkLocal c1129M c1129S 1) c1129tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 134875887486) c1129trl c1129trr (by decide +kernel) c1129trl_closed c1129trr_closed
theorem c1129t_closed : every (GhostNGram.checkLocal c1129M c1129S 1) c1129t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 109483547025) c1129tl c1129tr (by decide +kernel) c1129tl_closed c1129tr_closed
noncomputable def c1129 : VerifiedNonhalting4 := ⟨c1129M,
  GhostNGram.check_neverHalts c1129M c1129S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1129t_closed)⟩
noncomputable def c1130M : Machine 4 := unpackMachine4 15395429297
noncomputable def c1130tll : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 14 0x6ddb000075ae06a1f300075ae00000600075ae00001300003ae043cb300003ae005db000075ae0bb6ed00003454bb51b00003aa8002ed00003454000ad00000180000000000018043ca600000180796ed00000180bb6ed00eb5454
noncomputable def c1130tlr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 14 0x75c4d6a1e500075c4d002edad6b5bc1002ed00eb5bc1bb6ed00eb5bc1bb6edad6b5bc10000500003c356a1e500003b990000000eb5b99bb50f0000028105db01d6b5ae06ddb01d6b5ae0000000000328143cb700003c35
noncomputable def c1130tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 3295352327985888) c1130tll c1130tlr
noncomputable def c1130trl : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 14 0xbb6ed00eb8822002edad6b8822bb50f00eb899643cb70000068e0000000078996002ed00eb88220000000eb83026dda81d6b5c6d6a1e5000003026dda800075c6dbb50f0000355505da800075c6d05da81d6b5c6d000050000068e
noncomputable def c1130trr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 13 0x6dda80000078f6dda8000757d76a1e5000789de05db71d6b56d66ddb71d6b56d605da80000078f00017000756d605db7000756d605da81d6b8dbe05da80006adbe6dda80006adbe6dda81d6b8dbe6ddb7000756d6
noncomputable def c1130tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 3297356676827170) c1130trl c1130trr
noncomputable def c1130t : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 3295300788378701) c1130tl c1130tr
noncomputable def c1130S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 4 5 0x1d6b500eb5000750000300000), (unpackWindows 12 4 5 0x6ddb705db743cb700017bb50fbb6ed002ed6dda805da86a1e50000500000), c1130t⟩
theorem c1130tll_closed : every (GhostNGram.checkLocal c1130M c1130S 3) c1130tll.values = true := by
  decide +kernel
theorem c1130tlr_closed : every (GhostNGram.checkLocal c1130M c1130S 3) c1130tlr.values = true := by
  decide +kernel
theorem c1130tl_closed : every (GhostNGram.checkLocal c1130M c1130S 3) c1130tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 3295352327985888) c1130tll c1130tlr (by decide +kernel) c1130tll_closed c1130tlr_closed
theorem c1130trl_closed : every (GhostNGram.checkLocal c1130M c1130S 3) c1130trl.values = true := by
  decide +kernel
theorem c1130trr_closed : every (GhostNGram.checkLocal c1130M c1130S 3) c1130trr.values = true := by
  decide +kernel
theorem c1130tr_closed : every (GhostNGram.checkLocal c1130M c1130S 3) c1130tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 3297356676827170) c1130trl c1130trr (by decide +kernel) c1130trl_closed c1130trr_closed
theorem c1130t_closed : every (GhostNGram.checkLocal c1130M c1130S 3) c1130t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 3295300788378701) c1130tl c1130tr (by decide +kernel) c1130tl_closed c1130tr_closed
noncomputable def c1130 : VerifiedNonhalting4 := ⟨c1130M,
  GhostNGram.check_neverHalts c1130M c1130S 3
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1130t_closed)⟩
noncomputable def c1131M : Machine 4 := unpackMachine4 16675429297
noncomputable def c1131tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x10d880039d85a32000e761755800344c5d5601cd13000880039d843560000601b558000180000000006010d3000018001560000600155800344c
noncomputable def c1131tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x1558e73ab95d5639ceae40028003b2d5a1a000ecb50da8003b2d0000000ca056868003a99aadc01ce76168c80739d8aadc39ce7600000e73a99
noncomputable def c1131tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 805779928) c1131tll c1131tlr
noncomputable def c1131trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x10da800058e000001da2580000e76302000a0001639686800058eaad001ced96ab40e73b655d5739ceae40000073b455a1a01ced156868000302
noncomputable def c1131trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2ab4000068faad0000db3eaba80735ceaaea39cd73968680768d6aad001db2daab40e76cb65d5639d9c88155ce767225d5739d9c8800a80735ce
noncomputable def c1131tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 91685873442) c1131trl c1131trr
noncomputable def c1131t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 91752970937) c1131tl c1131tr
noncomputable def c1131S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x1ce601cc0018000), (unpackWindows 9 3 5 0x21b5aaea0055686aeab055755a00028000), c1131t⟩
theorem c1131tll_closed : every (GhostNGram.checkLocal c1131M c1131S 2) c1131tll.values = true := by
  decide +kernel
theorem c1131tlr_closed : every (GhostNGram.checkLocal c1131M c1131S 2) c1131tlr.values = true := by
  decide +kernel
theorem c1131tl_closed : every (GhostNGram.checkLocal c1131M c1131S 2) c1131tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 805779928) c1131tll c1131tlr (by decide +kernel) c1131tll_closed c1131tlr_closed
theorem c1131trl_closed : every (GhostNGram.checkLocal c1131M c1131S 2) c1131trl.values = true := by
  decide +kernel
theorem c1131trr_closed : every (GhostNGram.checkLocal c1131M c1131S 2) c1131trr.values = true := by
  decide +kernel
theorem c1131tr_closed : every (GhostNGram.checkLocal c1131M c1131S 2) c1131tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 91685873442) c1131trl c1131trr (by decide +kernel) c1131trl_closed c1131trr_closed
theorem c1131t_closed : every (GhostNGram.checkLocal c1131M c1131S 2) c1131t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 91752970937) c1131tl c1131tr (by decide +kernel) c1131tl_closed c1131tr_closed
noncomputable def c1131 : VerifiedNonhalting4 := ⟨c1131M,
  GhostNGram.check_neverHalts c1131M c1131S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1131t_closed)⟩
noncomputable def c1132M : Machine 4 := unpackMachine4 20515429297
noncomputable def c1132tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xff13ff3000f13c3303ff03ffc0f3cc3cfc003f00cfc030f0000c0f0303c3c00ff0
noncomputable def c1132tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf0fffcffff00fc33fe0fffbc0ff00cf80f020c0f80fcd00f3433cd0ff340f3e
noncomputable def c1132t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12493) c1132tl c1132tr
noncomputable def c1132S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c1132t⟩
theorem c1132tl_closed : every (GhostNGram.checkLocal c1132M c1132S 2) c1132tl.values = true := by
  decide +kernel
theorem c1132tr_closed : every (GhostNGram.checkLocal c1132M c1132S 2) c1132tr.values = true := by
  decide +kernel
theorem c1132t_closed : every (GhostNGram.checkLocal c1132M c1132S 2) c1132t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12493) c1132tl c1132tr (by decide +kernel) c1132tl_closed c1132tr_closed
noncomputable def c1132 : VerifiedNonhalting4 := ⟨c1132M,
  GhostNGram.check_neverHalts c1132M c1132S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1132t_closed)⟩
noncomputable def c1133M : Machine 4 := unpackMachine4 21795429297
noncomputable def c1133tlll : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 9 0x2b6400f7783f1003b9b005f597570017de5d5c003400db400000000c005240003009d30000c0001836e550
noncomputable def c1133tllr : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 9 0xfc7796ed49ebd65bb50fc7596ed49ebde5bb50fa43de5889e19759620fa65d65889e10f7962001a5d65b0
noncomputable def c1133tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 212131182456) c1133tlll c1133tllr
noncomputable def c1133tlrl : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 9 0x36d4350006e53c64003594f1900500340971677975e0ad9d65d7831675975e0ad9de5d78000000c501
noncomputable def c1133tlrr : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 8 0xc67d65e214fc43de265ae7d65e214fc65d6265c6700379340025d6c5d9eb97589967ac3de265
noncomputable def c1133tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 187300896333) c1133tlrl c1133tlrr
noncomputable def c1133tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 170389466844) c1133tll c1133tlr
noncomputable def c1133trll : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 9 0xfc77ce7b99ebd739ee4fc75ce7b99ebdf39ee67ac02e7b9c67de5e21403f595ca500fde57294fc402e7b9
noncomputable def c1133trlr : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 9 0x27ac37999e00095c5cf803c36f19600f975c65ab9c00132e000d6c180801400090e0000d0345b19c00132e
noncomputable def c1133trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 28640770) c1133trll c1133trlr
noncomputable def c1133trrl : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 9 0x2b9e5d6bcec67de286b803f58a9c600fde2a71b19f58a1ae9eb9786678fc65e199eae7d6286bab9f78a1ae
noncomputable def c1133trrr : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 8 0xc6e0f7ce5f1ba5d7397aee0f7ce5f1b8000b0fae70f7af3b19c3debceaee0002c3ebba5d7397
noncomputable def c1133trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 213110320078) c1133trrl c1133trrr
noncomputable def c1133tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 67716487582) c1133trl c1133trr
noncomputable def c1133t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 187359131781) c1133tl c1133tr
noncomputable def c1133S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 2 6 0xf7975de5d650db003000), (unpackWindows 7 2 6 0x3f19ebc67ae700f005000), c1133t⟩
theorem c1133tlll_closed : every (GhostNGram.checkLocal c1133M c1133S 1) c1133tlll.values = true := by
  decide +kernel
theorem c1133tllr_closed : every (GhostNGram.checkLocal c1133M c1133S 1) c1133tllr.values = true := by
  decide +kernel
theorem c1133tll_closed : every (GhostNGram.checkLocal c1133M c1133S 1) c1133tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 212131182456) c1133tlll c1133tllr (by decide +kernel) c1133tlll_closed c1133tllr_closed
theorem c1133tlrl_closed : every (GhostNGram.checkLocal c1133M c1133S 1) c1133tlrl.values = true := by
  decide +kernel
theorem c1133tlrr_closed : every (GhostNGram.checkLocal c1133M c1133S 1) c1133tlrr.values = true := by
  decide +kernel
theorem c1133tlr_closed : every (GhostNGram.checkLocal c1133M c1133S 1) c1133tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 187300896333) c1133tlrl c1133tlrr (by decide +kernel) c1133tlrl_closed c1133tlrr_closed
theorem c1133tl_closed : every (GhostNGram.checkLocal c1133M c1133S 1) c1133tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 170389466844) c1133tll c1133tlr (by decide +kernel) c1133tll_closed c1133tlr_closed
theorem c1133trll_closed : every (GhostNGram.checkLocal c1133M c1133S 1) c1133trll.values = true := by
  decide +kernel
theorem c1133trlr_closed : every (GhostNGram.checkLocal c1133M c1133S 1) c1133trlr.values = true := by
  decide +kernel
theorem c1133trl_closed : every (GhostNGram.checkLocal c1133M c1133S 1) c1133trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 28640770) c1133trll c1133trlr (by decide +kernel) c1133trll_closed c1133trlr_closed
theorem c1133trrl_closed : every (GhostNGram.checkLocal c1133M c1133S 1) c1133trrl.values = true := by
  decide +kernel
theorem c1133trrr_closed : every (GhostNGram.checkLocal c1133M c1133S 1) c1133trrr.values = true := by
  decide +kernel
theorem c1133trr_closed : every (GhostNGram.checkLocal c1133M c1133S 1) c1133trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 213110320078) c1133trrl c1133trrr (by decide +kernel) c1133trrl_closed c1133trrr_closed
theorem c1133tr_closed : every (GhostNGram.checkLocal c1133M c1133S 1) c1133tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 67716487582) c1133trl c1133trr (by decide +kernel) c1133trl_closed c1133trr_closed
theorem c1133t_closed : every (GhostNGram.checkLocal c1133M c1133S 1) c1133t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 187359131781) c1133tl c1133tr (by decide +kernel) c1133tl_closed c1133tr_closed
noncomputable def c1133 : VerifiedNonhalting4 := ⟨c1133M,
  GhostNGram.check_neverHalts c1133M c1133S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1133t_closed)⟩
noncomputable def c1134M : Machine 4 := unpackMachine4 2595429397
noncomputable def c1134tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xffc3c0c0fc33f03fc30f033c3c3000c303003c3cf0
noncomputable def c1134tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ff133343f1cfc4ff1c3c4cf1ff3303103c7cf1
noncomputable def c1134tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15564) c1134tll c1134tlr
noncomputable def c1134trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3ef0fb3023c0bf02ff34c020f373cd3f34302
noncomputable def c1134trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf0ffc3fffe303fc0f33fbcfeccf8f3efcf8ffe
noncomputable def c1134tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 830) c1134trl c1134trr
noncomputable def c1134t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c1134tl c1134tr
noncomputable def c1134S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1134t⟩
theorem c1134tll_closed : every (GhostNGram.checkLocal c1134M c1134S 1) c1134tll.values = true := by
  decide +kernel
theorem c1134tlr_closed : every (GhostNGram.checkLocal c1134M c1134S 1) c1134tlr.values = true := by
  decide +kernel
theorem c1134tl_closed : every (GhostNGram.checkLocal c1134M c1134S 1) c1134tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15564) c1134tll c1134tlr (by decide +kernel) c1134tll_closed c1134tlr_closed
theorem c1134trl_closed : every (GhostNGram.checkLocal c1134M c1134S 1) c1134trl.values = true := by
  decide +kernel
theorem c1134trr_closed : every (GhostNGram.checkLocal c1134M c1134S 1) c1134trr.values = true := by
  decide +kernel
theorem c1134tr_closed : every (GhostNGram.checkLocal c1134M c1134S 1) c1134tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 830) c1134trl c1134trr (by decide +kernel) c1134trl_closed c1134trr_closed
theorem c1134t_closed : every (GhostNGram.checkLocal c1134M c1134S 1) c1134t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c1134tl c1134tr (by decide +kernel) c1134tl_closed c1134tr_closed
noncomputable def c1134 : VerifiedNonhalting4 := ⟨c1134M,
  GhostNGram.check_neverHalts c1134M c1134S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1134t_closed)⟩
noncomputable def c1135M : Machine 4 := unpackMachine4 8995429397
noncomputable def c1135tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf333fccf030ff0ffc3f0cf3c00f033c033000c3c30fcc03f0
noncomputable def c1135tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x303cf0f33f833e3cf8ffe0c08fcd0008ccd0fc400d0f34c3e
noncomputable def c1135t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c1135tl c1135tr
noncomputable def c1135S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1135t⟩
theorem c1135tl_closed : every (GhostNGram.checkLocal c1135M c1135S 1) c1135tl.values = true := by
  decide +kernel
theorem c1135tr_closed : every (GhostNGram.checkLocal c1135M c1135S 1) c1135tr.values = true := by
  decide +kernel
theorem c1135t_closed : every (GhostNGram.checkLocal c1135M c1135S 1) c1135t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c1135tl c1135tr (by decide +kernel) c1135tl_closed c1135tr_closed
noncomputable def c1135 : VerifiedNonhalting4 := ⟨c1135M,
  GhostNGram.check_neverHalts c1135M c1135S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1135t_closed)⟩
noncomputable def c1136M : Machine 4 := unpackMachine4 15395429397
noncomputable def c1136tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff0f3c03f03fc00f000c3030f0c0cf0
noncomputable def c1136tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccdf3c43f1ffc40f1f333fccf0c4cf1
noncomputable def c1136tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15372) c1136tll c1136tlr
noncomputable def c1136trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3e30fbc3e0cfbc020f34fcdff34302
noncomputable def c1136trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcffc3f3cffffe33fbcfe3ff8c3f
noncomputable def c1136tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16190) c1136trl c1136trr
noncomputable def c1136t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c1136tl c1136tr
noncomputable def c1136S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1136t⟩
theorem c1136tll_closed : every (GhostNGram.checkLocal c1136M c1136S 1) c1136tll.values = true := by
  decide +kernel
theorem c1136tlr_closed : every (GhostNGram.checkLocal c1136M c1136S 1) c1136tlr.values = true := by
  decide +kernel
theorem c1136tl_closed : every (GhostNGram.checkLocal c1136M c1136S 1) c1136tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15372) c1136tll c1136tlr (by decide +kernel) c1136tll_closed c1136tlr_closed
theorem c1136trl_closed : every (GhostNGram.checkLocal c1136M c1136S 1) c1136trl.values = true := by
  decide +kernel
theorem c1136trr_closed : every (GhostNGram.checkLocal c1136M c1136S 1) c1136trr.values = true := by
  decide +kernel
theorem c1136tr_closed : every (GhostNGram.checkLocal c1136M c1136S 1) c1136tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16190) c1136trl c1136trr (by decide +kernel) c1136trl_closed c1136trr_closed
theorem c1136t_closed : every (GhostNGram.checkLocal c1136M c1136S 1) c1136t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c1136tl c1136tr (by decide +kernel) c1136tl_closed c1136tr_closed
noncomputable def c1136 : VerifiedNonhalting4 := ⟨c1136M,
  GhostNGram.check_neverHalts c1136M c1136S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1136t_closed)⟩
noncomputable def c1137M : Machine 4 := unpackMachine4 2595429497
noncomputable def c1137tllll : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 10 0xa6c0034250003c0034250183c0034250006c0034250222c00006004a7c0000600000000006000a1800006000a2c00006006ec80002620
noncomputable def c1137tlllr : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 10 0x4a7c0036e844ac50a94e7022c5fa94e704ac5fa94e700019fa952606e59fa952606e581a1526000190a952606e590a9526022c50a94e70
noncomputable def c1137tlll : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 7 6469800544) c1137tllll c1137tlllr
noncomputable def c1137tllrl : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 10 0x4aed3bf6ea44aec1a16ea44a7d3bf6ea422ed3bf6ea46f054a77e884a7c1a16ea44aec0036e84006d4a77e880a6d4a77e8822ec1a16ea4
noncomputable def c1137tllrr : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 9 0x3ead3bf52d000193bf52d0003d3bf52d0183d3bf52d03eac1a152d000181a152d0003c1a152d0183c1a152d076ac1a152d0
noncomputable def c1137tllr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 7 7628935873208) c1137tllrl c1137tllrr
noncomputable def c1137tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 7 2399813201540) c1137tlll c1137tllr
noncomputable def c1137tlrll : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 10 0x1400322196e300000a0100000030a016ef0000100d6ec93bf5ae04a7d4a76efc6ec81a15ae06ec90a95ae06ec9fa95ae022ed4a76efc
noncomputable def c1137tlrlr : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 10 0x10a9303d0a44003282d00001a1303d6e301a1303d0014003282d1814003282d00010a9221900014a922190001fa922190044003282d
noncomputable def c1137tlrl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 7 1654636356121) c1137tlrll c1137tlrlr
noncomputable def c1137tlrrl : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 10 0x13bf686d00001a1686d00141a1686d18141a1686d76dd0a94a593edd4a94a590001fa9303d6e31fa9303d3edd0a94a5976dd4a94a59
noncomputable def c1137tlrrr : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 9 0x4aed0a938ad6ef13bf70a54a7d0a938ad22ed0a938ad6ef1fa9709d18153bf686d6e940035c7d6ef10a9709d6ef01a170a5
noncomputable def c1137tlrr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 7 5700020333) c1137tlrrl c1137tlrrr
noncomputable def c1137tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 7 7572306866237) c1137tlrl c1137tlrr
noncomputable def c1137tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 7 8155400458960) c1137tll c1137tlr
noncomputable def c1137trlll : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 10 0x3edd4ad4ac976dc0134ac93edd0ad4ac976dd0ad4ac90a454a744c56e954a744c522edfa938ad4aedfa938ad00454a744c53edc0134ac9
noncomputable def c1137trllr : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 10 0x10b40c0218140000c0200010980c0200014980c0276dc1a169053edd3bf69053eddfad4ac976ddfad4ac93edc1a1690576dd3bf6905
noncomputable def c1137trll : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 7 8168300956361) c1137trlll c1137trllr
noncomputable def c1137trlrl : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 10 0x76dd0982c320001fb41e166e31fb41e163edd0982c326e301941e1600010b41e160014000160e0a44000160e00001941e166e310b41e16
noncomputable def c1137trlrr : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 9 0x6e9549c627e00153a2364618153a236466e940003e4e1814194364676dd4982c32000019436460014194364600013a23646
noncomputable def c1137trlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 7 4320008875058) c1137trlrl c1137trlrr
noncomputable def c1137trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 7 531893250) c1137trll c1137trlr
noncomputable def c1137trrll : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 10 0x453bf76a66e950a976a60045fa976a66e95fa976a600441a176a66e941a176a676dd3a282963edc1ae829676dc1ae829600450a976a6
noncomputable def c1137trrlr : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 9 0x4aedfb456de4aed0b456de4a7dfb456de22edfb456de4a7d0b456de6e950a93eb66e95fa93eb66e953bf3eb622ed0b456de
noncomputable def c1137trrl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 7 7598898233014) c1137trrll c1137trrlr
noncomputable def c1137trrrl : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 10 0x76ddfb864f23edd4b864f276dd4b864f23eddfb864f276dc00864f23edd0b864f20a4549c62ee6e9549c62ee3edc00864f276dd0b864f2
noncomputable def c1137trrrr : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 9 0x76dd4a778ff3eddfa9789f76ddfa9789f3edd4a778ff3edd0a9789f76dc000180f3edc003788776dc003788776dd0a9789f
noncomputable def c1137trrr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 7 4319663364111) c1137trrrl c1137trrrr
noncomputable def c1137trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 7 18599404270) c1137trrl c1137trrr
noncomputable def c1137tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 7 4319992775318) c1137trl c1137trr
noncomputable def c1137t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 7 5119058458797) c1137tl c1137tr
noncomputable def c1137S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 2 7 0x13bf7ea50a9529c1a1000c000), (unpackWindows 12 2 7 0x4aec8bb76dcfb76e9529f0a440116e306050014000), c1137t⟩
theorem c1137tllll_closed : every (GhostNGram.checkLocal c1137M c1137S 1) c1137tllll.values = true := by
  decide +kernel
theorem c1137tlllr_closed : every (GhostNGram.checkLocal c1137M c1137S 1) c1137tlllr.values = true := by
  decide +kernel
theorem c1137tlll_closed : every (GhostNGram.checkLocal c1137M c1137S 1) c1137tlll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 7 6469800544) c1137tllll c1137tlllr (by decide +kernel) c1137tllll_closed c1137tlllr_closed
theorem c1137tllrl_closed : every (GhostNGram.checkLocal c1137M c1137S 1) c1137tllrl.values = true := by
  decide +kernel
theorem c1137tllrr_closed : every (GhostNGram.checkLocal c1137M c1137S 1) c1137tllrr.values = true := by
  decide +kernel
theorem c1137tllr_closed : every (GhostNGram.checkLocal c1137M c1137S 1) c1137tllr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 7 7628935873208) c1137tllrl c1137tllrr (by decide +kernel) c1137tllrl_closed c1137tllrr_closed
theorem c1137tll_closed : every (GhostNGram.checkLocal c1137M c1137S 1) c1137tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 7 2399813201540) c1137tlll c1137tllr (by decide +kernel) c1137tlll_closed c1137tllr_closed
theorem c1137tlrll_closed : every (GhostNGram.checkLocal c1137M c1137S 1) c1137tlrll.values = true := by
  decide +kernel
theorem c1137tlrlr_closed : every (GhostNGram.checkLocal c1137M c1137S 1) c1137tlrlr.values = true := by
  decide +kernel
theorem c1137tlrl_closed : every (GhostNGram.checkLocal c1137M c1137S 1) c1137tlrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 7 1654636356121) c1137tlrll c1137tlrlr (by decide +kernel) c1137tlrll_closed c1137tlrlr_closed
theorem c1137tlrrl_closed : every (GhostNGram.checkLocal c1137M c1137S 1) c1137tlrrl.values = true := by
  decide +kernel
theorem c1137tlrrr_closed : every (GhostNGram.checkLocal c1137M c1137S 1) c1137tlrrr.values = true := by
  decide +kernel
theorem c1137tlrr_closed : every (GhostNGram.checkLocal c1137M c1137S 1) c1137tlrr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 7 5700020333) c1137tlrrl c1137tlrrr (by decide +kernel) c1137tlrrl_closed c1137tlrrr_closed
theorem c1137tlr_closed : every (GhostNGram.checkLocal c1137M c1137S 1) c1137tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 7 7572306866237) c1137tlrl c1137tlrr (by decide +kernel) c1137tlrl_closed c1137tlrr_closed
theorem c1137tl_closed : every (GhostNGram.checkLocal c1137M c1137S 1) c1137tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 7 8155400458960) c1137tll c1137tlr (by decide +kernel) c1137tll_closed c1137tlr_closed
theorem c1137trlll_closed : every (GhostNGram.checkLocal c1137M c1137S 1) c1137trlll.values = true := by
  decide +kernel
theorem c1137trllr_closed : every (GhostNGram.checkLocal c1137M c1137S 1) c1137trllr.values = true := by
  decide +kernel
theorem c1137trll_closed : every (GhostNGram.checkLocal c1137M c1137S 1) c1137trll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 7 8168300956361) c1137trlll c1137trllr (by decide +kernel) c1137trlll_closed c1137trllr_closed
theorem c1137trlrl_closed : every (GhostNGram.checkLocal c1137M c1137S 1) c1137trlrl.values = true := by
  decide +kernel
theorem c1137trlrr_closed : every (GhostNGram.checkLocal c1137M c1137S 1) c1137trlrr.values = true := by
  decide +kernel
theorem c1137trlr_closed : every (GhostNGram.checkLocal c1137M c1137S 1) c1137trlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 7 4320008875058) c1137trlrl c1137trlrr (by decide +kernel) c1137trlrl_closed c1137trlrr_closed
theorem c1137trl_closed : every (GhostNGram.checkLocal c1137M c1137S 1) c1137trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 7 531893250) c1137trll c1137trlr (by decide +kernel) c1137trll_closed c1137trlr_closed
theorem c1137trrll_closed : every (GhostNGram.checkLocal c1137M c1137S 1) c1137trrll.values = true := by
  decide +kernel
theorem c1137trrlr_closed : every (GhostNGram.checkLocal c1137M c1137S 1) c1137trrlr.values = true := by
  decide +kernel
theorem c1137trrl_closed : every (GhostNGram.checkLocal c1137M c1137S 1) c1137trrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 7 7598898233014) c1137trrll c1137trrlr (by decide +kernel) c1137trrll_closed c1137trrlr_closed
theorem c1137trrrl_closed : every (GhostNGram.checkLocal c1137M c1137S 1) c1137trrrl.values = true := by
  decide +kernel
theorem c1137trrrr_closed : every (GhostNGram.checkLocal c1137M c1137S 1) c1137trrrr.values = true := by
  decide +kernel
theorem c1137trrr_closed : every (GhostNGram.checkLocal c1137M c1137S 1) c1137trrr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 7 4319663364111) c1137trrrl c1137trrrr (by decide +kernel) c1137trrrl_closed c1137trrrr_closed
theorem c1137trr_closed : every (GhostNGram.checkLocal c1137M c1137S 1) c1137trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 7 18599404270) c1137trrl c1137trrr (by decide +kernel) c1137trrl_closed c1137trrr_closed
theorem c1137tr_closed : every (GhostNGram.checkLocal c1137M c1137S 1) c1137tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 7 4319992775318) c1137trl c1137trr (by decide +kernel) c1137trl_closed c1137trr_closed
theorem c1137t_closed : every (GhostNGram.checkLocal c1137M c1137S 1) c1137t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 7 5119058458797) c1137tl c1137tr (by decide +kernel) c1137tl_closed c1137tr_closed
noncomputable def c1137 : VerifiedNonhalting4 := ⟨c1137M,
  GhostNGram.check_neverHalts c1137M c1137S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1137t_closed)⟩
noncomputable def c1138M : Machine 4 := unpackMachine4 3875429497
noncomputable def c1138tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3ffc7fff1f03c7f0fc003c40ff1f0fc330f000fc0f030000c300300c3c0f0fc
noncomputable def c1138tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xfcffbf00ff0cfb303e00cf833feffc080f023fc0bc3cdcc33403cdf0008303e
noncomputable def c1138t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12493) c1138tl c1138tr
noncomputable def c1138S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0xfcfcc3f00), c1138t⟩
theorem c1138tl_closed : every (GhostNGram.checkLocal c1138M c1138S 2) c1138tl.values = true := by
  decide +kernel
theorem c1138tr_closed : every (GhostNGram.checkLocal c1138M c1138S 2) c1138tr.values = true := by
  decide +kernel
theorem c1138t_closed : every (GhostNGram.checkLocal c1138M c1138S 2) c1138t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12493) c1138tl c1138tr (by decide +kernel) c1138tl_closed c1138tr_closed
noncomputable def c1138 : VerifiedNonhalting4 := ⟨c1138M,
  GhostNGram.check_neverHalts c1138M c1138S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1138t_closed)⟩
noncomputable def c1139M : Machine 4 := unpackMachine4 8995429497
noncomputable def c1139t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3f00f00cf833fe03c0830cd00f34303e03fc4f0fc003c430f0000c0f03000fc0f00d
noncomputable def c1139S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0xf0c0), c1139t⟩
theorem c1139t_closed : every (GhostNGram.checkLocal c1139M c1139S 2) c1139t.values = true := by
  decide +kernel
noncomputable def c1139 : VerifiedNonhalting4 := ⟨c1139M,
  GhostNGram.check_neverHalts c1139M c1139S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1139t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part175

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part175
noncomputable def c1140M : Machine 4 := unpackMachine4 10275429497
noncomputable def c1140tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfcfc003f00cfc0f3f00c3c0f0f0000c0f030fc0c3f0f0
noncomputable def c1140tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c33400f103fc430cd3c3f0f3fc0ffc0fff0fffc0fffc
noncomputable def c1140tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4080) c1140tll c1140tlr
noncomputable def c1140trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xccf8303e3c0f8033e0ff34ffcd0cf34f3cd03f340f02
noncomputable def c1140trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3ffcffc03ff0cffcf3c33fe03cf83f3e3fcf83ffe
noncomputable def c1140tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62270) c1140trl c1140trr
noncomputable def c1140t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 973) c1140tl c1140tr
noncomputable def c1140S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c1140t⟩
theorem c1140tll_closed : every (GhostNGram.checkLocal c1140M c1140S 2) c1140tll.values = true := by
  decide +kernel
theorem c1140tlr_closed : every (GhostNGram.checkLocal c1140M c1140S 2) c1140tlr.values = true := by
  decide +kernel
theorem c1140tl_closed : every (GhostNGram.checkLocal c1140M c1140S 2) c1140tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4080) c1140tll c1140tlr (by decide +kernel) c1140tll_closed c1140tlr_closed
theorem c1140trl_closed : every (GhostNGram.checkLocal c1140M c1140S 2) c1140trl.values = true := by
  decide +kernel
theorem c1140trr_closed : every (GhostNGram.checkLocal c1140M c1140S 2) c1140trr.values = true := by
  decide +kernel
theorem c1140tr_closed : every (GhostNGram.checkLocal c1140M c1140S 2) c1140tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62270) c1140trl c1140trr (by decide +kernel) c1140trl_closed c1140trr_closed
theorem c1140t_closed : every (GhostNGram.checkLocal c1140M c1140S 2) c1140t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 973) c1140tl c1140tr (by decide +kernel) c1140tl_closed c1140tr_closed
noncomputable def c1140 : VerifiedNonhalting4 := ⟨c1140M,
  GhostNGram.check_neverHalts c1140M c1140S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1140t_closed)⟩
noncomputable def c1141M : Machine 4 := unpackMachine4 14115429497
noncomputable def c1141tlll : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 8 0x60db954319c00df48ce70037d2372c0003000000000c00524000300bcb0000c0003400db40
noncomputable def c1141tllr : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 8 0xc677e3e60005f98f570bf3003ddf0fc400ef6cbeb0df8d80fa63e6360beb8f98d8005df8f570
noncomputable def c1141tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 67179635552) c1141tlll c1141tllr
noncomputable def c1141tlr : GhostNGram.LocalTree 4 := unpackTree4 2 6 5 16 0x8f5b1773dc00d22d0000db50d71bc00d22d000d653c6401400d025cef00348b400000c501bf37e3bf92fcf98efe43f17e3bf5319f98f980ce7e63e60001a3d65b03f1e63bf50001b94f19
noncomputable def c1141tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 221693671808) c1141tll c1141tlr
noncomputable def c1141trl : GhostNGram.LocalTree 4 := unpackTree4 2 6 5 16 0xf8f5c65800237173e00f0dbc65801400090e0006d418080035b06020000d0345b1bf98e0adc6f7e382b73bdf8e0ad00f7e37296fcc37d89d3f18f96276fce3e589d00fe6372973bf98e0ad
noncomputable def c1141trr : GhostNGram.LocalTree 4 := unpackTree4 2 6 5 16 0xcef8f9ce3f3bc37f38fc6f8f9ce3f3dc000b0fbf30d29f7b1bc000b0fc6f0dfce3f1bf962bcec6f7d8af3b3bdf62bce00f7d8a71afcc34a7be3f18e09efafce3827be00fe58a71b3bf962bce
noncomputable def c1141tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 67716294590) c1141trl c1141trr
noncomputable def c1141t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 67716503709) c1141tl c1141tr
noncomputable def c1141S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 2 6 0x8f98f5e637e30df0db003000), (unpackWindows 8 2 6 0xcf7bf33f1cefc6f00f005000), c1141t⟩
theorem c1141tlll_closed : every (GhostNGram.checkLocal c1141M c1141S 1) c1141tlll.values = true := by
  decide +kernel
theorem c1141tllr_closed : every (GhostNGram.checkLocal c1141M c1141S 1) c1141tllr.values = true := by
  decide +kernel
theorem c1141tll_closed : every (GhostNGram.checkLocal c1141M c1141S 1) c1141tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 67179635552) c1141tlll c1141tllr (by decide +kernel) c1141tlll_closed c1141tllr_closed
theorem c1141tlr_closed : every (GhostNGram.checkLocal c1141M c1141S 1) c1141tlr.values = true := by
  decide +kernel
theorem c1141tl_closed : every (GhostNGram.checkLocal c1141M c1141S 1) c1141tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 221693671808) c1141tll c1141tlr (by decide +kernel) c1141tll_closed c1141tlr_closed
theorem c1141trl_closed : every (GhostNGram.checkLocal c1141M c1141S 1) c1141trl.values = true := by
  decide +kernel
theorem c1141trr_closed : every (GhostNGram.checkLocal c1141M c1141S 1) c1141trr.values = true := by
  decide +kernel
theorem c1141tr_closed : every (GhostNGram.checkLocal c1141M c1141S 1) c1141tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 67716294590) c1141trl c1141trr (by decide +kernel) c1141trl_closed c1141trr_closed
theorem c1141t_closed : every (GhostNGram.checkLocal c1141M c1141S 1) c1141t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 67716503709) c1141tl c1141tr (by decide +kernel) c1141tl_closed c1141tr_closed
noncomputable def c1141 : VerifiedNonhalting4 := ⟨c1141M,
  GhostNGram.check_neverHalts c1141M c1141S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1141t_closed)⟩
noncomputable def c1142M : Machine 4 := unpackMachine4 15395429497
noncomputable def c1142tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xff00ffc0f3f000fc033f0fcfc030f03c3c0f030000c3c030fc0c3f0f0
noncomputable def c1142tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf0cdfc337f00dfc3c40ff10c337f031003c4f3fcfffc0f0fc3fff0f0f1
noncomputable def c1142tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65520) c1142tll c1142tlr
noncomputable def c1142trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f03e00cf8303efc0080f023c0f83fcd3ff37f3cd0cf34f3cd03f37ffcd
noncomputable def c1142trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfcfffffff0fffbf03ffc3fcff3effcf80f3e3ccfbf33e0fcf833fe
noncomputable def c1142tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13118) c1142trl c1142trr
noncomputable def c1142t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 973) c1142tl c1142tr
noncomputable def c1142S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0xfcf0c0), c1142t⟩
theorem c1142tll_closed : every (GhostNGram.checkLocal c1142M c1142S 2) c1142tll.values = true := by
  decide +kernel
theorem c1142tlr_closed : every (GhostNGram.checkLocal c1142M c1142S 2) c1142tlr.values = true := by
  decide +kernel
theorem c1142tl_closed : every (GhostNGram.checkLocal c1142M c1142S 2) c1142tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65520) c1142tll c1142tlr (by decide +kernel) c1142tll_closed c1142tlr_closed
theorem c1142trl_closed : every (GhostNGram.checkLocal c1142M c1142S 2) c1142trl.values = true := by
  decide +kernel
theorem c1142trr_closed : every (GhostNGram.checkLocal c1142M c1142S 2) c1142trr.values = true := by
  decide +kernel
theorem c1142tr_closed : every (GhostNGram.checkLocal c1142M c1142S 2) c1142tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13118) c1142trl c1142trr (by decide +kernel) c1142trl_closed c1142trr_closed
theorem c1142t_closed : every (GhostNGram.checkLocal c1142M c1142S 2) c1142t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 973) c1142tl c1142tr (by decide +kernel) c1142tl_closed c1142tr_closed
noncomputable def c1142 : VerifiedNonhalting4 := ⟨c1142M,
  GhostNGram.check_neverHalts c1142M c1142S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1142t_closed)⟩
noncomputable def c1143M : Machine 4 := unpackMachine4 16675429497
noncomputable def c1143tlll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 13 0x3e76e3d6160b719db8f5858003e70dbd6160beda400036d0000060036e350b719c36f58582dc49000003000003400036d000149000003000000000000c02d2c6000003002cf2400000c02d2d70000db40
noncomputable def c1143tllr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 12 0xc6f9400dbd5e0fbe50db8f5780005f3d61cdc2fb69cf5873703ef9400dbd5e2fb696f5873700005e3d61cdc2dc6f0000ed6cb719e1cf5858003ef0000ed6c0005dbd61cdc2fb698f587370
noncomputable def c1143tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 4292941275488) c1143tlll c1143tllr
noncomputable def c1143tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 13 0xc501bed2c00033c6403efcf586dcc00fbe3d61b732dc6f8f586dccb71bf3d61b7300006d61ce3a800fbdbd61b732dc6f0036ed8c3ef975873d5e31be5d61cf578bed4c00db8ea2dc6f6f586dcc
noncomputable def c1143tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 12 0xb71bc36f5625403ef6e3d5895bed2c00dba9740000d61cea5d00fbc36f5625400000036d4353efb436e37936d2cf0000d025000021ce33c6400050000d025bedc4000340971bed0db8de4d
noncomputable def c1143tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 230215449) c1143tlrl c1143tlrr
noncomputable def c1143tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 875095521817976) c1143tll c1143tlr
noncomputable def c1143trll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 13 0x31bedd61cdea5bed2c0000180b1bed0036dea5bedc73d617274fbed0036dea53efb758737a94000f8f585c9dbedc63d617274000f6f585c9d00fbe1cf56256dc6f873d5895bedc5bd617274000fcf585c9d
noncomputable def c1143trlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 12 0x3f5873be3803ef0db7a5b6bed2c00d05cf80000d617173e0003c00dbbe38000000340d163efb436ea4cbad2cf0000090e000021cea180800050000090ebedc40000243b1bed0dba932e
noncomputable def c1143trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 229967362) c1143trll c1143trlr
noncomputable def c1143trrl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 13 0x31bed003429c63efb7585ca71afb71cf5627bebedc63d589ef8000fcf5627be3efb400d0a718000f6f5627bebedc5bd589ef803ef8737a5b600fbdb8de96dadc6f6e37a5b6b71be1cde96d8000f8f5627be
noncomputable def c1143trrr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 12 0x3efb61cf5c61f1bed873d7187c6fb436f5c61cfbed6e3d7187c6fb5b8f5c61f1bed00000b0fc6fb40003c5befb71d61cefd6bedc400dbbf5afb710db8efd63efb400002c3cfbed0dbd7187
noncomputable def c1143trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 875133243173318) c1143trrl c1143trrr
noncomputable def c1143tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 805319483041206) c1143trl c1143trr
noncomputable def c1143t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 805321102416021) c1143tl c1143tr
noncomputable def c1143S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 6 0x21cf56e3d436f5d61cc36e3cf5863d616f58400db0000c0000), (unpackWindows 10 3 6 0xbedc6dc6f00fbf1bed3efb6d2cf0003efb4b000140000), c1143t⟩
theorem c1143tlll_closed : every (GhostNGram.checkLocal c1143M c1143S 2) c1143tlll.values = true := by
  decide +kernel
theorem c1143tllr_closed : every (GhostNGram.checkLocal c1143M c1143S 2) c1143tllr.values = true := by
  decide +kernel
theorem c1143tll_closed : every (GhostNGram.checkLocal c1143M c1143S 2) c1143tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 4292941275488) c1143tlll c1143tllr (by decide +kernel) c1143tlll_closed c1143tllr_closed
theorem c1143tlrl_closed : every (GhostNGram.checkLocal c1143M c1143S 2) c1143tlrl.values = true := by
  decide +kernel
theorem c1143tlrr_closed : every (GhostNGram.checkLocal c1143M c1143S 2) c1143tlrr.values = true := by
  decide +kernel
theorem c1143tlr_closed : every (GhostNGram.checkLocal c1143M c1143S 2) c1143tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 230215449) c1143tlrl c1143tlrr (by decide +kernel) c1143tlrl_closed c1143tlrr_closed
theorem c1143tl_closed : every (GhostNGram.checkLocal c1143M c1143S 2) c1143tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 875095521817976) c1143tll c1143tlr (by decide +kernel) c1143tll_closed c1143tlr_closed
theorem c1143trll_closed : every (GhostNGram.checkLocal c1143M c1143S 2) c1143trll.values = true := by
  decide +kernel
theorem c1143trlr_closed : every (GhostNGram.checkLocal c1143M c1143S 2) c1143trlr.values = true := by
  decide +kernel
theorem c1143trl_closed : every (GhostNGram.checkLocal c1143M c1143S 2) c1143trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 229967362) c1143trll c1143trlr (by decide +kernel) c1143trll_closed c1143trlr_closed
theorem c1143trrl_closed : every (GhostNGram.checkLocal c1143M c1143S 2) c1143trrl.values = true := by
  decide +kernel
theorem c1143trrr_closed : every (GhostNGram.checkLocal c1143M c1143S 2) c1143trrr.values = true := by
  decide +kernel
theorem c1143trr_closed : every (GhostNGram.checkLocal c1143M c1143S 2) c1143trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 875133243173318) c1143trrl c1143trrr (by decide +kernel) c1143trrl_closed c1143trrr_closed
theorem c1143tr_closed : every (GhostNGram.checkLocal c1143M c1143S 2) c1143tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 805319483041206) c1143trl c1143trr (by decide +kernel) c1143trl_closed c1143trr_closed
theorem c1143t_closed : every (GhostNGram.checkLocal c1143M c1143S 2) c1143t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 805321102416021) c1143tl c1143tr (by decide +kernel) c1143tl_closed c1143tr_closed
noncomputable def c1143 : VerifiedNonhalting4 := ⟨c1143M,
  GhostNGram.check_neverHalts c1143M c1143S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1143t_closed)⟩
noncomputable def c1144M : Machine 4 := unpackMachine4 20515429497
noncomputable def c1144t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcffbf03f0c0f803cd03c08033e03fc4f0fc003c430f0000c0f03000fc030cd
noncomputable def c1144S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0xf0c0), c1144t⟩
theorem c1144t_closed : every (GhostNGram.checkLocal c1144M c1144S 2) c1144t.values = true := by
  decide +kernel
noncomputable def c1144 : VerifiedNonhalting4 := ⟨c1144M,
  GhostNGram.check_neverHalts c1144M c1144S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1144t_closed)⟩
noncomputable def c1145M : Machine 4 := unpackMachine4 21795429497
noncomputable def c1145tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3fc033f03cfc0f0f0000c0f0300c3c003f0
noncomputable def c1145tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c3340ff10c334fffc3ffc0f0fc3cff000f1
noncomputable def c1145tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16368) c1145tll c1145tlr
noncomputable def c1145trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcf80f020c0f83fcd0cf34f3cd03f34ffcd
noncomputable def c1145trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xffffff0fffcffc3ffe03cf83f3e0cffbf03f
noncomputable def c1145tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13118) c1145trl c1145trr
noncomputable def c1145t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 973) c1145tl c1145tr
noncomputable def c1145S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c1145t⟩
theorem c1145tll_closed : every (GhostNGram.checkLocal c1145M c1145S 2) c1145tll.values = true := by
  decide +kernel
theorem c1145tlr_closed : every (GhostNGram.checkLocal c1145M c1145S 2) c1145tlr.values = true := by
  decide +kernel
theorem c1145tl_closed : every (GhostNGram.checkLocal c1145M c1145S 2) c1145tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16368) c1145tll c1145tlr (by decide +kernel) c1145tll_closed c1145tlr_closed
theorem c1145trl_closed : every (GhostNGram.checkLocal c1145M c1145S 2) c1145trl.values = true := by
  decide +kernel
theorem c1145trr_closed : every (GhostNGram.checkLocal c1145M c1145S 2) c1145trr.values = true := by
  decide +kernel
theorem c1145tr_closed : every (GhostNGram.checkLocal c1145M c1145S 2) c1145tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13118) c1145trl c1145trr (by decide +kernel) c1145trl_closed c1145trr_closed
theorem c1145t_closed : every (GhostNGram.checkLocal c1145M c1145S 2) c1145t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 973) c1145tl c1145tr (by decide +kernel) c1145tl_closed c1145tr_closed
noncomputable def c1145 : VerifiedNonhalting4 := ⟨c1145M,
  GhostNGram.check_neverHalts c1145M c1145S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1145t_closed)⟩
noncomputable def c1146M : Machine 4 := unpackMachine4 8995429597
noncomputable def c1146tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3f3ffcf0f0ff0ffc3f3cf3c00f033c033000c3c30fcc03f0
noncomputable def c1146tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333cfcf33f833e3cf8ffe0c08fcd0008ccd0fc430d0f34c3e
noncomputable def c1146t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c1146tl c1146tr
noncomputable def c1146S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1146t⟩
theorem c1146tl_closed : every (GhostNGram.checkLocal c1146M c1146S 1) c1146tl.values = true := by
  decide +kernel
theorem c1146tr_closed : every (GhostNGram.checkLocal c1146M c1146S 1) c1146tr.values = true := by
  decide +kernel
theorem c1146t_closed : every (GhostNGram.checkLocal c1146M c1146S 1) c1146t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c1146tl c1146tr (by decide +kernel) c1146tl_closed c1146tr_closed
noncomputable def c1146 : VerifiedNonhalting4 := ⟨c1146M,
  GhostNGram.check_neverHalts c1146M c1146S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1146t_closed)⟩
noncomputable def c1147M : Machine 4 := unpackMachine4 99589297
noncomputable def c1147tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3c3f10c33400f1f03c403f10c3c330f0000c300303c0c0f00c
noncomputable def c1147tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x330fef000c033ef0cf830fe3fc08303e00f37c3cd03c0b303e
noncomputable def c1147t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209101) c1147tl c1147tr
noncomputable def c1147S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 5 3 2 0xfcc3f00), c1147t⟩
theorem c1147tl_closed : every (GhostNGram.checkLocal c1147M c1147S 2) c1147tl.values = true := by
  decide +kernel
theorem c1147tr_closed : every (GhostNGram.checkLocal c1147M c1147S 2) c1147tr.values = true := by
  decide +kernel
theorem c1147t_closed : every (GhostNGram.checkLocal c1147M c1147S 2) c1147t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209101) c1147tl c1147tr (by decide +kernel) c1147tl_closed c1147tr_closed
noncomputable def c1147 : VerifiedNonhalting4 := ⟨c1147M,
  GhostNGram.check_neverHalts c1147M c1147S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1147t_closed)⟩
noncomputable def c1148M : Machine 4 := unpackMachine4 163589297
noncomputable def c1148tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x300f1c00c4c031003c730f0000c0f0300c3c0f00c
noncomputable def c1148tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30f3403cdc0f3430cdc0fc4c3f1f0fc730cd
noncomputable def c1148tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1009) c1148tll c1148tlr
noncomputable def c1148trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcfc0bcf020fc0b0f020c00b300203c08cf02
noncomputable def c1148trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf000c30fecc3f8c33e0c0f8033ec0cfbc33e
noncomputable def c1148tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65282) c1148trl c1148trr
noncomputable def c1148t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246733) c1148tl c1148tr
noncomputable def c1148S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0xfcc3f0cc00), c1148t⟩
theorem c1148tll_closed : every (GhostNGram.checkLocal c1148M c1148S 2) c1148tll.values = true := by
  decide +kernel
theorem c1148tlr_closed : every (GhostNGram.checkLocal c1148M c1148S 2) c1148tlr.values = true := by
  decide +kernel
theorem c1148tl_closed : every (GhostNGram.checkLocal c1148M c1148S 2) c1148tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1009) c1148tll c1148tlr (by decide +kernel) c1148tll_closed c1148tlr_closed
theorem c1148trl_closed : every (GhostNGram.checkLocal c1148M c1148S 2) c1148trl.values = true := by
  decide +kernel
theorem c1148trr_closed : every (GhostNGram.checkLocal c1148M c1148S 2) c1148trr.values = true := by
  decide +kernel
theorem c1148tr_closed : every (GhostNGram.checkLocal c1148M c1148S 2) c1148tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65282) c1148trl c1148trr (by decide +kernel) c1148trl_closed c1148trr_closed
theorem c1148t_closed : every (GhostNGram.checkLocal c1148M c1148S 2) c1148t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246733) c1148tl c1148tr (by decide +kernel) c1148tl_closed c1148tr_closed
noncomputable def c1148 : VerifiedNonhalting4 := ⟨c1148M,
  GhostNGram.check_neverHalts c1148M c1148S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1148t_closed)⟩
noncomputable def c1149M : Machine 4 := unpackMachine4 227589297
noncomputable def c1149tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x300f1000c4c031003c730f0000c0f0300c3c0f00c
noncomputable def c1149tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30f3403cdc0f3430cdc0fc4c3f1f0fc730cd
noncomputable def c1149tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1009) c1149tll c1149tlr
noncomputable def c1149trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33f0233c0bcf020fc080f02c00083002cc00b0f02
noncomputable def c1149trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf000c30fecc3f8c33e0c0f8033ec0cfbc33e
noncomputable def c1149tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65282) c1149trl c1149trr
noncomputable def c1149t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246733) c1149tl c1149tr
noncomputable def c1149S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0xfcc3f0cc00), c1149t⟩
theorem c1149tll_closed : every (GhostNGram.checkLocal c1149M c1149S 2) c1149tll.values = true := by
  decide +kernel
theorem c1149tlr_closed : every (GhostNGram.checkLocal c1149M c1149S 2) c1149tlr.values = true := by
  decide +kernel
theorem c1149tl_closed : every (GhostNGram.checkLocal c1149M c1149S 2) c1149tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1009) c1149tll c1149tlr (by decide +kernel) c1149tll_closed c1149tlr_closed
theorem c1149trl_closed : every (GhostNGram.checkLocal c1149M c1149S 2) c1149trl.values = true := by
  decide +kernel
theorem c1149trr_closed : every (GhostNGram.checkLocal c1149M c1149S 2) c1149trr.values = true := by
  decide +kernel
theorem c1149tr_closed : every (GhostNGram.checkLocal c1149M c1149S 2) c1149tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65282) c1149trl c1149trr (by decide +kernel) c1149trl_closed c1149trr_closed
theorem c1149t_closed : every (GhostNGram.checkLocal c1149M c1149S 2) c1149t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246733) c1149tl c1149tr (by decide +kernel) c1149tl_closed c1149tr_closed
noncomputable def c1149 : VerifiedNonhalting4 := ⟨c1149M,
  GhostNGram.check_neverHalts c1149M c1149S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1149t_closed)⟩
noncomputable def c1150M : Machine 4 := unpackMachine4 291589297
noncomputable def c1150tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf3403f1c0fc430cd3c03000f1000c0f0300c3c300f1
noncomputable def c1150tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf000c30fe0000f00030c0f8033e03c0b0f02f3c0b033e
noncomputable def c1150t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197581) c1150tl c1150tr
noncomputable def c1150S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 5 3 2 0xf0fcc00), c1150t⟩
theorem c1150tl_closed : every (GhostNGram.checkLocal c1150M c1150S 2) c1150tl.values = true := by
  decide +kernel
theorem c1150tr_closed : every (GhostNGram.checkLocal c1150M c1150S 2) c1150tr.values = true := by
  decide +kernel
theorem c1150t_closed : every (GhostNGram.checkLocal c1150M c1150S 2) c1150t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197581) c1150tl c1150tr (by decide +kernel) c1150tl_closed c1150tr_closed
noncomputable def c1150 : VerifiedNonhalting4 := ⟨c1150M,
  GhostNGram.check_neverHalts c1150M c1150S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1150t_closed)⟩
noncomputable def c1151M : Machine 4 := unpackMachine4 419589297
noncomputable def c1151t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x30fef000c303e00f340f0200cf800f100fc430f0000c0f0303c03030cd
noncomputable def c1151S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0xf0c0), c1151t⟩
theorem c1151t_closed : every (GhostNGram.checkLocal c1151M c1151S 2) c1151t.values = true := by
  decide +kernel
noncomputable def c1151 : VerifiedNonhalting4 := ⟨c1151M,
  GhostNGram.check_neverHalts c1151M c1151S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1151t_closed)⟩
noncomputable def c1152M : Machine 4 := unpackMachine4 483589297
noncomputable def c1152tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xf3430cdcc334c3f1003c403f1f0fc4f031300c7c031cc3c000303c0c030f03c033f031
noncomputable def c1152tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3c0030c3fb30fe30cf8303e00cfbc33e3fc083f02cfc0bf002f0f37300203c0bff02
noncomputable def c1152t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50125) c1152tl c1152tr
noncomputable def c1152S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0x3f3f30fc300), c1152t⟩
theorem c1152tl_closed : every (GhostNGram.checkLocal c1152M c1152S 2) c1152tl.values = true := by
  decide +kernel
theorem c1152tr_closed : every (GhostNGram.checkLocal c1152M c1152S 2) c1152tr.values = true := by
  decide +kernel
theorem c1152t_closed : every (GhostNGram.checkLocal c1152M c1152S 2) c1152t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50125) c1152tl c1152tr (by decide +kernel) c1152tl_closed c1152tr_closed
noncomputable def c1152 : VerifiedNonhalting4 := ⟨c1152M,
  GhostNGram.check_neverHalts c1152M c1152S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1152t_closed)⟩
noncomputable def c1153M : Machine 4 := unpackMachine4 547589297
noncomputable def c1153tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcc33403cdf0fc403f130fc430cdf00c4f00c300c430f0000c0f030cc3c000f1
noncomputable def c1153tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcc3fbc003f0cf8033e30cf830fe3fc083f02cfc08f002f0f37300203c08303e
noncomputable def c1153t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50125) c1153tl c1153tr
noncomputable def c1153S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0x3f30fc300), c1153t⟩
theorem c1153tl_closed : every (GhostNGram.checkLocal c1153M c1153S 2) c1153tl.values = true := by
  decide +kernel
theorem c1153tr_closed : every (GhostNGram.checkLocal c1153M c1153S 2) c1153tr.values = true := by
  decide +kernel
theorem c1153t_closed : every (GhostNGram.checkLocal c1153M c1153S 2) c1153t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50125) c1153tl c1153tr (by decide +kernel) c1153tl_closed c1153tr_closed
noncomputable def c1153 : VerifiedNonhalting4 := ⟨c1153M,
  GhostNGram.check_neverHalts c1153M c1153S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1153t_closed)⟩
noncomputable def c1154M : Machine 4 := unpackMachine4 739589297
noncomputable def c1154tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf033430cdf03c403f1f0fc730f03c030f030000c330300c3c000f1
noncomputable def c1154tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcc3fbc03300cfbc33e0c3f8ff020c0f8f30200f37c3cd03c0b303e
noncomputable def c1154t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209101) c1154tl c1154tr
noncomputable def c1154S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 5 3 2 0xfcc3f00), c1154t⟩
theorem c1154tl_closed : every (GhostNGram.checkLocal c1154M c1154S 2) c1154tl.values = true := by
  decide +kernel
theorem c1154tr_closed : every (GhostNGram.checkLocal c1154M c1154S 2) c1154tr.values = true := by
  decide +kernel
theorem c1154t_closed : every (GhostNGram.checkLocal c1154M c1154S 2) c1154t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209101) c1154tl c1154tr (by decide +kernel) c1154tl_closed c1154tr_closed
noncomputable def c1154 : VerifiedNonhalting4 := ⟨c1154M,
  GhostNGram.check_neverHalts c1154M c1154S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1154t_closed)⟩
noncomputable def c1155M : Machine 4 := unpackMachine4 803589297
noncomputable def c1155tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3cd0c33730cd30fc400f100fc7c3f1f00c4f00c300c430f0000c0f030cc3c33031
noncomputable def c1155tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcc3fbc033f0cf8033e30cf830fe3fc083f02cfc08f002f0f37300203c08303e
noncomputable def c1155t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50125) c1155tl c1155tr
noncomputable def c1155S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0x3f30fc300), c1155t⟩
theorem c1155tl_closed : every (GhostNGram.checkLocal c1155M c1155S 2) c1155tl.values = true := by
  decide +kernel
theorem c1155tr_closed : every (GhostNGram.checkLocal c1155M c1155S 2) c1155tr.values = true := by
  decide +kernel
theorem c1155t_closed : every (GhostNGram.checkLocal c1155M c1155S 2) c1155t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50125) c1155tl c1155tr (by decide +kernel) c1155tl_closed c1155tr_closed
noncomputable def c1155 : VerifiedNonhalting4 := ⟨c1155M,
  GhostNGram.check_neverHalts c1155M c1155S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1155t_closed)⟩
noncomputable def c1156M : Machine 4 := unpackMachine4 867589297
noncomputable def c1156tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x330cd00f37c3f100fc4c3f10c334f00c300c430f0000c0f030cc3c000f1
noncomputable def c1156tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x330fef00cfc33e00cf8c33e0c3fb3f023fc080f02f0f3730020fc08303e
noncomputable def c1156t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50125) c1156tl c1156tr
noncomputable def c1156S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0x3f30fc300), c1156t⟩
theorem c1156tl_closed : every (GhostNGram.checkLocal c1156M c1156S 2) c1156tl.values = true := by
  decide +kernel
theorem c1156tr_closed : every (GhostNGram.checkLocal c1156M c1156S 2) c1156tr.values = true := by
  decide +kernel
theorem c1156t_closed : every (GhostNGram.checkLocal c1156M c1156S 2) c1156t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50125) c1156tl c1156tr (by decide +kernel) c1156tl_closed c1156tr_closed
noncomputable def c1156 : VerifiedNonhalting4 := ⟨c1156M,
  GhostNGram.check_neverHalts c1156M c1156S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1156t_closed)⟩
noncomputable def c1157M : Machine 4 := unpackMachine4 931589297
noncomputable def c1157tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf37c3cdf0fc430cdcc334f00c003c430f0000c0f030cc3c003f1
noncomputable def c1157tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf033fc0cf30fef00cf303300cfbc33e3fc0bff020c0f830fe
noncomputable def c1157t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3842) c1157tl c1157tr
noncomputable def c1157S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0xfcfcc3f00), c1157t⟩
theorem c1157tl_closed : every (GhostNGram.checkLocal c1157M c1157S 2) c1157tl.values = true := by
  decide +kernel
theorem c1157tr_closed : every (GhostNGram.checkLocal c1157M c1157S 2) c1157tr.values = true := by
  decide +kernel
theorem c1157t_closed : every (GhostNGram.checkLocal c1157M c1157S 2) c1157t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3842) c1157tl c1157tr (by decide +kernel) c1157tl_closed c1157tr_closed
noncomputable def c1157 : VerifiedNonhalting4 := ⟨c1157M,
  GhostNGram.check_neverHalts c1157M c1157S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1157t_closed)⟩
noncomputable def c1158M : Machine 4 := unpackMachine4 1187589297
noncomputable def c1158tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3cd0c33730cdf0fc403f130fc7c00df00c4f00c300c430f0000c0f030cc3c000f1
noncomputable def c1158tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3c0330c3fb30fe30cf8303e00cfbc33e3fc083f02cfc08f002f0f37300203c08f0c2
noncomputable def c1158t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50125) c1158tl c1158tr
noncomputable def c1158S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0x3f30fc300), c1158t⟩
theorem c1158tl_closed : every (GhostNGram.checkLocal c1158M c1158S 2) c1158tl.values = true := by
  decide +kernel
theorem c1158tr_closed : every (GhostNGram.checkLocal c1158M c1158S 2) c1158tr.values = true := by
  decide +kernel
theorem c1158t_closed : every (GhostNGram.checkLocal c1158M c1158S 2) c1158t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50125) c1158tl c1158tr (by decide +kernel) c1158tl_closed c1158tr_closed
noncomputable def c1158 : VerifiedNonhalting4 := ⟨c1158M,
  GhostNGram.check_neverHalts c1158M c1158S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1158t_closed)⟩
noncomputable def c1159M : Machine 4 := unpackMachine4 163589497
noncomputable def c1159tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcc33403cdf0fc403f130fc430cdf00c4f03c300c430f0000c0f030cc3c000f1
noncomputable def c1159tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcc3fbf003f0cf8033e30cf830feffc0b3f023fc080f02f0f3730020fc08303e
noncomputable def c1159t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50125) c1159tl c1159tr
noncomputable def c1159S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0x3f3f30fc300), c1159t⟩
theorem c1159tl_closed : every (GhostNGram.checkLocal c1159M c1159S 2) c1159tl.values = true := by
  decide +kernel
theorem c1159tr_closed : every (GhostNGram.checkLocal c1159M c1159S 2) c1159tr.values = true := by
  decide +kernel
theorem c1159t_closed : every (GhostNGram.checkLocal c1159M c1159S 2) c1159t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50125) c1159tl c1159tr (by decide +kernel) c1159tl_closed c1159tr_closed
noncomputable def c1159 : VerifiedNonhalting4 := ⟨c1159M,
  GhostNGram.check_neverHalts c1159M c1159S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1159t_closed)⟩
noncomputable def c1160M : Machine 4 := unpackMachine4 227589497
noncomputable def c1160tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x300f1c00c4c031003c730f0000c0f0300c3c0f03c
noncomputable def c1160tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c3cd00f3703cd30f3430cdc0fc4c3f1f0fc730cd
noncomputable def c1160tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1009) c1160tll c1160tlr
noncomputable def c1160trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xff02f3c083f02cfc0b0f020c00b300203c08cf02
noncomputable def c1160trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc00c30fecc3f8c33e0c0f8033ec0cfbc33e
noncomputable def c1160tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261890) c1160trl c1160trr
noncomputable def c1160t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245762) c1160tl c1160tr
noncomputable def c1160S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1160t⟩
theorem c1160tll_closed : every (GhostNGram.checkLocal c1160M c1160S 2) c1160tll.values = true := by
  decide +kernel
theorem c1160tlr_closed : every (GhostNGram.checkLocal c1160M c1160S 2) c1160tlr.values = true := by
  decide +kernel
theorem c1160tl_closed : every (GhostNGram.checkLocal c1160M c1160S 2) c1160tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1009) c1160tll c1160tlr (by decide +kernel) c1160tll_closed c1160tlr_closed
theorem c1160trl_closed : every (GhostNGram.checkLocal c1160M c1160S 2) c1160trl.values = true := by
  decide +kernel
theorem c1160trr_closed : every (GhostNGram.checkLocal c1160M c1160S 2) c1160trr.values = true := by
  decide +kernel
theorem c1160tr_closed : every (GhostNGram.checkLocal c1160M c1160S 2) c1160tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261890) c1160trl c1160trr (by decide +kernel) c1160trl_closed c1160trr_closed
theorem c1160t_closed : every (GhostNGram.checkLocal c1160M c1160S 2) c1160t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245762) c1160tl c1160tr (by decide +kernel) c1160tl_closed c1160tr_closed
noncomputable def c1160 : VerifiedNonhalting4 := ⟨c1160M,
  GhostNGram.check_neverHalts c1160M c1160S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1160t_closed)⟩
noncomputable def c1161M : Machine 4 := unpackMachine4 291589497
noncomputable def c1161tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3cdc0f3403f1c0fc430cd3c0f000f1000c0f0300c3c300f1
noncomputable def c1161tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc00c0003c000fc00300cfb033ec3c0bcf020c0f830fe
noncomputable def c1161t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3842) c1161tl c1161tr
noncomputable def c1161S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0xfcf0fcc00), c1161t⟩
theorem c1161tl_closed : every (GhostNGram.checkLocal c1161M c1161S 2) c1161tl.values = true := by
  decide +kernel
theorem c1161tr_closed : every (GhostNGram.checkLocal c1161M c1161S 2) c1161tr.values = true := by
  decide +kernel
theorem c1161t_closed : every (GhostNGram.checkLocal c1161M c1161S 2) c1161t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3842) c1161tl c1161tr (by decide +kernel) c1161tl_closed c1161tr_closed
noncomputable def c1161 : VerifiedNonhalting4 := ⟨c1161M,
  GhostNGram.check_neverHalts c1161M c1161S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1161t_closed)⟩
noncomputable def c1162M : Machine 4 := unpackMachine4 419589497
noncomputable def c1162t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x30fefc00c303e00f340f0200cf800f100fc430f0000c0f0303c0f030cd
noncomputable def c1162S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0xf0c0), c1162t⟩
theorem c1162t_closed : every (GhostNGram.checkLocal c1162M c1162S 2) c1162t.values = true := by
  decide +kernel
noncomputable def c1162 : VerifiedNonhalting4 := ⟨c1162M,
  GhostNGram.check_neverHalts c1162M c1162S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1162t_closed)⟩
noncomputable def c1163M : Machine 4 := unpackMachine4 483589497
noncomputable def c1163t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc3fbf0030c0f803cd03c08033e3c03400f100fc430f0000c0f0303c0f030cd
noncomputable def c1163S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0xf0c0), c1163t⟩
theorem c1163t_closed : every (GhostNGram.checkLocal c1163M c1163S 2) c1163t.values = true := by
  decide +kernel
noncomputable def c1163 : VerifiedNonhalting4 := ⟨c1163M,
  GhostNGram.check_neverHalts c1163M c1163S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1163t_closed)⟩
noncomputable def c1164M : Machine 4 := unpackMachine4 803589497
noncomputable def c1164tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3cd0c33730cd30fc400f100fc7c3f1f00c4f03c300c430f0000c0f030cc3c3f031
noncomputable def c1164tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3f0330c3fb30fe30cf8303e00cfbc33e3fc083f02cfc0bf002f0f37300203c0bff02
noncomputable def c1164t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50125) c1164tl c1164tr
noncomputable def c1164S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0x3f3f30fc300), c1164t⟩
theorem c1164tl_closed : every (GhostNGram.checkLocal c1164M c1164S 2) c1164tl.values = true := by
  decide +kernel
theorem c1164tr_closed : every (GhostNGram.checkLocal c1164M c1164S 2) c1164tr.values = true := by
  decide +kernel
theorem c1164t_closed : every (GhostNGram.checkLocal c1164M c1164S 2) c1164t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50125) c1164tl c1164tr (by decide +kernel) c1164tl_closed c1164tr_closed
noncomputable def c1164 : VerifiedNonhalting4 := ⟨c1164M,
  GhostNGram.check_neverHalts c1164M c1164S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1164t_closed)⟩
noncomputable def c1165M : Machine 4 := unpackMachine4 867589497
noncomputable def c1165tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xc3cdcc33403cdf0fc403f130fc430cdf00c4f03c300c430f0000c0f030cc3c000f1
noncomputable def c1165tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcc3fbf033f0cf8033e30cf830feffc0b3f023fc080f02cc00bf0020fc08303e
noncomputable def c1165t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246733) c1165tl c1165tr
noncomputable def c1165S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0x3f3f30fc300), c1165t⟩
theorem c1165tl_closed : every (GhostNGram.checkLocal c1165M c1165S 2) c1165tl.values = true := by
  decide +kernel
theorem c1165tr_closed : every (GhostNGram.checkLocal c1165M c1165S 2) c1165tr.values = true := by
  decide +kernel
theorem c1165t_closed : every (GhostNGram.checkLocal c1165M c1165S 2) c1165t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246733) c1165tl c1165tr (by decide +kernel) c1165tl_closed c1165tr_closed
noncomputable def c1165 : VerifiedNonhalting4 := ⟨c1165M,
  GhostNGram.check_neverHalts c1165M c1165S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1165t_closed)⟩
noncomputable def c1166M : Machine 4 := unpackMachine4 931589497
noncomputable def c1166t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x30fefc0cc303e00f340f0200cf800f100fc430f0000c0f0303c0f030cd
noncomputable def c1166S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c1166t⟩
theorem c1166t_closed : every (GhostNGram.checkLocal c1166M c1166S 2) c1166t.values = true := by
  decide +kernel
noncomputable def c1166 : VerifiedNonhalting4 := ⟨c1166M,
  GhostNGram.check_neverHalts c1166M c1166S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1166t_closed)⟩
noncomputable def c1167M : Machine 4 := unpackMachine4 1187589497
noncomputable def c1167t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfc0ccf0fefc3f8033e03c08303e0c3f830cd003c403f13c0f000303c0c030f0fc0f003cd
noncomputable def c1167S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c1167t⟩
theorem c1167t_closed : every (GhostNGram.checkLocal c1167M c1167S 2) c1167t.values = true := by
  decide +kernel
noncomputable def c1167 : VerifiedNonhalting4 := ⟨c1167M,
  GhostNGram.check_neverHalts c1167M c1167S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1167t_closed)⟩
noncomputable def c1168M : Machine 4 := unpackMachine4 99749297
noncomputable def c1168tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xf02c0f34c3cdcc334c0f10c33403cd003c730f00c030f030000c300300c3c300f1
noncomputable def c1168tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc03f8c00330cf8033ec0cf800fe0c0fb03c230f0b3f0233c083f0200f0b303e
noncomputable def c1168t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 200450) c1168tl c1168tr
noncomputable def c1168S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 5 3 2 0x330ccc00), c1168t⟩
theorem c1168tl_closed : every (GhostNGram.checkLocal c1168M c1168S 2) c1168tl.values = true := by
  decide +kernel
theorem c1168tr_closed : every (GhostNGram.checkLocal c1168M c1168S 2) c1168tr.values = true := by
  decide +kernel
theorem c1168t_closed : every (GhostNGram.checkLocal c1168M c1168S 2) c1168t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 200450) c1168tl c1168tr (by decide +kernel) c1168tl_closed c1168tr_closed
noncomputable def c1168 : VerifiedNonhalting4 := ⟨c1168M,
  GhostNGram.check_neverHalts c1168M c1168S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1168t_closed)⟩
noncomputable def c1169M : Machine 4 := unpackMachine4 163749297
noncomputable def c1169tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xb00020c33403cdc0f370031003c430f0000c0f0300c03300f1
noncomputable def c1169tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xfe3000c303e00cfb033e33c0803c20c0080f02c3c0b03c2
noncomputable def c1169t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49154) c1169tl c1169tr
noncomputable def c1169S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xccc00), c1169t⟩
theorem c1169tl_closed : every (GhostNGram.checkLocal c1169M c1169S 2) c1169tl.values = true := by
  decide +kernel
theorem c1169tr_closed : every (GhostNGram.checkLocal c1169M c1169S 2) c1169tr.values = true := by
  decide +kernel
theorem c1169t_closed : every (GhostNGram.checkLocal c1169M c1169S 2) c1169t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49154) c1169tl c1169tr (by decide +kernel) c1169tl_closed c1169tr_closed
noncomputable def c1169 : VerifiedNonhalting4 := ⟨c1169M,
  GhostNGram.check_neverHalts c1169M c1169S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1169t_closed)⟩
noncomputable def c1170M : Machine 4 := unpackMachine4 227749297
noncomputable def c1170tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x830cd00f3703cd0c03000f1000c0f0300c3c300f1
noncomputable def c1170tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3000c033ec0cf800fe00f0b03c203c0b0f0233c08303e
noncomputable def c1170t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196610) c1170tl c1170tr
noncomputable def c1170S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xccc00), c1170t⟩
theorem c1170tl_closed : every (GhostNGram.checkLocal c1170M c1170S 2) c1170tl.values = true := by
  decide +kernel
theorem c1170tr_closed : every (GhostNGram.checkLocal c1170M c1170S 2) c1170tr.values = true := by
  decide +kernel
theorem c1170t_closed : every (GhostNGram.checkLocal c1170M c1170S 2) c1170t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196610) c1170tl c1170tr (by decide +kernel) c1170tl_closed c1170tr_closed
noncomputable def c1170 : VerifiedNonhalting4 := ⟨c1170M,
  GhostNGram.check_neverHalts c1170M c1170S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1170t_closed)⟩
noncomputable def c1171M : Machine 4 := unpackMachine4 291749297
noncomputable def c1171tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c0830cd00f3703cd0c03000f1000c0f0300c3c300f1
noncomputable def c1171tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3000c00fe0000f00030c0f8033e33c0803c2c0f0b033e
noncomputable def c1171t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 200450) c1171tl c1171tr
noncomputable def c1171S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xccc00), c1171t⟩
theorem c1171tl_closed : every (GhostNGram.checkLocal c1171M c1171S 2) c1171tl.values = true := by
  decide +kernel
theorem c1171tr_closed : every (GhostNGram.checkLocal c1171M c1171S 2) c1171tr.values = true := by
  decide +kernel
theorem c1171t_closed : every (GhostNGram.checkLocal c1171M c1171S 2) c1171t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 200450) c1171tl c1171tr (by decide +kernel) c1171tl_closed c1171tr_closed
noncomputable def c1171 : VerifiedNonhalting4 := ⟨c1171M,
  GhostNGram.check_neverHalts c1171M c1171S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1171t_closed)⟩
noncomputable def c1172M : Machine 4 := unpackMachine4 419749297
noncomputable def c1172tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3cd003c400cd0c33430f0000c030303c0c0300c
noncomputable def c1172tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3000c033e003f8003e03c0800c200f08303e
noncomputable def c1172t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 770) c1172tl c1172tr
noncomputable def c1172S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 2 3 2 0xc0), c1172t⟩
theorem c1172tl_closed : every (GhostNGram.checkLocal c1172M c1172S 2) c1172tl.values = true := by
  decide +kernel
theorem c1172tr_closed : every (GhostNGram.checkLocal c1172M c1172S 2) c1172tr.values = true := by
  decide +kernel
theorem c1172t_closed : every (GhostNGram.checkLocal c1172M c1172S 2) c1172t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 770) c1172tl c1172tr (by decide +kernel) c1172tl_closed c1172tr_closed
noncomputable def c1172 : VerifiedNonhalting4 := ⟨c1172M,
  GhostNGram.check_neverHalts c1172M c1172S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1172t_closed)⟩
noncomputable def c1173M : Machine 4 := unpackMachine4 483749297
noncomputable def c1173tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xb00020c33403cdc0f343031003c430f0000c0f0300c03300f1
noncomputable def c1173tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xfe3000c303e00cfb033ef3c0803c23c0080f02c3c0b03c2
noncomputable def c1173t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245762) c1173tl c1173tr
noncomputable def c1173S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 5 3 2 0xf0fcc00), c1173t⟩
theorem c1173tl_closed : every (GhostNGram.checkLocal c1173M c1173S 2) c1173tl.values = true := by
  decide +kernel
theorem c1173tr_closed : every (GhostNGram.checkLocal c1173M c1173S 2) c1173tr.values = true := by
  decide +kernel
theorem c1173t_closed : every (GhostNGram.checkLocal c1173M c1173S 2) c1173t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245762) c1173tl c1173tr (by decide +kernel) c1173tl_closed c1173tr_closed
noncomputable def c1173 : VerifiedNonhalting4 := ⟨c1173M,
  GhostNGram.check_neverHalts c1173M c1173S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1173t_closed)⟩
noncomputable def c1174M : Machine 4 := unpackMachine4 547749297
noncomputable def c1174tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x2c000830cd00f3703cd0c03000f1000c0f0300c3c300f1
noncomputable def c1174tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xfe3000c303e00cfb033e33c0803c20c0080f02c3c0b03c2
noncomputable def c1174t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49154) c1174tl c1174tr
noncomputable def c1174S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xccc00), c1174t⟩
theorem c1174tl_closed : every (GhostNGram.checkLocal c1174M c1174S 2) c1174tl.values = true := by
  decide +kernel
theorem c1174tr_closed : every (GhostNGram.checkLocal c1174M c1174S 2) c1174tr.values = true := by
  decide +kernel
theorem c1174t_closed : every (GhostNGram.checkLocal c1174M c1174S 2) c1174t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49154) c1174tl c1174tr (by decide +kernel) c1174tl_closed c1174tr_closed
noncomputable def c1174 : VerifiedNonhalting4 := ⟨c1174M,
  GhostNGram.check_neverHalts c1174M c1174S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1174t_closed)⟩
noncomputable def c1175M : Machine 4 := unpackMachine4 739749297
noncomputable def c1175tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xc0c0b03cd00c0830cdc0334c0cd00f3700f10c03000f13c0c000300c0c330300c3c000cd
noncomputable def c1175tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x300cf033e003f8303e000fb003e00cf803c2c0308c0c233c08330203c0b0f020030b03c2
noncomputable def c1175t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49922) c1175tl c1175tr
noncomputable def c1175S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xccc00), c1175t⟩
theorem c1175tl_closed : every (GhostNGram.checkLocal c1175M c1175S 2) c1175tl.values = true := by
  decide +kernel
theorem c1175tr_closed : every (GhostNGram.checkLocal c1175M c1175S 2) c1175tr.values = true := by
  decide +kernel
theorem c1175t_closed : every (GhostNGram.checkLocal c1175M c1175S 2) c1175t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49922) c1175tl c1175tr (by decide +kernel) c1175tl_closed c1175tr_closed
noncomputable def c1175 : VerifiedNonhalting4 := ⟨c1175M,
  GhostNGram.check_neverHalts c1175M c1175S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1175t_closed)⟩
noncomputable def c1176M : Machine 4 := unpackMachine4 803749297
noncomputable def c1176tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30cdcc0c400f1c03c730f0000c0f0300c3c0300c
noncomputable def c1176tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c00b0002f000bc3cd00f3703cd30f340002
noncomputable def c1176tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209101) c1176tll c1176tlr
noncomputable def c1176trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc3c23fc0803c2c0f083f02c3c08cf02f3c0b3f02
noncomputable def c1176trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x300cc00fec03f8c33e0c0f8033ec0cfbc33e
noncomputable def c1176tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246722) c1176trl c1176trr
noncomputable def c1176t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3842) c1176tl c1176tr
noncomputable def c1176S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0xfcc3f0cc00), c1176t⟩
theorem c1176tll_closed : every (GhostNGram.checkLocal c1176M c1176S 2) c1176tll.values = true := by
  decide +kernel
theorem c1176tlr_closed : every (GhostNGram.checkLocal c1176M c1176S 2) c1176tlr.values = true := by
  decide +kernel
theorem c1176tl_closed : every (GhostNGram.checkLocal c1176M c1176S 2) c1176tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209101) c1176tll c1176tlr (by decide +kernel) c1176tll_closed c1176tlr_closed
theorem c1176trl_closed : every (GhostNGram.checkLocal c1176M c1176S 2) c1176trl.values = true := by
  decide +kernel
theorem c1176trr_closed : every (GhostNGram.checkLocal c1176M c1176S 2) c1176trr.values = true := by
  decide +kernel
theorem c1176tr_closed : every (GhostNGram.checkLocal c1176M c1176S 2) c1176tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246722) c1176trl c1176trr (by decide +kernel) c1176trl_closed c1176trr_closed
theorem c1176t_closed : every (GhostNGram.checkLocal c1176M c1176S 2) c1176t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3842) c1176tl c1176tr (by decide +kernel) c1176tl_closed c1176tr_closed
noncomputable def c1176 : VerifiedNonhalting4 := ⟨c1176M,
  GhostNGram.check_neverHalts c1176M c1176S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1176t_closed)⟩
noncomputable def c1177M : Machine 4 := unpackMachine4 867749297
noncomputable def c1177tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xc0020000b0002c0f3730cd00f34c3cdc03c4300c003c430f0000c0f030cc3c030cd
noncomputable def c1177tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xc033003fb00fec0cf8303e00cf8c33ec0f0b3f0200f08cf0203c0b0f020fc08c3c2
noncomputable def c1177t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208898) c1177tl c1177tr
noncomputable def c1177S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 5 3 2 0x330ccc00), c1177t⟩
theorem c1177tl_closed : every (GhostNGram.checkLocal c1177M c1177S 2) c1177tl.values = true := by
  decide +kernel
theorem c1177tr_closed : every (GhostNGram.checkLocal c1177M c1177S 2) c1177tr.values = true := by
  decide +kernel
theorem c1177t_closed : every (GhostNGram.checkLocal c1177M c1177S 2) c1177t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208898) c1177tl c1177tr (by decide +kernel) c1177tl_closed c1177tr_closed
noncomputable def c1177 : VerifiedNonhalting4 := ⟨c1177M,
  GhostNGram.check_neverHalts c1177M c1177S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1177t_closed)⟩
noncomputable def c1178M : Machine 4 := unpackMachine4 931749297
noncomputable def c1178tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xcf0203c0b0f02c0f3730cd00f34c3cdc03c4300c003c430f0000c0f030cc3c030cd
noncomputable def c1178tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3c0cff033300cc00fec03fb3033c0cf8303e00cfb03c2cfc0803c230f08c33e
noncomputable def c1178t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16130) c1178tl c1178tr
noncomputable def c1178S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0x3f3f30ccc00), c1178t⟩
theorem c1178tl_closed : every (GhostNGram.checkLocal c1178M c1178S 2) c1178tl.values = true := by
  decide +kernel
theorem c1178tr_closed : every (GhostNGram.checkLocal c1178M c1178S 2) c1178tr.values = true := by
  decide +kernel
theorem c1178t_closed : every (GhostNGram.checkLocal c1178M c1178S 2) c1178t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16130) c1178tl c1178tr (by decide +kernel) c1178tl_closed c1178tr_closed
noncomputable def c1178 : VerifiedNonhalting4 := ⟨c1178M,
  GhostNGram.check_neverHalts c1178M c1178S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1178t_closed)⟩
noncomputable def c1179M : Machine 4 := unpackMachine4 1059749297
noncomputable def c1179t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xfe300cc303e03c0803c200cf800f10c33430f0000c0f0300c03003cd
noncomputable def c1179S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 2 3 2 0xc0), c1179t⟩
theorem c1179t_closed : every (GhostNGram.checkLocal c1179M c1179S 2) c1179t.values = true := by
  decide +kernel
noncomputable def c1179 : VerifiedNonhalting4 := ⟨c1179M,
  GhostNGram.check_neverHalts c1179M c1179S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1179t_closed)⟩
noncomputable def c1180M : Machine 4 := unpackMachine4 1187749297
noncomputable def c1180tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc03c4300c003c4f030000c03030cc0c030f0
noncomputable def c1180tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30c080302c0c0803cdc0334c0cd0c33703cd
noncomputable def c1180tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 205) c1180tll c1180tlr
noncomputable def c1180trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf08c0c20c30800c203c0b0f0233c0b00c2
noncomputable def c1180trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x300cf033e003f8303e000fb003e300f8033e
noncomputable def c1180tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197570) c1180trl c1180trr
noncomputable def c1180t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13058) c1180tl c1180tr
noncomputable def c1180S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xccc00), c1180t⟩
theorem c1180tll_closed : every (GhostNGram.checkLocal c1180M c1180S 2) c1180tll.values = true := by
  decide +kernel
theorem c1180tlr_closed : every (GhostNGram.checkLocal c1180M c1180S 2) c1180tlr.values = true := by
  decide +kernel
theorem c1180tl_closed : every (GhostNGram.checkLocal c1180M c1180S 2) c1180tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 205) c1180tll c1180tlr (by decide +kernel) c1180tll_closed c1180tlr_closed
theorem c1180trl_closed : every (GhostNGram.checkLocal c1180M c1180S 2) c1180trl.values = true := by
  decide +kernel
theorem c1180trr_closed : every (GhostNGram.checkLocal c1180M c1180S 2) c1180trr.values = true := by
  decide +kernel
theorem c1180tr_closed : every (GhostNGram.checkLocal c1180M c1180S 2) c1180tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197570) c1180trl c1180trr (by decide +kernel) c1180trl_closed c1180trr_closed
theorem c1180t_closed : every (GhostNGram.checkLocal c1180M c1180S 2) c1180t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13058) c1180tl c1180tr (by decide +kernel) c1180tl_closed c1180tr_closed
noncomputable def c1180 : VerifiedNonhalting4 := ⟨c1180M,
  GhostNGram.check_neverHalts c1180M c1180S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1180t_closed)⟩
noncomputable def c1181M : Machine 4 := unpackMachine4 7715749397
noncomputable def c1181tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f300f13c33ff03030cccf3c3f3033c3c3000c0c303cc0ff0
noncomputable def c1181tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3c30f03f833e3cf83fe00f80c20f08fcd33343cd0c08c3e
noncomputable def c1181t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c1181tl c1181tr
noncomputable def c1181S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1181t⟩
theorem c1181tl_closed : every (GhostNGram.checkLocal c1181M c1181S 1) c1181tl.values = true := by
  decide +kernel
theorem c1181tr_closed : every (GhostNGram.checkLocal c1181M c1181S 1) c1181tr.values = true := by
  decide +kernel
theorem c1181t_closed : every (GhostNGram.checkLocal c1181M c1181S 1) c1181t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c1181tl c1181tr (by decide +kernel) c1181tl_closed c1181tr_closed
noncomputable def c1181 : VerifiedNonhalting4 := ⟨c1181M,
  GhostNGram.check_neverHalts c1181M c1181S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1181t_closed)⟩
noncomputable def c1182M : Machine 4 := unpackMachine4 163749497
noncomputable def c1182tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30cdf00c400f1c03c730f0000c0f0300c3c0303c
noncomputable def c1182tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcc00b00023000bc3cd00f3703cd30f340002
noncomputable def c1182tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209101) c1182tll c1182tlr
noncomputable def c1182trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc3c23fc0803c2c0f083f02c3c08cf02f3c0b3f02
noncomputable def c1182trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c00c00fec03f8c33e0c0f8033ec0cfbc33e
noncomputable def c1182tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246722) c1182trl c1182trr
noncomputable def c1182t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3842) c1182tl c1182tr
noncomputable def c1182S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0xfcc3f0cc00), c1182t⟩
theorem c1182tll_closed : every (GhostNGram.checkLocal c1182M c1182S 2) c1182tll.values = true := by
  decide +kernel
theorem c1182tlr_closed : every (GhostNGram.checkLocal c1182M c1182S 2) c1182tlr.values = true := by
  decide +kernel
theorem c1182tl_closed : every (GhostNGram.checkLocal c1182M c1182S 2) c1182tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209101) c1182tll c1182tlr (by decide +kernel) c1182tll_closed c1182tlr_closed
theorem c1182trl_closed : every (GhostNGram.checkLocal c1182M c1182S 2) c1182trl.values = true := by
  decide +kernel
theorem c1182trr_closed : every (GhostNGram.checkLocal c1182M c1182S 2) c1182trr.values = true := by
  decide +kernel
theorem c1182tr_closed : every (GhostNGram.checkLocal c1182M c1182S 2) c1182tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246722) c1182trl c1182trr (by decide +kernel) c1182trl_closed c1182trr_closed
theorem c1182t_closed : every (GhostNGram.checkLocal c1182M c1182S 2) c1182t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3842) c1182tl c1182tr (by decide +kernel) c1182tl_closed c1182tr_closed
noncomputable def c1182 : VerifiedNonhalting4 := ⟨c1182M,
  GhostNGram.check_neverHalts c1182M c1182S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1182t_closed)⟩
noncomputable def c1183M : Machine 4 := unpackMachine4 227749497
noncomputable def c1183tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x2c000830cd00f3703cd0c0f000f1000c0f0300c3c300f1
noncomputable def c1183tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c00c033ec0cf800fe00f0b03c203c0b0f02f3c08303e
noncomputable def c1183t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245762) c1183tl c1183tr
noncomputable def c1183S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 5 3 2 0xf0fcc00), c1183t⟩
theorem c1183tl_closed : every (GhostNGram.checkLocal c1183M c1183S 2) c1183tl.values = true := by
  decide +kernel
theorem c1183tr_closed : every (GhostNGram.checkLocal c1183M c1183S 2) c1183tr.values = true := by
  decide +kernel
theorem c1183t_closed : every (GhostNGram.checkLocal c1183M c1183S 2) c1183t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245762) c1183tl c1183tr (by decide +kernel) c1183tl_closed c1183tr_closed
noncomputable def c1183 : VerifiedNonhalting4 := ⟨c1183M,
  GhostNGram.check_neverHalts c1183M c1183S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1183t_closed)⟩
noncomputable def c1184M : Machine 4 := unpackMachine4 291749497
noncomputable def c1184tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf02c3c0830cd00f3703cd0c0f000f1000c0f0300c3c300f1
noncomputable def c1184tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c00c0003c000fc00300cfb033e00f0b03c20c0f800fe
noncomputable def c1184t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 249602) c1184tl c1184tr
noncomputable def c1184S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 5 3 2 0xf0fcc00), c1184t⟩
theorem c1184tl_closed : every (GhostNGram.checkLocal c1184M c1184S 2) c1184tl.values = true := by
  decide +kernel
theorem c1184tr_closed : every (GhostNGram.checkLocal c1184M c1184S 2) c1184tr.values = true := by
  decide +kernel
theorem c1184t_closed : every (GhostNGram.checkLocal c1184M c1184S 2) c1184t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 249602) c1184tl c1184tr (by decide +kernel) c1184tl_closed c1184tr_closed
noncomputable def c1184 : VerifiedNonhalting4 := ⟨c1184M,
  GhostNGram.check_neverHalts c1184M c1184S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1184t_closed)⟩
noncomputable def c1185M : Machine 4 := unpackMachine4 419749497
noncomputable def c1185t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xfe3c00c303e03c0803c200cf800f10c33430f0000c0f0300c0f003cd
noncomputable def c1185S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 2 3 2 0xc0), c1185t⟩
theorem c1185t_closed : every (GhostNGram.checkLocal c1185M c1185S 2) c1185t.values = true := by
  decide +kernel
noncomputable def c1185 : VerifiedNonhalting4 := ⟨c1185M,
  GhostNGram.check_neverHalts c1185M c1185S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1185t_closed)⟩
noncomputable def c1186M : Machine 4 := unpackMachine4 483749497
noncomputable def c1186tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30cd003c4300d0033430f0000c030303c0c0303c
noncomputable def c1186tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf0030c0f8033e003f803c200c080f0200308003e
noncomputable def c1186t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 973) c1186tl c1186tr
noncomputable def c1186S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 2 3 2 0xc0), c1186t⟩
theorem c1186tl_closed : every (GhostNGram.checkLocal c1186M c1186S 2) c1186tl.values = true := by
  decide +kernel
theorem c1186tr_closed : every (GhostNGram.checkLocal c1186M c1186S 2) c1186tr.values = true := by
  decide +kernel
theorem c1186t_closed : every (GhostNGram.checkLocal c1186M c1186S 2) c1186t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 973) c1186tl c1186tr (by decide +kernel) c1186tl_closed c1186tr_closed
noncomputable def c1186 : VerifiedNonhalting4 := ⟨c1186M,
  GhostNGram.check_neverHalts c1186M c1186S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1186t_closed)⟩
noncomputable def c1187M : Machine 4 := unpackMachine4 547749497
noncomputable def c1187t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xfe3c00c303e03c0803c200cf800f10c33430f0000c0f0300c0f003cd
noncomputable def c1187S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 2 3 2 0xc0), c1187t⟩
theorem c1187t_closed : every (GhostNGram.checkLocal c1187M c1187S 2) c1187t.values = true := by
  decide +kernel
noncomputable def c1187 : VerifiedNonhalting4 := ⟨c1187M,
  GhostNGram.check_neverHalts c1187M c1187S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1187t_closed)⟩
noncomputable def c1188M : Machine 4 := unpackMachine4 803749497
noncomputable def c1188tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xb00020c33403cdc0f37f031003c430f0000c0f0300c0f300f1
noncomputable def c1188tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xfe3c0cc303e00cfb033ef3c0803c2fc0080f02c3c0b03c2
noncomputable def c1188t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245762) c1188tl c1188tr
noncomputable def c1188S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0xfcf0fcc00), c1188t⟩
theorem c1188tl_closed : every (GhostNGram.checkLocal c1188M c1188S 2) c1188tl.values = true := by
  decide +kernel
theorem c1188tr_closed : every (GhostNGram.checkLocal c1188M c1188S 2) c1188tr.values = true := by
  decide +kernel
theorem c1188t_closed : every (GhostNGram.checkLocal c1188M c1188S 2) c1188t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245762) c1188tl c1188tr (by decide +kernel) c1188tl_closed c1188tr_closed
noncomputable def c1188 : VerifiedNonhalting4 := ⟨c1188M,
  GhostNGram.check_neverHalts c1188M c1188S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1188t_closed)⟩
noncomputable def c1189M : Machine 4 := unpackMachine4 867749497
noncomputable def c1189tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x2c000830cd00f3703cd0c0f000f1000c0f0300c3c300f1
noncomputable def c1189tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xfe3c0cc303e00cfb033ef3c0803c2fc0080f02c3c0b03c2
noncomputable def c1189t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245762) c1189tl c1189tr
noncomputable def c1189S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0xfcf0fcc00), c1189t⟩
theorem c1189tl_closed : every (GhostNGram.checkLocal c1189M c1189S 2) c1189tl.values = true := by
  decide +kernel
theorem c1189tr_closed : every (GhostNGram.checkLocal c1189M c1189S 2) c1189tr.values = true := by
  decide +kernel
theorem c1189t_closed : every (GhostNGram.checkLocal c1189M c1189S 2) c1189t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245762) c1189tl c1189tr (by decide +kernel) c1189tl_closed c1189tr_closed
noncomputable def c1189 : VerifiedNonhalting4 := ⟨c1189M,
  GhostNGram.check_neverHalts c1189M c1189S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1189t_closed)⟩
noncomputable def c1190M : Machine 4 := unpackMachine4 931749497
noncomputable def c1190t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3c0cff03300cf803c20c0f800fe00f3400f10c33430f0000c0f0300c0f00f02
noncomputable def c1190S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c1190t⟩
theorem c1190t_closed : every (GhostNGram.checkLocal c1190M c1190S 2) c1190t.values = true := by
  decide +kernel
noncomputable def c1190 : VerifiedNonhalting4 := ⟨c1190M,
  GhostNGram.check_neverHalts c1190M c1190S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1190t_closed)⟩
noncomputable def c1191M : Machine 4 := unpackMachine4 1123749497
noncomputable def c1191t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xfe3c0cc303e03c0803c200cf800f10c33430f0000c0f0300c0f003cd
noncomputable def c1191S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 2 3 2 0xc0), c1191t⟩
theorem c1191t_closed : every (GhostNGram.checkLocal c1191M c1191S 2) c1191t.values = true := by
  decide +kernel
noncomputable def c1191 : VerifiedNonhalting4 := ⟨c1191M,
  GhostNGram.check_neverHalts c1191M c1191S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1191t_closed)⟩
noncomputable def c1192M : Machine 4 := unpackMachine4 1187749497
noncomputable def c1192tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3cdfc0f000f10c334303c000c0f0300c3c0f03c
noncomputable def c1192tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f0333c3fbf0fe3c0cc00fe00f08303e00cf830fe
noncomputable def c1192t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3842) c1192tl c1192tr
noncomputable def c1192S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c1192t⟩
theorem c1192tl_closed : every (GhostNGram.checkLocal c1192M c1192S 2) c1192tl.values = true := by
  decide +kernel
theorem c1192tr_closed : every (GhostNGram.checkLocal c1192M c1192S 2) c1192tr.values = true := by
  decide +kernel
theorem c1192t_closed : every (GhostNGram.checkLocal c1192M c1192S 2) c1192t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3842) c1192tl c1192tr (by decide +kernel) c1192tl_closed c1192tr_closed
noncomputable def c1192 : VerifiedNonhalting4 := ⟨c1192M,
  GhostNGram.check_neverHalts c1192M c1192S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1192t_closed)⟩
noncomputable def c1193M : Machine 4 := unpackMachine4 7715749597
noncomputable def c1193tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf133f0ffc30f0ff0ffc0f3c33c0f30fcc3c3000c0c300cc3cf0
noncomputable def c1193tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33c3cf03f833e3cf83fe00f80c20f08fcd33343cd0c08c3e
noncomputable def c1193t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c1193tl c1193tr
noncomputable def c1193S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1193t⟩
theorem c1193tl_closed : every (GhostNGram.checkLocal c1193M c1193S 1) c1193tl.values = true := by
  decide +kernel
theorem c1193tr_closed : every (GhostNGram.checkLocal c1193M c1193S 1) c1193tr.values = true := by
  decide +kernel
theorem c1193t_closed : every (GhostNGram.checkLocal c1193M c1193S 1) c1193t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c1193tl c1193tr (by decide +kernel) c1193tl_closed c1193tr_closed
noncomputable def c1193 : VerifiedNonhalting4 := ⟨c1193M,
  GhostNGram.check_neverHalts c1193M c1193S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1193t_closed)⟩
noncomputable def c1194M : Machine 4 := unpackMachine4 99909257
noncomputable def c1194tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33cd33343cd00340f1c3c40cd0f3000c0330cf000c3c303fc0031
noncomputable def c1194tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0f3c3030c003c00f0c30cf8f0230f8302c008c02cc0b33e
noncomputable def c1194t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 2) c1194tl c1194tr
noncomputable def c1194S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c1194t⟩
theorem c1194tl_closed : every (GhostNGram.checkLocal c1194M c1194S 1) c1194tl.values = true := by
  decide +kernel
theorem c1194tr_closed : every (GhostNGram.checkLocal c1194M c1194S 1) c1194tr.values = true := by
  decide +kernel
theorem c1194t_closed : every (GhostNGram.checkLocal c1194M c1194S 1) c1194t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 2) c1194tl c1194tr (by decide +kernel) c1194tl_closed c1194tr_closed
noncomputable def c1194 : VerifiedNonhalting4 := ⟨c1194M,
  GhostNGram.check_neverHalts c1194M c1194S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1194t_closed)⟩
noncomputable def c1195M : Machine 4 := unpackMachine4 99909277
noncomputable def c1195tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccc0030c0c0330cf000c0c30f0c0ff0
noncomputable def c1195tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf34ccd0f340cd3f300f1c3c70cd
noncomputable def c1195tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 972) c1195tll c1195tlr
noncomputable def c1195trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x333ec0f8c3e0cf8f02c008302cc0803e
noncomputable def c1195trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf0f0c30f0c003c3f83fecff80c3
noncomputable def c1195tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c1195trl c1195trr
noncomputable def c1195t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 2) c1195tl c1195tr
noncomputable def c1195S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c1195t⟩
theorem c1195tll_closed : every (GhostNGram.checkLocal c1195M c1195S 1) c1195tll.values = true := by
  decide +kernel
theorem c1195tlr_closed : every (GhostNGram.checkLocal c1195M c1195S 1) c1195tlr.values = true := by
  decide +kernel
theorem c1195tl_closed : every (GhostNGram.checkLocal c1195M c1195S 1) c1195tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 972) c1195tll c1195tlr (by decide +kernel) c1195tll_closed c1195tlr_closed
theorem c1195trl_closed : every (GhostNGram.checkLocal c1195M c1195S 1) c1195trl.values = true := by
  decide +kernel
theorem c1195trr_closed : every (GhostNGram.checkLocal c1195M c1195S 1) c1195trr.values = true := by
  decide +kernel
theorem c1195tr_closed : every (GhostNGram.checkLocal c1195M c1195S 1) c1195tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c1195trl c1195trr (by decide +kernel) c1195trl_closed c1195trr_closed
theorem c1195t_closed : every (GhostNGram.checkLocal c1195M c1195S 1) c1195t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 2) c1195tl c1195tr (by decide +kernel) c1195tl_closed c1195tr_closed
noncomputable def c1195 : VerifiedNonhalting4 := ⟨c1195M,
  GhostNGram.check_neverHalts c1195M c1195S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1195t_closed)⟩
noncomputable def c1196M : Machine 4 := unpackMachine4 99909457
noncomputable def c1196tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfc3fc3ff000f0cf000c0c30f0c3cf0
noncomputable def c1196tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cdc334ccdf334c0d30c40f1c3c40cd
noncomputable def c1196tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1020) c1196tll c1196tlr
noncomputable def c1196trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303e3c0bf0200f83023f37fcdf00b302
noncomputable def c1196trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33c3030f0c30f0ff3e0cfb33e3cfb003
noncomputable def c1196tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c1196trl c1196trr
noncomputable def c1196t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13261) c1196tl c1196tr
noncomputable def c1196S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1196t⟩
theorem c1196tll_closed : every (GhostNGram.checkLocal c1196M c1196S 1) c1196tll.values = true := by
  decide +kernel
theorem c1196tlr_closed : every (GhostNGram.checkLocal c1196M c1196S 1) c1196tlr.values = true := by
  decide +kernel
theorem c1196tl_closed : every (GhostNGram.checkLocal c1196M c1196S 1) c1196tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1020) c1196tll c1196tlr (by decide +kernel) c1196tll_closed c1196tlr_closed
theorem c1196trl_closed : every (GhostNGram.checkLocal c1196M c1196S 1) c1196trl.values = true := by
  decide +kernel
theorem c1196trr_closed : every (GhostNGram.checkLocal c1196M c1196S 1) c1196trr.values = true := by
  decide +kernel
theorem c1196tr_closed : every (GhostNGram.checkLocal c1196M c1196S 1) c1196tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c1196trl c1196trr (by decide +kernel) c1196trl_closed c1196trr_closed
theorem c1196t_closed : every (GhostNGram.checkLocal c1196M c1196S 1) c1196t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13261) c1196tl c1196tr (by decide +kernel) c1196tl_closed c1196tr_closed
noncomputable def c1196 : VerifiedNonhalting4 := ⟨c1196M,
  GhostNGram.check_neverHalts c1196M c1196S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1196t_closed)⟩
noncomputable def c1197M : Machine 4 := unpackMachine4 99909477
noncomputable def c1197tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3f003cf0f00fcf3c0ff000c3c3033c3ff0
noncomputable def c1197tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcd0f373cd3f34ccdfff00f1c3c7ccd
noncomputable def c1197tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1020) c1197tll c1197tlr
noncomputable def c1197trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cfbc3e0cfb33e3c0bf02f008302cc08c3e
noncomputable def c1197trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33c3030f0c30f0fffe33fbcfe3ffb003
noncomputable def c1197tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16190) c1197trl c1197trr
noncomputable def c1197t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c1197tl c1197tr
noncomputable def c1197S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1197t⟩
theorem c1197tll_closed : every (GhostNGram.checkLocal c1197M c1197S 1) c1197tll.values = true := by
  decide +kernel
theorem c1197tlr_closed : every (GhostNGram.checkLocal c1197M c1197S 1) c1197tlr.values = true := by
  decide +kernel
theorem c1197tl_closed : every (GhostNGram.checkLocal c1197M c1197S 1) c1197tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1020) c1197tll c1197tlr (by decide +kernel) c1197tll_closed c1197tlr_closed
theorem c1197trl_closed : every (GhostNGram.checkLocal c1197M c1197S 1) c1197trl.values = true := by
  decide +kernel
theorem c1197trr_closed : every (GhostNGram.checkLocal c1197M c1197S 1) c1197trr.values = true := by
  decide +kernel
theorem c1197tr_closed : every (GhostNGram.checkLocal c1197M c1197S 1) c1197tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16190) c1197trl c1197trr (by decide +kernel) c1197trl_closed c1197trr_closed
theorem c1197t_closed : every (GhostNGram.checkLocal c1197M c1197S 1) c1197t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c1197tl c1197tr (by decide +kernel) c1197tl_closed c1197tr_closed
noncomputable def c1197 : VerifiedNonhalting4 := ⟨c1197M,
  GhostNGram.check_neverHalts c1197M c1197S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1197t_closed)⟩
noncomputable def c1198M : Machine 4 := unpackMachine4 99909597
noncomputable def c1198t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c30cf80c30c08ccd0f34c3e0ff003c03f0cf000c3c303fc00f1
noncomputable def c1198S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1198t⟩
theorem c1198t_closed : every (GhostNGram.checkLocal c1198M c1198S 1) c1198t.values = true := by
  decide +kernel
noncomputable def c1198 : VerifiedNonhalting4 := ⟨c1198M,
  GhostNGram.check_neverHalts c1198M c1198S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1198t_closed)⟩
noncomputable def c1199M : Machine 4 := unpackMachine4 163909217
noncomputable def c1199tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33cd0008ccd00340cd0f3403103c4cf000c3c303fc30f1
noncomputable def c1199tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c3cf0c0c3000f003c30cc3e0cfb30230083023c0b33e
noncomputable def c1199t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12290) c1199tl c1199tr
noncomputable def c1199S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c1199t⟩
theorem c1199tl_closed : every (GhostNGram.checkLocal c1199M c1199S 1) c1199tl.values = true := by
  decide +kernel
theorem c1199tr_closed : every (GhostNGram.checkLocal c1199M c1199S 1) c1199tr.values = true := by
  decide +kernel
theorem c1199t_closed : every (GhostNGram.checkLocal c1199M c1199S 1) c1199t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12290) c1199tl c1199tr (by decide +kernel) c1199tl_closed c1199tr_closed
noncomputable def c1199 : VerifiedNonhalting4 := ⟨c1199M,
  GhostNGram.check_neverHalts c1199M c1199S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1199t_closed)⟩
noncomputable def c1200M : Machine 4 := unpackMachine4 227909237
noncomputable def c1200tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x300c3030ff0ffc000cf0c0cf000c303030c3cf0
noncomputable def c1200tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcdc3370f133c7cf1cf30fccc330ccc0f300f1
noncomputable def c1200tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 204) c1200tll c1200tlr
noncomputable def c1200trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3e30fb3023c0bf023f37fcdf3343cdcf34302
noncomputable def c1200trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf0c0c3c30c3c3fcf80fe0cfb33e3cf83fe
noncomputable def c1200tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c1200trl c1200trr
noncomputable def c1200t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c1200tl c1200tr
noncomputable def c1200S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1200t⟩
theorem c1200tll_closed : every (GhostNGram.checkLocal c1200M c1200S 1) c1200tll.values = true := by
  decide +kernel
theorem c1200tlr_closed : every (GhostNGram.checkLocal c1200M c1200S 1) c1200tlr.values = true := by
  decide +kernel
theorem c1200tl_closed : every (GhostNGram.checkLocal c1200M c1200S 1) c1200tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 204) c1200tll c1200tlr (by decide +kernel) c1200tll_closed c1200tlr_closed
theorem c1200trl_closed : every (GhostNGram.checkLocal c1200M c1200S 1) c1200trl.values = true := by
  decide +kernel
theorem c1200trr_closed : every (GhostNGram.checkLocal c1200M c1200S 1) c1200trr.values = true := by
  decide +kernel
theorem c1200tr_closed : every (GhostNGram.checkLocal c1200M c1200S 1) c1200tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c1200trl c1200trr (by decide +kernel) c1200trl_closed c1200trr_closed
theorem c1200t_closed : every (GhostNGram.checkLocal c1200M c1200S 1) c1200t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c1200tl c1200tr (by decide +kernel) c1200tl_closed c1200tr_closed
noncomputable def c1200 : VerifiedNonhalting4 := ⟨c1200M,
  GhostNGram.check_neverHalts c1200M c1200S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1200t_closed)⟩
noncomputable def c1201M : Machine 4 := unpackMachine4 227909257
noncomputable def c1201tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f30c0c3330cf000c0c30f0c0ff0
noncomputable def c1201tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf34ccd0f340cd03c70f1c0370cd
noncomputable def c1201tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12337) c1201tll c1201tlr
noncomputable def c1201tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcf0f0c30f0f0030ff8003030f33e30f833e3c08c020c0b30200f80fe
noncomputable def c1201t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 2) c1201tl c1201tr
noncomputable def c1201S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c1201t⟩
theorem c1201tll_closed : every (GhostNGram.checkLocal c1201M c1201S 1) c1201tll.values = true := by
  decide +kernel
theorem c1201tlr_closed : every (GhostNGram.checkLocal c1201M c1201S 1) c1201tlr.values = true := by
  decide +kernel
theorem c1201tl_closed : every (GhostNGram.checkLocal c1201M c1201S 1) c1201tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12337) c1201tll c1201tlr (by decide +kernel) c1201tll_closed c1201tlr_closed
theorem c1201tr_closed : every (GhostNGram.checkLocal c1201M c1201S 1) c1201tr.values = true := by
  decide +kernel
theorem c1201t_closed : every (GhostNGram.checkLocal c1201M c1201S 1) c1201t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 2) c1201tl c1201tr (by decide +kernel) c1201tl_closed c1201tr_closed
noncomputable def c1201 : VerifiedNonhalting4 := ⟨c1201M,
  GhostNGram.check_neverHalts c1201M c1201S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1201t_closed)⟩
noncomputable def c1202M : Machine 4 := unpackMachine4 227909277
noncomputable def c1202tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f30c0c3330cf000c0c30f0c0ff0
noncomputable def c1202tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc00b3cd0008ccdc3c40cdc3343cd
noncomputable def c1202tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c1202tll c1202tlr
noncomputable def c1202tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcf0f0c30f0c0030ffb3fe030c0fe0cfb33ec0fb3023c0803e30fb0fe
noncomputable def c1202t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 770) c1202tl c1202tr
noncomputable def c1202S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c1202t⟩
theorem c1202tll_closed : every (GhostNGram.checkLocal c1202M c1202S 1) c1202tll.values = true := by
  decide +kernel
theorem c1202tlr_closed : every (GhostNGram.checkLocal c1202M c1202S 1) c1202tlr.values = true := by
  decide +kernel
theorem c1202tl_closed : every (GhostNGram.checkLocal c1202M c1202S 1) c1202tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c1202tll c1202tlr (by decide +kernel) c1202tll_closed c1202tlr_closed
theorem c1202tr_closed : every (GhostNGram.checkLocal c1202M c1202S 1) c1202tr.values = true := by
  decide +kernel
theorem c1202t_closed : every (GhostNGram.checkLocal c1202M c1202S 1) c1202t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 770) c1202tl c1202tr (by decide +kernel) c1202tl_closed c1202tr_closed
noncomputable def c1202 : VerifiedNonhalting4 := ⟨c1202M,
  GhostNGram.check_neverHalts c1202M c1202S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1202t_closed)⟩
noncomputable def c1203M : Machine 4 := unpackMachine4 227909297
noncomputable def c1203tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x2c000830cd00f3703cd0c03000f1000c0f0300c3c300f1
noncomputable def c1203tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc0f0c00033000c03c300cfb033ec3c08cf020c0f800fe
noncomputable def c1203t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3842) c1203tl c1203tr
noncomputable def c1203S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xccc00), c1203t⟩
theorem c1203tl_closed : every (GhostNGram.checkLocal c1203M c1203S 2) c1203tl.values = true := by
  decide +kernel
theorem c1203tr_closed : every (GhostNGram.checkLocal c1203M c1203S 2) c1203tr.values = true := by
  decide +kernel
theorem c1203t_closed : every (GhostNGram.checkLocal c1203M c1203S 2) c1203t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3842) c1203tl c1203tr (by decide +kernel) c1203tl_closed c1203tr_closed
noncomputable def c1203 : VerifiedNonhalting4 := ⟨c1203M,
  GhostNGram.check_neverHalts c1203M c1203S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1203t_closed)⟩
noncomputable def c1204M : Machine 4 := unpackMachine4 227909337
noncomputable def c1204tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3c30ccc3033ff0003030cf3c3f3033c3c3000c0c303cc0ff0
noncomputable def c1204tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30c3c303f833e3cf83fe00f8fcd0c08ccd03c40cd0f34c3e
noncomputable def c1204t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4044) c1204tl c1204tr
noncomputable def c1204S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1204t⟩
theorem c1204tl_closed : every (GhostNGram.checkLocal c1204M c1204S 1) c1204tl.values = true := by
  decide +kernel
theorem c1204tr_closed : every (GhostNGram.checkLocal c1204M c1204S 1) c1204tr.values = true := by
  decide +kernel
theorem c1204t_closed : every (GhostNGram.checkLocal c1204M c1204S 1) c1204t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4044) c1204tl c1204tr (by decide +kernel) c1204tl_closed c1204tr_closed
noncomputable def c1204 : VerifiedNonhalting4 := ⟨c1204M,
  GhostNGram.check_neverHalts c1204M c1204S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1204t_closed)⟩
noncomputable def c1205M : Machine 4 := unpackMachine4 227909357
noncomputable def c1205t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3c3003f800030c0f8000203c08033e0c33400f10003430f0000c0f0300c03003cd
noncomputable def c1205S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 2 3 2 0xc0), c1205t⟩
theorem c1205t_closed : every (GhostNGram.checkLocal c1205M c1205S 2) c1205t.values = true := by
  decide +kernel
noncomputable def c1205 : VerifiedNonhalting4 := ⟨c1205M,
  GhostNGram.check_neverHalts c1205M c1205S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1205t_closed)⟩
noncomputable def c1206M : Machine 4 := unpackMachine4 227909377
noncomputable def c1206tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x334ccc3f300f133c0ff000c0c30f0c0c0c
noncomputable def c1206tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c303f83fe030cc3e0f3430200f833e
noncomputable def c1206t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c1206tl c1206tr
noncomputable def c1206S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1206t⟩
theorem c1206tl_closed : every (GhostNGram.checkLocal c1206M c1206S 1) c1206tl.values = true := by
  decide +kernel
theorem c1206tr_closed : every (GhostNGram.checkLocal c1206M c1206S 1) c1206tr.values = true := by
  decide +kernel
theorem c1206t_closed : every (GhostNGram.checkLocal c1206M c1206S 1) c1206t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c1206tl c1206tr (by decide +kernel) c1206tl_closed c1206tr_closed
noncomputable def c1206 : VerifiedNonhalting4 := ⟨c1206M,
  GhostNGram.check_neverHalts c1206M c1206S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1206t_closed)⟩
noncomputable def c1207M : Machine 4 := unpackMachine4 227909437
noncomputable def c1207tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcdfff00f1f3f3c3c33f0ffcffc3cf03fc3c3000c0c3033c0c3c
noncomputable def c1207tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30c3c303f8f3efcf83fe30f830200f8fcdf3343cdff3433e
noncomputable def c1207t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c1207tl c1207tr
noncomputable def c1207S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1207t⟩
theorem c1207tl_closed : every (GhostNGram.checkLocal c1207M c1207S 1) c1207tl.values = true := by
  decide +kernel
theorem c1207tr_closed : every (GhostNGram.checkLocal c1207M c1207S 1) c1207tr.values = true := by
  decide +kernel
theorem c1207t_closed : every (GhostNGram.checkLocal c1207M c1207S 1) c1207t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c1207tl c1207tr (by decide +kernel) c1207tl_closed c1207tr_closed
noncomputable def c1207 : VerifiedNonhalting4 := ⟨c1207M,
  GhostNGram.check_neverHalts c1207M c1207S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1207t_closed)⟩
noncomputable def c1208M : Machine 4 := unpackMachine4 227909457
noncomputable def c1208tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ff3ff030f0cfc33c3cf000c0c30f0c0ff0
noncomputable def c1208tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f37ccd0f373cd03370cd03c70f1f034ccd
noncomputable def c1208tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15409) c1208tll c1208tlr
noncomputable def c1208trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf803e30fbc3ecc08f02000bc020c0bf02
noncomputable def c1208trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf0c0c3c30c3c30ff80033cfbf3e03fb003
noncomputable def c1208tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13118) c1208trl c1208trr
noncomputable def c1208t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16333) c1208tl c1208tr
noncomputable def c1208S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1208t⟩
theorem c1208tll_closed : every (GhostNGram.checkLocal c1208M c1208S 1) c1208tll.values = true := by
  decide +kernel
theorem c1208tlr_closed : every (GhostNGram.checkLocal c1208M c1208S 1) c1208tlr.values = true := by
  decide +kernel
theorem c1208tl_closed : every (GhostNGram.checkLocal c1208M c1208S 1) c1208tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15409) c1208tll c1208tlr (by decide +kernel) c1208tll_closed c1208tlr_closed
theorem c1208trl_closed : every (GhostNGram.checkLocal c1208M c1208S 1) c1208trl.values = true := by
  decide +kernel
theorem c1208trr_closed : every (GhostNGram.checkLocal c1208M c1208S 1) c1208trr.values = true := by
  decide +kernel
theorem c1208tr_closed : every (GhostNGram.checkLocal c1208M c1208S 1) c1208tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13118) c1208trl c1208trr (by decide +kernel) c1208trl_closed c1208trr_closed
theorem c1208t_closed : every (GhostNGram.checkLocal c1208M c1208S 1) c1208t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16333) c1208tl c1208tr (by decide +kernel) c1208tl_closed c1208tr_closed
noncomputable def c1208 : VerifiedNonhalting4 := ⟨c1208M,
  GhostNGram.check_neverHalts c1208M c1208S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1208t_closed)⟩
noncomputable def c1209M : Machine 4 := unpackMachine4 227909477
noncomputable def c1209tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfcf3f3ff030f3c3c33c3cf000c0c30f0c0ff0
noncomputable def c1209tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfcdff37ccd0f373cd03370cdfff00f1c3c4ccd
noncomputable def c1209tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4092) c1209tll c1209tlr
noncomputable def c1209trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x333e3cf8c3ef0f833e3c0bf02f008302cc0803e
noncomputable def c1209trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf0c0c3c30c3c3fff800303fbcfe0ffb003
noncomputable def c1209tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16190) c1209trl c1209trr
noncomputable def c1209t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 2) c1209tl c1209tr
noncomputable def c1209S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1209t⟩
theorem c1209tll_closed : every (GhostNGram.checkLocal c1209M c1209S 1) c1209tll.values = true := by
  decide +kernel
theorem c1209tlr_closed : every (GhostNGram.checkLocal c1209M c1209S 1) c1209tlr.values = true := by
  decide +kernel
theorem c1209tl_closed : every (GhostNGram.checkLocal c1209M c1209S 1) c1209tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4092) c1209tll c1209tlr (by decide +kernel) c1209tll_closed c1209tlr_closed
theorem c1209trl_closed : every (GhostNGram.checkLocal c1209M c1209S 1) c1209trl.values = true := by
  decide +kernel
theorem c1209trr_closed : every (GhostNGram.checkLocal c1209M c1209S 1) c1209trr.values = true := by
  decide +kernel
theorem c1209tr_closed : every (GhostNGram.checkLocal c1209M c1209S 1) c1209tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16190) c1209trl c1209trr (by decide +kernel) c1209trl_closed c1209trr_closed
theorem c1209t_closed : every (GhostNGram.checkLocal c1209M c1209S 1) c1209t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 2) c1209tl c1209tr (by decide +kernel) c1209tl_closed c1209tr_closed
noncomputable def c1209 : VerifiedNonhalting4 := ⟨c1209M,
  GhostNGram.check_neverHalts c1209M c1209S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1209t_closed)⟩
noncomputable def c1210M : Machine 4 := unpackMachine4 227909497
noncomputable def c1210tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x2f000830cd00f3703cd0c0f000f1000c0f0300c3c300f1
noncomputable def c1210tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3c3c0f0c0003c000cf00300cfb033ec3c0bcf020c0f800fe
noncomputable def c1210t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3842) c1210tl c1210tr
noncomputable def c1210S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 5 3 2 0xf0fcc00), c1210t⟩
theorem c1210tl_closed : every (GhostNGram.checkLocal c1210M c1210S 2) c1210tl.values = true := by
  decide +kernel
theorem c1210tr_closed : every (GhostNGram.checkLocal c1210M c1210S 2) c1210tr.values = true := by
  decide +kernel
theorem c1210t_closed : every (GhostNGram.checkLocal c1210M c1210S 2) c1210t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3842) c1210tl c1210tr (by decide +kernel) c1210tl_closed c1210tr_closed
noncomputable def c1210 : VerifiedNonhalting4 := ⟨c1210M,
  GhostNGram.check_neverHalts c1210M c1210S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1210t_closed)⟩
noncomputable def c1211M : Machine 4 := unpackMachine4 227909537
noncomputable def c1211tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ff3ffcf3f00fc33f03fc30f03f03fc3c3000c0c3033c3c3c
noncomputable def c1211tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30c3c30ff80fe33f8ffe30f830200f8ccd0fc40cd0f3433e
noncomputable def c1211t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c1211tl c1211tr
noncomputable def c1211S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1211t⟩
theorem c1211tl_closed : every (GhostNGram.checkLocal c1211M c1211S 1) c1211tl.values = true := by
  decide +kernel
theorem c1211tr_closed : every (GhostNGram.checkLocal c1211M c1211S 1) c1211tr.values = true := by
  decide +kernel
theorem c1211t_closed : every (GhostNGram.checkLocal c1211M c1211S 1) c1211t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c1211tl c1211tr (by decide +kernel) c1211tl_closed c1211tr_closed
noncomputable def c1211 : VerifiedNonhalting4 := ⟨c1211M,
  GhostNGram.check_neverHalts c1211M c1211S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1211t_closed)⟩
noncomputable def c1212M : Machine 4 := unpackMachine4 227909557
noncomputable def c1212tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x334cfc3ff00f133c0ff000c0c30f0c0c3c
noncomputable def c1212tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c303f83fe030cc3e0f3430200f833e
noncomputable def c1212t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c1212tl c1212tr
noncomputable def c1212S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1212t⟩
theorem c1212tl_closed : every (GhostNGram.checkLocal c1212M c1212S 1) c1212tl.values = true := by
  decide +kernel
theorem c1212tr_closed : every (GhostNGram.checkLocal c1212M c1212S 1) c1212tr.values = true := by
  decide +kernel
theorem c1212t_closed : every (GhostNGram.checkLocal c1212M c1212S 1) c1212t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c1212tl c1212tr (by decide +kernel) c1212tl_closed c1212tr_closed
noncomputable def c1212 : VerifiedNonhalting4 := ⟨c1212M,
  GhostNGram.check_neverHalts c1212M c1212S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1212t_closed)⟩
noncomputable def c1213M : Machine 4 := unpackMachine4 227909577
noncomputable def c1213tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x334cfc3ff00f133c0ff000c0c30f0c0c3c
noncomputable def c1213tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c303f83fe030cc3e0f3430200f833e
noncomputable def c1213t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c1213tl c1213tr
noncomputable def c1213S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1213t⟩
theorem c1213tl_closed : every (GhostNGram.checkLocal c1213M c1213S 1) c1213tl.values = true := by
  decide +kernel
theorem c1213tr_closed : every (GhostNGram.checkLocal c1213M c1213S 1) c1213tr.values = true := by
  decide +kernel
theorem c1213t_closed : every (GhostNGram.checkLocal c1213M c1213S 1) c1213t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c1213tl c1213tr (by decide +kernel) c1213tl_closed c1213tr_closed
noncomputable def c1213 : VerifiedNonhalting4 := ⟨c1213M,
  GhostNGram.check_neverHalts c1213M c1213S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1213t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part175

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part175
noncomputable def c1214M : Machine 4 := unpackMachine4 2851909217
noncomputable def c1214tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc02000b0020f340cd33373cdc3c403103c4cf000c3c303fc000d
noncomputable def c1214tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33c3cfcf0f0c30f0c00fc00f33e000cc3ecc08f020cf80c3
noncomputable def c1214t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 770) c1214tl c1214tr
noncomputable def c1214S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c1214t⟩
theorem c1214tl_closed : every (GhostNGram.checkLocal c1214M c1214S 1) c1214tl.values = true := by
  decide +kernel
theorem c1214tr_closed : every (GhostNGram.checkLocal c1214M c1214S 1) c1214tr.values = true := by
  decide +kernel
theorem c1214t_closed : every (GhostNGram.checkLocal c1214M c1214S 1) c1214t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 770) c1214tl c1214tr (by decide +kernel) c1214tl_closed c1214tr_closed
noncomputable def c1214 : VerifiedNonhalting4 := ⟨c1214M,
  GhostNGram.check_neverHalts c1214M c1214S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1214t_closed)⟩
noncomputable def c1215M : Machine 4 := unpackMachine4 4131909217
noncomputable def c1215tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x20033430cd00f3430f0000c030303c0c000f1
noncomputable def c1215tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcf0030c03c30003c033e03c08003e0c0f80003
noncomputable def c1215t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 770) c1215tl c1215tr
noncomputable def c1215S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 2 3 2 0xc0), c1215t⟩
theorem c1215tl_closed : every (GhostNGram.checkLocal c1215M c1215S 2) c1215tl.values = true := by
  decide +kernel
theorem c1215tr_closed : every (GhostNGram.checkLocal c1215M c1215S 2) c1215tr.values = true := by
  decide +kernel
theorem c1215t_closed : every (GhostNGram.checkLocal c1215M c1215S 2) c1215t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 770) c1215tl c1215tr (by decide +kernel) c1215tl_closed c1215tr_closed
noncomputable def c1215 : VerifiedNonhalting4 := ⟨c1215M,
  GhostNGram.check_neverHalts c1215M c1215S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1215t_closed)⟩
noncomputable def c1216M : Machine 4 := unpackMachine4 7971909217
noncomputable def c1216tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccd0f34ff0ffc00f1fcc0cf000c3c300cc3cf0
noncomputable def c1216tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3c00f0c3c0cf3cf80c30c08c3e0cf83c3
noncomputable def c1216t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c1216tl c1216tr
noncomputable def c1216S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1216t⟩
theorem c1216tl_closed : every (GhostNGram.checkLocal c1216M c1216S 1) c1216tl.values = true := by
  decide +kernel
theorem c1216tr_closed : every (GhostNGram.checkLocal c1216M c1216S 1) c1216tr.values = true := by
  decide +kernel
theorem c1216t_closed : every (GhostNGram.checkLocal c1216M c1216S 1) c1216t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c1216tl c1216tr (by decide +kernel) c1216tl_closed c1216tr_closed
noncomputable def c1216 : VerifiedNonhalting4 := ⟨c1216M,
  GhostNGram.check_neverHalts c1216M c1216S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1216t_closed)⟩
noncomputable def c1217M : Machine 4 := unpackMachine4 15651909217
noncomputable def c1217tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3c7ff030c40f133c3cf000c0c30f0c0ff0
noncomputable def c1217tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c02cf34fcdff37ccd03370cd33343cd
noncomputable def c1217tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c1217tll c1217tlr
noncomputable def c1217trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3e30f833eccf803ecc08f02fc0b03e
noncomputable def c1217trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffcf0c03f03ff0c3000f003030c3c3
noncomputable def c1217tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16190) c1217trl c1217trr
noncomputable def c1217t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 770) c1217tl c1217tr
noncomputable def c1217S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1217t⟩
theorem c1217tll_closed : every (GhostNGram.checkLocal c1217M c1217S 1) c1217tll.values = true := by
  decide +kernel
theorem c1217tlr_closed : every (GhostNGram.checkLocal c1217M c1217S 1) c1217tlr.values = true := by
  decide +kernel
theorem c1217tl_closed : every (GhostNGram.checkLocal c1217M c1217S 1) c1217tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c1217tll c1217tlr (by decide +kernel) c1217tll_closed c1217tlr_closed
theorem c1217trl_closed : every (GhostNGram.checkLocal c1217M c1217S 1) c1217trl.values = true := by
  decide +kernel
theorem c1217trr_closed : every (GhostNGram.checkLocal c1217M c1217S 1) c1217trr.values = true := by
  decide +kernel
theorem c1217tr_closed : every (GhostNGram.checkLocal c1217M c1217S 1) c1217tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16190) c1217trl c1217trr (by decide +kernel) c1217trl_closed c1217trr_closed
theorem c1217t_closed : every (GhostNGram.checkLocal c1217M c1217S 1) c1217t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 770) c1217tl c1217tr (by decide +kernel) c1217tl_closed c1217tr_closed
noncomputable def c1217 : VerifiedNonhalting4 := ⟨c1217M,
  GhostNGram.check_neverHalts c1217M c1217S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1217t_closed)⟩
noncomputable def c1218M : Machine 4 := unpackMachine4 16931909217
noncomputable def c1218t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3c3003fc0f020c0f8033e003c430cd000c0f0300c3c003cd
noncomputable def c1218S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 2 3 2 0xc0), c1218t⟩
theorem c1218t_closed : every (GhostNGram.checkLocal c1218M c1218S 2) c1218t.values = true := by
  decide +kernel
noncomputable def c1218 : VerifiedNonhalting4 := ⟨c1218M,
  GhostNGram.check_neverHalts c1218M c1218S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1218t_closed)⟩
noncomputable def c1219M : Machine 4 := unpackMachine4 419909217
noncomputable def c1219tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf1f3c0ff0ffc3f3000c3c300cc0cf0
noncomputable def c1219tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cf3e030cc3e0f34fcd0c0833e
noncomputable def c1219t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c1219tl c1219tr
noncomputable def c1219S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1219t⟩
theorem c1219tl_closed : every (GhostNGram.checkLocal c1219M c1219S 1) c1219tl.values = true := by
  decide +kernel
theorem c1219tr_closed : every (GhostNGram.checkLocal c1219M c1219S 1) c1219tr.values = true := by
  decide +kernel
theorem c1219t_closed : every (GhostNGram.checkLocal c1219M c1219S 1) c1219t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c1219tl c1219tr (by decide +kernel) c1219tl_closed c1219tr_closed
noncomputable def c1219 : VerifiedNonhalting4 := ⟨c1219M,
  GhostNGram.check_neverHalts c1219M c1219S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1219t_closed)⟩
noncomputable def c1220M : Machine 4 := unpackMachine4 3043909217
noncomputable def c1220tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc7331c0c4c31f0c4ff0ffc0cf000c3c30f3c0031
noncomputable def c1220tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xff340020f373cd3f340cd33370f1fcc40f10037ccd
noncomputable def c1220tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3889) c1220tll c1220tlr
noncomputable def c1220trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30f833ef308fc2ff08f02fc08302300bc02cc08cc2
noncomputable def c1220trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30cfcf3c3c3cf0f00fc00c0c33cfbf3e000f0c3
noncomputable def c1220tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13118) c1220trl c1220trr
noncomputable def c1220t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12290) c1220tl c1220tr
noncomputable def c1220S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1220t⟩
theorem c1220tll_closed : every (GhostNGram.checkLocal c1220M c1220S 1) c1220tll.values = true := by
  decide +kernel
theorem c1220tlr_closed : every (GhostNGram.checkLocal c1220M c1220S 1) c1220tlr.values = true := by
  decide +kernel
theorem c1220tl_closed : every (GhostNGram.checkLocal c1220M c1220S 1) c1220tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3889) c1220tll c1220tlr (by decide +kernel) c1220tll_closed c1220tlr_closed
theorem c1220trl_closed : every (GhostNGram.checkLocal c1220M c1220S 1) c1220trl.values = true := by
  decide +kernel
theorem c1220trr_closed : every (GhostNGram.checkLocal c1220M c1220S 1) c1220trr.values = true := by
  decide +kernel
theorem c1220tr_closed : every (GhostNGram.checkLocal c1220M c1220S 1) c1220tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13118) c1220trl c1220trr (by decide +kernel) c1220trl_closed c1220trr_closed
theorem c1220t_closed : every (GhostNGram.checkLocal c1220M c1220S 1) c1220t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12290) c1220tl c1220tr (by decide +kernel) c1220tl_closed c1220tr_closed
noncomputable def c1220 : VerifiedNonhalting4 := ⟨c1220M,
  GhostNGram.check_neverHalts c1220M c1220S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1220t_closed)⟩
noncomputable def c1221M : Machine 4 := unpackMachine4 4323909217
noncomputable def c1221tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33031000c700310c0c430f0000c030303c0c330f0
noncomputable def c1221tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33cc40f31c3cc4c331fc0c40331c0cc7c331
noncomputable def c1221tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61489) c1221tlll c1221tllr
noncomputable def c1221tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc033700f100337ff310fcc73f313fcc400f1
noncomputable def c1221tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c00b00020c008c3cdcc33403cdc0f37c3cd
noncomputable def c1221tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12493) c1221tlrl c1221tlrr
noncomputable def c1221tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 249649) c1221tll c1221tlr
noncomputable def c1221trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f02c3c08cf02f3c0bc30200c0b030230c080f02
noncomputable def c1221trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfcf0b33c23cf0b30c23fc0bff020c30833c2
noncomputable def c1221trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212738) c1221trll c1221trlr
noncomputable def c1221trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf000c00033000cc33e0c0f8033ec0cfbc33e
noncomputable def c1221trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf033cc00f3033cc3c3c030c03c3c0f0fc3c3
noncomputable def c1221trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 195) c1221trrl c1221trrr
noncomputable def c1221tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196670) c1221trl c1221trr
noncomputable def c1221t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258050) c1221tl c1221tr
noncomputable def c1221S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1221t⟩
theorem c1221tlll_closed : every (GhostNGram.checkLocal c1221M c1221S 2) c1221tlll.values = true := by
  decide +kernel
theorem c1221tllr_closed : every (GhostNGram.checkLocal c1221M c1221S 2) c1221tllr.values = true := by
  decide +kernel
theorem c1221tll_closed : every (GhostNGram.checkLocal c1221M c1221S 2) c1221tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61489) c1221tlll c1221tllr (by decide +kernel) c1221tlll_closed c1221tllr_closed
theorem c1221tlrl_closed : every (GhostNGram.checkLocal c1221M c1221S 2) c1221tlrl.values = true := by
  decide +kernel
theorem c1221tlrr_closed : every (GhostNGram.checkLocal c1221M c1221S 2) c1221tlrr.values = true := by
  decide +kernel
theorem c1221tlr_closed : every (GhostNGram.checkLocal c1221M c1221S 2) c1221tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12493) c1221tlrl c1221tlrr (by decide +kernel) c1221tlrl_closed c1221tlrr_closed
theorem c1221tl_closed : every (GhostNGram.checkLocal c1221M c1221S 2) c1221tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 249649) c1221tll c1221tlr (by decide +kernel) c1221tll_closed c1221tlr_closed
theorem c1221trll_closed : every (GhostNGram.checkLocal c1221M c1221S 2) c1221trll.values = true := by
  decide +kernel
theorem c1221trlr_closed : every (GhostNGram.checkLocal c1221M c1221S 2) c1221trlr.values = true := by
  decide +kernel
theorem c1221trl_closed : every (GhostNGram.checkLocal c1221M c1221S 2) c1221trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212738) c1221trll c1221trlr (by decide +kernel) c1221trll_closed c1221trlr_closed
theorem c1221trrl_closed : every (GhostNGram.checkLocal c1221M c1221S 2) c1221trrl.values = true := by
  decide +kernel
theorem c1221trrr_closed : every (GhostNGram.checkLocal c1221M c1221S 2) c1221trrr.values = true := by
  decide +kernel
theorem c1221trr_closed : every (GhostNGram.checkLocal c1221M c1221S 2) c1221trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 195) c1221trrl c1221trrr (by decide +kernel) c1221trrl_closed c1221trrr_closed
theorem c1221tr_closed : every (GhostNGram.checkLocal c1221M c1221S 2) c1221tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196670) c1221trl c1221trr (by decide +kernel) c1221trl_closed c1221trr_closed
theorem c1221t_closed : every (GhostNGram.checkLocal c1221M c1221S 2) c1221t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258050) c1221tl c1221tr (by decide +kernel) c1221tl_closed c1221tr_closed
noncomputable def c1221 : VerifiedNonhalting4 := ⟨c1221M,
  GhostNGram.check_neverHalts c1221M c1221S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1221t_closed)⟩
noncomputable def c1222M : Machine 4 := unpackMachine4 8163909217
noncomputable def c1222tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcd33343313fc3ff003c7f3033c3c3000c0c303cc3cf0
noncomputable def c1222tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30cfcf3f00f030c3c3cc3cc3e0cf8cc23f343023f08f3e
noncomputable def c1222t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c1222tl c1222tr
noncomputable def c1222S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1222t⟩
theorem c1222tl_closed : every (GhostNGram.checkLocal c1222M c1222S 1) c1222tl.values = true := by
  decide +kernel
theorem c1222tr_closed : every (GhostNGram.checkLocal c1222M c1222S 1) c1222tr.values = true := by
  decide +kernel
theorem c1222t_closed : every (GhostNGram.checkLocal c1222M c1222S 1) c1222t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c1222tl c1222tr (by decide +kernel) c1222tl_closed c1222tr_closed
noncomputable def c1222 : VerifiedNonhalting4 := ⟨c1222M,
  GhostNGram.check_neverHalts c1222M c1222S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1222t_closed)⟩
noncomputable def c1223M : Machine 4 := unpackMachine4 15843909217
noncomputable def c1223tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xccc4f3130c7c310cc7cf03fc3c3000c0c3033c3ff0
noncomputable def c1223tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfcdff37ccd0f373cd03370cd03c70f13034ccd
noncomputable def c1223tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16177) c1223tll c1223tlr
noncomputable def c1223trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x303e30f8fc2ff0803efc08cc20c0b3023c0bcc2
noncomputable def c1223trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30ffcffc3c3cf0f03fc00c0c3ccf8f3efcfb0c3
noncomputable def c1223tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 830) c1223trl c1223trr
noncomputable def c1223t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c1223tl c1223tr
noncomputable def c1223S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1223t⟩
theorem c1223tll_closed : every (GhostNGram.checkLocal c1223M c1223S 1) c1223tll.values = true := by
  decide +kernel
theorem c1223tlr_closed : every (GhostNGram.checkLocal c1223M c1223S 1) c1223tlr.values = true := by
  decide +kernel
theorem c1223tl_closed : every (GhostNGram.checkLocal c1223M c1223S 1) c1223tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16177) c1223tll c1223tlr (by decide +kernel) c1223tll_closed c1223tlr_closed
theorem c1223trl_closed : every (GhostNGram.checkLocal c1223M c1223S 1) c1223trl.values = true := by
  decide +kernel
theorem c1223trr_closed : every (GhostNGram.checkLocal c1223M c1223S 1) c1223trr.values = true := by
  decide +kernel
theorem c1223tr_closed : every (GhostNGram.checkLocal c1223M c1223S 1) c1223tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 830) c1223trl c1223trr (by decide +kernel) c1223trl_closed c1223trr_closed
theorem c1223t_closed : every (GhostNGram.checkLocal c1223M c1223S 1) c1223t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c1223tl c1223tr (by decide +kernel) c1223tl_closed c1223tr_closed
noncomputable def c1223 : VerifiedNonhalting4 := ⟨c1223M,
  GhostNGram.check_neverHalts c1223M c1223S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1223t_closed)⟩
noncomputable def c1224M : Machine 4 := unpackMachine4 17123909217
noncomputable def c1224tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3c08c3cdf0f3730cd003c430cd00f34ff310fcc73f31cc3c000303c0c030f003cc7ff31
noncomputable def c1224tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xf03ffc3c3303fc03c330cfbc33e30f0f303efcf08303e0cf0b3f023fc0bff023cf08033e
noncomputable def c1224t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16130) c1224tl c1224tr
noncomputable def c1224S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0x3f3f30fc300), c1224t⟩
theorem c1224tl_closed : every (GhostNGram.checkLocal c1224M c1224S 2) c1224tl.values = true := by
  decide +kernel
theorem c1224tr_closed : every (GhostNGram.checkLocal c1224M c1224S 2) c1224tr.values = true := by
  decide +kernel
theorem c1224t_closed : every (GhostNGram.checkLocal c1224M c1224S 2) c1224t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16130) c1224tl c1224tr (by decide +kernel) c1224tl_closed c1224tr_closed
noncomputable def c1224 : VerifiedNonhalting4 := ⟨c1224M,
  GhostNGram.check_neverHalts c1224M c1224S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1224t_closed)⟩
noncomputable def c1225M : Machine 4 := unpackMachine4 20963909217
noncomputable def c1225tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30203c4ccd0f34ff000c3c3033c0331
noncomputable def c1225tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfff03fc3fc0c33f08c3e0cf83c3
noncomputable def c1225t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3266) c1225tl c1225tr
noncomputable def c1225S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1225t⟩
theorem c1225tl_closed : every (GhostNGram.checkLocal c1225M c1225S 1) c1225tl.values = true := by
  decide +kernel
theorem c1225tr_closed : every (GhostNGram.checkLocal c1225M c1225S 1) c1225tr.values = true := by
  decide +kernel
theorem c1225t_closed : every (GhostNGram.checkLocal c1225M c1225S 1) c1225t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3266) c1225tl c1225tr (by decide +kernel) c1225tl_closed c1225tr_closed
noncomputable def c1225 : VerifiedNonhalting4 := ⟨c1225M,
  GhostNGram.check_neverHalts c1225M c1225S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1225t_closed)⟩
noncomputable def c1226M : Machine 4 := unpackMachine4 611909217
noncomputable def c1226tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccd3fc3ff003c4cf000c3c30fcc3cf0
noncomputable def c1226tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3000c303030c33e3f3430230f8f3e
noncomputable def c1226t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c1226tl c1226tr
noncomputable def c1226S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1226t⟩
theorem c1226tl_closed : every (GhostNGram.checkLocal c1226M c1226S 1) c1226tl.values = true := by
  decide +kernel
theorem c1226tr_closed : every (GhostNGram.checkLocal c1226M c1226S 1) c1226tr.values = true := by
  decide +kernel
theorem c1226t_closed : every (GhostNGram.checkLocal c1226M c1226S 1) c1226t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c1226tl c1226tr (by decide +kernel) c1226tl_closed c1226tr_closed
noncomputable def c1226 : VerifiedNonhalting4 := ⟨c1226M,
  GhostNGram.check_neverHalts c1226M c1226S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1226t_closed)⟩
noncomputable def c1227M : Machine 4 := unpackMachine4 739909257
noncomputable def c1227tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3370cdc3c703103c700d3330ff03033c3000c0c3033c0fcc
noncomputable def c1227tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfcf3f303cf33ec0cf0f330fb3023c08c020f373cd0c0833e
noncomputable def c1227t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c1227tl c1227tr
noncomputable def c1227S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c1227t⟩
theorem c1227tl_closed : every (GhostNGram.checkLocal c1227M c1227S 1) c1227tl.values = true := by
  decide +kernel
theorem c1227tr_closed : every (GhostNGram.checkLocal c1227M c1227S 1) c1227tr.values = true := by
  decide +kernel
theorem c1227t_closed : every (GhostNGram.checkLocal c1227M c1227S 1) c1227t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c1227tl c1227tr (by decide +kernel) c1227tl_closed c1227tr_closed
noncomputable def c1227 : VerifiedNonhalting4 := ⟨c1227M,
  GhostNGram.check_neverHalts c1227M c1227S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1227t_closed)⟩
noncomputable def c1228M : Machine 4 := unpackMachine4 739909277
noncomputable def c1228tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33cd33343cd03340f1c3c70cd3330ff03033c3000c0c3033c0fcc
noncomputable def c1228tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfcf3f303cf3fe00cf0f3ccf8c3e0cf8f020c0b302c0fb0fe
noncomputable def c1228t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12290) c1228tl c1228tr
noncomputable def c1228S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c1228t⟩
theorem c1228tl_closed : every (GhostNGram.checkLocal c1228M c1228S 1) c1228tl.values = true := by
  decide +kernel
theorem c1228tr_closed : every (GhostNGram.checkLocal c1228M c1228S 1) c1228tr.values = true := by
  decide +kernel
theorem c1228t_closed : every (GhostNGram.checkLocal c1228M c1228S 1) c1228t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12290) c1228tl c1228tr (by decide +kernel) c1228tl_closed c1228tr_closed
noncomputable def c1228 : VerifiedNonhalting4 := ⟨c1228M,
  GhostNGram.check_neverHalts c1228M c1228S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1228t_closed)⟩
noncomputable def c1229M : Machine 4 := unpackMachine4 739909457
noncomputable def c1229tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfc3fc3ff030f0cf000c0c30f0c3cf0
noncomputable def c1229tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cdc334ccdf337c0df0c40f1c3c40cd
noncomputable def c1229tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4092) c1229tll c1229tlr
noncomputable def c1229trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3e3c0bf0230f83023f37fcdf00b302
noncomputable def c1229trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfcf0f30fcf033ccf8f3efcf80f3
noncomputable def c1229tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 830) c1229trl c1229trr
noncomputable def c1229t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13261) c1229tl c1229tr
noncomputable def c1229S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1229t⟩
theorem c1229tll_closed : every (GhostNGram.checkLocal c1229M c1229S 1) c1229tll.values = true := by
  decide +kernel
theorem c1229tlr_closed : every (GhostNGram.checkLocal c1229M c1229S 1) c1229tlr.values = true := by
  decide +kernel
theorem c1229tl_closed : every (GhostNGram.checkLocal c1229M c1229S 1) c1229tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4092) c1229tll c1229tlr (by decide +kernel) c1229tll_closed c1229tlr_closed
theorem c1229trl_closed : every (GhostNGram.checkLocal c1229M c1229S 1) c1229trl.values = true := by
  decide +kernel
theorem c1229trr_closed : every (GhostNGram.checkLocal c1229M c1229S 1) c1229trr.values = true := by
  decide +kernel
theorem c1229tr_closed : every (GhostNGram.checkLocal c1229M c1229S 1) c1229tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 830) c1229trl c1229trr (by decide +kernel) c1229trl_closed c1229trr_closed
theorem c1229t_closed : every (GhostNGram.checkLocal c1229M c1229S 1) c1229t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13261) c1229tl c1229tr (by decide +kernel) c1229tl_closed c1229tr_closed
noncomputable def c1229 : VerifiedNonhalting4 := ⟨c1229M,
  GhostNGram.check_neverHalts c1229M c1229S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1229t_closed)⟩
noncomputable def c1230M : Machine 4 := unpackMachine4 739909477
noncomputable def c1230tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f3ff030f3c3c33c3cf000c0c30f0c0ff0
noncomputable def c1230tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cdc334ccdf3370f13ff3ffc03c40cd
noncomputable def c1230tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15612) c1230tll c1230tlr
noncomputable def c1230trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfbf0230fbc3e0c0b3023f37fcdf008f02
noncomputable def c1230trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f303cf0f30fcfffe3cfbf3ef3fb033
noncomputable def c1230tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13118) c1230trl c1230trr
noncomputable def c1230t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13261) c1230tl c1230tr
noncomputable def c1230S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1230t⟩
theorem c1230tll_closed : every (GhostNGram.checkLocal c1230M c1230S 1) c1230tll.values = true := by
  decide +kernel
theorem c1230tlr_closed : every (GhostNGram.checkLocal c1230M c1230S 1) c1230tlr.values = true := by
  decide +kernel
theorem c1230tl_closed : every (GhostNGram.checkLocal c1230M c1230S 1) c1230tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15612) c1230tll c1230tlr (by decide +kernel) c1230tll_closed c1230tlr_closed
theorem c1230trl_closed : every (GhostNGram.checkLocal c1230M c1230S 1) c1230trl.values = true := by
  decide +kernel
theorem c1230trr_closed : every (GhostNGram.checkLocal c1230M c1230S 1) c1230trr.values = true := by
  decide +kernel
theorem c1230tr_closed : every (GhostNGram.checkLocal c1230M c1230S 1) c1230tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13118) c1230trl c1230trr (by decide +kernel) c1230trl_closed c1230trr_closed
theorem c1230t_closed : every (GhostNGram.checkLocal c1230M c1230S 1) c1230t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13261) c1230tl c1230tr (by decide +kernel) c1230tl_closed c1230tr_closed
noncomputable def c1230 : VerifiedNonhalting4 := ⟨c1230M,
  GhostNGram.check_neverHalts c1230M c1230S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1230t_closed)⟩
noncomputable def c1231M : Machine 4 := unpackMachine4 803909217
noncomputable def c1231tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3340f13034cf000c0c30f0c0ff0
noncomputable def c1231tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcc33e03cc03e0f34fcd0c08c3e
noncomputable def c1231t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c1231tl c1231tr
noncomputable def c1231S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1231t⟩
theorem c1231tl_closed : every (GhostNGram.checkLocal c1231M c1231S 1) c1231tl.values = true := by
  decide +kernel
theorem c1231tr_closed : every (GhostNGram.checkLocal c1231M c1231S 1) c1231tr.values = true := by
  decide +kernel
theorem c1231t_closed : every (GhostNGram.checkLocal c1231M c1231S 1) c1231t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c1231tl c1231tr (by decide +kernel) c1231tl_closed c1231tr_closed
noncomputable def c1231 : VerifiedNonhalting4 := ⟨c1231M,
  GhostNGram.check_neverHalts c1231M c1231S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1231t_closed)⟩
noncomputable def c1232M : Machine 4 := unpackMachine4 867909237
noncomputable def c1232tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf033ff0003300c33c3cf000c3030f0c0ff0
noncomputable def c1232tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33370f133c7cf1cf33fccc333ccc0f300f1
noncomputable def c1232tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 204) c1232tll c1232tlr
noncomputable def c1232trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0f8f02fc08c3eff343020f373cd3f37302
noncomputable def c1232trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f303cf0f30fcccfeccf8f3efcf8ffe
noncomputable def c1232tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 830) c1232trl c1232trr
noncomputable def c1232t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c1232tl c1232tr
noncomputable def c1232S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1232t⟩
theorem c1232tll_closed : every (GhostNGram.checkLocal c1232M c1232S 1) c1232tll.values = true := by
  decide +kernel
theorem c1232tlr_closed : every (GhostNGram.checkLocal c1232M c1232S 1) c1232tlr.values = true := by
  decide +kernel
theorem c1232tl_closed : every (GhostNGram.checkLocal c1232M c1232S 1) c1232tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 204) c1232tll c1232tlr (by decide +kernel) c1232tll_closed c1232tlr_closed
theorem c1232trl_closed : every (GhostNGram.checkLocal c1232M c1232S 1) c1232trl.values = true := by
  decide +kernel
theorem c1232trr_closed : every (GhostNGram.checkLocal c1232M c1232S 1) c1232trr.values = true := by
  decide +kernel
theorem c1232tr_closed : every (GhostNGram.checkLocal c1232M c1232S 1) c1232tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 830) c1232trl c1232trr (by decide +kernel) c1232trl_closed c1232trr_closed
theorem c1232t_closed : every (GhostNGram.checkLocal c1232M c1232S 1) c1232t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c1232tl c1232tr (by decide +kernel) c1232tl_closed c1232tr_closed
noncomputable def c1232 : VerifiedNonhalting4 := ⟨c1232M,
  GhostNGram.check_neverHalts c1232M c1232S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1232t_closed)⟩
noncomputable def c1233M : Machine 4 := unpackMachine4 867909257
noncomputable def c1233tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fccffc3c0cf333cf000c3c3033c0ff0
noncomputable def c1233tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcdf3343cdcf370cd03c70f1c034ccd
noncomputable def c1233tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12337) c1233tll c1233tlr
noncomputable def c1233trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x333efc08c3e0cfb302300bc020c08f02
noncomputable def c1233trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfcf0f30fcf033fcf8cfe3ff80f3
noncomputable def c1233tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3902) c1233trl c1233trr
noncomputable def c1233t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16333) c1233tl c1233tr
noncomputable def c1233S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1233t⟩
theorem c1233tll_closed : every (GhostNGram.checkLocal c1233M c1233S 1) c1233tll.values = true := by
  decide +kernel
theorem c1233tlr_closed : every (GhostNGram.checkLocal c1233M c1233S 1) c1233tlr.values = true := by
  decide +kernel
theorem c1233tl_closed : every (GhostNGram.checkLocal c1233M c1233S 1) c1233tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12337) c1233tll c1233tlr (by decide +kernel) c1233tll_closed c1233tlr_closed
theorem c1233trl_closed : every (GhostNGram.checkLocal c1233M c1233S 1) c1233trl.values = true := by
  decide +kernel
theorem c1233trr_closed : every (GhostNGram.checkLocal c1233M c1233S 1) c1233trr.values = true := by
  decide +kernel
theorem c1233tr_closed : every (GhostNGram.checkLocal c1233M c1233S 1) c1233tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3902) c1233trl c1233trr (by decide +kernel) c1233trl_closed c1233trr_closed
theorem c1233t_closed : every (GhostNGram.checkLocal c1233M c1233S 1) c1233t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16333) c1233tl c1233tr (by decide +kernel) c1233tl_closed c1233tr_closed
noncomputable def c1233 : VerifiedNonhalting4 := ⟨c1233M,
  GhostNGram.check_neverHalts c1233M c1233S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1233t_closed)⟩
noncomputable def c1234M : Machine 4 := unpackMachine4 867909277
noncomputable def c1234tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcccf333ff03033c0c33c3cf000c0c30f0c0ff0
noncomputable def c1234tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f37ccd0f373cd03370cdff300f1c3c4ccd
noncomputable def c1234tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4044) c1234tll c1234tlr
noncomputable def c1234trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x333e3cfb03e30f833ecc08f02c008c020c0bf02
noncomputable def c1234trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfcc0f3c3cc3f33ff8033c3f8cfecffb033
noncomputable def c1234tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16190) c1234trl c1234trr
noncomputable def c1234t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16333) c1234tl c1234tr
noncomputable def c1234S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1234t⟩
theorem c1234tll_closed : every (GhostNGram.checkLocal c1234M c1234S 1) c1234tll.values = true := by
  decide +kernel
theorem c1234tlr_closed : every (GhostNGram.checkLocal c1234M c1234S 1) c1234tlr.values = true := by
  decide +kernel
theorem c1234tl_closed : every (GhostNGram.checkLocal c1234M c1234S 1) c1234tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4044) c1234tll c1234tlr (by decide +kernel) c1234tll_closed c1234tlr_closed
theorem c1234trl_closed : every (GhostNGram.checkLocal c1234M c1234S 1) c1234trl.values = true := by
  decide +kernel
theorem c1234trr_closed : every (GhostNGram.checkLocal c1234M c1234S 1) c1234trr.values = true := by
  decide +kernel
theorem c1234tr_closed : every (GhostNGram.checkLocal c1234M c1234S 1) c1234tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16190) c1234trl c1234trr (by decide +kernel) c1234trl_closed c1234trr_closed
theorem c1234t_closed : every (GhostNGram.checkLocal c1234M c1234S 1) c1234t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16333) c1234tl c1234tr (by decide +kernel) c1234tl_closed c1234tr_closed
noncomputable def c1234 : VerifiedNonhalting4 := ⟨c1234M,
  GhostNGram.check_neverHalts c1234M c1234S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1234t_closed)⟩
noncomputable def c1235M : Machine 4 := unpackMachine4 867909297
noncomputable def c1235tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3300203c08c3cdcc33403cdf0f34f00c003c430f0000c0f030cc3c030cd
noncomputable def c1235tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc3f3f0fcfc033cc3f8c03300fccc33ef0cf8303ecfc08ff0200cf830fe
noncomputable def c1235t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16130) c1235tl c1235tr
noncomputable def c1235S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0x3f30fc300), c1235t⟩
theorem c1235tl_closed : every (GhostNGram.checkLocal c1235M c1235S 2) c1235tl.values = true := by
  decide +kernel
theorem c1235tr_closed : every (GhostNGram.checkLocal c1235M c1235S 2) c1235tr.values = true := by
  decide +kernel
theorem c1235t_closed : every (GhostNGram.checkLocal c1235M c1235S 2) c1235t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16130) c1235tl c1235tr (by decide +kernel) c1235tl_closed c1235tr_closed
noncomputable def c1235 : VerifiedNonhalting4 := ⟨c1235M,
  GhostNGram.check_neverHalts c1235M c1235S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1235t_closed)⟩
noncomputable def c1236M : Machine 4 := unpackMachine4 867909337
noncomputable def c1236tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f0cf333c0c0030c0c3c33cf03fc3f3000c3c3033c3ff0
noncomputable def c1236tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cc3f33cf8cfe3ff830230f83cd03c4ccd3f3433e
noncomputable def c1236t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16332) c1236tl c1236tr
noncomputable def c1236S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1236t⟩
theorem c1236tl_closed : every (GhostNGram.checkLocal c1236M c1236S 1) c1236tl.values = true := by
  decide +kernel
theorem c1236tr_closed : every (GhostNGram.checkLocal c1236M c1236S 1) c1236tr.values = true := by
  decide +kernel
theorem c1236t_closed : every (GhostNGram.checkLocal c1236M c1236S 1) c1236t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16332) c1236tl c1236tr (by decide +kernel) c1236tl_closed c1236tr_closed
noncomputable def c1236 : VerifiedNonhalting4 := ⟨c1236M,
  GhostNGram.check_neverHalts c1236M c1236S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1236t_closed)⟩
noncomputable def c1237M : Machine 4 := unpackMachine4 867909357
noncomputable def c1237tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xff300f1fc33ff0f033cccf3c3f3033c3c3000c0c303cc0ff0
noncomputable def c1237tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cc3f333f833e3cf8ffe00f8fcd0c08ccd3c340cd0f34c3e
noncomputable def c1237t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c1237tl c1237tr
noncomputable def c1237S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1237t⟩
theorem c1237tl_closed : every (GhostNGram.checkLocal c1237M c1237S 1) c1237tl.values = true := by
  decide +kernel
theorem c1237tr_closed : every (GhostNGram.checkLocal c1237M c1237S 1) c1237tr.values = true := by
  decide +kernel
theorem c1237t_closed : every (GhostNGram.checkLocal c1237M c1237S 1) c1237t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c1237tl c1237tr (by decide +kernel) c1237tl_closed c1237tr_closed
noncomputable def c1237 : VerifiedNonhalting4 := ⟨c1237M,
  GhostNGram.check_neverHalts c1237M c1237S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1237t_closed)⟩
noncomputable def c1238M : Machine 4 := unpackMachine4 867909377
noncomputable def c1238tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c7c0cf333fccf3c0ff000c3c3033c3ff0
noncomputable def c1238tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcccfe3ff80f330f833e0f34fcd0c08f3e
noncomputable def c1238t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c1238tl c1238tr
noncomputable def c1238S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1238t⟩
theorem c1238tl_closed : every (GhostNGram.checkLocal c1238M c1238S 1) c1238tl.values = true := by
  decide +kernel
theorem c1238tr_closed : every (GhostNGram.checkLocal c1238M c1238S 1) c1238tr.values = true := by
  decide +kernel
theorem c1238t_closed : every (GhostNGram.checkLocal c1238M c1238S 1) c1238t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c1238tl c1238tr (by decide +kernel) c1238tl_closed c1238tr_closed
noncomputable def c1238 : VerifiedNonhalting4 := ⟨c1238M,
  GhostNGram.check_neverHalts c1238M c1238S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1238t_closed)⟩
noncomputable def c1239M : Machine 4 := unpackMachine4 867909437
noncomputable def c1239tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3337ccdf3f3ffc03c4ff0ffc0cf000c3c30f3c3c3c
noncomputable def c1239tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf30fcff3e33f8ffe30f833e3f37fcd0c08f3e
noncomputable def c1239t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c1239tl c1239tr
noncomputable def c1239S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1239t⟩
theorem c1239tl_closed : every (GhostNGram.checkLocal c1239M c1239S 1) c1239tl.values = true := by
  decide +kernel
theorem c1239tr_closed : every (GhostNGram.checkLocal c1239M c1239S 1) c1239tr.values = true := by
  decide +kernel
theorem c1239t_closed : every (GhostNGram.checkLocal c1239M c1239S 1) c1239t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c1239tl c1239tr (by decide +kernel) c1239tl_closed c1239tr_closed
noncomputable def c1239 : VerifiedNonhalting4 := ⟨c1239M,
  GhostNGram.check_neverHalts c1239M c1239S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1239t_closed)⟩
noncomputable def c1240M : Machine 4 := unpackMachine4 867909457
noncomputable def c1240tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffcffc3c3cf3f3cf000c3c3033c0ff0
noncomputable def c1240tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcd0f373cd3f34ccd03c70f1f037ccd
noncomputable def c1240tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15409) c1240tll c1240tlr
noncomputable def c1240trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x333e30fbc3e0cf8f02f008302cc0bf02
noncomputable def c1240trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfcf0f30fcf033fcf8cfe3ff80f3
noncomputable def c1240tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3902) c1240trl c1240trr
noncomputable def c1240t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c1240tl c1240tr
noncomputable def c1240S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1240t⟩
theorem c1240tll_closed : every (GhostNGram.checkLocal c1240M c1240S 1) c1240tll.values = true := by
  decide +kernel
theorem c1240tlr_closed : every (GhostNGram.checkLocal c1240M c1240S 1) c1240tlr.values = true := by
  decide +kernel
theorem c1240tl_closed : every (GhostNGram.checkLocal c1240M c1240S 1) c1240tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15409) c1240tll c1240tlr (by decide +kernel) c1240tll_closed c1240tlr_closed
theorem c1240trl_closed : every (GhostNGram.checkLocal c1240M c1240S 1) c1240trl.values = true := by
  decide +kernel
theorem c1240trr_closed : every (GhostNGram.checkLocal c1240M c1240S 1) c1240trr.values = true := by
  decide +kernel
theorem c1240tr_closed : every (GhostNGram.checkLocal c1240M c1240S 1) c1240tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3902) c1240trl c1240trr (by decide +kernel) c1240trl_closed c1240trr_closed
theorem c1240t_closed : every (GhostNGram.checkLocal c1240M c1240S 1) c1240t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c1240tl c1240tr (by decide +kernel) c1240tl_closed c1240tr_closed
noncomputable def c1240 : VerifiedNonhalting4 := ⟨c1240M,
  GhostNGram.check_neverHalts c1240M c1240S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1240t_closed)⟩
noncomputable def c1241M : Machine 4 := unpackMachine4 867909477
noncomputable def c1241tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffcffc3c3cf3f3cf000c3c3033c0ff0
noncomputable def c1241tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c023f37fcd30083cdc3c4ccdf3373cd
noncomputable def c1241tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c1241tll c1241tlr
noncomputable def c1241trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3e0cfb33e3cf8c3ecc08f02fc0bc3e
noncomputable def c1241trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfcf0f30fcf033f3f8ffefff80f3
noncomputable def c1241tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c1241trl c1241trr
noncomputable def c1241t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 770) c1241tl c1241tr
noncomputable def c1241S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1241t⟩
theorem c1241tll_closed : every (GhostNGram.checkLocal c1241M c1241S 1) c1241tll.values = true := by
  decide +kernel
theorem c1241tlr_closed : every (GhostNGram.checkLocal c1241M c1241S 1) c1241tlr.values = true := by
  decide +kernel
theorem c1241tl_closed : every (GhostNGram.checkLocal c1241M c1241S 1) c1241tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c1241tll c1241tlr (by decide +kernel) c1241tll_closed c1241tlr_closed
theorem c1241trl_closed : every (GhostNGram.checkLocal c1241M c1241S 1) c1241trl.values = true := by
  decide +kernel
theorem c1241trr_closed : every (GhostNGram.checkLocal c1241M c1241S 1) c1241trr.values = true := by
  decide +kernel
theorem c1241tr_closed : every (GhostNGram.checkLocal c1241M c1241S 1) c1241tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c1241trl c1241trr (by decide +kernel) c1241trl_closed c1241trr_closed
theorem c1241t_closed : every (GhostNGram.checkLocal c1241M c1241S 1) c1241t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 770) c1241tl c1241tr (by decide +kernel) c1241tl_closed c1241tr_closed
noncomputable def c1241 : VerifiedNonhalting4 := ⟨c1241M,
  GhostNGram.check_neverHalts c1241M c1241S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1241t_closed)⟩
noncomputable def c1242M : Machine 4 := unpackMachine4 867909497
noncomputable def c1242tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3f02fc0080f02f0f3403cd30f3730020c334f03c003c430f0000c0f030cc3c330cd
noncomputable def c1242tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x30fcfc3f3fc0ccc033f00cc03f30c3f8c33ef0cf8303e3fc0bff0200cfb30fe
noncomputable def c1242t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212738) c1242tl c1242tr
noncomputable def c1242S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0x3f3f30fc300), c1242t⟩
theorem c1242tl_closed : every (GhostNGram.checkLocal c1242M c1242S 2) c1242tl.values = true := by
  decide +kernel
theorem c1242tr_closed : every (GhostNGram.checkLocal c1242M c1242S 2) c1242tr.values = true := by
  decide +kernel
theorem c1242t_closed : every (GhostNGram.checkLocal c1242M c1242S 2) c1242t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212738) c1242tl c1242tr (by decide +kernel) c1242tl_closed c1242tr_closed
noncomputable def c1242 : VerifiedNonhalting4 := ⟨c1242M,
  GhostNGram.check_neverHalts c1242M c1242S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1242t_closed)⟩
noncomputable def c1243M : Machine 4 := unpackMachine4 867909537
noncomputable def c1243tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffcfff0cfcf3f03fc0fc0ff000c3c3033c3c3c
noncomputable def c1243tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcccfe3ff80f30c08c3e0fc4ccd0f3433e
noncomputable def c1243t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c1243tl c1243tr
noncomputable def c1243S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1243t⟩
theorem c1243tl_closed : every (GhostNGram.checkLocal c1243M c1243S 1) c1243tl.values = true := by
  decide +kernel
theorem c1243tr_closed : every (GhostNGram.checkLocal c1243M c1243S 1) c1243tr.values = true := by
  decide +kernel
theorem c1243t_closed : every (GhostNGram.checkLocal c1243M c1243S 1) c1243t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c1243tl c1243tr (by decide +kernel) c1243tl_closed c1243tr_closed
noncomputable def c1243 : VerifiedNonhalting4 := ⟨c1243M,
  GhostNGram.check_neverHalts c1243M c1243S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1243t_closed)⟩
noncomputable def c1244M : Machine 4 := unpackMachine4 867909557
noncomputable def c1244tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccdf3f3ffc03c4ff000c3c3033c3c3c
noncomputable def c1244tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfccffe03cc33e3f3430230f8cfe
noncomputable def c1244t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c1244tl c1244tr
noncomputable def c1244S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1244t⟩
theorem c1244tl_closed : every (GhostNGram.checkLocal c1244M c1244S 1) c1244tl.values = true := by
  decide +kernel
theorem c1244tr_closed : every (GhostNGram.checkLocal c1244M c1244S 1) c1244tr.values = true := by
  decide +kernel
theorem c1244t_closed : every (GhostNGram.checkLocal c1244M c1244S 1) c1244t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c1244tl c1244tr (by decide +kernel) c1244tl_closed c1244tr_closed
noncomputable def c1244 : VerifiedNonhalting4 := ⟨c1244M,
  GhostNGram.check_neverHalts c1244M c1244S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1244t_closed)⟩
noncomputable def c1245M : Machine 4 := unpackMachine4 867909577
noncomputable def c1245tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c7cfcfff0ff000c3c3033c3c3c
noncomputable def c1245tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfccffe03cc33e0f3430230f8cfe
noncomputable def c1245t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c1245tl c1245tr
noncomputable def c1245S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1245t⟩
theorem c1245tl_closed : every (GhostNGram.checkLocal c1245M c1245S 1) c1245tl.values = true := by
  decide +kernel
theorem c1245tr_closed : every (GhostNGram.checkLocal c1245M c1245S 1) c1245tr.values = true := by
  decide +kernel
theorem c1245t_closed : every (GhostNGram.checkLocal c1245M c1245S 1) c1245t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c1245tl c1245tr (by decide +kernel) c1245tl_closed c1245tr_closed
noncomputable def c1245 : VerifiedNonhalting4 := ⟨c1245M,
  GhostNGram.check_neverHalts c1245M c1245S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1245t_closed)⟩
noncomputable def c1246M : Machine 4 := unpackMachine4 3491909217
noncomputable def c1246tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f1ffc303103c7cf000c3c3033c0ff0
noncomputable def c1246tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c023f37fcd30083cdc334ccdf3373cd
noncomputable def c1246tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12301) c1246tll c1246tlr
noncomputable def c1246trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3033ccf8f3efcf8c3ecc08f02fc0833e
noncomputable def c1246trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f3cc0f333c3f3f0cc0f3c3cf3f3
noncomputable def c1246tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3123) c1246trl c1246trr
noncomputable def c1246t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 770) c1246tl c1246tr
noncomputable def c1246S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1246t⟩
theorem c1246tll_closed : every (GhostNGram.checkLocal c1246M c1246S 1) c1246tll.values = true := by
  decide +kernel
theorem c1246tlr_closed : every (GhostNGram.checkLocal c1246M c1246S 1) c1246tlr.values = true := by
  decide +kernel
theorem c1246tl_closed : every (GhostNGram.checkLocal c1246M c1246S 1) c1246tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12301) c1246tll c1246tlr (by decide +kernel) c1246tll_closed c1246tlr_closed
theorem c1246trl_closed : every (GhostNGram.checkLocal c1246M c1246S 1) c1246trl.values = true := by
  decide +kernel
theorem c1246trr_closed : every (GhostNGram.checkLocal c1246M c1246S 1) c1246trr.values = true := by
  decide +kernel
theorem c1246tr_closed : every (GhostNGram.checkLocal c1246M c1246S 1) c1246tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3123) c1246trl c1246trr (by decide +kernel) c1246trl_closed c1246trr_closed
theorem c1246t_closed : every (GhostNGram.checkLocal c1246M c1246S 1) c1246t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 770) c1246tl c1246tr (by decide +kernel) c1246tl_closed c1246tr_closed
noncomputable def c1246 : VerifiedNonhalting4 := ⟨c1246M,
  GhostNGram.check_neverHalts c1246M c1246S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1246t_closed)⟩
noncomputable def c1247M : Machine 4 := unpackMachine4 4771909217
noncomputable def c1247tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30cd003c700f13033430f0000c330303c0c330f0
noncomputable def c1247tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc3c0b330203c08c00200f3703cd30f343302
noncomputable def c1247tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209101) c1247tll c1247tlr
noncomputable def c1247trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3033c0cf8c33ec00cc303e0fc0b3f02300f8033e
noncomputable def c1247trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcc33f300f0c33f03f3fc0ccc0f300fccc3f3
noncomputable def c1247tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61491) c1247trl c1247trr
noncomputable def c1247t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52994) c1247tl c1247tr
noncomputable def c1247S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0x3f3f30ccc00), c1247t⟩
theorem c1247tll_closed : every (GhostNGram.checkLocal c1247M c1247S 2) c1247tll.values = true := by
  decide +kernel
theorem c1247tlr_closed : every (GhostNGram.checkLocal c1247M c1247S 2) c1247tlr.values = true := by
  decide +kernel
theorem c1247tl_closed : every (GhostNGram.checkLocal c1247M c1247S 2) c1247tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209101) c1247tll c1247tlr (by decide +kernel) c1247tll_closed c1247tlr_closed
theorem c1247trl_closed : every (GhostNGram.checkLocal c1247M c1247S 2) c1247trl.values = true := by
  decide +kernel
theorem c1247trr_closed : every (GhostNGram.checkLocal c1247M c1247S 2) c1247trr.values = true := by
  decide +kernel
theorem c1247tr_closed : every (GhostNGram.checkLocal c1247M c1247S 2) c1247tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61491) c1247trl c1247trr (by decide +kernel) c1247trl_closed c1247trr_closed
theorem c1247t_closed : every (GhostNGram.checkLocal c1247M c1247S 2) c1247t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52994) c1247tl c1247tr (by decide +kernel) c1247tl_closed c1247tr_closed
noncomputable def c1247 : VerifiedNonhalting4 := ⟨c1247M,
  GhostNGram.check_neverHalts c1247M c1247S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1247t_closed)⟩
noncomputable def c1248M : Machine 4 := unpackMachine4 16291909217
noncomputable def c1248tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f1ffc3c3103c7cf000c3c3033c0ff0
noncomputable def c1248tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0bfcdf00b3cd3337ccd0f34fcd
noncomputable def c1248tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15373) c1248tll c1248tlr
noncomputable def c1248trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3033ccf8f3efcfbc3e3c0bf0230f833e
noncomputable def c1248trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffcc3f33fc3f3f0cc0f3c3cf3f3
noncomputable def c1248tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3123) c1248trl c1248trr
noncomputable def c1248t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13058) c1248tl c1248tr
noncomputable def c1248S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1248t⟩
theorem c1248tll_closed : every (GhostNGram.checkLocal c1248M c1248S 1) c1248tll.values = true := by
  decide +kernel
theorem c1248tlr_closed : every (GhostNGram.checkLocal c1248M c1248S 1) c1248tlr.values = true := by
  decide +kernel
theorem c1248tl_closed : every (GhostNGram.checkLocal c1248M c1248S 1) c1248tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15373) c1248tll c1248tlr (by decide +kernel) c1248tll_closed c1248tlr_closed
theorem c1248trl_closed : every (GhostNGram.checkLocal c1248M c1248S 1) c1248trl.values = true := by
  decide +kernel
theorem c1248trr_closed : every (GhostNGram.checkLocal c1248M c1248S 1) c1248trr.values = true := by
  decide +kernel
theorem c1248tr_closed : every (GhostNGram.checkLocal c1248M c1248S 1) c1248tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3123) c1248trl c1248trr (by decide +kernel) c1248trl_closed c1248trr_closed
theorem c1248t_closed : every (GhostNGram.checkLocal c1248M c1248S 1) c1248t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13058) c1248tl c1248tr (by decide +kernel) c1248tl_closed c1248tr_closed
noncomputable def c1248 : VerifiedNonhalting4 := ⟨c1248M,
  GhostNGram.check_neverHalts c1248M c1248S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1248t_closed)⟩
noncomputable def c1249M : Machine 4 := unpackMachine4 1059909257
noncomputable def c1249tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cccff30ff0ffc3c0cf3c03f000c3c3033c33f0
noncomputable def c1249tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ccd0f3700dc334ccdcfc4ff103c70f10fc7ff1
noncomputable def c1249tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12337) c1249tll c1249tlr
noncomputable def c1249trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33eccf8f02fc08c3ef0083023f37fcd300b302
noncomputable def c1249trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfcc0f3c3cc3f33ffbffefcf8cfef3fb033
noncomputable def c1249tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3902) c1249trl c1249trr
noncomputable def c1249t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13261) c1249tl c1249tr
noncomputable def c1249S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1249t⟩
theorem c1249tll_closed : every (GhostNGram.checkLocal c1249M c1249S 1) c1249tll.values = true := by
  decide +kernel
theorem c1249tlr_closed : every (GhostNGram.checkLocal c1249M c1249S 1) c1249tlr.values = true := by
  decide +kernel
theorem c1249tl_closed : every (GhostNGram.checkLocal c1249M c1249S 1) c1249tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12337) c1249tll c1249tlr (by decide +kernel) c1249tll_closed c1249tlr_closed
theorem c1249trl_closed : every (GhostNGram.checkLocal c1249M c1249S 1) c1249trl.values = true := by
  decide +kernel
theorem c1249trr_closed : every (GhostNGram.checkLocal c1249M c1249S 1) c1249trr.values = true := by
  decide +kernel
theorem c1249tr_closed : every (GhostNGram.checkLocal c1249M c1249S 1) c1249tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3902) c1249trl c1249trr (by decide +kernel) c1249trl_closed c1249trr_closed
theorem c1249t_closed : every (GhostNGram.checkLocal c1249M c1249S 1) c1249t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13261) c1249tl c1249tr (by decide +kernel) c1249tl_closed c1249tr_closed
noncomputable def c1249 : VerifiedNonhalting4 := ⟨c1249M,
  GhostNGram.check_neverHalts c1249M c1249S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1249t_closed)⟩
noncomputable def c1250M : Machine 4 := unpackMachine4 1059909277
noncomputable def c1250tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc0cf030ff00fc33f0ffc30f033c3c3000c0c3003c3cf0
noncomputable def c1250tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc334ccd3fc7ff103370f10fc7fccf330fcc03c73f1
noncomputable def c1250tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3276) c1250tll c1250tlr
noncomputable def c1250trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33eccfb03e3c0bf0230fb0020c08fcd0f373cdff37302
noncomputable def c1250trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfcf3f300cc0f3c3cf3fe3ff8cfefcfb0fef3fbffe
noncomputable def c1250tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3902) c1250trl c1250trr
noncomputable def c1250t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c1250tl c1250tr
noncomputable def c1250S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1250t⟩
theorem c1250tll_closed : every (GhostNGram.checkLocal c1250M c1250S 1) c1250tll.values = true := by
  decide +kernel
theorem c1250tlr_closed : every (GhostNGram.checkLocal c1250M c1250S 1) c1250tlr.values = true := by
  decide +kernel
theorem c1250tl_closed : every (GhostNGram.checkLocal c1250M c1250S 1) c1250tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3276) c1250tll c1250tlr (by decide +kernel) c1250tll_closed c1250tlr_closed
theorem c1250trl_closed : every (GhostNGram.checkLocal c1250M c1250S 1) c1250trl.values = true := by
  decide +kernel
theorem c1250trr_closed : every (GhostNGram.checkLocal c1250M c1250S 1) c1250trr.values = true := by
  decide +kernel
theorem c1250tr_closed : every (GhostNGram.checkLocal c1250M c1250S 1) c1250tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3902) c1250trl c1250trr (by decide +kernel) c1250trl_closed c1250trr_closed
theorem c1250t_closed : every (GhostNGram.checkLocal c1250M c1250S 1) c1250t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c1250tl c1250tr (by decide +kernel) c1250tl_closed c1250tr_closed
noncomputable def c1250 : VerifiedNonhalting4 := ⟨c1250M,
  GhostNGram.check_neverHalts c1250M c1250S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1250t_closed)⟩
noncomputable def c1251M : Machine 4 := unpackMachine4 1059909457
noncomputable def c1251tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xccd0fc7c0df0c7cfcfff00f1ffc03f03fc0cf000c3c30f3c3c3c
noncomputable def c1251tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f3c0cc0f333f8f3efcf8ffef0f830230fbfcd0f34fcdf00833e
noncomputable def c1251t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c1251tl c1251tr
noncomputable def c1251S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1251t⟩
theorem c1251tl_closed : every (GhostNGram.checkLocal c1251M c1251S 1) c1251tl.values = true := by
  decide +kernel
theorem c1251tr_closed : every (GhostNGram.checkLocal c1251M c1251S 1) c1251tr.values = true := by
  decide +kernel
theorem c1251t_closed : every (GhostNGram.checkLocal c1251M c1251S 1) c1251t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c1251tl c1251tr (by decide +kernel) c1251tl_closed c1251tr_closed
noncomputable def c1251 : VerifiedNonhalting4 := ⟨c1251M,
  GhostNGram.check_neverHalts c1251M c1251S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1251t_closed)⟩
noncomputable def c1252M : Machine 4 := unpackMachine4 1059909477
noncomputable def c1252tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cd3337ccd03c7cfcfff03f1ffc03f03fc0cf000c3c30f3c3c3c
noncomputable def c1252tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f3c0cc0f33ff8cfef3fbffe3cfbc3e0cf8302ff37c0230fbf3e
noncomputable def c1252t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c1252tl c1252tr
noncomputable def c1252S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1252t⟩
theorem c1252tl_closed : every (GhostNGram.checkLocal c1252M c1252S 1) c1252tl.values = true := by
  decide +kernel
theorem c1252tr_closed : every (GhostNGram.checkLocal c1252M c1252S 1) c1252tr.values = true := by
  decide +kernel
theorem c1252t_closed : every (GhostNGram.checkLocal c1252M c1252S 1) c1252t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c1252tl c1252tr (by decide +kernel) c1252tl_closed c1252tr_closed
noncomputable def c1252 : VerifiedNonhalting4 := ⟨c1252M,
  GhostNGram.check_neverHalts c1252M c1252S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1252t_closed)⟩
noncomputable def c1253M : Machine 4 := unpackMachine4 1123909257
noncomputable def c1253tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x303103c7c0cf333fccf3c0ff000c3c3033c3ff0
noncomputable def c1253tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ccd0f3700dc334ccdcfc4ff133c7cf10fc7ff1
noncomputable def c1253tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c1253tll c1253tlr
noncomputable def c1253trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3e0cf8f02fc08c3ef0083023f37fcd300b302
noncomputable def c1253trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f3cfcf03303cf0f3f3f8ffe3cfbf3e33fbffe
noncomputable def c1253tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13118) c1253trl c1253trr
noncomputable def c1253t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13261) c1253tl c1253tr
noncomputable def c1253S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1253t⟩
theorem c1253tll_closed : every (GhostNGram.checkLocal c1253M c1253S 1) c1253tll.values = true := by
  decide +kernel
theorem c1253tlr_closed : every (GhostNGram.checkLocal c1253M c1253S 1) c1253tlr.values = true := by
  decide +kernel
theorem c1253tl_closed : every (GhostNGram.checkLocal c1253M c1253S 1) c1253tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c1253tll c1253tlr (by decide +kernel) c1253tll_closed c1253tlr_closed
theorem c1253trl_closed : every (GhostNGram.checkLocal c1253M c1253S 1) c1253trl.values = true := by
  decide +kernel
theorem c1253trr_closed : every (GhostNGram.checkLocal c1253M c1253S 1) c1253trr.values = true := by
  decide +kernel
theorem c1253tr_closed : every (GhostNGram.checkLocal c1253M c1253S 1) c1253tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13118) c1253trl c1253trr (by decide +kernel) c1253trl_closed c1253trr_closed
theorem c1253t_closed : every (GhostNGram.checkLocal c1253M c1253S 1) c1253t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13261) c1253tl c1253tr (by decide +kernel) c1253tl_closed c1253tr_closed
noncomputable def c1253 : VerifiedNonhalting4 := ⟨c1253M,
  GhostNGram.check_neverHalts c1253M c1253S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1253t_closed)⟩
noncomputable def c1254M : Machine 4 := unpackMachine4 1123909277
noncomputable def c1254tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf330fcc3033c0c3333cf03fc3c3000c0c3033c3ff0
noncomputable def c1254tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ccd0f340cdc334ccdcfc4ff103c70f10fc7ff1
noncomputable def c1254tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16332) c1254tll c1254tlr
noncomputable def c1254trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xccf8f3ec0f8c3e0cfb3023c0b0023f37fcd0c0bf02
noncomputable def c1254trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f3cfcc03303cf0f3cff8ffec3f8cfef3fbffe
noncomputable def c1254tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16190) c1254trl c1254trr
noncomputable def c1254t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13261) c1254tl c1254tr
noncomputable def c1254S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1254t⟩
theorem c1254tll_closed : every (GhostNGram.checkLocal c1254M c1254S 1) c1254tll.values = true := by
  decide +kernel
theorem c1254tlr_closed : every (GhostNGram.checkLocal c1254M c1254S 1) c1254tlr.values = true := by
  decide +kernel
theorem c1254tl_closed : every (GhostNGram.checkLocal c1254M c1254S 1) c1254tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16332) c1254tll c1254tlr (by decide +kernel) c1254tll_closed c1254tlr_closed
theorem c1254trl_closed : every (GhostNGram.checkLocal c1254M c1254S 1) c1254trl.values = true := by
  decide +kernel
theorem c1254trr_closed : every (GhostNGram.checkLocal c1254M c1254S 1) c1254trr.values = true := by
  decide +kernel
theorem c1254tr_closed : every (GhostNGram.checkLocal c1254M c1254S 1) c1254tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16190) c1254trl c1254trr (by decide +kernel) c1254trl_closed c1254trr_closed
theorem c1254t_closed : every (GhostNGram.checkLocal c1254M c1254S 1) c1254t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13261) c1254tl c1254tr (by decide +kernel) c1254tl_closed c1254tr_closed
noncomputable def c1254 : VerifiedNonhalting4 := ⟨c1254M,
  GhostNGram.check_neverHalts c1254M c1254S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1254t_closed)⟩
noncomputable def c1255M : Machine 4 := unpackMachine4 1123909457
noncomputable def c1255tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x33343f1f034cf1f0c40f1f3c7cfcffc3c3cf3c0030f0c0cf03fc3ffc
noncomputable def c1255tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f3c0cc0f333f8f3efcf8ffef0f830230fbfcd0f34fcdf00833e
noncomputable def c1255t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c1255tl c1255tr
noncomputable def c1255S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1255t⟩
theorem c1255tl_closed : every (GhostNGram.checkLocal c1255M c1255S 1) c1255tl.values = true := by
  decide +kernel
theorem c1255tr_closed : every (GhostNGram.checkLocal c1255M c1255S 1) c1255tr.values = true := by
  decide +kernel
theorem c1255t_closed : every (GhostNGram.checkLocal c1255M c1255S 1) c1255t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c1255tl c1255tr (by decide +kernel) c1255tl_closed c1255tr_closed
noncomputable def c1255 : VerifiedNonhalting4 := ⟨c1255M,
  GhostNGram.check_neverHalts c1255M c1255S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1255t_closed)⟩
noncomputable def c1256M : Machine 4 := unpackMachine4 1123909477
noncomputable def c1256tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf34ccdf337cf103c4cf10fc7cfcffc3c3cf3c0030f0c0cf03fc3ffc
noncomputable def c1256tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f3c0cc0f33ff8cfef3fbffe3cfbc3e0cf8302ff37c0230fbf3e
noncomputable def c1256t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c1256tl c1256tr
noncomputable def c1256S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1256t⟩
theorem c1256tl_closed : every (GhostNGram.checkLocal c1256M c1256S 1) c1256tl.values = true := by
  decide +kernel
theorem c1256tr_closed : every (GhostNGram.checkLocal c1256M c1256S 1) c1256tr.values = true := by
  decide +kernel
theorem c1256t_closed : every (GhostNGram.checkLocal c1256M c1256S 1) c1256t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c1256tl c1256tr (by decide +kernel) c1256tl_closed c1256tr_closed
noncomputable def c1256 : VerifiedNonhalting4 := ⟨c1256M,
  GhostNGram.check_neverHalts c1256M c1256S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1256t_closed)⟩
noncomputable def c1257M : Machine 4 := unpackMachine4 3747909217
noncomputable def c1257tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcd03c70f10034ff000c3c3033c0031
noncomputable def c1257tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc20c0b3023c0b0020f373cd0008c02
noncomputable def c1257tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c1257tll c1257tlr
noncomputable def c1257trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30330cfb33e00ccfc233083c2cf08c3e
noncomputable def c1257trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33cf033f0cf0f3c00fc3cc3f3cfcf00f
noncomputable def c1257tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 243) c1257trl c1257trr
noncomputable def c1257t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12482) c1257tl c1257tr
noncomputable def c1257S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c1257t⟩
theorem c1257tll_closed : every (GhostNGram.checkLocal c1257M c1257S 1) c1257tll.values = true := by
  decide +kernel
theorem c1257tlr_closed : every (GhostNGram.checkLocal c1257M c1257S 1) c1257tlr.values = true := by
  decide +kernel
theorem c1257tl_closed : every (GhostNGram.checkLocal c1257M c1257S 1) c1257tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c1257tll c1257tlr (by decide +kernel) c1257tll_closed c1257tlr_closed
theorem c1257trl_closed : every (GhostNGram.checkLocal c1257M c1257S 1) c1257trl.values = true := by
  decide +kernel
theorem c1257trr_closed : every (GhostNGram.checkLocal c1257M c1257S 1) c1257trr.values = true := by
  decide +kernel
theorem c1257tr_closed : every (GhostNGram.checkLocal c1257M c1257S 1) c1257tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 243) c1257trl c1257trr (by decide +kernel) c1257trl_closed c1257trr_closed
theorem c1257t_closed : every (GhostNGram.checkLocal c1257M c1257S 1) c1257t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12482) c1257tl c1257tr (by decide +kernel) c1257tl_closed c1257tr_closed
noncomputable def c1257 : VerifiedNonhalting4 := ⟨c1257M,
  GhostNGram.check_neverHalts c1257M c1257S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1257t_closed)⟩
noncomputable def c1258M : Machine 4 := unpackMachine4 8867909217
noncomputable def c1258tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3334ff0ffc00f1fcc0cf000c3c300cc3cf0
noncomputable def c1258tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3c0f30fcc0cf30f833e3f343020f08f3e
noncomputable def c1258t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c1258tl c1258tr
noncomputable def c1258S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1258t⟩
theorem c1258tl_closed : every (GhostNGram.checkLocal c1258M c1258S 1) c1258tl.values = true := by
  decide +kernel
theorem c1258tr_closed : every (GhostNGram.checkLocal c1258M c1258S 1) c1258tr.values = true := by
  decide +kernel
theorem c1258t_closed : every (GhostNGram.checkLocal c1258M c1258S 1) c1258t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c1258tl c1258tr (by decide +kernel) c1258tl_closed c1258tr_closed
noncomputable def c1258 : VerifiedNonhalting4 := ⟨c1258M,
  GhostNGram.check_neverHalts c1258M c1258S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1258t_closed)⟩
noncomputable def c1259M : Machine 4 := unpackMachine4 12707909217
noncomputable def c1259tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f3430203c4ccd0f37cf03fc3f3000c3c3033c3ff0
noncomputable def c1259tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33c3cf0fcc00f0c3c0330ccc33e0f08c3e3cf80f3
noncomputable def c1259t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c1259tl c1259tr
noncomputable def c1259S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1259t⟩
theorem c1259tl_closed : every (GhostNGram.checkLocal c1259M c1259S 1) c1259tl.values = true := by
  decide +kernel
theorem c1259tr_closed : every (GhostNGram.checkLocal c1259M c1259S 1) c1259tr.values = true := by
  decide +kernel
theorem c1259t_closed : every (GhostNGram.checkLocal c1259M c1259S 1) c1259t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c1259tl c1259tr (by decide +kernel) c1259tl_closed c1259tr_closed
noncomputable def c1259 : VerifiedNonhalting4 := ⟨c1259M,
  GhostNGram.check_neverHalts c1259M c1259S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1259t_closed)⟩
noncomputable def c1260M : Machine 4 := unpackMachine4 16547909217
noncomputable def c1260tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf34c0d0334ccd33c0ff000c0c30f0c00f1
noncomputable def c1260tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff03cc3f303fcc3e0c083c200f833e
noncomputable def c1260t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c1260tl c1260tr
noncomputable def c1260S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1260t⟩
theorem c1260tl_closed : every (GhostNGram.checkLocal c1260M c1260S 1) c1260tl.values = true := by
  decide +kernel
theorem c1260tr_closed : every (GhostNGram.checkLocal c1260M c1260S 1) c1260tr.values = true := by
  decide +kernel
theorem c1260t_closed : every (GhostNGram.checkLocal c1260M c1260S 1) c1260t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c1260tl c1260tr (by decide +kernel) c1260tl_closed c1260tr_closed
noncomputable def c1260 : VerifiedNonhalting4 := ⟨c1260M,
  GhostNGram.check_neverHalts c1260M c1260S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1260t_closed)⟩
noncomputable def c1261M : Machine 4 := unpackMachine4 25507909217
noncomputable def c1261t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff0fcc0ff0cf83c230f80f30f340f13334cf000c3c303fc0302
noncomputable def c1261S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1261t⟩
theorem c1261t_closed : every (GhostNGram.checkLocal c1261M c1261S 1) c1261t.values = true := by
  decide +kernel
noncomputable def c1261 : VerifiedNonhalting4 := ⟨c1261M,
  GhostNGram.check_neverHalts c1261M c1261S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1261t_closed)⟩
noncomputable def c1262M : Machine 4 := unpackMachine4 1251909217
noncomputable def c1262t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cc3f30c08c3e0cf80f13334cf000c3c303fc03cd
noncomputable def c1262S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1262t⟩
theorem c1262t_closed : every (GhostNGram.checkLocal c1262M c1262S 1) c1262t.values = true := by
  decide +kernel
noncomputable def c1262 : VerifiedNonhalting4 := ⟨c1262M,
  GhostNGram.check_neverHalts c1262M c1262S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1262t_closed)⟩
noncomputable def c1263M : Machine 4 := unpackMachine4 36229217
noncomputable def c1263t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf3e30f833e3f34ccd0f34302ffc3cf03fc3f3000c3c3033c00f1
noncomputable def c1263S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1263t⟩
theorem c1263t_closed : every (GhostNGram.checkLocal c1263M c1263S 1) c1263t.values = true := by
  decide +kernel
noncomputable def c1263 : VerifiedNonhalting4 := ⟨c1263M,
  GhostNGram.check_neverHalts c1263M c1263S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1263t_closed)⟩
noncomputable def c1264M : Machine 4 := unpackMachine4 100709217
noncomputable def c1264tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffc3cf03fc3f3000c3c300cc0cf0
noncomputable def c1264tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc33e3cf830233343cd3f34c3e
noncomputable def c1264t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c1264tl c1264tr
noncomputable def c1264S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1264t⟩
theorem c1264tl_closed : every (GhostNGram.checkLocal c1264M c1264S 1) c1264tl.values = true := by
  decide +kernel
theorem c1264tr_closed : every (GhostNGram.checkLocal c1264M c1264S 1) c1264tr.values = true := by
  decide +kernel
theorem c1264t_closed : every (GhostNGram.checkLocal c1264M c1264S 1) c1264t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c1264tl c1264tr (by decide +kernel) c1264tl_closed c1264tr_closed
noncomputable def c1264 : VerifiedNonhalting4 := ⟨c1264M,
  GhostNGram.check_neverHalts c1264M c1264S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1264t_closed)⟩
noncomputable def c1265M : Machine 4 := unpackMachine4 5284709217
noncomputable def c1265tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x20c00830cd0003400cd00f34033103cc430f0000c0f030000c400f1
noncomputable def c1265tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc3c0f0f0030c03c30003c033e0000c33c203c0830c20c0f80c03
noncomputable def c1265t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 770) c1265tl c1265tr
noncomputable def c1265S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xf0fc300), (unpackWindows 2 3 2 0xc0), c1265t⟩
theorem c1265tl_closed : every (GhostNGram.checkLocal c1265M c1265S 2) c1265tl.values = true := by
  decide +kernel
theorem c1265tr_closed : every (GhostNGram.checkLocal c1265M c1265S 2) c1265tr.values = true := by
  decide +kernel
theorem c1265t_closed : every (GhostNGram.checkLocal c1265M c1265S 2) c1265t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 770) c1265tl c1265tr (by decide +kernel) c1265tl_closed c1265tr_closed
noncomputable def c1265 : VerifiedNonhalting4 := ⟨c1265M,
  GhostNGram.check_neverHalts c1265M c1265S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1265t_closed)⟩
noncomputable def c1266M : Machine 4 := unpackMachine4 7844709217
noncomputable def c1266tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33343cd00c433103c7cf03fc3f3000c3c3033c3ff0
noncomputable def c1266tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf0c3c33e3cf80033308fc230083023c08c3e
noncomputable def c1266t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c1266tl c1266tr
noncomputable def c1266S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1266t⟩
theorem c1266tl_closed : every (GhostNGram.checkLocal c1266M c1266S 1) c1266tl.values = true := by
  decide +kernel
theorem c1266tr_closed : every (GhostNGram.checkLocal c1266M c1266S 1) c1266tr.values = true := by
  decide +kernel
theorem c1266t_closed : every (GhostNGram.checkLocal c1266M c1266S 1) c1266t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c1266tl c1266tr (by decide +kernel) c1266tl_closed c1266tr_closed
noncomputable def c1266 : VerifiedNonhalting4 := ⟨c1266M,
  GhostNGram.check_neverHalts c1266M c1266S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1266t_closed)⟩
noncomputable def c1267M : Machine 4 := unpackMachine4 9124709217
noncomputable def c1267tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33343cd00c433103c7cf03fc3f3000c3c3033c3ff0
noncomputable def c1267tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf0c3c33e3cf80033308fc230083023c08c3e
noncomputable def c1267t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c1267tl c1267tr
noncomputable def c1267S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1267t⟩
theorem c1267tl_closed : every (GhostNGram.checkLocal c1267M c1267S 1) c1267tl.values = true := by
  decide +kernel
theorem c1267tr_closed : every (GhostNGram.checkLocal c1267M c1267S 1) c1267tr.values = true := by
  decide +kernel
theorem c1267t_closed : every (GhostNGram.checkLocal c1267M c1267S 1) c1267t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c1267tl c1267tr (by decide +kernel) c1267tl_closed c1267tr_closed
noncomputable def c1267 : VerifiedNonhalting4 := ⟨c1267M,
  GhostNGram.check_neverHalts c1267M c1267S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1267t_closed)⟩
noncomputable def c1268M : Machine 4 := unpackMachine4 10404709217
noncomputable def c1268tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33343cd00c433103c7cf03fc3f3000c3c3033c3ff0
noncomputable def c1268tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c30f0cf8f3e000ccc23f083020008c023c08c3e
noncomputable def c1268t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c1268tl c1268tr
noncomputable def c1268S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1268t⟩
theorem c1268tl_closed : every (GhostNGram.checkLocal c1268M c1268S 1) c1268tl.values = true := by
  decide +kernel
theorem c1268tr_closed : every (GhostNGram.checkLocal c1268M c1268S 1) c1268tr.values = true := by
  decide +kernel
theorem c1268t_closed : every (GhostNGram.checkLocal c1268M c1268S 1) c1268t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c1268tl c1268tr (by decide +kernel) c1268tl_closed c1268tr_closed
noncomputable def c1268 : VerifiedNonhalting4 := ⟨c1268M,
  GhostNGram.check_neverHalts c1268M c1268S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1268t_closed)⟩
noncomputable def c1269M : Machine 4 := unpackMachine4 11684709217
noncomputable def c1269tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33343cd00c433103c7cf03fc3f3000c3c3033c3ff0
noncomputable def c1269tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf0c3c33e3cf80033308fc230083023c08c3e
noncomputable def c1269t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c1269tl c1269tr
noncomputable def c1269S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1269t⟩
theorem c1269tl_closed : every (GhostNGram.checkLocal c1269M c1269S 1) c1269tl.values = true := by
  decide +kernel
theorem c1269tr_closed : every (GhostNGram.checkLocal c1269M c1269S 1) c1269tr.values = true := by
  decide +kernel
theorem c1269t_closed : every (GhostNGram.checkLocal c1269M c1269S 1) c1269t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c1269tl c1269tr (by decide +kernel) c1269tl_closed c1269tr_closed
noncomputable def c1269 : VerifiedNonhalting4 := ⟨c1269M,
  GhostNGram.check_neverHalts c1269M c1269S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1269t_closed)⟩
noncomputable def c1270M : Machine 4 := unpackMachine4 14244709217
noncomputable def c1270tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf103340313fc3ff00cc7f3033c3c3000c0c303cc3cf0
noncomputable def c1270tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f0cfcf3e30f833e000cf023308c020f34fcd0c08fc2
noncomputable def c1270t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c1270tl c1270tr
noncomputable def c1270S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1270t⟩
theorem c1270tl_closed : every (GhostNGram.checkLocal c1270M c1270S 1) c1270tl.values = true := by
  decide +kernel
theorem c1270tr_closed : every (GhostNGram.checkLocal c1270M c1270S 1) c1270tr.values = true := by
  decide +kernel
theorem c1270t_closed : every (GhostNGram.checkLocal c1270M c1270S 1) c1270t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c1270tl c1270tr (by decide +kernel) c1270tl_closed c1270tr_closed
noncomputable def c1270 : VerifiedNonhalting4 := ⟨c1270M,
  GhostNGram.check_neverHalts c1270M c1270S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1270t_closed)⟩
noncomputable def c1271M : Machine 4 := unpackMachine4 16804709217
noncomputable def c1271tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33343cd00c433103c7cf03fc3f3000c3c3033c3ff0
noncomputable def c1271tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f0cfc33e3cf80033308fc230083023c08c3e
noncomputable def c1271t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c1271tl c1271tr
noncomputable def c1271S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1271t⟩
theorem c1271tl_closed : every (GhostNGram.checkLocal c1271M c1271S 1) c1271tl.values = true := by
  decide +kernel
theorem c1271tr_closed : every (GhostNGram.checkLocal c1271M c1271S 1) c1271tr.values = true := by
  decide +kernel
theorem c1271t_closed : every (GhostNGram.checkLocal c1271M c1271S 1) c1271t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c1271tl c1271tr (by decide +kernel) c1271tl_closed c1271tr_closed
noncomputable def c1271 : VerifiedNonhalting4 := ⟨c1271M,
  GhostNGram.check_neverHalts c1271M c1271S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1271t_closed)⟩
noncomputable def c1272M : Machine 4 := unpackMachine4 21924709217
noncomputable def c1272tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33343cd00c433103c7cf03fc3f3000c3c3033c3ff0
noncomputable def c1272tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f0cfc33e3cf80033308fc230083023c08c3e
noncomputable def c1272t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c1272tl c1272tr
noncomputable def c1272S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1272t⟩
theorem c1272tl_closed : every (GhostNGram.checkLocal c1272M c1272S 1) c1272tl.values = true := by
  decide +kernel
theorem c1272tr_closed : every (GhostNGram.checkLocal c1272M c1272S 1) c1272tr.values = true := by
  decide +kernel
theorem c1272t_closed : every (GhostNGram.checkLocal c1272M c1272S 1) c1272t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c1272tl c1272tr (by decide +kernel) c1272tl_closed c1272tr_closed
noncomputable def c1272 : VerifiedNonhalting4 := ⟨c1272M,
  GhostNGram.check_neverHalts c1272M c1272S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1272t_closed)⟩
noncomputable def c1273M : Machine 4 := unpackMachine4 23204709217
noncomputable def c1273tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x30cd00f3400f13ffc00f31033c433f03cfc030f0000c0f0300f3c03ff0
noncomputable def c1273tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc0c0f3f03cf83f3e0300c3fc20c0f80cc20ff340f020cf08033e
noncomputable def c1273t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4045) c1273tl c1273tr
noncomputable def c1273S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 2 3 2 0xc0), c1273t⟩
theorem c1273tl_closed : every (GhostNGram.checkLocal c1273M c1273S 2) c1273tl.values = true := by
  decide +kernel
theorem c1273tr_closed : every (GhostNGram.checkLocal c1273M c1273S 2) c1273tr.values = true := by
  decide +kernel
theorem c1273t_closed : every (GhostNGram.checkLocal c1273M c1273S 2) c1273t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4045) c1273tl c1273tr (by decide +kernel) c1273tl_closed c1273tr_closed
noncomputable def c1273 : VerifiedNonhalting4 := ⟨c1273M,
  GhostNGram.check_neverHalts c1273M c1273S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1273t_closed)⟩
noncomputable def c1274M : Machine 4 := unpackMachine4 24484709217
noncomputable def c1274tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33343cd003433103c430dffc3cf03fc3f3000c3c3033c0031
noncomputable def c1274tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f0cfc0030cf8f3e030ccc23f083020008c023c08c3e
noncomputable def c1274t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c1274tl c1274tr
noncomputable def c1274S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1274t⟩
theorem c1274tl_closed : every (GhostNGram.checkLocal c1274M c1274S 1) c1274tl.values = true := by
  decide +kernel
theorem c1274tr_closed : every (GhostNGram.checkLocal c1274M c1274S 1) c1274tr.values = true := by
  decide +kernel
theorem c1274t_closed : every (GhostNGram.checkLocal c1274M c1274S 1) c1274t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c1274tl c1274tr (by decide +kernel) c1274tl_closed c1274tr_closed
noncomputable def c1274 : VerifiedNonhalting4 := ⟨c1274M,
  GhostNGram.check_neverHalts c1274M c1274S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1274t_closed)⟩
noncomputable def c1275M : Machine 4 := unpackMachine4 228709217
noncomputable def c1275tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c4ff0ffc0cf000c3c30fcc3cf0
noncomputable def c1275tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc33e3cf83020f34fcd0008c3e
noncomputable def c1275t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c1275tl c1275tr
noncomputable def c1275S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1275t⟩
theorem c1275tl_closed : every (GhostNGram.checkLocal c1275M c1275S 1) c1275tl.values = true := by
  decide +kernel
theorem c1275tr_closed : every (GhostNGram.checkLocal c1275M c1275S 1) c1275tr.values = true := by
  decide +kernel
theorem c1275t_closed : every (GhostNGram.checkLocal c1275M c1275S 1) c1275t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c1275tl c1275tr (by decide +kernel) c1275tl_closed c1275tr_closed
noncomputable def c1275 : VerifiedNonhalting4 := ⟨c1275M,
  GhostNGram.check_neverHalts c1275M c1275S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1275t_closed)⟩
noncomputable def c1276M : Machine 4 := unpackMachine4 2852709217
noncomputable def c1276t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x33c0f0300f0c00030c0f8033e0300c00020c33403cd003c400303c0c030f0000340f02
noncomputable def c1276S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0x3c3f00), (unpackWindows 2 3 2 0xc0), c1276t⟩
theorem c1276t_closed : every (GhostNGram.checkLocal c1276M c1276S 2) c1276t.values = true := by
  decide +kernel
noncomputable def c1276 : VerifiedNonhalting4 := ⟨c1276M,
  GhostNGram.check_neverHalts c1276M c1276S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1276t_closed)⟩
noncomputable def c1277M : Machine 4 := unpackMachine4 4132709217
noncomputable def c1277tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30203c0830cd00f3400020c3c000f1000c030303c0c000cd
noncomputable def c1277tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33c00c300f0c000f0300c03030c0f8033e0000c0f03
noncomputable def c1277t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62) c1277tl c1277tr
noncomputable def c1277S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xf0fc300), (unpackWindows 2 3 2 0xc0), c1277t⟩
theorem c1277tl_closed : every (GhostNGram.checkLocal c1277M c1277S 2) c1277tl.values = true := by
  decide +kernel
theorem c1277tr_closed : every (GhostNGram.checkLocal c1277M c1277S 2) c1277tr.values = true := by
  decide +kernel
theorem c1277t_closed : every (GhostNGram.checkLocal c1277M c1277S 2) c1277t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62) c1277tl c1277tr (by decide +kernel) c1277tl_closed c1277tr_closed
noncomputable def c1277 : VerifiedNonhalting4 := ⟨c1277M,
  GhostNGram.check_neverHalts c1277M c1277S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1277t_closed)⟩
noncomputable def c1278M : Machine 4 := unpackMachine4 7972709217
noncomputable def c1278tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf34fcdffc00f13334cf0f3c033000c3c30fcc0ff0
noncomputable def c1278tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf0f3c3c3003c30f000c30330f833e3cf80c3
noncomputable def c1278t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 770) c1278tl c1278tr
noncomputable def c1278S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1278t⟩
theorem c1278tl_closed : every (GhostNGram.checkLocal c1278M c1278S 1) c1278tl.values = true := by
  decide +kernel
theorem c1278tr_closed : every (GhostNGram.checkLocal c1278M c1278S 1) c1278tr.values = true := by
  decide +kernel
theorem c1278t_closed : every (GhostNGram.checkLocal c1278M c1278S 1) c1278t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 770) c1278tl c1278tr (by decide +kernel) c1278tl_closed c1278tr_closed
noncomputable def c1278 : VerifiedNonhalting4 := ⟨c1278M,
  GhostNGram.check_neverHalts c1278M c1278S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1278t_closed)⟩
noncomputable def c1279M : Machine 4 := unpackMachine4 15652709217
noncomputable def c1279tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3c00bf0020c334300d0033403cdfc0c430313c0c4f030000c030300c3c000f1
noncomputable def c1279tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xfc0fc00ff0c0fc03c3000fcf03f03c0c0c0300c0c303e03c08003e00cf800c3
noncomputable def c1279t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 770) c1279tl c1279tr
noncomputable def c1279S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xf0fc300), (unpackWindows 4 3 2 0xfcf0c0), c1279t⟩
theorem c1279tl_closed : every (GhostNGram.checkLocal c1279M c1279S 2) c1279tl.values = true := by
  decide +kernel
theorem c1279tr_closed : every (GhostNGram.checkLocal c1279M c1279S 2) c1279tr.values = true := by
  decide +kernel
theorem c1279t_closed : every (GhostNGram.checkLocal c1279M c1279S 2) c1279t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 770) c1279tl c1279tr (by decide +kernel) c1279tl_closed c1279tr_closed
noncomputable def c1279 : VerifiedNonhalting4 := ⟨c1279M,
  GhostNGram.check_neverHalts c1279M c1279S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1279t_closed)⟩
noncomputable def c1280M : Machine 4 := unpackMachine4 16932709217
noncomputable def c1280t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3c3003fc0c030c0f8033e03c0c30cd00f3430f0000c0f030003c40f02
noncomputable def c1280S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0x3c3f00), (unpackWindows 2 3 2 0xc0), c1280t⟩
theorem c1280t_closed : every (GhostNGram.checkLocal c1280M c1280S 2) c1280t.values = true := by
  decide +kernel
noncomputable def c1280 : VerifiedNonhalting4 := ⟨c1280M,
  GhostNGram.check_neverHalts c1280M c1280S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1280t_closed)⟩
noncomputable def c1281M : Machine 4 := unpackMachine4 23332709217
noncomputable def c1281tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f3430203c4ccd0f37cf03fc3f3000c3c3033c3ff0
noncomputable def c1281tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fc3ff0f0c03f0cfc0030c0c33e0f08c3e3cf80c3
noncomputable def c1281t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c1281tl c1281tr
noncomputable def c1281S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1281t⟩
theorem c1281tl_closed : every (GhostNGram.checkLocal c1281M c1281S 1) c1281tl.values = true := by
  decide +kernel
theorem c1281tr_closed : every (GhostNGram.checkLocal c1281M c1281S 1) c1281tr.values = true := by
  decide +kernel
theorem c1281t_closed : every (GhostNGram.checkLocal c1281M c1281S 1) c1281t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c1281tl c1281tr (by decide +kernel) c1281tl_closed c1281tr_closed
noncomputable def c1281 : VerifiedNonhalting4 := ⟨c1281M,
  GhostNGram.check_neverHalts c1281M c1281S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1281t_closed)⟩
noncomputable def c1282M : Machine 4 := unpackMachine4 420709217
noncomputable def c1282t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc33e3cf83020f34fcd30f80f13fc3ff033c0030f0c3f30f3c0ccd
noncomputable def c1282S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1282t⟩
theorem c1282t_closed : every (GhostNGram.checkLocal c1282M c1282S 1) c1282t.values = true := by
  decide +kernel
noncomputable def c1282 : VerifiedNonhalting4 := ⟨c1282M,
  GhostNGram.check_neverHalts c1282M c1282S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1282t_closed)⟩
noncomputable def c1283M : Machine 4 := unpackMachine4 1764709217
noncomputable def c1283tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c4ff0ffc0031fcc0cf000c3c300cc3cf0
noncomputable def c1283tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c33e3cf80030c08f020f34fcd3008c3e
noncomputable def c1283t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c1283tl c1283tr
noncomputable def c1283S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1283t⟩
theorem c1283tl_closed : every (GhostNGram.checkLocal c1283M c1283S 1) c1283tl.values = true := by
  decide +kernel
theorem c1283tr_closed : every (GhostNGram.checkLocal c1283M c1283S 1) c1283tr.values = true := by
  decide +kernel
theorem c1283t_closed : every (GhostNGram.checkLocal c1283M c1283S 1) c1283t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c1283tl c1283tr (by decide +kernel) c1283tl_closed c1283tr_closed
noncomputable def c1283 : VerifiedNonhalting4 := ⟨c1283M,
  GhostNGram.check_neverHalts c1283M c1283S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1283t_closed)⟩
noncomputable def c1284M : Machine 4 := unpackMachine4 8164709217
noncomputable def c1284tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3337ff000c40f133c3cf000c3c30fcc0ff0
noncomputable def c1284tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf0cf8f3e000cf023f34c020c08c3e
noncomputable def c1284t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c1284tl c1284tr
noncomputable def c1284S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1284t⟩
theorem c1284tl_closed : every (GhostNGram.checkLocal c1284M c1284S 1) c1284tl.values = true := by
  decide +kernel
theorem c1284tr_closed : every (GhostNGram.checkLocal c1284M c1284S 1) c1284tr.values = true := by
  decide +kernel
theorem c1284t_closed : every (GhostNGram.checkLocal c1284M c1284S 1) c1284t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c1284tl c1284tr (by decide +kernel) c1284tl_closed c1284tr_closed
noncomputable def c1284 : VerifiedNonhalting4 := ⟨c1284M,
  GhostNGram.check_neverHalts c1284M c1284S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1284t_closed)⟩
noncomputable def c1285M : Machine 4 := unpackMachine4 22244709217
noncomputable def c1285tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3337ff000c40f133c3cf000c3c30fcc0ff0
noncomputable def c1285tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f0cf8f3e000cf023f34c020c08c3e
noncomputable def c1285t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c1285tl c1285tr
noncomputable def c1285S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1285t⟩
theorem c1285tl_closed : every (GhostNGram.checkLocal c1285M c1285S 1) c1285tl.values = true := by
  decide +kernel
theorem c1285tr_closed : every (GhostNGram.checkLocal c1285M c1285S 1) c1285tr.values = true := by
  decide +kernel
theorem c1285t_closed : every (GhostNGram.checkLocal c1285M c1285S 1) c1285t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c1285tl c1285tr (by decide +kernel) c1285tl_closed c1285tr_closed
noncomputable def c1285 : VerifiedNonhalting4 := ⟨c1285M,
  GhostNGram.check_neverHalts c1285M c1285S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1285t_closed)⟩
noncomputable def c1286M : Machine 4 := unpackMachine4 23524709217
noncomputable def c1286tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccd0f37ff000c40f133c3cf000c3c30fcc0ff0
noncomputable def c1286tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcf3e000c3030308c3e30083023c0833e
noncomputable def c1286t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c1286tl c1286tr
noncomputable def c1286S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1286t⟩
theorem c1286tl_closed : every (GhostNGram.checkLocal c1286M c1286S 1) c1286tl.values = true := by
  decide +kernel
theorem c1286tr_closed : every (GhostNGram.checkLocal c1286M c1286S 1) c1286tr.values = true := by
  decide +kernel
theorem c1286t_closed : every (GhostNGram.checkLocal c1286M c1286S 1) c1286t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c1286tl c1286tr (by decide +kernel) c1286tl_closed c1286tr_closed
noncomputable def c1286 : VerifiedNonhalting4 := ⟨c1286M,
  GhostNGram.check_neverHalts c1286M c1286S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1286t_closed)⟩
noncomputable def c1287M : Machine 4 := unpackMachine4 548709217
noncomputable def c1287tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c4ff0ffc0cf000c3c30fcc3cf0
noncomputable def c1287tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc33e3cf83020f34fcd0008c3e
noncomputable def c1287t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c1287tl c1287tr
noncomputable def c1287S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1287t⟩
theorem c1287tl_closed : every (GhostNGram.checkLocal c1287M c1287S 1) c1287tl.values = true := by
  decide +kernel
theorem c1287tr_closed : every (GhostNGram.checkLocal c1287M c1287S 1) c1287tr.values = true := by
  decide +kernel
theorem c1287t_closed : every (GhostNGram.checkLocal c1287M c1287S 1) c1287t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c1287tl c1287tr (by decide +kernel) c1287tl_closed c1287tr_closed
noncomputable def c1287 : VerifiedNonhalting4 := ⟨c1287M,
  GhostNGram.check_neverHalts c1287M c1287S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1287t_closed)⟩
noncomputable def c1288M : Machine 4 := unpackMachine4 612709217
noncomputable def c1288t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc33e3cf83020f34fcd30f80f13fc3ff033c0030f0c3f30f3c0ccd
noncomputable def c1288S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1288t⟩
theorem c1288t_closed : every (GhostNGram.checkLocal c1288M c1288S 1) c1288t.values = true := by
  decide +kernel
noncomputable def c1288 : VerifiedNonhalting4 := ⟨c1288M,
  GhostNGram.check_neverHalts c1288M c1288S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1288t_closed)⟩
noncomputable def c1289M : Machine 4 := unpackMachine4 740709217
noncomputable def c1289tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff033c3cf03fc0f3000c0c30f0c3f30
noncomputable def c1289tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3330f833e3cf8fcd0334ccd0f34302
noncomputable def c1289t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c1289tl c1289tr
noncomputable def c1289S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1289t⟩
theorem c1289tl_closed : every (GhostNGram.checkLocal c1289M c1289S 1) c1289tl.values = true := by
  decide +kernel
theorem c1289tr_closed : every (GhostNGram.checkLocal c1289M c1289S 1) c1289tr.values = true := by
  decide +kernel
theorem c1289t_closed : every (GhostNGram.checkLocal c1289M c1289S 1) c1289t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c1289tl c1289tr (by decide +kernel) c1289tl_closed c1289tr_closed
noncomputable def c1289 : VerifiedNonhalting4 := ⟨c1289M,
  GhostNGram.check_neverHalts c1289M c1289S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1289t_closed)⟩
noncomputable def c1290M : Machine 4 := unpackMachine4 9764709217
noncomputable def c1290tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccd0f340f130c4f310037cf03fc3f3000c3c3033c3ff0
noncomputable def c1290tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x303cf0f0cf8f3e00cfcc2ff08302000bc02fc08c3e
noncomputable def c1290t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c1290tl c1290tr
noncomputable def c1290S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1290t⟩
theorem c1290tl_closed : every (GhostNGram.checkLocal c1290M c1290S 1) c1290tl.values = true := by
  decide +kernel
theorem c1290tr_closed : every (GhostNGram.checkLocal c1290M c1290S 1) c1290tr.values = true := by
  decide +kernel
theorem c1290t_closed : every (GhostNGram.checkLocal c1290M c1290S 1) c1290t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c1290tl c1290tr (by decide +kernel) c1290tl_closed c1290tr_closed
noncomputable def c1290 : VerifiedNonhalting4 := ⟨c1290M,
  GhostNGram.check_neverHalts c1290M c1290S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1290t_closed)⟩
noncomputable def c1291M : Machine 4 := unpackMachine4 11044709217
noncomputable def c1291tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x334ccd3cc7ff030c40f1f3c3f3033c3c3000c0c303cc0ff0
noncomputable def c1291tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc0f3c3cf3e30f833e00cfcc2ff083023f37c02fc0803e
noncomputable def c1291t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c1291tl c1291tr
noncomputable def c1291S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1291t⟩
theorem c1291tl_closed : every (GhostNGram.checkLocal c1291M c1291S 1) c1291tl.values = true := by
  decide +kernel
theorem c1291tr_closed : every (GhostNGram.checkLocal c1291M c1291S 1) c1291tr.values = true := by
  decide +kernel
theorem c1291t_closed : every (GhostNGram.checkLocal c1291M c1291S 1) c1291t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c1291tl c1291tr (by decide +kernel) c1291tl_closed c1291tr_closed
noncomputable def c1291 : VerifiedNonhalting4 := ⟨c1291M,
  GhostNGram.check_neverHalts c1291M c1291S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1291t_closed)⟩
noncomputable def c1292M : Machine 4 := unpackMachine4 12324709217
noncomputable def c1292tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33343cd30c4f3103c7cf03fc3f3000c3c3033c3ff0
noncomputable def c1292tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x303cf0f3cf8033003ffc230fbf02f008302f30833e
noncomputable def c1292t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c1292tl c1292tr
noncomputable def c1292S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1292t⟩
theorem c1292tl_closed : every (GhostNGram.checkLocal c1292M c1292S 1) c1292tl.values = true := by
  decide +kernel
theorem c1292tr_closed : every (GhostNGram.checkLocal c1292M c1292S 1) c1292tr.values = true := by
  decide +kernel
theorem c1292t_closed : every (GhostNGram.checkLocal c1292M c1292S 1) c1292t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c1292tl c1292tr (by decide +kernel) c1292tl_closed c1292tr_closed
noncomputable def c1292 : VerifiedNonhalting4 := ⟨c1292M,
  GhostNGram.check_neverHalts c1292M c1292S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1292t_closed)⟩
noncomputable def c1293M : Machine 4 := unpackMachine4 14884709217
noncomputable def c1293tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33343cd30c4f3103c7cf03fc3f3000c3c3033c3ff0
noncomputable def c1293tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3f3cfc33e3cf8033f30bfc2f008302fc08c3e
noncomputable def c1293t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c1293tl c1293tr
noncomputable def c1293S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1293t⟩
theorem c1293tl_closed : every (GhostNGram.checkLocal c1293M c1293S 1) c1293tl.values = true := by
  decide +kernel
theorem c1293tr_closed : every (GhostNGram.checkLocal c1293M c1293S 1) c1293tr.values = true := by
  decide +kernel
theorem c1293t_closed : every (GhostNGram.checkLocal c1293M c1293S 1) c1293t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c1293tl c1293tr (by decide +kernel) c1293tl_closed c1293tr_closed
noncomputable def c1293 : VerifiedNonhalting4 := ⟨c1293M,
  GhostNGram.check_neverHalts c1293M c1293S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1293t_closed)⟩
noncomputable def c1294M : Machine 4 := unpackMachine4 17444709217
noncomputable def c1294tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33343cd30c4f3103c7cf03fc3f3000c3c3033c3ff0
noncomputable def c1294tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3f3cfc33e3cf8033f30bfc2f008302fc08c3e
noncomputable def c1294t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c1294tl c1294tr
noncomputable def c1294S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1294t⟩
theorem c1294tl_closed : every (GhostNGram.checkLocal c1294M c1294S 1) c1294tl.values = true := by
  decide +kernel
theorem c1294tr_closed : every (GhostNGram.checkLocal c1294M c1294S 1) c1294tr.values = true := by
  decide +kernel
theorem c1294t_closed : every (GhostNGram.checkLocal c1294M c1294S 1) c1294t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c1294tl c1294tr (by decide +kernel) c1294tl_closed c1294tr_closed
noncomputable def c1294 : VerifiedNonhalting4 := ⟨c1294M,
  GhostNGram.check_neverHalts c1294M c1294S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1294t_closed)⟩
noncomputable def c1295M : Machine 4 := unpackMachine4 18724709217
noncomputable def c1295tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xffc0f3f0fcfc3f0f0000c0f0300c3c033f0
noncomputable def c1295tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfcf3403cd3cf3430cdfffc03f31003c7f0cd
noncomputable def c1295tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65520) c1295tll c1295tlr
noncomputable def c1295tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfcfcf3f33ffccff3e03cf83f3e030cc033e3ff08303e03c083fcd3ff37ffcd3cf08f33e
noncomputable def c1295t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4045) c1295tl c1295tr
noncomputable def c1295S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x3f3c3f00), (unpackWindows 3 3 2 0xf0c0), c1295t⟩
theorem c1295tll_closed : every (GhostNGram.checkLocal c1295M c1295S 2) c1295tll.values = true := by
  decide +kernel
theorem c1295tlr_closed : every (GhostNGram.checkLocal c1295M c1295S 2) c1295tlr.values = true := by
  decide +kernel
theorem c1295tl_closed : every (GhostNGram.checkLocal c1295M c1295S 2) c1295tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65520) c1295tll c1295tlr (by decide +kernel) c1295tll_closed c1295tlr_closed
theorem c1295tr_closed : every (GhostNGram.checkLocal c1295M c1295S 2) c1295tr.values = true := by
  decide +kernel
theorem c1295t_closed : every (GhostNGram.checkLocal c1295M c1295S 2) c1295t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4045) c1295tl c1295tr (by decide +kernel) c1295tl_closed c1295tr_closed
noncomputable def c1295 : VerifiedNonhalting4 := ⟨c1295M,
  GhostNGram.check_neverHalts c1295M c1295S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1295t_closed)⟩
noncomputable def c1296M : Machine 4 := unpackMachine4 22564709217
noncomputable def c1296tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x334ccd30c4f3103c7cf03fc3f3000c3c3033c3ff0
noncomputable def c1296tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30fcf3f0cf8f3e00cfcc2ff083023f37c02fc08c3e
noncomputable def c1296t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c1296tl c1296tr
noncomputable def c1296S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1296t⟩
theorem c1296tl_closed : every (GhostNGram.checkLocal c1296M c1296S 1) c1296tl.values = true := by
  decide +kernel
theorem c1296tr_closed : every (GhostNGram.checkLocal c1296M c1296S 1) c1296tr.values = true := by
  decide +kernel
theorem c1296t_closed : every (GhostNGram.checkLocal c1296M c1296S 1) c1296t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c1296tl c1296tr (by decide +kernel) c1296tl_closed c1296tr_closed
noncomputable def c1296 : VerifiedNonhalting4 := ⟨c1296M,
  GhostNGram.check_neverHalts c1296M c1296S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1296t_closed)⟩
noncomputable def c1297M : Machine 4 := unpackMachine4 25124709217
noncomputable def c1297tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cd3f340f130c4f313337cf03fc3f3000c3c3033c3ff0
noncomputable def c1297tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cfc0ff00cc3f330fcc3e0cfbcc20c0bf02ff08f3e
noncomputable def c1297t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c1297tl c1297tr
noncomputable def c1297S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1297t⟩
theorem c1297tl_closed : every (GhostNGram.checkLocal c1297M c1297S 1) c1297tl.values = true := by
  decide +kernel
theorem c1297tr_closed : every (GhostNGram.checkLocal c1297M c1297S 1) c1297tr.values = true := by
  decide +kernel
theorem c1297t_closed : every (GhostNGram.checkLocal c1297M c1297S 1) c1297t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c1297tl c1297tr (by decide +kernel) c1297tl_closed c1297tr_closed
noncomputable def c1297 : VerifiedNonhalting4 := ⟨c1297M,
  GhostNGram.check_neverHalts c1297M c1297S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1297t_closed)⟩
noncomputable def c1298M : Machine 4 := unpackMachine4 2148709217
noncomputable def c1298tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3334ff0ffc00f1fcc0cf000c3c300cc3cf0
noncomputable def c1298tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf0cf8f3e00ccf023f34c020c08c3e
noncomputable def c1298t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c1298tl c1298tr
noncomputable def c1298S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1298t⟩
theorem c1298tl_closed : every (GhostNGram.checkLocal c1298M c1298S 1) c1298tl.values = true := by
  decide +kernel
theorem c1298tr_closed : every (GhostNGram.checkLocal c1298M c1298S 1) c1298tr.values = true := by
  decide +kernel
theorem c1298t_closed : every (GhostNGram.checkLocal c1298M c1298S 1) c1298t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c1298tl c1298tr (by decide +kernel) c1298tl_closed c1298tr_closed
noncomputable def c1298 : VerifiedNonhalting4 := ⟨c1298M,
  GhostNGram.check_neverHalts c1298M c1298S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1298t_closed)⟩
noncomputable def c1299M : Machine 4 := unpackMachine4 8548709217
noncomputable def c1299tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccd3fc3ff003c4cf000c3c30fcc3cf0
noncomputable def c1299tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf0cf8f3e00ccf023f34c020c08c3e
noncomputable def c1299t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c1299tl c1299tr
noncomputable def c1299S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1299t⟩
theorem c1299tl_closed : every (GhostNGram.checkLocal c1299M c1299S 1) c1299tl.values = true := by
  decide +kernel
theorem c1299tr_closed : every (GhostNGram.checkLocal c1299M c1299S 1) c1299tr.values = true := by
  decide +kernel
theorem c1299t_closed : every (GhostNGram.checkLocal c1299M c1299S 1) c1299t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c1299tl c1299tr (by decide +kernel) c1299tl_closed c1299tr_closed
noncomputable def c1299 : VerifiedNonhalting4 := ⟨c1299M,
  GhostNGram.check_neverHalts c1299M c1299S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1299t_closed)⟩
noncomputable def c1300M : Machine 4 := unpackMachine4 22628709217
noncomputable def c1300tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccd3fc3ff003c4cf000c3c30fcc3cf0
noncomputable def c1300tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f0cf8f3e00ccf023f34c020c08c3e
noncomputable def c1300t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c1300tl c1300tr
noncomputable def c1300S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1300t⟩
theorem c1300tl_closed : every (GhostNGram.checkLocal c1300M c1300S 1) c1300tl.values = true := by
  decide +kernel
theorem c1300tr_closed : every (GhostNGram.checkLocal c1300M c1300S 1) c1300tr.values = true := by
  decide +kernel
theorem c1300t_closed : every (GhostNGram.checkLocal c1300M c1300S 1) c1300t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c1300tl c1300tr (by decide +kernel) c1300tl_closed c1300tr_closed
noncomputable def c1300 : VerifiedNonhalting4 := ⟨c1300M,
  GhostNGram.check_neverHalts c1300M c1300S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1300t_closed)⟩
noncomputable def c1301M : Machine 4 := unpackMachine4 23908709217
noncomputable def c1301tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f34c0203c4ccd0f37cf03fc3f3000c3c3033c3ff0
noncomputable def c1301tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f0cfcf3e00cc3333f08c3e3c080c2330833e
noncomputable def c1301t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 770) c1301tl c1301tr
noncomputable def c1301S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1301t⟩
theorem c1301tl_closed : every (GhostNGram.checkLocal c1301M c1301S 1) c1301tl.values = true := by
  decide +kernel
theorem c1301tr_closed : every (GhostNGram.checkLocal c1301M c1301S 1) c1301tr.values = true := by
  decide +kernel
theorem c1301t_closed : every (GhostNGram.checkLocal c1301M c1301S 1) c1301t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 770) c1301tl c1301tr (by decide +kernel) c1301tl_closed c1301tr_closed
noncomputable def c1301 : VerifiedNonhalting4 := ⟨c1301M,
  GhostNGram.check_neverHalts c1301M c1301S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1301t_closed)⟩
noncomputable def c1302M : Machine 4 := unpackMachine4 25188709217
noncomputable def c1302tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf37ff003c4ccd33c3cf000c3c30fcc0ff0
noncomputable def c1302tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3cf803303ccc3e30083023c0833e
noncomputable def c1302t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c1302tl c1302tr
noncomputable def c1302S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1302t⟩
theorem c1302tl_closed : every (GhostNGram.checkLocal c1302M c1302S 1) c1302tl.values = true := by
  decide +kernel
theorem c1302tr_closed : every (GhostNGram.checkLocal c1302M c1302S 1) c1302tr.values = true := by
  decide +kernel
theorem c1302t_closed : every (GhostNGram.checkLocal c1302M c1302S 1) c1302t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c1302tl c1302tr (by decide +kernel) c1302tl_closed c1302tr_closed
noncomputable def c1302 : VerifiedNonhalting4 := ⟨c1302M,
  GhostNGram.check_neverHalts c1302M c1302S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1302t_closed)⟩
noncomputable def c1303M : Machine 4 := unpackMachine4 3492709217
noncomputable def c1303tl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 13 0x1249b000006028126c00001809d81200001b5900014000378d4000000355e4525d80000a6e25d64e00000a0d4924800006c6400110000d5780000000000c00014d000003000000000031406049200001b19
noncomputable def c1303tr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 13 0x97600005926f0097400d565ee04920001926f0097402a2819d24920001926f76048000649bc000055e1890300024355e746dd81b0000162a000140000343800000037911625d64000a88e897590000ce57
noncomputable def c1303t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 223839746) c1303tl c1303tr
noncomputable def c1303S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 6 0x355e00354000a0000c0000), (unpackWindows 9 3 6 0x97600097497597604a0492492480009000140000), c1303t⟩
theorem c1303tl_closed : every (GhostNGram.checkLocal c1303M c1303S 2) c1303tl.values = true := by
  decide +kernel
theorem c1303tr_closed : every (GhostNGram.checkLocal c1303M c1303S 2) c1303tr.values = true := by
  decide +kernel
theorem c1303t_closed : every (GhostNGram.checkLocal c1303M c1303S 2) c1303t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 223839746) c1303tl c1303tr (by decide +kernel) c1303tl_closed c1303tr_closed
noncomputable def c1303 : VerifiedNonhalting4 := ⟨c1303M,
  GhostNGram.check_neverHalts c1303M c1303S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1303t_closed)⟩
noncomputable def c1304M : Machine 4 := unpackMachine4 4772709217
noncomputable def c1304tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x30c0830cd00f37c0020c3c000f1000c330303c0c3c0cd
noncomputable def c1304tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf033f00f8303e00cf8cf023cc0bf30203c0bcf02
noncomputable def c1304tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246530) c1304tll c1304tlr
noncomputable def c1304trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xff333cccff3330fccffc33030cc3c333f0cc3333
noncomputable def c1304trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f0cf0f03cfc0fff03ff3f33c3cff0f33cfcff00f
noncomputable def c1304tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261939) c1304trl c1304trr
noncomputable def c1304t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258099) c1304tl c1304tr
noncomputable def c1304S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xf0fc300), (unpackWindows 5 3 2 0x3f3c3f00), c1304t⟩
theorem c1304tll_closed : every (GhostNGram.checkLocal c1304M c1304S 2) c1304tll.values = true := by
  decide +kernel
theorem c1304tlr_closed : every (GhostNGram.checkLocal c1304M c1304S 2) c1304tlr.values = true := by
  decide +kernel
theorem c1304tl_closed : every (GhostNGram.checkLocal c1304M c1304S 2) c1304tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246530) c1304tll c1304tlr (by decide +kernel) c1304tll_closed c1304tlr_closed
theorem c1304trl_closed : every (GhostNGram.checkLocal c1304M c1304S 2) c1304trl.values = true := by
  decide +kernel
theorem c1304trr_closed : every (GhostNGram.checkLocal c1304M c1304S 2) c1304trr.values = true := by
  decide +kernel
theorem c1304tr_closed : every (GhostNGram.checkLocal c1304M c1304S 2) c1304tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261939) c1304trl c1304trr (by decide +kernel) c1304trl_closed c1304trr_closed
theorem c1304t_closed : every (GhostNGram.checkLocal c1304M c1304S 2) c1304t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258099) c1304tl c1304tr (by decide +kernel) c1304tl_closed c1304tr_closed
noncomputable def c1304 : VerifiedNonhalting4 := ⟨c1304M,
  GhostNGram.check_neverHalts c1304M c1304S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1304t_closed)⟩
noncomputable def c1305M : Machine 4 := unpackMachine4 16292709217
noncomputable def c1305tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3ff03ffc033f03cfc3f3f00c3c0f0f0000c0f030fc0c3f0f0
noncomputable def c1305tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3f3433cd3cf37f3cd3c337f0cd003c7f00d0c33403cd
noncomputable def c1305tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 262128) c1305tll c1305tlr
noncomputable def c1305trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfccf8033e0ccf8f33e0c0f8f03e3ff37ffcd03c0bf03e
noncomputable def c1305trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xffffcfff3fc3fff3ff030cc3f330fcf8ff3effcf8f3f3
noncomputable def c1305tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3902) c1305trl c1305trr
noncomputable def c1305t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16333) c1305tl c1305tr
noncomputable def c1305S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x3f3c3f00), (unpackWindows 4 3 2 0xfcf0c0), c1305t⟩
theorem c1305tll_closed : every (GhostNGram.checkLocal c1305M c1305S 2) c1305tll.values = true := by
  decide +kernel
theorem c1305tlr_closed : every (GhostNGram.checkLocal c1305M c1305S 2) c1305tlr.values = true := by
  decide +kernel
theorem c1305tl_closed : every (GhostNGram.checkLocal c1305M c1305S 2) c1305tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 262128) c1305tll c1305tlr (by decide +kernel) c1305tll_closed c1305tlr_closed
theorem c1305trl_closed : every (GhostNGram.checkLocal c1305M c1305S 2) c1305trl.values = true := by
  decide +kernel
theorem c1305trr_closed : every (GhostNGram.checkLocal c1305M c1305S 2) c1305trr.values = true := by
  decide +kernel
theorem c1305tr_closed : every (GhostNGram.checkLocal c1305M c1305S 2) c1305tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3902) c1305trl c1305trr (by decide +kernel) c1305trl_closed c1305trr_closed
theorem c1305t_closed : every (GhostNGram.checkLocal c1305M c1305S 2) c1305t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16333) c1305tl c1305tr (by decide +kernel) c1305tl_closed c1305tr_closed
noncomputable def c1305 : VerifiedNonhalting4 := ⟨c1305M,
  GhostNGram.check_neverHalts c1305M c1305S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1305t_closed)⟩
noncomputable def c1306M : Machine 4 := unpackMachine4 22692709217
noncomputable def c1306tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xff343020f34ccdf334fcdffc3cf03fc3f3000c3c3033c00f1
noncomputable def c1306tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3ffffff0ffcf3ffcff3f3cccc33f0cff3e0cf8f3e00cff33
noncomputable def c1306t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c1306tl c1306tr
noncomputable def c1306S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1306t⟩
theorem c1306tl_closed : every (GhostNGram.checkLocal c1306M c1306S 1) c1306tl.values = true := by
  decide +kernel
theorem c1306tr_closed : every (GhostNGram.checkLocal c1306M c1306S 1) c1306tr.values = true := by
  decide +kernel
theorem c1306t_closed : every (GhostNGram.checkLocal c1306M c1306S 1) c1306t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c1306tl c1306tr (by decide +kernel) c1306tl_closed c1306tr_closed
noncomputable def c1306 : VerifiedNonhalting4 := ⟨c1306M,
  GhostNGram.check_neverHalts c1306M c1306S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1306t_closed)⟩
noncomputable def c1307M : Machine 4 := unpackMachine4 1060709237
noncomputable def c1307tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x16d58e318d001571a1b09000780038d05b5601c6340abc0e3499800000000600055800018000014324600abc4634998
noncomputable def c1307tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x648ca0405bc6318d00000000ca04007c6318d02ade38c634005b8e318d05b5718c6340ab7c6318d0
noncomputable def c1307tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2028148944) c1307tll c1307tlr
noncomputable def c1307trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x4634302000b18c6974055c6936e1000038d0c080004631a3d2ada38c68b4ab6c631a2d000001c68f4055c631a3d
noncomputable def c1307trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x11a1920cab68e345ce2adb18d1738002c634bae000b43256380000074796000118d1e58055c6347b6
noncomputable def c1307tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 671090062) c1307trl c1307trr
noncomputable def c1307t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 671103533) c1307tl c1307tr
noncomputable def c1307S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x46341c6918c47188071a1931a180018000), (unpackWindows 4 3 5 0x2ada02ac0028000), c1307t⟩
theorem c1307tll_closed : every (GhostNGram.checkLocal c1307M c1307S 2) c1307tll.values = true := by
  decide +kernel
theorem c1307tlr_closed : every (GhostNGram.checkLocal c1307M c1307S 2) c1307tlr.values = true := by
  decide +kernel
theorem c1307tl_closed : every (GhostNGram.checkLocal c1307M c1307S 2) c1307tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2028148944) c1307tll c1307tlr (by decide +kernel) c1307tll_closed c1307tlr_closed
theorem c1307trl_closed : every (GhostNGram.checkLocal c1307M c1307S 2) c1307trl.values = true := by
  decide +kernel
theorem c1307trr_closed : every (GhostNGram.checkLocal c1307M c1307S 2) c1307trr.values = true := by
  decide +kernel
theorem c1307tr_closed : every (GhostNGram.checkLocal c1307M c1307S 2) c1307tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 671090062) c1307trl c1307trr (by decide +kernel) c1307trl_closed c1307trr_closed
theorem c1307t_closed : every (GhostNGram.checkLocal c1307M c1307S 2) c1307t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 671103533) c1307tl c1307tr (by decide +kernel) c1307tl_closed c1307tr_closed
noncomputable def c1307 : VerifiedNonhalting4 := ⟨c1307M,
  GhostNGram.check_neverHalts c1307M c1307S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1307t_closed)⟩
noncomputable def c1308M : Machine 4 := unpackMachine4 1060709297
noncomputable def c1308tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfcf00c3c0f0f00f3c0ff30000c0f0303f0c000f0
noncomputable def c1308tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc33400f100fc4fc0c0ffc0fff03c030ff0c
noncomputable def c1308tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13296) c1308tll c1308tlr
noncomputable def c1308trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcf8303e0f0f83fcd00f3433cd03f340f02
noncomputable def c1308trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf3fcfcf33f0fcc0c330c3f83cfef00cfcc33
noncomputable def c1308tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3902) c1308trl c1308trr
noncomputable def c1308t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15565) c1308tl c1308tr
noncomputable def c1308S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 3 3 2 0xf0c0), c1308t⟩
theorem c1308tll_closed : every (GhostNGram.checkLocal c1308M c1308S 2) c1308tll.values = true := by
  decide +kernel
theorem c1308tlr_closed : every (GhostNGram.checkLocal c1308M c1308S 2) c1308tlr.values = true := by
  decide +kernel
theorem c1308tl_closed : every (GhostNGram.checkLocal c1308M c1308S 2) c1308tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13296) c1308tll c1308tlr (by decide +kernel) c1308tll_closed c1308tlr_closed
theorem c1308trl_closed : every (GhostNGram.checkLocal c1308M c1308S 2) c1308trl.values = true := by
  decide +kernel
theorem c1308trr_closed : every (GhostNGram.checkLocal c1308M c1308S 2) c1308trr.values = true := by
  decide +kernel
theorem c1308tr_closed : every (GhostNGram.checkLocal c1308M c1308S 2) c1308tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3902) c1308trl c1308trr (by decide +kernel) c1308trl_closed c1308trr_closed
theorem c1308t_closed : every (GhostNGram.checkLocal c1308M c1308S 2) c1308t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15565) c1308tl c1308tr (by decide +kernel) c1308tl_closed c1308tr_closed
noncomputable def c1308 : VerifiedNonhalting4 := ⟨c1308M,
  GhostNGram.check_neverHalts c1308M c1308S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1308t_closed)⟩
noncomputable def c1309M : Machine 4 := unpackMachine4 1060709337
noncomputable def c1309tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf0cfc30c0cffc000cf030cf0f3c3f3000c3c3003c0ff0
noncomputable def c1309tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffe00ccf3e30f833e33f83cd3f343f1ff300f13334302
noncomputable def c1309t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15564) c1309tl c1309tr
noncomputable def c1309S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1309t⟩
theorem c1309tl_closed : every (GhostNGram.checkLocal c1309M c1309S 1) c1309tl.values = true := by
  decide +kernel
theorem c1309tr_closed : every (GhostNGram.checkLocal c1309M c1309S 1) c1309tr.values = true := by
  decide +kernel
theorem c1309t_closed : every (GhostNGram.checkLocal c1309M c1309S 1) c1309t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15564) c1309tl c1309tr (by decide +kernel) c1309tl_closed c1309tr_closed
noncomputable def c1309 : VerifiedNonhalting4 := ⟨c1309M,
  GhostNGram.check_neverHalts c1309M c1309S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1309t_closed)⟩
noncomputable def c1310M : Machine 4 := unpackMachine4 1060709357
noncomputable def c1310tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf1f333fccf030ff0ffc3f0c33c3f3003c3c3000c0c303cc3cf0
noncomputable def c1310tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ff80333cf8c3e0cf8cfe0c083cd3f340cd3034f0d333403e
noncomputable def c1310t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c1310tl c1310tr
noncomputable def c1310S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1310t⟩
theorem c1310tl_closed : every (GhostNGram.checkLocal c1310M c1310S 1) c1310tl.values = true := by
  decide +kernel
theorem c1310tr_closed : every (GhostNGram.checkLocal c1310M c1310S 1) c1310tr.values = true := by
  decide +kernel
theorem c1310t_closed : every (GhostNGram.checkLocal c1310M c1310S 1) c1310t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c1310tl c1310tr (by decide +kernel) c1310tl_closed c1310tr_closed
noncomputable def c1310 : VerifiedNonhalting4 := ⟨c1310M,
  GhostNGram.check_neverHalts c1310M c1310S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1310t_closed)⟩
noncomputable def c1311M : Machine 4 := unpackMachine4 1060709377
noncomputable def c1311tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf333fccffc3c0cfc30cf0f3c3f3000c3c3003c0ff0
noncomputable def c1311tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffe00cc33e3cf8cfe3f343020fc4ccd0f34c3e
noncomputable def c1311t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c1311tl c1311tr
noncomputable def c1311S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1311t⟩
theorem c1311tl_closed : every (GhostNGram.checkLocal c1311M c1311S 1) c1311tl.values = true := by
  decide +kernel
theorem c1311tr_closed : every (GhostNGram.checkLocal c1311M c1311S 1) c1311tr.values = true := by
  decide +kernel
theorem c1311t_closed : every (GhostNGram.checkLocal c1311M c1311S 1) c1311t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c1311tl c1311tr (by decide +kernel) c1311tl_closed c1311tr_closed
noncomputable def c1311 : VerifiedNonhalting4 := ⟨c1311M,
  GhostNGram.check_neverHalts c1311M c1311S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1311t_closed)⟩
noncomputable def c1312M : Machine 4 := unpackMachine4 1060709437
noncomputable def c1312tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ffc03c7f3cffc3c3cf3f0cf0f3c3f3000c3c3003c0ff0
noncomputable def c1312tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffe00cff3e0cf8f3e33fbfcd0c083cd3337ccd3f34c3e
noncomputable def c1312t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c1312tl c1312tr
noncomputable def c1312S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1312t⟩
theorem c1312tl_closed : every (GhostNGram.checkLocal c1312M c1312S 1) c1312tl.values = true := by
  decide +kernel
theorem c1312tr_closed : every (GhostNGram.checkLocal c1312M c1312S 1) c1312tr.values = true := by
  decide +kernel
theorem c1312t_closed : every (GhostNGram.checkLocal c1312M c1312S 1) c1312t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c1312tl c1312tr (by decide +kernel) c1312tl_closed c1312tr_closed
noncomputable def c1312 : VerifiedNonhalting4 := ⟨c1312M,
  GhostNGram.check_neverHalts c1312M c1312S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1312t_closed)⟩
noncomputable def c1313M : Machine 4 := unpackMachine4 1060709537
noncomputable def c1313tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3f03fcfcf3ff0f0f0cfc0fc0cf0f3c3f3000c3c3003c0ff0
noncomputable def c1313tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffe00ccf3e30f833e33f83cd3f343f1fff00f13334302
noncomputable def c1313t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4092) c1313tl c1313tr
noncomputable def c1313S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1313t⟩
theorem c1313tl_closed : every (GhostNGram.checkLocal c1313M c1313S 1) c1313tl.values = true := by
  decide +kernel
theorem c1313tr_closed : every (GhostNGram.checkLocal c1313M c1313S 1) c1313tr.values = true := by
  decide +kernel
theorem c1313t_closed : every (GhostNGram.checkLocal c1313M c1313S 1) c1313t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4092) c1313tl c1313tr (by decide +kernel) c1313tl_closed c1313tr_closed
noncomputable def c1313 : VerifiedNonhalting4 := ⟨c1313M,
  GhostNGram.check_neverHalts c1313M c1313S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1313t_closed)⟩
noncomputable def c1314M : Machine 4 := unpackMachine4 1060709557
noncomputable def c1314tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3f3ffcffc3c3cfcf0cf0f3c3f3000c3c3003c0ff0
noncomputable def c1314tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffe00cc33e3cf8cfe3f343020fc4ccd0f34c3e
noncomputable def c1314t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c1314tl c1314tr
noncomputable def c1314S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1314t⟩
theorem c1314tl_closed : every (GhostNGram.checkLocal c1314M c1314S 1) c1314tl.values = true := by
  decide +kernel
theorem c1314tr_closed : every (GhostNGram.checkLocal c1314M c1314S 1) c1314tr.values = true := by
  decide +kernel
theorem c1314t_closed : every (GhostNGram.checkLocal c1314M c1314S 1) c1314t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c1314tl c1314tr (by decide +kernel) c1314tl_closed c1314tr_closed
noncomputable def c1314 : VerifiedNonhalting4 := ⟨c1314M,
  GhostNGram.check_neverHalts c1314M c1314S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1314t_closed)⟩
noncomputable def c1315M : Machine 4 := unpackMachine4 1060709577
noncomputable def c1315tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3f3ffcffc3c3cfcf0cf0f3c3f3000c3c3003c0ff0
noncomputable def c1315tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffe00cc33e3cf8cfe3f343020fc4ccd0f34c3e
noncomputable def c1315t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c1315tl c1315tr
noncomputable def c1315S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1315t⟩
theorem c1315tl_closed : every (GhostNGram.checkLocal c1315M c1315S 1) c1315tl.values = true := by
  decide +kernel
theorem c1315tr_closed : every (GhostNGram.checkLocal c1315M c1315S 1) c1315tr.values = true := by
  decide +kernel
theorem c1315t_closed : every (GhostNGram.checkLocal c1315M c1315S 1) c1315t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c1315tl c1315tr (by decide +kernel) c1315tl_closed c1315tr_closed
noncomputable def c1315 : VerifiedNonhalting4 := ⟨c1315M,
  GhostNGram.check_neverHalts c1315M c1315S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1315t_closed)⟩
noncomputable def c1316M : Machine 4 := unpackMachine4 1124709217
noncomputable def c1316t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcc33e3cf83020f34fcd30f80f13fc3ff033c0030f0c3f30f3c0ccd
noncomputable def c1316S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1316t⟩
theorem c1316t_closed : every (GhostNGram.checkLocal c1316M c1316S 1) c1316t.values = true := by
  decide +kernel
noncomputable def c1316 : VerifiedNonhalting4 := ⟨c1316M,
  GhostNGram.check_neverHalts c1316M c1316S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1316t_closed)⟩
noncomputable def c1317M : Machine 4 := unpackMachine4 1188709217
noncomputable def c1317tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccd3fc3ff003c4cf000c3c30fcc3cf0
noncomputable def c1317tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcccf3e00ccc3e3f34302030833e
noncomputable def c1317t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c1317tl c1317tr
noncomputable def c1317S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1317t⟩
theorem c1317tl_closed : every (GhostNGram.checkLocal c1317M c1317S 1) c1317tl.values = true := by
  decide +kernel
theorem c1317tr_closed : every (GhostNGram.checkLocal c1317M c1317S 1) c1317tr.values = true := by
  decide +kernel
theorem c1317t_closed : every (GhostNGram.checkLocal c1317M c1317S 1) c1317t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c1317tl c1317tr (by decide +kernel) c1317tl_closed c1317tr_closed
noncomputable def c1317 : VerifiedNonhalting4 := ⟨c1317M,
  GhostNGram.check_neverHalts c1317M c1317S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1317t_closed)⟩
noncomputable def c1318M : Machine 4 := unpackMachine4 1252709217
noncomputable def c1318tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccd3fc3ff003c4cf000c3c30fcc3cf0
noncomputable def c1318tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcc03303cc33e3f3430230f8f3e
noncomputable def c1318t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c1318tl c1318tr
noncomputable def c1318S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1318t⟩
theorem c1318tl_closed : every (GhostNGram.checkLocal c1318M c1318S 1) c1318tl.values = true := by
  decide +kernel
theorem c1318tr_closed : every (GhostNGram.checkLocal c1318M c1318S 1) c1318tr.values = true := by
  decide +kernel
theorem c1318t_closed : every (GhostNGram.checkLocal c1318M c1318S 1) c1318t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c1318tl c1318tr (by decide +kernel) c1318tl_closed c1318tr_closed
noncomputable def c1318 : VerifiedNonhalting4 := ⟨c1318M,
  GhostNGram.check_neverHalts c1318M c1318S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1318t_closed)⟩
noncomputable def c1319M : Machine 4 := unpackMachine4 101189297
noncomputable def c1319tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc33730cdf03c433f1fcfc730f0fc030f030000c300300c3c000f1
noncomputable def c1319tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f0fef000c033ef0cf8f0feffcc8303ef0f340f323fccb303e
noncomputable def c1319t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 973) c1319tl c1319tr
noncomputable def c1319S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0xfcfcc3f00), c1319t⟩
theorem c1319tl_closed : every (GhostNGram.checkLocal c1319M c1319S 2) c1319tl.values = true := by
  decide +kernel
theorem c1319tr_closed : every (GhostNGram.checkLocal c1319M c1319S 2) c1319tr.values = true := by
  decide +kernel
theorem c1319t_closed : every (GhostNGram.checkLocal c1319M c1319S 2) c1319t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 973) c1319tl c1319tr (by decide +kernel) c1319tl_closed c1319tr_closed
noncomputable def c1319 : VerifiedNonhalting4 := ⟨c1319M,
  GhostNGram.check_neverHalts c1319M c1319S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1319t_closed)⟩
noncomputable def c1320M : Machine 4 := unpackMachine4 165189297
noncomputable def c1320tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xf3430cdcc33733f1c03c433f1fcfc7f031c00c4f031cc3c000303c0c030f0fc03000f1
noncomputable def c1320tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3c0033c3fbf0fec0cf8303e00cfbc33e3fccb0f32f3ccbf032f0f34303203ccbff32
noncomputable def c1320t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197581) c1320tl c1320tr
noncomputable def c1320S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0x3f3f30fcc00), c1320t⟩
theorem c1320tl_closed : every (GhostNGram.checkLocal c1320M c1320S 2) c1320tl.values = true := by
  decide +kernel
theorem c1320tr_closed : every (GhostNGram.checkLocal c1320M c1320S 2) c1320tr.values = true := by
  decide +kernel
theorem c1320t_closed : every (GhostNGram.checkLocal c1320M c1320S 2) c1320t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197581) c1320tl c1320tr (by decide +kernel) c1320tl_closed c1320tr_closed
noncomputable def c1320 : VerifiedNonhalting4 := ⟨c1320M,
  GhostNGram.check_neverHalts c1320M c1320S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1320t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part175

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part175
noncomputable def c1321M : Machine 4 := unpackMachine4 229189297
noncomputable def c1321tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xc0f3730cd00f37f3f10cfc733f10c33400f10c0c7f031cc3c000303c0c030f0fc03300f1
noncomputable def c1321tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3c0033c3fbf0fec0cf8303e00cfbc33e3fccb0f32f3ccbf032c00c8f03203ccbff32
noncomputable def c1321t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246733) c1321tl c1321tr
noncomputable def c1321S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0x3f3f30fcc00), c1321t⟩
theorem c1321tl_closed : every (GhostNGram.checkLocal c1321M c1321S 2) c1321tl.values = true := by
  decide +kernel
theorem c1321tr_closed : every (GhostNGram.checkLocal c1321M c1321S 2) c1321tr.values = true := by
  decide +kernel
theorem c1321t_closed : every (GhostNGram.checkLocal c1321M c1321S 2) c1321t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246733) c1321tl c1321tr (by decide +kernel) c1321tl_closed c1321tr_closed
noncomputable def c1321 : VerifiedNonhalting4 := ⟨c1321M,
  GhostNGram.check_neverHalts c1321M c1321S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1321t_closed)⟩
noncomputable def c1322M : Machine 4 := unpackMachine4 293189297
noncomputable def c1322tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf3703cd0c33733f1fcfc730cdc03c7f00c003c430f0000c0f030cc3c033f1
noncomputable def c1322tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc000fc003fc3fbc33e3c3f8000300cfbff320c0fbcf3203ccb0f323fccb033e
noncomputable def c1322t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246733) c1322tl c1322tr
noncomputable def c1322S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0x3f3f30fcc00), c1322t⟩
theorem c1322tl_closed : every (GhostNGram.checkLocal c1322M c1322S 2) c1322tl.values = true := by
  decide +kernel
theorem c1322tr_closed : every (GhostNGram.checkLocal c1322M c1322S 2) c1322tr.values = true := by
  decide +kernel
theorem c1322t_closed : every (GhostNGram.checkLocal c1322M c1322S 2) c1322t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246733) c1322tl c1322tr (by decide +kernel) c1322tl_closed c1322tr_closed
noncomputable def c1322 : VerifiedNonhalting4 := ⟨c1322M,
  GhostNGram.check_neverHalts c1322M c1322S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1322t_closed)⟩
noncomputable def c1323M : Machine 4 := unpackMachine4 485189297
noncomputable def c1323t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xf000c033e3c3f80f3200f37f0320c0f833f1fc0c400f1fc03000303c0c030f03c0c430cd
noncomputable def c1323S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c1323t⟩
theorem c1323t_closed : every (GhostNGram.checkLocal c1323M c1323S 2) c1323t.values = true := by
  decide +kernel
noncomputable def c1323 : VerifiedNonhalting4 := ⟨c1323M,
  GhostNGram.check_neverHalts c1323M c1323S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1323t_closed)⟩
noncomputable def c1324M : Machine 4 := unpackMachine4 549189297
noncomputable def c1324t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xf000c033e3c3f80f323c0cbf0320c0f830cd003c433f1fc03000303c0c030f0fc0c403cd
noncomputable def c1324S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c1324t⟩
theorem c1324t_closed : every (GhostNGram.checkLocal c1324M c1324S 2) c1324t.values = true := by
  decide +kernel
noncomputable def c1324 : VerifiedNonhalting4 := ⟨c1324M,
  GhostNGram.check_neverHalts c1324M c1324S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1324t_closed)⟩
noncomputable def c1325M : Machine 4 := unpackMachine4 805189297
noncomputable def c1325tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc33730cd003c433f1fcfc7f00ccc0c430f0000c0f030cc3c3f031
noncomputable def c1325tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfc3fbc03300cfbc33e3c3f8ff32ffccbf032f0f34f03203cc8303e
noncomputable def c1325t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 973) c1325tl c1325tr
noncomputable def c1325S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0xfcfcc3f00), c1325t⟩
theorem c1325tl_closed : every (GhostNGram.checkLocal c1325M c1325S 2) c1325tl.values = true := by
  decide +kernel
theorem c1325tr_closed : every (GhostNGram.checkLocal c1325M c1325S 2) c1325tr.values = true := by
  decide +kernel
theorem c1325t_closed : every (GhostNGram.checkLocal c1325M c1325S 2) c1325t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 973) c1325tl c1325tr (by decide +kernel) c1325tl_closed c1325tr_closed
noncomputable def c1325 : VerifiedNonhalting4 := ⟨c1325M,
  GhostNGram.check_neverHalts c1325M c1325S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1325t_closed)⟩
noncomputable def c1326M : Machine 4 := unpackMachine4 869189297
noncomputable def c1326tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc33730cd003c433f1fcfc7f00c3c0c430f0000c0f030cc3c3f031
noncomputable def c1326tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfc3fbc03300cfbc33e3c3f8ff32ffccbf032f0f37303203cc8303e
noncomputable def c1326t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 973) c1326tl c1326tr
noncomputable def c1326S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0xfcfcc3f00), c1326t⟩
theorem c1326tl_closed : every (GhostNGram.checkLocal c1326M c1326S 2) c1326tl.values = true := by
  decide +kernel
theorem c1326tr_closed : every (GhostNGram.checkLocal c1326M c1326S 2) c1326tr.values = true := by
  decide +kernel
theorem c1326t_closed : every (GhostNGram.checkLocal c1326M c1326S 2) c1326t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 973) c1326tl c1326tr (by decide +kernel) c1326tl_closed c1326tr_closed
noncomputable def c1326 : VerifiedNonhalting4 := ⟨c1326M,
  GhostNGram.check_neverHalts c1326M c1326S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1326t_closed)⟩
noncomputable def c1327M : Machine 4 := unpackMachine4 933189297
noncomputable def c1327tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf37c3cdfcfc430cdcc337f00c003c430f0000c0f030cc3c033f1
noncomputable def c1327tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf033fc0cff0fef00cf303300cfbc33e3fccbff320c0f8f0fe
noncomputable def c1327t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3890) c1327tl c1327tr
noncomputable def c1327S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0xfcfcc3f00), c1327t⟩
theorem c1327tl_closed : every (GhostNGram.checkLocal c1327M c1327S 2) c1327tl.values = true := by
  decide +kernel
theorem c1327tr_closed : every (GhostNGram.checkLocal c1327M c1327S 2) c1327tr.values = true := by
  decide +kernel
theorem c1327t_closed : every (GhostNGram.checkLocal c1327M c1327S 2) c1327t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3890) c1327tl c1327tr (by decide +kernel) c1327tl_closed c1327tr_closed
noncomputable def c1327 : VerifiedNonhalting4 := ⟨c1327M,
  GhostNGram.check_neverHalts c1327M c1327S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1327t_closed)⟩
noncomputable def c1328M : Machine 4 := unpackMachine4 7717189397
noncomputable def c1328t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xf00f3c3f8000f0c0f803cd03cc8033e0cfc7f00c003c430f0000c0f0300c03030cd
noncomputable def c1328S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0xf0c0), c1328t⟩
theorem c1328t_closed : every (GhostNGram.checkLocal c1328M c1328S 2) c1328t.values = true := by
  decide +kernel
noncomputable def c1328 : VerifiedNonhalting4 := ⟨c1328M,
  GhostNGram.check_neverHalts c1328M c1328S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1328t_closed)⟩
noncomputable def c1329M : Machine 4 := unpackMachine4 165189497
noncomputable def c1329tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x30cdcc33433f1fc0c400f1fcfc7f03cf00c430f0000c0f030cc3c0f031
noncomputable def c1329tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfc3fbf00300cfbc33e3c3f8ff32ffccbf032f0f37303203cc8303e
noncomputable def c1329t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 973) c1329tl c1329tr
noncomputable def c1329S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0xfcfcc3f00), c1329t⟩
theorem c1329tl_closed : every (GhostNGram.checkLocal c1329M c1329S 2) c1329tl.values = true := by
  decide +kernel
theorem c1329tr_closed : every (GhostNGram.checkLocal c1329M c1329S 2) c1329tr.values = true := by
  decide +kernel
theorem c1329t_closed : every (GhostNGram.checkLocal c1329M c1329S 2) c1329t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 973) c1329tl c1329tr (by decide +kernel) c1329tl_closed c1329tr_closed
noncomputable def c1329 : VerifiedNonhalting4 := ⟨c1329M,
  GhostNGram.check_neverHalts c1329M c1329S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1329t_closed)⟩
noncomputable def c1330M : Machine 4 := unpackMachine4 229189497
noncomputable def c1330tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x330cd00f37f3f1003c433f10c337f03ccc0c430f0000c0f030cc3c3f031
noncomputable def c1330tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfc3fbf00300cfbc33e3c3f8ff32ffccbf032f00c8f03203cc8303e
noncomputable def c1330t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246733) c1330tl c1330tr
noncomputable def c1330S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0xfcfcc3f00), c1330t⟩
theorem c1330tl_closed : every (GhostNGram.checkLocal c1330M c1330S 2) c1330tl.values = true := by
  decide +kernel
theorem c1330tr_closed : every (GhostNGram.checkLocal c1330M c1330S 2) c1330tr.values = true := by
  decide +kernel
theorem c1330t_closed : every (GhostNGram.checkLocal c1330M c1330S 2) c1330t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246733) c1330tl c1330tr (by decide +kernel) c1330tl_closed c1330tr_closed
noncomputable def c1330 : VerifiedNonhalting4 := ⟨c1330M,
  GhostNGram.check_neverHalts c1330M c1330S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1330t_closed)⟩
noncomputable def c1331M : Machine 4 := unpackMachine4 293189497
noncomputable def c1331tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3c3cd00f3703cd0c33733f1fcfc730cdc03c7f03c003c430f0000c0f030cc3c033f1
noncomputable def c1331tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf000ff0030000cf0fefc3fb0003c0cf8303e00cf8ff32c3ccbcf32ffccbc33e
noncomputable def c1331t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3890) c1331tl c1331tr
noncomputable def c1331S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0x3f3f30fcc00), c1331t⟩
theorem c1331tl_closed : every (GhostNGram.checkLocal c1331M c1331S 2) c1331tl.values = true := by
  decide +kernel
theorem c1331tr_closed : every (GhostNGram.checkLocal c1331M c1331S 2) c1331tr.values = true := by
  decide +kernel
theorem c1331t_closed : every (GhostNGram.checkLocal c1331M c1331S 2) c1331t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3890) c1331tl c1331tr (by decide +kernel) c1331tl_closed c1331tr_closed
noncomputable def c1331 : VerifiedNonhalting4 := ⟨c1331M,
  GhostNGram.check_neverHalts c1331M c1331S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1331t_closed)⟩
noncomputable def c1332M : Machine 4 := unpackMachine4 421189497
noncomputable def c1332t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3c3fbf0030c0f803cd03cc8033e0cfc7f03c003c430f0000c0f0303c0f030cd
noncomputable def c1332S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c1332t⟩
theorem c1332t_closed : every (GhostNGram.checkLocal c1332M c1332S 2) c1332t.values = true := by
  decide +kernel
noncomputable def c1332 : VerifiedNonhalting4 := ⟨c1332M,
  GhostNGram.check_neverHalts c1332M c1332S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1332t_closed)⟩
noncomputable def c1333M : Machine 4 := unpackMachine4 805189497
noncomputable def c1333t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3f03300cf8f0fe03cc803cdfc0c8303e0cfc7f031003c430f0000c0f030fc0f030cd
noncomputable def c1333S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c1333t⟩
theorem c1333t_closed : every (GhostNGram.checkLocal c1333M c1333S 2) c1333t.values = true := by
  decide +kernel
noncomputable def c1333 : VerifiedNonhalting4 := ⟨c1333M,
  GhostNGram.check_neverHalts c1333M c1333S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1333t_closed)⟩
noncomputable def c1334M : Machine 4 := unpackMachine4 869189497
noncomputable def c1334t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3f03300cf8f0fe03cc803cdfc0c8303e0cfc7f031003c430f0000c0f030fc0f030cd
noncomputable def c1334S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c1334t⟩
theorem c1334t_closed : every (GhostNGram.checkLocal c1334M c1334S 2) c1334t.values = true := by
  decide +kernel
noncomputable def c1334 : VerifiedNonhalting4 := ⟨c1334M,
  GhostNGram.check_neverHalts c1334M c1334S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1334t_closed)⟩
noncomputable def c1335M : Machine 4 := unpackMachine4 933189497
noncomputable def c1335t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf0fefc0cc303e00f340f3200cf800f10cfc430f0000c0f030fc0f030cd
noncomputable def c1335S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c1335t⟩
theorem c1335t_closed : every (GhostNGram.checkLocal c1335M c1335S 2) c1335t.values = true := by
  decide +kernel
noncomputable def c1335 : VerifiedNonhalting4 := ⟨c1335M,
  GhostNGram.check_neverHalts c1335M c1335S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1335t_closed)⟩
noncomputable def c1336M : Machine 4 := unpackMachine4 1189189497
noncomputable def c1336t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xfc3fbf03300cf80f320c0f8f0fe0c33400f10cfc430f0000c0f030fc0f003cd
noncomputable def c1336S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c1336t⟩
theorem c1336t_closed : every (GhostNGram.checkLocal c1336M c1336S 2) c1336t.values = true := by
  decide +kernel
noncomputable def c1336 : VerifiedNonhalting4 := ⟨c1336M,
  GhostNGram.check_neverHalts c1336M c1336S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1336t_closed)⟩
noncomputable def c1337M : Machine 4 := unpackMachine4 7717189597
noncomputable def c1337tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3ff03ffc0fcf00cfc0f3f00c3c0f0f0000c0f03000cc03cf0
noncomputable def c1337tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33c7f3fcffff000f1ffcf3f0fc0ccf3f33c0fcf3fcfc
noncomputable def c1337tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258108) c1337tll c1337tlr
noncomputable def c1337trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xccf80f320c0f8033e0cf340fcd0ffc430cd00f343fcd
noncomputable def c1337trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3ff3c0ccf3f33cf3cf3cff8fffe0fcf8f0fe3f3f8f0cf
noncomputable def c1337tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3902) c1337trl c1337trr
noncomputable def c1337t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13297) c1337tl c1337tr
noncomputable def c1337S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0xf0c0), c1337t⟩
theorem c1337tll_closed : every (GhostNGram.checkLocal c1337M c1337S 2) c1337tll.values = true := by
  decide +kernel
theorem c1337tlr_closed : every (GhostNGram.checkLocal c1337M c1337S 2) c1337tlr.values = true := by
  decide +kernel
theorem c1337tl_closed : every (GhostNGram.checkLocal c1337M c1337S 2) c1337tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258108) c1337tll c1337tlr (by decide +kernel) c1337tll_closed c1337tlr_closed
theorem c1337trl_closed : every (GhostNGram.checkLocal c1337M c1337S 2) c1337trl.values = true := by
  decide +kernel
theorem c1337trr_closed : every (GhostNGram.checkLocal c1337M c1337S 2) c1337trr.values = true := by
  decide +kernel
theorem c1337tr_closed : every (GhostNGram.checkLocal c1337M c1337S 2) c1337tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3902) c1337trl c1337trr (by decide +kernel) c1337trl_closed c1337trr_closed
theorem c1337t_closed : every (GhostNGram.checkLocal c1337M c1337S 2) c1337t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13297) c1337tl c1337tr (by decide +kernel) c1337tl_closed c1337tr_closed
noncomputable def c1337 : VerifiedNonhalting4 := ⟨c1337M,
  GhostNGram.check_neverHalts c1337M c1337S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1337t_closed)⟩
noncomputable def c1338M : Machine 4 := unpackMachine4 101349297
noncomputable def c1338tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf37c3cdf03c430cdcc33730f0fc030f030000c300300c3c000f1
noncomputable def c1338tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f0fef000c033ef0cf8f0fefcfc8303e3fccbff320cfcb303e
noncomputable def c1338t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3890) c1338tl c1338tr
noncomputable def c1338S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0xfcfcc3f00), c1338t⟩
theorem c1338tl_closed : every (GhostNGram.checkLocal c1338M c1338S 2) c1338tl.values = true := by
  decide +kernel
theorem c1338tr_closed : every (GhostNGram.checkLocal c1338M c1338S 2) c1338tr.values = true := by
  decide +kernel
theorem c1338t_closed : every (GhostNGram.checkLocal c1338M c1338S 2) c1338t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3890) c1338tl c1338tr (by decide +kernel) c1338tl_closed c1338tr_closed
noncomputable def c1338 : VerifiedNonhalting4 := ⟨c1338M,
  GhostNGram.check_neverHalts c1338M c1338S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1338t_closed)⟩
noncomputable def c1339M : Machine 4 := unpackMachine4 165349297
noncomputable def c1339tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xf032f0f34303200f3430cdcc33703cd003c7f00cc00c430f0000c0f030cc3c300f1
noncomputable def c1339tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3c0033c3fbf0fec0cf8303e00cfbc33eccfcbff320cfcbcf3203ccb0f323fccbf3f2
noncomputable def c1339t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258098) c1339tl c1339tr
noncomputable def c1339S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0x3f3f30fcc00), c1339t⟩
theorem c1339tl_closed : every (GhostNGram.checkLocal c1339M c1339S 2) c1339tl.values = true := by
  decide +kernel
theorem c1339tr_closed : every (GhostNGram.checkLocal c1339M c1339S 2) c1339tr.values = true := by
  decide +kernel
theorem c1339t_closed : every (GhostNGram.checkLocal c1339M c1339S 2) c1339t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258098) c1339tl c1339tr (by decide +kernel) c1339tl_closed c1339tr_closed
noncomputable def c1339 : VerifiedNonhalting4 := ⟨c1339M,
  GhostNGram.check_neverHalts c1339M c1339S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1339t_closed)⟩
noncomputable def c1340M : Machine 4 := unpackMachine4 229349297
noncomputable def c1340tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xf032c00c83032c0f3730cd00f37c3cdc03c7f00c003c430f0000c0f030cc3c030cd
noncomputable def c1340tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3c0033c3fbf0fec0cf8303e00cfbc33eccfcbff320cfcbcf3203ccb0f323fccbf3f2
noncomputable def c1340t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258098) c1340tl c1340tr
noncomputable def c1340S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0x3f3f30fcc00), c1340t⟩
theorem c1340tl_closed : every (GhostNGram.checkLocal c1340M c1340S 2) c1340tl.values = true := by
  decide +kernel
theorem c1340tr_closed : every (GhostNGram.checkLocal c1340M c1340S 2) c1340tr.values = true := by
  decide +kernel
theorem c1340t_closed : every (GhostNGram.checkLocal c1340M c1340S 2) c1340t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258098) c1340tl c1340tr (by decide +kernel) c1340tl_closed c1340tr_closed
noncomputable def c1340 : VerifiedNonhalting4 := ⟨c1340M,
  GhostNGram.check_neverHalts c1340M c1340S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1340t_closed)⟩
noncomputable def c1341M : Machine 4 := unpackMachine4 293349297
noncomputable def c1341tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3ccb0f32c0f3730cd00f37c3cdc03c7f00c003c430f0000c0f030cc3c030cd
noncomputable def c1341tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc000fc003fc3fbc33e3c3f8000300cfbf3f20c0f833f23fccbff32ccfcb033e
noncomputable def c1341t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 249650) c1341tl c1341tr
noncomputable def c1341S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0x3f3f30fcc00), c1341t⟩
theorem c1341tl_closed : every (GhostNGram.checkLocal c1341M c1341S 2) c1341tl.values = true := by
  decide +kernel
theorem c1341tr_closed : every (GhostNGram.checkLocal c1341M c1341S 2) c1341tr.values = true := by
  decide +kernel
theorem c1341t_closed : every (GhostNGram.checkLocal c1341M c1341S 2) c1341t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 249650) c1341tl c1341tr (by decide +kernel) c1341tl_closed c1341tr_closed
noncomputable def c1341 : VerifiedNonhalting4 := ⟨c1341M,
  GhostNGram.check_neverHalts c1341M c1341S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1341t_closed)⟩
noncomputable def c1342M : Machine 4 := unpackMachine4 485349297
noncomputable def c1342t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xf000c033e3c3f833f2fc0c80f320c0f830cdfc0c400f1fc03000303c0c030f03c0c403cd
noncomputable def c1342S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c1342t⟩
theorem c1342t_closed : every (GhostNGram.checkLocal c1342M c1342S 2) c1342t.values = true := by
  decide +kernel
noncomputable def c1342 : VerifiedNonhalting4 := ⟨c1342M,
  GhostNGram.check_neverHalts c1342M c1342S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1342t_closed)⟩
noncomputable def c1343M : Machine 4 := unpackMachine4 549349297
noncomputable def c1343t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3c00300cf8f0fe0cfcbf03203cc8303e00f3400f10c33430f0000c0f030fc030f032
noncomputable def c1343S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c1343t⟩
theorem c1343t_closed : every (GhostNGram.checkLocal c1343M c1343S 2) c1343t.values = true := by
  decide +kernel
noncomputable def c1343 : VerifiedNonhalting4 := ⟨c1343M,
  GhostNGram.check_neverHalts c1343M c1343S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1343t_closed)⟩
noncomputable def c1344M : Machine 4 := unpackMachine4 805349297
noncomputable def c1344tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf0f34f0320c33730cd00f37f00ccc0c430f0000c0f030cc3c000f1
noncomputable def c1344tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f0fef00cc033ef0cf8f0fe0cfcbf3f203cc8ff32ffcc8303e
noncomputable def c1344t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258098) c1344tl c1344tr
noncomputable def c1344S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0xfcfcc3f00), c1344t⟩
theorem c1344tl_closed : every (GhostNGram.checkLocal c1344M c1344S 2) c1344tl.values = true := by
  decide +kernel
theorem c1344tr_closed : every (GhostNGram.checkLocal c1344M c1344S 2) c1344tr.values = true := by
  decide +kernel
theorem c1344t_closed : every (GhostNGram.checkLocal c1344M c1344S 2) c1344t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258098) c1344tl c1344tr (by decide +kernel) c1344tl_closed c1344tr_closed
noncomputable def c1344 : VerifiedNonhalting4 := ⟨c1344M,
  GhostNGram.check_neverHalts c1344M c1344S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1344t_closed)⟩
noncomputable def c1345M : Machine 4 := unpackMachine4 869349297
noncomputable def c1345tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcc0c8f032cc33403cdf0f37f00c003c430f0000c0f030cc3c030cd
noncomputable def c1345tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f0fef00cc033ef0cf8f0fe0cfcbf3f203cc8ff32ffcc8303e
noncomputable def c1345t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258098) c1345tl c1345tr
noncomputable def c1345S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0xfcfcc3f00), c1345t⟩
theorem c1345tl_closed : every (GhostNGram.checkLocal c1345M c1345S 2) c1345tl.values = true := by
  decide +kernel
theorem c1345tr_closed : every (GhostNGram.checkLocal c1345M c1345S 2) c1345tr.values = true := by
  decide +kernel
theorem c1345t_closed : every (GhostNGram.checkLocal c1345M c1345S 2) c1345t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258098) c1345tl c1345tr (by decide +kernel) c1345tl_closed c1345tr_closed
noncomputable def c1345 : VerifiedNonhalting4 := ⟨c1345M,
  GhostNGram.check_neverHalts c1345M c1345S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1345t_closed)⟩
noncomputable def c1346M : Machine 4 := unpackMachine4 933349297
noncomputable def c1346tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3cc8ff32cc33403cdf0f37f00c003c430f0000c0f030cc3c030cd
noncomputable def c1346tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf033fc0cff0fef00cf303300cfbc33e0cfcbf3f20c0f8f0fe
noncomputable def c1346t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261938) c1346tl c1346tr
noncomputable def c1346S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0xfcfcc3f00), c1346t⟩
theorem c1346tl_closed : every (GhostNGram.checkLocal c1346M c1346S 2) c1346tl.values = true := by
  decide +kernel
theorem c1346tr_closed : every (GhostNGram.checkLocal c1346M c1346S 2) c1346tr.values = true := by
  decide +kernel
theorem c1346t_closed : every (GhostNGram.checkLocal c1346M c1346S 2) c1346t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261938) c1346tl c1346tr (by decide +kernel) c1346tl_closed c1346tr_closed
noncomputable def c1346 : VerifiedNonhalting4 := ⟨c1346M,
  GhostNGram.check_neverHalts c1346M c1346S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1346t_closed)⟩
noncomputable def c1347M : Machine 4 := unpackMachine4 7717349397
noncomputable def c1347t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xf00f3c3f8000f0c0f80f320cfc8033e0c337f00c003c430f0000c0f0300c03003cd
noncomputable def c1347S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0xf0c0), c1347t⟩
theorem c1347t_closed : every (GhostNGram.checkLocal c1347M c1347S 2) c1347t.values = true := by
  decide +kernel
noncomputable def c1347 : VerifiedNonhalting4 := ⟨c1347M,
  GhostNGram.check_neverHalts c1347M c1347S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1347t_closed)⟩
noncomputable def c1348M : Machine 4 := unpackMachine4 165349497
noncomputable def c1348tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf0f3730320c33730cd00f37f03cf00c430f0000c0f030cc3c000f1
noncomputable def c1348tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfc3fbf00300cfbc33e3c3f833f2fcfc8ff32fc0c80f32ffcc8303e
noncomputable def c1348t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61490) c1348tl c1348tr
noncomputable def c1348S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0xfcfcc3f00), c1348t⟩
theorem c1348tl_closed : every (GhostNGram.checkLocal c1348M c1348S 2) c1348tl.values = true := by
  decide +kernel
theorem c1348tr_closed : every (GhostNGram.checkLocal c1348M c1348S 2) c1348tr.values = true := by
  decide +kernel
theorem c1348t_closed : every (GhostNGram.checkLocal c1348M c1348S 2) c1348t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61490) c1348tl c1348tr (by decide +kernel) c1348tl_closed c1348tr_closed
noncomputable def c1348 : VerifiedNonhalting4 := ⟨c1348M,
  GhostNGram.check_neverHalts c1348M c1348S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1348t_closed)⟩
noncomputable def c1349M : Machine 4 := unpackMachine4 229349497
noncomputable def c1349tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf00cb3032cc33403cdf0f37f03c003c430f0000c0f030cc3c030cd
noncomputable def c1349tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfc3fbf00300cfbc33e3c3f833f2fcfc8ff32fc0c80f32ffcc8303e
noncomputable def c1349t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61490) c1349tl c1349tr
noncomputable def c1349S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0xfcfcc3f00), c1349t⟩
theorem c1349tl_closed : every (GhostNGram.checkLocal c1349M c1349S 2) c1349tl.values = true := by
  decide +kernel
theorem c1349tr_closed : every (GhostNGram.checkLocal c1349M c1349S 2) c1349tr.values = true := by
  decide +kernel
theorem c1349t_closed : every (GhostNGram.checkLocal c1349M c1349S 2) c1349t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61490) c1349tl c1349tr (by decide +kernel) c1349tl_closed c1349tr_closed
noncomputable def c1349 : VerifiedNonhalting4 := ⟨c1349M,
  GhostNGram.check_neverHalts c1349M c1349S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1349t_closed)⟩
noncomputable def c1350M : Machine 4 := unpackMachine4 293349497
noncomputable def c1350tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3cf3203ccb0f32c0f3730cd00f37c3cdc03c7f03c003c430f0000c0f030cc3c030cd
noncomputable def c1350tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf000ff0030000cf0fefc3fb0003c0cf8303e00cfb33f2ffcc833f2fcfcbc33e
noncomputable def c1350t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65330) c1350tl c1350tr
noncomputable def c1350S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0x3f3f30fcc00), c1350t⟩
theorem c1350tl_closed : every (GhostNGram.checkLocal c1350M c1350S 2) c1350tl.values = true := by
  decide +kernel
theorem c1350tr_closed : every (GhostNGram.checkLocal c1350M c1350S 2) c1350tr.values = true := by
  decide +kernel
theorem c1350t_closed : every (GhostNGram.checkLocal c1350M c1350S 2) c1350t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65330) c1350tl c1350tr (by decide +kernel) c1350tl_closed c1350tr_closed
noncomputable def c1350 : VerifiedNonhalting4 := ⟨c1350M,
  GhostNGram.check_neverHalts c1350M c1350S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1350t_closed)⟩
noncomputable def c1351M : Machine 4 := unpackMachine4 421349497
noncomputable def c1351t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3c3fbf0030c0f80f320cfc8033e0c337f03c003c430f0000c0f0303c0f003cd
noncomputable def c1351S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c1351t⟩
theorem c1351t_closed : every (GhostNGram.checkLocal c1351M c1351S 2) c1351t.values = true := by
  decide +kernel
noncomputable def c1351 : VerifiedNonhalting4 := ⟨c1351M,
  GhostNGram.check_neverHalts c1351M c1351S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1351t_closed)⟩
noncomputable def c1352M : Machine 4 := unpackMachine4 805349497
noncomputable def c1352t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3f03300cf8f0fe0cfcbf03203cc8303e0c337f031003c430f0000c0f030fc0f003cd
noncomputable def c1352S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c1352t⟩
theorem c1352t_closed : every (GhostNGram.checkLocal c1352M c1352S 2) c1352t.values = true := by
  decide +kernel
noncomputable def c1352 : VerifiedNonhalting4 := ⟨c1352M,
  GhostNGram.check_neverHalts c1352M c1352S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1352t_closed)⟩
noncomputable def c1353M : Machine 4 := unpackMachine4 869349497
noncomputable def c1353t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3c3fbf0330c0f80f320cfc8033e00f3400f10c33430f0000c0f030fc0f3f032
noncomputable def c1353S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c1353t⟩
theorem c1353t_closed : every (GhostNGram.checkLocal c1353M c1353S 2) c1353t.values = true := by
  decide +kernel
noncomputable def c1353 : VerifiedNonhalting4 := ⟨c1353M,
  GhostNGram.check_neverHalts c1353M c1353S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1353t_closed)⟩
noncomputable def c1354M : Machine 4 := unpackMachine4 933349497
noncomputable def c1354t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf0fefc0cc303e03cc833f200cf800f10c33430f0000c0f030fc0f003cd
noncomputable def c1354S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c1354t⟩
theorem c1354t_closed : every (GhostNGram.checkLocal c1354M c1354S 2) c1354t.values = true := by
  decide +kernel
noncomputable def c1354 : VerifiedNonhalting4 := ⟨c1354M,
  GhostNGram.check_neverHalts c1354M c1354S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1354t_closed)⟩
noncomputable def c1355M : Machine 4 := unpackMachine4 1189349497
noncomputable def c1355t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xfc3fbf03300cf833f20c0f8f0fe00f3400f10c33430f0000c0f030fc0f00f32
noncomputable def c1355S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c1355t⟩
theorem c1355t_closed : every (GhostNGram.checkLocal c1355M c1355S 2) c1355t.values = true := by
  decide +kernel
noncomputable def c1355 : VerifiedNonhalting4 := ⟨c1355M,
  GhostNGram.check_neverHalts c1355M c1355S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1355t_closed)⟩
noncomputable def c1356M : Machine 4 := unpackMachine4 7717349597
noncomputable def c1356tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3ff03ffc0fcf00cfc0f3f00c3c0f0f0000c0f03000cc03cf0
noncomputable def c1356tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33c7f3fcffff000f1ffcf3f0fc0ccf3f33c0fcf3fcfc
noncomputable def c1356tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258108) c1356tll c1356tlr
noncomputable def c1356trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xccf83ff20c0f8033e0ff340f3200f3433cd03f3433f2
noncomputable def c1356trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3ff3c0ccf3f33cf3cf3cff8fffe0fcf8f0fe3f3f8f0cf
noncomputable def c1356tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3902) c1356trl c1356trr
noncomputable def c1356t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12493) c1356tl c1356tr
noncomputable def c1356S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0xf0c0), c1356t⟩
theorem c1356tll_closed : every (GhostNGram.checkLocal c1356M c1356S 2) c1356tll.values = true := by
  decide +kernel
theorem c1356tlr_closed : every (GhostNGram.checkLocal c1356M c1356S 2) c1356tlr.values = true := by
  decide +kernel
theorem c1356tl_closed : every (GhostNGram.checkLocal c1356M c1356S 2) c1356tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258108) c1356tll c1356tlr (by decide +kernel) c1356tll_closed c1356tlr_closed
theorem c1356trl_closed : every (GhostNGram.checkLocal c1356M c1356S 2) c1356trl.values = true := by
  decide +kernel
theorem c1356trr_closed : every (GhostNGram.checkLocal c1356M c1356S 2) c1356trr.values = true := by
  decide +kernel
theorem c1356tr_closed : every (GhostNGram.checkLocal c1356M c1356S 2) c1356tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3902) c1356trl c1356trr (by decide +kernel) c1356trl_closed c1356trr_closed
theorem c1356t_closed : every (GhostNGram.checkLocal c1356M c1356S 2) c1356t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12493) c1356tl c1356tr (by decide +kernel) c1356tl_closed c1356tr_closed
noncomputable def c1356 : VerifiedNonhalting4 := ⟨c1356M,
  GhostNGram.check_neverHalts c1356M c1356S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1356t_closed)⟩
noncomputable def c1357M : Machine 4 := unpackMachine4 101509257
noncomputable def c1357tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf33ff0c0330cc33c3cf000c3030f0c0ff0
noncomputable def c1357tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf34ccdf3343cdf3c400d03c70f133c40cd
noncomputable def c1357tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 49) c1357tll c1357tlr
noncomputable def c1357trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0f8f32fcc8c3e30c8332ff34032c0cb332
noncomputable def c1357trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fc3330fcc33f0cc03ccf8f3efcfbc03
noncomputable def c1357tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 830) c1357trl c1357trr
noncomputable def c1357t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c1357tl c1357tr
noncomputable def c1357S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1357t⟩
theorem c1357tll_closed : every (GhostNGram.checkLocal c1357M c1357S 1) c1357tll.values = true := by
  decide +kernel
theorem c1357tlr_closed : every (GhostNGram.checkLocal c1357M c1357S 1) c1357tlr.values = true := by
  decide +kernel
theorem c1357tl_closed : every (GhostNGram.checkLocal c1357M c1357S 1) c1357tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 49) c1357tll c1357tlr (by decide +kernel) c1357tll_closed c1357tlr_closed
theorem c1357trl_closed : every (GhostNGram.checkLocal c1357M c1357S 1) c1357trl.values = true := by
  decide +kernel
theorem c1357trr_closed : every (GhostNGram.checkLocal c1357M c1357S 1) c1357trr.values = true := by
  decide +kernel
theorem c1357tr_closed : every (GhostNGram.checkLocal c1357M c1357S 1) c1357tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 830) c1357trl c1357trr (by decide +kernel) c1357trl_closed c1357trr_closed
theorem c1357t_closed : every (GhostNGram.checkLocal c1357M c1357S 1) c1357t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c1357tl c1357tr (by decide +kernel) c1357tl_closed c1357tr_closed
noncomputable def c1357 : VerifiedNonhalting4 := ⟨c1357M,
  GhostNGram.check_neverHalts c1357M c1357S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1357t_closed)⟩
noncomputable def c1358M : Machine 4 := unpackMachine4 101509277
noncomputable def c1358tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc330cccffc300c3030cf0f3c0c3000c3030f0c0ff0
noncomputable def c1358tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cdcf370cd3337ccd33c7cf13f300f1c3c40cd
noncomputable def c1358tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13260) c1358tll c1358tlr
noncomputable def c1358trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0f833e00fb03e30fb3323ccb032ff340320ccbf32
noncomputable def c1358trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfc3ff0cc03330fcc3c3f83fe3cfbf3e03fb3fe
noncomputable def c1358tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13118) c1358trl c1358trr
noncomputable def c1358t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c1358tl c1358tr
noncomputable def c1358S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1358t⟩
theorem c1358tll_closed : every (GhostNGram.checkLocal c1358M c1358S 1) c1358tll.values = true := by
  decide +kernel
theorem c1358tlr_closed : every (GhostNGram.checkLocal c1358M c1358S 1) c1358tlr.values = true := by
  decide +kernel
theorem c1358tl_closed : every (GhostNGram.checkLocal c1358M c1358S 1) c1358tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13260) c1358tll c1358tlr (by decide +kernel) c1358tll_closed c1358tlr_closed
theorem c1358trl_closed : every (GhostNGram.checkLocal c1358M c1358S 1) c1358trl.values = true := by
  decide +kernel
theorem c1358trr_closed : every (GhostNGram.checkLocal c1358M c1358S 1) c1358trr.values = true := by
  decide +kernel
theorem c1358tr_closed : every (GhostNGram.checkLocal c1358M c1358S 1) c1358tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13118) c1358trl c1358trr (by decide +kernel) c1358trl_closed c1358trr_closed
theorem c1358t_closed : every (GhostNGram.checkLocal c1358M c1358S 1) c1358t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c1358tl c1358tr (by decide +kernel) c1358tl_closed c1358tr_closed
noncomputable def c1358 : VerifiedNonhalting4 := ⟨c1358M,
  GhostNGram.check_neverHalts c1358M c1358S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1358t_closed)⟩
noncomputable def c1359M : Machine 4 := unpackMachine4 101509457
noncomputable def c1359tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3f0ff0ffc303cf0c0cf000c303030c3cf0
noncomputable def c1359tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3340cdc334ccd33c7cf130c40f1c3c4c0d
noncomputable def c1359tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13308) c1359tll c1359tlr
noncomputable def c1359trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0f8f32fcc803ef0c8332cf34fcdff37332
noncomputable def c1359trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff0ccc3f30cfc33cfbf3ef0f833eccfbc03
noncomputable def c1359tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c1359trl c1359trr
noncomputable def c1359t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c1359tl c1359tr
noncomputable def c1359S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1359t⟩
theorem c1359tll_closed : every (GhostNGram.checkLocal c1359M c1359S 1) c1359tll.values = true := by
  decide +kernel
theorem c1359tlr_closed : every (GhostNGram.checkLocal c1359M c1359S 1) c1359tlr.values = true := by
  decide +kernel
theorem c1359tl_closed : every (GhostNGram.checkLocal c1359M c1359S 1) c1359tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13308) c1359tll c1359tlr (by decide +kernel) c1359tll_closed c1359tlr_closed
theorem c1359trl_closed : every (GhostNGram.checkLocal c1359M c1359S 1) c1359trl.values = true := by
  decide +kernel
theorem c1359trr_closed : every (GhostNGram.checkLocal c1359M c1359S 1) c1359trr.values = true := by
  decide +kernel
theorem c1359tr_closed : every (GhostNGram.checkLocal c1359M c1359S 1) c1359tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c1359trl c1359trr (by decide +kernel) c1359trl_closed c1359trr_closed
theorem c1359t_closed : every (GhostNGram.checkLocal c1359M c1359S 1) c1359t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c1359tl c1359tr (by decide +kernel) c1359tl_closed c1359tr_closed
noncomputable def c1359 : VerifiedNonhalting4 := ⟨c1359M,
  GhostNGram.check_neverHalts c1359M c1359S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1359t_closed)⟩
noncomputable def c1360M : Machine 4 := unpackMachine4 101509477
noncomputable def c1360tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30fcf3f3ff0c0f3c3c33c3cf000c3030f0c0ff0
noncomputable def c1360tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f37ccd0f373cd33c7cf1fff00f1c3c4ccd
noncomputable def c1360tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13308) c1360tll c1360tlr
noncomputable def c1360trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xccf8c3ef0f833eccc8f3230cbc320ccbf32
noncomputable def c1360trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff0ccc3f30cfc33ffbffefcf8cfef3fbc03
noncomputable def c1360tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3902) c1360trl c1360trr
noncomputable def c1360t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16333) c1360tl c1360tr
noncomputable def c1360S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1360t⟩
theorem c1360tll_closed : every (GhostNGram.checkLocal c1360M c1360S 1) c1360tll.values = true := by
  decide +kernel
theorem c1360tlr_closed : every (GhostNGram.checkLocal c1360M c1360S 1) c1360tlr.values = true := by
  decide +kernel
theorem c1360tl_closed : every (GhostNGram.checkLocal c1360M c1360S 1) c1360tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13308) c1360tll c1360tlr (by decide +kernel) c1360tll_closed c1360tlr_closed
theorem c1360trl_closed : every (GhostNGram.checkLocal c1360M c1360S 1) c1360trl.values = true := by
  decide +kernel
theorem c1360trr_closed : every (GhostNGram.checkLocal c1360M c1360S 1) c1360trr.values = true := by
  decide +kernel
theorem c1360tr_closed : every (GhostNGram.checkLocal c1360M c1360S 1) c1360tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3902) c1360trl c1360trr (by decide +kernel) c1360trl_closed c1360trr_closed
theorem c1360t_closed : every (GhostNGram.checkLocal c1360M c1360S 1) c1360t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16333) c1360tl c1360tr (by decide +kernel) c1360tl_closed c1360tr_closed
noncomputable def c1360 : VerifiedNonhalting4 := ⟨c1360M,
  GhostNGram.check_neverHalts c1360M c1360S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1360t_closed)⟩
noncomputable def c1361M : Machine 4 := unpackMachine4 101509597
noncomputable def c1361t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfc30cf8cc30cc8ccd0f34c3ecff303cc3f0cf000c3c303fc00f1
noncomputable def c1361S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1361t⟩
theorem c1361t_closed : every (GhostNGram.checkLocal c1361M c1361S 1) c1361t.values = true := by
  decide +kernel
noncomputable def c1361 : VerifiedNonhalting4 := ⟨c1361M,
  GhostNGram.check_neverHalts c1361M c1361S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1361t_closed)⟩
noncomputable def c1362M : Machine 4 := unpackMachine4 165509217
noncomputable def c1362tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3f343cdcf34ccdc0370cdf3340f1ffc3031f3c0030f0c0cf03fc30f1
noncomputable def c1362tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff0fcc33f0fc033cfbf3e330c33efcc8c3eccc8c32f0c83323ccb33e
noncomputable def c1362t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16333) c1362tl c1362tr
noncomputable def c1362S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1362t⟩
theorem c1362tl_closed : every (GhostNGram.checkLocal c1362M c1362S 1) c1362tl.values = true := by
  decide +kernel
theorem c1362tr_closed : every (GhostNGram.checkLocal c1362M c1362S 1) c1362tr.values = true := by
  decide +kernel
theorem c1362t_closed : every (GhostNGram.checkLocal c1362M c1362S 1) c1362t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16333) c1362tl c1362tr (by decide +kernel) c1362tl_closed c1362tr_closed
noncomputable def c1362 : VerifiedNonhalting4 := ⟨c1362M,
  GhostNGram.check_neverHalts c1362M c1362S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1362t_closed)⟩
noncomputable def c1363M : Machine 4 := unpackMachine4 229509237
noncomputable def c1363tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x300c3030ff0ffc000cf0c0cf000c303030c3cf0
noncomputable def c1363tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcdc3370f133c7cf1cf30fccc330ccc0f300f1
noncomputable def c1363tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 204) c1363tll c1363tlr
noncomputable def c1363trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x303e30fb3323ccbf323f37fcdf3343cdcf34332
noncomputable def c1363trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff0ccc3f30cfc3fcfb0fe0cfb33e3cfb3fe
noncomputable def c1363tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c1363trl c1363trr
noncomputable def c1363t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c1363tl c1363tr
noncomputable def c1363S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1363t⟩
theorem c1363tll_closed : every (GhostNGram.checkLocal c1363M c1363S 1) c1363tll.values = true := by
  decide +kernel
theorem c1363tlr_closed : every (GhostNGram.checkLocal c1363M c1363S 1) c1363tlr.values = true := by
  decide +kernel
theorem c1363tl_closed : every (GhostNGram.checkLocal c1363M c1363S 1) c1363tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 204) c1363tll c1363tlr (by decide +kernel) c1363tll_closed c1363tlr_closed
theorem c1363trl_closed : every (GhostNGram.checkLocal c1363M c1363S 1) c1363trl.values = true := by
  decide +kernel
theorem c1363trr_closed : every (GhostNGram.checkLocal c1363M c1363S 1) c1363trr.values = true := by
  decide +kernel
theorem c1363tr_closed : every (GhostNGram.checkLocal c1363M c1363S 1) c1363tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c1363trl c1363trr (by decide +kernel) c1363trl_closed c1363trr_closed
theorem c1363t_closed : every (GhostNGram.checkLocal c1363M c1363S 1) c1363t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c1363tl c1363tr (by decide +kernel) c1363tl_closed c1363tr_closed
noncomputable def c1363 : VerifiedNonhalting4 := ⟨c1363M,
  GhostNGram.check_neverHalts c1363M c1363S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1363t_closed)⟩
noncomputable def c1364M : Machine 4 := unpackMachine4 229509257
noncomputable def c1364tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f33ff03030ccc33c3cf000c0c30f0c0ff0
noncomputable def c1364tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f37ccd0f373cd03370cd03c70f1c034ccd
noncomputable def c1364tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12337) c1364tll c1364tlr
noncomputable def c1364trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfbf32c0f8c3e0ccb332c0c8c32f0c8f32
noncomputable def c1364trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff0ccc3f30cfc3cff8c033cfbf3ec3fbc03
noncomputable def c1364tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13118) c1364trl c1364trr
noncomputable def c1364t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16333) c1364tl c1364tr
noncomputable def c1364S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1364t⟩
theorem c1364tll_closed : every (GhostNGram.checkLocal c1364M c1364S 1) c1364tll.values = true := by
  decide +kernel
theorem c1364tlr_closed : every (GhostNGram.checkLocal c1364M c1364S 1) c1364tlr.values = true := by
  decide +kernel
theorem c1364tl_closed : every (GhostNGram.checkLocal c1364M c1364S 1) c1364tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12337) c1364tll c1364tlr (by decide +kernel) c1364tll_closed c1364tlr_closed
theorem c1364trl_closed : every (GhostNGram.checkLocal c1364M c1364S 1) c1364trl.values = true := by
  decide +kernel
theorem c1364trr_closed : every (GhostNGram.checkLocal c1364M c1364S 1) c1364trr.values = true := by
  decide +kernel
theorem c1364tr_closed : every (GhostNGram.checkLocal c1364M c1364S 1) c1364tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13118) c1364trl c1364trr (by decide +kernel) c1364trl_closed c1364trr_closed
theorem c1364t_closed : every (GhostNGram.checkLocal c1364M c1364S 1) c1364t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16333) c1364tl c1364tr (by decide +kernel) c1364tl_closed c1364tr_closed
noncomputable def c1364 : VerifiedNonhalting4 := ⟨c1364M,
  GhostNGram.check_neverHalts c1364M c1364S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1364t_closed)⟩
noncomputable def c1365M : Machine 4 := unpackMachine4 229509277
noncomputable def c1365tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccc3fc3ff03030cf000c0c30f0c3cf0
noncomputable def c1365tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcdf3343cdcf370cd03c70f10334ccd
noncomputable def c1365tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4044) c1365tll c1365tlr
noncomputable def c1365trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x333ec0f8c3e0cf8f32c0c8332cccbf32
noncomputable def c1365trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff0fcc33f0cc03fcfb0fecff8cc3
noncomputable def c1365tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3902) c1365trl c1365trr
noncomputable def c1365t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16333) c1365tl c1365tr
noncomputable def c1365S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1365t⟩
theorem c1365tll_closed : every (GhostNGram.checkLocal c1365M c1365S 1) c1365tll.values = true := by
  decide +kernel
theorem c1365tlr_closed : every (GhostNGram.checkLocal c1365M c1365S 1) c1365tlr.values = true := by
  decide +kernel
theorem c1365tl_closed : every (GhostNGram.checkLocal c1365M c1365S 1) c1365tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4044) c1365tll c1365tlr (by decide +kernel) c1365tll_closed c1365tlr_closed
theorem c1365trl_closed : every (GhostNGram.checkLocal c1365M c1365S 1) c1365trl.values = true := by
  decide +kernel
theorem c1365trr_closed : every (GhostNGram.checkLocal c1365M c1365S 1) c1365trr.values = true := by
  decide +kernel
theorem c1365tr_closed : every (GhostNGram.checkLocal c1365M c1365S 1) c1365tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3902) c1365trl c1365trr (by decide +kernel) c1365trl_closed c1365trr_closed
theorem c1365t_closed : every (GhostNGram.checkLocal c1365M c1365S 1) c1365t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16333) c1365tl c1365tr (by decide +kernel) c1365tl_closed c1365tr_closed
noncomputable def c1365 : VerifiedNonhalting4 := ⟨c1365M,
  GhostNGram.check_neverHalts c1365M c1365S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1365t_closed)⟩
noncomputable def c1366M : Machine 4 := unpackMachine4 229509297
noncomputable def c1366tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x330cd003c700f10c33730f0000c0f0300c3c3300c
noncomputable def c1366tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33cc80f32c3ccb0032c0f34c3cdf0f34c032
noncomputable def c1366tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 973) c1366tll c1366tlr
noncomputable def c1366trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c33e00cfb033e30cfbff320fccb3f323fcc8303e
noncomputable def c1366trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfcf0f33c33cf0f3003f03f8c0030c00c33c3
noncomputable def c1366tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49406) c1366trl c1366trr
noncomputable def c1366t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 249650) c1366tl c1366tr
noncomputable def c1366S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1366t⟩
theorem c1366tll_closed : every (GhostNGram.checkLocal c1366M c1366S 2) c1366tll.values = true := by
  decide +kernel
theorem c1366tlr_closed : every (GhostNGram.checkLocal c1366M c1366S 2) c1366tlr.values = true := by
  decide +kernel
theorem c1366tl_closed : every (GhostNGram.checkLocal c1366M c1366S 2) c1366tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 973) c1366tll c1366tlr (by decide +kernel) c1366tll_closed c1366tlr_closed
theorem c1366trl_closed : every (GhostNGram.checkLocal c1366M c1366S 2) c1366trl.values = true := by
  decide +kernel
theorem c1366trr_closed : every (GhostNGram.checkLocal c1366M c1366S 2) c1366trr.values = true := by
  decide +kernel
theorem c1366tr_closed : every (GhostNGram.checkLocal c1366M c1366S 2) c1366tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49406) c1366trl c1366trr (by decide +kernel) c1366trl_closed c1366trr_closed
theorem c1366t_closed : every (GhostNGram.checkLocal c1366M c1366S 2) c1366t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 249650) c1366tl c1366tr (by decide +kernel) c1366tl_closed c1366tr_closed
noncomputable def c1366 : VerifiedNonhalting4 := ⟨c1366M,
  GhostNGram.check_neverHalts c1366M c1366S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1366t_closed)⟩
noncomputable def c1367M : Machine 4 := unpackMachine4 229509337
noncomputable def c1367tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ff00030cf0f3c0ff0f0c0f3000c303030c3f30
noncomputable def c1367tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cf103340f1c3c4cf13c30ccc303030ccc30fcc
noncomputable def c1367tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12300) c1367tll c1367tlr
noncomputable def c1367trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f32c0f8332ccc8f32cf34fcd3337ccd0f37fcd
noncomputable def c1367trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfc3ff0f3fe330fcc33cfbf3ef0f833eccfb0fe
noncomputable def c1367tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c1367trl c1367trr
noncomputable def c1367t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c1367tl c1367tr
noncomputable def c1367S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c1367t⟩
theorem c1367tll_closed : every (GhostNGram.checkLocal c1367M c1367S 1) c1367tll.values = true := by
  decide +kernel
theorem c1367tlr_closed : every (GhostNGram.checkLocal c1367M c1367S 1) c1367tlr.values = true := by
  decide +kernel
theorem c1367tl_closed : every (GhostNGram.checkLocal c1367M c1367S 1) c1367tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12300) c1367tll c1367tlr (by decide +kernel) c1367tll_closed c1367tlr_closed
theorem c1367trl_closed : every (GhostNGram.checkLocal c1367M c1367S 1) c1367trl.values = true := by
  decide +kernel
theorem c1367trr_closed : every (GhostNGram.checkLocal c1367M c1367S 1) c1367trr.values = true := by
  decide +kernel
theorem c1367tr_closed : every (GhostNGram.checkLocal c1367M c1367S 1) c1367tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c1367trl c1367trr (by decide +kernel) c1367trl_closed c1367trr_closed
theorem c1367t_closed : every (GhostNGram.checkLocal c1367M c1367S 1) c1367t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c1367tl c1367tr (by decide +kernel) c1367tl_closed c1367tr_closed
noncomputable def c1367 : VerifiedNonhalting4 := ⟨c1367M,
  GhostNGram.check_neverHalts c1367M c1367S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1367t_closed)⟩
noncomputable def c1368M : Machine 4 := unpackMachine4 229509357
noncomputable def c1368tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30cd003c4c00df003730f0000c0f0300c3c3300c
noncomputable def c1368tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c0c83032cc0c8c03200f34c3cdf0f37c032
noncomputable def c1368tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209101) c1368tll c1368tlr
noncomputable def c1368trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30cf8303e00cf8ff3203cc83f32cfccbff32
noncomputable def c1368trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfcf0c33c33cf0cf003303fbc0fecc00ff003
noncomputable def c1368tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246590) c1368trl c1368trr
noncomputable def c1368t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258098) c1368tl c1368tr
noncomputable def c1368S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0x3f3f30fc300), c1368t⟩
theorem c1368tll_closed : every (GhostNGram.checkLocal c1368M c1368S 2) c1368tll.values = true := by
  decide +kernel
theorem c1368tlr_closed : every (GhostNGram.checkLocal c1368M c1368S 2) c1368tlr.values = true := by
  decide +kernel
theorem c1368tl_closed : every (GhostNGram.checkLocal c1368M c1368S 2) c1368tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209101) c1368tll c1368tlr (by decide +kernel) c1368tll_closed c1368tlr_closed
theorem c1368trl_closed : every (GhostNGram.checkLocal c1368M c1368S 2) c1368trl.values = true := by
  decide +kernel
theorem c1368trr_closed : every (GhostNGram.checkLocal c1368M c1368S 2) c1368trr.values = true := by
  decide +kernel
theorem c1368tr_closed : every (GhostNGram.checkLocal c1368M c1368S 2) c1368tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246590) c1368trl c1368trr (by decide +kernel) c1368trl_closed c1368trr_closed
theorem c1368t_closed : every (GhostNGram.checkLocal c1368M c1368S 2) c1368t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258098) c1368tl c1368tr (by decide +kernel) c1368tl_closed c1368tr_closed
noncomputable def c1368 : VerifiedNonhalting4 := ⟨c1368M,
  GhostNGram.check_neverHalts c1368M c1368S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1368t_closed)⟩
noncomputable def c1369M : Machine 4 := unpackMachine4 229509377
noncomputable def c1369tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccc3fc3ff03030cf000c0c30f0c3cf0
noncomputable def c1369tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf37ccd0f370cd03c70f10334ccd
noncomputable def c1369tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4044) c1369tll c1369tlr
noncomputable def c1369trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33e00fb03e30f8f32ff34332cccbf32
noncomputable def c1369trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff0fcc33f0f3fe3cfbf3ec3f8cc3
noncomputable def c1369tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13118) c1369trl c1369trr
noncomputable def c1369t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c1369tl c1369tr
noncomputable def c1369S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1369t⟩
theorem c1369tll_closed : every (GhostNGram.checkLocal c1369M c1369S 1) c1369tll.values = true := by
  decide +kernel
theorem c1369tlr_closed : every (GhostNGram.checkLocal c1369M c1369S 1) c1369tlr.values = true := by
  decide +kernel
theorem c1369tl_closed : every (GhostNGram.checkLocal c1369M c1369S 1) c1369tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4044) c1369tll c1369tlr (by decide +kernel) c1369tll_closed c1369tlr_closed
theorem c1369trl_closed : every (GhostNGram.checkLocal c1369M c1369S 1) c1369trl.values = true := by
  decide +kernel
theorem c1369trr_closed : every (GhostNGram.checkLocal c1369M c1369S 1) c1369trr.values = true := by
  decide +kernel
theorem c1369tr_closed : every (GhostNGram.checkLocal c1369M c1369S 1) c1369tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13118) c1369trl c1369trr (by decide +kernel) c1369trl_closed c1369trr_closed
theorem c1369t_closed : every (GhostNGram.checkLocal c1369M c1369S 1) c1369t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c1369tl c1369tr (by decide +kernel) c1369tl_closed c1369tr_closed
noncomputable def c1369 : VerifiedNonhalting4 := ⟨c1369M,
  GhostNGram.check_neverHalts c1369M c1369S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1369t_closed)⟩
noncomputable def c1370M : Machine 4 := unpackMachine4 229509437
noncomputable def c1370tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3c3fc3ff030f0cf000c0c30f0c3cf0
noncomputable def c1370tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccd03370cd33340f1f3f0ffcfff30f1
noncomputable def c1370tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3324) c1370tll c1370tlr
noncomputable def c1370trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3e3ccbf32c0f8332cf34fcdff37332
noncomputable def c1370trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fc3330fcc33f0f0feccf8f3efcfb3fe
noncomputable def c1370tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 830) c1370trl c1370trr
noncomputable def c1370t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c1370tl c1370tr
noncomputable def c1370S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1370t⟩
theorem c1370tll_closed : every (GhostNGram.checkLocal c1370M c1370S 1) c1370tll.values = true := by
  decide +kernel
theorem c1370tlr_closed : every (GhostNGram.checkLocal c1370M c1370S 1) c1370tlr.values = true := by
  decide +kernel
theorem c1370tl_closed : every (GhostNGram.checkLocal c1370M c1370S 1) c1370tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3324) c1370tll c1370tlr (by decide +kernel) c1370tll_closed c1370tlr_closed
theorem c1370trl_closed : every (GhostNGram.checkLocal c1370M c1370S 1) c1370trl.values = true := by
  decide +kernel
theorem c1370trr_closed : every (GhostNGram.checkLocal c1370M c1370S 1) c1370trr.values = true := by
  decide +kernel
theorem c1370tr_closed : every (GhostNGram.checkLocal c1370M c1370S 1) c1370tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 830) c1370trl c1370trr (by decide +kernel) c1370trl_closed c1370trr_closed
theorem c1370t_closed : every (GhostNGram.checkLocal c1370M c1370S 1) c1370t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c1370tl c1370tr (by decide +kernel) c1370tl_closed c1370tr_closed
noncomputable def c1370 : VerifiedNonhalting4 := ⟨c1370M,
  GhostNGram.check_neverHalts c1370M c1370S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1370t_closed)⟩
noncomputable def c1371M : Machine 4 := unpackMachine4 229509457
noncomputable def c1371tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ff3ff030f0cfc33c3cf000c0c30f0c0ff0
noncomputable def c1371tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f37ccd0f373cd03370cd03c70f1f034ccd
noncomputable def c1371tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15409) c1371tll c1371tlr
noncomputable def c1371trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfb03e30fbc3eccc8f32c0cbc320ccbf32
noncomputable def c1371trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff0ccc3f30cfc3cff8c033cfbf3ec3fbc03
noncomputable def c1371tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13118) c1371trl c1371trr
noncomputable def c1371t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16333) c1371tl c1371tr
noncomputable def c1371S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1371t⟩
theorem c1371tll_closed : every (GhostNGram.checkLocal c1371M c1371S 1) c1371tll.values = true := by
  decide +kernel
theorem c1371tlr_closed : every (GhostNGram.checkLocal c1371M c1371S 1) c1371tlr.values = true := by
  decide +kernel
theorem c1371tl_closed : every (GhostNGram.checkLocal c1371M c1371S 1) c1371tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15409) c1371tll c1371tlr (by decide +kernel) c1371tll_closed c1371tlr_closed
theorem c1371trl_closed : every (GhostNGram.checkLocal c1371M c1371S 1) c1371trl.values = true := by
  decide +kernel
theorem c1371trr_closed : every (GhostNGram.checkLocal c1371M c1371S 1) c1371trr.values = true := by
  decide +kernel
theorem c1371tr_closed : every (GhostNGram.checkLocal c1371M c1371S 1) c1371tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13118) c1371trl c1371trr (by decide +kernel) c1371trl_closed c1371trr_closed
theorem c1371t_closed : every (GhostNGram.checkLocal c1371M c1371S 1) c1371t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16333) c1371tl c1371tr (by decide +kernel) c1371tl_closed c1371tr_closed
noncomputable def c1371 : VerifiedNonhalting4 := ⟨c1371M,
  GhostNGram.check_neverHalts c1371M c1371S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1371t_closed)⟩
noncomputable def c1372M : Machine 4 := unpackMachine4 229509477
noncomputable def c1372tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfcf3f3ff030f3c3c33c3cf000c0c30f0c0ff0
noncomputable def c1372tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfcdff37ccd0f373cd03370cdfff00f1c3c4ccd
noncomputable def c1372tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4092) c1372tll c1372tlr
noncomputable def c1372trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x333e3cf8c3ef0f833e3ccbf32f0c8332cccb03e
noncomputable def c1372trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff0ccc3f30cfc3fff8c03c3fbcfecffbc03
noncomputable def c1372tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16190) c1372trl c1372trr
noncomputable def c1372t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c1372tl c1372tr
noncomputable def c1372S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1372t⟩
theorem c1372tll_closed : every (GhostNGram.checkLocal c1372M c1372S 1) c1372tll.values = true := by
  decide +kernel
theorem c1372tlr_closed : every (GhostNGram.checkLocal c1372M c1372S 1) c1372tlr.values = true := by
  decide +kernel
theorem c1372tl_closed : every (GhostNGram.checkLocal c1372M c1372S 1) c1372tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4092) c1372tll c1372tlr (by decide +kernel) c1372tll_closed c1372tlr_closed
theorem c1372trl_closed : every (GhostNGram.checkLocal c1372M c1372S 1) c1372trl.values = true := by
  decide +kernel
theorem c1372trr_closed : every (GhostNGram.checkLocal c1372M c1372S 1) c1372trr.values = true := by
  decide +kernel
theorem c1372tr_closed : every (GhostNGram.checkLocal c1372M c1372S 1) c1372tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16190) c1372trl c1372trr (by decide +kernel) c1372trl_closed c1372trr_closed
theorem c1372t_closed : every (GhostNGram.checkLocal c1372M c1372S 1) c1372t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c1372tl c1372tr (by decide +kernel) c1372tl_closed c1372tr_closed
noncomputable def c1372 : VerifiedNonhalting4 := ⟨c1372M,
  GhostNGram.check_neverHalts c1372M c1372S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1372t_closed)⟩
noncomputable def c1373M : Machine 4 := unpackMachine4 229509497
noncomputable def c1373tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf00c80f32f0f3403cd30f34c0320c337303c003c430f0000c0f030cc3c330cd
noncomputable def c1373tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3cf0ff3c33c00fc0fecc00c33c3f0cf8033e30cfbff32cfcc8ff320c0f8c0fe
noncomputable def c1373t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16178) c1373tl c1373tr
noncomputable def c1373S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0x3f3f30fc300), c1373t⟩
theorem c1373tl_closed : every (GhostNGram.checkLocal c1373M c1373S 2) c1373tl.values = true := by
  decide +kernel
theorem c1373tr_closed : every (GhostNGram.checkLocal c1373M c1373S 2) c1373tr.values = true := by
  decide +kernel
theorem c1373t_closed : every (GhostNGram.checkLocal c1373M c1373S 2) c1373t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16178) c1373tl c1373tr (by decide +kernel) c1373tl_closed c1373tr_closed
noncomputable def c1373 : VerifiedNonhalting4 := ⟨c1373M,
  GhostNGram.check_neverHalts c1373M c1373S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1373t_closed)⟩
noncomputable def c1374M : Machine 4 := unpackMachine4 229509537
noncomputable def c1374tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfcc3f0c3c3fc3ff0f0f3cf00fc3c3000c0c3033c33f0
noncomputable def c1374tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xffc40cd0fc73f13fc7ffc03c73fcf3f03fc3ff30f1
noncomputable def c1374tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3324) c1374tll c1374tlr
noncomputable def c1374trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3e0cfbf32ccc8f32c0f8fcdff343cd3337ccdcf34332
noncomputable def c1374trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f0ffc3fff8cc3f30fcfecffb0fe3cfbf3e33f8ffe
noncomputable def c1374tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13118) c1374trl c1374trr
noncomputable def c1374t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c1374tl c1374tr
noncomputable def c1374S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1374t⟩
theorem c1374tll_closed : every (GhostNGram.checkLocal c1374M c1374S 1) c1374tll.values = true := by
  decide +kernel
theorem c1374tlr_closed : every (GhostNGram.checkLocal c1374M c1374S 1) c1374tlr.values = true := by
  decide +kernel
theorem c1374tl_closed : every (GhostNGram.checkLocal c1374M c1374S 1) c1374tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3324) c1374tll c1374tlr (by decide +kernel) c1374tll_closed c1374tlr_closed
theorem c1374trl_closed : every (GhostNGram.checkLocal c1374M c1374S 1) c1374trl.values = true := by
  decide +kernel
theorem c1374trr_closed : every (GhostNGram.checkLocal c1374M c1374S 1) c1374trr.values = true := by
  decide +kernel
theorem c1374tr_closed : every (GhostNGram.checkLocal c1374M c1374S 1) c1374tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13118) c1374trl c1374trr (by decide +kernel) c1374trl_closed c1374trr_closed
theorem c1374t_closed : every (GhostNGram.checkLocal c1374M c1374S 1) c1374t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c1374tl c1374tr (by decide +kernel) c1374tl_closed c1374tr_closed
noncomputable def c1374 : VerifiedNonhalting4 := ⟨c1374M,
  GhostNGram.check_neverHalts c1374M c1374S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1374t_closed)⟩
noncomputable def c1375M : Machine 4 := unpackMachine4 229509557
noncomputable def c1375tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfc3fc3ff030f0cf000c0c30f0c3cf0
noncomputable def c1375tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf37ccd0f370cd03c70f10334ccd
noncomputable def c1375tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4092) c1375tll c1375tlr
noncomputable def c1375trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfb03e30f8f32ff34332cccbf32
noncomputable def c1375trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff0fcc33f0f3fe3cfbf3ec3f8cc3
noncomputable def c1375tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13118) c1375trl c1375trr
noncomputable def c1375t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c1375tl c1375tr
noncomputable def c1375S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1375t⟩
theorem c1375tll_closed : every (GhostNGram.checkLocal c1375M c1375S 1) c1375tll.values = true := by
  decide +kernel
theorem c1375tlr_closed : every (GhostNGram.checkLocal c1375M c1375S 1) c1375tlr.values = true := by
  decide +kernel
theorem c1375tl_closed : every (GhostNGram.checkLocal c1375M c1375S 1) c1375tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4092) c1375tll c1375tlr (by decide +kernel) c1375tll_closed c1375tlr_closed
theorem c1375trl_closed : every (GhostNGram.checkLocal c1375M c1375S 1) c1375trl.values = true := by
  decide +kernel
theorem c1375trr_closed : every (GhostNGram.checkLocal c1375M c1375S 1) c1375trr.values = true := by
  decide +kernel
theorem c1375tr_closed : every (GhostNGram.checkLocal c1375M c1375S 1) c1375tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13118) c1375trl c1375trr (by decide +kernel) c1375trl_closed c1375trr_closed
theorem c1375t_closed : every (GhostNGram.checkLocal c1375M c1375S 1) c1375t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c1375tl c1375tr (by decide +kernel) c1375tl_closed c1375tr_closed
noncomputable def c1375 : VerifiedNonhalting4 := ⟨c1375M,
  GhostNGram.check_neverHalts c1375M c1375S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1375t_closed)⟩
noncomputable def c1376M : Machine 4 := unpackMachine4 229509577
noncomputable def c1376tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfc3fc3ff030f0cf000c0c30f0c3cf0
noncomputable def c1376tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcdf3343cdcf370cd03c70f10334ccd
noncomputable def c1376tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4092) c1376tll c1376tlr
noncomputable def c1376trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3e30f833eccfbf320ccb3323ccb03e
noncomputable def c1376trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff0fcc33f0f3fe03fb0fe0ff8cc3
noncomputable def c1376tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16190) c1376trl c1376trr
noncomputable def c1376t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16333) c1376tl c1376tr
noncomputable def c1376S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1376t⟩
theorem c1376tll_closed : every (GhostNGram.checkLocal c1376M c1376S 1) c1376tll.values = true := by
  decide +kernel
theorem c1376tlr_closed : every (GhostNGram.checkLocal c1376M c1376S 1) c1376tlr.values = true := by
  decide +kernel
theorem c1376tl_closed : every (GhostNGram.checkLocal c1376M c1376S 1) c1376tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4092) c1376tll c1376tlr (by decide +kernel) c1376tll_closed c1376tlr_closed
theorem c1376trl_closed : every (GhostNGram.checkLocal c1376M c1376S 1) c1376trl.values = true := by
  decide +kernel
theorem c1376trr_closed : every (GhostNGram.checkLocal c1376M c1376S 1) c1376trr.values = true := by
  decide +kernel
theorem c1376tr_closed : every (GhostNGram.checkLocal c1376M c1376S 1) c1376tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16190) c1376trl c1376trr (by decide +kernel) c1376trl_closed c1376trr_closed
theorem c1376t_closed : every (GhostNGram.checkLocal c1376M c1376S 1) c1376t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16333) c1376tl c1376tr (by decide +kernel) c1376tl_closed c1376tr_closed
noncomputable def c1376 : VerifiedNonhalting4 := ⟨c1376M,
  GhostNGram.check_neverHalts c1376M c1376S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1376t_closed)⟩
noncomputable def c1377M : Machine 4 := unpackMachine4 2853509217
noncomputable def c1377tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3403103c70f1f3c0ff000c3c3033c3ff0
noncomputable def c1377tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc32ff34032c0cb3cd3337ccd0f34fcd
noncomputable def c1377tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c1377tll c1377tlr
noncomputable def c1377trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccf8f3efcf8c3eccc8f32fcc833e
noncomputable def c1377trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33cfff0f00fc33fcc3300fc03330cfc3
noncomputable def c1377tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12291) c1377trl c1377trr
noncomputable def c1377t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c1377tl c1377tr
noncomputable def c1377S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1377t⟩
theorem c1377tll_closed : every (GhostNGram.checkLocal c1377M c1377S 1) c1377tll.values = true := by
  decide +kernel
theorem c1377tlr_closed : every (GhostNGram.checkLocal c1377M c1377S 1) c1377tlr.values = true := by
  decide +kernel
theorem c1377tl_closed : every (GhostNGram.checkLocal c1377M c1377S 1) c1377tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c1377tll c1377tlr (by decide +kernel) c1377tll_closed c1377tlr_closed
theorem c1377trl_closed : every (GhostNGram.checkLocal c1377M c1377S 1) c1377trl.values = true := by
  decide +kernel
theorem c1377trr_closed : every (GhostNGram.checkLocal c1377M c1377S 1) c1377trr.values = true := by
  decide +kernel
theorem c1377tr_closed : every (GhostNGram.checkLocal c1377M c1377S 1) c1377tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12291) c1377trl c1377trr (by decide +kernel) c1377trl_closed c1377trr_closed
theorem c1377t_closed : every (GhostNGram.checkLocal c1377M c1377S 1) c1377t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c1377tl c1377tr (by decide +kernel) c1377tl_closed c1377tr_closed
noncomputable def c1377 : VerifiedNonhalting4 := ⟨c1377M,
  GhostNGram.check_neverHalts c1377M c1377S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1377t_closed)⟩
noncomputable def c1378M : Machine 4 := unpackMachine4 4133509217
noncomputable def c1378tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30cdcc33700f10033700cd0c3c330f0000c030303c0c000f1
noncomputable def c1378tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30f3233cc8c332f0cc80f32c00c80332c0f34c3cdf0f370332
noncomputable def c1378tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 973) c1378tll c1378tlr
noncomputable def c1378trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3c33e0000c033ec0cf8c33effccb003e0fccb3f323fcc8303e
noncomputable def c1378trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc0cff033cf3c3fcf0cc00fcc30c33c33000c30030c30f33c3
noncomputable def c1378tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196611) c1378trl c1378trr
noncomputable def c1378t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 249650) c1378tl c1378tr
noncomputable def c1378S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1378t⟩
theorem c1378tll_closed : every (GhostNGram.checkLocal c1378M c1378S 2) c1378tll.values = true := by
  decide +kernel
theorem c1378tlr_closed : every (GhostNGram.checkLocal c1378M c1378S 2) c1378tlr.values = true := by
  decide +kernel
theorem c1378tl_closed : every (GhostNGram.checkLocal c1378M c1378S 2) c1378tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 973) c1378tll c1378tlr (by decide +kernel) c1378tll_closed c1378tlr_closed
theorem c1378trl_closed : every (GhostNGram.checkLocal c1378M c1378S 2) c1378trl.values = true := by
  decide +kernel
theorem c1378trr_closed : every (GhostNGram.checkLocal c1378M c1378S 2) c1378trr.values = true := by
  decide +kernel
theorem c1378tr_closed : every (GhostNGram.checkLocal c1378M c1378S 2) c1378tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196611) c1378trl c1378trr (by decide +kernel) c1378trl_closed c1378trr_closed
theorem c1378t_closed : every (GhostNGram.checkLocal c1378M c1378S 2) c1378t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 249650) c1378tl c1378tr (by decide +kernel) c1378tl_closed c1378tr_closed
noncomputable def c1378 : VerifiedNonhalting4 := ⟨c1378M,
  GhostNGram.check_neverHalts c1378M c1378S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1378t_closed)⟩
noncomputable def c1379M : Machine 4 := unpackMachine4 7973509217
noncomputable def c1379tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x334ccd3fc3ff003c7f3033c3c3000c0c303cc3cf0
noncomputable def c1379tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30cfcf3cfc3c03f30f0cf8f3e3f3433230f8cc3
noncomputable def c1379t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c1379tl c1379tr
noncomputable def c1379S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1379t⟩
theorem c1379tl_closed : every (GhostNGram.checkLocal c1379M c1379S 1) c1379tl.values = true := by
  decide +kernel
theorem c1379tr_closed : every (GhostNGram.checkLocal c1379M c1379S 1) c1379tr.values = true := by
  decide +kernel
theorem c1379t_closed : every (GhostNGram.checkLocal c1379M c1379S 1) c1379t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c1379tl c1379tr (by decide +kernel) c1379tl_closed c1379tr_closed
noncomputable def c1379 : VerifiedNonhalting4 := ⟨c1379M,
  GhostNGram.check_neverHalts c1379M c1379S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1379t_closed)⟩
noncomputable def c1380M : Machine 4 := unpackMachine4 15653509217
noncomputable def c1380tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3c7ff030c40f133c3cf000c0c30f0c0ff0
noncomputable def c1380tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c32cf34fcdff37ccd03370cd33343cd
noncomputable def c1380tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c1380tll c1380tlr
noncomputable def c1380trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcf833eccf8f3e00fb03eccc8f32fcc8c3e
noncomputable def c1380trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33ffff0f03fc3ffcc3c00fc03330cfc3
noncomputable def c1380tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3) c1380trl c1380trr
noncomputable def c1380t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c1380tl c1380tr
noncomputable def c1380S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1380t⟩
theorem c1380tll_closed : every (GhostNGram.checkLocal c1380M c1380S 1) c1380tll.values = true := by
  decide +kernel
theorem c1380tlr_closed : every (GhostNGram.checkLocal c1380M c1380S 1) c1380tlr.values = true := by
  decide +kernel
theorem c1380tl_closed : every (GhostNGram.checkLocal c1380M c1380S 1) c1380tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c1380tll c1380tlr (by decide +kernel) c1380tll_closed c1380tlr_closed
theorem c1380trl_closed : every (GhostNGram.checkLocal c1380M c1380S 1) c1380trl.values = true := by
  decide +kernel
theorem c1380trr_closed : every (GhostNGram.checkLocal c1380M c1380S 1) c1380trr.values = true := by
  decide +kernel
theorem c1380tr_closed : every (GhostNGram.checkLocal c1380M c1380S 1) c1380tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3) c1380trl c1380trr (by decide +kernel) c1380trl_closed c1380trr_closed
theorem c1380t_closed : every (GhostNGram.checkLocal c1380M c1380S 1) c1380t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c1380tl c1380tr (by decide +kernel) c1380tl_closed c1380tr_closed
noncomputable def c1380 : VerifiedNonhalting4 := ⟨c1380M,
  GhostNGram.check_neverHalts c1380M c1380S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1380t_closed)⟩
noncomputable def c1381M : Machine 4 := unpackMachine4 16933509217
noncomputable def c1381tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3cc83f3200f34c3cdf0f3400f10c33430f0000c0f030cc3c330cd
noncomputable def c1381tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x303ffc0ff0cf0cf3c3fcf0c033e30cf8303e3fccbff32cc0fbc33e
noncomputable def c1381t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212786) c1381tl c1381tr
noncomputable def c1381S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0x3f3f30fc300), c1381t⟩
theorem c1381tl_closed : every (GhostNGram.checkLocal c1381M c1381S 2) c1381tl.values = true := by
  decide +kernel
theorem c1381tr_closed : every (GhostNGram.checkLocal c1381M c1381S 2) c1381tr.values = true := by
  decide +kernel
theorem c1381t_closed : every (GhostNGram.checkLocal c1381M c1381S 2) c1381t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212786) c1381tl c1381tr (by decide +kernel) c1381tl_closed c1381tr_closed
noncomputable def c1381 : VerifiedNonhalting4 := ⟨c1381M,
  GhostNGram.check_neverHalts c1381M c1381S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1381t_closed)⟩
noncomputable def c1382M : Machine 4 := unpackMachine4 20773509217
noncomputable def c1382t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33ffc0ff0ff330cc3e0cf8fc30f340f13334cf000c3c303fc0332
noncomputable def c1382S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1382t⟩
theorem c1382t_closed : every (GhostNGram.checkLocal c1382M c1382S 1) c1382t.values = true := by
  decide +kernel
noncomputable def c1382 : VerifiedNonhalting4 := ⟨c1382M,
  GhostNGram.check_neverHalts c1382M c1382S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1382t_closed)⟩
noncomputable def c1383M : Machine 4 := unpackMachine4 421509257
noncomputable def c1383tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x330c3c30c0cf03030cf3c0ff000c3c3033c3ff0
noncomputable def c1383tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33373f1c0370cd03c70f1f333fccc0c43f1
noncomputable def c1383tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16140) c1383tll c1383tlr
noncomputable def c1383trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f3230f8332ccc8f32ff34c320f373cd3f37c32
noncomputable def c1383trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff0ccc3f30cfc333f8ffeccf8f3efcfbc03
noncomputable def c1383tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 830) c1383trl c1383trr
noncomputable def c1383t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c1383tl c1383tr
noncomputable def c1383S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1383t⟩
theorem c1383tll_closed : every (GhostNGram.checkLocal c1383M c1383S 1) c1383tll.values = true := by
  decide +kernel
theorem c1383tlr_closed : every (GhostNGram.checkLocal c1383M c1383S 1) c1383tlr.values = true := by
  decide +kernel
theorem c1383tl_closed : every (GhostNGram.checkLocal c1383M c1383S 1) c1383tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16140) c1383tll c1383tlr (by decide +kernel) c1383tll_closed c1383tlr_closed
theorem c1383trl_closed : every (GhostNGram.checkLocal c1383M c1383S 1) c1383trl.values = true := by
  decide +kernel
theorem c1383trr_closed : every (GhostNGram.checkLocal c1383M c1383S 1) c1383trr.values = true := by
  decide +kernel
theorem c1383tr_closed : every (GhostNGram.checkLocal c1383M c1383S 1) c1383tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 830) c1383trl c1383trr (by decide +kernel) c1383trl_closed c1383trr_closed
theorem c1383t_closed : every (GhostNGram.checkLocal c1383M c1383S 1) c1383t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c1383tl c1383tr (by decide +kernel) c1383tl_closed c1383tr_closed
noncomputable def c1383 : VerifiedNonhalting4 := ⟨c1383M,
  GhostNGram.check_neverHalts c1383M c1383S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1383t_closed)⟩
noncomputable def c1384M : Machine 4 := unpackMachine4 421509297
noncomputable def c1384tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c4ff0ffc030cfcc0cf000c3c300cc3cf0
noncomputable def c1384tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f0c0c3330c3c330f833e0f34fcd0cc8f3e
noncomputable def c1384t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c1384tl c1384tr
noncomputable def c1384S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1384t⟩
theorem c1384tl_closed : every (GhostNGram.checkLocal c1384M c1384S 1) c1384tl.values = true := by
  decide +kernel
theorem c1384tr_closed : every (GhostNGram.checkLocal c1384M c1384S 1) c1384tr.values = true := by
  decide +kernel
theorem c1384t_closed : every (GhostNGram.checkLocal c1384M c1384S 1) c1384t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c1384tl c1384tr (by decide +kernel) c1384tl_closed c1384tr_closed
noncomputable def c1384 : VerifiedNonhalting4 := ⟨c1384M,
  GhostNGram.check_neverHalts c1384M c1384S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1384t_closed)⟩
noncomputable def c1385M : Machine 4 := unpackMachine4 421509357
noncomputable def c1385tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3400d33340310c30f0c03c400c3fc3ff033c0030f0c3f30f3c0c0c
noncomputable def c1385tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fc3f30cfc3fc0fc033c0ccc33cf8c3e0cf833200c8c323cc8c03
noncomputable def c1385t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c1385tl c1385tr
noncomputable def c1385S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1385t⟩
theorem c1385tl_closed : every (GhostNGram.checkLocal c1385M c1385S 1) c1385tl.values = true := by
  decide +kernel
theorem c1385tr_closed : every (GhostNGram.checkLocal c1385M c1385S 1) c1385tr.values = true := by
  decide +kernel
theorem c1385t_closed : every (GhostNGram.checkLocal c1385M c1385S 1) c1385t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c1385tl c1385tr (by decide +kernel) c1385tl_closed c1385tr_closed
noncomputable def c1385 : VerifiedNonhalting4 := ⟨c1385M,
  GhostNGram.check_neverHalts c1385M c1385S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1385t_closed)⟩
noncomputable def c1386M : Machine 4 := unpackMachine4 421509397
noncomputable def c1386tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf13fc3ff00c30cf000c3c30fcc3cf0
noncomputable def c1386tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfc33cf8003330cc3e0f34fcd0cc833e
noncomputable def c1386t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c1386tl c1386tr
noncomputable def c1386S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1386t⟩
theorem c1386tl_closed : every (GhostNGram.checkLocal c1386M c1386S 1) c1386tl.values = true := by
  decide +kernel
theorem c1386tr_closed : every (GhostNGram.checkLocal c1386M c1386S 1) c1386tr.values = true := by
  decide +kernel
theorem c1386t_closed : every (GhostNGram.checkLocal c1386M c1386S 1) c1386t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c1386tl c1386tr (by decide +kernel) c1386tl_closed c1386tr_closed
noncomputable def c1386 : VerifiedNonhalting4 := ⟨c1386M,
  GhostNGram.check_neverHalts c1386M c1386S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1386t_closed)⟩
noncomputable def c1387M : Machine 4 := unpackMachine4 421509457
noncomputable def c1387tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf034cf13fc7c31f3f3ffc03c7c3cffc0c3cf3c0030f0c0cf03fc033c
noncomputable def c1387tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3f0fc03330fcfe3cfbf3efffbc3e0cc8c3eff37ccd0f34fcdf0c833e
noncomputable def c1387t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c1387tl c1387tr
noncomputable def c1387S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1387t⟩
theorem c1387tl_closed : every (GhostNGram.checkLocal c1387M c1387S 1) c1387tl.values = true := by
  decide +kernel
theorem c1387tr_closed : every (GhostNGram.checkLocal c1387M c1387S 1) c1387tr.values = true := by
  decide +kernel
theorem c1387t_closed : every (GhostNGram.checkLocal c1387M c1387S 1) c1387t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c1387tl c1387tr (by decide +kernel) c1387tl_closed c1387tr_closed
noncomputable def c1387 : VerifiedNonhalting4 := ⟨c1387M,
  GhostNGram.check_neverHalts c1387M c1387S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1387t_closed)⟩
noncomputable def c1388M : Machine 4 := unpackMachine4 421509597
noncomputable def c1388tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c4ff0ffc033cfcc0cf000c3c300cc3cf0
noncomputable def c1388tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfc33cf80c3330cc3e0f34fcd0cc833e
noncomputable def c1388t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c1388tl c1388tr
noncomputable def c1388S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1388t⟩
theorem c1388tl_closed : every (GhostNGram.checkLocal c1388M c1388S 1) c1388tl.values = true := by
  decide +kernel
theorem c1388tr_closed : every (GhostNGram.checkLocal c1388M c1388S 1) c1388tr.values = true := by
  decide +kernel
theorem c1388t_closed : every (GhostNGram.checkLocal c1388M c1388S 1) c1388t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c1388tl c1388tr (by decide +kernel) c1388tl_closed c1388tr_closed
noncomputable def c1388 : VerifiedNonhalting4 := ⟨c1388M,
  GhostNGram.check_neverHalts c1388M c1388S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1388t_closed)⟩
noncomputable def c1389M : Machine 4 := unpackMachine4 4453509217
noncomputable def c1389tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf3703cd3033430cdcc33730f0003c4f030000c330300c3c300f1
noncomputable def c1389tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x303c803f233cc83f32cfccb333203cc8c032000cb00320cccb0f32
noncomputable def c1389tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50125) c1389tll c1389tlr
noncomputable def c1389trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xccf0cf3c3cc00cf0c30cf0f033e30cf8303e30fc8c03e00cf83003
noncomputable def c1389trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc33f30cf33c3c3f0fcfc3f330f03c3f300fc003cc00f0cc3f0f0f
noncomputable def c1389tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15) c1389trl c1389trr
noncomputable def c1389t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197618) c1389tl c1389tr
noncomputable def c1389S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 5 3 2 0x330ccc00), c1389t⟩
theorem c1389tll_closed : every (GhostNGram.checkLocal c1389M c1389S 2) c1389tll.values = true := by
  decide +kernel
theorem c1389tlr_closed : every (GhostNGram.checkLocal c1389M c1389S 2) c1389tlr.values = true := by
  decide +kernel
theorem c1389tl_closed : every (GhostNGram.checkLocal c1389M c1389S 2) c1389tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50125) c1389tll c1389tlr (by decide +kernel) c1389tll_closed c1389tlr_closed
theorem c1389trl_closed : every (GhostNGram.checkLocal c1389M c1389S 2) c1389trl.values = true := by
  decide +kernel
theorem c1389trr_closed : every (GhostNGram.checkLocal c1389M c1389S 2) c1389trr.values = true := by
  decide +kernel
theorem c1389tr_closed : every (GhostNGram.checkLocal c1389M c1389S 2) c1389tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15) c1389trl c1389trr (by decide +kernel) c1389trl_closed c1389trr_closed
theorem c1389t_closed : every (GhostNGram.checkLocal c1389M c1389S 2) c1389t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197618) c1389tl c1389tr (by decide +kernel) c1389tl_closed c1389tr_closed
noncomputable def c1389 : VerifiedNonhalting4 := ⟨c1389M,
  GhostNGram.check_neverHalts c1389M c1389S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1389t_closed)⟩
noncomputable def c1390M : Machine 4 := unpackMachine4 8293509217
noncomputable def c1390tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccd3fc3ff003c4cf000c3c30fcc3cf0
noncomputable def c1390tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3ccc33f0c33e3f3433230f8f3e
noncomputable def c1390t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c1390tl c1390tr
noncomputable def c1390S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1390t⟩
theorem c1390tl_closed : every (GhostNGram.checkLocal c1390M c1390S 1) c1390tl.values = true := by
  decide +kernel
theorem c1390tr_closed : every (GhostNGram.checkLocal c1390M c1390S 1) c1390tr.values = true := by
  decide +kernel
theorem c1390t_closed : every (GhostNGram.checkLocal c1390M c1390S 1) c1390t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c1390tl c1390tr (by decide +kernel) c1390tl_closed c1390tr_closed
noncomputable def c1390 : VerifiedNonhalting4 := ⟨c1390M,
  GhostNGram.check_neverHalts c1390M c1390S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1390t_closed)⟩
noncomputable def c1391M : Machine 4 := unpackMachine4 22373509217
noncomputable def c1391tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccd3fc3ff003c4cf000c3c30fcc3cf0
noncomputable def c1391tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfccc33f0c33e3f3433230f8f3e
noncomputable def c1391t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c1391tl c1391tr
noncomputable def c1391S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1391t⟩
theorem c1391tl_closed : every (GhostNGram.checkLocal c1391M c1391S 1) c1391tl.values = true := by
  decide +kernel
theorem c1391tr_closed : every (GhostNGram.checkLocal c1391M c1391S 1) c1391tr.values = true := by
  decide +kernel
theorem c1391t_closed : every (GhostNGram.checkLocal c1391M c1391S 1) c1391t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c1391tl c1391tr (by decide +kernel) c1391tl_closed c1391tr_closed
noncomputable def c1391 : VerifiedNonhalting4 := ⟨c1391M,
  GhostNGram.check_neverHalts c1391M c1391S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1391t_closed)⟩
noncomputable def c1392M : Machine 4 := unpackMachine4 741509257
noncomputable def c1392tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fccffc3c0cf333cf000c3c3033c0ff0
noncomputable def c1392tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf37ccd0f370cd03c70f1c034ccd
noncomputable def c1392tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12337) c1392tll c1392tlr
noncomputable def c1392trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30f8f32fcc8332ff34c32f0cb332
noncomputable def c1392trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcfcf33fcfc33ccf8f3efcf8cf3
noncomputable def c1392tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 830) c1392trl c1392trr
noncomputable def c1392t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c1392tl c1392tr
noncomputable def c1392S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1392t⟩
theorem c1392tll_closed : every (GhostNGram.checkLocal c1392M c1392S 1) c1392tll.values = true := by
  decide +kernel
theorem c1392tlr_closed : every (GhostNGram.checkLocal c1392M c1392S 1) c1392tlr.values = true := by
  decide +kernel
theorem c1392tl_closed : every (GhostNGram.checkLocal c1392M c1392S 1) c1392tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12337) c1392tll c1392tlr (by decide +kernel) c1392tll_closed c1392tlr_closed
theorem c1392trl_closed : every (GhostNGram.checkLocal c1392M c1392S 1) c1392trl.values = true := by
  decide +kernel
theorem c1392trr_closed : every (GhostNGram.checkLocal c1392M c1392S 1) c1392trr.values = true := by
  decide +kernel
theorem c1392tr_closed : every (GhostNGram.checkLocal c1392M c1392S 1) c1392tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 830) c1392trl c1392trr (by decide +kernel) c1392trl_closed c1392trr_closed
theorem c1392t_closed : every (GhostNGram.checkLocal c1392M c1392S 1) c1392t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c1392tl c1392tr (by decide +kernel) c1392tl_closed c1392tr_closed
noncomputable def c1392 : VerifiedNonhalting4 := ⟨c1392M,
  GhostNGram.check_neverHalts c1392M c1392S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1392t_closed)⟩
noncomputable def c1393M : Machine 4 := unpackMachine4 741509277
noncomputable def c1393tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3333ff03033c0c33c3cf000c0c30f0c0ff0
noncomputable def c1393tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cdc334ccdf3370f13f33fcc03c40cd
noncomputable def c1393tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15564) c1393tll c1393tlr
noncomputable def c1393trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfbf32c0f8c3e0ccb3323f37fcdc0c8f32
noncomputable def c1393trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff333cfcf33fcf3fe3cfbf3ec3f8c33
noncomputable def c1393tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13118) c1393trl c1393trr
noncomputable def c1393t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13261) c1393tl c1393tr
noncomputable def c1393S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1393t⟩
theorem c1393tll_closed : every (GhostNGram.checkLocal c1393M c1393S 1) c1393tll.values = true := by
  decide +kernel
theorem c1393tlr_closed : every (GhostNGram.checkLocal c1393M c1393S 1) c1393tlr.values = true := by
  decide +kernel
theorem c1393tl_closed : every (GhostNGram.checkLocal c1393M c1393S 1) c1393tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15564) c1393tll c1393tlr (by decide +kernel) c1393tll_closed c1393tlr_closed
theorem c1393trl_closed : every (GhostNGram.checkLocal c1393M c1393S 1) c1393trl.values = true := by
  decide +kernel
theorem c1393trr_closed : every (GhostNGram.checkLocal c1393M c1393S 1) c1393trr.values = true := by
  decide +kernel
theorem c1393tr_closed : every (GhostNGram.checkLocal c1393M c1393S 1) c1393tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13118) c1393trl c1393trr (by decide +kernel) c1393trl_closed c1393trr_closed
theorem c1393t_closed : every (GhostNGram.checkLocal c1393M c1393S 1) c1393t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13261) c1393tl c1393tr (by decide +kernel) c1393tl_closed c1393tr_closed
noncomputable def c1393 : VerifiedNonhalting4 := ⟨c1393M,
  GhostNGram.check_neverHalts c1393M c1393S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1393t_closed)⟩
noncomputable def c1394M : Machine 4 := unpackMachine4 741509457
noncomputable def c1394tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c0d3337c31f3f3ffc03c4ff0ffc0cf000c3c30f3c3c3c
noncomputable def c1394tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcf33fcff3e0cf8f3ef0cc33230fbfcd0f34fcdf0cbc3e
noncomputable def c1394t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c1394tl c1394tr
noncomputable def c1394S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1394t⟩
theorem c1394tl_closed : every (GhostNGram.checkLocal c1394M c1394S 1) c1394tl.values = true := by
  decide +kernel
theorem c1394tr_closed : every (GhostNGram.checkLocal c1394M c1394S 1) c1394tr.values = true := by
  decide +kernel
theorem c1394t_closed : every (GhostNGram.checkLocal c1394M c1394S 1) c1394t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c1394tl c1394tr (by decide +kernel) c1394tl_closed c1394tr_closed
noncomputable def c1394 : VerifiedNonhalting4 := ⟨c1394M,
  GhostNGram.check_neverHalts c1394M c1394S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1394t_closed)⟩
noncomputable def c1395M : Machine 4 := unpackMachine4 741509477
noncomputable def c1395tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ccd0f340f1f3f3ffc3334ff0ffc0cf000c3c30f3c3c3c
noncomputable def c1395tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcf33fcfffefcfbcfef0cfc3e0cf8332ff37c3230f8f3e
noncomputable def c1395t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c1395tl c1395tr
noncomputable def c1395S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1395t⟩
theorem c1395tl_closed : every (GhostNGram.checkLocal c1395M c1395S 1) c1395tl.values = true := by
  decide +kernel
theorem c1395tr_closed : every (GhostNGram.checkLocal c1395M c1395S 1) c1395tr.values = true := by
  decide +kernel
theorem c1395t_closed : every (GhostNGram.checkLocal c1395M c1395S 1) c1395t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c1395tl c1395tr (by decide +kernel) c1395tl_closed c1395tr_closed
noncomputable def c1395 : VerifiedNonhalting4 := ⟨c1395M,
  GhostNGram.check_neverHalts c1395M c1395S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1395t_closed)⟩
noncomputable def c1396M : Machine 4 := unpackMachine4 805509217
noncomputable def c1396tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccdffc00f1f037cf000c3c3033c0ff0
noncomputable def c1396tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff30cf8f3e33cc3320f34fcdff34c3e
noncomputable def c1396t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c1396tl c1396tr
noncomputable def c1396S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1396t⟩
theorem c1396tl_closed : every (GhostNGram.checkLocal c1396M c1396S 1) c1396tl.values = true := by
  decide +kernel
theorem c1396tr_closed : every (GhostNGram.checkLocal c1396M c1396S 1) c1396tr.values = true := by
  decide +kernel
theorem c1396t_closed : every (GhostNGram.checkLocal c1396M c1396S 1) c1396t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c1396tl c1396tr (by decide +kernel) c1396tl_closed c1396tr_closed
noncomputable def c1396 : VerifiedNonhalting4 := ⟨c1396M,
  GhostNGram.check_neverHalts c1396M c1396S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1396t_closed)⟩
noncomputable def c1397M : Machine 4 := unpackMachine4 869509237
noncomputable def c1397tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf033ff0003300c33c3cf000c3030f0c0ff0
noncomputable def c1397tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33370f133c7cf1cf33fccc333ccc0f300f1
noncomputable def c1397tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 204) c1397tll c1397tlr
noncomputable def c1397trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0f8f32fcc8c3eff343320f373cd3f37332
noncomputable def c1397trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff333cfcf33fcfcfeccf8f3efcfbffe
noncomputable def c1397tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 830) c1397trl c1397trr
noncomputable def c1397t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c1397tl c1397tr
noncomputable def c1397S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1397t⟩
theorem c1397tll_closed : every (GhostNGram.checkLocal c1397M c1397S 1) c1397tll.values = true := by
  decide +kernel
theorem c1397tlr_closed : every (GhostNGram.checkLocal c1397M c1397S 1) c1397tlr.values = true := by
  decide +kernel
theorem c1397tl_closed : every (GhostNGram.checkLocal c1397M c1397S 1) c1397tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 204) c1397tll c1397tlr (by decide +kernel) c1397tll_closed c1397tlr_closed
theorem c1397trl_closed : every (GhostNGram.checkLocal c1397M c1397S 1) c1397trl.values = true := by
  decide +kernel
theorem c1397trr_closed : every (GhostNGram.checkLocal c1397M c1397S 1) c1397trr.values = true := by
  decide +kernel
theorem c1397tr_closed : every (GhostNGram.checkLocal c1397M c1397S 1) c1397tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 830) c1397trl c1397trr (by decide +kernel) c1397trl_closed c1397trr_closed
theorem c1397t_closed : every (GhostNGram.checkLocal c1397M c1397S 1) c1397t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c1397tl c1397tr (by decide +kernel) c1397tl_closed c1397tr_closed
noncomputable def c1397 : VerifiedNonhalting4 := ⟨c1397M,
  GhostNGram.check_neverHalts c1397M c1397S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1397t_closed)⟩
noncomputable def c1398M : Machine 4 := unpackMachine4 869509257
noncomputable def c1398tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fccffc3c0cf333cf000c3c3033c0ff0
noncomputable def c1398tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcdf3343cdcf370cd03c70f1c034ccd
noncomputable def c1398tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12337) c1398tll c1398tlr
noncomputable def c1398trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33efcc8c3ef0fb33230cbc320cc8f32
noncomputable def c1398trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff333cfcf33fcfffe3cfbf3ef3fbc33
noncomputable def c1398tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13118) c1398trl c1398trr
noncomputable def c1398t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16333) c1398tl c1398tr
noncomputable def c1398S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1398t⟩
theorem c1398tll_closed : every (GhostNGram.checkLocal c1398M c1398S 1) c1398tll.values = true := by
  decide +kernel
theorem c1398tlr_closed : every (GhostNGram.checkLocal c1398M c1398S 1) c1398tlr.values = true := by
  decide +kernel
theorem c1398tl_closed : every (GhostNGram.checkLocal c1398M c1398S 1) c1398tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12337) c1398tll c1398tlr (by decide +kernel) c1398tll_closed c1398tlr_closed
theorem c1398trl_closed : every (GhostNGram.checkLocal c1398M c1398S 1) c1398trl.values = true := by
  decide +kernel
theorem c1398trr_closed : every (GhostNGram.checkLocal c1398M c1398S 1) c1398trr.values = true := by
  decide +kernel
theorem c1398tr_closed : every (GhostNGram.checkLocal c1398M c1398S 1) c1398tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13118) c1398trl c1398trr (by decide +kernel) c1398trl_closed c1398trr_closed
theorem c1398t_closed : every (GhostNGram.checkLocal c1398M c1398S 1) c1398t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16333) c1398tl c1398tr (by decide +kernel) c1398tl_closed c1398tr_closed
noncomputable def c1398 : VerifiedNonhalting4 := ⟨c1398M,
  GhostNGram.check_neverHalts c1398M c1398S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1398t_closed)⟩
noncomputable def c1399M : Machine 4 := unpackMachine4 869509277
noncomputable def c1399tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcccf333ff03033c0c33c3cf000c0c30f0c0ff0
noncomputable def c1399tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfcdff37ccd0f373cd03370cdff300f1c3c4ccd
noncomputable def c1399tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4044) c1399tll c1399tlr
noncomputable def c1399trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x333e3cf8c3ef0f833e3ccbf32f0c8332cccb03e
noncomputable def c1399trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffcccf3f3ccff3fff8c33c3fbcfecffbc33
noncomputable def c1399tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16190) c1399trl c1399trr
noncomputable def c1399t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c1399tl c1399tr
noncomputable def c1399S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1399t⟩
theorem c1399tll_closed : every (GhostNGram.checkLocal c1399M c1399S 1) c1399tll.values = true := by
  decide +kernel
theorem c1399tlr_closed : every (GhostNGram.checkLocal c1399M c1399S 1) c1399tlr.values = true := by
  decide +kernel
theorem c1399tl_closed : every (GhostNGram.checkLocal c1399M c1399S 1) c1399tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4044) c1399tll c1399tlr (by decide +kernel) c1399tll_closed c1399tlr_closed
theorem c1399trl_closed : every (GhostNGram.checkLocal c1399M c1399S 1) c1399trl.values = true := by
  decide +kernel
theorem c1399trr_closed : every (GhostNGram.checkLocal c1399M c1399S 1) c1399trr.values = true := by
  decide +kernel
theorem c1399tr_closed : every (GhostNGram.checkLocal c1399M c1399S 1) c1399tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16190) c1399trl c1399trr (by decide +kernel) c1399trl_closed c1399trr_closed
theorem c1399t_closed : every (GhostNGram.checkLocal c1399M c1399S 1) c1399t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c1399tl c1399tr (by decide +kernel) c1399tl_closed c1399tr_closed
noncomputable def c1399 : VerifiedNonhalting4 := ⟨c1399M,
  GhostNGram.check_neverHalts c1399M c1399S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1399t_closed)⟩
noncomputable def c1400M : Machine 4 := unpackMachine4 869509297
noncomputable def c1400tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcc0cbf032cc33403cdf0f37f00c003c430f0000c0f030cc3c030cd
noncomputable def c1400tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcfcff3f3f00ccf033fc0cfc33e3c3f8303e3fccbff3200cfbf0fe
noncomputable def c1400t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3890) c1400tl c1400tr
noncomputable def c1400S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0xfcfcc3f00), c1400t⟩
theorem c1400tl_closed : every (GhostNGram.checkLocal c1400M c1400S 2) c1400tl.values = true := by
  decide +kernel
theorem c1400tr_closed : every (GhostNGram.checkLocal c1400M c1400S 2) c1400tr.values = true := by
  decide +kernel
theorem c1400t_closed : every (GhostNGram.checkLocal c1400M c1400S 2) c1400t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3890) c1400tl c1400tr (by decide +kernel) c1400tl_closed c1400tr_closed
noncomputable def c1400 : VerifiedNonhalting4 := ⟨c1400M,
  GhostNGram.check_neverHalts c1400M c1400S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1400t_closed)⟩
noncomputable def c1401M : Machine 4 := unpackMachine4 869509337
noncomputable def c1401tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf1f333fcc3c30c0cf033f0cffc3cf03fc3f3000c3c3033c000c
noncomputable def c1401tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33ccff3f3f8f3efcfbffef0f833230f8fcdf3343cdff3433e
noncomputable def c1401t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c1401tl c1401tr
noncomputable def c1401S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1401t⟩
theorem c1401tl_closed : every (GhostNGram.checkLocal c1401M c1401S 1) c1401tl.values = true := by
  decide +kernel
theorem c1401tr_closed : every (GhostNGram.checkLocal c1401M c1401S 1) c1401tr.values = true := by
  decide +kernel
theorem c1401t_closed : every (GhostNGram.checkLocal c1401M c1401S 1) c1401t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c1401tl c1401tr (by decide +kernel) c1401tl_closed c1401tr_closed
noncomputable def c1401 : VerifiedNonhalting4 := ⟨c1401M,
  GhostNGram.check_neverHalts c1401M c1401S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1401t_closed)⟩
noncomputable def c1402M : Machine 4 := unpackMachine4 869509357
noncomputable def c1402tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc0cf0f3c0f3000c0c30f0c3f30
noncomputable def c1402tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c34c0df037fccf033f0cf3300f1
noncomputable def c1402tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16368) c1402tll c1402tlr
noncomputable def c1402trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfbfcd0cc83cd0334ccdf334fcd
noncomputable def c1402trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcfffe33cff3ef0f833e3cfbcfe
noncomputable def c1402tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c1402trl c1402trr
noncomputable def c1402t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16141) c1402tl c1402tr
noncomputable def c1402S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1402t⟩
theorem c1402tll_closed : every (GhostNGram.checkLocal c1402M c1402S 1) c1402tll.values = true := by
  decide +kernel
theorem c1402tlr_closed : every (GhostNGram.checkLocal c1402M c1402S 1) c1402tlr.values = true := by
  decide +kernel
theorem c1402tl_closed : every (GhostNGram.checkLocal c1402M c1402S 1) c1402tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16368) c1402tll c1402tlr (by decide +kernel) c1402tll_closed c1402tlr_closed
theorem c1402trl_closed : every (GhostNGram.checkLocal c1402M c1402S 1) c1402trl.values = true := by
  decide +kernel
theorem c1402trr_closed : every (GhostNGram.checkLocal c1402M c1402S 1) c1402trr.values = true := by
  decide +kernel
theorem c1402tr_closed : every (GhostNGram.checkLocal c1402M c1402S 1) c1402tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c1402trl c1402trr (by decide +kernel) c1402trl_closed c1402trr_closed
theorem c1402t_closed : every (GhostNGram.checkLocal c1402M c1402S 1) c1402t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16141) c1402tl c1402tr (by decide +kernel) c1402tl_closed c1402tr_closed
noncomputable def c1402 : VerifiedNonhalting4 := ⟨c1402M,
  GhostNGram.check_neverHalts c1402M c1402S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1402t_closed)⟩
noncomputable def c1403M : Machine 4 := unpackMachine4 869509377
noncomputable def c1403tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3337ccdf333fcc03c4ff0ffc0cf000c3c30f3c3c0c
noncomputable def c1403tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ccff3fcfbcfefffbc3e0cf83323f37fcd30f8f3e
noncomputable def c1403t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c1403tl c1403tr
noncomputable def c1403S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1403t⟩
theorem c1403tl_closed : every (GhostNGram.checkLocal c1403M c1403S 1) c1403tl.values = true := by
  decide +kernel
theorem c1403tr_closed : every (GhostNGram.checkLocal c1403M c1403S 1) c1403tr.values = true := by
  decide +kernel
theorem c1403t_closed : every (GhostNGram.checkLocal c1403M c1403S 1) c1403t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c1403tl c1403tr (by decide +kernel) c1403tl_closed c1403tr_closed
noncomputable def c1403 : VerifiedNonhalting4 := ⟨c1403M,
  GhostNGram.check_neverHalts c1403M c1403S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1403t_closed)⟩
noncomputable def c1404M : Machine 4 := unpackMachine4 869509437
noncomputable def c1404tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3337ccdf3f3ffc03c4ff0ffc0cf000c3c30f3c3c3c
noncomputable def c1404tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ccff3fcfbcfefffbc3e0cf83323f37fcd30f8f3e
noncomputable def c1404t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c1404tl c1404tr
noncomputable def c1404S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1404t⟩
theorem c1404tl_closed : every (GhostNGram.checkLocal c1404M c1404S 1) c1404tl.values = true := by
  decide +kernel
theorem c1404tr_closed : every (GhostNGram.checkLocal c1404M c1404S 1) c1404tr.values = true := by
  decide +kernel
theorem c1404t_closed : every (GhostNGram.checkLocal c1404M c1404S 1) c1404t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c1404tl c1404tr (by decide +kernel) c1404tl_closed c1404tr_closed
noncomputable def c1404 : VerifiedNonhalting4 := ⟨c1404M,
  GhostNGram.check_neverHalts c1404M c1404S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1404t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part175
