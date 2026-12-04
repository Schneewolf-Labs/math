import SchneewolfMath.BusyBeaver.BB4Partition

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
