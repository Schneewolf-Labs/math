import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part196
noncomputable def c1162M : Machine 4 := unpackMachine4 4879047337
noncomputable def c1162tlll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 8 0x64e2802507dc0e29c0002556848e2802507dc128ce009355280000000000c00e29c0002501c00738000954a198ce00935528
noncomputable def c1162tllr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 8 0x6528c935584e404a324d561394928c935584e4e64e2507d72901238941f5ca5248e2507d72965238941f5ca4000700956139
noncomputable def c1162tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 50433) c1162tlll c1162tllr
noncomputable def c1162tlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 5 16 0x3994907d78ce9249241f5e33a6524907d78ce8001241f5e33a65238956164a8e64e2558592a0124907d78ce8048e2558592a0000095614878e29c00001a260000000c51c09238a0095617164e28025585c4e29c000007020073800002839248e2558592a
noncomputable def c1162tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 253313494114617) c1162tll c1162tlr
noncomputable def c1162trl : GhostNGram.LocalTree 4 := unpackTree4 3 6 5 16 0x1ce280000240d93993558528e29c1c0000240ce6523558528e49248d5614a3994923558528e48e64d5614a3800123558528e4a338025029f998ce00940a7e49238024d2959939941f5e33a0123800092958e64e00024a5665238024d295804923558528e
noncomputable def c1162trr : GhostNGram.LocalTree 4 := unpackTree4 3 6 5 16 0x3994893553a1d249224d54e876524893553a1d939900954e870004802553a1d239900954e870124893553a1d94a32507ce5f0128c941f397d24a32507ce5f48e28000970dc00070000ce1748e280000709d938a00001c278ce280009350ce6632507ce5f
noncomputable def c1162tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 183730110990595) c1162trl c1162trr
noncomputable def c1162t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 320616120312634) c1162tl c1162tr
noncomputable def c1162S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 6 0x2507c93550095402500093400090000c0000), (unpackWindows 23 3 6 0xe6636528d24a30128ce29c64e6523993994994924924804920004998ce4a338e64e65239248e0123801ce64e29238a0001c0000), c1162t⟩
theorem c1162tlll_closed : every (GhostNGram.checkLocal c1162M c1162S 2) c1162tlll.values = true := by
  decide +kernel
theorem c1162tllr_closed : every (GhostNGram.checkLocal c1162M c1162S 2) c1162tllr.values = true := by
  decide +kernel
theorem c1162tll_closed : every (GhostNGram.checkLocal c1162M c1162S 2) c1162tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 50433) c1162tlll c1162tllr (by decide +kernel) c1162tlll_closed c1162tllr_closed
theorem c1162tlr_closed : every (GhostNGram.checkLocal c1162M c1162S 2) c1162tlr.values = true := by
  decide +kernel
theorem c1162tl_closed : every (GhostNGram.checkLocal c1162M c1162S 2) c1162tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 253313494114617) c1162tll c1162tlr (by decide +kernel) c1162tll_closed c1162tlr_closed
theorem c1162trl_closed : every (GhostNGram.checkLocal c1162M c1162S 2) c1162trl.values = true := by
  decide +kernel
theorem c1162trr_closed : every (GhostNGram.checkLocal c1162M c1162S 2) c1162trr.values = true := by
  decide +kernel
theorem c1162tr_closed : every (GhostNGram.checkLocal c1162M c1162S 2) c1162tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 183730110990595) c1162trl c1162trr (by decide +kernel) c1162trl_closed c1162trr_closed
theorem c1162t_closed : every (GhostNGram.checkLocal c1162M c1162S 2) c1162t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 320616120312634) c1162tl c1162tr (by decide +kernel) c1162tl_closed c1162tr_closed
noncomputable def c1162 : VerifiedNonhalting4 := ⟨c1162M,
  GhostNGram.check_neverHalts c1162M c1162S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1162t_closed)⟩
noncomputable def c1163M : Machine 4 := unpackMachine4 4879047357
noncomputable def c1163tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfc40f1c3c4f310cc7331fcc43cc03330cc0fc003003c30f0cfc33cc
noncomputable def c1163tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc03bff2003b3f2f3c83f23fcb0f2ccc80f2c0c8ff1ffc40320cc8cf2
noncomputable def c1163tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13297) c1163tll c1163tlr
noncomputable def c1163trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcc0f333cc33300ccc333cccfce0f3b3ce333b30e033b0cef33bfce
noncomputable def c1163trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff3f3cf3f3fccfc33cccf0f3ff0fcc3cf0ff03c00fc03cc0f0c3c0cf
noncomputable def c1163tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4083) c1163trl c1163trr
noncomputable def c1163t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 782) c1163tl c1163tr
noncomputable def c1163S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c1163t⟩
theorem c1163tll_closed : every (GhostNGram.checkLocal c1163M c1163S 1) c1163tll.values = true := by
  decide +kernel
theorem c1163tlr_closed : every (GhostNGram.checkLocal c1163M c1163S 1) c1163tlr.values = true := by
  decide +kernel
theorem c1163tl_closed : every (GhostNGram.checkLocal c1163M c1163S 1) c1163tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13297) c1163tll c1163tlr (by decide +kernel) c1163tll_closed c1163tlr_closed
theorem c1163trl_closed : every (GhostNGram.checkLocal c1163M c1163S 1) c1163trl.values = true := by
  decide +kernel
theorem c1163trr_closed : every (GhostNGram.checkLocal c1163M c1163S 1) c1163trr.values = true := by
  decide +kernel
theorem c1163tr_closed : every (GhostNGram.checkLocal c1163M c1163S 1) c1163tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4083) c1163trl c1163trr (by decide +kernel) c1163trl_closed c1163trr_closed
theorem c1163t_closed : every (GhostNGram.checkLocal c1163M c1163S 1) c1163t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 782) c1163tl c1163tr (by decide +kernel) c1163tl_closed c1163tr_closed
noncomputable def c1163 : VerifiedNonhalting4 := ⟨c1163M,
  GhostNGram.check_neverHalts c1163M c1163S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1163t_closed)⟩
noncomputable def c1164M : Machine 4 := unpackMachine4 4879047377
noncomputable def c1164tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x49c96c2ea8077000050e00009aee4780000065382000e04d76e5cac00003820000d6c0e0800935ad8740000d6b61724e5012d87401dc0026aa0000000018072b0002607000035ad81c049c96b61700000003281
noncomputable def c1164tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x2404d5dbc00bb5ad6c304bad6b5b0c12ea5ad6c3000e96b5b0c00ba5ad6c3000ed6b5b0dcae80096c3000e000dc5e4e50000c27560e000120c00035b0bca049c002555a4e50130ee23b94000120e4eb812d6c3
noncomputable def c1164t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2472218298) c1164tl c1164tr
noncomputable def c1164S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x4d5ad6a5ad025a00240018000), (unpackWindows 7 3 5 0xe560009024e01dd27280038000), c1164t⟩
theorem c1164tl_closed : every (GhostNGram.checkLocal c1164M c1164S 2) c1164tl.values = true := by
  decide +kernel
theorem c1164tr_closed : every (GhostNGram.checkLocal c1164M c1164S 2) c1164tr.values = true := by
  decide +kernel
theorem c1164t_closed : every (GhostNGram.checkLocal c1164M c1164S 2) c1164t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2472218298) c1164tl c1164tr (by decide +kernel) c1164tl_closed c1164tr_closed
noncomputable def c1164 : VerifiedNonhalting4 := ⟨c1164M,
  GhostNGram.check_neverHalts c1164M c1164S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1164t_closed)⟩
noncomputable def c1165M : Machine 4 := unpackMachine4 4879047397
noncomputable def c1165tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x943b5db90000000ca040038135db972b1d8760d1cac261d834c37098760d30dc761d834049dd876aa0127261daa805dc9876aa30dc000981c00000000601cac000981c01dc0026aa0177761daa8
noncomputable def c1165tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x49c0025558127261d556c371d875b0b0dc261d6c272b1d875b0800076bbbcac3700025b0800026bb91e72b00025b08000006538272b00000e0b0dc000038201dc0001439cac261d6c2
noncomputable def c1165tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3158007225) c1165tll c1165tlr
noncomputable def c1165trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x561a04c3b8db868130ee3939404c3b8d5868000c276e1a000309eee50130ee3000e000dc5db8380004833b94000120c00076bb95e049dd875558177761d556560e000120e4e50000c27
noncomputable def c1165trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x561b0ec31ddb86c3b0c7793950ec31dd5868130c776e1a04c31deee543b0c77939404c31dc00943b576f002f0ed5dbdb86c3b0ee3bb950ec3b8d586c3b0ee3002404d5dbeee50130c77
noncomputable def c1165tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2535443861219) c1165trl c1165trr
noncomputable def c1165t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 100703262038) c1165tl c1165tr
noncomputable def c1165S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x761d4c3b0ed409ac3b0026000240018000), (unpackWindows 13 3 5 0x61b872b0005c00902ee049c03b9b86ab0dbb9527280038000), c1165t⟩
theorem c1165tll_closed : every (GhostNGram.checkLocal c1165M c1165S 2) c1165tll.values = true := by
  decide +kernel
theorem c1165tlr_closed : every (GhostNGram.checkLocal c1165M c1165S 2) c1165tlr.values = true := by
  decide +kernel
theorem c1165tl_closed : every (GhostNGram.checkLocal c1165M c1165S 2) c1165tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3158007225) c1165tll c1165tlr (by decide +kernel) c1165tll_closed c1165tlr_closed
theorem c1165trl_closed : every (GhostNGram.checkLocal c1165M c1165S 2) c1165trl.values = true := by
  decide +kernel
theorem c1165trr_closed : every (GhostNGram.checkLocal c1165M c1165S 2) c1165trr.values = true := by
  decide +kernel
theorem c1165tr_closed : every (GhostNGram.checkLocal c1165M c1165S 2) c1165tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2535443861219) c1165trl c1165trr (by decide +kernel) c1165trl_closed c1165trr_closed
theorem c1165t_closed : every (GhostNGram.checkLocal c1165M c1165S 2) c1165t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 100703262038) c1165tl c1165tr (by decide +kernel) c1165tl_closed c1165tr_closed
noncomputable def c1165 : VerifiedNonhalting4 := ⟨c1165M,
  GhostNGram.check_neverHalts c1165M c1165S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1165t_closed)⟩
noncomputable def c1166M : Machine 4 := unpackMachine4 4879047497
noncomputable def c1166tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f103c70f10fc40fc00c00f0c3c30fc
noncomputable def c1166tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x38ff2ffc83f2ffc4032c0cb3f2
noncomputable def c1166tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c1166tll c1166tlr
noncomputable def c1166trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfff3803330cf3ce033b0ce0f38fce
noncomputable def c1166trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3f3cf3f3fccf033f0cf333c3cf
noncomputable def c1166tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3087) c1166trl c1166trr
noncomputable def c1166t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12302) c1166tl c1166tr
noncomputable def c1166S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1166t⟩
theorem c1166tll_closed : every (GhostNGram.checkLocal c1166M c1166S 1) c1166tll.values = true := by
  decide +kernel
theorem c1166tlr_closed : every (GhostNGram.checkLocal c1166M c1166S 1) c1166tlr.values = true := by
  decide +kernel
theorem c1166tl_closed : every (GhostNGram.checkLocal c1166M c1166S 1) c1166tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c1166tll c1166tlr (by decide +kernel) c1166tll_closed c1166tlr_closed
theorem c1166trl_closed : every (GhostNGram.checkLocal c1166M c1166S 1) c1166trl.values = true := by
  decide +kernel
theorem c1166trr_closed : every (GhostNGram.checkLocal c1166M c1166S 1) c1166trr.values = true := by
  decide +kernel
theorem c1166tr_closed : every (GhostNGram.checkLocal c1166M c1166S 1) c1166tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3087) c1166trl c1166trr (by decide +kernel) c1166trl_closed c1166trr_closed
theorem c1166t_closed : every (GhostNGram.checkLocal c1166M c1166S 1) c1166t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12302) c1166tl c1166tr (by decide +kernel) c1166tl_closed c1166tr_closed
noncomputable def c1166 : VerifiedNonhalting4 := ⟨c1166M,
  GhostNGram.check_neverHalts c1166M c1166S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1166t_closed)⟩
noncomputable def c1167M : Machine 4 := unpackMachine4 4879047537
noncomputable def c1167tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3f303f030fc3c3f0303c3c0f0000c000f0c03c003f0
noncomputable def c1167tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfcfc433f1ccfc4f3f1c0fc4c3f1003c700f100fc7c3f1
noncomputable def c1167tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196860) c1167tlll c1167tllr
noncomputable def c1167tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc0fcbfff1000c803f20ffc73ff1c3fc4cff1f3fc4fff1
noncomputable def c1167tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3fff20ffcb3ff23ffc8cff2f0fc80ff2c3fcbcff2
noncomputable def c1167tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50162) c1167tlrl c1167tlrr
noncomputable def c1167tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4081) c1167tll c1167tlr
noncomputable def c1167trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3f3b03ce30f3bc3ce3033bc0ce3003800cec033803ce
noncomputable def c1167trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c0033c00cc3033cff38ffce33f3bcfce0ff3bffce
noncomputable def c1167trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 200654) c1167trll c1167trlr
noncomputable def c1167trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xccf3cc3cff0f3c33cfcc33c03cf0033f00cf0c33f03cf
noncomputable def c1167trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3ffcf0ff3f3fcf3ff3ccfcffcf3c0fcfc3f3fcfcf
noncomputable def c1167trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62415) c1167trrl c1167trrr
noncomputable def c1167tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196623) c1167trl c1167trr
noncomputable def c1167t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 14) c1167tl c1167tr
noncomputable def c1167S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1167t⟩
theorem c1167tlll_closed : every (GhostNGram.checkLocal c1167M c1167S 2) c1167tlll.values = true := by
  decide +kernel
theorem c1167tllr_closed : every (GhostNGram.checkLocal c1167M c1167S 2) c1167tllr.values = true := by
  decide +kernel
theorem c1167tll_closed : every (GhostNGram.checkLocal c1167M c1167S 2) c1167tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196860) c1167tlll c1167tllr (by decide +kernel) c1167tlll_closed c1167tllr_closed
theorem c1167tlrl_closed : every (GhostNGram.checkLocal c1167M c1167S 2) c1167tlrl.values = true := by
  decide +kernel
theorem c1167tlrr_closed : every (GhostNGram.checkLocal c1167M c1167S 2) c1167tlrr.values = true := by
  decide +kernel
theorem c1167tlr_closed : every (GhostNGram.checkLocal c1167M c1167S 2) c1167tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50162) c1167tlrl c1167tlrr (by decide +kernel) c1167tlrl_closed c1167tlrr_closed
theorem c1167tl_closed : every (GhostNGram.checkLocal c1167M c1167S 2) c1167tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4081) c1167tll c1167tlr (by decide +kernel) c1167tll_closed c1167tlr_closed
theorem c1167trll_closed : every (GhostNGram.checkLocal c1167M c1167S 2) c1167trll.values = true := by
  decide +kernel
theorem c1167trlr_closed : every (GhostNGram.checkLocal c1167M c1167S 2) c1167trlr.values = true := by
  decide +kernel
theorem c1167trl_closed : every (GhostNGram.checkLocal c1167M c1167S 2) c1167trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 200654) c1167trll c1167trlr (by decide +kernel) c1167trll_closed c1167trlr_closed
theorem c1167trrl_closed : every (GhostNGram.checkLocal c1167M c1167S 2) c1167trrl.values = true := by
  decide +kernel
theorem c1167trrr_closed : every (GhostNGram.checkLocal c1167M c1167S 2) c1167trrr.values = true := by
  decide +kernel
theorem c1167trr_closed : every (GhostNGram.checkLocal c1167M c1167S 2) c1167trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62415) c1167trrl c1167trrr (by decide +kernel) c1167trrl_closed c1167trrr_closed
theorem c1167tr_closed : every (GhostNGram.checkLocal c1167M c1167S 2) c1167tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196623) c1167trl c1167trr (by decide +kernel) c1167trl_closed c1167trr_closed
theorem c1167t_closed : every (GhostNGram.checkLocal c1167M c1167S 2) c1167t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 14) c1167tl c1167tr (by decide +kernel) c1167tl_closed c1167tr_closed
noncomputable def c1167 : VerifiedNonhalting4 := ⟨c1167M,
  GhostNGram.check_neverHalts c1167M c1167S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1167t_closed)⟩
noncomputable def c1168M : Machine 4 := unpackMachine4 4879047557
noncomputable def c1168tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc40f1c3c40fc00c00f0c3c30fc
noncomputable def c1168tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x38ff2ffc83f23fc7ff100cb3f2
noncomputable def c1168tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13297) c1168tll c1168tlr
noncomputable def c1168trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30cffce00cf3ce033b0ce0f38fce
noncomputable def c1168trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3f3cf3f3fccf033f0cf333c3cf
noncomputable def c1168tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15) c1168trl c1168trr
noncomputable def c1168t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12302) c1168tl c1168tr
noncomputable def c1168S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1168t⟩
theorem c1168tll_closed : every (GhostNGram.checkLocal c1168M c1168S 1) c1168tll.values = true := by
  decide +kernel
theorem c1168tlr_closed : every (GhostNGram.checkLocal c1168M c1168S 1) c1168tlr.values = true := by
  decide +kernel
theorem c1168tl_closed : every (GhostNGram.checkLocal c1168M c1168S 1) c1168tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13297) c1168tll c1168tlr (by decide +kernel) c1168tll_closed c1168tlr_closed
theorem c1168trl_closed : every (GhostNGram.checkLocal c1168M c1168S 1) c1168trl.values = true := by
  decide +kernel
theorem c1168trr_closed : every (GhostNGram.checkLocal c1168M c1168S 1) c1168trr.values = true := by
  decide +kernel
theorem c1168tr_closed : every (GhostNGram.checkLocal c1168M c1168S 1) c1168tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15) c1168trl c1168trr (by decide +kernel) c1168trl_closed c1168trr_closed
theorem c1168t_closed : every (GhostNGram.checkLocal c1168M c1168S 1) c1168t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12302) c1168tl c1168tr (by decide +kernel) c1168tl_closed c1168tr_closed
noncomputable def c1168 : VerifiedNonhalting4 := ⟨c1168M,
  GhostNGram.check_neverHalts c1168M c1168S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1168t_closed)⟩
noncomputable def c1169M : Machine 4 := unpackMachine4 4879047577
noncomputable def c1169tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc40f1c3c40fc00c00f0c3c30fc
noncomputable def c1169tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x38ff2ffc83f23fc7ff100cb3f2
noncomputable def c1169tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13297) c1169tll c1169tlr
noncomputable def c1169trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30cffce00cf3ce033b0ce0f38fce
noncomputable def c1169trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3f3cf3f3fccf033f0cf333c3cf
noncomputable def c1169tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15) c1169trl c1169trr
noncomputable def c1169t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12302) c1169tl c1169tr
noncomputable def c1169S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1169t⟩
theorem c1169tll_closed : every (GhostNGram.checkLocal c1169M c1169S 1) c1169tll.values = true := by
  decide +kernel
theorem c1169tlr_closed : every (GhostNGram.checkLocal c1169M c1169S 1) c1169tlr.values = true := by
  decide +kernel
theorem c1169tl_closed : every (GhostNGram.checkLocal c1169M c1169S 1) c1169tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13297) c1169tll c1169tlr (by decide +kernel) c1169tll_closed c1169tlr_closed
theorem c1169trl_closed : every (GhostNGram.checkLocal c1169M c1169S 1) c1169trl.values = true := by
  decide +kernel
theorem c1169trr_closed : every (GhostNGram.checkLocal c1169M c1169S 1) c1169trr.values = true := by
  decide +kernel
theorem c1169tr_closed : every (GhostNGram.checkLocal c1169M c1169S 1) c1169tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15) c1169trl c1169trr (by decide +kernel) c1169trl_closed c1169trr_closed
theorem c1169t_closed : every (GhostNGram.checkLocal c1169M c1169S 1) c1169t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12302) c1169tl c1169tr (by decide +kernel) c1169tl_closed c1169tr_closed
noncomputable def c1169 : VerifiedNonhalting4 := ⟨c1169M,
  GhostNGram.check_neverHalts c1169M c1169S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1169t_closed)⟩
noncomputable def c1170M : Machine 4 := unpackMachine4 4879047597
noncomputable def c1170tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0xbc7b5db993a51ed76e6ee947b5db9000e04d76e5cac263dab00000000ca0400947b5db905dc98f6aa0127263daa8749c98f6aa30cc000989c00000000601cac000989c01dc0026aa1d77263daa8
noncomputable def c1170tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x12776bbbca72b0002591800076bbbca05dddaeeea812776bbbaa749ddaeeea9d7776bbbaa01dc000143b0cc000038200000194e0aee547b5de1bbaf1ed76e64e547b5de172b00000e0800026bb91e
noncomputable def c1170tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2537192906169) c1170tll c1170tlr
noncomputable def c1170trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0xee50000483560e000120d983800048305dddaee57812776bb95e749ddaee579d7776bb95e75dc98f5559d27263d55605dc98f5558127000955605dddaeef29d7776bbbca049c98f555800076bb95e
noncomputable def c1170trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x939404c71deee50131c7793af1ed5dbeee947b576f002f1ed5dbeeebc7b576f00251ed5dbd5860131ee3002404d5dbe4e50131ee39394000309d5860000c27bb9404c7b8e4e947b576f
noncomputable def c1170tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 939538199) c1170trl c1170trr
noncomputable def c1170t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2003458309066) c1170tl c1170tr
noncomputable def c1170S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x98f63da8135026200240018000), (unpackWindows 18 3 5 0x30cc3958bbaf275c00bddd293a40049d7702ee749c09380772b0cbb9527280038000), c1170t⟩
theorem c1170tll_closed : every (GhostNGram.checkLocal c1170M c1170S 2) c1170tll.values = true := by
  decide +kernel
theorem c1170tlr_closed : every (GhostNGram.checkLocal c1170M c1170S 2) c1170tlr.values = true := by
  decide +kernel
theorem c1170tl_closed : every (GhostNGram.checkLocal c1170M c1170S 2) c1170tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2537192906169) c1170tll c1170tlr (by decide +kernel) c1170tll_closed c1170tlr_closed
theorem c1170trl_closed : every (GhostNGram.checkLocal c1170M c1170S 2) c1170trl.values = true := by
  decide +kernel
theorem c1170trr_closed : every (GhostNGram.checkLocal c1170M c1170S 2) c1170trr.values = true := by
  decide +kernel
theorem c1170tr_closed : every (GhostNGram.checkLocal c1170M c1170S 2) c1170tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 939538199) c1170trl c1170trr (by decide +kernel) c1170trl_closed c1170trr_closed
theorem c1170t_closed : every (GhostNGram.checkLocal c1170M c1170S 2) c1170t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2003458309066) c1170tl c1170tr (by decide +kernel) c1170tl_closed c1170tr_closed
noncomputable def c1170 : VerifiedNonhalting4 := ⟨c1170M,
  GhostNGram.check_neverHalts c1170M c1170S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1170t_closed)⟩
noncomputable def c1171M : Machine 4 := unpackMachine4 4943047217
noncomputable def c1171t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccff33fff2c0380330fcb3f200c00f1c3c4ff2
noncomputable def c1171S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1171t⟩
theorem c1171t_closed : every (GhostNGram.checkLocal c1171M c1171S 1) c1171t.values = true := by
  decide +kernel
noncomputable def c1171 : VerifiedNonhalting4 := ⟨c1171M,
  GhostNGram.check_neverHalts c1171M c1171S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1171t_closed)⟩
noncomputable def c1172M : Machine 4 := unpackMachine4 3861455237
noncomputable def c1172t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x333c3f2c0380f100c0c3000300cd
noncomputable def c1172S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1172t⟩
theorem c1172t_closed : every (GhostNGram.checkLocal c1172M c1172S 1) c1172t.values = true := by
  decide +kernel
noncomputable def c1172 : VerifiedNonhalting4 := ⟨c1172M,
  GhostNGram.check_neverHalts c1172M c1172S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1172t_closed)⟩
noncomputable def c1173M : Machine 4 := unpackMachine4 3861455337
noncomputable def c1173t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x333c3f2c0380f100c0c3000300cd
noncomputable def c1173S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1173t⟩
theorem c1173t_closed : every (GhostNGram.checkLocal c1173M c1173S 1) c1173t.values = true := by
  decide +kernel
noncomputable def c1173 : VerifiedNonhalting4 := ⟨c1173M,
  GhostNGram.check_neverHalts c1173M c1173S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1173t_closed)⟩
noncomputable def c1174M : Machine 4 := unpackMachine4 3861455437
noncomputable def c1174t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x333c3f2c0380f100c0c3000f00cd
noncomputable def c1174S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1174t⟩
theorem c1174t_closed : every (GhostNGram.checkLocal c1174M c1174S 1) c1174t.values = true := by
  decide +kernel
noncomputable def c1174 : VerifiedNonhalting4 := ⟨c1174M,
  GhostNGram.check_neverHalts c1174M c1174S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1174t_closed)⟩
noncomputable def c1175M : Machine 4 := unpackMachine4 3861455457
noncomputable def c1175tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c4c313cc40f13cc003c00c0c300cc033c
noncomputable def c1175tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f3c3cecf38ccfcc380ce03343f2c03b0ce
noncomputable def c1175t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c1175tl c1175tr
noncomputable def c1175S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1175t⟩
theorem c1175tl_closed : every (GhostNGram.checkLocal c1175M c1175S 1) c1175tl.values = true := by
  decide +kernel
theorem c1175tr_closed : every (GhostNGram.checkLocal c1175M c1175S 1) c1175tr.values = true := by
  decide +kernel
theorem c1175t_closed : every (GhostNGram.checkLocal c1175M c1175S 1) c1175t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c1175tl c1175tr (by decide +kernel) c1175tl_closed c1175tr_closed
noncomputable def c1175 : VerifiedNonhalting4 := ⟨c1175M,
  GhostNGram.check_neverHalts c1175M c1175S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1175t_closed)⟩
noncomputable def c1176M : Machine 4 := unpackMachine4 3861455537
noncomputable def c1176t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3f3f3ce333f30e0fcb00ec3383f10cf00f103c003030c0f3000f00cd
noncomputable def c1176S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1176t⟩
theorem c1176t_closed : every (GhostNGram.checkLocal c1176M c1176S 1) c1176t.values = true := by
  decide +kernel
noncomputable def c1176 : VerifiedNonhalting4 := ⟨c1176M,
  GhostNGram.check_neverHalts c1176M c1176S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1176t_closed)⟩
noncomputable def c1177M : Machine 4 := unpackMachine4 3861455557
noncomputable def c1177t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x333c3f2c0380f100c0c3000f00cd
noncomputable def c1177S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1177t⟩
theorem c1177t_closed : every (GhostNGram.checkLocal c1177M c1177S 1) c1177t.values = true := by
  decide +kernel
noncomputable def c1177 : VerifiedNonhalting4 := ⟨c1177M,
  GhostNGram.check_neverHalts c1177M c1177S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1177t_closed)⟩
noncomputable def c1178M : Machine 4 := unpackMachine4 3925463217
noncomputable def c1178tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x6768767038003da105263ddbb029498f76ec00000000ca06949800cec0052601bbb00003800cec000000000602074000018005260033b02949806eec0
noncomputable def c1178tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xa529bb76936945007bcd9a528377693400a6edda4d0529bb7693694a019da4d0028377693400a019da4da51400032c69450003cb90528067693414a0ddda4d
noncomputable def c1178tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 87241526449) c1178tll c1178tlr
noncomputable def c1178trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xa4e001eec7800a00199aa00000194e08078000060ea4e0000183814a0f76575a5283dd95d414a006e575052800315d694a000c575a52801b95d69380000382
noncomputable def c1178trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xa526000e19e949807b867000e000e05c1498000867a526000219e94a0f799aaa4e0000ddba94a00799aaa52800666a814a00799aa05283de66aa7038000403
noncomputable def c1178tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 88583805354) c1178trl c1178trr
noncomputable def c1178t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2684405109) c1178tl c1178tr
noncomputable def c1178S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x3d8f7600dc00300018000), (unpackWindows 9 3 5 0x5294052800529498293a4e1381c0038000), c1178t⟩
theorem c1178tll_closed : every (GhostNGram.checkLocal c1178M c1178S 2) c1178tll.values = true := by
  decide +kernel
theorem c1178tlr_closed : every (GhostNGram.checkLocal c1178M c1178S 2) c1178tlr.values = true := by
  decide +kernel
theorem c1178tl_closed : every (GhostNGram.checkLocal c1178M c1178S 2) c1178tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 87241526449) c1178tll c1178tlr (by decide +kernel) c1178tll_closed c1178tlr_closed
theorem c1178trl_closed : every (GhostNGram.checkLocal c1178M c1178S 2) c1178trl.values = true := by
  decide +kernel
theorem c1178trr_closed : every (GhostNGram.checkLocal c1178M c1178S 2) c1178trr.values = true := by
  decide +kernel
theorem c1178tr_closed : every (GhostNGram.checkLocal c1178M c1178S 2) c1178tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 88583805354) c1178trl c1178trr (by decide +kernel) c1178trl_closed c1178trr_closed
theorem c1178t_closed : every (GhostNGram.checkLocal c1178M c1178S 2) c1178t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2684405109) c1178tl c1178tr (by decide +kernel) c1178tl_closed c1178tr_closed
noncomputable def c1178 : VerifiedNonhalting4 := ⟨c1178M,
  GhostNGram.check_neverHalts c1178M c1178S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1178t_closed)⟩
noncomputable def c1179M : Machine 4 := unpackMachine4 3989463217
noncomputable def c1179tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf337032c33700d0334ccdc3c703103c7c3000c0c3000c400d
noncomputable def c1179tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccff33cc0fc038c03f03f3f23fcbcf2c3c8cf20fcbff2
noncomputable def c1179t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c1179tl c1179tr
noncomputable def c1179S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1179t⟩
theorem c1179tl_closed : every (GhostNGram.checkLocal c1179M c1179S 1) c1179tl.values = true := by
  decide +kernel
theorem c1179tr_closed : every (GhostNGram.checkLocal c1179M c1179S 1) c1179tr.values = true := by
  decide +kernel
theorem c1179t_closed : every (GhostNGram.checkLocal c1179M c1179S 1) c1179t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c1179tl c1179tr (by decide +kernel) c1179tl_closed c1179tr_closed
noncomputable def c1179 : VerifiedNonhalting4 := ⟨c1179M,
  GhostNGram.check_neverHalts c1179M c1179S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1179t_closed)⟩
noncomputable def c1180M : Machine 4 := unpackMachine4 4053463217
noncomputable def c1180tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3337ccdc0340cdc3340f1c3c7c3000c0c3000c400d
noncomputable def c1180tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccff33f00e300cc0fcfc8ff203cb0f20fcbff2
noncomputable def c1180t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c1180tl c1180tr
noncomputable def c1180S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1180t⟩
theorem c1180tl_closed : every (GhostNGram.checkLocal c1180M c1180S 1) c1180tl.values = true := by
  decide +kernel
theorem c1180tr_closed : every (GhostNGram.checkLocal c1180M c1180S 1) c1180tr.values = true := by
  decide +kernel
theorem c1180t_closed : every (GhostNGram.checkLocal c1180M c1180S 1) c1180t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c1180tl c1180tr (by decide +kernel) c1180tl_closed c1180tr_closed
noncomputable def c1180 : VerifiedNonhalting4 := ⟨c1180M,
  GhostNGram.check_neverHalts c1180M c1180S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1180t_closed)⟩
noncomputable def c1181M : Machine 4 := unpackMachine4 4117463217
noncomputable def c1181tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ccdc0cb0cdc0340cd33340f1c3c7c3000c0c3000c400d
noncomputable def c1181tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333fccfc00cc03303fff2c03b3f2c3c83f23fc8003
noncomputable def c1181t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c1181tl c1181tr
noncomputable def c1181S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1181t⟩
theorem c1181tl_closed : every (GhostNGram.checkLocal c1181M c1181S 1) c1181tl.values = true := by
  decide +kernel
theorem c1181tr_closed : every (GhostNGram.checkLocal c1181M c1181S 1) c1181tr.values = true := by
  decide +kernel
theorem c1181t_closed : every (GhostNGram.checkLocal c1181M c1181S 1) c1181t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c1181tl c1181tr (by decide +kernel) c1181tl_closed c1181tr_closed
noncomputable def c1181 : VerifiedNonhalting4 := ⟨c1181M,
  GhostNGram.check_neverHalts c1181M c1181S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1181t_closed)⟩
noncomputable def c1182M : Machine 4 := unpackMachine4 4309463217
noncomputable def c1182tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3337ccdc0340cdc3340f1c3c7c3000c0c3000c400d
noncomputable def c1182tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccff33f00e300cc0fcfc8ff203cb0f20fcbff2
noncomputable def c1182t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c1182tl c1182tr
noncomputable def c1182S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1182t⟩
theorem c1182tl_closed : every (GhostNGram.checkLocal c1182M c1182S 1) c1182tl.values = true := by
  decide +kernel
theorem c1182tr_closed : every (GhostNGram.checkLocal c1182M c1182S 1) c1182tr.values = true := by
  decide +kernel
theorem c1182t_closed : every (GhostNGram.checkLocal c1182M c1182S 1) c1182t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c1182tl c1182tr (by decide +kernel) c1182tl_closed c1182tr_closed
noncomputable def c1182 : VerifiedNonhalting4 := ⟨c1182M,
  GhostNGram.check_neverHalts c1182M c1182S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1182t_closed)⟩
noncomputable def c1183M : Machine 4 := unpackMachine4 4373463217
noncomputable def c1183t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x300f0c33cc00e003c803f2cc00c000d003340031000c03030003c4c032
noncomputable def c1183S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0x3300), c1183t⟩
theorem c1183t_closed : every (GhostNGram.checkLocal c1183M c1183S 2) c1183t.values = true := by
  decide +kernel
noncomputable def c1183 : VerifiedNonhalting4 := ⟨c1183M,
  GhostNGram.check_neverHalts c1183M c1183S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1183t_closed)⟩
noncomputable def c1184M : Machine 4 := unpackMachine4 4437463217
noncomputable def c1184tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ccd00cb0cdc0340cd33340f1c3c7c3000c0c3000c400d
noncomputable def c1184tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccff33f00f300c00f303cff2ffc83f203cb0f2cfcb00e
noncomputable def c1184t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c1184tl c1184tr
noncomputable def c1184S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1184t⟩
theorem c1184tl_closed : every (GhostNGram.checkLocal c1184M c1184S 1) c1184tl.values = true := by
  decide +kernel
theorem c1184tr_closed : every (GhostNGram.checkLocal c1184M c1184S 1) c1184tr.values = true := by
  decide +kernel
theorem c1184t_closed : every (GhostNGram.checkLocal c1184M c1184S 1) c1184t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c1184tl c1184tr (by decide +kernel) c1184tl_closed c1184tr_closed
noncomputable def c1184 : VerifiedNonhalting4 := ⟨c1184M,
  GhostNGram.check_neverHalts c1184M c1184S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1184t_closed)⟩
noncomputable def c1185M : Machine 4 := unpackMachine4 4565463217
noncomputable def c1185tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3337ccdc0340cdc3340f1c3c7c3000c0c3000c400d
noncomputable def c1185tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccff33f00e30ccc0fcfc8ff203cb0f20fcbff2
noncomputable def c1185t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c1185tl c1185tr
noncomputable def c1185S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1185t⟩
theorem c1185tl_closed : every (GhostNGram.checkLocal c1185M c1185S 1) c1185tl.values = true := by
  decide +kernel
theorem c1185tr_closed : every (GhostNGram.checkLocal c1185M c1185S 1) c1185tr.values = true := by
  decide +kernel
theorem c1185t_closed : every (GhostNGram.checkLocal c1185M c1185S 1) c1185t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c1185tl c1185tr (by decide +kernel) c1185tl_closed c1185tr_closed
noncomputable def c1185 : VerifiedNonhalting4 := ⟨c1185M,
  GhostNGram.check_neverHalts c1185M c1185S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1185t_closed)⟩
noncomputable def c1186M : Machine 4 := unpackMachine4 4693463217
noncomputable def c1186tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ccdc0cb0cdc0340cd33340f1c3c7c3000c0c3000c400d
noncomputable def c1186tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333fccf30cfc33303cff2ffc83f203cb0f2cfcb00e
noncomputable def c1186t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c1186tl c1186tr
noncomputable def c1186S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1186t⟩
theorem c1186tl_closed : every (GhostNGram.checkLocal c1186M c1186S 1) c1186tl.values = true := by
  decide +kernel
theorem c1186tr_closed : every (GhostNGram.checkLocal c1186M c1186S 1) c1186tr.values = true := by
  decide +kernel
theorem c1186t_closed : every (GhostNGram.checkLocal c1186M c1186S 1) c1186t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c1186tl c1186tr (by decide +kernel) c1186tl_closed c1186tr_closed
noncomputable def c1186 : VerifiedNonhalting4 := ⟨c1186M,
  GhostNGram.check_neverHalts c1186M c1186S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1186t_closed)⟩
noncomputable def c1187M : Machine 4 := unpackMachine4 4757463217
noncomputable def c1187tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3337ccdc0340cdc3340f1c3c7c3000c0c3000c400d
noncomputable def c1187tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333fccf30cfc33303cff2ffc83f203cb0f2cfcb00e
noncomputable def c1187t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c1187tl c1187tr
noncomputable def c1187S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1187t⟩
theorem c1187tl_closed : every (GhostNGram.checkLocal c1187M c1187S 1) c1187tl.values = true := by
  decide +kernel
theorem c1187tr_closed : every (GhostNGram.checkLocal c1187M c1187S 1) c1187tr.values = true := by
  decide +kernel
theorem c1187t_closed : every (GhostNGram.checkLocal c1187M c1187S 1) c1187t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c1187tl c1187tr (by decide +kernel) c1187tl_closed c1187tr_closed
noncomputable def c1187 : VerifiedNonhalting4 := ⟨c1187M,
  GhostNGram.check_neverHalts c1187M c1187S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1187t_closed)⟩
noncomputable def c1188M : Machine 4 := unpackMachine4 4949463217
noncomputable def c1188tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3337ccdc0340cdc3340f1c3c7c3000c0c3000c400d
noncomputable def c1188tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccff33f00e30ccc0fcfc8ff203cb0f20fcbff2
noncomputable def c1188t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c1188tl c1188tr
noncomputable def c1188S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1188t⟩
theorem c1188tl_closed : every (GhostNGram.checkLocal c1188M c1188S 1) c1188tl.values = true := by
  decide +kernel
theorem c1188tr_closed : every (GhostNGram.checkLocal c1188M c1188S 1) c1188tr.values = true := by
  decide +kernel
theorem c1188t_closed : every (GhostNGram.checkLocal c1188M c1188S 1) c1188t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c1188tl c1188tr (by decide +kernel) c1188tl_closed c1188tr_closed
noncomputable def c1188 : VerifiedNonhalting4 := ⟨c1188M,
  GhostNGram.check_neverHalts c1188M c1188S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1188t_closed)⟩
noncomputable def c1189M : Machine 4 := unpackMachine4 5013463217
noncomputable def c1189tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x334000d00c340031000c030300ccc000f1
noncomputable def c1189tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc33f30330c03cc00e300c800f200fc8c0ce
noncomputable def c1189t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3277) c1189tl c1189tr
noncomputable def c1189S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 3 3 2 0x3300), c1189t⟩
theorem c1189tl_closed : every (GhostNGram.checkLocal c1189M c1189S 2) c1189tl.values = true := by
  decide +kernel
theorem c1189tr_closed : every (GhostNGram.checkLocal c1189M c1189S 2) c1189tr.values = true := by
  decide +kernel
theorem c1189t_closed : every (GhostNGram.checkLocal c1189M c1189S 2) c1189t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3277) c1189tl c1189tr (by decide +kernel) c1189tl_closed c1189tr_closed
noncomputable def c1189 : VerifiedNonhalting4 := ⟨c1189M,
  GhostNGram.check_neverHalts c1189M c1189S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1189t_closed)⟩
noncomputable def c1190M : Machine 4 := unpackMachine4 5077463217
noncomputable def c1190tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3cc30f300ccc0fc3030cc333300f0c0f030330c03030000c0c030cc0c33c30
noncomputable def c1190tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x300f10c3c70f31c0cc40f31003c40c31c30c400310fcc33f30c00c40331
noncomputable def c1190tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53040) c1190tlll c1190tllr
noncomputable def c1190tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc37030dc3034c00d03034cc0d000373cf100fc4ccf1033c70cf10f3c7000d
noncomputable def c1190tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc33233cc8c032c3334cccd330c830cdcc33700cdc3c3400cd303340ccd
noncomputable def c1190tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3853) c1190tlrl c1190tlrr
noncomputable def c1190tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209137) c1190tll c1190tlr
noncomputable def c1190trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc0038c00e03fc833f2ccfcb0ff2c0fc8ccf200fc80cf2c03c8c0f2c33c8c3f2
noncomputable def c1190trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x30cce3333b00ce33c3bcf0e30338c30ef0c3bcc0ec3038cc0ec0c3b0f0e
noncomputable def c1190trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245774) c1190trll c1190trlr
noncomputable def c1190trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcf03c330fcc03f33f30c03c3c0fcc3cf3333cfccf3033c0f38c3cecf0cf3cf3
noncomputable def c1190trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33cf33f3cfccf0f33f3ccf30f3f30cf3c33cc0cf0fc3f3f0f0c33ccccf
noncomputable def c1190trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209679) c1190trrl c1190trrr
noncomputable def c1190tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 974) c1190trl c1190trr
noncomputable def c1190t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 242) c1190tl c1190tr
noncomputable def c1190S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0xfcc3f0cc00), (unpackWindows 6 3 2 0x3f30ccc00), c1190t⟩
theorem c1190tlll_closed : every (GhostNGram.checkLocal c1190M c1190S 2) c1190tlll.values = true := by
  decide +kernel
theorem c1190tllr_closed : every (GhostNGram.checkLocal c1190M c1190S 2) c1190tllr.values = true := by
  decide +kernel
theorem c1190tll_closed : every (GhostNGram.checkLocal c1190M c1190S 2) c1190tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53040) c1190tlll c1190tllr (by decide +kernel) c1190tlll_closed c1190tllr_closed
theorem c1190tlrl_closed : every (GhostNGram.checkLocal c1190M c1190S 2) c1190tlrl.values = true := by
  decide +kernel
theorem c1190tlrr_closed : every (GhostNGram.checkLocal c1190M c1190S 2) c1190tlrr.values = true := by
  decide +kernel
theorem c1190tlr_closed : every (GhostNGram.checkLocal c1190M c1190S 2) c1190tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3853) c1190tlrl c1190tlrr (by decide +kernel) c1190tlrl_closed c1190tlrr_closed
theorem c1190tl_closed : every (GhostNGram.checkLocal c1190M c1190S 2) c1190tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209137) c1190tll c1190tlr (by decide +kernel) c1190tll_closed c1190tlr_closed
theorem c1190trll_closed : every (GhostNGram.checkLocal c1190M c1190S 2) c1190trll.values = true := by
  decide +kernel
theorem c1190trlr_closed : every (GhostNGram.checkLocal c1190M c1190S 2) c1190trlr.values = true := by
  decide +kernel
theorem c1190trl_closed : every (GhostNGram.checkLocal c1190M c1190S 2) c1190trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245774) c1190trll c1190trlr (by decide +kernel) c1190trll_closed c1190trlr_closed
theorem c1190trrl_closed : every (GhostNGram.checkLocal c1190M c1190S 2) c1190trrl.values = true := by
  decide +kernel
theorem c1190trrr_closed : every (GhostNGram.checkLocal c1190M c1190S 2) c1190trrr.values = true := by
  decide +kernel
theorem c1190trr_closed : every (GhostNGram.checkLocal c1190M c1190S 2) c1190trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209679) c1190trrl c1190trrr (by decide +kernel) c1190trrl_closed c1190trrr_closed
theorem c1190tr_closed : every (GhostNGram.checkLocal c1190M c1190S 2) c1190tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 974) c1190trl c1190trr (by decide +kernel) c1190trl_closed c1190trr_closed
theorem c1190t_closed : every (GhostNGram.checkLocal c1190M c1190S 2) c1190t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 242) c1190tl c1190tr (by decide +kernel) c1190tl_closed c1190tr_closed
noncomputable def c1190 : VerifiedNonhalting4 := ⟨c1190M,
  GhostNGram.check_neverHalts c1190M c1190S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1190t_closed)⟩
noncomputable def c1191M : Machine 4 := unpackMachine4 3861471217
noncomputable def c1191t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x333c00ec0380cd00c0c3003c43f2
noncomputable def c1191S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1191t⟩
theorem c1191t_closed : every (GhostNGram.checkLocal c1191M c1191S 1) c1191t.values = true := by
  decide +kernel
noncomputable def c1191 : VerifiedNonhalting4 := ⟨c1191M,
  GhostNGram.check_neverHalts c1191M c1191S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1191t_closed)⟩
noncomputable def c1192M : Machine 4 := unpackMachine4 3989479217
noncomputable def c1192tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcb032c334ccdf3340f1c3c7c3000c0c30c0c40cd
noncomputable def c1192tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333fccf003f00ff03fff2c03b3f2f3c83f23fc8c03
noncomputable def c1192t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c1192tl c1192tr
noncomputable def c1192S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1192t⟩
theorem c1192tl_closed : every (GhostNGram.checkLocal c1192M c1192S 1) c1192tl.values = true := by
  decide +kernel
theorem c1192tr_closed : every (GhostNGram.checkLocal c1192M c1192S 1) c1192tr.values = true := by
  decide +kernel
theorem c1192t_closed : every (GhostNGram.checkLocal c1192M c1192S 1) c1192t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c1192tl c1192tr (by decide +kernel) c1192tl_closed c1192tr_closed
noncomputable def c1192 : VerifiedNonhalting4 := ⟨c1192M,
  GhostNGram.check_neverHalts c1192M c1192S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1192t_closed)⟩
noncomputable def c1193M : Machine 4 := unpackMachine4 4053479217
noncomputable def c1193tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcb0cd3337ccd03c70f100c0c30f0c00cd
noncomputable def c1193tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf33c00fc03cccfffcb00e0fcb3f23fc8c03
noncomputable def c1193t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c1193tl c1193tr
noncomputable def c1193S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1193t⟩
theorem c1193tl_closed : every (GhostNGram.checkLocal c1193M c1193S 1) c1193tl.values = true := by
  decide +kernel
theorem c1193tr_closed : every (GhostNGram.checkLocal c1193M c1193S 1) c1193tr.values = true := by
  decide +kernel
theorem c1193t_closed : every (GhostNGram.checkLocal c1193M c1193S 1) c1193t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c1193tl c1193tr (by decide +kernel) c1193tl_closed c1193tr_closed
noncomputable def c1193 : VerifiedNonhalting4 := ⟨c1193M,
  GhostNGram.check_neverHalts c1193M c1193S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1193t_closed)⟩
noncomputable def c1194M : Machine 4 := unpackMachine4 4117479217
noncomputable def c1194tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x320fcb0cd3337ccd03c70f100c0c30f0c00cd
noncomputable def c1194tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf33c00fc03cccf000f0033fcbff2c038c03
noncomputable def c1194t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c1194tl c1194tr
noncomputable def c1194S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1194t⟩
theorem c1194tl_closed : every (GhostNGram.checkLocal c1194M c1194S 1) c1194tl.values = true := by
  decide +kernel
theorem c1194tr_closed : every (GhostNGram.checkLocal c1194M c1194S 1) c1194tr.values = true := by
  decide +kernel
theorem c1194t_closed : every (GhostNGram.checkLocal c1194M c1194S 1) c1194t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c1194tl c1194tr (by decide +kernel) c1194tl_closed c1194tr_closed
noncomputable def c1194 : VerifiedNonhalting4 := ⟨c1194M,
  GhostNGram.check_neverHalts c1194M c1194S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1194t_closed)⟩
noncomputable def c1195M : Machine 4 := unpackMachine4 4309479217
noncomputable def c1195tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3c8032c0c8ccd03370cdf33400d03c70f100c403030c3c30c0c700d
noncomputable def c1195tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ccff03cccfc03cc03003cc0fc038ff2ffc83f233cbcf2cfc8003
noncomputable def c1195t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c1195tl c1195tr
noncomputable def c1195S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1195t⟩
theorem c1195tl_closed : every (GhostNGram.checkLocal c1195M c1195S 1) c1195tl.values = true := by
  decide +kernel
theorem c1195tr_closed : every (GhostNGram.checkLocal c1195M c1195S 1) c1195tr.values = true := by
  decide +kernel
theorem c1195t_closed : every (GhostNGram.checkLocal c1195M c1195S 1) c1195t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c1195tl c1195tr (by decide +kernel) c1195tl_closed c1195tr_closed
noncomputable def c1195 : VerifiedNonhalting4 := ⟨c1195M,
  GhostNGram.check_neverHalts c1195M c1195S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1195t_closed)⟩
noncomputable def c1196M : Machine 4 := unpackMachine4 4373479217
noncomputable def c1196t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf333c00ec038c03033403200c0c3003c43f2
noncomputable def c1196S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1196t⟩
theorem c1196t_closed : every (GhostNGram.checkLocal c1196M c1196S 1) c1196t.values = true := by
  decide +kernel
noncomputable def c1196 : VerifiedNonhalting4 := ⟨c1196M,
  GhostNGram.check_neverHalts c1196M c1196S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1196t_closed)⟩
noncomputable def c1197M : Machine 4 := unpackMachine4 4437479217
noncomputable def c1197t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x333f00e300c00f033403200c0c3003c43f2
noncomputable def c1197S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1197t⟩
theorem c1197t_closed : every (GhostNGram.checkLocal c1197M c1197S 1) c1197t.values = true := by
  decide +kernel
noncomputable def c1197 : VerifiedNonhalting4 := ⟨c1197M,
  GhostNGram.check_neverHalts c1197M c1197S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1197t_closed)⟩
noncomputable def c1198M : Machine 4 := unpackMachine4 4565479217
noncomputable def c1198tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcb0cd3337ccd03c70f100c0c30f0c00cd
noncomputable def c1198tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccf003f00f333f00ecfc8ff2ffc8c33
noncomputable def c1198t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c1198tl c1198tr
noncomputable def c1198S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1198t⟩
theorem c1198tl_closed : every (GhostNGram.checkLocal c1198M c1198S 1) c1198tl.values = true := by
  decide +kernel
theorem c1198tr_closed : every (GhostNGram.checkLocal c1198M c1198S 1) c1198tr.values = true := by
  decide +kernel
theorem c1198t_closed : every (GhostNGram.checkLocal c1198M c1198S 1) c1198t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c1198tl c1198tr (by decide +kernel) c1198tl_closed c1198tr_closed
noncomputable def c1198 : VerifiedNonhalting4 := ⟨c1198M,
  GhostNGram.check_neverHalts c1198M c1198S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1198t_closed)⟩
noncomputable def c1199M : Machine 4 := unpackMachine4 4693479217
noncomputable def c1199tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x32f0cb0cd3337ccd03c70f100c0c30f0c00cd
noncomputable def c1199tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf33c00fc03cccfc038c33cfc8ff2ffcbc33
noncomputable def c1199t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c1199tl c1199tr
noncomputable def c1199S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1199t⟩
theorem c1199tl_closed : every (GhostNGram.checkLocal c1199M c1199S 1) c1199tl.values = true := by
  decide +kernel
theorem c1199tr_closed : every (GhostNGram.checkLocal c1199M c1199S 1) c1199tr.values = true := by
  decide +kernel
theorem c1199t_closed : every (GhostNGram.checkLocal c1199M c1199S 1) c1199t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c1199tl c1199tr (by decide +kernel) c1199tl_closed c1199tr_closed
noncomputable def c1199 : VerifiedNonhalting4 := ⟨c1199M,
  GhostNGram.check_neverHalts c1199M c1199S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1199t_closed)⟩
noncomputable def c1200M : Machine 4 := unpackMachine4 4757479217
noncomputable def c1200tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcb0cd3337ccd03c70f100c0c30f0c00cd
noncomputable def c1200tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf33c00fc03cccfc038c33cfc8ff2ffcbc33
noncomputable def c1200t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c1200tl c1200tr
noncomputable def c1200S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1200t⟩
theorem c1200tl_closed : every (GhostNGram.checkLocal c1200M c1200S 1) c1200tl.values = true := by
  decide +kernel
theorem c1200tr_closed : every (GhostNGram.checkLocal c1200M c1200S 1) c1200tr.values = true := by
  decide +kernel
theorem c1200t_closed : every (GhostNGram.checkLocal c1200M c1200S 1) c1200t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c1200tl c1200tr (by decide +kernel) c1200tl_closed c1200tr_closed
noncomputable def c1200 : VerifiedNonhalting4 := ⟨c1200M,
  GhostNGram.check_neverHalts c1200M c1200S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1200t_closed)⟩
noncomputable def c1201M : Machine 4 := unpackMachine4 4949479217
noncomputable def c1201t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x333f00e30cc00f033403200c0c3003c43f2
noncomputable def c1201S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1201t⟩
theorem c1201t_closed : every (GhostNGram.checkLocal c1201M c1201S 1) c1201t.values = true := by
  decide +kernel
noncomputable def c1201 : VerifiedNonhalting4 := ⟨c1201M,
  GhostNGram.check_neverHalts c1201M c1201S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1201t_closed)⟩
noncomputable def c1202M : Machine 4 := unpackMachine4 5013479217
noncomputable def c1202tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x30c38c00e330380f32030c8033200fc800cd003c40cf100cc000300c0c03c3003cc00032
noncomputable def c1202tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xf33c0c0f0c33c3ff30f3cc33f30003c3f330f0cc333303f3800ce0333803ce0c0cc30f3
noncomputable def c1202t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53006) c1202tl c1202tr
noncomputable def c1202S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c1202t⟩
theorem c1202tl_closed : every (GhostNGram.checkLocal c1202M c1202S 2) c1202tl.values = true := by
  decide +kernel
theorem c1202tr_closed : every (GhostNGram.checkLocal c1202M c1202S 2) c1202tr.values = true := by
  decide +kernel
theorem c1202t_closed : every (GhostNGram.checkLocal c1202M c1202S 2) c1202t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53006) c1202tl c1202tr (by decide +kernel) c1202tl_closed c1202tr_closed
noncomputable def c1202 : VerifiedNonhalting4 := ⟨c1202M,
  GhostNGram.check_neverHalts c1202M c1202S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1202t_closed)⟩
noncomputable def c1203M : Machine 4 := unpackMachine4 5077479217
noncomputable def c1203t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33cccfc038c33003c0320fc80f100c0c30033400e
noncomputable def c1203S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1203t⟩
theorem c1203t_closed : every (GhostNGram.checkLocal c1203M c1203S 1) c1203t.values = true := by
  decide +kernel
noncomputable def c1203 : VerifiedNonhalting4 := ⟨c1203M,
  GhostNGram.check_neverHalts c1203M c1203S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1203t_closed)⟩
noncomputable def c1204M : Machine 4 := unpackMachine4 3861495217
noncomputable def c1204t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccf0fcb00ecc380f100c0c300cc00cd
noncomputable def c1204S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1204t⟩
theorem c1204t_closed : every (GhostNGram.checkLocal c1204M c1204S 1) c1204t.values = true := by
  decide +kernel
noncomputable def c1204 : VerifiedNonhalting4 := ⟨c1204M,
  GhostNGram.check_neverHalts c1204M c1204S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1204t_closed)⟩
noncomputable def c1205M : Machine 4 := unpackMachine4 3989503217
noncomputable def c1205tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x6538200019914e08000015991d3ddc0000e0ab77000038265500000a04000000328100000000600003800acb871d00000a040002b32281
noncomputable def c1205tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x3ab327173ba2002999dc7b8000717656e0001c5c003800371701dc056632aee38000403bb8e0016e8a2ca8005ba274580002aaa2ca8000403
noncomputable def c1205t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 31943820558) c1205tl c1205tr
noncomputable def c1205S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x159566400280018000), (unpackWindows 11 3 5 0xcaddc7bc5953ba35bb8f7700ee7459771c0038000), c1205t⟩
theorem c1205tl_closed : every (GhostNGram.checkLocal c1205M c1205S 2) c1205tl.values = true := by
  decide +kernel
theorem c1205tr_closed : every (GhostNGram.checkLocal c1205M c1205S 2) c1205tr.values = true := by
  decide +kernel
theorem c1205t_closed : every (GhostNGram.checkLocal c1205M c1205S 2) c1205t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 31943820558) c1205tl c1205tr (by decide +kernel) c1205tl_closed c1205tr_closed
noncomputable def c1205 : VerifiedNonhalting4 := ⟨c1205M,
  GhostNGram.check_neverHalts c1205M c1205S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1205t_closed)⟩
noncomputable def c1206M : Machine 4 := unpackMachine4 4053503217
noncomputable def c1206tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xccc43330cccc003310f0c33c30000c03030cc0c00330
noncomputable def c1206tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc33233334c032330c8c0cd003c40cf1003340ccd
noncomputable def c1206tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209713) c1206tll c1206tlr
noncomputable def c1206trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3300330c380cce33338c00e033c8ccf200fc8cc0e
noncomputable def c1206trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3ccf0cc3f330f0c33f300fccc0f30c3cf30f3c0f
noncomputable def c1206tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 211971) c1206trl c1206trr
noncomputable def c1206t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49394) c1206tl c1206tr
noncomputable def c1206S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 4 3 2 0xcc3300), c1206t⟩
theorem c1206tll_closed : every (GhostNGram.checkLocal c1206M c1206S 2) c1206tll.values = true := by
  decide +kernel
theorem c1206tlr_closed : every (GhostNGram.checkLocal c1206M c1206S 2) c1206tlr.values = true := by
  decide +kernel
theorem c1206tl_closed : every (GhostNGram.checkLocal c1206M c1206S 2) c1206tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209713) c1206tll c1206tlr (by decide +kernel) c1206tll_closed c1206tlr_closed
theorem c1206trl_closed : every (GhostNGram.checkLocal c1206M c1206S 2) c1206trl.values = true := by
  decide +kernel
theorem c1206trr_closed : every (GhostNGram.checkLocal c1206M c1206S 2) c1206trr.values = true := by
  decide +kernel
theorem c1206tr_closed : every (GhostNGram.checkLocal c1206M c1206S 2) c1206tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 211971) c1206trl c1206trr (by decide +kernel) c1206trl_closed c1206trr_closed
theorem c1206t_closed : every (GhostNGram.checkLocal c1206M c1206S 2) c1206t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49394) c1206tl c1206tr (by decide +kernel) c1206tl_closed c1206tr_closed
noncomputable def c1206 : VerifiedNonhalting4 := ⟨c1206M,
  GhostNGram.check_neverHalts c1206M c1206S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1206t_closed)⟩
noncomputable def c1207M : Machine 4 := unpackMachine4 4117503217
noncomputable def c1207tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x1dc0001438000006538200017914e080002af228100000000600003800abb80000000ca04000015791d
noncomputable def c1207tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x3ba2002997c0038003717000eabc9c5d954000040301dc055e3290840000403aa10000100e2ca8000403
noncomputable def c1207t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1998770408106) c1207tl c1207tr
noncomputable def c1207S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x15755e400280018000), (unpackWindows 9 3 5 0x45953ba203b9d1632a8aa1084200038000), c1207t⟩
theorem c1207tl_closed : every (GhostNGram.checkLocal c1207M c1207S 2) c1207tl.values = true := by
  decide +kernel
theorem c1207tr_closed : every (GhostNGram.checkLocal c1207M c1207S 2) c1207tr.values = true := by
  decide +kernel
theorem c1207t_closed : every (GhostNGram.checkLocal c1207M c1207S 2) c1207t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1998770408106) c1207tl c1207tr (by decide +kernel) c1207tl_closed c1207tr_closed
noncomputable def c1207 : VerifiedNonhalting4 := ⟨c1207M,
  GhostNGram.check_neverHalts c1207M c1207S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1207t_closed)⟩
noncomputable def c1208M : Machine 4 := unpackMachine4 4309503217
noncomputable def c1208tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf0c73c31cccc03031cc0c73c3000cc33030000c030300f0c03330
noncomputable def c1208tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xccd33334c30d00334c0cd033c4c00d0ccc73331003c4cc0d
noncomputable def c1208tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 817) c1208tll c1208tlr
noncomputable def c1208trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x303380cce33038c30e00338ccf200fc8c0f2330c8c332033c8c00e
noncomputable def c1208trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30cf0f33f3c0f0cc3f330fcc30f3cc3cc00f3c03ccc0f300f
noncomputable def c1208tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52430) c1208trl c1208trr
noncomputable def c1208t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49202) c1208tl c1208tr
noncomputable def c1208S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 4 3 2 0xcc3300), c1208t⟩
theorem c1208tll_closed : every (GhostNGram.checkLocal c1208M c1208S 2) c1208tll.values = true := by
  decide +kernel
theorem c1208tlr_closed : every (GhostNGram.checkLocal c1208M c1208S 2) c1208tlr.values = true := by
  decide +kernel
theorem c1208tl_closed : every (GhostNGram.checkLocal c1208M c1208S 2) c1208tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 817) c1208tll c1208tlr (by decide +kernel) c1208tll_closed c1208tlr_closed
theorem c1208trl_closed : every (GhostNGram.checkLocal c1208M c1208S 2) c1208trl.values = true := by
  decide +kernel
theorem c1208trr_closed : every (GhostNGram.checkLocal c1208M c1208S 2) c1208trr.values = true := by
  decide +kernel
theorem c1208tr_closed : every (GhostNGram.checkLocal c1208M c1208S 2) c1208tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52430) c1208trl c1208trr (by decide +kernel) c1208trl_closed c1208trr_closed
theorem c1208t_closed : every (GhostNGram.checkLocal c1208M c1208S 2) c1208t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49202) c1208tl c1208tr (by decide +kernel) c1208tl_closed c1208tr_closed
noncomputable def c1208 : VerifiedNonhalting4 := ⟨c1208M,
  GhostNGram.check_neverHalts c1208M c1208S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1208t_closed)⟩
noncomputable def c1209M : Machine 4 := unpackMachine4 4373503217
noncomputable def c1209tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xccc43330cccc003310f0c33c30000c03030cc0c00330
noncomputable def c1209tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc33233334c032330c8c0cd003c40cf1003340ccd
noncomputable def c1209tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209713) c1209tll c1209tlr
noncomputable def c1209trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3300330c380cce33338c00e033c8ccf200fc8cc0e
noncomputable def c1209trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3ccf0cc3f330f0c33f300fccc0f30c3cf30f3c0f
noncomputable def c1209tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 211971) c1209trl c1209trr
noncomputable def c1209t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49394) c1209tl c1209tr
noncomputable def c1209S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 4 3 2 0xcc3300), c1209t⟩
theorem c1209tll_closed : every (GhostNGram.checkLocal c1209M c1209S 2) c1209tll.values = true := by
  decide +kernel
theorem c1209tlr_closed : every (GhostNGram.checkLocal c1209M c1209S 2) c1209tlr.values = true := by
  decide +kernel
theorem c1209tl_closed : every (GhostNGram.checkLocal c1209M c1209S 2) c1209tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209713) c1209tll c1209tlr (by decide +kernel) c1209tll_closed c1209tlr_closed
theorem c1209trl_closed : every (GhostNGram.checkLocal c1209M c1209S 2) c1209trl.values = true := by
  decide +kernel
theorem c1209trr_closed : every (GhostNGram.checkLocal c1209M c1209S 2) c1209trr.values = true := by
  decide +kernel
theorem c1209tr_closed : every (GhostNGram.checkLocal c1209M c1209S 2) c1209tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 211971) c1209trl c1209trr (by decide +kernel) c1209trl_closed c1209trr_closed
theorem c1209t_closed : every (GhostNGram.checkLocal c1209M c1209S 2) c1209t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49394) c1209tl c1209tr (by decide +kernel) c1209tl_closed c1209tr_closed
noncomputable def c1209 : VerifiedNonhalting4 := ⟨c1209M,
  GhostNGram.check_neverHalts c1209M c1209S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1209t_closed)⟩
noncomputable def c1210M : Machine 4 := unpackMachine4 4437503217
noncomputable def c1210tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x194a0000ca2a52800032880006e4538201dc000143a2ca0000ca20000adc8a04000015b91d00000000600003800adb80000000ca040000065382
noncomputable def c1210tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x294a0008a673ba200299bdd160008a5f8b28002299d94a0008a67a532000100c003800371701dc056e32a2cb80004036532000100c003ab72717
noncomputable def c1210t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1998770408362) c1210tl c1210tr
noncomputable def c1210S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x15b56e400280018000), (unpackWindows 8 3 5 0xa528ca522ca1dd101dce8b00038000), c1210t⟩
theorem c1210tl_closed : every (GhostNGram.checkLocal c1210M c1210S 2) c1210tl.values = true := by
  decide +kernel
theorem c1210tr_closed : every (GhostNGram.checkLocal c1210M c1210S 2) c1210tr.values = true := by
  decide +kernel
theorem c1210t_closed : every (GhostNGram.checkLocal c1210M c1210S 2) c1210t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1998770408362) c1210tl c1210tr (by decide +kernel) c1210tl_closed c1210tr_closed
noncomputable def c1210 : VerifiedNonhalting4 := ⟨c1210M,
  GhostNGram.check_neverHalts c1210M c1210S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1210t_closed)⟩
noncomputable def c1211M : Machine 4 := unpackMachine4 4693503217
noncomputable def c1211tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x5e4538249d20000e09954800038200000194e080002af228100000000600003800abb80000000ca04000015791d
noncomputable def c1211tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x3ba2002997c0038003717000eabc9c5ea93800048374580002aa807701578ca3a4e000120e2ca8000483
noncomputable def c1211t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 31943820558) c1211tl c1211tr
noncomputable def c1211S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x15755e400280018000), (unpackWindows 10 3 5 0x22ca9dd101dce8b1954a4e9aa4e749c0038000), c1211t⟩
theorem c1211tl_closed : every (GhostNGram.checkLocal c1211M c1211S 2) c1211tl.values = true := by
  decide +kernel
theorem c1211tr_closed : every (GhostNGram.checkLocal c1211M c1211S 2) c1211tr.values = true := by
  decide +kernel
theorem c1211t_closed : every (GhostNGram.checkLocal c1211M c1211S 2) c1211t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 31943820558) c1211tl c1211tr (by decide +kernel) c1211tl_closed c1211tr_closed
noncomputable def c1211 : VerifiedNonhalting4 := ⟨c1211M,
  GhostNGram.check_neverHalts c1211M c1211S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1211t_closed)⟩
noncomputable def c1212M : Machine 4 := unpackMachine4 4757503217
noncomputable def c1212tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x1dc0001438000006538200017914e080002af228100000000600003800abb80000000ca04000015791d
noncomputable def c1212tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x3ba2002997c0038003717000eabc9c5d954800048301dc055e3292948000483aa52000120e2ca8000483
noncomputable def c1212t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1998770408106) c1212tl c1212tr
noncomputable def c1212S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x15755e400280018000), (unpackWindows 9 3 5 0x45953ba203b9d1632a9aa5294a40038000), c1212t⟩
theorem c1212tl_closed : every (GhostNGram.checkLocal c1212M c1212S 2) c1212tl.values = true := by
  decide +kernel
theorem c1212tr_closed : every (GhostNGram.checkLocal c1212M c1212S 2) c1212tr.values = true := by
  decide +kernel
theorem c1212t_closed : every (GhostNGram.checkLocal c1212M c1212S 2) c1212t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1998770408106) c1212tl c1212tr (by decide +kernel) c1212tl_closed c1212tr_closed
noncomputable def c1212 : VerifiedNonhalting4 := ⟨c1212M,
  GhostNGram.check_neverHalts c1212M c1212S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1212t_closed)⟩
noncomputable def c1213M : Machine 4 := unpackMachine4 4949503217
noncomputable def c1213tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x33f31cccc43f3100cc43f30cfcc033310ccc33c3000cc33030000c030300f0c33330
noncomputable def c1213tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3f2033c8ccf233cc8cc3230cc8c0f233f34cccd30f34c0cd033c400cd03334c032
noncomputable def c1213tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c1213tll c1213tlr
noncomputable def c1213trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x330f3ccccf3f33cc0ccc3ce33f3b3c3303338cf0e30338cc0e33fc8c00e30c38ccce
noncomputable def c1213trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xccf3f3fcf0f33c30cfcc33f3ccf0fc3c330fccc3f300fccfcf3ff3cf03f3f0f
noncomputable def c1213tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212211) c1213trl c1213trr
noncomputable def c1213t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50162) c1213tl c1213tr
noncomputable def c1213S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 4 3 2 0xcc3300), c1213t⟩
theorem c1213tll_closed : every (GhostNGram.checkLocal c1213M c1213S 2) c1213tll.values = true := by
  decide +kernel
theorem c1213tlr_closed : every (GhostNGram.checkLocal c1213M c1213S 2) c1213tlr.values = true := by
  decide +kernel
theorem c1213tl_closed : every (GhostNGram.checkLocal c1213M c1213S 2) c1213tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c1213tll c1213tlr (by decide +kernel) c1213tll_closed c1213tlr_closed
theorem c1213trl_closed : every (GhostNGram.checkLocal c1213M c1213S 2) c1213trl.values = true := by
  decide +kernel
theorem c1213trr_closed : every (GhostNGram.checkLocal c1213M c1213S 2) c1213trr.values = true := by
  decide +kernel
theorem c1213tr_closed : every (GhostNGram.checkLocal c1213M c1213S 2) c1213tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212211) c1213trl c1213trr (by decide +kernel) c1213trl_closed c1213trr_closed
theorem c1213t_closed : every (GhostNGram.checkLocal c1213M c1213S 2) c1213t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50162) c1213tl c1213tr (by decide +kernel) c1213tl_closed c1213tr_closed
noncomputable def c1213 : VerifiedNonhalting4 := ⟨c1213M,
  GhostNGram.check_neverHalts c1213M c1213S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1213t_closed)⟩
noncomputable def c1214M : Machine 4 := unpackMachine4 5013503217
noncomputable def c1214tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcccc400f100cc43f30cfcc033310ccc33c3000cc33030000c030300f0c33330
noncomputable def c1214tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x30fc8cff2333c8c0f2033c803f230cc8c032330c80ccd00334c0cd33334cf32
noncomputable def c1214tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3313) c1214tll c1214tlr
noncomputable def c1214trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcc3cf3cf3ccccf3033cf0cf3f3330f380cce33338cf0e33038c30e30338cfce
noncomputable def c1214trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x333cfcff3c3ccf0c33f30cfcf33f330f0fc3f3c0fcffcf300f0cc3f3f0f
noncomputable def c1214tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209907) c1214trl c1214trr
noncomputable def c1214t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49166) c1214tl c1214tr
noncomputable def c1214S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 4 3 2 0xcc3300), c1214t⟩
theorem c1214tll_closed : every (GhostNGram.checkLocal c1214M c1214S 2) c1214tll.values = true := by
  decide +kernel
theorem c1214tlr_closed : every (GhostNGram.checkLocal c1214M c1214S 2) c1214tlr.values = true := by
  decide +kernel
theorem c1214tl_closed : every (GhostNGram.checkLocal c1214M c1214S 2) c1214tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3313) c1214tll c1214tlr (by decide +kernel) c1214tll_closed c1214tlr_closed
theorem c1214trl_closed : every (GhostNGram.checkLocal c1214M c1214S 2) c1214trl.values = true := by
  decide +kernel
theorem c1214trr_closed : every (GhostNGram.checkLocal c1214M c1214S 2) c1214trr.values = true := by
  decide +kernel
theorem c1214tr_closed : every (GhostNGram.checkLocal c1214M c1214S 2) c1214tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209907) c1214trl c1214trr (by decide +kernel) c1214trl_closed c1214trr_closed
theorem c1214t_closed : every (GhostNGram.checkLocal c1214M c1214S 2) c1214t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49166) c1214tl c1214tr (by decide +kernel) c1214tl_closed c1214tr_closed
noncomputable def c1214 : VerifiedNonhalting4 := ⟨c1214M,
  GhostNGram.check_neverHalts c1214M c1214S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1214t_closed)⟩
noncomputable def c1215M : Machine 4 := unpackMachine4 5077503217
noncomputable def c1215tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc3300f0c33c3000cc33030000c0c0300c0c0cc30
noncomputable def c1215tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcccc403310ccc43f30cccc00f3033cc33f30
noncomputable def c1215tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13104) c1215tlll c1215tllr
noncomputable def c1215tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x333400cd303343cf10c3c730f1033c73cf1
noncomputable def c1215tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc80cf2333c8cf32300c8cc3230cc8c0f2
noncomputable def c1215tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52429) c1215tlrl c1215tlrr
noncomputable def c1215tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c1215tll c1215tlr
noncomputable def c1215trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x300ce30c3b0f0e33c38cc0ec0038c00ec303b030e
noncomputable def c1215trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xccccf3033cf0cf03cec3338ccce00f38c3ce
noncomputable def c1215trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3278) c1215trll c1215trlr
noncomputable def c1215trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc3c330fccc3f300fcc3cf3cf3ccfcf3c0f
noncomputable def c1215trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33f3f3ccf30f3ccccf3033c30cfcc33c3ccf
noncomputable def c1215trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212751) c1215trrl c1215trrr
noncomputable def c1215tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212787) c1215trl c1215trr
noncomputable def c1215t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50162) c1215tl c1215tr
noncomputable def c1215S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0xfcc3f0cc00), (unpackWindows 4 3 2 0xcc3300), c1215t⟩
theorem c1215tlll_closed : every (GhostNGram.checkLocal c1215M c1215S 2) c1215tlll.values = true := by
  decide +kernel
theorem c1215tllr_closed : every (GhostNGram.checkLocal c1215M c1215S 2) c1215tllr.values = true := by
  decide +kernel
theorem c1215tll_closed : every (GhostNGram.checkLocal c1215M c1215S 2) c1215tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13104) c1215tlll c1215tllr (by decide +kernel) c1215tlll_closed c1215tllr_closed
theorem c1215tlrl_closed : every (GhostNGram.checkLocal c1215M c1215S 2) c1215tlrl.values = true := by
  decide +kernel
theorem c1215tlrr_closed : every (GhostNGram.checkLocal c1215M c1215S 2) c1215tlrr.values = true := by
  decide +kernel
theorem c1215tlr_closed : every (GhostNGram.checkLocal c1215M c1215S 2) c1215tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52429) c1215tlrl c1215tlrr (by decide +kernel) c1215tlrl_closed c1215tlrr_closed
theorem c1215tl_closed : every (GhostNGram.checkLocal c1215M c1215S 2) c1215tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c1215tll c1215tlr (by decide +kernel) c1215tll_closed c1215tlr_closed
theorem c1215trll_closed : every (GhostNGram.checkLocal c1215M c1215S 2) c1215trll.values = true := by
  decide +kernel
theorem c1215trlr_closed : every (GhostNGram.checkLocal c1215M c1215S 2) c1215trlr.values = true := by
  decide +kernel
theorem c1215trl_closed : every (GhostNGram.checkLocal c1215M c1215S 2) c1215trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3278) c1215trll c1215trlr (by decide +kernel) c1215trll_closed c1215trlr_closed
theorem c1215trrl_closed : every (GhostNGram.checkLocal c1215M c1215S 2) c1215trrl.values = true := by
  decide +kernel
theorem c1215trrr_closed : every (GhostNGram.checkLocal c1215M c1215S 2) c1215trrr.values = true := by
  decide +kernel
theorem c1215trr_closed : every (GhostNGram.checkLocal c1215M c1215S 2) c1215trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212751) c1215trrl c1215trrr (by decide +kernel) c1215trrl_closed c1215trrr_closed
theorem c1215tr_closed : every (GhostNGram.checkLocal c1215M c1215S 2) c1215tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212787) c1215trl c1215trr (by decide +kernel) c1215trl_closed c1215trr_closed
theorem c1215t_closed : every (GhostNGram.checkLocal c1215M c1215S 2) c1215t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50162) c1215tl c1215tr (by decide +kernel) c1215tl_closed c1215tr_closed
noncomputable def c1215 : VerifiedNonhalting4 := ⟨c1215M,
  GhostNGram.check_neverHalts c1215M c1215S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1215t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part196
