import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part138
noncomputable def c1825M : Machine 4 := unpackMachine4 21215043237
noncomputable def c1825tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x1b140def7a80000ad56471b1400037a86c5001bdea0078800040c00000000600f1400001800000ad54600078ab5540c
noncomputable def c1825tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xed8806a45c0024f56b95007c3d5ae54036201a917007c0d5ae54000ead57110f140d5ae540024356b950f143d5ae54
noncomputable def c1825tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1860859525032) c1825tlll c1825tllr
noncomputable def c1825tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xf8e006abe88b62f7a917228e006abe804b801aafa00d8bdea45c036237a9170ed88dea45c8b6237a9170ed8bdea45c
noncomputable def c1825tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x1e2000d48400000032010001aa8c80412e3deabe804b837aafa0f8e0deabe88a38f7aafa0f8e3deabe8
noncomputable def c1825tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2374594636776) c1825tlrl c1825tlrr
noncomputable def c1825tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2394578920540) c1825tll c1825tlr
noncomputable def c1825trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xf140d575710362f7bd484ed8bdef5218b62f7bd484ed88def5213b6201bd4862d8806f521036237bd4862d88def521
noncomputable def c1825trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x68dead4600015190e08078aaea6a2000e01ab51807c3d5757101f0355d5c4f143d575710024f55d5c40000064382
noncomputable def c1825trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2429908337) c1825trll c1825trlr
noncomputable def c1825trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xd5aa9f000eaba9b880038003893000faa8e24cf16bdead463c5a37ab518006bdead4601daf7ab5180002aea6ca
noncomputable def c1825trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x1e2f56aadc0003d5aab7000ef56aadc076bd578ab01da355e2acf168d578ab001af55e2acf16bd578ab
noncomputable def c1825trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1758820523) c1825trrl c1825trrr
noncomputable def c1825tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 31824194886) c1825trl c1825trr
noncomputable def c1825t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 58116732193) c1825tl c1825tr
noncomputable def c1825S : GhostNGram.Certificate 4 := ⟨(unpackWindows 14 3 5 0x1ead0d5a7aae355d5aabdef1bde01bdef50dea00d5aa8c0018000), (unpackWindows 12 3 5 0x1f0004a2d89db1036203c4f1680ed001a78a00038000), c1825t⟩
theorem c1825tlll_closed : every (GhostNGram.checkLocal c1825M c1825S 2) c1825tlll.values = true := by
  decide +kernel
theorem c1825tllr_closed : every (GhostNGram.checkLocal c1825M c1825S 2) c1825tllr.values = true := by
  decide +kernel
theorem c1825tll_closed : every (GhostNGram.checkLocal c1825M c1825S 2) c1825tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1860859525032) c1825tlll c1825tllr (by decide +kernel) c1825tlll_closed c1825tllr_closed
theorem c1825tlrl_closed : every (GhostNGram.checkLocal c1825M c1825S 2) c1825tlrl.values = true := by
  decide +kernel
theorem c1825tlrr_closed : every (GhostNGram.checkLocal c1825M c1825S 2) c1825tlrr.values = true := by
  decide +kernel
theorem c1825tlr_closed : every (GhostNGram.checkLocal c1825M c1825S 2) c1825tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2374594636776) c1825tlrl c1825tlrr (by decide +kernel) c1825tlrl_closed c1825tlrr_closed
theorem c1825tl_closed : every (GhostNGram.checkLocal c1825M c1825S 2) c1825tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2394578920540) c1825tll c1825tlr (by decide +kernel) c1825tll_closed c1825tlr_closed
theorem c1825trll_closed : every (GhostNGram.checkLocal c1825M c1825S 2) c1825trll.values = true := by
  decide +kernel
theorem c1825trlr_closed : every (GhostNGram.checkLocal c1825M c1825S 2) c1825trlr.values = true := by
  decide +kernel
theorem c1825trl_closed : every (GhostNGram.checkLocal c1825M c1825S 2) c1825trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2429908337) c1825trll c1825trlr (by decide +kernel) c1825trll_closed c1825trlr_closed
theorem c1825trrl_closed : every (GhostNGram.checkLocal c1825M c1825S 2) c1825trrl.values = true := by
  decide +kernel
theorem c1825trrr_closed : every (GhostNGram.checkLocal c1825M c1825S 2) c1825trrr.values = true := by
  decide +kernel
theorem c1825trr_closed : every (GhostNGram.checkLocal c1825M c1825S 2) c1825trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1758820523) c1825trrl c1825trrr (by decide +kernel) c1825trrl_closed c1825trrr_closed
theorem c1825tr_closed : every (GhostNGram.checkLocal c1825M c1825S 2) c1825tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 31824194886) c1825trl c1825trr (by decide +kernel) c1825trl_closed c1825trr_closed
theorem c1825t_closed : every (GhostNGram.checkLocal c1825M c1825S 2) c1825t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 58116732193) c1825tl c1825tr (by decide +kernel) c1825tl_closed c1825tr_closed
noncomputable def c1825 : VerifiedNonhalting4 := ⟨c1825M,
  GhostNGram.check_neverHalts c1825M c1825S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1825t_closed)⟩
noncomputable def c1826M : Machine 4 := unpackMachine4 22495043237
noncomputable def c1826tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3f030f30cf0fc3cff03c033cf30f03c3cc30000c3c030f0cc3ccf0
noncomputable def c1826tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3cf3030fc330e0fc3830f33cf04ffc100304f0c13f3040332
noncomputable def c1826t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65292) c1826tl c1826tr
noncomputable def c1826S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c1826t⟩
theorem c1826tl_closed : every (GhostNGram.checkLocal c1826M c1826S 2) c1826tl.values = true := by
  decide +kernel
theorem c1826tr_closed : every (GhostNGram.checkLocal c1826M c1826S 2) c1826tr.values = true := by
  decide +kernel
theorem c1826t_closed : every (GhostNGram.checkLocal c1826M c1826S 2) c1826t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65292) c1826tl c1826tr (by decide +kernel) c1826tl_closed c1826tr_closed
noncomputable def c1826 : VerifiedNonhalting4 := ⟨c1826M,
  GhostNGram.check_neverHalts c1826M c1826S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1826t_closed)⟩
noncomputable def c1827M : Machine 4 := unpackMachine4 741587237
noncomputable def c1827tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x300c13c30433ccccf3000c1c0030f00c000c3c0303c3c0c0cc
noncomputable def c1827tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30f3cc3cc0ffec3ff8cffe30cc8333eccff40332c0ccb333e
noncomputable def c1827t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13309) c1827tl c1827tr
noncomputable def c1827S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0x3f30ccc00), c1827t⟩
theorem c1827tl_closed : every (GhostNGram.checkLocal c1827M c1827S 2) c1827tl.values = true := by
  decide +kernel
theorem c1827tr_closed : every (GhostNGram.checkLocal c1827M c1827S 2) c1827tr.values = true := by
  decide +kernel
theorem c1827t_closed : every (GhostNGram.checkLocal c1827M c1827S 2) c1827t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13309) c1827tl c1827tr (by decide +kernel) c1827tl_closed c1827tr_closed
noncomputable def c1827 : VerifiedNonhalting4 := ⟨c1827M,
  GhostNGram.check_neverHalts c1827M c1827S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1827t_closed)⟩
noncomputable def c1828M : Machine 4 := unpackMachine4 744643237
noncomputable def c1828t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f3e33cc3320cf8f3e0304cc100c3030f033cc1
noncomputable def c1828S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1828t⟩
theorem c1828t_closed : every (GhostNGram.checkLocal c1828M c1828S 1) c1828t.values = true := by
  decide +kernel
noncomputable def c1828 : VerifiedNonhalting4 := ⟨c1828M,
  GhostNGram.check_neverHalts c1828M c1828S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1828t_closed)⟩
noncomputable def c1829M : Machine 4 := unpackMachine4 2027843237
noncomputable def c1829t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33cfc0f3cfbcf20cfbf3e0cc8cc1f307c0c00c30300304cf2
noncomputable def c1829S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1829t⟩
theorem c1829t_closed : every (GhostNGram.checkLocal c1829M c1829S 1) c1829t.values = true := by
  decide +kernel
noncomputable def c1829 : VerifiedNonhalting4 := ⟨c1829M,
  GhostNGram.check_neverHalts c1829M c1829S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1829t_closed)⟩
noncomputable def c1830M : Machine 4 := unpackMachine4 8427843237
noncomputable def c1830t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c0ffcf8cf30cf8cf2f3c8f3ef3040c13304c0c00c3030f030332
noncomputable def c1830S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1830t⟩
theorem c1830t_closed : every (GhostNGram.checkLocal c1830M c1830S 1) c1830t.values = true := by
  decide +kernel
noncomputable def c1830 : VerifiedNonhalting4 := ⟨c1830M,
  GhostNGram.check_neverHalts c1830M c1830S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1830t_closed)⟩
noncomputable def c1831M : Machine 4 := unpackMachine4 21227843237
noncomputable def c1831tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cc10cc80c1c304cc1f030ccc00c3030c033ccc
noncomputable def c1831tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cf3f0fcf3efcf8cf3f3c833e3ccbf3233cb33e
noncomputable def c1831t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c1831tl c1831tr
noncomputable def c1831S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1831t⟩
theorem c1831tl_closed : every (GhostNGram.checkLocal c1831M c1831S 1) c1831tl.values = true := by
  decide +kernel
theorem c1831tr_closed : every (GhostNGram.checkLocal c1831M c1831S 1) c1831tr.values = true := by
  decide +kernel
theorem c1831t_closed : every (GhostNGram.checkLocal c1831M c1831S 1) c1831t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c1831tl c1831tr (by decide +kernel) c1831tl_closed c1831tr_closed
noncomputable def c1831 : VerifiedNonhalting4 := ⟨c1831M,
  GhostNGram.check_neverHalts c1831M c1831S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1831t_closed)⟩
noncomputable def c1832M : Machine 4 := unpackMachine4 25067843237
noncomputable def c1832tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf330cc3333cccc033c0c00c303000300cc
noncomputable def c1832tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcc8332ccc8f32c304cc13f33fcc0307cc1
noncomputable def c1832tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13260) c1832tll c1832tlr
noncomputable def c1832trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcff3e33cfcf30cfb33ef3c8ff2ffc8f3e
noncomputable def c1832trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff0fff3ff3ffccff3fcfff3f0ffcff
noncomputable def c1832tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13299) c1832trl c1832trr
noncomputable def c1832t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c1832tl c1832tr
noncomputable def c1832S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1832t⟩
theorem c1832tll_closed : every (GhostNGram.checkLocal c1832M c1832S 1) c1832tll.values = true := by
  decide +kernel
theorem c1832tlr_closed : every (GhostNGram.checkLocal c1832M c1832S 1) c1832tlr.values = true := by
  decide +kernel
theorem c1832tl_closed : every (GhostNGram.checkLocal c1832M c1832S 1) c1832tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13260) c1832tll c1832tlr (by decide +kernel) c1832tll_closed c1832tlr_closed
theorem c1832trl_closed : every (GhostNGram.checkLocal c1832M c1832S 1) c1832trl.values = true := by
  decide +kernel
theorem c1832trr_closed : every (GhostNGram.checkLocal c1832M c1832S 1) c1832trr.values = true := by
  decide +kernel
theorem c1832tr_closed : every (GhostNGram.checkLocal c1832M c1832S 1) c1832tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13299) c1832trl c1832trr (by decide +kernel) c1832trl_closed c1832trr_closed
theorem c1832t_closed : every (GhostNGram.checkLocal c1832M c1832S 1) c1832t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c1832tl c1832tr (by decide +kernel) c1832tl_closed c1832tr_closed
noncomputable def c1832 : VerifiedNonhalting4 := ⟨c1832M,
  GhostNGram.check_neverHalts c1832M c1832S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1832t_closed)⟩
noncomputable def c1833M : Machine 4 := unpackMachine4 751043237
noncomputable def c1833t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33cfcf30cf8f3efcf8cc1f307c0c00c30300304332
noncomputable def c1833S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1833t⟩
theorem c1833t_closed : every (GhostNGram.checkLocal c1833M c1833S 1) c1833t.values = true := by
  decide +kernel
noncomputable def c1833 : VerifiedNonhalting4 := ⟨c1833M,
  GhostNGram.check_neverHalts c1833M c1833S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1833t_closed)⟩
noncomputable def c1834M : Machine 4 := unpackMachine4 757443237
noncomputable def c1834tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x30c30f00cfc030030c003c300f0000c30030f00c3c00c
noncomputable def c1834tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c30400c130307c0c10f330fccc3c333f0cc03333fccc
noncomputable def c1834tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246540) c1834tll c1834tlr
noncomputable def c1834trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3fccbf33203cc83f3200cc8333200f04c3c1f0f04f332
noncomputable def c1834trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f3f3fc3cc33f33cfcc30f30ccf8f33efccf8f0f3
noncomputable def c1834tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261938) c1834trl c1834trr
noncomputable def c1834t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258241) c1834tl c1834tr
noncomputable def c1834S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0x3c3300), (unpackWindows 6 3 2 0xfcf0fc300), c1834t⟩
theorem c1834tll_closed : every (GhostNGram.checkLocal c1834M c1834S 2) c1834tll.values = true := by
  decide +kernel
theorem c1834tlr_closed : every (GhostNGram.checkLocal c1834M c1834S 2) c1834tlr.values = true := by
  decide +kernel
theorem c1834tl_closed : every (GhostNGram.checkLocal c1834M c1834S 2) c1834tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246540) c1834tll c1834tlr (by decide +kernel) c1834tll_closed c1834tlr_closed
theorem c1834trl_closed : every (GhostNGram.checkLocal c1834M c1834S 2) c1834trl.values = true := by
  decide +kernel
theorem c1834trr_closed : every (GhostNGram.checkLocal c1834M c1834S 2) c1834trr.values = true := by
  decide +kernel
theorem c1834tr_closed : every (GhostNGram.checkLocal c1834M c1834S 2) c1834tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261938) c1834trl c1834trr (by decide +kernel) c1834trl_closed c1834trr_closed
theorem c1834t_closed : every (GhostNGram.checkLocal c1834M c1834S 2) c1834t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258241) c1834tl c1834tr (by decide +kernel) c1834tl_closed c1834tr_closed
noncomputable def c1834 : VerifiedNonhalting4 := ⟨c1834M,
  GhostNGram.check_neverHalts c1834M c1834S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1834t_closed)⟩
noncomputable def c1835M : Machine 4 := unpackMachine4 760715237
noncomputable def c1835tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf30c3fc303ff00cfc3cff03c033ccf00f3c3c0f0000c3c0300c3c3c3f0
noncomputable def c1835tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x30f30f3cc03330ccf83f3e03ccc03cd03f34ffc13c304f3c1033340332
noncomputable def c1835t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 193) c1835tl c1835tr
noncomputable def c1835S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0xf0c0), c1835t⟩
theorem c1835tl_closed : every (GhostNGram.checkLocal c1835M c1835S 2) c1835tl.values = true := by
  decide +kernel
theorem c1835tr_closed : every (GhostNGram.checkLocal c1835M c1835S 2) c1835tr.values = true := by
  decide +kernel
theorem c1835t_closed : every (GhostNGram.checkLocal c1835M c1835S 2) c1835t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 193) c1835tl c1835tr (by decide +kernel) c1835tl_closed c1835tr_closed
noncomputable def c1835 : VerifiedNonhalting4 := ⟨c1835M,
  GhostNGram.check_neverHalts c1835M c1835S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1835t_closed)⟩
noncomputable def c1836M : Machine 4 := unpackMachine4 2043843237
noncomputable def c1836tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc333f0c033030cc033c0ccc333f0c3c03f0ccc0030c0c033003c000c
noncomputable def c1836tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f32ccc8f32ff073c13f04332f3070c13307fcc0f333cc03043c1
noncomputable def c1836tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15564) c1836tll c1836tlr
noncomputable def c1836trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cfec3f8cfefcfb33e3cf80feffcb3f23fcbcf2c3c8cf20fc833e
noncomputable def c1836trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fcff33cfcffc3fc0f3c3cccfffcfcf33fcfffecff8ffe33ccc0f
noncomputable def c1836tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1022) c1836trl c1836trr
noncomputable def c1836t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c1836tl c1836tr
noncomputable def c1836S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c1836t⟩
theorem c1836tll_closed : every (GhostNGram.checkLocal c1836M c1836S 1) c1836tll.values = true := by
  decide +kernel
theorem c1836tlr_closed : every (GhostNGram.checkLocal c1836M c1836S 1) c1836tlr.values = true := by
  decide +kernel
theorem c1836tl_closed : every (GhostNGram.checkLocal c1836M c1836S 1) c1836tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15564) c1836tll c1836tlr (by decide +kernel) c1836tll_closed c1836tlr_closed
theorem c1836trl_closed : every (GhostNGram.checkLocal c1836M c1836S 1) c1836trl.values = true := by
  decide +kernel
theorem c1836trr_closed : every (GhostNGram.checkLocal c1836M c1836S 1) c1836trr.values = true := by
  decide +kernel
theorem c1836tr_closed : every (GhostNGram.checkLocal c1836M c1836S 1) c1836tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1022) c1836trl c1836trr (by decide +kernel) c1836trl_closed c1836trr_closed
theorem c1836t_closed : every (GhostNGram.checkLocal c1836M c1836S 1) c1836t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c1836tl c1836tr (by decide +kernel) c1836tl_closed c1836tr_closed
noncomputable def c1836 : VerifiedNonhalting4 := ⟨c1836M,
  GhostNGram.check_neverHalts c1836M c1836S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1836t_closed)⟩
noncomputable def c1837M : Machine 4 := unpackMachine4 5883843237
noncomputable def c1837tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0xf08006a9b60000354de78003806a9b600000190e0a1068003521ac1a000d4840002a6f3820000000c806106800040cac1a00010320d4000018000000000600ed4000018001da00010300768003521
noncomputable def c1837tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x856a01aa13eb5a806a84f01e001aa13eb5800036ab000e354e0fcf0a806a84f3c20000daaeb5a8d53ac2000e000da4cf0a8d53ac2ad6001aa6d80780d53ac2856a354eb0a15800036ab
noncomputable def c1837t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2291365489078) c1837tl c1837tr
noncomputable def c1837S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x1aa601a80018000), (unpackWindows 12 3 5 0xad6b0ad4f0ad6b085607840078560d841a03b40038000), c1837t⟩
theorem c1837tl_closed : every (GhostNGram.checkLocal c1837M c1837S 2) c1837tl.values = true := by
  decide +kernel
theorem c1837tr_closed : every (GhostNGram.checkLocal c1837M c1837S 2) c1837tr.values = true := by
  decide +kernel
theorem c1837t_closed : every (GhostNGram.checkLocal c1837M c1837S 2) c1837t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2291365489078) c1837tl c1837tr (by decide +kernel) c1837tl_closed c1837tr_closed
noncomputable def c1837 : VerifiedNonhalting4 := ⟨c1837M,
  GhostNGram.check_neverHalts c1837M c1837S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1837t_closed)⟩
noncomputable def c1838M : Machine 4 := unpackMachine4 8443843237
noncomputable def c1838tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfc3330c3c33c0cc030c0c0c333f0c3c03f0ccc0030c0c033003c000c
noncomputable def c1838tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3cc8332ccc8fc10f073c1ff04cc103070c1cf330ccf3303ccff33cc1
noncomputable def c1838tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 204) c1838tll c1838tlr
noncomputable def c1838trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3fb0fe33fbf3eccf8f3e03fbff2cfc8ff2f3c80f2c3c8cf20fc833e
noncomputable def c1838trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fcff33cfcffc3fc0f3c3cccfffcfcf33fcfffecff8ffe33ccc0f
noncomputable def c1838tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1022) c1838trl c1838trr
noncomputable def c1838t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c1838tl c1838tr
noncomputable def c1838S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c1838t⟩
theorem c1838tll_closed : every (GhostNGram.checkLocal c1838M c1838S 1) c1838tll.values = true := by
  decide +kernel
theorem c1838tlr_closed : every (GhostNGram.checkLocal c1838M c1838S 1) c1838tlr.values = true := by
  decide +kernel
theorem c1838tl_closed : every (GhostNGram.checkLocal c1838M c1838S 1) c1838tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 204) c1838tll c1838tlr (by decide +kernel) c1838tll_closed c1838tlr_closed
theorem c1838trl_closed : every (GhostNGram.checkLocal c1838M c1838S 1) c1838trl.values = true := by
  decide +kernel
theorem c1838trr_closed : every (GhostNGram.checkLocal c1838M c1838S 1) c1838trr.values = true := by
  decide +kernel
theorem c1838tr_closed : every (GhostNGram.checkLocal c1838M c1838S 1) c1838tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1022) c1838trl c1838trr (by decide +kernel) c1838trl_closed c1838trr_closed
theorem c1838t_closed : every (GhostNGram.checkLocal c1838M c1838S 1) c1838t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c1838tl c1838tr (by decide +kernel) c1838tl_closed c1838tr_closed
noncomputable def c1838 : VerifiedNonhalting4 := ⟨c1838M,
  GhostNGram.check_neverHalts c1838M c1838S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1838t_closed)⟩
noncomputable def c1839M : Machine 4 := unpackMachine4 11003843237
noncomputable def c1839tlll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfc30f00fc333000c30300cc00f0
noncomputable def c1839tllr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3300ccc33330cc033c0c0c33f0c
noncomputable def c1839tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12) c1839tlll c1839tllr
noncomputable def c1839tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3cbf3203cb332ff043323ccb3c1f3043c1c3073ccff300c13304fc1
noncomputable def c1839tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 972) c1839tll c1839tlr
noncomputable def c1839trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x33f80fec3f8f3e0cfb33efcf8c3e00fb03e3fcbcf20fcb3f2ffcbc3e
noncomputable def c1839trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff3fccf3f3ff0ff03cf0f333fff3f3ccff3fff83fecff8ffe33ccc0f
noncomputable def c1839tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15614) c1839trl c1839trr
noncomputable def c1839t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c1839tl c1839tr
noncomputable def c1839S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c1839t⟩
theorem c1839tlll_closed : every (GhostNGram.checkLocal c1839M c1839S 1) c1839tlll.values = true := by
  decide +kernel
theorem c1839tllr_closed : every (GhostNGram.checkLocal c1839M c1839S 1) c1839tllr.values = true := by
  decide +kernel
theorem c1839tll_closed : every (GhostNGram.checkLocal c1839M c1839S 1) c1839tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12) c1839tlll c1839tllr (by decide +kernel) c1839tlll_closed c1839tllr_closed
theorem c1839tlr_closed : every (GhostNGram.checkLocal c1839M c1839S 1) c1839tlr.values = true := by
  decide +kernel
theorem c1839tl_closed : every (GhostNGram.checkLocal c1839M c1839S 1) c1839tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 972) c1839tll c1839tlr (by decide +kernel) c1839tll_closed c1839tlr_closed
theorem c1839trl_closed : every (GhostNGram.checkLocal c1839M c1839S 1) c1839trl.values = true := by
  decide +kernel
theorem c1839trr_closed : every (GhostNGram.checkLocal c1839M c1839S 1) c1839trr.values = true := by
  decide +kernel
theorem c1839tr_closed : every (GhostNGram.checkLocal c1839M c1839S 1) c1839tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15614) c1839trl c1839trr (by decide +kernel) c1839trl_closed c1839trr_closed
theorem c1839t_closed : every (GhostNGram.checkLocal c1839M c1839S 1) c1839t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c1839tl c1839tr (by decide +kernel) c1839tl_closed c1839tr_closed
noncomputable def c1839 : VerifiedNonhalting4 := ⟨c1839M,
  GhostNGram.check_neverHalts c1839M c1839S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1839t_closed)⟩
noncomputable def c1840M : Machine 4 := unpackMachine4 14843843237
noncomputable def c1840tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc13c304f00c3cc30ff0cf33c3c3f0000c3c030f03c3cff0
noncomputable def c1840tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf3fc30f30f3cc30ff0ccf83f3e3ff04033200fc80cfe
noncomputable def c1840t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62401) c1840tl c1840tr
noncomputable def c1840S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0xf0c0), c1840t⟩
theorem c1840tl_closed : every (GhostNGram.checkLocal c1840M c1840S 2) c1840tl.values = true := by
  decide +kernel
theorem c1840tr_closed : every (GhostNGram.checkLocal c1840M c1840S 2) c1840tr.values = true := by
  decide +kernel
theorem c1840t_closed : every (GhostNGram.checkLocal c1840M c1840S 2) c1840t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62401) c1840tl c1840tr (by decide +kernel) c1840tl_closed c1840tr_closed
noncomputable def c1840 : VerifiedNonhalting4 := ⟨c1840M,
  GhostNGram.check_neverHalts c1840M c1840S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1840t_closed)⟩
noncomputable def c1841M : Machine 4 := unpackMachine4 17403843237
noncomputable def c1841tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xff0cf3fc0f00c3cc33ccf0000c3c030f03c3c3f0
noncomputable def c1841tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf33e03fc8f03e0ccf803323c304f3c13ff0403f2
noncomputable def c1841tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 193) c1841tll c1841tlr
noncomputable def c1841trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf3fe3f3f803fe0cff80cfe3fcf830fe3c3f83cfe
noncomputable def c1841trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfffc3cff0cffc3cf30fff8fffe0c3cc30ff
noncomputable def c1841tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4094) c1841trl c1841trr
noncomputable def c1841t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16190) c1841tl c1841tr
noncomputable def c1841S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0xf0c0), c1841t⟩
theorem c1841tll_closed : every (GhostNGram.checkLocal c1841M c1841S 2) c1841tll.values = true := by
  decide +kernel
theorem c1841tlr_closed : every (GhostNGram.checkLocal c1841M c1841S 2) c1841tlr.values = true := by
  decide +kernel
theorem c1841tl_closed : every (GhostNGram.checkLocal c1841M c1841S 2) c1841tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 193) c1841tll c1841tlr (by decide +kernel) c1841tll_closed c1841tlr_closed
theorem c1841trl_closed : every (GhostNGram.checkLocal c1841M c1841S 2) c1841trl.values = true := by
  decide +kernel
theorem c1841trr_closed : every (GhostNGram.checkLocal c1841M c1841S 2) c1841trr.values = true := by
  decide +kernel
theorem c1841tr_closed : every (GhostNGram.checkLocal c1841M c1841S 2) c1841tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4094) c1841trl c1841trr (by decide +kernel) c1841trl_closed c1841trr_closed
theorem c1841t_closed : every (GhostNGram.checkLocal c1841M c1841S 2) c1841t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16190) c1841tl c1841tr (by decide +kernel) c1841tl_closed c1841tr_closed
noncomputable def c1841 : VerifiedNonhalting4 := ⟨c1841M,
  GhostNGram.check_neverHalts c1841M c1841S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1841t_closed)⟩
noncomputable def c1842M : Machine 4 := unpackMachine4 18683843237
noncomputable def c1842tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x15abce080000d5379e8c5a000d48400000643820000a9bce0a316800040c0000000c8062d4000018000000000600ed4000018001da00010300768003521
noncomputable def c1842tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x8c62a9d6b18003ceb5ac6000ea9d6b18078aa75ac63c62a9d6b180788d53ac63c62354eb18f18806a9b600015ad5e78003806a9b68c6201aa6da3188d53ac6
noncomputable def c1842tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 82532254) c1842tll c1842tlr
noncomputable def c1842trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xf3ad62fc003d6b58bf3c62000daae31880036ab000e354e2fcf18d6b5ac68c635ad6b18003d6b5ac63c633ad6b1a318ceb5ac601e35ad6b180038003693
noncomputable def c1842trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x3c635ad635e318d6b58d73c633ad635e318ceb58d701e35ad635cf18aa758d78c62a9d635e3188d538d78c6201aa33cf188d538d701e2a9d635c078ceb58d7
noncomputable def c1842tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 32346908879) c1842trl c1842trr
noncomputable def c1842t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 32429005510) c1842tl c1842tr
noncomputable def c1842S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x15ad675aaa751aa601a80018000), (unpackWindows 7 3 5 0x118c4f1880f18c5a03b40038000), c1842t⟩
theorem c1842tll_closed : every (GhostNGram.checkLocal c1842M c1842S 2) c1842tll.values = true := by
  decide +kernel
theorem c1842tlr_closed : every (GhostNGram.checkLocal c1842M c1842S 2) c1842tlr.values = true := by
  decide +kernel
theorem c1842tl_closed : every (GhostNGram.checkLocal c1842M c1842S 2) c1842tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 82532254) c1842tll c1842tlr (by decide +kernel) c1842tll_closed c1842tlr_closed
theorem c1842trl_closed : every (GhostNGram.checkLocal c1842M c1842S 2) c1842trl.values = true := by
  decide +kernel
theorem c1842trr_closed : every (GhostNGram.checkLocal c1842M c1842S 2) c1842trr.values = true := by
  decide +kernel
theorem c1842tr_closed : every (GhostNGram.checkLocal c1842M c1842S 2) c1842tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 32346908879) c1842trl c1842trr (by decide +kernel) c1842trl_closed c1842trr_closed
theorem c1842t_closed : every (GhostNGram.checkLocal c1842M c1842S 2) c1842t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 32429005510) c1842tl c1842tr (by decide +kernel) c1842tl_closed c1842tr_closed
noncomputable def c1842 : VerifiedNonhalting4 := ⟨c1842M,
  GhostNGram.check_neverHalts c1842M c1842S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1842t_closed)⟩
noncomputable def c1843M : Machine 4 := unpackMachine4 21243843237
noncomputable def c1843tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc333f0c033030cc033c0ccc333f0c3c03f0ccc0030c0c033003c000c
noncomputable def c1843tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3cc8332ccc8fc10f073c1ff04cc103070c13f33ccc0f333ccff33cc1
noncomputable def c1843tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3276) c1843tll c1843tlr
noncomputable def c1843trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3fb0fe33fbf3eccf8f3e03fbff2cfc8ff2f3c80f2c3c8cf20fc833e
noncomputable def c1843trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ffff3fcffffcffc3f3cfccffffcfcf33fcfffecff8ffe33ccc3f
noncomputable def c1843tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1022) c1843trl c1843trr
noncomputable def c1843t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c1843tl c1843tr
noncomputable def c1843S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c1843t⟩
theorem c1843tll_closed : every (GhostNGram.checkLocal c1843M c1843S 1) c1843tll.values = true := by
  decide +kernel
theorem c1843tlr_closed : every (GhostNGram.checkLocal c1843M c1843S 1) c1843tlr.values = true := by
  decide +kernel
theorem c1843tl_closed : every (GhostNGram.checkLocal c1843M c1843S 1) c1843tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3276) c1843tll c1843tlr (by decide +kernel) c1843tll_closed c1843tlr_closed
theorem c1843trl_closed : every (GhostNGram.checkLocal c1843M c1843S 1) c1843trl.values = true := by
  decide +kernel
theorem c1843trr_closed : every (GhostNGram.checkLocal c1843M c1843S 1) c1843trr.values = true := by
  decide +kernel
theorem c1843tr_closed : every (GhostNGram.checkLocal c1843M c1843S 1) c1843tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1022) c1843trl c1843trr (by decide +kernel) c1843trl_closed c1843trr_closed
theorem c1843t_closed : every (GhostNGram.checkLocal c1843M c1843S 1) c1843t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c1843tl c1843tr (by decide +kernel) c1843tl_closed c1843tr_closed
noncomputable def c1843 : VerifiedNonhalting4 := ⟨c1843M,
  GhostNGram.check_neverHalts c1843M c1843S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1843t_closed)⟩
noncomputable def c1844M : Machine 4 := unpackMachine4 23803843237
noncomputable def c1844tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc333f0c033030cc033c0ccc333f0c3c03f0ccc0030c0c033003c000c
noncomputable def c1844tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f32ccc8f32ff073c13f04332f3070c13307fcc0f333cc03043c1
noncomputable def c1844tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15564) c1844tll c1844tlr
noncomputable def c1844trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cfec3f8cfefcfb33e3cf80feffcb3f23fcbcf2c3c8cf20fc833e
noncomputable def c1844trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ffff3fcffffcffc3f3cfccffffcfcf33fcfffecff8ffe33ccc3f
noncomputable def c1844tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1022) c1844trl c1844trr
noncomputable def c1844t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c1844tl c1844tr
noncomputable def c1844S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c1844t⟩
theorem c1844tll_closed : every (GhostNGram.checkLocal c1844M c1844S 1) c1844tll.values = true := by
  decide +kernel
theorem c1844tlr_closed : every (GhostNGram.checkLocal c1844M c1844S 1) c1844tlr.values = true := by
  decide +kernel
theorem c1844tl_closed : every (GhostNGram.checkLocal c1844M c1844S 1) c1844tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15564) c1844tll c1844tlr (by decide +kernel) c1844tll_closed c1844tlr_closed
theorem c1844trl_closed : every (GhostNGram.checkLocal c1844M c1844S 1) c1844trl.values = true := by
  decide +kernel
theorem c1844trr_closed : every (GhostNGram.checkLocal c1844M c1844S 1) c1844trr.values = true := by
  decide +kernel
theorem c1844tr_closed : every (GhostNGram.checkLocal c1844M c1844S 1) c1844tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1022) c1844trl c1844trr (by decide +kernel) c1844trl_closed c1844trr_closed
theorem c1844t_closed : every (GhostNGram.checkLocal c1844M c1844S 1) c1844t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c1844tl c1844tr (by decide +kernel) c1844tl_closed c1844tr_closed
noncomputable def c1844 : VerifiedNonhalting4 := ⟨c1844M,
  GhostNGram.check_neverHalts c1844M c1844S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1844t_closed)⟩
noncomputable def c1845M : Machine 4 := unpackMachine4 25083843237
noncomputable def c1845tlll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcc3c03f0cfc333000c30300cc00f0
noncomputable def c1845tllr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3330cc3333f0cf03030ccc300cc
noncomputable def c1845tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12300) c1845tlll c1845tllr
noncomputable def c1845tlrl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf04cc1f3040c1cf30fccff330c1
noncomputable def c1845tlrr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3cbf3203cb3323f07fc10cc8f32
noncomputable def c1845tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13249) c1845tlrl c1845tlrr
noncomputable def c1845tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 972) c1845tll c1845tlr
noncomputable def c1845trll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cf833eccf8ff2f3c83f2cfcbff2
noncomputable def c1845trlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffb3fe3ffbcfe03fb0fe33f83fe
noncomputable def c1845trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16190) c1845trll c1845trlr
noncomputable def c1845trrl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cfcc3ff0fcff3f3cc3f3cfcfff3
noncomputable def c1845trrr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffff3ff3fffcff03ff0ff33fc3ff
noncomputable def c1845trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16191) c1845trrl c1845trrr
noncomputable def c1845tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3315) c1845trl c1845trr
noncomputable def c1845t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c1845tl c1845tr
noncomputable def c1845S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c1845t⟩
theorem c1845tlll_closed : every (GhostNGram.checkLocal c1845M c1845S 1) c1845tlll.values = true := by
  decide +kernel
theorem c1845tllr_closed : every (GhostNGram.checkLocal c1845M c1845S 1) c1845tllr.values = true := by
  decide +kernel
theorem c1845tll_closed : every (GhostNGram.checkLocal c1845M c1845S 1) c1845tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12300) c1845tlll c1845tllr (by decide +kernel) c1845tlll_closed c1845tllr_closed
theorem c1845tlrl_closed : every (GhostNGram.checkLocal c1845M c1845S 1) c1845tlrl.values = true := by
  decide +kernel
theorem c1845tlrr_closed : every (GhostNGram.checkLocal c1845M c1845S 1) c1845tlrr.values = true := by
  decide +kernel
theorem c1845tlr_closed : every (GhostNGram.checkLocal c1845M c1845S 1) c1845tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13249) c1845tlrl c1845tlrr (by decide +kernel) c1845tlrl_closed c1845tlrr_closed
theorem c1845tl_closed : every (GhostNGram.checkLocal c1845M c1845S 1) c1845tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 972) c1845tll c1845tlr (by decide +kernel) c1845tll_closed c1845tlr_closed
theorem c1845trll_closed : every (GhostNGram.checkLocal c1845M c1845S 1) c1845trll.values = true := by
  decide +kernel
theorem c1845trlr_closed : every (GhostNGram.checkLocal c1845M c1845S 1) c1845trlr.values = true := by
  decide +kernel
theorem c1845trl_closed : every (GhostNGram.checkLocal c1845M c1845S 1) c1845trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16190) c1845trll c1845trlr (by decide +kernel) c1845trll_closed c1845trlr_closed
theorem c1845trrl_closed : every (GhostNGram.checkLocal c1845M c1845S 1) c1845trrl.values = true := by
  decide +kernel
theorem c1845trrr_closed : every (GhostNGram.checkLocal c1845M c1845S 1) c1845trrr.values = true := by
  decide +kernel
theorem c1845trr_closed : every (GhostNGram.checkLocal c1845M c1845S 1) c1845trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16191) c1845trrl c1845trrr (by decide +kernel) c1845trrl_closed c1845trrr_closed
theorem c1845tr_closed : every (GhostNGram.checkLocal c1845M c1845S 1) c1845tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3315) c1845trl c1845trr (by decide +kernel) c1845trl_closed c1845trr_closed
theorem c1845t_closed : every (GhostNGram.checkLocal c1845M c1845S 1) c1845t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c1845tl c1845tr (by decide +kernel) c1845tl_closed c1845tr_closed
noncomputable def c1845 : VerifiedNonhalting4 := ⟨c1845M,
  GhostNGram.check_neverHalts c1845M c1845S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1845t_closed)⟩
noncomputable def c1846M : Machine 4 := unpackMachine4 2047043237
noncomputable def c1846tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3033c0ccfc000cc0300f0c3c033000c3030ccc03f0
noncomputable def c1846tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc1c3043cccf33fcc03330cccc30f0cfc33ccc
noncomputable def c1846tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 780) c1846tll c1846tlr
noncomputable def c1846trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33eccfb3323ccbf323f07fc1f3043c1cf04332
noncomputable def c1846trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccff33fff3033f0cf33cfcf3fcf80f3c3ccff3
noncomputable def c1846tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3902) c1846trl c1846trr
noncomputable def c1846t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3265) c1846tl c1846tr
noncomputable def c1846S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c1846t⟩
theorem c1846tll_closed : every (GhostNGram.checkLocal c1846M c1846S 1) c1846tll.values = true := by
  decide +kernel
theorem c1846tlr_closed : every (GhostNGram.checkLocal c1846M c1846S 1) c1846tlr.values = true := by
  decide +kernel
theorem c1846tl_closed : every (GhostNGram.checkLocal c1846M c1846S 1) c1846tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 780) c1846tll c1846tlr (by decide +kernel) c1846tll_closed c1846tlr_closed
theorem c1846trl_closed : every (GhostNGram.checkLocal c1846M c1846S 1) c1846trl.values = true := by
  decide +kernel
theorem c1846trr_closed : every (GhostNGram.checkLocal c1846M c1846S 1) c1846trr.values = true := by
  decide +kernel
theorem c1846tr_closed : every (GhostNGram.checkLocal c1846M c1846S 1) c1846tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3902) c1846trl c1846trr (by decide +kernel) c1846trl_closed c1846trr_closed
theorem c1846t_closed : every (GhostNGram.checkLocal c1846M c1846S 1) c1846t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3265) c1846tl c1846tr (by decide +kernel) c1846tl_closed c1846tr_closed
noncomputable def c1846 : VerifiedNonhalting4 := ⟨c1846M,
  GhostNGram.check_neverHalts c1846M c1846S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1846t_closed)⟩
noncomputable def c1847M : Machine 4 := unpackMachine4 4607043237
noncomputable def c1847tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3033c0ccfc000cc0300f0c3c033000c3030ccc03f0
noncomputable def c1847tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc304cc1cf33fcc03070ccf333f0ccc30f0c03303cc
noncomputable def c1847tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 780) c1847tll c1847tlr
noncomputable def c1847trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcfb33efcc803ec0f8332ccc8fc10f073c1ff04f32
noncomputable def c1847trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccff33fff3033f0cf33cfcf3fcf80f3c3ccff3
noncomputable def c1847tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3902) c1847trl c1847trr
noncomputable def c1847t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15553) c1847tl c1847tr
noncomputable def c1847S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c1847t⟩
theorem c1847tll_closed : every (GhostNGram.checkLocal c1847M c1847S 1) c1847tll.values = true := by
  decide +kernel
theorem c1847tlr_closed : every (GhostNGram.checkLocal c1847M c1847S 1) c1847tlr.values = true := by
  decide +kernel
theorem c1847tl_closed : every (GhostNGram.checkLocal c1847M c1847S 1) c1847tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 780) c1847tll c1847tlr (by decide +kernel) c1847tll_closed c1847tlr_closed
theorem c1847trl_closed : every (GhostNGram.checkLocal c1847M c1847S 1) c1847trl.values = true := by
  decide +kernel
theorem c1847trr_closed : every (GhostNGram.checkLocal c1847M c1847S 1) c1847trr.values = true := by
  decide +kernel
theorem c1847tr_closed : every (GhostNGram.checkLocal c1847M c1847S 1) c1847tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3902) c1847trl c1847trr (by decide +kernel) c1847trl_closed c1847trr_closed
theorem c1847t_closed : every (GhostNGram.checkLocal c1847M c1847S 1) c1847t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15553) c1847tl c1847tr (by decide +kernel) c1847tl_closed c1847tr_closed
noncomputable def c1847 : VerifiedNonhalting4 := ⟨c1847M,
  GhostNGram.check_neverHalts c1847M c1847S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1847t_closed)⟩
noncomputable def c1848M : Machine 4 := unpackMachine4 5887043237
noncomputable def c1848tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3000c30033cff0f0fc0cff000030c0f0f03c0c030000c30030f00c0c3f0
noncomputable def c1848tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x300cc30333ff0ccfc30ff0c00330f30cfcc30330c3c033f00cccc303f0c
noncomputable def c1848tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12300) c1848tlll c1848tllr
noncomputable def c1848tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3c0c10c30700c10ff3000c1303040fccc3f30c3cc00f3303cc0cf30cfcc
noncomputable def c1848tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3033230ccbffc1cff04ffc100cc8f3c1fcf0433c13c307f0c1ccf043fc1
noncomputable def c1848tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209089) c1848tlrl c1848tlrr
noncomputable def c1848tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12492) c1848tll c1848tlr
noncomputable def c1848trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f33e03cfb333ef0cf8333e3ccf8033ec0cf8f3320cccb3332fccc8c33e
noncomputable def c1848trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f0f3033cf30f3c03cc30f33c3ccff3effcf83f3e33cfbcf3ecfcf800f3
noncomputable def c1848trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 200510) c1848trll c1848trlr
noncomputable def c1848trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3030f30c3f0ff3c0fcc0ff300c3cfcf3ff3cc3cf3333cfccf3cf3cc03f3
noncomputable def c1848trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3f33ffccff333c3ccfcf33c0ccfc333ccf0f03c3f0f0ff3c3ccccf
noncomputable def c1848trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246543) c1848trrl c1848trrr
noncomputable def c1848tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 199923) c1848trl c1848trr
noncomputable def c1848t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246578) c1848tl c1848tr
noncomputable def c1848S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcf0fc300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1848t⟩
theorem c1848tlll_closed : every (GhostNGram.checkLocal c1848M c1848S 2) c1848tlll.values = true := by
  decide +kernel
theorem c1848tllr_closed : every (GhostNGram.checkLocal c1848M c1848S 2) c1848tllr.values = true := by
  decide +kernel
theorem c1848tll_closed : every (GhostNGram.checkLocal c1848M c1848S 2) c1848tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12300) c1848tlll c1848tllr (by decide +kernel) c1848tlll_closed c1848tllr_closed
theorem c1848tlrl_closed : every (GhostNGram.checkLocal c1848M c1848S 2) c1848tlrl.values = true := by
  decide +kernel
theorem c1848tlrr_closed : every (GhostNGram.checkLocal c1848M c1848S 2) c1848tlrr.values = true := by
  decide +kernel
theorem c1848tlr_closed : every (GhostNGram.checkLocal c1848M c1848S 2) c1848tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209089) c1848tlrl c1848tlrr (by decide +kernel) c1848tlrl_closed c1848tlrr_closed
theorem c1848tl_closed : every (GhostNGram.checkLocal c1848M c1848S 2) c1848tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12492) c1848tll c1848tlr (by decide +kernel) c1848tll_closed c1848tlr_closed
theorem c1848trll_closed : every (GhostNGram.checkLocal c1848M c1848S 2) c1848trll.values = true := by
  decide +kernel
theorem c1848trlr_closed : every (GhostNGram.checkLocal c1848M c1848S 2) c1848trlr.values = true := by
  decide +kernel
theorem c1848trl_closed : every (GhostNGram.checkLocal c1848M c1848S 2) c1848trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 200510) c1848trll c1848trlr (by decide +kernel) c1848trll_closed c1848trlr_closed
theorem c1848trrl_closed : every (GhostNGram.checkLocal c1848M c1848S 2) c1848trrl.values = true := by
  decide +kernel
theorem c1848trrr_closed : every (GhostNGram.checkLocal c1848M c1848S 2) c1848trrr.values = true := by
  decide +kernel
theorem c1848trr_closed : every (GhostNGram.checkLocal c1848M c1848S 2) c1848trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246543) c1848trrl c1848trrr (by decide +kernel) c1848trrl_closed c1848trrr_closed
theorem c1848tr_closed : every (GhostNGram.checkLocal c1848M c1848S 2) c1848tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 199923) c1848trl c1848trr (by decide +kernel) c1848trl_closed c1848trr_closed
theorem c1848t_closed : every (GhostNGram.checkLocal c1848M c1848S 2) c1848t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246578) c1848tl c1848tr (by decide +kernel) c1848tl_closed c1848tr_closed
noncomputable def c1848 : VerifiedNonhalting4 := ⟨c1848M,
  GhostNGram.check_neverHalts c1848M c1848S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1848t_closed)⟩
noncomputable def c1849M : Machine 4 := unpackMachine4 8447043237
noncomputable def c1849tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3fc33cff03c030f30cf03c3ccf0000c3c03000cc3c3f0
noncomputable def c1849tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x333c3f3e0c3cc3cf33ff0403323c3040cc13cf04333e
noncomputable def c1849t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 193) c1849tl c1849tr
noncomputable def c1849S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0xf0c0), c1849t⟩
theorem c1849tl_closed : every (GhostNGram.checkLocal c1849M c1849S 2) c1849tl.values = true := by
  decide +kernel
theorem c1849tr_closed : every (GhostNGram.checkLocal c1849M c1849S 2) c1849tr.values = true := by
  decide +kernel
theorem c1849t_closed : every (GhostNGram.checkLocal c1849M c1849S 2) c1849t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 193) c1849tl c1849tr (by decide +kernel) c1849tl_closed c1849tr_closed
noncomputable def c1849 : VerifiedNonhalting4 := ⟨c1849M,
  GhostNGram.check_neverHalts c1849M c1849S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1849t_closed)⟩
noncomputable def c1850M : Machine 4 := unpackMachine4 11007043237
noncomputable def c1850tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3033c0ccfc000cc0300f0c3c033000c3030ccc03f0
noncomputable def c1850tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc1c3043cccf33fcc03330cccc30f0cfc33ccc
noncomputable def c1850tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 780) c1850tll c1850tlr
noncomputable def c1850trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33eccfb3323ccbf323f07fc1f3043c1cf04332
noncomputable def c1850trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccff33fff3033f0cf33cfcf3fcf80f3c3ccff3
noncomputable def c1850tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3902) c1850trl c1850trr
noncomputable def c1850t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3265) c1850tl c1850tr
noncomputable def c1850S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c1850t⟩
theorem c1850tll_closed : every (GhostNGram.checkLocal c1850M c1850S 1) c1850tll.values = true := by
  decide +kernel
theorem c1850tlr_closed : every (GhostNGram.checkLocal c1850M c1850S 1) c1850tlr.values = true := by
  decide +kernel
theorem c1850tl_closed : every (GhostNGram.checkLocal c1850M c1850S 1) c1850tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 780) c1850tll c1850tlr (by decide +kernel) c1850tll_closed c1850tlr_closed
theorem c1850trl_closed : every (GhostNGram.checkLocal c1850M c1850S 1) c1850trl.values = true := by
  decide +kernel
theorem c1850trr_closed : every (GhostNGram.checkLocal c1850M c1850S 1) c1850trr.values = true := by
  decide +kernel
theorem c1850tr_closed : every (GhostNGram.checkLocal c1850M c1850S 1) c1850tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3902) c1850trl c1850trr (by decide +kernel) c1850trl_closed c1850trr_closed
theorem c1850t_closed : every (GhostNGram.checkLocal c1850M c1850S 1) c1850t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3265) c1850tl c1850tr (by decide +kernel) c1850tl_closed c1850tr_closed
noncomputable def c1850 : VerifiedNonhalting4 := ⟨c1850M,
  GhostNGram.check_neverHalts c1850M c1850S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1850t_closed)⟩
noncomputable def c1851M : Machine 4 := unpackMachine4 14847043237
noncomputable def c1851tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3033c0ccfc000cc0300f0c3c033000c3030ccc03f0
noncomputable def c1851tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc1c3043cccf33fcc03330cccc30f0cfc33ccc
noncomputable def c1851tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 780) c1851tll c1851tlr
noncomputable def c1851trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33eccfb3323ccbf323f07fc1f3043c1cf04332
noncomputable def c1851trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfff3ffff303ff0ff33cfcf3fcf80f3c3ccff3
noncomputable def c1851tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3902) c1851trl c1851trr
noncomputable def c1851t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3265) c1851tl c1851tr
noncomputable def c1851S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c1851t⟩
theorem c1851tll_closed : every (GhostNGram.checkLocal c1851M c1851S 1) c1851tll.values = true := by
  decide +kernel
theorem c1851tlr_closed : every (GhostNGram.checkLocal c1851M c1851S 1) c1851tlr.values = true := by
  decide +kernel
theorem c1851tl_closed : every (GhostNGram.checkLocal c1851M c1851S 1) c1851tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 780) c1851tll c1851tlr (by decide +kernel) c1851tll_closed c1851tlr_closed
theorem c1851trl_closed : every (GhostNGram.checkLocal c1851M c1851S 1) c1851trl.values = true := by
  decide +kernel
theorem c1851trr_closed : every (GhostNGram.checkLocal c1851M c1851S 1) c1851trr.values = true := by
  decide +kernel
theorem c1851tr_closed : every (GhostNGram.checkLocal c1851M c1851S 1) c1851tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3902) c1851trl c1851trr (by decide +kernel) c1851trl_closed c1851trr_closed
theorem c1851t_closed : every (GhostNGram.checkLocal c1851M c1851S 1) c1851t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3265) c1851tl c1851tr (by decide +kernel) c1851tl_closed c1851tr_closed
noncomputable def c1851 : VerifiedNonhalting4 := ⟨c1851M,
  GhostNGram.check_neverHalts c1851M c1851S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1851t_closed)⟩
noncomputable def c1852M : Machine 4 := unpackMachine4 17407043237
noncomputable def c1852tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3033c0ccfc000cc0300f0c3c033000c3030ccc03f0
noncomputable def c1852tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc304cc1cf33fcc03070ccf333f0ccc30f0c03303cc
noncomputable def c1852tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 780) c1852tll c1852tlr
noncomputable def c1852trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcfb33efcc8c3ef0f8332ccc8fc10f073c1ff04f32
noncomputable def c1852trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfff3ffff303ff0ff33cfcf3fcf80f3c3ccff3
noncomputable def c1852tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3902) c1852trl c1852trr
noncomputable def c1852t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15553) c1852tl c1852tr
noncomputable def c1852S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c1852t⟩
theorem c1852tll_closed : every (GhostNGram.checkLocal c1852M c1852S 1) c1852tll.values = true := by
  decide +kernel
theorem c1852tlr_closed : every (GhostNGram.checkLocal c1852M c1852S 1) c1852tlr.values = true := by
  decide +kernel
theorem c1852tl_closed : every (GhostNGram.checkLocal c1852M c1852S 1) c1852tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 780) c1852tll c1852tlr (by decide +kernel) c1852tll_closed c1852tlr_closed
theorem c1852trl_closed : every (GhostNGram.checkLocal c1852M c1852S 1) c1852trl.values = true := by
  decide +kernel
theorem c1852trr_closed : every (GhostNGram.checkLocal c1852M c1852S 1) c1852trr.values = true := by
  decide +kernel
theorem c1852tr_closed : every (GhostNGram.checkLocal c1852M c1852S 1) c1852tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3902) c1852trl c1852trr (by decide +kernel) c1852trl_closed c1852trr_closed
theorem c1852t_closed : every (GhostNGram.checkLocal c1852M c1852S 1) c1852t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15553) c1852tl c1852tr (by decide +kernel) c1852tl_closed c1852tr_closed
noncomputable def c1852 : VerifiedNonhalting4 := ⟨c1852M,
  GhostNGram.check_neverHalts c1852M c1852S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1852t_closed)⟩
noncomputable def c1853M : Machine 4 := unpackMachine4 18687043237
noncomputable def c1853tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3ccfbf0c100cc8333efc03000c1000c3c0303c030f0c1
noncomputable def c1853tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xff3fc0cff0f3fcfcff0ccfcf33f0c3ccf0f3fc3cff33f
noncomputable def c1853t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258878) c1853tl c1853tr
noncomputable def c1853S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xfcf0c0), c1853t⟩
theorem c1853tl_closed : every (GhostNGram.checkLocal c1853M c1853S 2) c1853tl.values = true := by
  decide +kernel
theorem c1853tr_closed : every (GhostNGram.checkLocal c1853M c1853S 2) c1853tr.values = true := by
  decide +kernel
theorem c1853t_closed : every (GhostNGram.checkLocal c1853M c1853S 2) c1853t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258878) c1853tl c1853tr (by decide +kernel) c1853tl_closed c1853tr_closed
noncomputable def c1853 : VerifiedNonhalting4 := ⟨c1853M,
  GhostNGram.check_neverHalts c1853M c1853S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1853t_closed)⟩
noncomputable def c1854M : Machine 4 := unpackMachine4 21247043237
noncomputable def c1854tll : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 13 0x6db54000037a88a1b10000343c000f11ab3340c000f10000040c6c5b10000040c8a354000037a8000001ab33180436280000040c01e280000018000000000001806c508000001808b62800000180b36280000040c
noncomputable def c1854tlr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 12 0x566632014362800003521436da0006aa64b36da0006aa6400000000032018a1b600d59d4c6d9b600d59d4cb36cd1ab33b443c50d1ab33b44436cd1ab33b4401e2800d59d4c3c51a0006aa64
noncomputable def c1854tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 1928204092716092) c1854tll c1854tlr
noncomputable def c1854trl : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 12 0x4362d0006acc6b362d0006acc68a1b10006a6a26d9b10006a6a2000070006acc6b36da0006f55100000000643823c51a0006f551000f1000035216c5b100003521436da0006f55100000ccc64382
noncomputable def c1854trr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 12 0x8a1b100d599b76d9b100d599b73c50d0006f8ab436cd0006f8abb36cd0006f8ab0000000d5999f4362d000038ab00007000038938a1b600dea6ea6d9b600dea6ea0000756663893b362d000038ab
noncomputable def c1854tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 33157162116842) c1854trl c1854trr
noncomputable def c1854t : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 3155770170422561) c1854tl c1854tr
noncomputable def c1854S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 4 5 0xd591ab330006f0006a566630000300000), (unpackWindows 19 4 5 0xb36da436da3c51a6d9b68a1b66d9b16c5b18a1b1000f1b36cd436cdb362d4362d3c50db36284362801e280000700000), c1854t⟩
theorem c1854tll_closed : every (GhostNGram.checkLocal c1854M c1854S 3) c1854tll.values = true := by
  decide +kernel
theorem c1854tlr_closed : every (GhostNGram.checkLocal c1854M c1854S 3) c1854tlr.values = true := by
  decide +kernel
theorem c1854tl_closed : every (GhostNGram.checkLocal c1854M c1854S 3) c1854tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 1928204092716092) c1854tll c1854tlr (by decide +kernel) c1854tll_closed c1854tlr_closed
theorem c1854trl_closed : every (GhostNGram.checkLocal c1854M c1854S 3) c1854trl.values = true := by
  decide +kernel
theorem c1854trr_closed : every (GhostNGram.checkLocal c1854M c1854S 3) c1854trr.values = true := by
  decide +kernel
theorem c1854tr_closed : every (GhostNGram.checkLocal c1854M c1854S 3) c1854tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 33157162116842) c1854trl c1854trr (by decide +kernel) c1854trl_closed c1854trr_closed
theorem c1854t_closed : every (GhostNGram.checkLocal c1854M c1854S 3) c1854t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 3155770170422561) c1854tl c1854tr (by decide +kernel) c1854tl_closed c1854tr_closed
noncomputable def c1854 : VerifiedNonhalting4 := ⟨c1854M,
  GhostNGram.check_neverHalts c1854M c1854S 3
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1854t_closed)⟩
noncomputable def c1855M : Machine 4 := unpackMachine4 23807043237
noncomputable def c1855tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfc3330c3c33c0cc030c0c0c333f0c3c03f0ccc0030c0c033003c000c
noncomputable def c1855tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fc1cf04fc1f3070c133043c1ff333cc3f33cccc330ccc0f300c1
noncomputable def c1855tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 204) c1855tll c1855tlr
noncomputable def c1855trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ffecff8ffefcfb33e3cf83feffcb3f23fcbf32ccc8f320fc833e
noncomputable def c1855trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fffcffcffff3ff0ff33fc3ffffcf3f33fcfcf3c3cccf30fcc0ff
noncomputable def c1855tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 243) c1855trl c1855trr
noncomputable def c1855t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c1855tl c1855tr
noncomputable def c1855S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c1855t⟩
theorem c1855tll_closed : every (GhostNGram.checkLocal c1855M c1855S 1) c1855tll.values = true := by
  decide +kernel
theorem c1855tlr_closed : every (GhostNGram.checkLocal c1855M c1855S 1) c1855tlr.values = true := by
  decide +kernel
theorem c1855tl_closed : every (GhostNGram.checkLocal c1855M c1855S 1) c1855tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 204) c1855tll c1855tlr (by decide +kernel) c1855tll_closed c1855tlr_closed
theorem c1855trl_closed : every (GhostNGram.checkLocal c1855M c1855S 1) c1855trl.values = true := by
  decide +kernel
theorem c1855trr_closed : every (GhostNGram.checkLocal c1855M c1855S 1) c1855trr.values = true := by
  decide +kernel
theorem c1855tr_closed : every (GhostNGram.checkLocal c1855M c1855S 1) c1855tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 243) c1855trl c1855trr (by decide +kernel) c1855trl_closed c1855trr_closed
theorem c1855t_closed : every (GhostNGram.checkLocal c1855M c1855S 1) c1855t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c1855tl c1855tr (by decide +kernel) c1855tl_closed c1855tr_closed
noncomputable def c1855 : VerifiedNonhalting4 := ⟨c1855M,
  GhostNGram.check_neverHalts c1855M c1855S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1855t_closed)⟩
noncomputable def c1856M : Machine 4 := unpackMachine4 25087043237
noncomputable def c1856tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc3330c303000cc033c0c0fc00f0c3c033000c3030ccc33f0
noncomputable def c1856tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcc1f3040c13f33fccc307ccc0f330ccfc300cc33333cc
noncomputable def c1856tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3852) c1856tll c1856tlr
noncomputable def c1856trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf3c3ccf3e0cfb33efcfb3323ccbfc1cf04fc10ccbf32
noncomputable def c1856trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffffffc3ff33ffcffcfffff303ff3f3f3cc3f33fcf0ff
noncomputable def c1856tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3315) c1856trl c1856trr
noncomputable def c1856t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c1856tl c1856tr
noncomputable def c1856S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c1856t⟩
theorem c1856tll_closed : every (GhostNGram.checkLocal c1856M c1856S 1) c1856tll.values = true := by
  decide +kernel
theorem c1856tlr_closed : every (GhostNGram.checkLocal c1856M c1856S 1) c1856tlr.values = true := by
  decide +kernel
theorem c1856tl_closed : every (GhostNGram.checkLocal c1856M c1856S 1) c1856tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3852) c1856tll c1856tlr (by decide +kernel) c1856tll_closed c1856tlr_closed
theorem c1856trl_closed : every (GhostNGram.checkLocal c1856M c1856S 1) c1856trl.values = true := by
  decide +kernel
theorem c1856trr_closed : every (GhostNGram.checkLocal c1856M c1856S 1) c1856trr.values = true := by
  decide +kernel
theorem c1856tr_closed : every (GhostNGram.checkLocal c1856M c1856S 1) c1856tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3315) c1856trl c1856trr (by decide +kernel) c1856trl_closed c1856trr_closed
theorem c1856t_closed : every (GhostNGram.checkLocal c1856M c1856S 1) c1856t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c1856tl c1856tr (by decide +kernel) c1856tl_closed c1856tr_closed
noncomputable def c1856 : VerifiedNonhalting4 := ⟨c1856M,
  GhostNGram.check_neverHalts c1856M c1856S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1856t_closed)⟩
noncomputable def c1857M : Machine 4 := unpackMachine4 706251257
noncomputable def c1857tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ccd00c80c1c304ccdf03000100c3c30c033001
noncomputable def c1857tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3ccc33f0cccf3ccc8f3230cbc320ccbf32
noncomputable def c1857t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c1857tl c1857tr
noncomputable def c1857S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1857t⟩
theorem c1857tl_closed : every (GhostNGram.checkLocal c1857M c1857S 1) c1857tl.values = true := by
  decide +kernel
theorem c1857tr_closed : every (GhostNGram.checkLocal c1857M c1857S 1) c1857tr.values = true := by
  decide +kernel
theorem c1857t_closed : every (GhostNGram.checkLocal c1857M c1857S 1) c1857t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c1857tl c1857tr (by decide +kernel) c1857tl_closed c1857tr_closed
noncomputable def c1857 : VerifiedNonhalting4 := ⟨c1857M,
  GhostNGram.check_neverHalts c1857M c1857S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1857t_closed)⟩
noncomputable def c1858M : Machine 4 := unpackMachine4 709467257
noncomputable def c1858tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc32c304ccdf33700100c3c30f0300c1
noncomputable def c1858tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3cfc3333cff320ccb3323ccb00e
noncomputable def c1858t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c1858tl c1858tr
noncomputable def c1858S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1858t⟩
theorem c1858tl_closed : every (GhostNGram.checkLocal c1858M c1858S 1) c1858tl.values = true := by
  decide +kernel
theorem c1858tr_closed : every (GhostNGram.checkLocal c1858M c1858S 1) c1858tr.values = true := by
  decide +kernel
theorem c1858t_closed : every (GhostNGram.checkLocal c1858M c1858S 1) c1858t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c1858tl c1858tr (by decide +kernel) c1858tl_closed c1858tr_closed
noncomputable def c1858 : VerifiedNonhalting4 := ⟨c1858M,
  GhostNGram.check_neverHalts c1858M c1858S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1858t_closed)⟩
noncomputable def c1859M : Machine 4 := unpackMachine4 712667257
noncomputable def c1859tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x32c0cb0c13337ccd000700100c3c30f0300c1
noncomputable def c1859tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3ccc33f0cccf33ccbf32f0c8332cccb00e
noncomputable def c1859t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c1859tl c1859tr
noncomputable def c1859S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1859t⟩
theorem c1859tl_closed : every (GhostNGram.checkLocal c1859M c1859S 1) c1859tl.values = true := by
  decide +kernel
theorem c1859tr_closed : every (GhostNGram.checkLocal c1859M c1859S 1) c1859tr.values = true := by
  decide +kernel
theorem c1859t_closed : every (GhostNGram.checkLocal c1859M c1859S 1) c1859t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c1859tl c1859tr (by decide +kernel) c1859tl_closed c1859tr_closed
noncomputable def c1859 : VerifiedNonhalting4 := ⟨c1859M,
  GhostNGram.check_neverHalts c1859M c1859S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1859t_closed)⟩
noncomputable def c1860M : Machine 4 := unpackMachine4 715867257
noncomputable def c1860tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30c8ccdf334032c0040c100c3c30f0330c1
noncomputable def c1860tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf330cfc3333cff320ccb3323ccb00e
noncomputable def c1860t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c1860tl c1860tr
noncomputable def c1860S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1860t⟩
theorem c1860tl_closed : every (GhostNGram.checkLocal c1860M c1860S 1) c1860tl.values = true := by
  decide +kernel
theorem c1860tr_closed : every (GhostNGram.checkLocal c1860M c1860S 1) c1860tr.values = true := by
  decide +kernel
theorem c1860t_closed : every (GhostNGram.checkLocal c1860M c1860S 1) c1860t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c1860tl c1860tr (by decide +kernel) c1860tl_closed c1860tr_closed
noncomputable def c1860 : VerifiedNonhalting4 := ⟨c1860M,
  GhostNGram.check_neverHalts c1860M c1860S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1860t_closed)⟩
noncomputable def c1861M : Machine 4 := unpackMachine4 719067257
noncomputable def c1861tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccdf3370c103370cdf03300100c0c30f0c00c1
noncomputable def c1861tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf3f3cf00e00cfc333ccbf32f0c8332ccc800e
noncomputable def c1861t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c1861tl c1861tr
noncomputable def c1861S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1861t⟩
theorem c1861tl_closed : every (GhostNGram.checkLocal c1861M c1861S 1) c1861tl.values = true := by
  decide +kernel
theorem c1861tr_closed : every (GhostNGram.checkLocal c1861M c1861S 1) c1861tr.values = true := by
  decide +kernel
theorem c1861t_closed : every (GhostNGram.checkLocal c1861M c1861S 1) c1861t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c1861tl c1861tr (by decide +kernel) c1861tl_closed c1861tr_closed
noncomputable def c1861 : VerifiedNonhalting4 := ⟨c1861M,
  GhostNGram.check_neverHalts c1861M c1861S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1861t_closed)⟩
noncomputable def c1862M : Machine 4 := unpackMachine4 725467257
noncomputable def c1862t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x33cf00ef0cc33230cbc320038ccd03040cdf03003030c3c30c007ccd
noncomputable def c1862S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1862t⟩
theorem c1862t_closed : every (GhostNGram.checkLocal c1862M c1862S 1) c1862t.values = true := by
  decide +kernel
noncomputable def c1862 : VerifiedNonhalting4 := ⟨c1862M,
  GhostNGram.check_neverHalts c1862M c1862S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1862t_closed)⟩
noncomputable def c1863M : Machine 4 := unpackMachine4 728667257
noncomputable def c1863tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ccdf034ccdc0370c10034c0df0070013007c0c00c3c3000040c1
noncomputable def c1863tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cf3f0cccf3f03b00e3038c33fccb3323ccbc32c0c8c320cc800e
noncomputable def c1863t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c1863tl c1863tr
noncomputable def c1863S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1863t⟩
theorem c1863tl_closed : every (GhostNGram.checkLocal c1863M c1863S 1) c1863tl.values = true := by
  decide +kernel
theorem c1863tr_closed : every (GhostNGram.checkLocal c1863M c1863S 1) c1863tr.values = true := by
  decide +kernel
theorem c1863t_closed : every (GhostNGram.checkLocal c1863M c1863S 1) c1863t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c1863tl c1863tr (by decide +kernel) c1863tl_closed c1863tr_closed
noncomputable def c1863 : VerifiedNonhalting4 := ⟨c1863M,
  GhostNGram.check_neverHalts c1863M c1863S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1863t_closed)⟩
noncomputable def c1864M : Machine 4 := unpackMachine4 731867257
noncomputable def c1864t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c3333cc33230cbc32c0380c13337c0c00c3c30c007ccd
noncomputable def c1864S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1864t⟩
theorem c1864t_closed : every (GhostNGram.checkLocal c1864M c1864S 1) c1864t.values = true := by
  decide +kernel
noncomputable def c1864 : VerifiedNonhalting4 := ⟨c1864M,
  GhostNGram.check_neverHalts c1864M c1864S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1864t_closed)⟩
noncomputable def c1865M : Machine 4 := unpackMachine4 735067257
noncomputable def c1865t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0cccf3c03bc320cc8c33f3340c13337c0c00c3c30c004c32
noncomputable def c1865S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1865t⟩
theorem c1865t_closed : every (GhostNGram.checkLocal c1865M c1865S 1) c1865t.values = true := by
  decide +kernel
noncomputable def c1865 : VerifiedNonhalting4 := ⟨c1865M,
  GhostNGram.check_neverHalts c1865M c1865S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1865t_closed)⟩
noncomputable def c1866M : Machine 4 := unpackMachine4 741467257
noncomputable def c1866tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccdf3370c103370cdf03300100c0c30f0c00c1
noncomputable def c1866tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3cf03ef0cccf33ccbf32f0c8332ccc803e
noncomputable def c1866t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c1866tl c1866tr
noncomputable def c1866S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1866t⟩
theorem c1866tl_closed : every (GhostNGram.checkLocal c1866M c1866S 1) c1866tl.values = true := by
  decide +kernel
theorem c1866tr_closed : every (GhostNGram.checkLocal c1866M c1866S 1) c1866tr.values = true := by
  decide +kernel
theorem c1866t_closed : every (GhostNGram.checkLocal c1866M c1866S 1) c1866t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c1866tl c1866tr (by decide +kernel) c1866tl_closed c1866tr_closed
noncomputable def c1866 : VerifiedNonhalting4 := ⟨c1866M,
  GhostNGram.check_neverHalts c1866M c1866S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1866t_closed)⟩
noncomputable def c1867M : Machine 4 := unpackMachine4 744667257
noncomputable def c1867tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30cb0c13337ccdc004c0100c3c30f0300c1
noncomputable def c1867tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf3c0fbc3333cff320ccb3323cc803e
noncomputable def c1867t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c1867tl c1867tr
noncomputable def c1867S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1867t⟩
theorem c1867tl_closed : every (GhostNGram.checkLocal c1867M c1867S 1) c1867tl.values = true := by
  decide +kernel
theorem c1867tr_closed : every (GhostNGram.checkLocal c1867M c1867S 1) c1867tr.values = true := by
  decide +kernel
theorem c1867t_closed : every (GhostNGram.checkLocal c1867M c1867S 1) c1867t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c1867tl c1867tr (by decide +kernel) c1867tl_closed c1867tr_closed
noncomputable def c1867 : VerifiedNonhalting4 := ⟨c1867M,
  GhostNGram.check_neverHalts c1867M c1867S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1867t_closed)⟩
noncomputable def c1868M : Machine 4 := unpackMachine4 747867257
noncomputable def c1868tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc32c304ccdf33700100c3c30f0300c1
noncomputable def c1868tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3cfc3333cff320ccb3323ccb03e
noncomputable def c1868t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c1868tl c1868tr
noncomputable def c1868S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1868t⟩
theorem c1868tl_closed : every (GhostNGram.checkLocal c1868M c1868S 1) c1868tl.values = true := by
  decide +kernel
theorem c1868tr_closed : every (GhostNGram.checkLocal c1868M c1868S 1) c1868tr.values = true := by
  decide +kernel
theorem c1868t_closed : every (GhostNGram.checkLocal c1868M c1868S 1) c1868t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c1868tl c1868tr (by decide +kernel) c1868tl_closed c1868tr_closed
noncomputable def c1868 : VerifiedNonhalting4 := ⟨c1868M,
  GhostNGram.check_neverHalts c1868M c1868S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1868t_closed)⟩
noncomputable def c1869M : Machine 4 := unpackMachine4 751067257
noncomputable def c1869tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc32c304ccdf33700100c3c30f0300c1
noncomputable def c1869tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf330cfc3333cff320ccb3323ccb03e
noncomputable def c1869t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c1869tl c1869tr
noncomputable def c1869S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1869t⟩
theorem c1869tl_closed : every (GhostNGram.checkLocal c1869M c1869S 1) c1869tl.values = true := by
  decide +kernel
theorem c1869tr_closed : every (GhostNGram.checkLocal c1869M c1869S 1) c1869tr.values = true := by
  decide +kernel
theorem c1869t_closed : every (GhostNGram.checkLocal c1869M c1869S 1) c1869t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c1869tl c1869tr (by decide +kernel) c1869tl_closed c1869tr_closed
noncomputable def c1869 : VerifiedNonhalting4 := ⟨c1869M,
  GhostNGram.check_neverHalts c1869M c1869S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1869t_closed)⟩
noncomputable def c1870M : Machine 4 := unpackMachine4 760667257
noncomputable def c1870tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c0c1fcc33c00100307f00c000c3f0303c030f30c
noncomputable def c1870tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xccdff304f0cdfc3343cc1fc3040cc1f3304fcc1
noncomputable def c1870tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61633) c1870tll c1870tlr
noncomputable def c1870trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33e3cccbf332f00fbf0323f337fccd3c0c80332
noncomputable def c1870trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3fcf30c3cff0f30f3cff33ef0cf8333e3ccfbf033
noncomputable def c1870tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49982) c1870trl c1870trr
noncomputable def c1870t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15565) c1870tl c1870tr
noncomputable def c1870S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xfcf0c0), c1870t⟩
theorem c1870tll_closed : every (GhostNGram.checkLocal c1870M c1870S 2) c1870tll.values = true := by
  decide +kernel
theorem c1870tlr_closed : every (GhostNGram.checkLocal c1870M c1870S 2) c1870tlr.values = true := by
  decide +kernel
theorem c1870tl_closed : every (GhostNGram.checkLocal c1870M c1870S 2) c1870tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61633) c1870tll c1870tlr (by decide +kernel) c1870tll_closed c1870tlr_closed
theorem c1870trl_closed : every (GhostNGram.checkLocal c1870M c1870S 2) c1870trl.values = true := by
  decide +kernel
theorem c1870trr_closed : every (GhostNGram.checkLocal c1870M c1870S 2) c1870trr.values = true := by
  decide +kernel
theorem c1870tr_closed : every (GhostNGram.checkLocal c1870M c1870S 2) c1870tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49982) c1870trl c1870trr (by decide +kernel) c1870trl_closed c1870trr_closed
theorem c1870t_closed : every (GhostNGram.checkLocal c1870M c1870S 2) c1870t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15565) c1870tl c1870tr (by decide +kernel) c1870tl_closed c1870tr_closed
noncomputable def c1870 : VerifiedNonhalting4 := ⟨c1870M,
  GhostNGram.check_neverHalts c1870M c1870S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1870t_closed)⟩
noncomputable def c1871M : Machine 4 := unpackMachine4 767067257
noncomputable def c1871t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33cfcf3c0fbc320ccbc33f3340c13337c0c00c3c30c004c32
noncomputable def c1871S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1871t⟩
theorem c1871t_closed : every (GhostNGram.checkLocal c1871M c1871S 1) c1871t.values = true := by
  decide +kernel
noncomputable def c1871 : VerifiedNonhalting4 := ⟨c1871M,
  GhostNGram.check_neverHalts c1871M c1871S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1871t_closed)⟩
noncomputable def c1872M : Machine 4 := unpackMachine4 1986275257
noncomputable def c1872tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc32c304ccdf33700100c3c30f0300c1
noncomputable def c1872tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc03ccf3f3cff320ccb3323ccbc33
noncomputable def c1872t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c1872tl c1872tr
noncomputable def c1872S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1872t⟩
theorem c1872tl_closed : every (GhostNGram.checkLocal c1872M c1872S 1) c1872tl.values = true := by
  decide +kernel
theorem c1872tr_closed : every (GhostNGram.checkLocal c1872M c1872S 1) c1872tr.values = true := by
  decide +kernel
theorem c1872t_closed : every (GhostNGram.checkLocal c1872M c1872S 1) c1872t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c1872tl c1872tr (by decide +kernel) c1872tl_closed c1872tr_closed
noncomputable def c1872 : VerifiedNonhalting4 := ⟨c1872M,
  GhostNGram.check_neverHalts c1872M c1872S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1872t_closed)⟩
noncomputable def c1873M : Machine 4 := unpackMachine4 4546275257
noncomputable def c1873tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30c8ccdf334032c0040c100c3c30f0330c1
noncomputable def c1873tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300ff0cccf3f3cff320ccb3323cc8c33
noncomputable def c1873t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c1873tl c1873tr
noncomputable def c1873S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1873t⟩
theorem c1873tl_closed : every (GhostNGram.checkLocal c1873M c1873S 1) c1873tl.values = true := by
  decide +kernel
theorem c1873tr_closed : every (GhostNGram.checkLocal c1873M c1873S 1) c1873tr.values = true := by
  decide +kernel
theorem c1873t_closed : every (GhostNGram.checkLocal c1873M c1873S 1) c1873t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c1873tl c1873tr (by decide +kernel) c1873tl_closed c1873tr_closed
noncomputable def c1873 : VerifiedNonhalting4 := ⟨c1873M,
  GhostNGram.check_neverHalts c1873M c1873S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1873t_closed)⟩
noncomputable def c1874M : Machine 4 := unpackMachine4 8386275257
noncomputable def c1874t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc03ccf3003c33230cbc32f0ccccd03040cdf03003030c3c30c007ccd
noncomputable def c1874S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1874t⟩
theorem c1874t_closed : every (GhostNGram.checkLocal c1874M c1874S 1) c1874t.values = true := by
  decide +kernel
noncomputable def c1874 : VerifiedNonhalting4 := ⟨c1874M,
  GhostNGram.check_neverHalts c1874M c1874S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1874t_closed)⟩
noncomputable def c1875M : Machine 4 := unpackMachine4 17346275257
noncomputable def c1875tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc32c304ccdf33700100c3c30f0300c1
noncomputable def c1875tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0fccf3f3cff320ccb3323ccbc33
noncomputable def c1875t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c1875tl c1875tr
noncomputable def c1875S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1875t⟩
theorem c1875tl_closed : every (GhostNGram.checkLocal c1875M c1875S 1) c1875tl.values = true := by
  decide +kernel
theorem c1875tr_closed : every (GhostNGram.checkLocal c1875M c1875S 1) c1875tr.values = true := by
  decide +kernel
theorem c1875t_closed : every (GhostNGram.checkLocal c1875M c1875S 1) c1875t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c1875tl c1875tr (by decide +kernel) c1875tl_closed c1875tr_closed
noncomputable def c1875 : VerifiedNonhalting4 := ⟨c1875M,
  GhostNGram.check_neverHalts c1875M c1875S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1875t_closed)⟩
noncomputable def c1876M : Machine 4 := unpackMachine4 706291257
noncomputable def c1876tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30c1fc33001030430c00c3c30f030f0c
noncomputable def c1876tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf3fccbc3333cc332f334c32f0c8f32
noncomputable def c1876t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c1876tl c1876tr
noncomputable def c1876S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1876t⟩
theorem c1876tl_closed : every (GhostNGram.checkLocal c1876M c1876S 1) c1876tl.values = true := by
  decide +kernel
theorem c1876tr_closed : every (GhostNGram.checkLocal c1876M c1876S 1) c1876tr.values = true := by
  decide +kernel
theorem c1876t_closed : every (GhostNGram.checkLocal c1876M c1876S 1) c1876t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c1876tl c1876tr (by decide +kernel) c1876tl_closed c1876tr_closed
noncomputable def c1876 : VerifiedNonhalting4 := ⟨c1876M,
  GhostNGram.check_neverHalts c1876M c1876S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1876t_closed)⟩
noncomputable def c1877M : Machine 4 := unpackMachine4 706299257
noncomputable def c1877tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x4a1281d01da01ca0b400042502010000000c8040003e50201000127ca074076c9f27c001db2849f00076800040c00000000601ab6800018001da01c9f00ed40000201
noncomputable def c1877tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xef941a4c003c2506933b560001a4c0038003693000e3941a4c000006438200012810e08003c24f935000e393e4d4003be4f935000e39424d407680045a2
noncomputable def c1877t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1019383658805) c1877tl c1877tr
noncomputable def c1877S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x1284a4f9007284a0f940728424f7c9e393c0018000), (unpackWindows 4 3 5 0x1da76ac0038000), c1877t⟩
theorem c1877tl_closed : every (GhostNGram.checkLocal c1877M c1877S 2) c1877tl.values = true := by
  decide +kernel
theorem c1877tr_closed : every (GhostNGram.checkLocal c1877M c1877S 2) c1877tr.values = true := by
  decide +kernel
theorem c1877t_closed : every (GhostNGram.checkLocal c1877M c1877S 2) c1877t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1019383658805) c1877tl c1877tr (by decide +kernel) c1877tl_closed c1877tr_closed
noncomputable def c1877 : VerifiedNonhalting4 := ⟨c1877M,
  GhostNGram.check_neverHalts c1877M c1877S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1877t_closed)⟩
noncomputable def c1878M : Machine 4 := unpackMachine4 4546315257
noncomputable def c1878tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x332ccc8c32f337032f0c80c1c307c0c00c3c30c004ccd
noncomputable def c1878tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c3ff0f303c30fcc3fc3333cf0f2fcc80f230cfcf3
noncomputable def c1878t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c1878tl c1878tr
noncomputable def c1878S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1878t⟩
theorem c1878tl_closed : every (GhostNGram.checkLocal c1878M c1878S 1) c1878tl.values = true := by
  decide +kernel
theorem c1878tr_closed : every (GhostNGram.checkLocal c1878M c1878S 1) c1878tr.values = true := by
  decide +kernel
theorem c1878t_closed : every (GhostNGram.checkLocal c1878M c1878S 1) c1878t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c1878tl c1878tr (by decide +kernel) c1878tl_closed c1878tr_closed
noncomputable def c1878 : VerifiedNonhalting4 := ⟨c1878M,
  GhostNGram.check_neverHalts c1878M c1878S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1878t_closed)⟩
noncomputable def c1879M : Machine 4 := unpackMachine4 8386315257
noncomputable def c1879tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf330c0cf033f0cf3c3ff000c3c30fcc000c
noncomputable def c1879tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3373c1c03730dcc040c100070010c070c1
noncomputable def c1879tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16332) c1879tll c1879tlr
noncomputable def c1879trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfccbc320cc8f32ff34032f3373cd3f34c32
noncomputable def c1879trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc3fff30c3cf0f33cfcf3f0ccf33fcccff3
noncomputable def c1879tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3123) c1879trl c1879trr
noncomputable def c1879t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c1879tl c1879tr
noncomputable def c1879S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1879t⟩
theorem c1879tll_closed : every (GhostNGram.checkLocal c1879M c1879S 1) c1879tll.values = true := by
  decide +kernel
theorem c1879tlr_closed : every (GhostNGram.checkLocal c1879M c1879S 1) c1879tlr.values = true := by
  decide +kernel
theorem c1879tl_closed : every (GhostNGram.checkLocal c1879M c1879S 1) c1879tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16332) c1879tll c1879tlr (by decide +kernel) c1879tll_closed c1879tlr_closed
theorem c1879trl_closed : every (GhostNGram.checkLocal c1879M c1879S 1) c1879trl.values = true := by
  decide +kernel
theorem c1879trr_closed : every (GhostNGram.checkLocal c1879M c1879S 1) c1879trr.values = true := by
  decide +kernel
theorem c1879tr_closed : every (GhostNGram.checkLocal c1879M c1879S 1) c1879tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3123) c1879trl c1879trr (by decide +kernel) c1879trl_closed c1879trr_closed
theorem c1879t_closed : every (GhostNGram.checkLocal c1879M c1879S 1) c1879t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c1879tl c1879tr (by decide +kernel) c1879tl_closed c1879tr_closed
noncomputable def c1879 : VerifiedNonhalting4 := ⟨c1879M,
  GhostNGram.check_neverHalts c1879M c1879S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1879t_closed)⟩
noncomputable def c1880M : Machine 4 := unpackMachine4 9666315257
noncomputable def c1880tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cccff33c0c3fc3ff0fc33f3033c3c3000c0c303cc3cf0
noncomputable def c1880tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30cd333730d3037c0d03373c100340c1c007301c30700d
noncomputable def c1880tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1) c1880tll c1880tlr
noncomputable def c1880trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc33f0cff320cc8f3200cc03230c8fcd0f373cdff37c32
noncomputable def c1880trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c3ff0f303fc0f0c3cff3ffcccf33ccff33f3cc00f
noncomputable def c1880tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 819) c1880trl c1880trr
noncomputable def c1880t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c1880tl c1880tr
noncomputable def c1880S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1880t⟩
theorem c1880tll_closed : every (GhostNGram.checkLocal c1880M c1880S 1) c1880tll.values = true := by
  decide +kernel
theorem c1880tlr_closed : every (GhostNGram.checkLocal c1880M c1880S 1) c1880tlr.values = true := by
  decide +kernel
theorem c1880tl_closed : every (GhostNGram.checkLocal c1880M c1880S 1) c1880tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1) c1880tll c1880tlr (by decide +kernel) c1880tll_closed c1880tlr_closed
theorem c1880trl_closed : every (GhostNGram.checkLocal c1880M c1880S 1) c1880trl.values = true := by
  decide +kernel
theorem c1880trr_closed : every (GhostNGram.checkLocal c1880M c1880S 1) c1880trr.values = true := by
  decide +kernel
theorem c1880tr_closed : every (GhostNGram.checkLocal c1880M c1880S 1) c1880tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 819) c1880trl c1880trr (by decide +kernel) c1880trl_closed c1880trr_closed
theorem c1880t_closed : every (GhostNGram.checkLocal c1880M c1880S 1) c1880t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c1880tl c1880tr (by decide +kernel) c1880tl_closed c1880tr_closed
noncomputable def c1880 : VerifiedNonhalting4 := ⟨c1880M,
  GhostNGram.check_neverHalts c1880M c1880S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1880t_closed)⟩
noncomputable def c1881M : Machine 4 := unpackMachine4 17346315257
noncomputable def c1881tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c323337ccd30cb00100c3c30f0300c1
noncomputable def c1881tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcfc33f3cfccf333cbcf2f0cfc3f
noncomputable def c1881t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c1881tl c1881tr
noncomputable def c1881S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1881t⟩
theorem c1881tl_closed : every (GhostNGram.checkLocal c1881M c1881S 1) c1881tl.values = true := by
  decide +kernel
theorem c1881tr_closed : every (GhostNGram.checkLocal c1881M c1881S 1) c1881tr.values = true := by
  decide +kernel
theorem c1881t_closed : every (GhostNGram.checkLocal c1881M c1881S 1) c1881t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c1881tl c1881tr (by decide +kernel) c1881tl_closed c1881tr_closed
noncomputable def c1881 : VerifiedNonhalting4 := ⟨c1881M,
  GhostNGram.check_neverHalts c1881M c1881S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1881t_closed)⟩
noncomputable def c1882M : Machine 4 := unpackMachine4 21186315257
noncomputable def c1882tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f0c0333ff0f3c0ff0f033f3003c3c3000c0c303cc0cf0
noncomputable def c1882tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3730dcf0400dc0340c1c307001f333fcccc043c1
noncomputable def c1882tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3276) c1882tll c1882tlr
noncomputable def c1882trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ccbf3230cbc320ccb3cd3f37ccdc334ccd0f37fcd
noncomputable def c1882trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cfff3f3fcfff30cfff3333cc33330cfc333ccfcf3
noncomputable def c1882tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 51) c1882trl c1882trr
noncomputable def c1882t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c1882tl c1882tr
noncomputable def c1882S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1882t⟩
theorem c1882tll_closed : every (GhostNGram.checkLocal c1882M c1882S 1) c1882tll.values = true := by
  decide +kernel
theorem c1882tlr_closed : every (GhostNGram.checkLocal c1882M c1882S 1) c1882tlr.values = true := by
  decide +kernel
theorem c1882tl_closed : every (GhostNGram.checkLocal c1882M c1882S 1) c1882tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3276) c1882tll c1882tlr (by decide +kernel) c1882tll_closed c1882tlr_closed
theorem c1882trl_closed : every (GhostNGram.checkLocal c1882M c1882S 1) c1882trl.values = true := by
  decide +kernel
theorem c1882trr_closed : every (GhostNGram.checkLocal c1882M c1882S 1) c1882trr.values = true := by
  decide +kernel
theorem c1882tr_closed : every (GhostNGram.checkLocal c1882M c1882S 1) c1882tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 51) c1882trl c1882trr (by decide +kernel) c1882trl_closed c1882trr_closed
theorem c1882t_closed : every (GhostNGram.checkLocal c1882M c1882S 1) c1882t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c1882tl c1882tr (by decide +kernel) c1882tl_closed c1882tr_closed
noncomputable def c1882 : VerifiedNonhalting4 := ⟨c1882M,
  GhostNGram.check_neverHalts c1882M c1882S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1882t_closed)⟩
noncomputable def c1883M : Machine 4 := unpackMachine4 22466315257
noncomputable def c1883tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf333ff0f033f0c33c3cf000c3c30fcc0ff0
noncomputable def c1883tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x333730d03370cdc3073c1c007301030700d
noncomputable def c1883tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16332) c1883tll c1883tlr
noncomputable def c1883trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30cc3323ccbf32ff34c320f373cd3f37c32
noncomputable def c1883trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcffff30cfcf3f33cfcf30cccf33fcccff3
noncomputable def c1883tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15411) c1883trl c1883trr
noncomputable def c1883t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c1883tl c1883tr
noncomputable def c1883S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1883t⟩
theorem c1883tll_closed : every (GhostNGram.checkLocal c1883M c1883S 1) c1883tll.values = true := by
  decide +kernel
theorem c1883tlr_closed : every (GhostNGram.checkLocal c1883M c1883S 1) c1883tlr.values = true := by
  decide +kernel
theorem c1883tl_closed : every (GhostNGram.checkLocal c1883M c1883S 1) c1883tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16332) c1883tll c1883tlr (by decide +kernel) c1883tll_closed c1883tlr_closed
theorem c1883trl_closed : every (GhostNGram.checkLocal c1883M c1883S 1) c1883trl.values = true := by
  decide +kernel
theorem c1883trr_closed : every (GhostNGram.checkLocal c1883M c1883S 1) c1883trr.values = true := by
  decide +kernel
theorem c1883tr_closed : every (GhostNGram.checkLocal c1883M c1883S 1) c1883tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15411) c1883trl c1883trr (by decide +kernel) c1883trl_closed c1883trr_closed
theorem c1883t_closed : every (GhostNGram.checkLocal c1883M c1883S 1) c1883t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c1883tl c1883tr (by decide +kernel) c1883tl_closed c1883tr_closed
noncomputable def c1883 : VerifiedNonhalting4 := ⟨c1883M,
  GhostNGram.check_neverHalts c1883M c1883S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1883t_closed)⟩
noncomputable def c1884M : Machine 4 := unpackMachine4 715939257
noncomputable def c1884tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfdc0cb0c1f0f4cfdc007c0100c3c30f0300c1
noncomputable def c1884tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf3f3cfc0e30cfc333ccbf32f0c8332ccc8c0e
noncomputable def c1884t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c1884tl c1884tr
noncomputable def c1884S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1884t⟩
theorem c1884tl_closed : every (GhostNGram.checkLocal c1884M c1884S 1) c1884tl.values = true := by
  decide +kernel
theorem c1884tr_closed : every (GhostNGram.checkLocal c1884M c1884S 1) c1884tr.values = true := by
  decide +kernel
theorem c1884t_closed : every (GhostNGram.checkLocal c1884M c1884S 1) c1884t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c1884tl c1884tr (by decide +kernel) c1884tl_closed c1884tr_closed
noncomputable def c1884 : VerifiedNonhalting4 := ⟨c1884M,
  GhostNGram.check_neverHalts c1884M c1884S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1884t_closed)⟩
noncomputable def c1885M : Machine 4 := unpackMachine4 747939257
noncomputable def c1885t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x33cfc3ef0cc33230cbc3230f8cfd0307c3dc004030f0c3c0cf007cfd
noncomputable def c1885S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1885t⟩
theorem c1885t_closed : every (GhostNGram.checkLocal c1885M c1885S 1) c1885t.values = true := by
  decide +kernel
noncomputable def c1885 : VerifiedNonhalting4 := ⟨c1885M,
  GhostNGram.check_neverHalts c1885M c1885S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1885t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part138
