import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part195
noncomputable def c2004M : Machine 4 := unpackMachine4 1326935437
noncomputable def c2004tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fc3ff0f3c30f033c33f03cc0330ccc0c3000c3030f0c3f30
noncomputable def c2004tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ffc03c73fc33f3cfc3ff0f3cfcf033c30f3c3cccf30fc
noncomputable def c2004tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12348) c2004tll c2004tlr
noncomputable def c2004trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfcb3f23f343cdcf37fcd33340cdc334ff133c7cf1ffc7ccd
noncomputable def c2004trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfcfff3cccff03ff0ff33f3fe3ffbcfeffc8cfe0ffbffe
noncomputable def c2004tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c2004trl c2004trr
noncomputable def c2004t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c2004tl c2004tr
noncomputable def c2004S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c2004t⟩
theorem c2004tll_closed : every (GhostNGram.checkLocal c2004M c2004S 1) c2004tll.values = true := by
  decide +kernel
theorem c2004tlr_closed : every (GhostNGram.checkLocal c2004M c2004S 1) c2004tlr.values = true := by
  decide +kernel
theorem c2004tl_closed : every (GhostNGram.checkLocal c2004M c2004S 1) c2004tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12348) c2004tll c2004tlr (by decide +kernel) c2004tll_closed c2004tlr_closed
theorem c2004trl_closed : every (GhostNGram.checkLocal c2004M c2004S 1) c2004trl.values = true := by
  decide +kernel
theorem c2004trr_closed : every (GhostNGram.checkLocal c2004M c2004S 1) c2004trr.values = true := by
  decide +kernel
theorem c2004tr_closed : every (GhostNGram.checkLocal c2004M c2004S 1) c2004tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c2004trl c2004trr (by decide +kernel) c2004trl_closed c2004trr_closed
theorem c2004t_closed : every (GhostNGram.checkLocal c2004M c2004S 1) c2004t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c2004tl c2004tr (by decide +kernel) c2004tl_closed c2004tr_closed
noncomputable def c2004 : VerifiedNonhalting4 := ⟨c2004M,
  GhostNGram.check_neverHalts c2004M c2004S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2004t_closed)⟩
noncomputable def c2005M : Machine 4 := unpackMachine4 1326943437
noncomputable def c2005tllll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x3d60000e6c1294806c9b08252000e6c0f58000048c4a52000e6c2b0480039b082520001230ef500001804a5200012320948000180000000006012948000180ac120000602b04800048c
noncomputable def c2005tlllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x2094cd8c9b0ac1336326c0f58318c9b08252c6326c2b04b18c9b04a5336326c2b048d8c9b03d6036326c12948d8c9b0ac1201b26c0f58006c9b0825236326c1294b18c9b0
noncomputable def c2005tlll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2238886365616) c2005tllll c2005tlllr
noncomputable def c2005tllrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x4a5201ce6c209480739b0ac1339b26c1294ce6c9b0825339b26c0f584e6c9b0ac12c9b26c1294b26c9b08252c9b26c2b048e6c9b04a5239b26c20948e6c9b03d6039b26c0f58326c9b0
noncomputable def c2005tllrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x2b04cd939b03d61364e6c1294cd939b0ac12c64e6c0f5831939b08253364e6c0f580d939b04a52c64e6c20948d939b03d6001ce6c12948d939b0ac12364e6c2094b1939b0
noncomputable def c2005tllr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2956145932720) c2005tllrl c2005tllrr
noncomputable def c2005tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1054495787440) c2005tlll c2005tllr
noncomputable def c2005tlrll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x8252000d332b0480034cc3d6139ce6c2094ce739b0ac1339ce6c129480034cc3d60c9ce6c2094b2739b0ac12c9ce6c0f580e739b0825239ce6c2b048e739b04a52c9ce6c1294ce739b0
noncomputable def c2005tlrlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0xf58318c4cc4a533631332094b18c4cc3d603631331294b18c4ccac12c6313312948d8c4cc82523631332b04806c4cc4a5201b1332094806c4cc3d6001b1332b048d8c4cc
noncomputable def c2005tlrl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1054414484684) c2005tlrll c2005tlrlr
noncomputable def c2005tlrrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xac1339b1330f584e6c4cc4a5339b1332b04b26c4cc3d60c9b1332094ce6c4cc4a52c9b1332b048e6c4cc3d6039b13312948e6c4ccac133631330f584d8c4cc825239b1332094b26c4cc
noncomputable def c2005tlrrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x1294cd934cc8253364d332b04b1934cc4a52c64d332094b1934cc3d60c64d3320948d934ccac12364d330f5800734cc825201cd332b0480734cc4a52364d330f580d934cc
noncomputable def c2005tlrr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1276813718732) c2005tlrrl c2005tlrrr
noncomputable def c2005tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2238967235788) c2005tlrl c2005tlrr
noncomputable def c2005tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1276828400048) c2005tll c2005tlr
noncomputable def c2005trlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x3d6139cd3300000003281825339cd330f5832734cc4a5339cd332b04ce734cc8252c9cd330f580e734cc4a52c9cd3320948e734cc3d61364d3312948e734ccac1239cd332b04b2734cc
noncomputable def c2005trllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x1294b18c6258252c631896b048d8c6254a5236318960948d8c6253d603631896094806c625ac1201b1894f5800036258252000d896b0480036254a5201b1894f58006c625
noncomputable def c2005trll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1276813260325) c2005trlll c2005trllr
noncomputable def c2005trlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x3d60c9b1895294ce6c6258252c9b1894f580e6c6254a52c9b1896b04b26c625825239b1894f584d8c6254a5239b1896094cd8c6253d60c631895294cd8c625ac133631896b048e6c625
noncomputable def c2005trlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x2094b193625ac12c64d894f580d936258252364d896b048d936254a52c64d896b0480736253d6001cd8952948073625ac1339b1894f584e6c625825201cd8952948d93625
noncomputable def c2005trlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2238968153637) c2005trlrl c2005trlrr
noncomputable def c2005trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2956197414437) c2005trll c2005trlr
noncomputable def c2005trrll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x4a5339cd896094ce73625ac12c9cd895294b2736258252c9cd894f583273625ac1239cd8952948e73625825239cd896b04cd936254a53364d896094cd936253d61364d894f580e73625
noncomputable def c2005trrlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x7ab193bc101eb364ef0407a8073bc101eac9b2f0407ace6cbc101ea364ef0407ab18cbc101eb3632f0407a806cbc13d6139cd8940778003ba901ea3632f0407a8e6cbc1
noncomputable def c2005trrl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2956227720741) c2005trrll c2005trrlr
noncomputable def c2005trrrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x77800050f01ea000e17c003b277ad6000f365eb580038e77ad6000f39deb580038077abe000e365eb58000006538201eac9cef0407ace73bc1000e000de58003b197ad6
noncomputable def c2005trrrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x7ab27385f01eb39ce17c07acd9385f01ea364e17c07ab19385f01ea39ce17c07ab26c85f01eb39b217c07acd8c85f01ea363217c07ab18c85f01ea39b217c07a807385f
noncomputable def c2005trrr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 32883787871) c2005trrrl c2005trrrr
noncomputable def c2005trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 32898497473) c2005trrl c2005trrr
noncomputable def c2005tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1054466455077) c2005trl c2005trr
noncomputable def c2005t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2956226802892) c2005tl c2005tr
noncomputable def c2005S : GhostNGram.Certificate 4 := ⟨(unpackWindows 16 3 5 0x9ce6c9cc739cd936326364c039ce6c64d839b26c6318c1b1801b00018000), (unpackWindows 8 3 5 0x1ea7ac0077d609825294a40038000), c2005t⟩
theorem c2005tllll_closed : every (GhostNGram.checkLocal c2005M c2005S 2) c2005tllll.values = true := by
  decide +kernel
theorem c2005tlllr_closed : every (GhostNGram.checkLocal c2005M c2005S 2) c2005tlllr.values = true := by
  decide +kernel
theorem c2005tlll_closed : every (GhostNGram.checkLocal c2005M c2005S 2) c2005tlll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2238886365616) c2005tllll c2005tlllr (by decide +kernel) c2005tllll_closed c2005tlllr_closed
theorem c2005tllrl_closed : every (GhostNGram.checkLocal c2005M c2005S 2) c2005tllrl.values = true := by
  decide +kernel
theorem c2005tllrr_closed : every (GhostNGram.checkLocal c2005M c2005S 2) c2005tllrr.values = true := by
  decide +kernel
theorem c2005tllr_closed : every (GhostNGram.checkLocal c2005M c2005S 2) c2005tllr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2956145932720) c2005tllrl c2005tllrr (by decide +kernel) c2005tllrl_closed c2005tllrr_closed
theorem c2005tll_closed : every (GhostNGram.checkLocal c2005M c2005S 2) c2005tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1054495787440) c2005tlll c2005tllr (by decide +kernel) c2005tlll_closed c2005tllr_closed
theorem c2005tlrll_closed : every (GhostNGram.checkLocal c2005M c2005S 2) c2005tlrll.values = true := by
  decide +kernel
theorem c2005tlrlr_closed : every (GhostNGram.checkLocal c2005M c2005S 2) c2005tlrlr.values = true := by
  decide +kernel
theorem c2005tlrl_closed : every (GhostNGram.checkLocal c2005M c2005S 2) c2005tlrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1054414484684) c2005tlrll c2005tlrlr (by decide +kernel) c2005tlrll_closed c2005tlrlr_closed
theorem c2005tlrrl_closed : every (GhostNGram.checkLocal c2005M c2005S 2) c2005tlrrl.values = true := by
  decide +kernel
theorem c2005tlrrr_closed : every (GhostNGram.checkLocal c2005M c2005S 2) c2005tlrrr.values = true := by
  decide +kernel
theorem c2005tlrr_closed : every (GhostNGram.checkLocal c2005M c2005S 2) c2005tlrr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1276813718732) c2005tlrrl c2005tlrrr (by decide +kernel) c2005tlrrl_closed c2005tlrrr_closed
theorem c2005tlr_closed : every (GhostNGram.checkLocal c2005M c2005S 2) c2005tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2238967235788) c2005tlrl c2005tlrr (by decide +kernel) c2005tlrl_closed c2005tlrr_closed
theorem c2005tl_closed : every (GhostNGram.checkLocal c2005M c2005S 2) c2005tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1276828400048) c2005tll c2005tlr (by decide +kernel) c2005tll_closed c2005tlr_closed
theorem c2005trlll_closed : every (GhostNGram.checkLocal c2005M c2005S 2) c2005trlll.values = true := by
  decide +kernel
theorem c2005trllr_closed : every (GhostNGram.checkLocal c2005M c2005S 2) c2005trllr.values = true := by
  decide +kernel
theorem c2005trll_closed : every (GhostNGram.checkLocal c2005M c2005S 2) c2005trll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1276813260325) c2005trlll c2005trllr (by decide +kernel) c2005trlll_closed c2005trllr_closed
theorem c2005trlrl_closed : every (GhostNGram.checkLocal c2005M c2005S 2) c2005trlrl.values = true := by
  decide +kernel
theorem c2005trlrr_closed : every (GhostNGram.checkLocal c2005M c2005S 2) c2005trlrr.values = true := by
  decide +kernel
theorem c2005trlr_closed : every (GhostNGram.checkLocal c2005M c2005S 2) c2005trlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2238968153637) c2005trlrl c2005trlrr (by decide +kernel) c2005trlrl_closed c2005trlrr_closed
theorem c2005trl_closed : every (GhostNGram.checkLocal c2005M c2005S 2) c2005trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2956197414437) c2005trll c2005trlr (by decide +kernel) c2005trll_closed c2005trlr_closed
theorem c2005trrll_closed : every (GhostNGram.checkLocal c2005M c2005S 2) c2005trrll.values = true := by
  decide +kernel
theorem c2005trrlr_closed : every (GhostNGram.checkLocal c2005M c2005S 2) c2005trrlr.values = true := by
  decide +kernel
theorem c2005trrl_closed : every (GhostNGram.checkLocal c2005M c2005S 2) c2005trrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2956227720741) c2005trrll c2005trrlr (by decide +kernel) c2005trrll_closed c2005trrlr_closed
theorem c2005trrrl_closed : every (GhostNGram.checkLocal c2005M c2005S 2) c2005trrrl.values = true := by
  decide +kernel
theorem c2005trrrr_closed : every (GhostNGram.checkLocal c2005M c2005S 2) c2005trrrr.values = true := by
  decide +kernel
theorem c2005trrr_closed : every (GhostNGram.checkLocal c2005M c2005S 2) c2005trrr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 32883787871) c2005trrrl c2005trrrr (by decide +kernel) c2005trrrl_closed c2005trrrr_closed
theorem c2005trr_closed : every (GhostNGram.checkLocal c2005M c2005S 2) c2005trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 32898497473) c2005trrl c2005trrr (by decide +kernel) c2005trrl_closed c2005trrr_closed
theorem c2005tr_closed : every (GhostNGram.checkLocal c2005M c2005S 2) c2005tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1054466455077) c2005trl c2005trr (by decide +kernel) c2005trl_closed c2005trr_closed
theorem c2005t_closed : every (GhostNGram.checkLocal c2005M c2005S 2) c2005t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2956226802892) c2005tl c2005tr (by decide +kernel) c2005tl_closed c2005tr_closed
noncomputable def c2005 : VerifiedNonhalting4 := ⟨c2005M,
  GhostNGram.check_neverHalts c2005M c2005S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2005t_closed)⟩
noncomputable def c2006M : Machine 4 := unpackMachine4 1326975437
noncomputable def c2006tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc3f4cfdf3c70f133c40fdf0f303c30f0c3000c3030f0c00f1
noncomputable def c2006tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccff33fffecff8ffef03ccfef3f8ff20fcb3f2ffc83fe
noncomputable def c2006t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c2006tl c2006tr
noncomputable def c2006S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2006t⟩
theorem c2006tl_closed : every (GhostNGram.checkLocal c2006M c2006S 1) c2006tl.values = true := by
  decide +kernel
theorem c2006tr_closed : every (GhostNGram.checkLocal c2006M c2006S 1) c2006tr.values = true := by
  decide +kernel
theorem c2006t_closed : every (GhostNGram.checkLocal c2006M c2006S 1) c2006t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c2006tl c2006tr (by decide +kernel) c2006tl_closed c2006tr_closed
noncomputable def c2006 : VerifiedNonhalting4 := ⟨c2006M,
  GhostNGram.check_neverHalts c2006M c2006S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2006t_closed)⟩
noncomputable def c2007M : Machine 4 := unpackMachine4 1326983437
noncomputable def c2007tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f70fd33c7cf130f7c3103c4c3000c3030c0f30f1
noncomputable def c2007tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333fccf3ffbffef03fcfe0ffbff2cfc8ff233fb3fe
noncomputable def c2007t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c2007tl c2007tr
noncomputable def c2007S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2007t⟩
theorem c2007tl_closed : every (GhostNGram.checkLocal c2007M c2007S 1) c2007tl.values = true := by
  decide +kernel
theorem c2007tr_closed : every (GhostNGram.checkLocal c2007M c2007S 1) c2007tr.values = true := by
  decide +kernel
theorem c2007t_closed : every (GhostNGram.checkLocal c2007M c2007S 1) c2007t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c2007tl c2007tr (by decide +kernel) c2007tl_closed c2007tr_closed
noncomputable def c2007 : VerifiedNonhalting4 := ⟨c2007M,
  GhostNGram.check_neverHalts c2007M c2007S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2007t_closed)⟩
noncomputable def c2008M : Machine 4 := unpackMachine4 1326999437
noncomputable def c2008tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfcb3f2f3c40fdc3f40f1c3c4c3000c3030c0f0cf1
noncomputable def c2008tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccff33fffe303fc0f0ffb3feffc8cfef3f8ffe
noncomputable def c2008t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c2008tl c2008tr
noncomputable def c2008S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2008t⟩
theorem c2008tl_closed : every (GhostNGram.checkLocal c2008M c2008S 1) c2008tl.values = true := by
  decide +kernel
theorem c2008tr_closed : every (GhostNGram.checkLocal c2008M c2008S 1) c2008tr.values = true := by
  decide +kernel
theorem c2008t_closed : every (GhostNGram.checkLocal c2008M c2008S 1) c2008t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c2008tl c2008tr (by decide +kernel) c2008tl_closed c2008tr_closed
noncomputable def c2008 : VerifiedNonhalting4 := ⟨c2008M,
  GhostNGram.check_neverHalts c2008M c2008S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2008t_closed)⟩
noncomputable def c2009M : Machine 4 := unpackMachine4 1327015437
noncomputable def c2009tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0f30fcffc303c30f03f0cfc0c3000c3030f0c0ff0
noncomputable def c2009tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f1cfc70f133c7cf13ff3ffcf3f03fccff00f1
noncomputable def c2009tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3324) c2009tll c2009tlr
noncomputable def c2009trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcfc8ff23ff7ffd0fcbcfd0ff70fdffc40fd33f73fd
noncomputable def c2009trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfcfff3fc0f333fccfcff8ffe33fbcfe0ffbffe
noncomputable def c2009tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c2009trl c2009trr
noncomputable def c2009t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c2009tl c2009tr
noncomputable def c2009S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2009t⟩
theorem c2009tll_closed : every (GhostNGram.checkLocal c2009M c2009S 1) c2009tll.values = true := by
  decide +kernel
theorem c2009tlr_closed : every (GhostNGram.checkLocal c2009M c2009S 1) c2009tlr.values = true := by
  decide +kernel
theorem c2009tl_closed : every (GhostNGram.checkLocal c2009M c2009S 1) c2009tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3324) c2009tll c2009tlr (by decide +kernel) c2009tll_closed c2009tlr_closed
theorem c2009trl_closed : every (GhostNGram.checkLocal c2009M c2009S 1) c2009trl.values = true := by
  decide +kernel
theorem c2009trr_closed : every (GhostNGram.checkLocal c2009M c2009S 1) c2009trr.values = true := by
  decide +kernel
theorem c2009tr_closed : every (GhostNGram.checkLocal c2009M c2009S 1) c2009tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c2009trl c2009trr (by decide +kernel) c2009trl_closed c2009trr_closed
theorem c2009t_closed : every (GhostNGram.checkLocal c2009M c2009S 1) c2009t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c2009tl c2009tr (by decide +kernel) c2009tl_closed c2009tr_closed
noncomputable def c2009 : VerifiedNonhalting4 := ⟨c2009M,
  GhostNGram.check_neverHalts c2009M c2009S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2009t_closed)⟩
noncomputable def c2010M : Machine 4 := unpackMachine4 1327023437
noncomputable def c2010tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfccff3c3cc3f0cfcf0c303c00c303030c0c3c
noncomputable def c2010tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f73f13fc7ff133c7cf1fff00f1c3c43f1
noncomputable def c2010tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4092) c2010tll c2010tlr
noncomputable def c2010trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffc83f2cfc8ff2cff4ffd33f7cfd0ff7ffd
noncomputable def c2010trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3cccff33cfcf3ffbffef3f83fecffbc0f
noncomputable def c2010tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c2010trl c2010trr
noncomputable def c2010t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c2010tl c2010tr
noncomputable def c2010S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2010t⟩
theorem c2010tll_closed : every (GhostNGram.checkLocal c2010M c2010S 1) c2010tll.values = true := by
  decide +kernel
theorem c2010tlr_closed : every (GhostNGram.checkLocal c2010M c2010S 1) c2010tlr.values = true := by
  decide +kernel
theorem c2010tl_closed : every (GhostNGram.checkLocal c2010M c2010S 1) c2010tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4092) c2010tll c2010tlr (by decide +kernel) c2010tll_closed c2010tlr_closed
theorem c2010trl_closed : every (GhostNGram.checkLocal c2010M c2010S 1) c2010trl.values = true := by
  decide +kernel
theorem c2010trr_closed : every (GhostNGram.checkLocal c2010M c2010S 1) c2010trr.values = true := by
  decide +kernel
theorem c2010tr_closed : every (GhostNGram.checkLocal c2010M c2010S 1) c2010tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c2010trl c2010trr (by decide +kernel) c2010trl_closed c2010trr_closed
theorem c2010t_closed : every (GhostNGram.checkLocal c2010M c2010S 1) c2010t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c2010tl c2010tr (by decide +kernel) c2010tl_closed c2010tr_closed
noncomputable def c2010 : VerifiedNonhalting4 := ⟨c2010M,
  GhostNGram.check_neverHalts c2010M c2010S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2010t_closed)⟩
noncomputable def c2011M : Machine 4 := unpackMachine4 1327031437
noncomputable def c2011tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30fd0fc8cf1f3c40fdc0f00f100c303030c30f1
noncomputable def c2011tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccff33cffefffbc0ff3f83fe3fcbff233fb3fe
noncomputable def c2011t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c2011tl c2011tr
noncomputable def c2011S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2011t⟩
theorem c2011tl_closed : every (GhostNGram.checkLocal c2011M c2011S 1) c2011tl.values = true := by
  decide +kernel
theorem c2011tr_closed : every (GhostNGram.checkLocal c2011M c2011S 1) c2011tr.values = true := by
  decide +kernel
theorem c2011t_closed : every (GhostNGram.checkLocal c2011M c2011S 1) c2011t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c2011tl c2011tr (by decide +kernel) c2011tl_closed c2011tr_closed
noncomputable def c2011 : VerifiedNonhalting4 := ⟨c2011M,
  GhostNGram.check_neverHalts c2011M c2011S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2011t_closed)⟩
noncomputable def c2012M : Machine 4 := unpackMachine4 1326887457
noncomputable def c2012tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fcbff2f3c43f2cfc80f1c3c703c00c303030c4cf1
noncomputable def c2012tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccff33fffe303fc0f0ffb3fec3f8cfef3f8ffe
noncomputable def c2012t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c2012tl c2012tr
noncomputable def c2012S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2012t⟩
theorem c2012tl_closed : every (GhostNGram.checkLocal c2012M c2012S 1) c2012tl.values = true := by
  decide +kernel
theorem c2012tr_closed : every (GhostNGram.checkLocal c2012M c2012S 1) c2012tr.values = true := by
  decide +kernel
theorem c2012t_closed : every (GhostNGram.checkLocal c2012M c2012S 1) c2012t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c2012tl c2012tr (by decide +kernel) c2012tl_closed c2012tr_closed
noncomputable def c2012 : VerifiedNonhalting4 := ⟨c2012M,
  GhostNGram.check_neverHalts c2012M c2012S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2012t_closed)⟩
noncomputable def c2013M : Machine 4 := unpackMachine4 1326887477
noncomputable def c2013tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f2cfcbcf130cbc3203c70f100c3030c0f0cf1
noncomputable def c2013tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf33fffef03cccf0ffb3feffc8cfef3f8ffe
noncomputable def c2013t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c2013tl c2013tr
noncomputable def c2013S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2013t⟩
theorem c2013tl_closed : every (GhostNGram.checkLocal c2013M c2013S 1) c2013tl.values = true := by
  decide +kernel
theorem c2013tr_closed : every (GhostNGram.checkLocal c2013M c2013S 1) c2013tr.values = true := by
  decide +kernel
theorem c2013t_closed : every (GhostNGram.checkLocal c2013M c2013S 1) c2013t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c2013tl c2013tr (by decide +kernel) c2013tl_closed c2013tr_closed
noncomputable def c2013 : VerifiedNonhalting4 := ⟨c2013M,
  GhostNGram.check_neverHalts c2013M c2013S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2013t_closed)⟩
noncomputable def c2014M : Machine 4 := unpackMachine4 1454887497
noncomputable def c2014tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33f23fcbcf2f3c4cf20fc80f1c3c703c00c3030c0c4cf1
noncomputable def c2014tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333fccf300fc03f03f3fe3ffbcfef0f8cfe0ffbffe
noncomputable def c2014t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c2014tl c2014tr
noncomputable def c2014S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2014t⟩
theorem c2014tl_closed : every (GhostNGram.checkLocal c2014M c2014S 1) c2014tl.values = true := by
  decide +kernel
theorem c2014tr_closed : every (GhostNGram.checkLocal c2014M c2014S 1) c2014tr.values = true := by
  decide +kernel
theorem c2014t_closed : every (GhostNGram.checkLocal c2014M c2014S 1) c2014t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c2014tl c2014tr (by decide +kernel) c2014tl_closed c2014tr_closed
noncomputable def c2014 : VerifiedNonhalting4 := ⟨c2014M,
  GhostNGram.check_neverHalts c2014M c2014S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2014t_closed)⟩
noncomputable def c2015M : Machine 4 := unpackMachine4 2094887497
noncomputable def c2015tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33f23fc8cf1f3c43f2f0c40f100c3030c0f30f1
noncomputable def c2015tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf33cc33f03cccfcff8ffe33fbcfe0ffbffe
noncomputable def c2015t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c2015tl c2015tr
noncomputable def c2015S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2015t⟩
theorem c2015tl_closed : every (GhostNGram.checkLocal c2015M c2015S 1) c2015tl.values = true := by
  decide +kernel
theorem c2015tr_closed : every (GhostNGram.checkLocal c2015M c2015S 1) c2015tr.values = true := by
  decide +kernel
theorem c2015t_closed : every (GhostNGram.checkLocal c2015M c2015S 1) c2015t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c2015tl c2015tr (by decide +kernel) c2015tl_closed c2015tr_closed
noncomputable def c2015 : VerifiedNonhalting4 := ⟨c2015M,
  GhostNGram.check_neverHalts c2015M c2015S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2015t_closed)⟩
noncomputable def c2016M : Machine 4 := unpackMachine4 1326895537
noncomputable def c2016tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3c4cf10ff00fcc3f33fcffc03f03fc0cf000c3030f3c303c
noncomputable def c2016tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f3ffcf333fffef03fccf0ff83f233f8fcd0fc43cdff34ffe
noncomputable def c2016t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c2016tl c2016tr
noncomputable def c2016S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2016t⟩
theorem c2016tl_closed : every (GhostNGram.checkLocal c2016M c2016S 1) c2016tl.values = true := by
  decide +kernel
theorem c2016tr_closed : every (GhostNGram.checkLocal c2016M c2016S 1) c2016tr.values = true := by
  decide +kernel
theorem c2016t_closed : every (GhostNGram.checkLocal c2016M c2016S 1) c2016t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c2016tl c2016tr (by decide +kernel) c2016tl_closed c2016tr_closed
noncomputable def c2016 : VerifiedNonhalting4 := ⟨c2016M,
  GhostNGram.check_neverHalts c2016M c2016S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2016t_closed)⟩
noncomputable def c2017M : Machine 4 := unpackMachine4 1326911537
noncomputable def c2017tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xff343f2cf37cf10f34fcdc3c703c03c4cf000c3030f3c0cf1
noncomputable def c2017tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333fccf303cffefffbc0f0ff8cfef3f80fe3fcbff2c3fb3fe
noncomputable def c2017t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c2017tl c2017tr
noncomputable def c2017S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2017t⟩
theorem c2017tl_closed : every (GhostNGram.checkLocal c2017M c2017S 1) c2017tl.values = true := by
  decide +kernel
theorem c2017tr_closed : every (GhostNGram.checkLocal c2017M c2017S 1) c2017tr.values = true := by
  decide +kernel
theorem c2017t_closed : every (GhostNGram.checkLocal c2017M c2017S 1) c2017t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c2017tl c2017tr (by decide +kernel) c2017tl_closed c2017tr_closed
noncomputable def c2017 : VerifiedNonhalting4 := ⟨c2017M,
  GhostNGram.check_neverHalts c2017M c2017S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2017t_closed)⟩
noncomputable def c2018M : Machine 4 := unpackMachine4 1326919537
noncomputable def c2018tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ff000f03f0cfc0ff0c3c0cf000c303003c3cf0
noncomputable def c2018tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33f13fc4cf1f3c43f1cff00f103f30fc0ff30f1
noncomputable def c2018tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12348) c2018tll c2018tlr
noncomputable def c2018trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfe0ff8ff2ffc8cfeff343f20f373cd3f373f2
noncomputable def c2018trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfcfff3fccf0f3f3cf033f0cf3ffbffef03cccf
noncomputable def c2018tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13310) c2018trl c2018trr
noncomputable def c2018t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c2018tl c2018tr
noncomputable def c2018S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2018t⟩
theorem c2018tll_closed : every (GhostNGram.checkLocal c2018M c2018S 1) c2018tll.values = true := by
  decide +kernel
theorem c2018tlr_closed : every (GhostNGram.checkLocal c2018M c2018S 1) c2018tlr.values = true := by
  decide +kernel
theorem c2018tl_closed : every (GhostNGram.checkLocal c2018M c2018S 1) c2018tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12348) c2018tll c2018tlr (by decide +kernel) c2018tll_closed c2018tlr_closed
theorem c2018trl_closed : every (GhostNGram.checkLocal c2018M c2018S 1) c2018trl.values = true := by
  decide +kernel
theorem c2018trr_closed : every (GhostNGram.checkLocal c2018M c2018S 1) c2018trr.values = true := by
  decide +kernel
theorem c2018tr_closed : every (GhostNGram.checkLocal c2018M c2018S 1) c2018tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13310) c2018trl c2018trr (by decide +kernel) c2018trl_closed c2018trr_closed
theorem c2018t_closed : every (GhostNGram.checkLocal c2018M c2018S 1) c2018t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c2018tl c2018tr (by decide +kernel) c2018tl_closed c2018tr_closed
noncomputable def c2018 : VerifiedNonhalting4 := ⟨c2018M,
  GhostNGram.check_neverHalts c2018M c2018S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2018t_closed)⟩
noncomputable def c2019M : Machine 4 := unpackMachine4 1326935537
noncomputable def c2019tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33f03fc0cf0f3c03f0ccc00f000c30300cc30f0
noncomputable def c2019tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff30fc33f3cfc3cf3f3cc0f033cccf00fc
noncomputable def c2019tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16368) c2019tll c2019tlr
noncomputable def c2019trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfcdff34ff1ffc43cd33c7cf13ff3ffc03c43f1
noncomputable def c2019trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3cccff33cfcffffbc0f33f83fe3ffbf0f
noncomputable def c2019tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c2019trl c2019trr
noncomputable def c2019t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13308) c2019tl c2019tr
noncomputable def c2019S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2019t⟩
theorem c2019tll_closed : every (GhostNGram.checkLocal c2019M c2019S 1) c2019tll.values = true := by
  decide +kernel
theorem c2019tlr_closed : every (GhostNGram.checkLocal c2019M c2019S 1) c2019tlr.values = true := by
  decide +kernel
theorem c2019tl_closed : every (GhostNGram.checkLocal c2019M c2019S 1) c2019tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16368) c2019tll c2019tlr (by decide +kernel) c2019tll_closed c2019tlr_closed
theorem c2019trl_closed : every (GhostNGram.checkLocal c2019M c2019S 1) c2019trl.values = true := by
  decide +kernel
theorem c2019trr_closed : every (GhostNGram.checkLocal c2019M c2019S 1) c2019trr.values = true := by
  decide +kernel
theorem c2019tr_closed : every (GhostNGram.checkLocal c2019M c2019S 1) c2019tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c2019trl c2019trr (by decide +kernel) c2019trl_closed c2019trr_closed
theorem c2019t_closed : every (GhostNGram.checkLocal c2019M c2019S 1) c2019t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13308) c2019tl c2019tr (by decide +kernel) c2019tl_closed c2019tr_closed
noncomputable def c2019 : VerifiedNonhalting4 := ⟨c2019M,
  GhostNGram.check_neverHalts c2019M c2019S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2019t_closed)⟩
noncomputable def c2020M : Machine 4 := unpackMachine4 1326959537
noncomputable def c2020tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf13c3c7c3fcf00f3c0fcf3ff0f3f003fc0f0f0000c3c03000fc0fff0
noncomputable def c2020tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3cf3cffcf3c03c0f0f3c33c30fe0cff803f20cf343fcd03fc83ffe
noncomputable def c2020t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4081) c2020tl c2020tr
noncomputable def c2020S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c2020t⟩
theorem c2020tl_closed : every (GhostNGram.checkLocal c2020M c2020S 2) c2020tl.values = true := by
  decide +kernel
theorem c2020tr_closed : every (GhostNGram.checkLocal c2020M c2020S 2) c2020tr.values = true := by
  decide +kernel
theorem c2020t_closed : every (GhostNGram.checkLocal c2020M c2020S 2) c2020t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4081) c2020tl c2020tr (by decide +kernel) c2020tl_closed c2020tr_closed
noncomputable def c2020 : VerifiedNonhalting4 := ⟨c2020M,
  GhostNGram.check_neverHalts c2020M c2020S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2020t_closed)⟩
noncomputable def c2021M : Machine 4 := unpackMachine4 1326975537
noncomputable def c2021tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3c4ffcfff03fc33f3cfccff303c3fc3ff0f3c0030c0c0cf00fc30fc
noncomputable def c2021tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fcff33cfcff03cffefff8ccf33fbffd0fc83fdf3c43f13ff43fe
noncomputable def c2021t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3313) c2021tl c2021tr
noncomputable def c2021S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2021t⟩
theorem c2021tl_closed : every (GhostNGram.checkLocal c2021M c2021S 1) c2021tl.values = true := by
  decide +kernel
theorem c2021tr_closed : every (GhostNGram.checkLocal c2021M c2021S 1) c2021tr.values = true := by
  decide +kernel
theorem c2021t_closed : every (GhostNGram.checkLocal c2021M c2021S 1) c2021t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3313) c2021tl c2021tr (by decide +kernel) c2021tl_closed c2021tr_closed
noncomputable def c2021 : VerifiedNonhalting4 := ⟨c2021M,
  GhostNGram.check_neverHalts c2021M c2021S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2021t_closed)⟩
noncomputable def c2022M : Machine 4 := unpackMachine4 1326983537
noncomputable def c2022tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33f7cfd33c7cf1f0f703cf0c4cf000c3030f3c00f1
noncomputable def c2022tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccff33cffefffbc0f33fbcfe3ff7ffd0fc83fe
noncomputable def c2022t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c2022tl c2022tr
noncomputable def c2022S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2022t⟩
theorem c2022tl_closed : every (GhostNGram.checkLocal c2022M c2022S 1) c2022tl.values = true := by
  decide +kernel
theorem c2022tr_closed : every (GhostNGram.checkLocal c2022M c2022S 1) c2022tr.values = true := by
  decide +kernel
theorem c2022t_closed : every (GhostNGram.checkLocal c2022M c2022S 1) c2022t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c2022tl c2022tr (by decide +kernel) c2022tl_closed c2022tr_closed
noncomputable def c2022 : VerifiedNonhalting4 := ⟨c2022M,
  GhostNGram.check_neverHalts c2022M c2022S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2022t_closed)⟩
noncomputable def c2023M : Machine 4 := unpackMachine4 1326991537
noncomputable def c2023tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ff4cf1f3c43fdf3c303c00c303033c00f1
noncomputable def c2023tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccffffbc0f333c3fe0fc8cfef3f8ffe
noncomputable def c2023t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c2023tl c2023tr
noncomputable def c2023S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2023t⟩
theorem c2023tl_closed : every (GhostNGram.checkLocal c2023M c2023S 1) c2023tl.values = true := by
  decide +kernel
theorem c2023tr_closed : every (GhostNGram.checkLocal c2023M c2023S 1) c2023tr.values = true := by
  decide +kernel
theorem c2023t_closed : every (GhostNGram.checkLocal c2023M c2023S 1) c2023t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c2023tl c2023tr (by decide +kernel) c2023tl_closed c2023tr_closed
noncomputable def c2023 : VerifiedNonhalting4 := ⟨c2023M,
  GhostNGram.check_neverHalts c2023M c2023S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2023t_closed)⟩
noncomputable def c2024M : Machine 4 := unpackMachine4 1326999537
noncomputable def c2024tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fd03c4cf1f3c7cf000c303033c303c
noncomputable def c2024tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccffffbc0f333c3fefff43f233f8ffe
noncomputable def c2024t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c2024tl c2024tr
noncomputable def c2024S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2024t⟩
theorem c2024tl_closed : every (GhostNGram.checkLocal c2024M c2024S 1) c2024tl.values = true := by
  decide +kernel
theorem c2024tr_closed : every (GhostNGram.checkLocal c2024M c2024S 1) c2024tr.values = true := by
  decide +kernel
theorem c2024t_closed : every (GhostNGram.checkLocal c2024M c2024S 1) c2024t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c2024tl c2024tr (by decide +kernel) c2024tl_closed c2024tr_closed
noncomputable def c2024 : VerifiedNonhalting4 := ⟨c2024M,
  GhostNGram.check_neverHalts c2024M c2024S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2024t_closed)⟩
noncomputable def c2025M : Machine 4 := unpackMachine4 1327015537
noncomputable def c2025tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcf1fff00f1cff30fc0ff0ffcffc03f03fc0cf000c3030f3c303c
noncomputable def c2025tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f3ffcf333fffef03fccf0ff83f233f8ffd0fc43fdfff4ffe
noncomputable def c2025t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c2025tl c2025tr
noncomputable def c2025S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2025t⟩
theorem c2025tl_closed : every (GhostNGram.checkLocal c2025M c2025S 1) c2025tl.values = true := by
  decide +kernel
theorem c2025tr_closed : every (GhostNGram.checkLocal c2025M c2025S 1) c2025tr.values = true := by
  decide +kernel
theorem c2025t_closed : every (GhostNGram.checkLocal c2025M c2025S 1) c2025t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c2025tl c2025tr (by decide +kernel) c2025tl_closed c2025tr_closed
noncomputable def c2025 : VerifiedNonhalting4 := ⟨c2025M,
  GhostNGram.check_neverHalts c2025M c2025S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2025t_closed)⟩
noncomputable def c2026M : Machine 4 := unpackMachine4 1327023537
noncomputable def c2026tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cf10fc40f1c3f33fc33c4ff0ffc0cf000c3030f3c303c
noncomputable def c2026tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f3ffcff03cccff33c3fe3ff83f23ff7ffd33fbffe
noncomputable def c2026t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c2026tl c2026tr
noncomputable def c2026S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2026t⟩
theorem c2026tl_closed : every (GhostNGram.checkLocal c2026M c2026S 1) c2026tl.values = true := by
  decide +kernel
theorem c2026tr_closed : every (GhostNGram.checkLocal c2026M c2026S 1) c2026tr.values = true := by
  decide +kernel
theorem c2026t_closed : every (GhostNGram.checkLocal c2026M c2026S 1) c2026t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c2026tl c2026tr (by decide +kernel) c2026tl_closed c2026tr_closed
noncomputable def c2026 : VerifiedNonhalting4 := ⟨c2026M,
  GhostNGram.check_neverHalts c2026M c2026S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2026t_closed)⟩
noncomputable def c2027M : Machine 4 := unpackMachine4 1327031537
noncomputable def c2027tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33c7cf1c3f33fc03c4ff0ffc0cf000c3030f3c303c
noncomputable def c2027tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f3ffcff03cccff33c3fe3ff83f23ff7ffd33fbffe
noncomputable def c2027t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c2027tl c2027tr
noncomputable def c2027S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2027t⟩
theorem c2027tl_closed : every (GhostNGram.checkLocal c2027M c2027S 1) c2027tl.values = true := by
  decide +kernel
theorem c2027tr_closed : every (GhostNGram.checkLocal c2027M c2027S 1) c2027tr.values = true := by
  decide +kernel
theorem c2027t_closed : every (GhostNGram.checkLocal c2027M c2027S 1) c2027t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c2027tl c2027tr (by decide +kernel) c2027tl_closed c2027tr_closed
noncomputable def c2027 : VerifiedNonhalting4 := ⟨c2027M,
  GhostNGram.check_neverHalts c2027M c2027S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2027t_closed)⟩
noncomputable def c2028M : Machine 4 := unpackMachine4 1327039537
noncomputable def c2028tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3cffc003c7c3fcf03f003fc03ff00ff03ffc0f0f0000c3c0303cfc3c03c
noncomputable def c2028tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xfcf3ff3cf0cf0fff8f00f3cf3c0ff20c3f83ffd03fc433fd00fc833fe
noncomputable def c2028t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61681) c2028tl c2028tr
noncomputable def c2028S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c2028t⟩
theorem c2028tl_closed : every (GhostNGram.checkLocal c2028M c2028S 2) c2028tl.values = true := by
  decide +kernel
theorem c2028tr_closed : every (GhostNGram.checkLocal c2028M c2028S 2) c2028tr.values = true := by
  decide +kernel
theorem c2028t_closed : every (GhostNGram.checkLocal c2028M c2028S 2) c2028t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61681) c2028tl c2028tr (by decide +kernel) c2028tl_closed c2028tr_closed
noncomputable def c2028 : VerifiedNonhalting4 := ⟨c2028M,
  GhostNGram.check_neverHalts c2028M c2028S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2028t_closed)⟩
noncomputable def c2029M : Machine 4 := unpackMachine4 1326887557
noncomputable def c2029t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333fccffff83fe3ffbc0f0fc8cf1f3c703c00c303003c4cfe
noncomputable def c2029S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2029t⟩
theorem c2029t_closed : every (GhostNGram.checkLocal c2029M c2029S 1) c2029t.values = true := by
  decide +kernel
noncomputable def c2029 : VerifiedNonhalting4 := ⟨c2029M,
  GhostNGram.check_neverHalts c2029M c2029S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2029t_closed)⟩
noncomputable def c2030M : Machine 4 := unpackMachine4 1454887577
noncomputable def c2030tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf233c7cf133cb03100c3030c0f00f1
noncomputable def c2030tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccff00fc0f333cffef0f8cfe0ffbffe
noncomputable def c2030t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c2030tl c2030tr
noncomputable def c2030S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2030t⟩
theorem c2030tl_closed : every (GhostNGram.checkLocal c2030M c2030S 1) c2030tl.values = true := by
  decide +kernel
theorem c2030tr_closed : every (GhostNGram.checkLocal c2030M c2030S 1) c2030tr.values = true := by
  decide +kernel
theorem c2030t_closed : every (GhostNGram.checkLocal c2030M c2030S 1) c2030t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c2030tl c2030tr (by decide +kernel) c2030tl_closed c2030tr_closed
noncomputable def c2030 : VerifiedNonhalting4 := ⟨c2030M,
  GhostNGram.check_neverHalts c2030M c2030S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2030t_closed)⟩
noncomputable def c2031M : Machine 4 := unpackMachine4 2094887577
noncomputable def c2031tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcbcf133cbcf2f0c40f100c3030c0f0cf1
noncomputable def c2031tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccff0cfc0f333cffe33fbcfe0ffbffe
noncomputable def c2031t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c2031tl c2031tr
noncomputable def c2031S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2031t⟩
theorem c2031tl_closed : every (GhostNGram.checkLocal c2031M c2031S 1) c2031tl.values = true := by
  decide +kernel
theorem c2031tr_closed : every (GhostNGram.checkLocal c2031M c2031S 1) c2031tr.values = true := by
  decide +kernel
theorem c2031t_closed : every (GhostNGram.checkLocal c2031M c2031S 1) c2031t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c2031tl c2031tr (by decide +kernel) c2031tl_closed c2031tr_closed
noncomputable def c2031 : VerifiedNonhalting4 := ⟨c2031M,
  GhostNGram.check_neverHalts c2031M c2031S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2031t_closed)⟩
noncomputable def c2032M : Machine 4 := unpackMachine4 1710887597
noncomputable def c2032tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33ccfc003cc0f333000c30300cc30f0
noncomputable def c2032tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc4cf1f3c73fc3cf3f3cc3f00f1
noncomputable def c2032tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13116) c2032tll c2032tlr
noncomputable def c2032trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf30c0c3330cffe0fc8cfe0ffbffe
noncomputable def c2032trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3fccf3f3c0cfff0fc0ffc3cccf
noncomputable def c2032tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4035) c2032trl c2032trr
noncomputable def c2032t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c2032tl c2032tr
noncomputable def c2032S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2032t⟩
theorem c2032tll_closed : every (GhostNGram.checkLocal c2032M c2032S 1) c2032tll.values = true := by
  decide +kernel
theorem c2032tlr_closed : every (GhostNGram.checkLocal c2032M c2032S 1) c2032tlr.values = true := by
  decide +kernel
theorem c2032tl_closed : every (GhostNGram.checkLocal c2032M c2032S 1) c2032tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13116) c2032tll c2032tlr (by decide +kernel) c2032tll_closed c2032tlr_closed
theorem c2032trl_closed : every (GhostNGram.checkLocal c2032M c2032S 1) c2032trl.values = true := by
  decide +kernel
theorem c2032trr_closed : every (GhostNGram.checkLocal c2032M c2032S 1) c2032trr.values = true := by
  decide +kernel
theorem c2032tr_closed : every (GhostNGram.checkLocal c2032M c2032S 1) c2032tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4035) c2032trl c2032trr (by decide +kernel) c2032trl_closed c2032trr_closed
theorem c2032t_closed : every (GhostNGram.checkLocal c2032M c2032S 1) c2032t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c2032tl c2032tr (by decide +kernel) c2032tl_closed c2032tr_closed
noncomputable def c2032 : VerifiedNonhalting4 := ⟨c2032M,
  GhostNGram.check_neverHalts c2032M c2032S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2032t_closed)⟩
noncomputable def c2033M : Machine 4 := unpackMachine4 2030887597
noncomputable def c2033tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc8cf1f3c7c3c00c3030c0f00f1
noncomputable def c2033tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33fc0f333ccf30ff8ffefffbcf3
noncomputable def c2033t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c2033tl c2033tr
noncomputable def c2033S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2033t⟩
theorem c2033tl_closed : every (GhostNGram.checkLocal c2033M c2033S 1) c2033tl.values = true := by
  decide +kernel
theorem c2033tr_closed : every (GhostNGram.checkLocal c2033M c2033S 1) c2033tr.values = true := by
  decide +kernel
theorem c2033t_closed : every (GhostNGram.checkLocal c2033M c2033S 1) c2033t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c2033tl c2033tr (by decide +kernel) c2033tl_closed c2033tr_closed
noncomputable def c2033 : VerifiedNonhalting4 := ⟨c2033M,
  GhostNGram.check_neverHalts c2033M c2033S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2033t_closed)⟩
noncomputable def c2034M : Machine 4 := unpackMachine4 2350887597
noncomputable def c2034tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f2f3c43f103c4ffcfff0cf10ff00fcc3f03f000c3030c0f33fc
noncomputable def c2034tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f3ffcff33fc0f333c3cf3fcfcf30fcfffe0ff8ffe33cfff3
noncomputable def c2034t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c2034tl c2034tr
noncomputable def c2034S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2034t⟩
theorem c2034tl_closed : every (GhostNGram.checkLocal c2034M c2034S 1) c2034tl.values = true := by
  decide +kernel
theorem c2034tr_closed : every (GhostNGram.checkLocal c2034M c2034S 1) c2034tr.values = true := by
  decide +kernel
theorem c2034t_closed : every (GhostNGram.checkLocal c2034M c2034S 1) c2034t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c2034tl c2034tr (by decide +kernel) c2034tl_closed c2034tr_closed
noncomputable def c2034 : VerifiedNonhalting4 := ⟨c2034M,
  GhostNGram.check_neverHalts c2034M c2034S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2034t_closed)⟩
noncomputable def c2035M : Machine 4 := unpackMachine4 2670895217
noncomputable def c2035tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfcb3f2c034cf2f3cb0f133c703100c303003c7cf1
noncomputable def c2035tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333fccffffbc03f03c3fecff8cfeffcbc3ef3f8ffe
noncomputable def c2035t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c2035tl c2035tr
noncomputable def c2035S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2035t⟩
theorem c2035tl_closed : every (GhostNGram.checkLocal c2035M c2035S 1) c2035tl.values = true := by
  decide +kernel
theorem c2035tr_closed : every (GhostNGram.checkLocal c2035M c2035S 1) c2035tr.values = true := by
  decide +kernel
theorem c2035t_closed : every (GhostNGram.checkLocal c2035M c2035S 1) c2035t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c2035tl c2035tr (by decide +kernel) c2035tl_closed c2035tr_closed
noncomputable def c2035 : VerifiedNonhalting4 := ⟨c2035M,
  GhostNGram.check_neverHalts c2035M c2035S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2035t_closed)⟩
noncomputable def c2036M : Machine 4 := unpackMachine4 2670903217
noncomputable def c2036tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3c83f2c3cb00d03c8cf233c40f1c3c403100c3030c0c7cf1
noncomputable def c2036tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333fccff00cffefffbc0f0ff8cfef3f8c3e3fcbff2f0fb3fe
noncomputable def c2036t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c2036tl c2036tr
noncomputable def c2036S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2036t⟩
theorem c2036tl_closed : every (GhostNGram.checkLocal c2036M c2036S 1) c2036tl.values = true := by
  decide +kernel
theorem c2036tr_closed : every (GhostNGram.checkLocal c2036M c2036S 1) c2036tr.values = true := by
  decide +kernel
theorem c2036t_closed : every (GhostNGram.checkLocal c2036M c2036S 1) c2036t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c2036tl c2036tr (by decide +kernel) c2036tl_closed c2036tr_closed
noncomputable def c2036 : VerifiedNonhalting4 := ⟨c2036M,
  GhostNGram.check_neverHalts c2036M c2036S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2036t_closed)⟩
noncomputable def c2037M : Machine 4 := unpackMachine4 2670911217
noncomputable def c2037tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3c83f2f0c803230c8cf2f3c70f133c703100c303003c700d
noncomputable def c2037tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccff33fc033ffbffef03fcfe0ffbc3e3fcbff233fb3fe
noncomputable def c2037t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c2037tl c2037tr
noncomputable def c2037S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2037t⟩
theorem c2037tl_closed : every (GhostNGram.checkLocal c2037M c2037S 1) c2037tl.values = true := by
  decide +kernel
theorem c2037tr_closed : every (GhostNGram.checkLocal c2037M c2037S 1) c2037tr.values = true := by
  decide +kernel
theorem c2037t_closed : every (GhostNGram.checkLocal c2037M c2037S 1) c2037t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c2037tl c2037tr (by decide +kernel) c2037tl_closed c2037tr_closed
noncomputable def c2037 : VerifiedNonhalting4 := ⟨c2037M,
  GhostNGram.check_neverHalts c2037M c2037S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2037t_closed)⟩
noncomputable def c2038M : Machine 4 := unpackMachine4 2670919217
noncomputable def c2038tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33f23fcbcf2c034cf20fcb0f133c703100c303003c7cf1
noncomputable def c2038tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333fccf000fc03f03f3fe3ffbcfef0f8cfe0ffbffe
noncomputable def c2038t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c2038tl c2038tr
noncomputable def c2038S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2038t⟩
theorem c2038tl_closed : every (GhostNGram.checkLocal c2038M c2038S 1) c2038tl.values = true := by
  decide +kernel
theorem c2038tr_closed : every (GhostNGram.checkLocal c2038M c2038S 1) c2038tr.values = true := by
  decide +kernel
theorem c2038t_closed : every (GhostNGram.checkLocal c2038M c2038S 1) c2038t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c2038tl c2038tr (by decide +kernel) c2038tl_closed c2038tr_closed
noncomputable def c2038 : VerifiedNonhalting4 := ⟨c2038M,
  GhostNGram.check_neverHalts c2038M c2038S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2038t_closed)⟩
noncomputable def c2039M : Machine 4 := unpackMachine4 2670943217
noncomputable def c2039tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3c83f2f3c700d33cbc3103c703100c303030c4cf1
noncomputable def c2039tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccff33fc03303fc0f0ff8ffe03f8cfef3fbffe
noncomputable def c2039t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c2039tl c2039tr
noncomputable def c2039S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2039t⟩
theorem c2039tl_closed : every (GhostNGram.checkLocal c2039M c2039S 1) c2039tl.values = true := by
  decide +kernel
theorem c2039tr_closed : every (GhostNGram.checkLocal c2039M c2039S 1) c2039tr.values = true := by
  decide +kernel
theorem c2039t_closed : every (GhostNGram.checkLocal c2039M c2039S 1) c2039t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c2039tl c2039tr (by decide +kernel) c2039tl_closed c2039tr_closed
noncomputable def c2039 : VerifiedNonhalting4 := ⟨c2039M,
  GhostNGram.check_neverHalts c2039M c2039S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2039t_closed)⟩
noncomputable def c2040M : Machine 4 := unpackMachine4 2670951217
noncomputable def c2040tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33cb00d30cbc3203c4cf100c3030c0c7cf1
noncomputable def c2040tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf33fc03f03cccf0ff8ffe0fcbc3e33fbffe
noncomputable def c2040t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c2040tl c2040tr
noncomputable def c2040S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2040t⟩
theorem c2040tl_closed : every (GhostNGram.checkLocal c2040M c2040S 1) c2040tl.values = true := by
  decide +kernel
theorem c2040tr_closed : every (GhostNGram.checkLocal c2040M c2040S 1) c2040tr.values = true := by
  decide +kernel
theorem c2040t_closed : every (GhostNGram.checkLocal c2040M c2040S 1) c2040t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c2040tl c2040tr (by decide +kernel) c2040tl_closed c2040tr_closed
noncomputable def c2040 : VerifiedNonhalting4 := ⟨c2040M,
  GhostNGram.check_neverHalts c2040M c2040S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2040t_closed)⟩
noncomputable def c2041M : Machine 4 := unpackMachine4 2670959217
noncomputable def c2041tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcb00d33cbcf203c4cf100c3030c0c7cf1
noncomputable def c2041tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccff00fc0f333fffe33f83fe3ff8c03
noncomputable def c2041t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c2041tl c2041tr
noncomputable def c2041S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2041t⟩
theorem c2041tl_closed : every (GhostNGram.checkLocal c2041M c2041S 1) c2041tl.values = true := by
  decide +kernel
theorem c2041tr_closed : every (GhostNGram.checkLocal c2041M c2041S 1) c2041tr.values = true := by
  decide +kernel
theorem c2041t_closed : every (GhostNGram.checkLocal c2041M c2041S 1) c2041t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c2041tl c2041tr (by decide +kernel) c2041tl_closed c2041tr_closed
noncomputable def c2041 : VerifiedNonhalting4 := ⟨c2041M,
  GhostNGram.check_neverHalts c2041M c2041S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2041t_closed)⟩
noncomputable def c2042M : Machine 4 := unpackMachine4 2670983217
noncomputable def c2042tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcfc8ff2f3cb03d33c83f233c40f1c3c703100c303030c7cf1
noncomputable def c2042tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333fccf303fffef00fc0fcffbcfe0ffb0fef0f80fe33f8ffe
noncomputable def c2042t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c2042tl c2042tr
noncomputable def c2042S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2042t⟩
theorem c2042tl_closed : every (GhostNGram.checkLocal c2042M c2042S 1) c2042tl.values = true := by
  decide +kernel
theorem c2042tr_closed : every (GhostNGram.checkLocal c2042M c2042S 1) c2042tr.values = true := by
  decide +kernel
theorem c2042t_closed : every (GhostNGram.checkLocal c2042M c2042S 1) c2042t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c2042tl c2042tr (by decide +kernel) c2042tl_closed c2042tr_closed
noncomputable def c2042 : VerifiedNonhalting4 := ⟨c2042M,
  GhostNGram.check_neverHalts c2042M c2042S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2042t_closed)⟩
noncomputable def c2043M : Machine 4 := unpackMachine4 2670991217
noncomputable def c2043tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cf20fcbc32c0f4c3233cb0f133c703100c303003c7cf1
noncomputable def c2043tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccff33fc033ffbffef03fcfe0ffbc3e3fcbff233fb3fe
noncomputable def c2043t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c2043tl c2043tr
noncomputable def c2043S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2043t⟩
theorem c2043tl_closed : every (GhostNGram.checkLocal c2043M c2043S 1) c2043tl.values = true := by
  decide +kernel
theorem c2043tr_closed : every (GhostNGram.checkLocal c2043M c2043S 1) c2043tr.values = true := by
  decide +kernel
theorem c2043t_closed : every (GhostNGram.checkLocal c2043M c2043S 1) c2043t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c2043tl c2043tr (by decide +kernel) c2043tl_closed c2043tr_closed
noncomputable def c2043 : VerifiedNonhalting4 := ⟨c2043M,
  GhostNGram.check_neverHalts c2043M c2043S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2043t_closed)⟩
noncomputable def c2044M : Machine 4 := unpackMachine4 2670999217
noncomputable def c2044tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33f23fcbcf2c0f4cf20fcb0f133c703100c303003c7cf1
noncomputable def c2044tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333fccf300fc03f03f3fe3ffbcfef0f8cfe0ffbffe
noncomputable def c2044t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c2044tl c2044tr
noncomputable def c2044S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2044t⟩
theorem c2044tl_closed : every (GhostNGram.checkLocal c2044M c2044S 1) c2044tl.values = true := by
  decide +kernel
theorem c2044tr_closed : every (GhostNGram.checkLocal c2044M c2044S 1) c2044tr.values = true := by
  decide +kernel
theorem c2044t_closed : every (GhostNGram.checkLocal c2044M c2044S 1) c2044t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c2044tl c2044tr (by decide +kernel) c2044tl_closed c2044tr_closed
noncomputable def c2044 : VerifiedNonhalting4 := ⟨c2044M,
  GhostNGram.check_neverHalts c2044M c2044S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2044t_closed)⟩
noncomputable def c2045M : Machine 4 := unpackMachine4 2671023217
noncomputable def c2045tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf2f3c703d33c80f100c3030c0c4cf1
noncomputable def c2045tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccff00fc0f333cffef0f8cfe0ffbffe
noncomputable def c2045t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c2045tl c2045tr
noncomputable def c2045S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2045t⟩
theorem c2045tl_closed : every (GhostNGram.checkLocal c2045M c2045S 1) c2045tl.values = true := by
  decide +kernel
theorem c2045tr_closed : every (GhostNGram.checkLocal c2045M c2045S 1) c2045tr.values = true := by
  decide +kernel
theorem c2045t_closed : every (GhostNGram.checkLocal c2045M c2045S 1) c2045t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c2045tl c2045tr (by decide +kernel) c2045tl_closed c2045tr_closed
noncomputable def c2045 : VerifiedNonhalting4 := ⟨c2045M,
  GhostNGram.check_neverHalts c2045M c2045S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2045t_closed)⟩
noncomputable def c2046M : Machine 4 := unpackMachine4 2671031217
noncomputable def c2046tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf2f3c703d33c80f100c3030c0c4cf1
noncomputable def c2046tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccff00fc0f333cffef0f8cfe0ffbffe
noncomputable def c2046t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c2046tl c2046tr
noncomputable def c2046S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2046t⟩
theorem c2046tl_closed : every (GhostNGram.checkLocal c2046M c2046S 1) c2046tl.values = true := by
  decide +kernel
theorem c2046tr_closed : every (GhostNGram.checkLocal c2046M c2046S 1) c2046tr.values = true := by
  decide +kernel
theorem c2046t_closed : every (GhostNGram.checkLocal c2046M c2046S 1) c2046t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c2046tl c2046tr (by decide +kernel) c2046tl_closed c2046tr_closed
noncomputable def c2046 : VerifiedNonhalting4 := ⟨c2046M,
  GhostNGram.check_neverHalts c2046M c2046S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2046t_closed)⟩
noncomputable def c2047M : Machine 4 := unpackMachine4 2734887217
noncomputable def c2047t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf03fc3e33fbc0333cbcf200c303103c43f2
noncomputable def c2047S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2047t⟩
theorem c2047t_closed : every (GhostNGram.checkLocal c2047M c2047S 1) c2047t.values = true := by
  decide +kernel
noncomputable def c2047 : VerifiedNonhalting4 := ⟨c2047M,
  GhostNGram.check_neverHalts c2047M c2047S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2047t_closed)⟩
noncomputable def c2048M : Machine 4 := unpackMachine4 2798887217
noncomputable def c2048tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf230cbc3233cb0f100c303103c7032
noncomputable def c2048tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03fcfef00fc3ecfc8ff2ffc8cfe
noncomputable def c2048t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c2048tl c2048tr
noncomputable def c2048S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2048t⟩
theorem c2048tl_closed : every (GhostNGram.checkLocal c2048M c2048S 1) c2048tl.values = true := by
  decide +kernel
theorem c2048tr_closed : every (GhostNGram.checkLocal c2048M c2048S 1) c2048tr.values = true := by
  decide +kernel
theorem c2048t_closed : every (GhostNGram.checkLocal c2048M c2048S 1) c2048t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c2048tl c2048tr (by decide +kernel) c2048tl_closed c2048tr_closed
noncomputable def c2048 : VerifiedNonhalting4 := ⟨c2048M,
  GhostNGram.check_neverHalts c2048M c2048S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2048t_closed)⟩
noncomputable def c2049M : Machine 4 := unpackMachine4 2862887217
noncomputable def c2049tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfcbcf20fcb0f100c303103c4cf2
noncomputable def c2049tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03f003f00fcfeffcbc3e33f8003
noncomputable def c2049t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c2049tl c2049tr
noncomputable def c2049S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2049t⟩
theorem c2049tl_closed : every (GhostNGram.checkLocal c2049M c2049S 1) c2049tl.values = true := by
  decide +kernel
theorem c2049tr_closed : every (GhostNGram.checkLocal c2049M c2049S 1) c2049tr.values = true := by
  decide +kernel
theorem c2049t_closed : every (GhostNGram.checkLocal c2049M c2049S 1) c2049t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c2049tl c2049tr (by decide +kernel) c2049tl_closed c2049tr_closed
noncomputable def c2049 : VerifiedNonhalting4 := ⟨c2049M,
  GhostNGram.check_neverHalts c2049M c2049S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2049t_closed)⟩
noncomputable def c2050M : Machine 4 := unpackMachine4 2990887257
noncomputable def c2050t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf00fc0f0fcbc3e33f80f133cbc0c00c0c0cc0c7cf2
noncomputable def c2050S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2050t⟩
theorem c2050t_closed : every (GhostNGram.checkLocal c2050M c2050S 1) c2050t.values = true := by
  decide +kernel
noncomputable def c2050 : VerifiedNonhalting4 := ⟨c2050M,
  GhostNGram.check_neverHalts c2050M c2050S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2050t_closed)⟩
noncomputable def c2051M : Machine 4 := unpackMachine4 2990887277
noncomputable def c2051tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33cb03230cbc32c0c40f100c0c0cf0330f1
noncomputable def c2051tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0f33fbcfef00fff20fcb3f23fcbc3e
noncomputable def c2051t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c2051tl c2051tr
noncomputable def c2051S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2051t⟩
theorem c2051tl_closed : every (GhostNGram.checkLocal c2051M c2051S 1) c2051tl.values = true := by
  decide +kernel
theorem c2051tr_closed : every (GhostNGram.checkLocal c2051M c2051S 1) c2051tr.values = true := by
  decide +kernel
theorem c2051t_closed : every (GhostNGram.checkLocal c2051M c2051S 1) c2051t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c2051tl c2051tr (by decide +kernel) c2051tl_closed c2051tr_closed
noncomputable def c2051 : VerifiedNonhalting4 := ⟨c2051M,
  GhostNGram.check_neverHalts c2051M c2051S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2051t_closed)⟩
noncomputable def c2052M : Machine 4 := unpackMachine4 2990887337
noncomputable def c2052t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c03f03fc3ef3c83f233fb03103c4c0c00c000cf030cf2
noncomputable def c2052S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2052t⟩
theorem c2052t_closed : every (GhostNGram.checkLocal c2052M c2052S 1) c2052t.values = true := by
  decide +kernel
noncomputable def c2052 : VerifiedNonhalting4 := ⟨c2052M,
  GhostNGram.check_neverHalts c2052M c2052S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2052t_closed)⟩
noncomputable def c2053M : Machine 4 := unpackMachine4 2990887377
noncomputable def c2053tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3203c403230cbc0c00c000c3033031
noncomputable def c2053tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0f33f8c03f00cc3ef3c83f200fbc3e
noncomputable def c2053t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c2053tl c2053tr
noncomputable def c2053S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2053t⟩
theorem c2053tl_closed : every (GhostNGram.checkLocal c2053M c2053S 1) c2053tl.values = true := by
  decide +kernel
theorem c2053tr_closed : every (GhostNGram.checkLocal c2053M c2053S 1) c2053tr.values = true := by
  decide +kernel
theorem c2053t_closed : every (GhostNGram.checkLocal c2053M c2053S 1) c2053t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c2053tl c2053tr (by decide +kernel) c2053tl_closed c2053tr_closed
noncomputable def c2053 : VerifiedNonhalting4 := ⟨c2053M,
  GhostNGram.check_neverHalts c2053M c2053S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2053t_closed)⟩
noncomputable def c2054M : Machine 4 := unpackMachine4 2990887397
noncomputable def c2054tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c80f103c803100c0c0cf033031
noncomputable def c2054tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03c00f303ccfe0fc8c3ef0fbc03
noncomputable def c2054t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c2054tl c2054tr
noncomputable def c2054S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2054t⟩
theorem c2054tl_closed : every (GhostNGram.checkLocal c2054M c2054S 1) c2054tl.values = true := by
  decide +kernel
theorem c2054tr_closed : every (GhostNGram.checkLocal c2054M c2054S 1) c2054tr.values = true := by
  decide +kernel
theorem c2054t_closed : every (GhostNGram.checkLocal c2054M c2054S 1) c2054t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c2054tl c2054tr (by decide +kernel) c2054tl_closed c2054tr_closed
noncomputable def c2054 : VerifiedNonhalting4 := ⟨c2054M,
  GhostNGram.check_neverHalts c2054M c2054S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2054t_closed)⟩
noncomputable def c2055M : Machine 4 := unpackMachine4 2990887457
noncomputable def c2055t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf00fc0f33f83f2f0fbcfe33cbc3103c7c3c00c0c3cc0c7cf2
noncomputable def c2055S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2055t⟩
theorem c2055t_closed : every (GhostNGram.checkLocal c2055M c2055S 1) c2055t.values = true := by
  decide +kernel
noncomputable def c2055 : VerifiedNonhalting4 := ⟨c2055M,
  GhostNGram.check_neverHalts c2055M c2055S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2055t_closed)⟩
noncomputable def c2056M : Machine 4 := unpackMachine4 2990887477
noncomputable def c2056t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c03f03fc3ef3c83f233f80f1f0cbc3c00c0c3cc0c4cf2
noncomputable def c2056S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2056t⟩
theorem c2056t_closed : every (GhostNGram.checkLocal c2056M c2056S 1) c2056t.values = true := by
  decide +kernel
noncomputable def c2056 : VerifiedNonhalting4 := ⟨c2056M,
  GhostNGram.check_neverHalts c2056M c2056S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2056t_closed)⟩
noncomputable def c2057M : Machine 4 := unpackMachine4 2990887497
noncomputable def c2057t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf00fc0f0fcbc3e33f80f133cbc3c00c0c3cc0c7cf2
noncomputable def c2057S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2057t⟩
theorem c2057t_closed : every (GhostNGram.checkLocal c2057M c2057S 1) c2057t.values = true := by
  decide +kernel
noncomputable def c2057 : VerifiedNonhalting4 := ⟨c2057M,
  GhostNGram.check_neverHalts c2057M c2057S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2057t_closed)⟩
noncomputable def c2058M : Machine 4 := unpackMachine4 2990887577
noncomputable def c2058t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c0ff00cc0f33fbc3e03fbcfef3c80f133cbc3c00c0c3cc0c43f2
noncomputable def c2058S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2058t⟩
theorem c2058t_closed : every (GhostNGram.checkLocal c2058M c2058S 1) c2058t.values = true := by
  decide +kernel
noncomputable def c2058 : VerifiedNonhalting4 := ⟨c2058M,
  GhostNGram.check_neverHalts c2058M c2058S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2058t_closed)⟩
noncomputable def c2059M : Machine 4 := unpackMachine4 3054895217
noncomputable def c2059tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cf20fcbc0dc034c0d33cb0f133c703100c303003c7cf1
noncomputable def c2059tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccff33fc033ffbffef03fcfe0ffbc3e3fcbff233fb3fe
noncomputable def c2059t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c2059tl c2059tr
noncomputable def c2059S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2059t⟩
theorem c2059tl_closed : every (GhostNGram.checkLocal c2059M c2059S 1) c2059tl.values = true := by
  decide +kernel
theorem c2059tr_closed : every (GhostNGram.checkLocal c2059M c2059S 1) c2059tr.values = true := by
  decide +kernel
theorem c2059t_closed : every (GhostNGram.checkLocal c2059M c2059S 1) c2059t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c2059tl c2059tr (by decide +kernel) c2059tl_closed c2059tr_closed
noncomputable def c2059 : VerifiedNonhalting4 := ⟨c2059M,
  GhostNGram.check_neverHalts c2059M c2059S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2059t_closed)⟩
noncomputable def c2060M : Machine 4 := unpackMachine4 3118887217
noncomputable def c2060t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c03f03cc3ef0f8cfe33cbcf200c303103c43f2
noncomputable def c2060S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2060t⟩
theorem c2060t_closed : every (GhostNGram.checkLocal c2060M c2060S 1) c2060t.values = true := by
  decide +kernel
noncomputable def c2060 : VerifiedNonhalting4 := ⟨c2060M,
  GhostNGram.check_neverHalts c2060M c2060S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2060t_closed)⟩
noncomputable def c2061M : Machine 4 := unpackMachine4 3182887217
noncomputable def c2061t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0ff03fc3e33fbc0333cbcf200c303103c43f2
noncomputable def c2061S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2061t⟩
theorem c2061t_closed : every (GhostNGram.checkLocal c2061M c2061S 1) c2061t.values = true := by
  decide +kernel
noncomputable def c2061 : VerifiedNonhalting4 := ⟨c2061M,
  GhostNGram.check_neverHalts c2061M c2061S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2061t_closed)⟩
noncomputable def c2062M : Machine 4 := unpackMachine4 3310903217
noncomputable def c2062tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf2c3cb00d3337ccdc0c40f100c3c3000c70f1
noncomputable def c2062tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c33f03fc3e33fbcfe3fcbff2f3c83f2cfc8c3e
noncomputable def c2062t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c2062tl c2062tr
noncomputable def c2062S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2062t⟩
theorem c2062tl_closed : every (GhostNGram.checkLocal c2062M c2062S 1) c2062tl.values = true := by
  decide +kernel
theorem c2062tr_closed : every (GhostNGram.checkLocal c2062M c2062S 1) c2062tr.values = true := by
  decide +kernel
theorem c2062t_closed : every (GhostNGram.checkLocal c2062M c2062S 1) c2062t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c2062tl c2062tr (by decide +kernel) c2062tl_closed c2062tr_closed
noncomputable def c2062 : VerifiedNonhalting4 := ⟨c2062M,
  GhostNGram.check_neverHalts c2062M c2062S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2062t_closed)⟩
noncomputable def c2063M : Machine 4 := unpackMachine4 3310911217
noncomputable def c2063tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcbccd33cbcf203c70f100c3c30c0c4ccd
noncomputable def c2063tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0ff3f8c33f0cfc3e3fcbff2c0f8cfe
noncomputable def c2063t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c2063tl c2063tr
noncomputable def c2063S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2063t⟩
theorem c2063tl_closed : every (GhostNGram.checkLocal c2063M c2063S 1) c2063tl.values = true := by
  decide +kernel
theorem c2063tr_closed : every (GhostNGram.checkLocal c2063M c2063S 1) c2063tr.values = true := by
  decide +kernel
theorem c2063t_closed : every (GhostNGram.checkLocal c2063M c2063S 1) c2063t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c2063tl c2063tr (by decide +kernel) c2063tl_closed c2063tr_closed
noncomputable def c2063 : VerifiedNonhalting4 := ⟨c2063M,
  GhostNGram.check_neverHalts c2063M c2063S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2063t_closed)⟩
noncomputable def c2064M : Machine 4 := unpackMachine4 3310919217
noncomputable def c2064tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30f233c8ccdf3340f2c0c40f100c3c3000c70f1
noncomputable def c2064tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x300ff03ccfef3fbc33ffc8c3e0fcb3f23fcbc3e
noncomputable def c2064t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c2064tl c2064tr
noncomputable def c2064S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2064t⟩
theorem c2064tl_closed : every (GhostNGram.checkLocal c2064M c2064S 1) c2064tl.values = true := by
  decide +kernel
theorem c2064tr_closed : every (GhostNGram.checkLocal c2064M c2064S 1) c2064tr.values = true := by
  decide +kernel
theorem c2064t_closed : every (GhostNGram.checkLocal c2064M c2064S 1) c2064t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c2064tl c2064tr (by decide +kernel) c2064tl_closed c2064tr_closed
noncomputable def c2064 : VerifiedNonhalting4 := ⟨c2064M,
  GhostNGram.check_neverHalts c2064M c2064S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2064t_closed)⟩
noncomputable def c2065M : Machine 4 := unpackMachine4 3310943217
noncomputable def c2065tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x3b540000a04ed8c9f67d03b6367d9f40ed8da927d0000000006032d480001803b632a49f40ed880767d0
noncomputable def c2065tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xf27da8d4003da92a353b7201da8d40003ed491d00012a48a040005a9228100014952475b968003b25
noncomputable def c2065tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 12929) c2065tll c2065tlr
noncomputable def c2065tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x1dafb5232c076d2548cb01da3b5232db968000483000f6a49a580768005caa01da000143c003800369600014914e08edc800069601da3b52594076d24fb4501da3b3ed14076becfb4500000194e08003ca92696
noncomputable def c2065t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1033857589) c2065tl c2065tr
noncomputable def c2065S : GhostNGram.Certificate 4 := ⟨(unpackWindows 13 3 5 0x59f693ec01d9f6a0ed4a4a96a4a5493ecf1d9f493c0018000), (unpackWindows 5 3 5 0x1db96e5a03b40038000), c2065t⟩
theorem c2065tll_closed : every (GhostNGram.checkLocal c2065M c2065S 2) c2065tll.values = true := by
  decide +kernel
theorem c2065tlr_closed : every (GhostNGram.checkLocal c2065M c2065S 2) c2065tlr.values = true := by
  decide +kernel
theorem c2065tl_closed : every (GhostNGram.checkLocal c2065M c2065S 2) c2065tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 12929) c2065tll c2065tlr (by decide +kernel) c2065tll_closed c2065tlr_closed
theorem c2065tr_closed : every (GhostNGram.checkLocal c2065M c2065S 2) c2065tr.values = true := by
  decide +kernel
theorem c2065t_closed : every (GhostNGram.checkLocal c2065M c2065S 2) c2065t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1033857589) c2065tl c2065tr (by decide +kernel) c2065tl_closed c2065tr_closed
noncomputable def c2065 : VerifiedNonhalting4 := ⟨c2065M,
  GhostNGram.check_neverHalts c2065M c2065S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2065t_closed)⟩
noncomputable def c2066M : Machine 4 := unpackMachine4 3310959217
noncomputable def c2066tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcbccd33cbcf203c70f100c3c30c0c4ccd
noncomputable def c2066tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f0ff03c30f3c3fcfeffcbc3e33fbc33
noncomputable def c2066t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c2066tl c2066tr
noncomputable def c2066S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2066t⟩
theorem c2066tl_closed : every (GhostNGram.checkLocal c2066M c2066S 1) c2066tl.values = true := by
  decide +kernel
theorem c2066tr_closed : every (GhostNGram.checkLocal c2066M c2066S 1) c2066tr.values = true := by
  decide +kernel
theorem c2066t_closed : every (GhostNGram.checkLocal c2066M c2066S 1) c2066t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c2066tl c2066tr (by decide +kernel) c2066tl_closed c2066tr_closed
noncomputable def c2066 : VerifiedNonhalting4 := ⟨c2066M,
  GhostNGram.check_neverHalts c2066M c2066S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2066t_closed)⟩
noncomputable def c2067M : Machine 4 := unpackMachine4 3310983217
noncomputable def c2067t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf03fcfef0cfc3ef3c83f233fbcfdf0f4cfdf0c4030f0c303103c4cf2
noncomputable def c2067S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2067t⟩
theorem c2067t_closed : every (GhostNGram.checkLocal c2067M c2067S 1) c2067t.values = true := by
  decide +kernel
noncomputable def c2067 : VerifiedNonhalting4 := ⟨c2067M,
  GhostNGram.check_neverHalts c2067M c2067S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2067t_closed)⟩
noncomputable def c2068M : Machine 4 := unpackMachine4 3310991217
noncomputable def c2068t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c33f03fc3ef3c83f233f8cfdf3f703100c3c3003c4cf2
noncomputable def c2068S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2068t⟩
theorem c2068t_closed : every (GhostNGram.checkLocal c2068M c2068S 1) c2068t.values = true := by
  decide +kernel
noncomputable def c2068 : VerifiedNonhalting4 := ⟨c2068M,
  GhostNGram.check_neverHalts c2068M c2068S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2068t_closed)⟩
noncomputable def c2069M : Machine 4 := unpackMachine4 3310999217
noncomputable def c2069t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c33f03fc3ef3c83f233f8cfdf3f703100c3c3003c4cf2
noncomputable def c2069S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2069t⟩
theorem c2069t_closed : every (GhostNGram.checkLocal c2069M c2069S 1) c2069t.values = true := by
  decide +kernel
noncomputable def c2069 : VerifiedNonhalting4 := ⟨c2069M,
  GhostNGram.check_neverHalts c2069M c2069S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2069t_closed)⟩
noncomputable def c2070M : Machine 4 := unpackMachine4 3311023217
noncomputable def c2070tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33fdf3f43fdc3f7ff1c0f4cfd0fc4cf1f3c703100c3c3003c4ff1
noncomputable def c2070tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fcff33cfcff03fffef0ccccf0ffbc3e33fbcf2fff4cf20fc8ffe
noncomputable def c2070t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c2070tl c2070tr
noncomputable def c2070S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2070t⟩
theorem c2070tl_closed : every (GhostNGram.checkLocal c2070M c2070S 1) c2070tl.values = true := by
  decide +kernel
theorem c2070tr_closed : every (GhostNGram.checkLocal c2070M c2070S 1) c2070tr.values = true := by
  decide +kernel
theorem c2070t_closed : every (GhostNGram.checkLocal c2070M c2070S 1) c2070t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c2070tl c2070tr (by decide +kernel) c2070tl_closed c2070tr_closed
noncomputable def c2070 : VerifiedNonhalting4 := ⟨c2070M,
  GhostNGram.check_neverHalts c2070M c2070S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2070t_closed)⟩
noncomputable def c2071M : Machine 4 := unpackMachine4 3311031217
noncomputable def c2071tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf233f7cfd33c80f100c3c30c0c703d
noncomputable def c2071tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccff0cfc0f333cffef0f8cfe0ffbffe
noncomputable def c2071t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c2071tl c2071tr
noncomputable def c2071S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2071t⟩
theorem c2071tl_closed : every (GhostNGram.checkLocal c2071M c2071S 1) c2071tl.values = true := by
  decide +kernel
theorem c2071tr_closed : every (GhostNGram.checkLocal c2071M c2071S 1) c2071tr.values = true := by
  decide +kernel
theorem c2071t_closed : every (GhostNGram.checkLocal c2071M c2071S 1) c2071t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c2071tl c2071tr (by decide +kernel) c2071tl_closed c2071tr_closed
noncomputable def c2071 : VerifiedNonhalting4 := ⟨c2071M,
  GhostNGram.check_neverHalts c2071M c2071S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2071t_closed)⟩
noncomputable def c2072M : Machine 4 := unpackMachine4 3374887217
noncomputable def c2072t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0cfc0ff0f8cfef3f8cf2f3cbc3100c303103c43f2
noncomputable def c2072S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2072t⟩
theorem c2072t_closed : every (GhostNGram.checkLocal c2072M c2072S 1) c2072t.values = true := by
  decide +kernel
noncomputable def c2072 : VerifiedNonhalting4 := ⟨c2072M,
  GhostNGram.check_neverHalts c2072M c2072S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2072t_closed)⟩
noncomputable def c2073M : Machine 4 := unpackMachine4 3438887217
noncomputable def c2073t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c33f03c3f2f0f8cfef0c8cf200c303103c7cf2
noncomputable def c2073S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2073t⟩
theorem c2073t_closed : every (GhostNGram.checkLocal c2073M c2073S 1) c2073t.values = true := by
  decide +kernel
noncomputable def c2073 : VerifiedNonhalting4 := ⟨c2073M,
  GhostNGram.check_neverHalts c2073M c2073S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2073t_closed)⟩
noncomputable def c2074M : Machine 4 := unpackMachine4 3502887217
noncomputable def c2074t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf03fc3e33fbc3333cbcf200c303103c43f2
noncomputable def c2074S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2074t⟩
theorem c2074t_closed : every (GhostNGram.checkLocal c2074M c2074S 1) c2074t.values = true := by
  decide +kernel
noncomputable def c2074 : VerifiedNonhalting4 := ⟨c2074M,
  GhostNGram.check_neverHalts c2074M c2074S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2074t_closed)⟩
noncomputable def c2075M : Machine 4 := unpackMachine4 3630887237
noncomputable def c2075tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf203c70f133cbccc00c300c3333031
noncomputable def c2075tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03fcfef0cfc3ecfc8ff2ffc8cfe
noncomputable def c2075t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c2075tl c2075tr
noncomputable def c2075S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2075t⟩
theorem c2075tl_closed : every (GhostNGram.checkLocal c2075M c2075S 1) c2075tl.values = true := by
  decide +kernel
theorem c2075tr_closed : every (GhostNGram.checkLocal c2075M c2075S 1) c2075tr.values = true := by
  decide +kernel
theorem c2075t_closed : every (GhostNGram.checkLocal c2075M c2075S 1) c2075t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c2075tl c2075tr (by decide +kernel) c2075tl_closed c2075tr_closed
noncomputable def c2075 : VerifiedNonhalting4 := ⟨c2075M,
  GhostNGram.check_neverHalts c2075M c2075S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2075t_closed)⟩
noncomputable def c2076M : Machine 4 := unpackMachine4 3630887277
noncomputable def c2076tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cf20fc80f1c3c4cf23333ccc00c00ccc333031
noncomputable def c2076tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf03fcfe30cfc33c0fbc3e3fcbff200f8cfe
noncomputable def c2076t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c2076tl c2076tr
noncomputable def c2076S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2076t⟩
theorem c2076tl_closed : every (GhostNGram.checkLocal c2076M c2076S 1) c2076tl.values = true := by
  decide +kernel
theorem c2076tr_closed : every (GhostNGram.checkLocal c2076M c2076S 1) c2076tr.values = true := by
  decide +kernel
theorem c2076t_closed : every (GhostNGram.checkLocal c2076M c2076S 1) c2076t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c2076tl c2076tr (by decide +kernel) c2076tl_closed c2076tr_closed
noncomputable def c2076 : VerifiedNonhalting4 := ⟨c2076M,
  GhostNGram.check_neverHalts c2076M c2076S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2076t_closed)⟩
noncomputable def c2077M : Machine 4 := unpackMachine4 3630887297
noncomputable def c2077tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf2f3cb0f103cb0f200c703100c0cccf3300f1
noncomputable def c2077tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf03fcfef0cf00f30fbc3ecfc8ff2ffc8cfe
noncomputable def c2077t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c2077tl c2077tr
noncomputable def c2077S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2077t⟩
theorem c2077tl_closed : every (GhostNGram.checkLocal c2077M c2077S 1) c2077tl.values = true := by
  decide +kernel
theorem c2077tr_closed : every (GhostNGram.checkLocal c2077M c2077S 1) c2077tr.values = true := by
  decide +kernel
theorem c2077t_closed : every (GhostNGram.checkLocal c2077M c2077S 1) c2077t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c2077tl c2077tr (by decide +kernel) c2077tl_closed c2077tr_closed
noncomputable def c2077 : VerifiedNonhalting4 := ⟨c2077M,
  GhostNGram.check_neverHalts c2077M c2077S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2077t_closed)⟩
noncomputable def c2078M : Machine 4 := unpackMachine4 3630887337
noncomputable def c2078tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xefa4a910078813495c3c6f27be910f1bd24fa44000e9a4a910f1b812fa443c6e97be910000525491c000000006000004a921803c6e0026910f1bbdefa44
noncomputable def c2078tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x194e0800048653823c54f7d1b24f1549f46c93c554951b2400052432813c5404d1b24f15000028101e2f7d2570078c9f495c0000000ca04f1525f46c9
noncomputable def c2078tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 32386271580) c2078tll c2078tlr
noncomputable def c2078trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x3c6f49522da37880004833c6e97d22d8f1bbdf48b63c6f27d22d8078be8dbaa01e32a36ea80788005baa000e000e258003d24389601e29a36ea8f1b81348b6
noncomputable def c2078trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x8de2fa49f4e378ca927d38de327bdf4e378d24f7d38de29a49f4e378812f7d38de297bdf4c078ca9250f01e29a4943c078be9250f8de20025f4e378bdef7d3
noncomputable def c2078tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 32346473743) c2078trl c2078trr
noncomputable def c2078t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1038174128278) c2078tl c2078tr
noncomputable def c2078S : GhostNGram.Certificate 4 := ⟨(unpackWindows 17 3 5 0x525493e8f7d12fa01349524fa49349524f93def7bd2f7812f0013490c0018000), (unpackWindows 4 3 5 0x3c6e03c40038000), c2078t⟩
theorem c2078tll_closed : every (GhostNGram.checkLocal c2078M c2078S 2) c2078tll.values = true := by
  decide +kernel
theorem c2078tlr_closed : every (GhostNGram.checkLocal c2078M c2078S 2) c2078tlr.values = true := by
  decide +kernel
theorem c2078tl_closed : every (GhostNGram.checkLocal c2078M c2078S 2) c2078tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 32386271580) c2078tll c2078tlr (by decide +kernel) c2078tll_closed c2078tlr_closed
theorem c2078trl_closed : every (GhostNGram.checkLocal c2078M c2078S 2) c2078trl.values = true := by
  decide +kernel
theorem c2078trr_closed : every (GhostNGram.checkLocal c2078M c2078S 2) c2078trr.values = true := by
  decide +kernel
theorem c2078tr_closed : every (GhostNGram.checkLocal c2078M c2078S 2) c2078tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 32346473743) c2078trl c2078trr (by decide +kernel) c2078trl_closed c2078trr_closed
theorem c2078t_closed : every (GhostNGram.checkLocal c2078M c2078S 2) c2078t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1038174128278) c2078tl c2078tr (by decide +kernel) c2078tl_closed c2078tr_closed
noncomputable def c2078 : VerifiedNonhalting4 := ⟨c2078M,
  GhostNGram.check_neverHalts c2078M c2078S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2078t_closed)⟩
noncomputable def c2079M : Machine 4 := unpackMachine4 3630887397
noncomputable def c2079tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f2c3c4cf2f3cb03100c0cccf3300f1
noncomputable def c2079tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f0ff03c30f3c3fcfeffcbc3e33fbc33
noncomputable def c2079t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c2079tl c2079tr
noncomputable def c2079S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2079t⟩
theorem c2079tl_closed : every (GhostNGram.checkLocal c2079M c2079S 1) c2079tl.values = true := by
  decide +kernel
theorem c2079tr_closed : every (GhostNGram.checkLocal c2079M c2079S 1) c2079tr.values = true := by
  decide +kernel
theorem c2079t_closed : every (GhostNGram.checkLocal c2079M c2079S 1) c2079t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c2079tl c2079tr (by decide +kernel) c2079tl_closed c2079tr_closed
noncomputable def c2079 : VerifiedNonhalting4 := ⟨c2079M,
  GhostNGram.check_neverHalts c2079M c2079S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2079t_closed)⟩
noncomputable def c2080M : Machine 4 := unpackMachine4 3630887477
noncomputable def c2080t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0cfc0f0fcbc3e33f80f133cbcfc00c0cfcc0c7cf2
noncomputable def c2080S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2080t⟩
theorem c2080t_closed : every (GhostNGram.checkLocal c2080M c2080S 1) c2080t.values = true := by
  decide +kernel
noncomputable def c2080 : VerifiedNonhalting4 := ⟨c2080M,
  GhostNGram.check_neverHalts c2080M c2080S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2080t_closed)⟩
noncomputable def c2081M : Machine 4 := unpackMachine4 3630887497
noncomputable def c2081t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0cfc0f0fcbc3e33f80f133cbcfc00c0cfcc0c7cf2
noncomputable def c2081S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2081t⟩
theorem c2081t_closed : every (GhostNGram.checkLocal c2081M c2081S 1) c2081t.values = true := by
  decide +kernel
noncomputable def c2081 : VerifiedNonhalting4 := ⟨c2081M,
  GhostNGram.check_neverHalts c2081M c2081S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2081t_closed)⟩
noncomputable def c2082M : Machine 4 := unpackMachine4 3758887217
noncomputable def c2082t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c33f03fc3e33fbcfe33cbcf200c303103c43f2
noncomputable def c2082S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2082t⟩
theorem c2082t_closed : every (GhostNGram.checkLocal c2082M c2082S 1) c2082t.values = true := by
  decide +kernel
noncomputable def c2082 : VerifiedNonhalting4 := ⟨c2082M,
  GhostNGram.check_neverHalts c2082M c2082S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2082t_closed)⟩
noncomputable def c2083M : Machine 4 := unpackMachine4 3822895217
noncomputable def c2083tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f233cbcf20fcb0f100c303103c700d
noncomputable def c2083tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33fc0f333fcfeffcbc3e33fbc33
noncomputable def c2083t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c2083tl c2083tr
noncomputable def c2083S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2083t⟩
theorem c2083tl_closed : every (GhostNGram.checkLocal c2083M c2083S 1) c2083tl.values = true := by
  decide +kernel
theorem c2083tr_closed : every (GhostNGram.checkLocal c2083M c2083S 1) c2083tr.values = true := by
  decide +kernel
theorem c2083t_closed : every (GhostNGram.checkLocal c2083M c2083S 1) c2083t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c2083tl c2083tr (by decide +kernel) c2083tl_closed c2083tr_closed
noncomputable def c2083 : VerifiedNonhalting4 := ⟨c2083M,
  GhostNGram.check_neverHalts c2083M c2083S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2083t_closed)⟩
noncomputable def c2084M : Machine 4 := unpackMachine4 3886887217
noncomputable def c2084t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cfef03fff2cfc8ff233f8c32f0cb0f100c00f1c0c83f2
noncomputable def c2084S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2084t⟩
theorem c2084t_closed : every (GhostNGram.checkLocal c2084M c2084S 1) c2084t.values = true := by
  decide +kernel
noncomputable def c2084 : VerifiedNonhalting4 := ⟨c2084M,
  GhostNGram.check_neverHalts c2084M c2084S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2084t_closed)⟩
noncomputable def c2085M : Machine 4 := unpackMachine4 5230887217
noncomputable def c2085t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3003f03fff233fbcfe0fcb3f200c00f1c3c4ff2
noncomputable def c2085S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2085t⟩
theorem c2085t_closed : every (GhostNGram.checkLocal c2085M c2085S 1) c2085t.values = true := by
  decide +kernel
noncomputable def c2085 : VerifiedNonhalting4 := ⟨c2085M,
  GhostNGram.check_neverHalts c2085M c2085S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2085t_closed)⟩
noncomputable def c2086M : Machine 4 := unpackMachine4 5294887217
noncomputable def c2086tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcb0f233cbcf203c70f100c0031c0c40f2
noncomputable def c2086tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0ff3fb003f00fc3e3fcbff230f8cfe
noncomputable def c2086t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c2086tl c2086tr
noncomputable def c2086S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2086t⟩
theorem c2086tl_closed : every (GhostNGram.checkLocal c2086M c2086S 1) c2086tl.values = true := by
  decide +kernel
theorem c2086tr_closed : every (GhostNGram.checkLocal c2086M c2086S 1) c2086tr.values = true := by
  decide +kernel
theorem c2086t_closed : every (GhostNGram.checkLocal c2086M c2086S 1) c2086t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c2086tl c2086tr (by decide +kernel) c2086tl_closed c2086tr_closed
noncomputable def c2086 : VerifiedNonhalting4 := ⟨c2086M,
  GhostNGram.check_neverHalts c2086M c2086S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2086t_closed)⟩
noncomputable def c2087M : Machine 4 := unpackMachine4 5550919217
noncomputable def c2087tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfcb3f233340cdc337ccd33c40f1c3c4c3000c3030f0c3cf1
noncomputable def c2087tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333fccfc03f003003fc0ffffb3fe3ffbcfeffc8cfe0ff8003
noncomputable def c2087t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c2087tl c2087tr
noncomputable def c2087S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2087t⟩
theorem c2087tl_closed : every (GhostNGram.checkLocal c2087M c2087S 1) c2087tl.values = true := by
  decide +kernel
theorem c2087tr_closed : every (GhostNGram.checkLocal c2087M c2087S 1) c2087tr.values = true := by
  decide +kernel
theorem c2087t_closed : every (GhostNGram.checkLocal c2087M c2087S 1) c2087t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c2087tl c2087tr (by decide +kernel) c2087tl_closed c2087tr_closed
noncomputable def c2087 : VerifiedNonhalting4 := ⟨c2087M,
  GhostNGram.check_neverHalts c2087M c2087S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2087t_closed)⟩
noncomputable def c2088M : Machine 4 := unpackMachine4 5550959217
noncomputable def c2088tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3340f10334ccd0cc0f3000c0c30f0c3f30
noncomputable def c2088tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc3fc0f0c3cf0fcc0c0c333fb0030c0f0c3
noncomputable def c2088t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c2088tl c2088tr
noncomputable def c2088S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c2088t⟩
theorem c2088tl_closed : every (GhostNGram.checkLocal c2088M c2088S 1) c2088tl.values = true := by
  decide +kernel
theorem c2088tr_closed : every (GhostNGram.checkLocal c2088M c2088S 1) c2088tr.values = true := by
  decide +kernel
theorem c2088t_closed : every (GhostNGram.checkLocal c2088M c2088S 1) c2088t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c2088tl c2088tr (by decide +kernel) c2088tl_closed c2088tr_closed
noncomputable def c2088 : VerifiedNonhalting4 := ⟨c2088M,
  GhostNGram.check_neverHalts c2088M c2088S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2088t_closed)⟩
noncomputable def c2089M : Machine 4 := unpackMachine4 5550983217
noncomputable def c2089t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c0ff3fb0030fc8cfdf3f4cfef0f40f130f7c3000c0c30f0c40fd
noncomputable def c2089S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2089t⟩
theorem c2089t_closed : every (GhostNGram.checkLocal c2089M c2089S 1) c2089t.values = true := by
  decide +kernel
noncomputable def c2089 : VerifiedNonhalting4 := ⟨c2089M,
  GhostNGram.check_neverHalts c2089M c2089S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2089t_closed)⟩
noncomputable def c2090M : Machine 4 := unpackMachine4 5550999217
noncomputable def c2090t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x303fc0f0fc8cfec00c0fd33f7c3000c0c3003c7cfd
noncomputable def c2090S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2090t⟩
theorem c2090t_closed : every (GhostNGram.checkLocal c2090M c2090S 1) c2090t.values = true := by
  decide +kernel
noncomputable def c2090 : VerifiedNonhalting4 := ⟨c2090M,
  GhostNGram.check_neverHalts c2090M c2090S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2090t_closed)⟩
noncomputable def c2091M : Machine 4 := unpackMachine4 5551023217
noncomputable def c2091tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfc4cf1f3c43f1f0c00f100c303030c30f1
noncomputable def c2091tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcb3fd3ff7ffd33f7cfdffc40fdc3f43fd
noncomputable def c2091tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c2091tll c2091tlr
noncomputable def c2091trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc00cffefff8003f3f83fe3fcbff233fb3fe
noncomputable def c2091trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3c3cfcf3cfcfc33cccfc03fc0f033fccf
noncomputable def c2091tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15) c2091trl c2091trr
noncomputable def c2091t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c2091tl c2091tr
noncomputable def c2091S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2091t⟩
theorem c2091tll_closed : every (GhostNGram.checkLocal c2091M c2091S 1) c2091tll.values = true := by
  decide +kernel
theorem c2091tlr_closed : every (GhostNGram.checkLocal c2091M c2091S 1) c2091tlr.values = true := by
  decide +kernel
theorem c2091tl_closed : every (GhostNGram.checkLocal c2091M c2091S 1) c2091tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c2091tll c2091tlr (by decide +kernel) c2091tll_closed c2091tlr_closed
theorem c2091trl_closed : every (GhostNGram.checkLocal c2091M c2091S 1) c2091trl.values = true := by
  decide +kernel
theorem c2091trr_closed : every (GhostNGram.checkLocal c2091M c2091S 1) c2091trr.values = true := by
  decide +kernel
theorem c2091tr_closed : every (GhostNGram.checkLocal c2091M c2091S 1) c2091tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15) c2091trl c2091trr (by decide +kernel) c2091trl_closed c2091trr_closed
theorem c2091t_closed : every (GhostNGram.checkLocal c2091M c2091S 1) c2091t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c2091tl c2091tr (by decide +kernel) c2091tl_closed c2091tr_closed
noncomputable def c2091 : VerifiedNonhalting4 := ⟨c2091M,
  GhostNGram.check_neverHalts c2091M c2091S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2091t_closed)⟩
noncomputable def c2092M : Machine 4 := unpackMachine4 5551031217
noncomputable def c2092tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfcb3f233f40fdc3f7cfd33c40f1c3c4c3000c3030f0c3cf1
noncomputable def c2092tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccff33f00f000f003f03f3fe3ffbcfeffc8cfe0ffbffe
noncomputable def c2092t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c2092tl c2092tr
noncomputable def c2092S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2092t⟩
theorem c2092tl_closed : every (GhostNGram.checkLocal c2092M c2092S 1) c2092tl.values = true := by
  decide +kernel
theorem c2092tr_closed : every (GhostNGram.checkLocal c2092M c2092S 1) c2092tr.values = true := by
  decide +kernel
theorem c2092t_closed : every (GhostNGram.checkLocal c2092M c2092S 1) c2092t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c2092tl c2092tr (by decide +kernel) c2092tl_closed c2092tr_closed
noncomputable def c2092 : VerifiedNonhalting4 := ⟨c2092M,
  GhostNGram.check_neverHalts c2092M c2092S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2092t_closed)⟩
noncomputable def c2093M : Machine 4 := unpackMachine4 5551039217
noncomputable def c2093t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x33c03cff000c000f3c03c03f20c3f800f1000c0f0300c3f40003
noncomputable def c2093S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0xf0c0), c2093t⟩
theorem c2093t_closed : every (GhostNGram.checkLocal c2093M c2093S 2) c2093t.values = true := by
  decide +kernel
noncomputable def c2093 : VerifiedNonhalting4 := ⟨c2093M,
  GhostNGram.check_neverHalts c2093M c2093S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2093t_closed)⟩
noncomputable def c2094M : Machine 4 := unpackMachine4 5614887217
noncomputable def c2094t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0ff03ccfef3fb00303c43f200c0c31f0c40fe
noncomputable def c2094S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2094t⟩
theorem c2094t_closed : every (GhostNGram.checkLocal c2094M c2094S 1) c2094t.values = true := by
  decide +kernel
noncomputable def c2094 : VerifiedNonhalting4 := ⟨c2094M,
  GhostNGram.check_neverHalts c2094M c2094S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2094t_closed)⟩
noncomputable def c2095M : Machine 4 := unpackMachine4 5870903217
noncomputable def c2095tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3337ccdc0340cdc3340f1c3c7c3000c0c3000c400d
noncomputable def c2095tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c33f03ccfef3fb0333fcbff2c3c83f2cfc8c3e
noncomputable def c2095t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c2095tl c2095tr
noncomputable def c2095S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2095t⟩
theorem c2095tl_closed : every (GhostNGram.checkLocal c2095M c2095S 1) c2095tl.values = true := by
  decide +kernel
theorem c2095tr_closed : every (GhostNGram.checkLocal c2095M c2095S 1) c2095tr.values = true := by
  decide +kernel
theorem c2095t_closed : every (GhostNGram.checkLocal c2095M c2095S 1) c2095t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c2095tl c2095tr (by decide +kernel) c2095tl_closed c2095tr_closed
noncomputable def c2095 : VerifiedNonhalting4 := ⟨c2095M,
  GhostNGram.check_neverHalts c2095M c2095S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2095t_closed)⟩
noncomputable def c2096M : Machine 4 := unpackMachine4 5870911217
noncomputable def c2096tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcb0cd3337ccd03c70f100c0c30f0c00cd
noncomputable def c2096tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0ff3fb03330cf03e3fcbff200f8cfe
noncomputable def c2096t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c2096tl c2096tr
noncomputable def c2096S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2096t⟩
theorem c2096tl_closed : every (GhostNGram.checkLocal c2096M c2096S 1) c2096tl.values = true := by
  decide +kernel
theorem c2096tr_closed : every (GhostNGram.checkLocal c2096M c2096S 1) c2096tr.values = true := by
  decide +kernel
theorem c2096t_closed : every (GhostNGram.checkLocal c2096M c2096S 1) c2096t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c2096tl c2096tr (by decide +kernel) c2096tl_closed c2096tr_closed
noncomputable def c2096 : VerifiedNonhalting4 := ⟨c2096M,
  GhostNGram.check_neverHalts c2096M c2096S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2096t_closed)⟩
noncomputable def c2097M : Machine 4 := unpackMachine4 5870919217
noncomputable def c2097t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf03f033003fcfeffc8cfe00cf3f2c3343f2c3c403030c00f10334ff2
noncomputable def c2097S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2097t⟩
theorem c2097t_closed : every (GhostNGram.checkLocal c2097M c2097S 1) c2097t.values = true := by
  decide +kernel
noncomputable def c2097 : VerifiedNonhalting4 := ⟨c2097M,
  GhostNGram.check_neverHalts c2097M c2097S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2097t_closed)⟩
noncomputable def c2098M : Machine 4 := unpackMachine4 5870983217
noncomputable def c2098t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf03fcfec0cfff2cfc8ff233fb0fd30f40fd03c403030c3c31c3c43f2
noncomputable def c2098S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2098t⟩
theorem c2098t_closed : every (GhostNGram.checkLocal c2098M c2098S 1) c2098t.values = true := by
  decide +kernel
noncomputable def c2098 : VerifiedNonhalting4 := ⟨c2098M,
  GhostNGram.check_neverHalts c2098M c2098S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2098t_closed)⟩
noncomputable def c2099M : Machine 4 := unpackMachine4 5870991217
noncomputable def c2099tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcb0fd33f7cfd03c70f100c0c30f0c00fd
noncomputable def c2099tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0ff3fb033f0cfc3e3fcbff230f8cfe
noncomputable def c2099t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c2099tl c2099tr
noncomputable def c2099S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2099t⟩
theorem c2099tl_closed : every (GhostNGram.checkLocal c2099M c2099S 1) c2099tl.values = true := by
  decide +kernel
theorem c2099tr_closed : every (GhostNGram.checkLocal c2099M c2099S 1) c2099tr.values = true := by
  decide +kernel
theorem c2099t_closed : every (GhostNGram.checkLocal c2099M c2099S 1) c2099t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c2099tl c2099tr (by decide +kernel) c2099tl_closed c2099tr_closed
noncomputable def c2099 : VerifiedNonhalting4 := ⟨c2099M,
  GhostNGram.check_neverHalts c2099M c2099S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2099t_closed)⟩
noncomputable def c2100M : Machine 4 := unpackMachine4 5870999217
noncomputable def c2100t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c0fc0ccc0f33f8ff2ffcbcfe0fc80fdc3f40f100c0c30c3c73f2
noncomputable def c2100S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2100t⟩
theorem c2100t_closed : every (GhostNGram.checkLocal c2100M c2100S 1) c2100t.values = true := by
  decide +kernel
noncomputable def c2100 : VerifiedNonhalting4 := ⟨c2100M,
  GhostNGram.check_neverHalts c2100M c2100S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2100t_closed)⟩
noncomputable def c2101M : Machine 4 := unpackMachine4 5871023217
noncomputable def c2101tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3fbff233fb3f2c3f43f23fcbff1cfc4ff1c3c403030c00f10fc40fd
noncomputable def c2101tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff3f3cf3f3fccfc33cccf0f3fc0f003f00f00cf3fe3ffbffec0cc0cf
noncomputable def c2101t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1022) c2101tl c2101tr
noncomputable def c2101S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2101t⟩
theorem c2101tl_closed : every (GhostNGram.checkLocal c2101M c2101S 1) c2101tl.values = true := by
  decide +kernel
theorem c2101tr_closed : every (GhostNGram.checkLocal c2101M c2101S 1) c2101tr.values = true := by
  decide +kernel
theorem c2101t_closed : every (GhostNGram.checkLocal c2101M c2101S 1) c2101t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1022) c2101tl c2101tr (by decide +kernel) c2101tl_closed c2101tr_closed
noncomputable def c2101 : VerifiedNonhalting4 := ⟨c2101M,
  GhostNGram.check_neverHalts c2101M c2101S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2101t_closed)⟩
noncomputable def c2102M : Machine 4 := unpackMachine4 5871031217
noncomputable def c2102t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc0cfc0f33f8ff2ffcbcfe0fc80fdc3f40f100c0c30c3c73f2
noncomputable def c2102S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2102t⟩
theorem c2102t_closed : every (GhostNGram.checkLocal c2102M c2102S 1) c2102t.values = true := by
  decide +kernel
noncomputable def c2102 : VerifiedNonhalting4 := ⟨c2102M,
  GhostNGram.check_neverHalts c2102M c2102S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2102t_closed)⟩
noncomputable def c2103M : Machine 4 := unpackMachine4 5934887217
noncomputable def c2103t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c0fc0ccc0f33f80fec3fbcfe3fc83f2cfc80f100c0c31c3c7ff2
noncomputable def c2103S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2103t⟩
theorem c2103t_closed : every (GhostNGram.checkLocal c2103M c2103S 1) c2103t.values = true := by
  decide +kernel
noncomputable def c2103 : VerifiedNonhalting4 := ⟨c2103M,
  GhostNGram.check_neverHalts c2103M c2103S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2103t_closed)⟩
noncomputable def c2104M : Machine 4 := unpackMachine4 6190911217
noncomputable def c2104tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcb3cd3f37fcd03c70f100c0cf0f3c03cd
noncomputable def c2104tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0ff3fb033303f0fe3fcbff203f8cfe
noncomputable def c2104t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c2104tl c2104tr
noncomputable def c2104S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2104t⟩
theorem c2104tl_closed : every (GhostNGram.checkLocal c2104M c2104S 1) c2104tl.values = true := by
  decide +kernel
theorem c2104tr_closed : every (GhostNGram.checkLocal c2104M c2104S 1) c2104tr.values = true := by
  decide +kernel
theorem c2104t_closed : every (GhostNGram.checkLocal c2104M c2104S 1) c2104t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c2104tl c2104tr (by decide +kernel) c2104tl_closed c2104tr_closed
noncomputable def c2104 : VerifiedNonhalting4 := ⟨c2104M,
  GhostNGram.check_neverHalts c2104M c2104S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2104t_closed)⟩
noncomputable def c2105M : Machine 4 := unpackMachine4 6190919217
noncomputable def c2105tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f103c70f10fc4cf000c00f0c3c3cf0
noncomputable def c2105tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff20fcb3f23fc8fcdffc43cdcf37fcd
noncomputable def c2105tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c2105tll c2105tlr
noncomputable def c2105trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300f00cf033003cffef3f83fecffbffe
noncomputable def c2105trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3f3cf3f3fccf033f0cf333c3cf
noncomputable def c2105tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15375) c2105trl c2105trr
noncomputable def c2105t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c2105tl c2105tr
noncomputable def c2105S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2105t⟩
theorem c2105tll_closed : every (GhostNGram.checkLocal c2105M c2105S 1) c2105tll.values = true := by
  decide +kernel
theorem c2105tlr_closed : every (GhostNGram.checkLocal c2105M c2105S 1) c2105tlr.values = true := by
  decide +kernel
theorem c2105tl_closed : every (GhostNGram.checkLocal c2105M c2105S 1) c2105tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c2105tll c2105tlr (by decide +kernel) c2105tll_closed c2105tlr_closed
theorem c2105trl_closed : every (GhostNGram.checkLocal c2105M c2105S 1) c2105trl.values = true := by
  decide +kernel
theorem c2105trr_closed : every (GhostNGram.checkLocal c2105M c2105S 1) c2105trr.values = true := by
  decide +kernel
theorem c2105tr_closed : every (GhostNGram.checkLocal c2105M c2105S 1) c2105tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15375) c2105trl c2105trr (by decide +kernel) c2105trl_closed c2105trr_closed
theorem c2105t_closed : every (GhostNGram.checkLocal c2105M c2105S 1) c2105t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c2105tl c2105tr (by decide +kernel) c2105tl_closed c2105tr_closed
noncomputable def c2105 : VerifiedNonhalting4 := ⟨c2105M,
  GhostNGram.check_neverHalts c2105M c2105S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2105t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part195
