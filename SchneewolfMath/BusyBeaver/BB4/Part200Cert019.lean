import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part200
noncomputable def c1637M : Machine 4 := unpackMachine4 3350279217
noncomputable def c1637tll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 15 0x961000000a0d74e240000140400000000c50140a240000140696100058133840a7401604ce10389000005015d84001604ce29610005813282584001604ce17610005813280000000000c009610005813288984001604ca2261000581338
noncomputable def c1637tlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 15 0x1840a1604de75000a604e5615502a9813958550008a04e56156261000580a4da58400160293502a281395855029605813950408981604e5412a2605813950402581604e54140a740000385400090031581d2976058139504aa581604e541
noncomputable def c1637tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 411286068268565) c1637tll c1637tlr
noncomputable def c1637trl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 15 0xa74e00000903610280000240d840e00000903000a604e5558800228139556240a8a04e5558902a9813955620002604e55588a74e0001602640a78015b9cc9840a0001602640a5c015b62740000003147026103800058099029781395562
noncomputable def c1637trr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 15 0x1840a4e5562a72a9605813425c00004e5562a72a2605813425d840a4e55698b022605813425c0a581604d097610280005760ca5d80001506f6102856e75ded029e00580c4f009600003405c00004e556227610293955897c00004e55698b
noncomputable def c1637tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 206686467) c1637trl c1637trr
noncomputable def c1637t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 184219737348993) c1637tl c1637tr
noncomputable def c1637S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 6 0x8139401600056c58130031400050000c0000), (unpackWindows 22 3 6 0x40aa4002940a88002240a79029d2a9600a582a260089829760025840a5e961089841761025840a74e61039840a000240000), c1637t⟩
theorem c1637tll_closed : every (GhostNGram.checkLocal c1637M c1637S 2) c1637tll.values = true := by
  decide +kernel
theorem c1637tlr_closed : every (GhostNGram.checkLocal c1637M c1637S 2) c1637tlr.values = true := by
  decide +kernel
theorem c1637tl_closed : every (GhostNGram.checkLocal c1637M c1637S 2) c1637tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 411286068268565) c1637tll c1637tlr (by decide +kernel) c1637tll_closed c1637tlr_closed
theorem c1637trl_closed : every (GhostNGram.checkLocal c1637M c1637S 2) c1637trl.values = true := by
  decide +kernel
theorem c1637trr_closed : every (GhostNGram.checkLocal c1637M c1637S 2) c1637trr.values = true := by
  decide +kernel
theorem c1637tr_closed : every (GhostNGram.checkLocal c1637M c1637S 2) c1637tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 206686467) c1637trl c1637trr (by decide +kernel) c1637trl_closed c1637trr_closed
theorem c1637t_closed : every (GhostNGram.checkLocal c1637M c1637S 2) c1637t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 184219737348993) c1637tl c1637tr (by decide +kernel) c1637tl_closed c1637tr_closed
noncomputable def c1637 : VerifiedNonhalting4 := ⟨c1637M,
  GhostNGram.check_neverHalts c1637M c1637S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1637t_closed)⟩
noncomputable def c1638M : Machine 4 := unpackMachine4 3382279217
noncomputable def c1638tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xca05ca48000281b3120000a07f4700b98a80000000060134700b98a8d51c02e62a1cab00b98b0
noncomputable def c1638tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xd51c02e55141fa1731eb9a7e85cc7ae41aa1731eb972ac00018540048065a1d02685cc7ae69aa1731eb9
noncomputable def c1638tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1324728976653) c1638tlll c1638tllr
noncomputable def c1638tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x1398f674b547663d9aafd1d98f66a95660005ca600000194e0a8e50005ca64d1d98f66abf4fe63da4d4d3f98f693754fe63da4dfd3598f693400d663da4d4d3598f693754d663da4d003f98f69368e51731ed9
noncomputable def c1638tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 4348386710853) c1638tll c1638tlr
noncomputable def c1638trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xa394000120f54fe63d9d2fd3f98f674800fe63d9d24d3598f674b54d663d9d2fd3598f674934fe63d9d2
noncomputable def c1638trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xa7e91ecfeee9aa47b3fbb07e91ecfeec09a47b3fbb0000329d20c09a000371700011ecf49c1aa47b3fbb
noncomputable def c1638trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1470489429123) c1638trll c1638trlr
noncomputable def c1638trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0xa7e91ecf5fe9aa47b3d7f07e91ecf5fc09a47b3d7fa7e85cc5ddc00047b3d7f06a91ecf5fe9aa1731777a7e91ecffac1aa1731777a6a91ecffac00047b3feb02691ecffac1aa47b3feb07e91ecffac1fa1731777
noncomputable def c1638tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2810250812263) c1638trl c1638trr
noncomputable def c1638t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3596868050) c1638tl c1638tr
noncomputable def c1638S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x198f405c973100ca00140018000), (unpackWindows 21 3 5 0x7e9fd53e9a7c00ffe9ad5349a6800d3956a7e80fd29aa03540269fa3b547268e559947280048000), c1638t⟩
theorem c1638tlll_closed : every (GhostNGram.checkLocal c1638M c1638S 2) c1638tlll.values = true := by
  decide +kernel
theorem c1638tllr_closed : every (GhostNGram.checkLocal c1638M c1638S 2) c1638tllr.values = true := by
  decide +kernel
theorem c1638tll_closed : every (GhostNGram.checkLocal c1638M c1638S 2) c1638tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1324728976653) c1638tlll c1638tllr (by decide +kernel) c1638tlll_closed c1638tllr_closed
theorem c1638tlr_closed : every (GhostNGram.checkLocal c1638M c1638S 2) c1638tlr.values = true := by
  decide +kernel
theorem c1638tl_closed : every (GhostNGram.checkLocal c1638M c1638S 2) c1638tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 4348386710853) c1638tll c1638tlr (by decide +kernel) c1638tll_closed c1638tlr_closed
theorem c1638trll_closed : every (GhostNGram.checkLocal c1638M c1638S 2) c1638trll.values = true := by
  decide +kernel
theorem c1638trlr_closed : every (GhostNGram.checkLocal c1638M c1638S 2) c1638trlr.values = true := by
  decide +kernel
theorem c1638trl_closed : every (GhostNGram.checkLocal c1638M c1638S 2) c1638trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1470489429123) c1638trll c1638trlr (by decide +kernel) c1638trll_closed c1638trlr_closed
theorem c1638trr_closed : every (GhostNGram.checkLocal c1638M c1638S 2) c1638trr.values = true := by
  decide +kernel
theorem c1638tr_closed : every (GhostNGram.checkLocal c1638M c1638S 2) c1638tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2810250812263) c1638trl c1638trr (by decide +kernel) c1638trl_closed c1638trr_closed
theorem c1638t_closed : every (GhostNGram.checkLocal c1638M c1638S 2) c1638t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3596868050) c1638tl c1638tr (by decide +kernel) c1638tl_closed c1638tr_closed
noncomputable def c1638 : VerifiedNonhalting4 := ⟨c1638M,
  GhostNGram.check_neverHalts c1638M c1638S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1638t_closed)⟩
noncomputable def c1639M : Machine 4 := unpackMachine4 4614279217
noncomputable def c1639tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc3f2f0fcbf3cd00fcb03f20cf3733cd000c000f1c03c4f3cd
noncomputable def c1639tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf033cfff3fffccc0cff3fcc3ff303fcf0ff333fcf3ff3
noncomputable def c1639t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196622) c1639tl c1639tr
noncomputable def c1639S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1639t⟩
theorem c1639tl_closed : every (GhostNGram.checkLocal c1639M c1639S 2) c1639tl.values = true := by
  decide +kernel
theorem c1639tr_closed : every (GhostNGram.checkLocal c1639M c1639S 2) c1639tr.values = true := by
  decide +kernel
theorem c1639t_closed : every (GhostNGram.checkLocal c1639M c1639S 2) c1639t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196622) c1639tl c1639tr (by decide +kernel) c1639tl_closed c1639tr_closed
noncomputable def c1639 : VerifiedNonhalting4 := ⟨c1639M,
  GhostNGram.check_neverHalts c1639M c1639S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1639t_closed)⟩
noncomputable def c1640M : Machine 4 := unpackMachine4 4630279217
noncomputable def c1640t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3333c0ff33033f0f0ec003b0c0e00f3833cd0c3c40cf103cc00030300c0cc30003c403f2
noncomputable def c1640S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30fcc00), (unpackWindows 3 3 2 0x3300), c1640t⟩
theorem c1640t_closed : every (GhostNGram.checkLocal c1640M c1640S 2) c1640t.values = true := by
  decide +kernel
noncomputable def c1640 : VerifiedNonhalting4 := ⟨c1640M,
  GhostNGram.check_neverHalts c1640M c1640S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1640t_closed)⟩
noncomputable def c1641M : Machine 4 := unpackMachine4 4662279217
noncomputable def c1641tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33cd0ff3433f103fc43ff103fc0cff0000c0c0f030fc000f1
noncomputable def c1641tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33f3c0ff33033cc3cfc0ff80ffe03fcb003ec03fb0ffe
noncomputable def c1641t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1010) c1641tl c1641tr
noncomputable def c1641S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c1641t⟩
theorem c1641tl_closed : every (GhostNGram.checkLocal c1641M c1641S 2) c1641tl.values = true := by
  decide +kernel
theorem c1641tr_closed : every (GhostNGram.checkLocal c1641M c1641S 2) c1641tr.values = true := by
  decide +kernel
theorem c1641t_closed : every (GhostNGram.checkLocal c1641M c1641S 2) c1641t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1010) c1641tl c1641tr (by decide +kernel) c1641tl_closed c1641tr_closed
noncomputable def c1641 : VerifiedNonhalting4 := ⟨c1641M,
  GhostNGram.check_neverHalts c1641M c1641S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1641t_closed)⟩
noncomputable def c1642M : Machine 4 := unpackMachine4 5910279217
noncomputable def c1642tll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 11 0xe29900000c1568a6400003054e2890000050164c240000140400000000c50179638015c84a0e299005711300000000000c00950e005721289d438015c84a1a29900571130
noncomputable def c1642tlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 10 0x58e280005709800277218d4950000000c51c09438a00015c2650e2857116995638a15c45a650095057218ce409d415c8633901e5857218ce4a68a15c45a65
noncomputable def c1642tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 38657938461) c1642tll c1642tlr
noncomputable def c1642trl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 10 0x38a68015c291c950e00000a0f009500003385c00008634de2750e280000240ca64c0000090300025c8634d4800277218d35200079c863956800000c51c903
noncomputable def c1642trr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 10 0x218d37a7de58e00570a870275057213a3c079615c84e8f29a28000565cc00008639677b00079c863593d438a0001597358e28000565ce750e00570a87
noncomputable def c1642tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 460257291078215) c1642trl c1642trr
noncomputable def c1642t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 182845347814438) c1642tl c1642tr
noncomputable def c1642S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 6 0x1c86315c84015c0031400050000c0000), (unpackWindows 18 3 6 0x9c001e68a68e29a68a64e29901e5809d400951e58e9d438950e29930a68a58e29438a000240000), c1642t⟩
theorem c1642tll_closed : every (GhostNGram.checkLocal c1642M c1642S 2) c1642tll.values = true := by
  decide +kernel
theorem c1642tlr_closed : every (GhostNGram.checkLocal c1642M c1642S 2) c1642tlr.values = true := by
  decide +kernel
theorem c1642tl_closed : every (GhostNGram.checkLocal c1642M c1642S 2) c1642tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 38657938461) c1642tll c1642tlr (by decide +kernel) c1642tll_closed c1642tlr_closed
theorem c1642trl_closed : every (GhostNGram.checkLocal c1642M c1642S 2) c1642trl.values = true := by
  decide +kernel
theorem c1642trr_closed : every (GhostNGram.checkLocal c1642M c1642S 2) c1642trr.values = true := by
  decide +kernel
theorem c1642tr_closed : every (GhostNGram.checkLocal c1642M c1642S 2) c1642tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 460257291078215) c1642trl c1642trr (by decide +kernel) c1642trl_closed c1642trr_closed
theorem c1642t_closed : every (GhostNGram.checkLocal c1642M c1642S 2) c1642t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 182845347814438) c1642tl c1642tr (by decide +kernel) c1642tl_closed c1642tr_closed
noncomputable def c1642 : VerifiedNonhalting4 := ⟨c1642M,
  GhostNGram.check_neverHalts c1642M c1642S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1642t_closed)⟩
noncomputable def c1643M : Machine 4 := unpackMachine4 5942279217
noncomputable def c1643tlll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 10 0x94055db74c5430900000501000000003140400090031501d6123001576ca0c2940055db300000000000c00940c0055db288503001576ca0c28900000501
noncomputable def c1643tllr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 9 0x94215db7507d40c2855db7545230a1576dd510008576dd41f506121576dd314214055db74c528501576dd310184855db74c526121576dd31
noncomputable def c1643tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 9140050517297) c1643tlll c1643tllr
noncomputable def c1643tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 10 0x8576dd3d0a140c5db75f2a6123176dd7ca800095db74f4248c2800055c98a50c000157266128576dd41f400000031470240c2800055c98940c5db75f2a
noncomputable def c1643tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 9 0xc51c9036126176dd7d29030a00000903294300000240c94185db75f4a8508576dd3d0984a15db74f420006176dd7d2a14185db75f4a
noncomputable def c1643tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 162871027126082) c1643tlrl c1643tlrr
noncomputable def c1643tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 585083492192381) c1643tll c1643tlr
noncomputable def c1643trll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 10 0x49849b75f84cd28506dd7e13301849b75f84cd06126dd7e13300941b75f84cc08506dd7e13330a500000305c02500000cc1700001b74f609d08506dd7e133
noncomputable def c1643trlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 9 0x108506dd7e16300001b75f858c02506dd7e16302141b75f858d030a0001545f2506176dd48fe14185db7523f6126176dd48fd230a0001545f
noncomputable def c1643trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 104651510335) c1643trll c1643trlr
noncomputable def c1643trrl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 9 0x6121576cc770214055db31dd08501576cc774a14055db31de140c0055ca6f01849b75f858d06126dd7e16349849b75f858d848c0055ca6f
noncomputable def c1643trrr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 9 0x126126dd3d8874a141b74f621c06126dd3d88741849b74f621c08506dd3d8874984855db31dc00006dd3d88700941b74f621d08506dd3d887
noncomputable def c1643trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 288149715995767) c1643trrl c1643trrr
noncomputable def c1643tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 325800882069859) c1643trl c1643trr
noncomputable def c1643t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 162779260520975) c1643tl c1643tr
noncomputable def c1643S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 6 0x176dd1576c01570031400050000c0000), (unpackWindows 24 3 6 0x61286142125084002161262141825060001830a5126124184806124a141085002140025029431848c85030940c48c29030a000240000), c1643t⟩
theorem c1643tlll_closed : every (GhostNGram.checkLocal c1643M c1643S 2) c1643tlll.values = true := by
  decide +kernel
theorem c1643tllr_closed : every (GhostNGram.checkLocal c1643M c1643S 2) c1643tllr.values = true := by
  decide +kernel
theorem c1643tll_closed : every (GhostNGram.checkLocal c1643M c1643S 2) c1643tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 9140050517297) c1643tlll c1643tllr (by decide +kernel) c1643tlll_closed c1643tllr_closed
theorem c1643tlrl_closed : every (GhostNGram.checkLocal c1643M c1643S 2) c1643tlrl.values = true := by
  decide +kernel
theorem c1643tlrr_closed : every (GhostNGram.checkLocal c1643M c1643S 2) c1643tlrr.values = true := by
  decide +kernel
theorem c1643tlr_closed : every (GhostNGram.checkLocal c1643M c1643S 2) c1643tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 162871027126082) c1643tlrl c1643tlrr (by decide +kernel) c1643tlrl_closed c1643tlrr_closed
theorem c1643tl_closed : every (GhostNGram.checkLocal c1643M c1643S 2) c1643tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 585083492192381) c1643tll c1643tlr (by decide +kernel) c1643tll_closed c1643tlr_closed
theorem c1643trll_closed : every (GhostNGram.checkLocal c1643M c1643S 2) c1643trll.values = true := by
  decide +kernel
theorem c1643trlr_closed : every (GhostNGram.checkLocal c1643M c1643S 2) c1643trlr.values = true := by
  decide +kernel
theorem c1643trl_closed : every (GhostNGram.checkLocal c1643M c1643S 2) c1643trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 104651510335) c1643trll c1643trlr (by decide +kernel) c1643trll_closed c1643trlr_closed
theorem c1643trrl_closed : every (GhostNGram.checkLocal c1643M c1643S 2) c1643trrl.values = true := by
  decide +kernel
theorem c1643trrr_closed : every (GhostNGram.checkLocal c1643M c1643S 2) c1643trrr.values = true := by
  decide +kernel
theorem c1643trr_closed : every (GhostNGram.checkLocal c1643M c1643S 2) c1643trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 288149715995767) c1643trrl c1643trrr (by decide +kernel) c1643trrl_closed c1643trrr_closed
theorem c1643tr_closed : every (GhostNGram.checkLocal c1643M c1643S 2) c1643tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 325800882069859) c1643trl c1643trr (by decide +kernel) c1643trl_closed c1643trr_closed
theorem c1643t_closed : every (GhostNGram.checkLocal c1643M c1643S 2) c1643t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 162779260520975) c1643tl c1643tr (by decide +kernel) c1643tl_closed c1643tr_closed
noncomputable def c1643 : VerifiedNonhalting4 := ⟨c1643M,
  GhostNGram.check_neverHalts c1643M c1643S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1643t_closed)⟩
noncomputable def c1644M : Machine 4 := unpackMachine4 8451079217
noncomputable def c1644t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33cfcc3f0cfc03c3f3003c30f3f340cd3334f3000c0c3003c43f2
noncomputable def c1644S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1644t⟩
theorem c1644t_closed : every (GhostNGram.checkLocal c1644M c1644S 1) c1644t.values = true := by
  decide +kernel
noncomputable def c1644 : VerifiedNonhalting4 := ⟨c1644M,
  GhostNGram.check_neverHalts c1644M c1644S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1644t_closed)⟩
noncomputable def c1645M : Machine 4 := unpackMachine4 9750279217
noncomputable def c1645t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc33f3cfc03c0ce0fcf30f3f340f13334c3100c03303cc43f2
noncomputable def c1645S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1645t⟩
theorem c1645t_closed : every (GhostNGram.checkLocal c1645M c1645S 1) c1645t.values = true := by
  decide +kernel
noncomputable def c1645 : VerifiedNonhalting4 := ⟨c1645M,
  GhostNGram.check_neverHalts c1645M c1645S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1645t_closed)⟩
noncomputable def c1646M : Machine 4 := unpackMachine4 9782279217
noncomputable def c1646t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33cfcc3f0cf0fcc3f203fb00f33340f10fc4c3100c03f03cc4fcd
noncomputable def c1646S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1646t⟩
theorem c1646t_closed : every (GhostNGram.checkLocal c1646M c1646S 1) c1646t.values = true := by
  decide +kernel
noncomputable def c1646 : VerifiedNonhalting4 := ⟨c1646M,
  GhostNGram.check_neverHalts c1646M c1646S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1646t_closed)⟩
noncomputable def c1647M : Machine 4 := unpackMachine4 11030279217
noncomputable def c1647tlll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 14 0x3140615a100000a0d85685965c456168556597115825685965c456212890000050185684565c456168551597115825684565c456215a1005711280000000000c0095a10057112800954565c4560025565971158
noncomputable def c1647tllr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 14 0x8568400ce593495a13137964d85685970c5935685565c3164d25685970c593495a10033964d85684570c5935685515c3164d25684570c593400097937961d00024c4de587400093937961d00954570c5934025565c3164d
noncomputable def c1647tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 38657938973) c1647tlll c1647tllr
noncomputable def c1647tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 14 0x85684565965c555a16596597185684015965c615a10001597155684015965c555a1159659718568597116954000965c45a55256859711695495a17937964d25684e4de593615a13937964d85685e4de593555a100015971
noncomputable def c1647tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 13 0x95a13137935a85684c4de4d6800090033935a00001e4de1c09684a00015c2600024c4de4d6800000031470200000c4de1c08025665c45a850095857116a15685615c45a855a15997116a14000039378702
noncomputable def c1647tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 586732891691377) c1647tlrl c1647tlrr
noncomputable def c1647tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 586732013065805) c1647tll c1647tlr
noncomputable def c1647trll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 14 0x255585659721a155615965c86855580159721a15a165c3136a2555801597219685600565c865a159970c4da8000965c3136a00959970c4da8025615c3136a25685e4de4d6a15a17937935a5a158570c4da895a165c3136a
noncomputable def c1647trlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 14 0x5a158015c84cc95561597213325558015c84cc00000ce4de27000013793789e155600572133009580003385c00000c51c903000013787240d685665965c86255599659721a155665965c865a1280000240c000070c4de27
noncomputable def c1647trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 396193915362438) c1647trll c1647trlr
noncomputable def c1647trrl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 14 0x25669965c311e159a65970c475a168565c311c959a15970c4785668565c311c025a65970c4785668015c311d68560000e13b25668015c311e1556659721335a158565c84cc9556659721335a159965c84cc025a15970c47
noncomputable def c1647trrr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 13 0x2564de4de875a15937937a1c025670c4de8700959379385ed68564de4e17b5a159c3137a1d685670c4e17b00958339385ee15a170c4d55b00025c313556c95a170c4d55b00959c31385ed68560ce4e17b
noncomputable def c1647trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 396212437453895) c1647trrl c1647trrr
noncomputable def c1647tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 586409427018035) c1647trl c1647trr
noncomputable def c1647t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 40688391002) c1647tl c1647tr
noncomputable def c1647S : GhostNGram.Certificate 4 := ⟨(unpackWindows 19 3 6 0x1e4de39378c4de65970565c0057196591596401594de4c339370c4c00ce65c30570c0031400050000c0000), (unpackWindows 11 3 6 0x215a125685685685558955600959685500955684a000240000), c1647t⟩
theorem c1647tlll_closed : every (GhostNGram.checkLocal c1647M c1647S 2) c1647tlll.values = true := by
  decide +kernel
theorem c1647tllr_closed : every (GhostNGram.checkLocal c1647M c1647S 2) c1647tllr.values = true := by
  decide +kernel
theorem c1647tll_closed : every (GhostNGram.checkLocal c1647M c1647S 2) c1647tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 38657938973) c1647tlll c1647tllr (by decide +kernel) c1647tlll_closed c1647tllr_closed
theorem c1647tlrl_closed : every (GhostNGram.checkLocal c1647M c1647S 2) c1647tlrl.values = true := by
  decide +kernel
theorem c1647tlrr_closed : every (GhostNGram.checkLocal c1647M c1647S 2) c1647tlrr.values = true := by
  decide +kernel
theorem c1647tlr_closed : every (GhostNGram.checkLocal c1647M c1647S 2) c1647tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 586732891691377) c1647tlrl c1647tlrr (by decide +kernel) c1647tlrl_closed c1647tlrr_closed
theorem c1647tl_closed : every (GhostNGram.checkLocal c1647M c1647S 2) c1647tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 586732013065805) c1647tll c1647tlr (by decide +kernel) c1647tll_closed c1647tlr_closed
theorem c1647trll_closed : every (GhostNGram.checkLocal c1647M c1647S 2) c1647trll.values = true := by
  decide +kernel
theorem c1647trlr_closed : every (GhostNGram.checkLocal c1647M c1647S 2) c1647trlr.values = true := by
  decide +kernel
theorem c1647trl_closed : every (GhostNGram.checkLocal c1647M c1647S 2) c1647trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 396193915362438) c1647trll c1647trlr (by decide +kernel) c1647trll_closed c1647trlr_closed
theorem c1647trrl_closed : every (GhostNGram.checkLocal c1647M c1647S 2) c1647trrl.values = true := by
  decide +kernel
theorem c1647trrr_closed : every (GhostNGram.checkLocal c1647M c1647S 2) c1647trrr.values = true := by
  decide +kernel
theorem c1647trr_closed : every (GhostNGram.checkLocal c1647M c1647S 2) c1647trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 396212437453895) c1647trrl c1647trrr (by decide +kernel) c1647trrl_closed c1647trrr_closed
theorem c1647tr_closed : every (GhostNGram.checkLocal c1647M c1647S 2) c1647tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 586409427018035) c1647trl c1647trr (by decide +kernel) c1647trl_closed c1647trr_closed
theorem c1647t_closed : every (GhostNGram.checkLocal c1647M c1647S 2) c1647t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 40688391002) c1647tl c1647tr (by decide +kernel) c1647tl_closed c1647tr_closed
noncomputable def c1647 : VerifiedNonhalting4 := ⟨c1647M,
  GhostNGram.check_neverHalts c1647M c1647S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1647t_closed)⟩
noncomputable def c1648M : Machine 4 := unpackMachine4 11062279217
noncomputable def c1648tlll : GhostNGram.LocalTree 4 := unpackTree4 3 7 4 14 0x46b0c800000503400012001851c1da3d8c8000002804c8a12000000a01a300c800000280400000000030a01e71b4f1bd877d804ae77c6f61df087f1b4f1bd877d8000013c6f3336380000000000018011ac32002932e28af9a8800aa75c02be6a2002a9d7d8
noncomputable def c1648tllr : GhostNGram.LocalTree 4 := unpackTree4 3 7 4 13 0x2be6a20000ced350025fdec3d234f47237a149a494dd12b9dc4e37a13344ae77738de84cd002575ec3bed3b400013799aa5c7dabb29800015c29472358149974c65000005e666c8095eca6a00005404d1239180063161d6be6a20000c80c5
noncomputable def c1648tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 7 1250080070685) c1648tlll c1648tllr
noncomputable def c1648tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 7 4 13 0x1dc2ae318c4cdc5d362b8c63133715ff38d7b0efc5a5e71b4dce37ac6144bf8d7b0efc5a5e7ce35ec3bf1695fc6d3138deb185e71b4c4e37ac616157cc154eb91457fcf9dec3d234f79f3e77b0f48d3db15f30553ae4515fc6d3738deb185
noncomputable def c1648tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 7 4 13 0x91d138de668e1c8d6052691ba6b351ec000055266000005e66a8f90b351800000552667b29a8000318a080000030e940e0258645000014989ac57aa154e4d9e5d362b8c9b733716157aa154e4d9e5000000006143808000120018c3a3a
noncomputable def c1648tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 7 134029244012219845) c1648tlrl c1648tlrr
noncomputable def c1648tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 7 21390413276679485) c1648tll c1648tlr
noncomputable def c1648trll : GhostNGram.LocalTree 4 := unpackTree4 3 7 4 14 0x30a1c480c0000074a071203b15ea8c9b738ecb9f38d7b0f49f8a855ea8c9b738ec96191400000120312fe35ec3d27e2a369b1738dec35e002575ec3d27da87237a318c4e32a855f3055393cc8ac57cc154e4f3225cee15ce37b0d79ff38d7b0f49f8a
noncomputable def c1648trlr : GhostNGram.LocalTree 4 := unpackTree4 3 7 4 13 0x95dc6f3376ab123919348ddeacc00021c6f33546f00247031875194d1ac4c00293485f46f65000a4daa4f35180000003233cd47b000000c8cc0091c00003181794d50000000605f6537000000181700000031874a09c72358000033233
noncomputable def c1648trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 7 55115190787) c1648trll c1648trlr
noncomputable def c1648trrl : GhostNGram.LocalTree 4 := unpackTree4 3 7 4 13 0x2157cc0064da373b15f30019368dcddc2af36e71bd57e7cf9e1e93f9c6ebd5d80064db94fd362bcdb9c6f55c0097f87a4fe71b12ff9e1e93f9c6e157cc00631a31346f650018c6235c48e46c6271bcf7b15f30018c68c4dff3e787a4fe71b
noncomputable def c1648trrr : GhostNGram.LocalTree 4 := unpackTree4 3 7 4 13 0x1ff38dc6f61d3d3e7ce371bd874f4f9c6c5c6f61e9bf12bad71bd87a6fdfc6c5c6f61e9bf12fe371bd874f4ddc2aea7279ab9bd362ba9c9e6ae6e369b136e71af7b8da6c3189c6bded73b8536e71af7baf576000aa69e4ebe690002a9c9af
noncomputable def c1648trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 7 104629854568296315) c1648trrl c1648trrr
noncomputable def c1648tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 7 1342081826491) c1648trl c1648trr
noncomputable def c1648t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 7 193314347690007266) c1648tl c1648tr
noncomputable def c1648S : GhostNGram.Certificate 4 := ⟨(unpackWindows 24 3 7 0xbd87a4db9c58c4e2154e4e37b0dce37a271bc326dc003268c63138de6600631bccd5000aa4293480c61d1874a000a4c003180000c000c28000140000600000), (unpackWindows 34 3 7 0x3351edcf9f37fcf9897fcebd5d9ce3697f1b4d8af9a157cd1b4d8d362bbb855ec57ab0abd5abb29d7cd451bd95cf9c67fce3097f1973b859a8c00025f8e46f44ae76f6535002570e46b048e468d619002472c32280001200000), c1648t⟩
theorem c1648tlll_closed : every (GhostNGram.checkLocal c1648M c1648S 2) c1648tlll.values = true := by
  decide +kernel
theorem c1648tllr_closed : every (GhostNGram.checkLocal c1648M c1648S 2) c1648tllr.values = true := by
  decide +kernel
theorem c1648tll_closed : every (GhostNGram.checkLocal c1648M c1648S 2) c1648tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 7 1250080070685) c1648tlll c1648tllr (by decide +kernel) c1648tlll_closed c1648tllr_closed
theorem c1648tlrl_closed : every (GhostNGram.checkLocal c1648M c1648S 2) c1648tlrl.values = true := by
  decide +kernel
theorem c1648tlrr_closed : every (GhostNGram.checkLocal c1648M c1648S 2) c1648tlrr.values = true := by
  decide +kernel
theorem c1648tlr_closed : every (GhostNGram.checkLocal c1648M c1648S 2) c1648tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 7 134029244012219845) c1648tlrl c1648tlrr (by decide +kernel) c1648tlrl_closed c1648tlrr_closed
theorem c1648tl_closed : every (GhostNGram.checkLocal c1648M c1648S 2) c1648tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 7 21390413276679485) c1648tll c1648tlr (by decide +kernel) c1648tll_closed c1648tlr_closed
theorem c1648trll_closed : every (GhostNGram.checkLocal c1648M c1648S 2) c1648trll.values = true := by
  decide +kernel
theorem c1648trlr_closed : every (GhostNGram.checkLocal c1648M c1648S 2) c1648trlr.values = true := by
  decide +kernel
theorem c1648trl_closed : every (GhostNGram.checkLocal c1648M c1648S 2) c1648trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 7 55115190787) c1648trll c1648trlr (by decide +kernel) c1648trll_closed c1648trlr_closed
theorem c1648trrl_closed : every (GhostNGram.checkLocal c1648M c1648S 2) c1648trrl.values = true := by
  decide +kernel
theorem c1648trrr_closed : every (GhostNGram.checkLocal c1648M c1648S 2) c1648trrr.values = true := by
  decide +kernel
theorem c1648trr_closed : every (GhostNGram.checkLocal c1648M c1648S 2) c1648trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 7 104629854568296315) c1648trrl c1648trrr (by decide +kernel) c1648trrl_closed c1648trrr_closed
theorem c1648tr_closed : every (GhostNGram.checkLocal c1648M c1648S 2) c1648tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 7 1342081826491) c1648trl c1648trr (by decide +kernel) c1648trl_closed c1648trr_closed
theorem c1648t_closed : every (GhostNGram.checkLocal c1648M c1648S 2) c1648t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 7 193314347690007266) c1648tl c1648tr (by decide +kernel) c1648tl_closed c1648tr_closed
noncomputable def c1648 : VerifiedNonhalting4 := ⟨c1648M,
  GhostNGram.check_neverHalts c1648M c1648S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1648t_closed)⟩
noncomputable def c1649M : Machine 4 := unpackMachine4 14851079337
noncomputable def c1649t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f303fc33cd00fc80ff3cc03000f1000c030303003000cd
noncomputable def c1649S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0x3300), c1649t⟩
theorem c1649t_closed : every (GhostNGram.checkLocal c1649M c1649S 2) c1649t.values = true := by
  decide +kernel
noncomputable def c1649 : VerifiedNonhalting4 := ⟨c1649M,
  GhostNGram.check_neverHalts c1649M c1649S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1649t_closed)⟩
noncomputable def c1650M : Machine 4 := unpackMachine4 14851079397
noncomputable def c1650tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f30c0c3333cccf3c0ff000c0c3033c3ff0
noncomputable def c1650tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcdf3343cdcf370cd03c70f10334ccd
noncomputable def c1650tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16332) c1650tll c1650tlr
noncomputable def c1650trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0fcff3ffcc03fffc83f30fcb3f23fcb3f3
noncomputable def c1650trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff0fff3ff3ffc0ffccfcf3ffcff0ff
noncomputable def c1650tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 831) c1650trl c1650trr
noncomputable def c1650t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16333) c1650tl c1650tr
noncomputable def c1650S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1650t⟩
theorem c1650tll_closed : every (GhostNGram.checkLocal c1650M c1650S 1) c1650tll.values = true := by
  decide +kernel
theorem c1650tlr_closed : every (GhostNGram.checkLocal c1650M c1650S 1) c1650tlr.values = true := by
  decide +kernel
theorem c1650tl_closed : every (GhostNGram.checkLocal c1650M c1650S 1) c1650tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16332) c1650tll c1650tlr (by decide +kernel) c1650tll_closed c1650tlr_closed
theorem c1650trl_closed : every (GhostNGram.checkLocal c1650M c1650S 1) c1650trl.values = true := by
  decide +kernel
theorem c1650trr_closed : every (GhostNGram.checkLocal c1650M c1650S 1) c1650trr.values = true := by
  decide +kernel
theorem c1650tr_closed : every (GhostNGram.checkLocal c1650M c1650S 1) c1650tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 831) c1650trl c1650trr (by decide +kernel) c1650trl_closed c1650trr_closed
theorem c1650t_closed : every (GhostNGram.checkLocal c1650M c1650S 1) c1650t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16333) c1650tl c1650tr (by decide +kernel) c1650tl_closed c1650tr_closed
noncomputable def c1650 : VerifiedNonhalting4 := ⟨c1650M,
  GhostNGram.check_neverHalts c1650M c1650S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1650t_closed)⟩
noncomputable def c1651M : Machine 4 := unpackMachine4 14851079437
noncomputable def c1651tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3f34ccdf3340cd03c70f1c334ffc33f3cfc30f003030c3c30f0f3ffc
noncomputable def c1651tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fffcffcfffc3fc03fc0fc3ff3fcc3f3cfccff20fcb3f2ffcbff3
noncomputable def c1651t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16333) c1651tl c1651tr
noncomputable def c1651S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1651t⟩
theorem c1651tl_closed : every (GhostNGram.checkLocal c1651M c1651S 1) c1651tl.values = true := by
  decide +kernel
theorem c1651tr_closed : every (GhostNGram.checkLocal c1651M c1651S 1) c1651tr.values = true := by
  decide +kernel
theorem c1651t_closed : every (GhostNGram.checkLocal c1651M c1651S 1) c1651t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16333) c1651tl c1651tr (by decide +kernel) c1651tl_closed c1651tr_closed
noncomputable def c1651 : VerifiedNonhalting4 := ⟨c1651M,
  GhostNGram.check_neverHalts c1651M c1651S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1651t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part200
