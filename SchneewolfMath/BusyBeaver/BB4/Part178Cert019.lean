import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part178
noncomputable def c1716M : Machine 4 := unpackMachine4 749821297
noncomputable def c1716tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x3b201d1cd32ec800040c0001cd51c5328b80747342ace000060328b800040c00000000602e838000180ca0e0000602eec800040c
noncomputable def c1716tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x1d940003e1d0001cd40a040000f9a81545d0000f8740ec807c9e8cbb201d1cd0000727473403b201f11300000003281
noncomputable def c1716tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3224581392180) c1716tll c1716tlr
noncomputable def c1716trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x45da000e9c80070f93e65000a00016380028f9aa42cbb201f1a84002807cd2dca2e01f1a840ec807c6a1bbb201f1a84000727c6b9
noncomputable def c1716trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x1d940003bf3765c000f34c0070f93cd3001c3e6b34c0558000383001a3e4e9c9174000038376500000e0d1770003cd3
noncomputable def c1716tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2033264376434) c1716trl c1716trr
noncomputable def c1716t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22951247389) c1716tl c1716tr
noncomputable def c1716S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x7c1f343e4c0018000), (unpackWindows 12 3 5 0xcbb377640ece517765c8bb800700ab76508ba00028000), c1716t⟩
theorem c1716tll_closed : every (GhostNGram.checkLocal c1716M c1716S 2) c1716tll.values = true := by
  decide +kernel
theorem c1716tlr_closed : every (GhostNGram.checkLocal c1716M c1716S 2) c1716tlr.values = true := by
  decide +kernel
theorem c1716tl_closed : every (GhostNGram.checkLocal c1716M c1716S 2) c1716tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3224581392180) c1716tll c1716tlr (by decide +kernel) c1716tll_closed c1716tlr_closed
theorem c1716trl_closed : every (GhostNGram.checkLocal c1716M c1716S 2) c1716trl.values = true := by
  decide +kernel
theorem c1716trr_closed : every (GhostNGram.checkLocal c1716M c1716S 2) c1716trr.values = true := by
  decide +kernel
theorem c1716tr_closed : every (GhostNGram.checkLocal c1716M c1716S 2) c1716tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2033264376434) c1716trl c1716trr (by decide +kernel) c1716trl_closed c1716trr_closed
theorem c1716t_closed : every (GhostNGram.checkLocal c1716M c1716S 2) c1716t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22951247389) c1716tl c1716tr (by decide +kernel) c1716tl_closed c1716tr_closed
noncomputable def c1716 : VerifiedNonhalting4 := ⟨c1716M,
  GhostNGram.check_neverHalts c1716M c1716S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1716t_closed)⟩
noncomputable def c1717M : Machine 4 := unpackMachine4 749821337
noncomputable def c1717tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x30340f10037fccfc33ccc00c7c0c0030c0cf3c0030f0c3f30ffc0f0c
noncomputable def c1717tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff3fccfcf33cf8f0230fbc33ff37ccd3f37f0d0c34f0d3334c02
noncomputable def c1717t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15373) c1717tl c1717tr
noncomputable def c1717S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1717t⟩
theorem c1717tl_closed : every (GhostNGram.checkLocal c1717M c1717S 1) c1717tl.values = true := by
  decide +kernel
theorem c1717tr_closed : every (GhostNGram.checkLocal c1717M c1717S 1) c1717tr.values = true := by
  decide +kernel
theorem c1717t_closed : every (GhostNGram.checkLocal c1717M c1717S 1) c1717t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15373) c1717tl c1717tr (by decide +kernel) c1717tl_closed c1717tr_closed
noncomputable def c1717 : VerifiedNonhalting4 := ⟨c1717M,
  GhostNGram.check_neverHalts c1717M c1717S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1717t_closed)⟩
noncomputable def c1718M : Machine 4 := unpackMachine4 749821377
noncomputable def c1718tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc34c0df0340f1ff300310037f0c0033c0cf3c0030f0c3f30ffc3ccc
noncomputable def c1718tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffcff33f3cff3ef0f8f3ef0ccf020008c023f37f0d3337ccdff34c3e
noncomputable def c1718t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3853) c1718tl c1718tr
noncomputable def c1718S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1718t⟩
theorem c1718tl_closed : every (GhostNGram.checkLocal c1718M c1718S 1) c1718tl.values = true := by
  decide +kernel
theorem c1718tr_closed : every (GhostNGram.checkLocal c1718M c1718S 1) c1718tr.values = true := by
  decide +kernel
theorem c1718t_closed : every (GhostNGram.checkLocal c1718M c1718S 1) c1718t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3853) c1718tl c1718tr (by decide +kernel) c1718tl_closed c1718tr_closed
noncomputable def c1718 : VerifiedNonhalting4 := ⟨c1718M,
  GhostNGram.check_neverHalts c1718M c1718S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1718t_closed)⟩
noncomputable def c1719M : Machine 4 := unpackMachine4 749821397
noncomputable def c1719tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3ff300ccc3f3300fcc03c30000c03030fc0c3fc30
noncomputable def c1719tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc0d000c40331003c4000cff3c3f3f0fffc0030c
noncomputable def c1719tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258288) c1719tll c1719tlr
noncomputable def c1719trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c023cf34ffcd0c0080ccd0fc3400cd3c334fccd
noncomputable def c1719trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xff33030ccfc333cccc00330f308303e0f0f8f033
noncomputable def c1719tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12482) c1719trl c1719trr
noncomputable def c1719t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13069) c1719tl c1719tr
noncomputable def c1719S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c1719t⟩
theorem c1719tll_closed : every (GhostNGram.checkLocal c1719M c1719S 2) c1719tll.values = true := by
  decide +kernel
theorem c1719tlr_closed : every (GhostNGram.checkLocal c1719M c1719S 2) c1719tlr.values = true := by
  decide +kernel
theorem c1719tl_closed : every (GhostNGram.checkLocal c1719M c1719S 2) c1719tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258288) c1719tll c1719tlr (by decide +kernel) c1719tll_closed c1719tlr_closed
theorem c1719trl_closed : every (GhostNGram.checkLocal c1719M c1719S 2) c1719trl.values = true := by
  decide +kernel
theorem c1719trr_closed : every (GhostNGram.checkLocal c1719M c1719S 2) c1719trr.values = true := by
  decide +kernel
theorem c1719tr_closed : every (GhostNGram.checkLocal c1719M c1719S 2) c1719tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12482) c1719trl c1719trr (by decide +kernel) c1719trl_closed c1719trr_closed
theorem c1719t_closed : every (GhostNGram.checkLocal c1719M c1719S 2) c1719t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13069) c1719tl c1719tr (by decide +kernel) c1719tl_closed c1719tr_closed
noncomputable def c1719 : VerifiedNonhalting4 := ⟨c1719M,
  GhostNGram.check_neverHalts c1719M c1719S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1719t_closed)⟩
noncomputable def c1720M : Machine 4 := unpackMachine4 749821457
noncomputable def c1720tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x35aa541b300d680706cc6b5a01c1b30006a9506cc0000a541a50000395069400000000600a9380001809a4e00006000005a90694
noncomputable def c1720tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x35a3b41b300d6da906cc6b5b6a41b300068ed06cc001b4741b300d6d1d06cc001ae541b300d6b9506cc6b5ae541b31ad6d1d06cc
noncomputable def c1720tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1844329121484) c1720tlll c1720tllr
noncomputable def c1720tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xa5294d5b348003b1d000a01da895ad98076a2500016a38a040000ed47150000000ca04000294a2810000e528a040548003b1d
noncomputable def c1720tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xd6d1ca5356b5ae5294d400051ca535001b47294d4006b94a535035aa5294d5ad6a94a5350000e5294d40d6b94a535
noncomputable def c1720tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1788126517) c1720tlrl c1720tlrr
noncomputable def c1720tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1844301334220) c1720tll c1720tlr
noncomputable def c1720trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x6b5ae52a705ad6a94a9c1001ae52a7040d6b94a9c16b5a000e704006a94a9c1001b6a394d40d6da8e5356b5b6a394d40d6a94a9c1
noncomputable def c1720trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xd68ed474d6b5a3b527040d680769c16b5a01da705ad6da8e9c1035b472a705ad6d1ca9c1035b6a3a7040068ed49c1
noncomputable def c1720trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1830595009) c1720trll c1720trlr
noncomputable def c1720trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x367472a0a80d9b94a82a6b66e52a0a8002d1ca82a0366a52a0a9ad9a94a82a000a0001239ad9800048e000aa52a0a8002b94a82a
noncomputable def c1720trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x1b3480003836b6601da149ad9800385a01520000e0dad98ed483a03676a3a0a9ad9da8e82a000a3b520e80d98076852
noncomputable def c1720trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1845176870954) c1720trrl c1720trrr
noncomputable def c1720tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1844301350733) c1720trl c1720trr
noncomputable def c1720t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1844371563829) c1720tl c1720tr
noncomputable def c1720S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0xec3b52d4751ca7294a5280018000), (unpackWindows 8 3 5 0x6b66d6b40d6800d6cd202a40028000), c1720t⟩
theorem c1720tlll_closed : every (GhostNGram.checkLocal c1720M c1720S 2) c1720tlll.values = true := by
  decide +kernel
theorem c1720tllr_closed : every (GhostNGram.checkLocal c1720M c1720S 2) c1720tllr.values = true := by
  decide +kernel
theorem c1720tll_closed : every (GhostNGram.checkLocal c1720M c1720S 2) c1720tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1844329121484) c1720tlll c1720tllr (by decide +kernel) c1720tlll_closed c1720tllr_closed
theorem c1720tlrl_closed : every (GhostNGram.checkLocal c1720M c1720S 2) c1720tlrl.values = true := by
  decide +kernel
theorem c1720tlrr_closed : every (GhostNGram.checkLocal c1720M c1720S 2) c1720tlrr.values = true := by
  decide +kernel
theorem c1720tlr_closed : every (GhostNGram.checkLocal c1720M c1720S 2) c1720tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1788126517) c1720tlrl c1720tlrr (by decide +kernel) c1720tlrl_closed c1720tlrr_closed
theorem c1720tl_closed : every (GhostNGram.checkLocal c1720M c1720S 2) c1720tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1844301334220) c1720tll c1720tlr (by decide +kernel) c1720tll_closed c1720tlr_closed
theorem c1720trll_closed : every (GhostNGram.checkLocal c1720M c1720S 2) c1720trll.values = true := by
  decide +kernel
theorem c1720trlr_closed : every (GhostNGram.checkLocal c1720M c1720S 2) c1720trlr.values = true := by
  decide +kernel
theorem c1720trl_closed : every (GhostNGram.checkLocal c1720M c1720S 2) c1720trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1830595009) c1720trll c1720trlr (by decide +kernel) c1720trll_closed c1720trlr_closed
theorem c1720trrl_closed : every (GhostNGram.checkLocal c1720M c1720S 2) c1720trrl.values = true := by
  decide +kernel
theorem c1720trrr_closed : every (GhostNGram.checkLocal c1720M c1720S 2) c1720trrr.values = true := by
  decide +kernel
theorem c1720trr_closed : every (GhostNGram.checkLocal c1720M c1720S 2) c1720trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1845176870954) c1720trrl c1720trrr (by decide +kernel) c1720trrl_closed c1720trrr_closed
theorem c1720tr_closed : every (GhostNGram.checkLocal c1720M c1720S 2) c1720tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1844301350733) c1720trl c1720trr (by decide +kernel) c1720trl_closed c1720trr_closed
theorem c1720t_closed : every (GhostNGram.checkLocal c1720M c1720S 2) c1720t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1844371563829) c1720tl c1720tr (by decide +kernel) c1720tl_closed c1720tr_closed
noncomputable def c1720 : VerifiedNonhalting4 := ⟨c1720M,
  GhostNGram.check_neverHalts c1720M c1720S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1720t_closed)⟩
noncomputable def c1721M : Machine 4 := unpackMachine4 749821497
noncomputable def c1721tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfc3c0fcf03fcc3ff303c3c3fc303ccc3f030000c0f0303f0c3f330
noncomputable def c1721tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc0d00c340031030c400f1fffc0003c3cfc3f3f03ffc00c3c
noncomputable def c1721tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261360) c1721tll c1721tlr
noncomputable def c1721trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc0083c023cf343fcd3ff343ccd3f33430cd03c343f0d3c33433cd
noncomputable def c1721trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f333fcccfc330ccccf3330c0ccf0330fc08303e0f0f83c33
noncomputable def c1721tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13058) c1721trl c1721trr
noncomputable def c1721t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13069) c1721tl c1721tr
noncomputable def c1721S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c1721t⟩
theorem c1721tll_closed : every (GhostNGram.checkLocal c1721M c1721S 2) c1721tll.values = true := by
  decide +kernel
theorem c1721tlr_closed : every (GhostNGram.checkLocal c1721M c1721S 2) c1721tlr.values = true := by
  decide +kernel
theorem c1721tl_closed : every (GhostNGram.checkLocal c1721M c1721S 2) c1721tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261360) c1721tll c1721tlr (by decide +kernel) c1721tll_closed c1721tlr_closed
theorem c1721trl_closed : every (GhostNGram.checkLocal c1721M c1721S 2) c1721trl.values = true := by
  decide +kernel
theorem c1721trr_closed : every (GhostNGram.checkLocal c1721M c1721S 2) c1721trr.values = true := by
  decide +kernel
theorem c1721tr_closed : every (GhostNGram.checkLocal c1721M c1721S 2) c1721tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13058) c1721trl c1721trr (by decide +kernel) c1721trl_closed c1721trr_closed
theorem c1721t_closed : every (GhostNGram.checkLocal c1721M c1721S 2) c1721t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13069) c1721tl c1721tr (by decide +kernel) c1721tl_closed c1721tr_closed
noncomputable def c1721 : VerifiedNonhalting4 := ⟨c1721M,
  GhostNGram.check_neverHalts c1721M c1721S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1721t_closed)⟩
noncomputable def c1722M : Machine 4 := unpackMachine4 749821557
noncomputable def c1722tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c0d0034c0d00c7cfcfff00f1f0f3ff000f3f3000c3c30f3c3f3c
noncomputable def c1722tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3cfff3f0ccc3e3cfbf333008fcdff34ccd3c37f0df334f02
noncomputable def c1722t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 781) c1722tl c1722tr
noncomputable def c1722S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1722t⟩
theorem c1722tl_closed : every (GhostNGram.checkLocal c1722M c1722S 1) c1722tl.values = true := by
  decide +kernel
theorem c1722tr_closed : every (GhostNGram.checkLocal c1722M c1722S 1) c1722tr.values = true := by
  decide +kernel
theorem c1722t_closed : every (GhostNGram.checkLocal c1722M c1722S 1) c1722t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 781) c1722tl c1722tr (by decide +kernel) c1722tl_closed c1722tr_closed
noncomputable def c1722 : VerifiedNonhalting4 := ⟨c1722M,
  GhostNGram.check_neverHalts c1722M c1722S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1722t_closed)⟩
noncomputable def c1723M : Machine 4 := unpackMachine4 750141217
noncomputable def c1723tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfc3c0fcf03fcc3ff303c3c3fc303ccc3f030000c0f0303f0c3f330
noncomputable def c1723tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x330d03c3400f103034030dfffc000313cfc3f3f03ffc00c31
noncomputable def c1723tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261360) c1723tll c1723tlr
noncomputable def c1723trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcc083f023ff3430020f00833cd3cf343ccd0c334f0cd3f3343fcd
noncomputable def c1723trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f333fcccfc330ccccf3330c0ccf0330c0f80c3e0f0f83c33
noncomputable def c1723tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62) c1723trl c1723trr
noncomputable def c1723t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16141) c1723tl c1723tr
noncomputable def c1723S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c1723t⟩
theorem c1723tll_closed : every (GhostNGram.checkLocal c1723M c1723S 2) c1723tll.values = true := by
  decide +kernel
theorem c1723tlr_closed : every (GhostNGram.checkLocal c1723M c1723S 2) c1723tlr.values = true := by
  decide +kernel
theorem c1723tl_closed : every (GhostNGram.checkLocal c1723M c1723S 2) c1723tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261360) c1723tll c1723tlr (by decide +kernel) c1723tll_closed c1723tlr_closed
theorem c1723trl_closed : every (GhostNGram.checkLocal c1723M c1723S 2) c1723trl.values = true := by
  decide +kernel
theorem c1723trr_closed : every (GhostNGram.checkLocal c1723M c1723S 2) c1723trr.values = true := by
  decide +kernel
theorem c1723tr_closed : every (GhostNGram.checkLocal c1723M c1723S 2) c1723tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62) c1723trl c1723trr (by decide +kernel) c1723trl_closed c1723trr_closed
theorem c1723t_closed : every (GhostNGram.checkLocal c1723M c1723S 2) c1723t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16141) c1723tl c1723tr (by decide +kernel) c1723tl_closed c1723tr_closed
noncomputable def c1723 : VerifiedNonhalting4 := ⟨c1723M,
  GhostNGram.check_neverHalts c1723M c1723S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1723t_closed)⟩
noncomputable def c1724M : Machine 4 := unpackMachine4 2030301217
noncomputable def c1724tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3034330d000c7f3f0fffc000f1fc3c3f330ffcc00c30000c3f030ff0c3fcf0
noncomputable def c1724tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xff330003cfc330f0f8f0333cccc30020f008f3cd3c334fccd3ff34303e
noncomputable def c1724t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16141) c1724tl c1724tr
noncomputable def c1724S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c1724t⟩
theorem c1724tl_closed : every (GhostNGram.checkLocal c1724M c1724S 2) c1724tl.values = true := by
  decide +kernel
theorem c1724tr_closed : every (GhostNGram.checkLocal c1724M c1724S 2) c1724tr.values = true := by
  decide +kernel
theorem c1724t_closed : every (GhostNGram.checkLocal c1724M c1724S 2) c1724t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16141) c1724tl c1724tr (by decide +kernel) c1724tl_closed c1724tr_closed
noncomputable def c1724 : VerifiedNonhalting4 := ⟨c1724M,
  GhostNGram.check_neverHalts c1724M c1724S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1724t_closed)⟩
noncomputable def c1725M : Machine 4 := unpackMachine4 3310301217
noncomputable def c1725tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x632201d24940548003a1d6452000e87400280749250000000ca04000524a28100000000600a9380001808a4e00006000000e92515
noncomputable def c1725tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xc60e9254563183a4a2e40c600748b9631801d22e40060e928b90319492aec58c6524abb16318000e2e40c60e928b9
noncomputable def c1725tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1696902065) c1725tll c1725tlr
noncomputable def c1725trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x548000383032201d1d298c8807474a6322000dd480cb8e9272a000a00012398c8800048e000a3a49ca98cb8e9272a
noncomputable def c1725trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x18c6524e65f63183a3991c006524e65f0319493997c0060e8e6470001493985c0c6006e647631801b991c0c60e8e647
noncomputable def c1725tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1723489846147) c1725trl c1725trr
noncomputable def c1725t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1702432941381) c1725tl c1725tr
noncomputable def c1725S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0xe83a480018000), (unpackWindows 8 3 5 0x6322c6300c6000c645202a40028000), c1725t⟩
theorem c1725tll_closed : every (GhostNGram.checkLocal c1725M c1725S 2) c1725tll.values = true := by
  decide +kernel
theorem c1725tlr_closed : every (GhostNGram.checkLocal c1725M c1725S 2) c1725tlr.values = true := by
  decide +kernel
theorem c1725tl_closed : every (GhostNGram.checkLocal c1725M c1725S 2) c1725tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1696902065) c1725tll c1725tlr (by decide +kernel) c1725tll_closed c1725tlr_closed
theorem c1725trl_closed : every (GhostNGram.checkLocal c1725M c1725S 2) c1725trl.values = true := by
  decide +kernel
theorem c1725trr_closed : every (GhostNGram.checkLocal c1725M c1725S 2) c1725trr.values = true := by
  decide +kernel
theorem c1725tr_closed : every (GhostNGram.checkLocal c1725M c1725S 2) c1725tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1723489846147) c1725trl c1725trr (by decide +kernel) c1725trl_closed c1725trr_closed
theorem c1725t_closed : every (GhostNGram.checkLocal c1725M c1725S 2) c1725t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1702432941381) c1725tl c1725tr (by decide +kernel) c1725tl_closed c1725tr_closed
noncomputable def c1725 : VerifiedNonhalting4 := ⟨c1725M,
  GhostNGram.check_neverHalts c1725M c1725S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1725t_closed)⟩
noncomputable def c1726M : Machine 4 := unpackMachine4 8430301217
noncomputable def c1726tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc0d0cc340031fcfc3fff0003c7ff30fc3c3fc30000c3f030fccc3fcf0
noncomputable def c1726tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xff330003cfc330f0f8f0333cccc30020f008f3cd3c334fccd3ff34303e
noncomputable def c1726t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16141) c1726tl c1726tr
noncomputable def c1726S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c1726t⟩
theorem c1726tl_closed : every (GhostNGram.checkLocal c1726M c1726S 2) c1726tl.values = true := by
  decide +kernel
theorem c1726tr_closed : every (GhostNGram.checkLocal c1726M c1726S 2) c1726tr.values = true := by
  decide +kernel
theorem c1726t_closed : every (GhostNGram.checkLocal c1726M c1726S 2) c1726t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16141) c1726tl c1726tr (by decide +kernel) c1726tl_closed c1726tr_closed
noncomputable def c1726 : VerifiedNonhalting4 := ⟨c1726M,
  GhostNGram.check_neverHalts c1726M c1726S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1726t_closed)⟩
noncomputable def c1727M : Machine 4 := unpackMachine4 10990301217
noncomputable def c1727tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3fcf0fccc3ff30fc3c03c30000c03030fc0c3fc30
noncomputable def c1727tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x334330d0fc3400f1fffc0003100cc40c0d
noncomputable def c1727tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259056) c1727tll c1727tlr
noncomputable def c1727trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3cc2030083c020c30800023f334f3cd3ff343002
noncomputable def c1727trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc3cff330003cfc330f0f800333c0ccf333
noncomputable def c1727tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12350) c1727trl c1727trr
noncomputable def c1727t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61645) c1727tl c1727tr
noncomputable def c1727S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c1727t⟩
theorem c1727tll_closed : every (GhostNGram.checkLocal c1727M c1727S 2) c1727tll.values = true := by
  decide +kernel
theorem c1727tlr_closed : every (GhostNGram.checkLocal c1727M c1727S 2) c1727tlr.values = true := by
  decide +kernel
theorem c1727tl_closed : every (GhostNGram.checkLocal c1727M c1727S 2) c1727tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259056) c1727tll c1727tlr (by decide +kernel) c1727tll_closed c1727tlr_closed
theorem c1727trl_closed : every (GhostNGram.checkLocal c1727M c1727S 2) c1727trl.values = true := by
  decide +kernel
theorem c1727trr_closed : every (GhostNGram.checkLocal c1727M c1727S 2) c1727trr.values = true := by
  decide +kernel
theorem c1727tr_closed : every (GhostNGram.checkLocal c1727M c1727S 2) c1727tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12350) c1727trl c1727trr (by decide +kernel) c1727trl_closed c1727trr_closed
theorem c1727t_closed : every (GhostNGram.checkLocal c1727M c1727S 2) c1727t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61645) c1727tl c1727tr (by decide +kernel) c1727tl_closed c1727tr_closed
noncomputable def c1727 : VerifiedNonhalting4 := ⟨c1727M,
  GhostNGram.check_neverHalts c1727M c1727S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1727t_closed)⟩
noncomputable def c1728M : Machine 4 := unpackMachine4 16110301217
noncomputable def c1728tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x6c52000e8740005ad628100003a494540548003a1d0000000ca04000524a28100000000600a9380001808a4e00006000002ad6281
noncomputable def c1728tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x1aab5acd40d6c956b356b5b255acd40002ad6b356b5b492acd40004956b356b6201d2494006d24ab35035b492acd4006c956b35
noncomputable def c1728tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 671566117) c1728tlll c1728tllr
noncomputable def c1728tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x6b5a3a4a2e40d6d24a8b96b5b492a2e40068e928b9035b6b5acd5ad6dad6b356b5aab5acd40005ad6b35001b6b5acd5ad680038b9
noncomputable def c1728tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xd6dad68b9035aab5a2e5ad6aad68b9001b6b5a2e5ad6c9568b96b5a01d22e4006c9568b9035b255a2e4006aad68b9
noncomputable def c1728tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 57579882681) c1728tlrl c1728tlrr
noncomputable def c1728tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 57624324917) c1728tll c1728tlr
noncomputable def c1728trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x3634929d680d8807474a6b6201d1d29ad880037526b6200012380028e9272a035a3a49515ad68e92545000a0001239ad88e9272a
noncomputable def c1728trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x1ad8dad675a6b62ab59d68002dad675a03636b59d68002aad675a000b2559d680d8c95675a6b632559d680d8aad675a
noncomputable def c1728trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1844908959578) c1728trll c1728trlr
noncomputable def c1728trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x35b4939b1c006c94e6c7035b2539b1dad6c94e6c700016b39a5c0d6806e6c76c520000e0c000524e6970000ab39a5dad6806e6c7
noncomputable def c1728trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x1ad6dace6c76b5aab39b1c006dace6c7035b6b39b1c006aace6c7001a3a39b1c0d68e8e6c76b5a3a39b1c0d6aace6c7
noncomputable def c1728trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1844372104903) c1728trrl c1728trrr
noncomputable def c1728tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22682796931) c1728trl c1728trr
noncomputable def c1728t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1844381051065) c1728tl c1728tr
noncomputable def c1728S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0xb5acab5a4ab00741d2549280018000), (unpackWindows 8 3 5 0x6b62d6b40d6800d6c5202a40028000), c1728t⟩
theorem c1728tlll_closed : every (GhostNGram.checkLocal c1728M c1728S 2) c1728tlll.values = true := by
  decide +kernel
theorem c1728tllr_closed : every (GhostNGram.checkLocal c1728M c1728S 2) c1728tllr.values = true := by
  decide +kernel
theorem c1728tll_closed : every (GhostNGram.checkLocal c1728M c1728S 2) c1728tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 671566117) c1728tlll c1728tllr (by decide +kernel) c1728tlll_closed c1728tllr_closed
theorem c1728tlrl_closed : every (GhostNGram.checkLocal c1728M c1728S 2) c1728tlrl.values = true := by
  decide +kernel
theorem c1728tlrr_closed : every (GhostNGram.checkLocal c1728M c1728S 2) c1728tlrr.values = true := by
  decide +kernel
theorem c1728tlr_closed : every (GhostNGram.checkLocal c1728M c1728S 2) c1728tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 57579882681) c1728tlrl c1728tlrr (by decide +kernel) c1728tlrl_closed c1728tlrr_closed
theorem c1728tl_closed : every (GhostNGram.checkLocal c1728M c1728S 2) c1728tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 57624324917) c1728tll c1728tlr (by decide +kernel) c1728tll_closed c1728tlr_closed
theorem c1728trll_closed : every (GhostNGram.checkLocal c1728M c1728S 2) c1728trll.values = true := by
  decide +kernel
theorem c1728trlr_closed : every (GhostNGram.checkLocal c1728M c1728S 2) c1728trlr.values = true := by
  decide +kernel
theorem c1728trl_closed : every (GhostNGram.checkLocal c1728M c1728S 2) c1728trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1844908959578) c1728trll c1728trlr (by decide +kernel) c1728trll_closed c1728trlr_closed
theorem c1728trrl_closed : every (GhostNGram.checkLocal c1728M c1728S 2) c1728trrl.values = true := by
  decide +kernel
theorem c1728trrr_closed : every (GhostNGram.checkLocal c1728M c1728S 2) c1728trrr.values = true := by
  decide +kernel
theorem c1728trr_closed : every (GhostNGram.checkLocal c1728M c1728S 2) c1728trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1844372104903) c1728trrl c1728trrr (by decide +kernel) c1728trrl_closed c1728trrr_closed
theorem c1728tr_closed : every (GhostNGram.checkLocal c1728M c1728S 2) c1728tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22682796931) c1728trl c1728trr (by decide +kernel) c1728trl_closed c1728trr_closed
theorem c1728t_closed : every (GhostNGram.checkLocal c1728M c1728S 2) c1728t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1844381051065) c1728tl c1728tr (by decide +kernel) c1728tl_closed c1728tr_closed
noncomputable def c1728 : VerifiedNonhalting4 := ⟨c1728M,
  GhostNGram.check_neverHalts c1728M c1728S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1728t_closed)⟩
noncomputable def c1729M : Machine 4 := unpackMachine4 18670301217
noncomputable def c1729tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfc3c0fcf03fcc3ff303c3c3fc303ccc3f030000c0f0303f0c3f330
noncomputable def c1729tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x330d03c3400f103034030dfffc000313cfc3f3f03ffc00c31
noncomputable def c1729tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261360) c1729tll c1729tlr
noncomputable def c1729trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcc083f023ff3430020f00833cd3cf343ccd0c334f0cd3f3343fcd
noncomputable def c1729trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f030fcf3330fcccff330f0ccfc330f0f830333c0cc3333
noncomputable def c1729tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12350) c1729trl c1729trr
noncomputable def c1729t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16141) c1729tl c1729tr
noncomputable def c1729S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c1729t⟩
theorem c1729tll_closed : every (GhostNGram.checkLocal c1729M c1729S 2) c1729tll.values = true := by
  decide +kernel
theorem c1729tlr_closed : every (GhostNGram.checkLocal c1729M c1729S 2) c1729tlr.values = true := by
  decide +kernel
theorem c1729tl_closed : every (GhostNGram.checkLocal c1729M c1729S 2) c1729tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261360) c1729tll c1729tlr (by decide +kernel) c1729tll_closed c1729tlr_closed
theorem c1729trl_closed : every (GhostNGram.checkLocal c1729M c1729S 2) c1729trl.values = true := by
  decide +kernel
theorem c1729trr_closed : every (GhostNGram.checkLocal c1729M c1729S 2) c1729trr.values = true := by
  decide +kernel
theorem c1729tr_closed : every (GhostNGram.checkLocal c1729M c1729S 2) c1729tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12350) c1729trl c1729trr (by decide +kernel) c1729trl_closed c1729trr_closed
theorem c1729t_closed : every (GhostNGram.checkLocal c1729M c1729S 2) c1729t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16141) c1729tl c1729tr (by decide +kernel) c1729tl_closed c1729tr_closed
noncomputable def c1729 : VerifiedNonhalting4 := ⟨c1729M,
  GhostNGram.check_neverHalts c1729M c1729S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1729t_closed)⟩
noncomputable def c1730M : Machine 4 := unpackMachine4 22510301217
noncomputable def c1730tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc0d0cc340031fcfc3fff0003c7ff30fc3c3fc30000c3f030fccc3fcf0
noncomputable def c1730tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xff33000fcfc330f0f8f0333cccc30020f008f3cd3c334fccd3ff34303e
noncomputable def c1730t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16141) c1730tl c1730tr
noncomputable def c1730S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c1730t⟩
theorem c1730tl_closed : every (GhostNGram.checkLocal c1730M c1730S 2) c1730tl.values = true := by
  decide +kernel
theorem c1730tr_closed : every (GhostNGram.checkLocal c1730M c1730S 2) c1730tr.values = true := by
  decide +kernel
theorem c1730t_closed : every (GhostNGram.checkLocal c1730M c1730S 2) c1730t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16141) c1730tl c1730tr (by decide +kernel) c1730tl_closed c1730tr_closed
noncomputable def c1730 : VerifiedNonhalting4 := ⟨c1730M,
  GhostNGram.check_neverHalts c1730M c1730S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1730t_closed)⟩
noncomputable def c1731M : Machine 4 := unpackMachine4 750621217
noncomputable def c1731tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c3c3f3303fcc3ff303f0c3fc30000c0f030fc0c0f330
noncomputable def c1731tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x30340031030c400f1fcfc0fff03f3c3fcf03cfc3fff0
noncomputable def c1731tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258288) c1731tll c1731tlr
noncomputable def c1731trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xff34fccd0cf34f3cd0c334f0cd0cc340f0d0fc343ccd
noncomputable def c1731trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3fcccf0333f0ccf3330fcc8303e0c0c83c320ccc83c3e
noncomputable def c1731tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65485) c1731trl c1731trr
noncomputable def c1731t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 781) c1731tl c1731tr
noncomputable def c1731S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c1731t⟩
theorem c1731tll_closed : every (GhostNGram.checkLocal c1731M c1731S 2) c1731tll.values = true := by
  decide +kernel
theorem c1731tlr_closed : every (GhostNGram.checkLocal c1731M c1731S 2) c1731tlr.values = true := by
  decide +kernel
theorem c1731tl_closed : every (GhostNGram.checkLocal c1731M c1731S 2) c1731tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258288) c1731tll c1731tlr (by decide +kernel) c1731tll_closed c1731tlr_closed
theorem c1731trl_closed : every (GhostNGram.checkLocal c1731M c1731S 2) c1731trl.values = true := by
  decide +kernel
theorem c1731trr_closed : every (GhostNGram.checkLocal c1731M c1731S 2) c1731trr.values = true := by
  decide +kernel
theorem c1731tr_closed : every (GhostNGram.checkLocal c1731M c1731S 2) c1731tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65485) c1731trl c1731trr (by decide +kernel) c1731trl_closed c1731trr_closed
theorem c1731t_closed : every (GhostNGram.checkLocal c1731M c1731S 2) c1731t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 781) c1731tl c1731tr (by decide +kernel) c1731tl_closed c1731tr_closed
noncomputable def c1731 : VerifiedNonhalting4 := ⟨c1731M,
  GhostNGram.check_neverHalts c1731M c1731S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1731t_closed)⟩
noncomputable def c1732M : Machine 4 := unpackMachine4 750781217
noncomputable def c1732tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x14751c540003a8e28100018b38a06719800050d994e0000a06719800028100000000600ad48000180394e0000a040000003281
noncomputable def c1732tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x2ce2aa3a934b38800aa4d8ce2002a934002aa8ea4d9c660551d14059d1d4745015a000f0940028078b3501660551d16719d1d4745
noncomputable def c1732tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 15820565) c1732tll c1732tlr
noncomputable def c1732trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x29ca0000e08059ba8e8d19c66ea3a34405980788d99c66002a344059aa8e8d1000aea3a934b38ba8ea4d8ce2ea3a936719aa8e8d1
noncomputable def c1732trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x15a000120e338d1d49ba000a3c5a6e8b3880039e28ce205526e8002d1d49ba000a0001a3a33880009aa2ce205526e8b38d1d49ba
noncomputable def c1732tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2418737677186) c1732trl c1732trr
noncomputable def c1732t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2420392913485) c1732tl c1732tr
noncomputable def c1732S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x781e2d47500aa3a8e551c00280018000), (unpackWindows 11 3 5 0x138cc059c6712ce202b66539ca78cca53940028000), c1732t⟩
theorem c1732tll_closed : every (GhostNGram.checkLocal c1732M c1732S 2) c1732tll.values = true := by
  decide +kernel
theorem c1732tlr_closed : every (GhostNGram.checkLocal c1732M c1732S 2) c1732tlr.values = true := by
  decide +kernel
theorem c1732tl_closed : every (GhostNGram.checkLocal c1732M c1732S 2) c1732tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 15820565) c1732tll c1732tlr (by decide +kernel) c1732tll_closed c1732tlr_closed
theorem c1732trl_closed : every (GhostNGram.checkLocal c1732M c1732S 2) c1732trl.values = true := by
  decide +kernel
theorem c1732trr_closed : every (GhostNGram.checkLocal c1732M c1732S 2) c1732trr.values = true := by
  decide +kernel
theorem c1732tr_closed : every (GhostNGram.checkLocal c1732M c1732S 2) c1732tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2418737677186) c1732trl c1732trr (by decide +kernel) c1732trl_closed c1732trr_closed
theorem c1732t_closed : every (GhostNGram.checkLocal c1732M c1732S 2) c1732t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2420392913485) c1732tl c1732tr (by decide +kernel) c1732tl_closed c1732tr_closed
noncomputable def c1732 : VerifiedNonhalting4 := ⟨c1732M,
  GhostNGram.check_neverHalts c1732M c1732S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1732t_closed)⟩
noncomputable def c1733M : Machine 4 := unpackMachine4 750941217
noncomputable def c1733tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x6b52000e4740028072825000107394540000e505150152000e47400039ca28100012828a05a93800018000000000600a9380001800000000ca0400039ce515
noncomputable def c1733tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x15b2839cd4ad6ca0e7352b5b0739cd5ad6c1ce735000b2839cd5ad6b9ce735000b0739cd4056b9ce7356b5a01ca094002b9ce7352b5ae739cd4056c1ce735
noncomputable def c1733tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 744774641701) c1733tll c1733tlr
noncomputable def c1733trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x6b5ae739ae8056c1ce6ba000a3941aa8056b9ce6ba2b5ae739ae9ad6800048e000ae739aa9ad68e50735015a3941cd4ad68e50735000a0001238002c1ce6aa
noncomputable def c1733trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x1520000e0dad480003836b5a01c9b08ad680036ca6b5a000db28ad68e506ba6b5a3941ae8ad6ca0e6ba6b5b0739ae8056ca0e6ba6b5b2839ae805680726c2
noncomputable def c1733tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 744843175610) c1733trl c1733trr
noncomputable def c1733t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1844363454261) c1733tl c1733tr
noncomputable def c1733S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x1c87284a0e839ce7380018000), (unpackWindows 7 3 5 0xd6b4ad680ad6b5202a40028000), c1733t⟩
theorem c1733tll_closed : every (GhostNGram.checkLocal c1733M c1733S 2) c1733tll.values = true := by
  decide +kernel
theorem c1733tlr_closed : every (GhostNGram.checkLocal c1733M c1733S 2) c1733tlr.values = true := by
  decide +kernel
theorem c1733tl_closed : every (GhostNGram.checkLocal c1733M c1733S 2) c1733tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 744774641701) c1733tll c1733tlr (by decide +kernel) c1733tll_closed c1733tlr_closed
theorem c1733trl_closed : every (GhostNGram.checkLocal c1733M c1733S 2) c1733trl.values = true := by
  decide +kernel
theorem c1733trr_closed : every (GhostNGram.checkLocal c1733M c1733S 2) c1733trr.values = true := by
  decide +kernel
theorem c1733tr_closed : every (GhostNGram.checkLocal c1733M c1733S 2) c1733tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 744843175610) c1733trl c1733trr (by decide +kernel) c1733trl_closed c1733trr_closed
theorem c1733t_closed : every (GhostNGram.checkLocal c1733M c1733S 2) c1733t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1844363454261) c1733tl c1733tr (by decide +kernel) c1733tl_closed c1733tr_closed
noncomputable def c1733 : VerifiedNonhalting4 := ⟨c1733M,
  GhostNGram.check_neverHalts c1733M c1733S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1733t_closed)⟩
noncomputable def c1734M : Machine 4 := unpackMachine4 751101217
noncomputable def c1734tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc0d0cc340031fcfc3fff0003c7ff30fc3c3fc30000c3f030fccc3fcf0
noncomputable def c1734tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3ccccff330f0f8f0333f0cc30320f0c8f3cd3c334fccd3ff34303e
noncomputable def c1734t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16141) c1734tl c1734tr
noncomputable def c1734S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c1734t⟩
theorem c1734tl_closed : every (GhostNGram.checkLocal c1734M c1734S 2) c1734tl.values = true := by
  decide +kernel
theorem c1734tr_closed : every (GhostNGram.checkLocal c1734M c1734S 2) c1734tr.values = true := by
  decide +kernel
theorem c1734t_closed : every (GhostNGram.checkLocal c1734M c1734S 2) c1734t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16141) c1734tl c1734tr (by decide +kernel) c1734tl_closed c1734tr_closed
noncomputable def c1734 : VerifiedNonhalting4 := ⟨c1734M,
  GhostNGram.check_neverHalts c1734M c1734S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1734t_closed)⟩
noncomputable def c1735M : Machine 4 := unpackMachine4 751421237
noncomputable def c1735tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x1abbc39a9c00001cd55c5000073557346aee3e6a701774000018000000000600ab380001806ace0000601abb800040c
noncomputable def c1735tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x3b001f27a00074f9ac545dd001f27a00070f9ac546aee3e69131abbc39a44c6aef3e69130007439ac54
noncomputable def c1735tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1837121513920) c1735tlll c1735tllr
noncomputable def c1735tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2ed58003e1d00003e6a0540558003e1d7356000f874000000328103b1a8727a17746a7c9e803b1a9f27a00007350281
noncomputable def c1735tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x5ddba8734b5776807cd2d039ba8734b4002807cd2d6aee3e4da85abbc3936a16aef3e4da840e6807cd2d
noncomputable def c1735tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1837038057121) c1735tlrl c1735tlrr
noncomputable def c1735tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1611797744104) c1735tll c1735tlr
noncomputable def c1735trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x1cd5f350e5d001d3e6a0d5abbcf9a8350001cd41ae4007439a8355ddba9f34b40070f9a8356aee3e6a0d5abbc39a835
noncomputable def c1735trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xa3e6ab08002800058e5dda000163800743936e17357cd4f976ed5f353e5d001c3e4db840074f936e1
noncomputable def c1735trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3218527817309) c1735trll c1735trlr
noncomputable def c1735trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xe6ea7c5ce5dda01f17380e6ea1c5ce5ddba871738006cf9aac2000b0e6ab08006c39aac2000b3e6ab080e6807c5ce
noncomputable def c1735trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xbb57cd4efceed5f350bf37357cd4efceed58003bf301560000e0eed580003837356000efcdcd5f350bf3
noncomputable def c1735trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1612469224910) c1735trrl c1735trrr
noncomputable def c1735tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1761192642) c1735trl c1735trr
noncomputable def c1735t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 61986032941) c1735tl c1735tr
noncomputable def c1735S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x353e6a1c00f93e6a1cd0f9ae6a7cd400018000), (unpackWindows 9 3 5 0x3577001cbbb40e6ddab735602ac0028000), c1735t⟩
theorem c1735tlll_closed : every (GhostNGram.checkLocal c1735M c1735S 2) c1735tlll.values = true := by
  decide +kernel
theorem c1735tllr_closed : every (GhostNGram.checkLocal c1735M c1735S 2) c1735tllr.values = true := by
  decide +kernel
theorem c1735tll_closed : every (GhostNGram.checkLocal c1735M c1735S 2) c1735tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1837121513920) c1735tlll c1735tllr (by decide +kernel) c1735tlll_closed c1735tllr_closed
theorem c1735tlrl_closed : every (GhostNGram.checkLocal c1735M c1735S 2) c1735tlrl.values = true := by
  decide +kernel
theorem c1735tlrr_closed : every (GhostNGram.checkLocal c1735M c1735S 2) c1735tlrr.values = true := by
  decide +kernel
theorem c1735tlr_closed : every (GhostNGram.checkLocal c1735M c1735S 2) c1735tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1837038057121) c1735tlrl c1735tlrr (by decide +kernel) c1735tlrl_closed c1735tlrr_closed
theorem c1735tl_closed : every (GhostNGram.checkLocal c1735M c1735S 2) c1735tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1611797744104) c1735tll c1735tlr (by decide +kernel) c1735tll_closed c1735tlr_closed
theorem c1735trll_closed : every (GhostNGram.checkLocal c1735M c1735S 2) c1735trll.values = true := by
  decide +kernel
theorem c1735trlr_closed : every (GhostNGram.checkLocal c1735M c1735S 2) c1735trlr.values = true := by
  decide +kernel
theorem c1735trl_closed : every (GhostNGram.checkLocal c1735M c1735S 2) c1735trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3218527817309) c1735trll c1735trlr (by decide +kernel) c1735trll_closed c1735trlr_closed
theorem c1735trrl_closed : every (GhostNGram.checkLocal c1735M c1735S 2) c1735trrl.values = true := by
  decide +kernel
theorem c1735trrr_closed : every (GhostNGram.checkLocal c1735M c1735S 2) c1735trrr.values = true := by
  decide +kernel
theorem c1735trr_closed : every (GhostNGram.checkLocal c1735M c1735S 2) c1735trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1612469224910) c1735trrl c1735trrr (by decide +kernel) c1735trrl_closed c1735trrr_closed
theorem c1735tr_closed : every (GhostNGram.checkLocal c1735M c1735S 2) c1735tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1761192642) c1735trl c1735trr (by decide +kernel) c1735trl_closed c1735trr_closed
theorem c1735t_closed : every (GhostNGram.checkLocal c1735M c1735S 2) c1735t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 61986032941) c1735tl c1735tr (by decide +kernel) c1735tl_closed c1735tr_closed
noncomputable def c1735 : VerifiedNonhalting4 := ⟨c1735M,
  GhostNGram.check_neverHalts c1735M c1735S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1735t_closed)⟩
noncomputable def c1736M : Machine 4 := unpackMachine4 751421277
noncomputable def c1736tll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 15 0x1275b0000d78049d6d78194911275b0000ca5c49d6cf8194911275b0e06524400000f819491000005e06524449d6c00073ca1275b00000a0c0000207994850a349000003000000000000c0053490000030029d2400000c01275b0001ca3c
noncomputable def c1736tlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 15 0x49d0035e06d0127401cf81b5b49d0073e06d00001781e452400003e07914949d6cf81e4525275b5e0791490001400e078d5b29d0000e02549d6c381e44a4014d0000e025000020794140400000e0794156ca3400038095d6ca00381e35
noncomputable def c1736tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 50433) c1736tll c1736tlr
noncomputable def c1736trl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 15 0x120d781d660004873e07599d6d21cf81d6600048381e7599d6ca00001d1e00014381e6549d6d200381d660001400003439d6d20d781e7575b2800001c09d6d21cf81e7575b2800e079d400121cf81e750004835e079d5d6ca00000d0e
noncomputable def c1736trr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 14 0x127400d76e0db49d0035db830127401cf6e0c049d00381b7b6d27400036e0db49d0073db836ca340000240dd6d10d78197a005340000240dd6d11cf8197a75b4400e065e800111cf8197a0004435e065e9b29d00000903
noncomputable def c1736tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 517672634162534) c1736trl c1736trr
noncomputable def c1736t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 480061383106669) c1736tl c1736tr
noncomputable def c1736S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 6 0x35e01cf8000e00e07800d70073c00070000c0000), (unpackWindows 11 3 6 0x1b49d01275b29d49d6dd6d200049b28d00535d6ca000140000), c1736t⟩
theorem c1736tll_closed : every (GhostNGram.checkLocal c1736M c1736S 2) c1736tll.values = true := by
  decide +kernel
theorem c1736tlr_closed : every (GhostNGram.checkLocal c1736M c1736S 2) c1736tlr.values = true := by
  decide +kernel
theorem c1736tl_closed : every (GhostNGram.checkLocal c1736M c1736S 2) c1736tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 50433) c1736tll c1736tlr (by decide +kernel) c1736tll_closed c1736tlr_closed
theorem c1736trl_closed : every (GhostNGram.checkLocal c1736M c1736S 2) c1736trl.values = true := by
  decide +kernel
theorem c1736trr_closed : every (GhostNGram.checkLocal c1736M c1736S 2) c1736trr.values = true := by
  decide +kernel
theorem c1736tr_closed : every (GhostNGram.checkLocal c1736M c1736S 2) c1736tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 517672634162534) c1736trl c1736trr (by decide +kernel) c1736trl_closed c1736trr_closed
theorem c1736t_closed : every (GhostNGram.checkLocal c1736M c1736S 2) c1736t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 480061383106669) c1736tl c1736tr (by decide +kernel) c1736tl_closed c1736tr_closed
noncomputable def c1736 : VerifiedNonhalting4 := ⟨c1736M,
  GhostNGram.check_neverHalts c1736M c1736S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1736t_closed)⟩
noncomputable def c1737M : Machine 4 := unpackMachine4 751421337
noncomputable def c1737tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3033ff00033f3000c3c300cc3cf0
noncomputable def c1737tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3403103c7ccc3c33f0c0333fcc
noncomputable def c1737tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15372) c1737tll c1737tlr
noncomputable def c1737tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffcff33f3ccf3e3cc8c3ef0cffcdf334fcdfc37c0d0c34f0d3334c32
noncomputable def c1737t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c1737tl c1737tr
noncomputable def c1737S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1737t⟩
theorem c1737tll_closed : every (GhostNGram.checkLocal c1737M c1737S 1) c1737tll.values = true := by
  decide +kernel
theorem c1737tlr_closed : every (GhostNGram.checkLocal c1737M c1737S 1) c1737tlr.values = true := by
  decide +kernel
theorem c1737tl_closed : every (GhostNGram.checkLocal c1737M c1737S 1) c1737tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15372) c1737tll c1737tlr (by decide +kernel) c1737tll_closed c1737tlr_closed
theorem c1737tr_closed : every (GhostNGram.checkLocal c1737M c1737S 1) c1737tr.values = true := by
  decide +kernel
theorem c1737t_closed : every (GhostNGram.checkLocal c1737M c1737S 1) c1737t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c1737tl c1737tr (by decide +kernel) c1737tl_closed c1737tr_closed
noncomputable def c1737 : VerifiedNonhalting4 := ⟨c1737M,
  GhostNGram.check_neverHalts c1737M c1737S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1737t_closed)⟩
noncomputable def c1738M : Machine 4 := unpackMachine4 751421397
noncomputable def c1738tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3fcf00c3c3f0f00f3c3f330000c3f030ff0c3ff30
noncomputable def c1738tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc0d000c40f31003c400ccfcfc03ff0fffc00fcc
noncomputable def c1738tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13296) c1738tll c1738tlr
noncomputable def c1738trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c3203f34ffcd0c0c803cd0fc34f0cd3f334f3cd
noncomputable def c1738trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xff3300cccf33303cccf0330ffc8303e0f0f8fc33
noncomputable def c1738tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13298) c1738trl c1738trr
noncomputable def c1738t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13069) c1738tl c1738tr
noncomputable def c1738S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c1738t⟩
theorem c1738tll_closed : every (GhostNGram.checkLocal c1738M c1738S 2) c1738tll.values = true := by
  decide +kernel
theorem c1738tlr_closed : every (GhostNGram.checkLocal c1738M c1738S 2) c1738tlr.values = true := by
  decide +kernel
theorem c1738tl_closed : every (GhostNGram.checkLocal c1738M c1738S 2) c1738tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13296) c1738tll c1738tlr (by decide +kernel) c1738tll_closed c1738tlr_closed
theorem c1738trl_closed : every (GhostNGram.checkLocal c1738M c1738S 2) c1738trl.values = true := by
  decide +kernel
theorem c1738trr_closed : every (GhostNGram.checkLocal c1738M c1738S 2) c1738trr.values = true := by
  decide +kernel
theorem c1738tr_closed : every (GhostNGram.checkLocal c1738M c1738S 2) c1738tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13298) c1738trl c1738trr (by decide +kernel) c1738trl_closed c1738trr_closed
theorem c1738t_closed : every (GhostNGram.checkLocal c1738M c1738S 2) c1738t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13069) c1738tl c1738tr (by decide +kernel) c1738tl_closed c1738tr_closed
noncomputable def c1738 : VerifiedNonhalting4 := ⟨c1738M,
  GhostNGram.check_neverHalts c1738M c1738S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1738t_closed)⟩
noncomputable def c1739M : Machine 4 := unpackMachine4 751421477
noncomputable def c1739tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf10303400fcfcfc3fff0000c7ff30fc3c3fc30000c3f030fccc3fcf0
noncomputable def c1739tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf3333fcccf0330c0f83c3e3f0ccffcd0c0c8fccd0fc34f0cd3cf343c32
noncomputable def c1739t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13069) c1739tl c1739tr
noncomputable def c1739S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c1739t⟩
theorem c1739tl_closed : every (GhostNGram.checkLocal c1739M c1739S 2) c1739tl.values = true := by
  decide +kernel
theorem c1739tr_closed : every (GhostNGram.checkLocal c1739M c1739S 2) c1739tr.values = true := by
  decide +kernel
theorem c1739t_closed : every (GhostNGram.checkLocal c1739M c1739S 2) c1739t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13069) c1739tl c1739tr (by decide +kernel) c1739tl_closed c1739tr_closed
noncomputable def c1739 : VerifiedNonhalting4 := ⟨c1739M,
  GhostNGram.check_neverHalts c1739M c1739S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1739t_closed)⟩
noncomputable def c1740M : Machine 4 := unpackMachine4 3311741217
noncomputable def c1740tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x11b00078968d8a0000e08002800068e8da2002bb640568003d25000a01eb0d411b007a9e1b46c000143400000032810001ac38a0631b000028100000000600ad48000180b46c0000a040000f58715
noncomputable def c1740tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x8da2000ed5c0088f58b578da20002c7e36880158f6015a000120ed188000b57b46c01d633811b00758ce8c6c01d633ad1e8000aaab46c001e2580006b15896000a3d62aea3698003aea
noncomputable def c1740t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2412429473942) c1740tl c1740tr
noncomputable def c1740S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0xf43d600018000), (unpackWindows 9 3 5 0x5a368c6c08da368da31002202b40028000), c1740t⟩
theorem c1740tl_closed : every (GhostNGram.checkLocal c1740M c1740S 2) c1740tl.values = true := by
  decide +kernel
theorem c1740tr_closed : every (GhostNGram.checkLocal c1740M c1740S 2) c1740tr.values = true := by
  decide +kernel
theorem c1740t_closed : every (GhostNGram.checkLocal c1740M c1740S 2) c1740t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2412429473942) c1740tl c1740tr (by decide +kernel) c1740tl_closed c1740tr_closed
noncomputable def c1740 : VerifiedNonhalting4 := ⟨c1740M,
  GhostNGram.check_neverHalts c1740M c1740S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1740t_closed)⟩
noncomputable def c1741M : Machine 4 := unpackMachine4 5871741217
noncomputable def c1741tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x7bec01ebaa40fb007aea953ec01ebaa4002807ac25b294000f475f650003d1d7d9401ebaa40000f586150000000ca040006b0c281b28e000060000000001802a4e00006014a380001807daa000e3a00548003d1d
noncomputable def c1741tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x2cae80039ea0001ac4de580028f589b27d9e38ebb65ef78e3aed9b3de38ebb64002800048e03de38ebb640078e3aed9b29e38ebb65efb0071d5503ec01c75554fb0071d55b3ec01c75554f78e3aed9
noncomputable def c1741tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3091034779305) c1741tll c1741tlr
noncomputable def c1741trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x2cf78e337f653de38cdfd9ef78e337f6b29e38cdfdacfb00737f6001e38cdfd80f78e337f653ec01cdfd9f6500737f603ec01cdfd9efe80719ea03fa01c67a94fe80719eab3fa01c67a9efb00737f6
noncomputable def c1741trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0xfb007aae3b3de01c6d3c0078f58b4f53de01c6d3df678003b4f03de01c6d3def78071b4f7bec000d51d4fb000050fb3ec000143df65000038301520000e0eca500003837d94000143eca78003b4f
noncomputable def c1741tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2158101739510) c1741trl c1741trr
noncomputable def c1741t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2159965911530) c1741tl c1741tr
noncomputable def c1741S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x7a1eb001c40018000), (unpackWindows 16 3 5 0xb3ecf7d94fb01f67d9f67bdef7a9ef03df653c007becab29402a40028000), c1741t⟩
theorem c1741tll_closed : every (GhostNGram.checkLocal c1741M c1741S 2) c1741tll.values = true := by
  decide +kernel
theorem c1741tlr_closed : every (GhostNGram.checkLocal c1741M c1741S 2) c1741tlr.values = true := by
  decide +kernel
theorem c1741tl_closed : every (GhostNGram.checkLocal c1741M c1741S 2) c1741tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3091034779305) c1741tll c1741tlr (by decide +kernel) c1741tll_closed c1741tlr_closed
theorem c1741trl_closed : every (GhostNGram.checkLocal c1741M c1741S 2) c1741trl.values = true := by
  decide +kernel
theorem c1741trr_closed : every (GhostNGram.checkLocal c1741M c1741S 2) c1741trr.values = true := by
  decide +kernel
theorem c1741tr_closed : every (GhostNGram.checkLocal c1741M c1741S 2) c1741tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2158101739510) c1741trl c1741trr (by decide +kernel) c1741trl_closed c1741trr_closed
theorem c1741t_closed : every (GhostNGram.checkLocal c1741M c1741S 2) c1741t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2159965911530) c1741tl c1741tr (by decide +kernel) c1741tl_closed c1741tr_closed
noncomputable def c1741 : VerifiedNonhalting4 := ⟨c1741M,
  GhostNGram.check_neverHalts c1741M c1741S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1741t_closed)⟩
noncomputable def c1742M : Machine 4 := unpackMachine4 10991741217
noncomputable def c1742tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xfcf0ff3c0f0f03fcc3ff30fc3c3fc303ccc3f030000c0f0303f0c3f330
noncomputable def c1742tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x30cd3c3340f0d00c34330d0fc340c31003c7fff0fcfc0fff0000c40c0d
noncomputable def c1742tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62448) c1742tll c1742tlr
noncomputable def c1742trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc3e0f0f8003e0ccc83f320c0f8ffcd0c0c8f3cd3f33433cd0ff343c32
noncomputable def c1742trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x330f0fc3c300f0fcccff330f03cfc330ccccf033033f830330f0ccf333
noncomputable def c1742tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 254) c1742trl c1742trr
noncomputable def c1742t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15565) c1742tl c1742tr
noncomputable def c1742S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c1742t⟩
theorem c1742tll_closed : every (GhostNGram.checkLocal c1742M c1742S 2) c1742tll.values = true := by
  decide +kernel
theorem c1742tlr_closed : every (GhostNGram.checkLocal c1742M c1742S 2) c1742tlr.values = true := by
  decide +kernel
theorem c1742tl_closed : every (GhostNGram.checkLocal c1742M c1742S 2) c1742tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62448) c1742tll c1742tlr (by decide +kernel) c1742tll_closed c1742tlr_closed
theorem c1742trl_closed : every (GhostNGram.checkLocal c1742M c1742S 2) c1742trl.values = true := by
  decide +kernel
theorem c1742trr_closed : every (GhostNGram.checkLocal c1742M c1742S 2) c1742trr.values = true := by
  decide +kernel
theorem c1742tr_closed : every (GhostNGram.checkLocal c1742M c1742S 2) c1742tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 254) c1742trl c1742trr (by decide +kernel) c1742trl_closed c1742trr_closed
theorem c1742t_closed : every (GhostNGram.checkLocal c1742M c1742S 2) c1742t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15565) c1742tl c1742tr (by decide +kernel) c1742tl_closed c1742tr_closed
noncomputable def c1742 : VerifiedNonhalting4 := ⟨c1742M,
  GhostNGram.check_neverHalts c1742M c1742S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1742t_closed)⟩
noncomputable def c1743M : Machine 4 := unpackMachine4 14831741217
noncomputable def c1743tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfc3c0fcf03fcc3ff303c3c3fc303ccc3f030000c0f0303f0c3f330
noncomputable def c1743tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x330d03c3400f103034030dfffc000313cfc3f3f03ffc00c31
noncomputable def c1743tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261360) c1743tll c1743tlr
noncomputable def c1743trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xccc83f323ff3430320f0c833cd3cf343ccd0c334f0cd3f3343fcd
noncomputable def c1743trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x333f0fcfcff330c0fc3c3f3c0ccfc330f0f800fe033f8f333
noncomputable def c1743tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12350) c1743trl c1743trr
noncomputable def c1743t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16141) c1743tl c1743tr
noncomputable def c1743S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c1743t⟩
theorem c1743tll_closed : every (GhostNGram.checkLocal c1743M c1743S 2) c1743tll.values = true := by
  decide +kernel
theorem c1743tlr_closed : every (GhostNGram.checkLocal c1743M c1743S 2) c1743tlr.values = true := by
  decide +kernel
theorem c1743tl_closed : every (GhostNGram.checkLocal c1743M c1743S 2) c1743tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261360) c1743tll c1743tlr (by decide +kernel) c1743tll_closed c1743tlr_closed
theorem c1743trl_closed : every (GhostNGram.checkLocal c1743M c1743S 2) c1743trl.values = true := by
  decide +kernel
theorem c1743trr_closed : every (GhostNGram.checkLocal c1743M c1743S 2) c1743trr.values = true := by
  decide +kernel
theorem c1743tr_closed : every (GhostNGram.checkLocal c1743M c1743S 2) c1743tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12350) c1743trl c1743trr (by decide +kernel) c1743trl_closed c1743trr_closed
theorem c1743t_closed : every (GhostNGram.checkLocal c1743M c1743S 2) c1743t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16141) c1743tl c1743tr (by decide +kernel) c1743tl_closed c1743tr_closed
noncomputable def c1743 : VerifiedNonhalting4 := ⟨c1743M,
  GhostNGram.check_neverHalts c1743M c1743S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1743t_closed)⟩
noncomputable def c1744M : Machine 4 := unpackMachine4 16111741217
noncomputable def c1744tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x2f1b815cc450001cc73114002807ac3500003d61c540568003d25046e05731140006b0e28100018e60a06f1b800028100000000600ad480001800000000ca06f1b800050d
noncomputable def c1744tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x2f1be3989f18dca0000e0af1bab989f1bc6e002a7c411bab989f1046f8e627c4008e398e5d8de38e63974008ab98e5dbc6fcc73116378800ae5d8de2ae6397411b807a9e1
noncomputable def c1744tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 76222155845) c1744tll c1744tlr
noncomputable def c1744trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x2f1bab958ce046f8e5633af1b80758cebc6e005633811b80758ce046eae5633a3798000aaa000a3d62ae80006b15896046e001e25af1b800789600018e5625811b80158ce
noncomputable def c1744trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x23cc72f5e378f31cbd78de2000ef5c0088f58bd78de20572f5c05680004838de20002e7e379f31cae28de60572b88002f31cae28de6000ebaa3788000bd7
noncomputable def c1744tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3237301803214) c1744trl c1744trr
noncomputable def c1744t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 671090318) c1744tl c1744tr
noncomputable def c1744S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x731c02b801eb1cc2b981eb000280018000), (unpackWindows 7 3 5 0x178dc11bc6f1002202b40028000), c1744t⟩
theorem c1744tll_closed : every (GhostNGram.checkLocal c1744M c1744S 2) c1744tll.values = true := by
  decide +kernel
theorem c1744tlr_closed : every (GhostNGram.checkLocal c1744M c1744S 2) c1744tlr.values = true := by
  decide +kernel
theorem c1744tl_closed : every (GhostNGram.checkLocal c1744M c1744S 2) c1744tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 76222155845) c1744tll c1744tlr (by decide +kernel) c1744tll_closed c1744tlr_closed
theorem c1744trl_closed : every (GhostNGram.checkLocal c1744M c1744S 2) c1744trl.values = true := by
  decide +kernel
theorem c1744trr_closed : every (GhostNGram.checkLocal c1744M c1744S 2) c1744trr.values = true := by
  decide +kernel
theorem c1744tr_closed : every (GhostNGram.checkLocal c1744M c1744S 2) c1744tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3237301803214) c1744trl c1744trr (by decide +kernel) c1744trl_closed c1744trr_closed
theorem c1744t_closed : every (GhostNGram.checkLocal c1744M c1744S 2) c1744t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 671090318) c1744tl c1744tr (by decide +kernel) c1744tl_closed c1744tr_closed
noncomputable def c1744 : VerifiedNonhalting4 := ⟨c1744M,
  GhostNGram.check_neverHalts c1744M c1744S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1744t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part178
