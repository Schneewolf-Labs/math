import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part137
noncomputable def c167M : Machine 4 := unpackMachine4 20485435457
noncomputable def c167tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf3f000fc0c3f0f0fc0c0f0000c30030f00c3c0f0
noncomputable def c167tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf0ff3c03cf03f0fff003fc0cff0f3fc3fff0
noncomputable def c167tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259056) c167tlll c167tllr
noncomputable def c167tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c30400c1f0307fffcf3ff03ffc3fff33001
noncomputable def c167tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcc0f4ffc1fff040fc10cf04f3c1fcf043fc1
noncomputable def c167tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258241) c167tlrl c167tlrr
noncomputable def c167tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4092) c167tll c167tlr
noncomputable def c167trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x332cfff4fffdffff7f3fd0cff733fd3cff43ffd
noncomputable def c167trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c0383ff2f003bf0f2fccc80f320c3c833f2
noncomputable def c167trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62258) c167trll c167trlr
noncomputable def c167trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c338ff0effc380f0e0cc38f30efcc383f0e
noncomputable def c167trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xffffc3fff3fffc0fff3ff3bc0fff0fffcfff
noncomputable def c167trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62414) c167trrl c167trrr
noncomputable def c167tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258062) c167trl c167trr
noncomputable def c167t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209149) c167tl c167tr
noncomputable def c167S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 5 3 2 0x3f3c3f00), c167t⟩
theorem c167tlll_closed : every (GhostNGram.checkLocal c167M c167S 2) c167tlll.values = true := by
  decide +kernel
theorem c167tllr_closed : every (GhostNGram.checkLocal c167M c167S 2) c167tllr.values = true := by
  decide +kernel
theorem c167tll_closed : every (GhostNGram.checkLocal c167M c167S 2) c167tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259056) c167tlll c167tllr (by decide +kernel) c167tlll_closed c167tllr_closed
theorem c167tlrl_closed : every (GhostNGram.checkLocal c167M c167S 2) c167tlrl.values = true := by
  decide +kernel
theorem c167tlrr_closed : every (GhostNGram.checkLocal c167M c167S 2) c167tlrr.values = true := by
  decide +kernel
theorem c167tlr_closed : every (GhostNGram.checkLocal c167M c167S 2) c167tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258241) c167tlrl c167tlrr (by decide +kernel) c167tlrl_closed c167tlrr_closed
theorem c167tl_closed : every (GhostNGram.checkLocal c167M c167S 2) c167tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4092) c167tll c167tlr (by decide +kernel) c167tll_closed c167tlr_closed
theorem c167trll_closed : every (GhostNGram.checkLocal c167M c167S 2) c167trll.values = true := by
  decide +kernel
theorem c167trlr_closed : every (GhostNGram.checkLocal c167M c167S 2) c167trlr.values = true := by
  decide +kernel
theorem c167trl_closed : every (GhostNGram.checkLocal c167M c167S 2) c167trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62258) c167trll c167trlr (by decide +kernel) c167trll_closed c167trlr_closed
theorem c167trrl_closed : every (GhostNGram.checkLocal c167M c167S 2) c167trrl.values = true := by
  decide +kernel
theorem c167trrr_closed : every (GhostNGram.checkLocal c167M c167S 2) c167trrr.values = true := by
  decide +kernel
theorem c167trr_closed : every (GhostNGram.checkLocal c167M c167S 2) c167trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62414) c167trrl c167trrr (by decide +kernel) c167trrl_closed c167trrr_closed
theorem c167tr_closed : every (GhostNGram.checkLocal c167M c167S 2) c167tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258062) c167trl c167trr (by decide +kernel) c167trl_closed c167trr_closed
theorem c167t_closed : every (GhostNGram.checkLocal c167M c167S 2) c167t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209149) c167tl c167tr (by decide +kernel) c167tl_closed c167tr_closed
noncomputable def c167 : VerifiedNonhalting4 := ⟨c167M,
  GhostNGram.check_neverHalts c167M c167S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c167t_closed)⟩
noncomputable def c168M : Machine 4 := unpackMachine4 21765435457
noncomputable def c168tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x300703cc3f33fcc3c03f000c303003c33f0
noncomputable def c168tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ff7fc130f4cfd0f073c1c304cc1f304fc1
noncomputable def c168tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c168tll c168tlr
noncomputable def c168trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf03bff2003b00e33cbcf2ccc8f32fcc8ff2
noncomputable def c168trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33ff03ff0ff0fffccecc38f0efc3bfce
noncomputable def c168tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 782) c168trl c168trr
noncomputable def c168t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c168tl c168tr
noncomputable def c168S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c168t⟩
theorem c168tll_closed : every (GhostNGram.checkLocal c168M c168S 1) c168tll.values = true := by
  decide +kernel
theorem c168tlr_closed : every (GhostNGram.checkLocal c168M c168S 1) c168tlr.values = true := by
  decide +kernel
theorem c168tl_closed : every (GhostNGram.checkLocal c168M c168S 1) c168tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c168tll c168tlr (by decide +kernel) c168tll_closed c168tlr_closed
theorem c168trl_closed : every (GhostNGram.checkLocal c168M c168S 1) c168trl.values = true := by
  decide +kernel
theorem c168trr_closed : every (GhostNGram.checkLocal c168M c168S 1) c168trr.values = true := by
  decide +kernel
theorem c168tr_closed : every (GhostNGram.checkLocal c168M c168S 1) c168tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 782) c168trl c168trr (by decide +kernel) c168trl_closed c168trr_closed
theorem c168t_closed : every (GhostNGram.checkLocal c168M c168S 1) c168t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c168tl c168tr (by decide +kernel) c168tl_closed c168tr_closed
noncomputable def c168 : VerifiedNonhalting4 := ⟨c168M,
  GhostNGram.check_neverHalts c168M c168S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c168t_closed)⟩
noncomputable def c169M : Machine 4 := unpackMachine4 1413283497
noncomputable def c169tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33fccfc303cc3f30f000c303003c03f0
noncomputable def c169tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc32cf04fc1ff07cc103070c133043c1
noncomputable def c169tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12289) c169tll c169tlr
noncomputable def c169trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0ef3c8ff2ffcbf320ccb3323cc8cf2
noncomputable def c169trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcf300cc0f333fccecc38f0efc3bfce
noncomputable def c169tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 782) c169trl c169trr
noncomputable def c169t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c169tl c169tr
noncomputable def c169S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c169t⟩
theorem c169tll_closed : every (GhostNGram.checkLocal c169M c169S 1) c169tll.values = true := by
  decide +kernel
theorem c169tlr_closed : every (GhostNGram.checkLocal c169M c169S 1) c169tlr.values = true := by
  decide +kernel
theorem c169tl_closed : every (GhostNGram.checkLocal c169M c169S 1) c169tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12289) c169tll c169tlr (by decide +kernel) c169tll_closed c169tlr_closed
theorem c169trl_closed : every (GhostNGram.checkLocal c169M c169S 1) c169trl.values = true := by
  decide +kernel
theorem c169trr_closed : every (GhostNGram.checkLocal c169M c169S 1) c169trr.values = true := by
  decide +kernel
theorem c169tr_closed : every (GhostNGram.checkLocal c169M c169S 1) c169tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 782) c169trl c169trr (by decide +kernel) c169trl_closed c169trr_closed
theorem c169t_closed : every (GhostNGram.checkLocal c169M c169S 1) c169t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c169tl c169tr (by decide +kernel) c169tl_closed c169tr_closed
noncomputable def c169 : VerifiedNonhalting4 := ⟨c169M,
  GhostNGram.check_neverHalts c169M c169S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c169t_closed)⟩
noncomputable def c170M : Machine 4 := unpackMachine4 2053283497
noncomputable def c170tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33fccfc303cc3f30f000c303003c03f0
noncomputable def c170tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x332cf04fc1ff07cc103070c133043c1
noncomputable def c170tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15361) c170tll c170tlr
noncomputable def c170trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30effc8c0ef03bcf23ccbf3233c8ff2
noncomputable def c170trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f3cc0f333ffce3c3bf0ef338c33
noncomputable def c170tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13070) c170trl c170trr
noncomputable def c170t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c170tl c170tr
noncomputable def c170S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c170t⟩
theorem c170tll_closed : every (GhostNGram.checkLocal c170M c170S 1) c170tll.values = true := by
  decide +kernel
theorem c170tlr_closed : every (GhostNGram.checkLocal c170M c170S 1) c170tlr.values = true := by
  decide +kernel
theorem c170tl_closed : every (GhostNGram.checkLocal c170M c170S 1) c170tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15361) c170tll c170tlr (by decide +kernel) c170tll_closed c170tlr_closed
theorem c170trl_closed : every (GhostNGram.checkLocal c170M c170S 1) c170trl.values = true := by
  decide +kernel
theorem c170trr_closed : every (GhostNGram.checkLocal c170M c170S 1) c170trr.values = true := by
  decide +kernel
theorem c170tr_closed : every (GhostNGram.checkLocal c170M c170S 1) c170tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13070) c170trl c170trr (by decide +kernel) c170trl_closed c170trr_closed
theorem c170t_closed : every (GhostNGram.checkLocal c170M c170S 1) c170t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c170tl c170tr (by decide +kernel) c170tl_closed c170tr_closed
noncomputable def c170 : VerifiedNonhalting4 := ⟨c170M,
  GhostNGram.check_neverHalts c170M c170S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c170t_closed)⟩
noncomputable def c171M : Machine 4 := unpackMachine4 2565283497
noncomputable def c171tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x39ce0000e0a273800038201e2000e8a4003806fa49000037be924009006f7d052580000804f1500034bc00000000600f15000018001e4000df400000003201
noncomputable def c171tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xe37be34a2a4800060f8a920012ec8078806f53e000e01d251949b8000892000e000e2480003df43824de20000e08000006438201e200014380000df491e
noncomputable def c171t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3235049898882) c171tl c171tr
noncomputable def c171S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x1bde01bc0018000), (unpackWindows 10 3 5 0x149ba6f101e278aa2a4de2789ce739c0038000), c171t⟩
theorem c171tl_closed : every (GhostNGram.checkLocal c171M c171S 2) c171tl.values = true := by
  decide +kernel
theorem c171tr_closed : every (GhostNGram.checkLocal c171M c171S 2) c171tr.values = true := by
  decide +kernel
theorem c171t_closed : every (GhostNGram.checkLocal c171M c171S 2) c171t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3235049898882) c171tl c171tr (by decide +kernel) c171tl_closed c171tr_closed
noncomputable def c171 : VerifiedNonhalting4 := ⟨c171M,
  GhostNGram.check_neverHalts c171M c171S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c171t_closed)⟩
noncomputable def c172M : Machine 4 := unpackMachine4 3845283497
noncomputable def c172tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xe73800038261ce0000e080788003a29000e01be9240000defa4901e4000df40009006f7d000000000600f1500001803c54000d2f00000003201
noncomputable def c172tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x8a92000183c078806f53e000e01d25180038def8d201e20001438003800389252580000e0800000643820000f7d0e080000df491e
noncomputable def c172t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1289429713794) c172tl c172tr
noncomputable def c172S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x1bde01bc0018000), (unpackWindows 9 3 5 0xf1525878aa2a4a58761ce739c0038000), c172t⟩
theorem c172tl_closed : every (GhostNGram.checkLocal c172M c172S 2) c172tl.values = true := by
  decide +kernel
theorem c172tr_closed : every (GhostNGram.checkLocal c172M c172S 2) c172tr.values = true := by
  decide +kernel
theorem c172t_closed : every (GhostNGram.checkLocal c172M c172S 2) c172t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1289429713794) c172tl c172tr (by decide +kernel) c172tl_closed c172tr_closed
noncomputable def c172 : VerifiedNonhalting4 := ⟨c172M,
  GhostNGram.check_neverHalts c172M c172S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c172t_closed)⟩
noncomputable def c173M : Machine 4 := unpackMachine4 5253283497
noncomputable def c173tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0040c1c3f33fc00043f0cfc00f000c3030c3c303c
noncomputable def c173tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xccb332c0c8c32f0c8fc1ff043c13307cc1cf04032
noncomputable def c173tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12481) c173tll c173tlr
noncomputable def c173trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf33bfcecc38f0efc3bff2f03bcf2fcc8cf23fc830e
noncomputable def c173trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33cf3f3f0cf333c3cfc03cc0fc00cc03003c0cf
noncomputable def c173tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3) c173trl c173trr
noncomputable def c173t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c173tl c173tr
noncomputable def c173S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c173t⟩
theorem c173tll_closed : every (GhostNGram.checkLocal c173M c173S 1) c173tll.values = true := by
  decide +kernel
theorem c173tlr_closed : every (GhostNGram.checkLocal c173M c173S 1) c173tlr.values = true := by
  decide +kernel
theorem c173tl_closed : every (GhostNGram.checkLocal c173M c173S 1) c173tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12481) c173tll c173tlr (by decide +kernel) c173tll_closed c173tlr_closed
theorem c173trl_closed : every (GhostNGram.checkLocal c173M c173S 1) c173trl.values = true := by
  decide +kernel
theorem c173trr_closed : every (GhostNGram.checkLocal c173M c173S 1) c173trr.values = true := by
  decide +kernel
theorem c173tr_closed : every (GhostNGram.checkLocal c173M c173S 1) c173tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3) c173trl c173trr (by decide +kernel) c173trl_closed c173trr_closed
theorem c173t_closed : every (GhostNGram.checkLocal c173M c173S 1) c173t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c173tl c173tr (by decide +kernel) c173tl_closed c173tr_closed
noncomputable def c173 : VerifiedNonhalting4 := ⟨c173M,
  GhostNGram.check_neverHalts c173M c173S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c173t_closed)⟩
noncomputable def c174M : Machine 4 := unpackMachine4 5573283497
noncomputable def c174tlll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 13 0x160034d3600005834d34d80754c00074b4c1d531d4d32d30754c01d4cb4c0075800034d80754c0034cb4c1d53034d32d31b54c00001d200000000000c00754c000003001d53000032d30754c4d34cb4c
noncomputable def c174tllr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 13 0xc2ce000220392ce38000880e556d500075831000000003100401d50000d83154c2c000880e4755601d4d36055b58001d4d8000167534d3600005934d34d8001d64d34d36000759d4d34d81531000021380
noncomputable def c174tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 2018856194912) c174tlll c174tllr
noncomputable def c174tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 13 0x3107020000134d81c0957c7000007021c71c00001c09f1c7000007028d57c00001c0800074d34d85900755d4d3616400000d34d8591d5300213610400070034d8590000134d36164755b01d4d859
noncomputable def c174tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 12 0x38e3802208ce956d500020c4e54c2c02208ce8c2ce0088233a2ce3802208ce8e8d500001f221d530022040b800004d36161e0001c0003544800000d36161e2e35400007c8801d521361b32
noncomputable def c174tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 2014339664910) c174tlrl c174tlrr
noncomputable def c174tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 250199025000505) c174tll c174tlr
noncomputable def c174trll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 13 0x1d57536166e30b8c0008560800074d34d5621d56c0213558800070d34d5620001dd4d355880007003616560001d34d8595801d57534cc4e0075434d3313801d54d34cc4e0075407533138755b01d61656
noncomputable def c174trlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 13 0xe38e0000ce4f54c2c00d3393cc2ce0000ce4f38e380000383d530b0000ce4f2ce380003393d530b00000e0f30b380000383cb38e0000080338e8c00085608c2ce0000080338e380000200cb38e00000e0f
noncomputable def c174trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 197512661177730) c174trll c174trlr
noncomputable def c174trrl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 13 0xc2ce7534ce4f2ce39d4d3393ce38e4d34ce4f30b3934d3393cb38e4d34ce4f54c2dd4d3393cb38e0d34ce4f38e3834d3393d530b0d34ce4f2ce3800d3393ce38e0034ce4f30b3834d3393d530b4d34ce4f
noncomputable def c174trrr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 12 0x2ce38000039dce38e00000e7738e38001d393d530b00000e7730b38000039dd530b00074e4f30b38001d393cb38e01d4ce4f54c2c0753393cc2ce01d4ce4f38e380753393cb38e00074e4f
noncomputable def c174trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 250200991256143) c174trrl c174trrr
noncomputable def c174tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 214190022512207) c174trl c174trr
noncomputable def c174t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 2014343121998) c174tl c174tr
noncomputable def c174S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 6 0x7407537534d34d30d34c02130034c00080000c0000), (unpackWindows 19 3 6 0xe3a32ce8cc2e38d57c755b3a354b8d555b5401d538e38b38e30b38754c54c2d57c77c71c71c70001c0000), c174t⟩
theorem c174tlll_closed : every (GhostNGram.checkLocal c174M c174S 2) c174tlll.values = true := by
  decide +kernel
theorem c174tllr_closed : every (GhostNGram.checkLocal c174M c174S 2) c174tllr.values = true := by
  decide +kernel
theorem c174tll_closed : every (GhostNGram.checkLocal c174M c174S 2) c174tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 2018856194912) c174tlll c174tllr (by decide +kernel) c174tlll_closed c174tllr_closed
theorem c174tlrl_closed : every (GhostNGram.checkLocal c174M c174S 2) c174tlrl.values = true := by
  decide +kernel
theorem c174tlrr_closed : every (GhostNGram.checkLocal c174M c174S 2) c174tlrr.values = true := by
  decide +kernel
theorem c174tlr_closed : every (GhostNGram.checkLocal c174M c174S 2) c174tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 2014339664910) c174tlrl c174tlrr (by decide +kernel) c174tlrl_closed c174tlrr_closed
theorem c174tl_closed : every (GhostNGram.checkLocal c174M c174S 2) c174tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 250199025000505) c174tll c174tlr (by decide +kernel) c174tll_closed c174tlr_closed
theorem c174trll_closed : every (GhostNGram.checkLocal c174M c174S 2) c174trll.values = true := by
  decide +kernel
theorem c174trlr_closed : every (GhostNGram.checkLocal c174M c174S 2) c174trlr.values = true := by
  decide +kernel
theorem c174trl_closed : every (GhostNGram.checkLocal c174M c174S 2) c174trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 197512661177730) c174trll c174trlr (by decide +kernel) c174trll_closed c174trlr_closed
theorem c174trrl_closed : every (GhostNGram.checkLocal c174M c174S 2) c174trrl.values = true := by
  decide +kernel
theorem c174trrr_closed : every (GhostNGram.checkLocal c174M c174S 2) c174trrr.values = true := by
  decide +kernel
theorem c174trr_closed : every (GhostNGram.checkLocal c174M c174S 2) c174trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 250200991256143) c174trrl c174trrr (by decide +kernel) c174trrl_closed c174trrr_closed
theorem c174tr_closed : every (GhostNGram.checkLocal c174M c174S 2) c174tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 214190022512207) c174trl c174trr (by decide +kernel) c174trl_closed c174trr_closed
theorem c174t_closed : every (GhostNGram.checkLocal c174M c174S 2) c174t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 2014343121998) c174tl c174tr (by decide +kernel) c174tl_closed c174tr_closed
noncomputable def c174 : VerifiedNonhalting4 := ⟨c174M,
  GhostNGram.check_neverHalts c174M c174S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c174t_closed)⟩
noncomputable def c175M : Machine 4 := unpackMachine4 5893283497
noncomputable def c175tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0040c1c3f33fc30043f0cfc00f000c3030c3c303c
noncomputable def c175tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f3233c8332ccc8f32cf04fc13307cc10f07fc1
noncomputable def c175tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12481) c175tll c175tlr
noncomputable def c175trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf33bfcecc38f0efc38c0ef03800e3fcbff2c03830e
noncomputable def c175trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33cf3f3f0cf333c3cfc03cc0fc0ccc33003c0cf
noncomputable def c175tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 51) c175trl c175trr
noncomputable def c175t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c175tl c175tr
noncomputable def c175S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c175t⟩
theorem c175tll_closed : every (GhostNGram.checkLocal c175M c175S 1) c175tll.values = true := by
  decide +kernel
theorem c175tlr_closed : every (GhostNGram.checkLocal c175M c175S 1) c175tlr.values = true := by
  decide +kernel
theorem c175tl_closed : every (GhostNGram.checkLocal c175M c175S 1) c175tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12481) c175tll c175tlr (by decide +kernel) c175tll_closed c175tlr_closed
theorem c175trl_closed : every (GhostNGram.checkLocal c175M c175S 1) c175trl.values = true := by
  decide +kernel
theorem c175trr_closed : every (GhostNGram.checkLocal c175M c175S 1) c175trr.values = true := by
  decide +kernel
theorem c175tr_closed : every (GhostNGram.checkLocal c175M c175S 1) c175tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 51) c175trl c175trr (by decide +kernel) c175trl_closed c175trr_closed
theorem c175t_closed : every (GhostNGram.checkLocal c175M c175S 1) c175t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c175tl c175tr (by decide +kernel) c175tl_closed c175tr_closed
noncomputable def c175 : VerifiedNonhalting4 := ⟨c175M,
  GhostNGram.check_neverHalts c175M c175S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c175t_closed)⟩
noncomputable def c176M : Machine 4 := unpackMachine4 7813283497
noncomputable def c176tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0xe73800038299ce0000e080038071b510000000c8040798003b29000038c6d4407a00038d8002801c6360f35000c7a400000000600f3500001803cd4000d3114fd0000201
noncomputable def c176tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x26a4800060f9a9e00034cc0038e319da01e601c55180038076a4e9a9e00133a94fc8000992000e000e64800046363827e660000e08000006438201e600014380000e36a1e
noncomputable def c176t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3518517740418) c176tl c176tr
noncomputable def c176S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x1c6201c40018000), (unpackWindows 10 3 5 0x14fcbf3301e7353cf35666799ce739c0038000), c176t⟩
theorem c176tl_closed : every (GhostNGram.checkLocal c176M c176S 2) c176tl.values = true := by
  decide +kernel
theorem c176tr_closed : every (GhostNGram.checkLocal c176M c176S 2) c176tr.values = true := by
  decide +kernel
theorem c176t_closed : every (GhostNGram.checkLocal c176M c176S 2) c176t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3518517740418) c176tl c176tr (by decide +kernel) c176tl_closed c176tr_closed
noncomputable def c176 : VerifiedNonhalting4 := ⟨c176M,
  GhostNGram.check_neverHalts c176M c176S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c176t_closed)⟩
noncomputable def c177M : Machine 4 := unpackMachine4 7941283497
noncomputable def c177tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x190e080004e7838201ea000f0c40038073c59000039cf16407b00039e0002c01ce780f56000e8ac00000000600f5600001803d58000d7300000003201
noncomputable def c177tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2ac5800070fab2200034ef48400004038e90000100d91d0000403000e01e2d580038e73ae2000e000ea480000e78b1e01ea01cd9390840000403
noncomputable def c177t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 32883344910) c177tl c177tr
noncomputable def c177S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x1ce601cc0018000), (unpackWindows 9 3 5 0x323a01eb5644f564748d21084200038000), c177t⟩
theorem c177tl_closed : every (GhostNGram.checkLocal c177M c177S 2) c177tl.values = true := by
  decide +kernel
theorem c177tr_closed : every (GhostNGram.checkLocal c177M c177S 2) c177tr.values = true := by
  decide +kernel
theorem c177t_closed : every (GhostNGram.checkLocal c177M c177S 2) c177t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 32883344910) c177tl c177tr (by decide +kernel) c177tl_closed c177tr_closed
noncomputable def c177 : VerifiedNonhalting4 := ⟨c177M,
  GhostNGram.check_neverHalts c177M c177S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c177t_closed)⟩
noncomputable def c178M : Machine 4 := unpackMachine4 8453283497
noncomputable def c178tll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 12 0x760000355a17312000555687573000002d5075cc0000cb547573000032d5075cc0003912c75730000e44b0c2de000015100000000000c0075cc00000300311780000544075cc00000b54
noncomputable def c178tlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 12 0xc41c080000555687020000035556985730b00055a795cc44001569e475cc01555a49757300555692400000000c40130b2400001004c461000004010075c000368c4000700355a61
noncomputable def c178tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 103082710376) c178tll c178tlr
noncomputable def c178trl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 12 0x5dd5c0015315801d700354c561d730055a4919d5cc015692460075c00153159d5cc0156922e0075d555a74c9730b00011e260001c00035c4800000d56981e1d730055a48b9775755569d32
noncomputable def c178trr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 11 0x1730b00000e0f5cc44000084edd5dd0d55576a5cc4400047a19730b000009037577405555da800070d55576a0001c00da617800070155576a1d77405555da875dd0d55576a
noncomputable def c178tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 412690526063702) c178trl c178trr
noncomputable def c178t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 2022929599502) c178tl c178tr
noncomputable def c178S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 6 0xd55405550035400150000c0000), (unpackWindows 10 3 6 0x7577475dd5dd5c01d75cc45d5cc1d731730b0001c0000), c178t⟩
theorem c178tll_closed : every (GhostNGram.checkLocal c178M c178S 2) c178tll.values = true := by
  decide +kernel
theorem c178tlr_closed : every (GhostNGram.checkLocal c178M c178S 2) c178tlr.values = true := by
  decide +kernel
theorem c178tl_closed : every (GhostNGram.checkLocal c178M c178S 2) c178tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 103082710376) c178tll c178tlr (by decide +kernel) c178tll_closed c178tlr_closed
theorem c178trl_closed : every (GhostNGram.checkLocal c178M c178S 2) c178trl.values = true := by
  decide +kernel
theorem c178trr_closed : every (GhostNGram.checkLocal c178M c178S 2) c178trr.values = true := by
  decide +kernel
theorem c178tr_closed : every (GhostNGram.checkLocal c178M c178S 2) c178tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 412690526063702) c178trl c178trr (by decide +kernel) c178trl_closed c178trr_closed
theorem c178t_closed : every (GhostNGram.checkLocal c178M c178S 2) c178t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 2022929599502) c178tl c178tr (by decide +kernel) c178tl_closed c178tr_closed
noncomputable def c178 : VerifiedNonhalting4 := ⟨c178M,
  GhostNGram.check_neverHalts c178M c178S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c178t_closed)⟩
noncomputable def c179M : Machine 4 := unpackMachine4 8965291497
noncomputable def c179tlll : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 13 0x6b316bfa2b43ee97bfa2b486a00035e8800381994a7072a00035e883ee96bfa2b498a800026280e5000332406a680000600000000006001a20000060074a800026283ee80034264
noncomputable def c179tllr : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 12 0x99001af8af00039fad9f187501fad8af09901fad8af075001af8af03f281af7ec80e996bf5ad83f29fad7ec86b30003a6bc6ac1fad7ec86ac01af7ec80e997bf5ad8
noncomputable def c179tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 7 7366267347636) c179tlll c179tllr
noncomputable def c179tlrl : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 13 0x1dfad8c996ae5fad64a186d40034469001c199385172d400344693ee800a54850e3400320210000ca52c3986a17bf5b5086a16bf5b5072a17bf5b500000003080100016cf2c39
noncomputable def c179tlrr : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 12 0x3ee97c591016b317c5910186d57bfa8c13ee96c591016b316c5910172d56bfa8c186d56bfa8c13ee801390a96ae41af64a13f0c1af64a16b3001390a972d57bfa8c1
noncomputable def c179tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 7 4333079717025) c179tlrl c179tlrr
noncomputable def c179tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 7 7877351660368) c179tll c179tlr
noncomputable def c179trll : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 13 0xc9c1c1e00016c61c1e0e34000100e00012960e0200027960e02001c0031a126b317bc81456b3000a554d6b316bc81450e7d7bf6d293ee96bc81453ee97bc814500001840e02
noncomputable def c179trlr : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 12 0x72d56b260e686d56b260e63f0c1a250d66ae5fd450d63f0dfd450d6001dfb64c7e0e7c1997496001cca53e5a72d4000344e86d4000344e001d6cf3e5a6ae41a250d6
noncomputable def c179trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 7 7542417462) c179trll c179trlr
noncomputable def c179trrl : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 13 0x6ae56c56b223f0d6c56b226ae40136b2272d41af991686d41af99163f0c0136b220e7d7b2950e72d5fad99160e7e2c886ea86d57b260e60e7c9c886ea0e7d6b2950e86d5fad9916
noncomputable def c179trrr : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 12 0x75441af78ff99441af78ff994c000140f7545fad78ff9945fad78ff86d62c873320e7dfad753e86d49c873323f0d7c56b2272d49c8733272d62c873327484000140f
noncomputable def c179trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 7 7345866631970) c179trrl c179trrr
noncomputable def c179tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 7 7891326230758) c179trl c179trr
noncomputable def c179t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 7 995740314921) c179tl c179tr
noncomputable def c179S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 2 7 0x5b3d7c55b157bf5afc1af7eb4ca50664013000c000), (unpackWindows 10 2 7 0x6b30fc33ee9ab986d5cb50e7c38d001c000), c179t⟩
theorem c179tlll_closed : every (GhostNGram.checkLocal c179M c179S 1) c179tlll.values = true := by
  decide +kernel
theorem c179tllr_closed : every (GhostNGram.checkLocal c179M c179S 1) c179tllr.values = true := by
  decide +kernel
theorem c179tll_closed : every (GhostNGram.checkLocal c179M c179S 1) c179tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 7 7366267347636) c179tlll c179tllr (by decide +kernel) c179tlll_closed c179tllr_closed
theorem c179tlrl_closed : every (GhostNGram.checkLocal c179M c179S 1) c179tlrl.values = true := by
  decide +kernel
theorem c179tlrr_closed : every (GhostNGram.checkLocal c179M c179S 1) c179tlrr.values = true := by
  decide +kernel
theorem c179tlr_closed : every (GhostNGram.checkLocal c179M c179S 1) c179tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 7 4333079717025) c179tlrl c179tlrr (by decide +kernel) c179tlrl_closed c179tlrr_closed
theorem c179tl_closed : every (GhostNGram.checkLocal c179M c179S 1) c179tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 7 7877351660368) c179tll c179tlr (by decide +kernel) c179tll_closed c179tlr_closed
theorem c179trll_closed : every (GhostNGram.checkLocal c179M c179S 1) c179trll.values = true := by
  decide +kernel
theorem c179trlr_closed : every (GhostNGram.checkLocal c179M c179S 1) c179trlr.values = true := by
  decide +kernel
theorem c179trl_closed : every (GhostNGram.checkLocal c179M c179S 1) c179trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 7 7542417462) c179trll c179trlr (by decide +kernel) c179trll_closed c179trlr_closed
theorem c179trrl_closed : every (GhostNGram.checkLocal c179M c179S 1) c179trrl.values = true := by
  decide +kernel
theorem c179trrr_closed : every (GhostNGram.checkLocal c179M c179S 1) c179trrr.values = true := by
  decide +kernel
theorem c179trr_closed : every (GhostNGram.checkLocal c179M c179S 1) c179trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 7 7345866631970) c179trrl c179trrr (by decide +kernel) c179trrl_closed c179trrr_closed
theorem c179tr_closed : every (GhostNGram.checkLocal c179M c179S 1) c179tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 7 7891326230758) c179trl c179trr (by decide +kernel) c179trl_closed c179trr_closed
theorem c179t_closed : every (GhostNGram.checkLocal c179M c179S 1) c179t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 7 995740314921) c179tl c179tr (by decide +kernel) c179tl_closed c179tr_closed
noncomputable def c179 : VerifiedNonhalting4 := ⟨c179M,
  GhostNGram.check_neverHalts c179M c179S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c179t_closed)⟩
noncomputable def c180M : Machine 4 := unpackMachine4 8965299497
noncomputable def c180tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0xe73800038299ce0000e080038071c5901e6000f0a66a70000d31000038c716400b00718e00000000c804f3500034c400000000600f35000018001ec000e380f35000c725
noncomputable def c180tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x9aaa00027aa6a4800060f01e601c55180038078b4e000e38c67880038003992000038e2c78000463838255660000e08000006438201e60001438f35001aaba
noncomputable def c180t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2968761926530) c180tl c180tr
noncomputable def c180S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x1c6201c40018000), (unpackWindows 9 3 5 0x4d55556603ccf35566799ce739c0038000), c180t⟩
theorem c180tl_closed : every (GhostNGram.checkLocal c180M c180S 2) c180tl.values = true := by
  decide +kernel
theorem c180tr_closed : every (GhostNGram.checkLocal c180M c180S 2) c180tr.values = true := by
  decide +kernel
theorem c180t_closed : every (GhostNGram.checkLocal c180M c180S 2) c180t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2968761926530) c180tl c180tr (by decide +kernel) c180tl_closed c180tr_closed
noncomputable def c180 : VerifiedNonhalting4 := ⟨c180M,
  GhostNGram.check_neverHalts c180M c180S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c180t_closed)⟩
noncomputable def c181M : Machine 4 := unpackMachine4 8965307497
noncomputable def c181tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x39ce0000e0b273800038201e6000eca40038071b51000038c6d4400a00718d80000000c804f3500034c400000000600f35000018001e8000e360f35000c725
noncomputable def c181tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x38e319da9a92000183e6a70000cb201e601c55180038076a4e01e60001438003800399253b20000e080000064382000118d8e080000e36a1e
noncomputable def c181t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2032459056002) c181tl c181tr
noncomputable def c181S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x1c6201c40018000), (unpackWindows 9 3 5 0x29d901e73538f353b27c9ce739c0038000), c181t⟩
theorem c181tl_closed : every (GhostNGram.checkLocal c181M c181S 2) c181tl.values = true := by
  decide +kernel
theorem c181tr_closed : every (GhostNGram.checkLocal c181M c181S 2) c181tr.values = true := by
  decide +kernel
theorem c181t_closed : every (GhostNGram.checkLocal c181M c181S 2) c181t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2032459056002) c181tl c181tr (by decide +kernel) c181tl_closed c181tr_closed
noncomputable def c181 : VerifiedNonhalting4 := ⟨c181M,
  GhostNGram.check_neverHalts c181M c181S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c181t_closed)⟩
noncomputable def c182M : Machine 4 := unpackMachine4 8965347497
noncomputable def c182tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x3a738000382af4e0000e080000e31c5901e6000f0a40038071c5939ce0000e0800b00718e00000000c804f3500034c400000000600f35000018001ec000e380f35000c725
noncomputable def c182tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xe38c678a6a4800060f3cf60032ae80798071546000e01e2d380000e38b1e01e6063b6a8079800050e00000190e080004638382000e000e64a7ba8000eb2
noncomputable def c182t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3804938371970) c182tl c182tr
noncomputable def c182S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0xe3100e200300018000), (unpackWindows 10 3 5 0x375e9e7b9eea03ccf3557a7e9ce739c0038000), c182t⟩
theorem c182tl_closed : every (GhostNGram.checkLocal c182M c182S 2) c182tl.values = true := by
  decide +kernel
theorem c182tr_closed : every (GhostNGram.checkLocal c182M c182S 2) c182tr.values = true := by
  decide +kernel
theorem c182t_closed : every (GhostNGram.checkLocal c182M c182S 2) c182t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3804938371970) c182tl c182tr (by decide +kernel) c182tl_closed c182tr_closed
noncomputable def c182 : VerifiedNonhalting4 := ⟨c182M,
  GhostNGram.check_neverHalts c182M c182S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c182t_closed)⟩
noncomputable def c183M : Machine 4 := unpackMachine4 8965379497
noncomputable def c183tlll : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 15 0xe996d15ae062c8003aab88ac8003aab852eaad1a6b452e96d1a6b43ef16d1a6b43ef2ad1a6b43ef00034264752800036487928000364852880000600000000006001a2000006000e50003324000381994a70
noncomputable def c183tllr : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 15 0x3ef00036f54003a8ada32052e80036f5475281d59f18752a8ad9f18792a8ad9f1879281d59f183f301d5a3003f328ada300535a8ada30062caad15ae08ac96d15ae00e9aad15ae08acaad15ae053581d5a300
noncomputable def c183tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 7 6788578630368) c183tlll c183tllr
noncomputable def c183tlrl : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 15 0x52e800a56dd52c41d580c93f141d580c952c68ad80c98aa40035c89001e8ad90993f168ad80c93ef000a568500016d12c39001c199385178ac00024290e34003202174ac00024290000ca52c3962a40035c89
noncomputable def c183tlrr : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 14 0x52e96be874d3ef16be874d0e7d6d1713152eaacf69293ef2acf69290e7ead1713152e96cf692952e801b69293ef001b6929750c1d58cf9750e8ad8cf9790e8ad8cf9790c1d58cf93ef16cf6929
noncomputable def c183tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 7 4325032744669) c183tlrl c183tlrr
noncomputable def c183tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 7 198657) c183tll c183tlr
noncomputable def c183trll : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 15 0x1d6d13e5a001c1902836001cca53e5a0000c9c1c1e0e34000100e001c0031a1200016c81c1e00012960e028aa6ad1715900001840e028aa56d171593ef2abe874d62a56d1715962a6ad1715900028960e02
noncomputable def c183trlr : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 14 0x62a6ac0acc68aa6ac0acc662a56c0acc652e801294ae3ef001294ae8aa56c0acc652c68b864a652c41ae64a63f141ae64a6001e8b84c7e62a4000446e8aa4000446e0e7c19978963f168b864a6
noncomputable def c183trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 7 8234548826) c183trll c183trlr
noncomputable def c183trrl : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 15 0x3ef2ac6950e3ef16c6950e52eaac6950e0e7e7b48af28aa67b462ea0e7cdb48af252e96c6950e8aa4db462ea3f16acf52d262a4db462ea3f156cf52d23f1401b52d252c56cf52d252c6acf52d262a67b462ea
noncomputable def c183trrr : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 14 0x754c1d57d47794c1d57d47754e8ad7d4774dc000140f78dc000140f794e8ad7d470e7c1d579468aa41d5753e0e7e8ad79468aa68ad753e0e7eac0991662a68ad753e62a41d5753e7884000140f
noncomputable def c183trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 7 995740391702) c183trrl c183trrr
noncomputable def c183tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 7 5687612232402) c183trl c183trr
noncomputable def c183t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 7 5697991247693) c183tl c183tr
noncomputable def c183S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 2 7 0x1d5ab456d1ab3d6cfa2b4ca5006c199000c000), (unpackWindows 10 2 7 0x3f14fbc52e94b18aa58a90e7c38d001c000), c183t⟩
theorem c183tlll_closed : every (GhostNGram.checkLocal c183M c183S 1) c183tlll.values = true := by
  decide +kernel
theorem c183tllr_closed : every (GhostNGram.checkLocal c183M c183S 1) c183tllr.values = true := by
  decide +kernel
theorem c183tll_closed : every (GhostNGram.checkLocal c183M c183S 1) c183tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 7 6788578630368) c183tlll c183tllr (by decide +kernel) c183tlll_closed c183tllr_closed
theorem c183tlrl_closed : every (GhostNGram.checkLocal c183M c183S 1) c183tlrl.values = true := by
  decide +kernel
theorem c183tlrr_closed : every (GhostNGram.checkLocal c183M c183S 1) c183tlrr.values = true := by
  decide +kernel
theorem c183tlr_closed : every (GhostNGram.checkLocal c183M c183S 1) c183tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 7 4325032744669) c183tlrl c183tlrr (by decide +kernel) c183tlrl_closed c183tlrr_closed
theorem c183tl_closed : every (GhostNGram.checkLocal c183M c183S 1) c183tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 7 198657) c183tll c183tlr (by decide +kernel) c183tll_closed c183tlr_closed
theorem c183trll_closed : every (GhostNGram.checkLocal c183M c183S 1) c183trll.values = true := by
  decide +kernel
theorem c183trlr_closed : every (GhostNGram.checkLocal c183M c183S 1) c183trlr.values = true := by
  decide +kernel
theorem c183trl_closed : every (GhostNGram.checkLocal c183M c183S 1) c183trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 7 8234548826) c183trll c183trlr (by decide +kernel) c183trll_closed c183trlr_closed
theorem c183trrl_closed : every (GhostNGram.checkLocal c183M c183S 1) c183trrl.values = true := by
  decide +kernel
theorem c183trrr_closed : every (GhostNGram.checkLocal c183M c183S 1) c183trrr.values = true := by
  decide +kernel
theorem c183trr_closed : every (GhostNGram.checkLocal c183M c183S 1) c183trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 7 995740391702) c183trrl c183trrr (by decide +kernel) c183trrl_closed c183trrr_closed
theorem c183tr_closed : every (GhostNGram.checkLocal c183M c183S 1) c183tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 7 5687612232402) c183trl c183trr (by decide +kernel) c183trl_closed c183trr_closed
theorem c183t_closed : every (GhostNGram.checkLocal c183M c183S 1) c183t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 7 5697991247693) c183tl c183tr (by decide +kernel) c183tl_closed c183tr_closed
noncomputable def c183 : VerifiedNonhalting4 := ⟨c183M,
  GhostNGram.check_neverHalts c183M c183S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c183t_closed)⟩
noncomputable def c184M : Machine 4 := unpackMachine4 8965387497
noncomputable def c184tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x39ce0000e0b273800038201e6000eca40038071b51000038c6d4400a00718d80000000c804f3500034c400000000600f35000018001e8000e360f35000c7a5
noncomputable def c184tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x38e319da9a92000183e6a78000cb201e601c55180038076a4e01e60001438003800399253f20000e080000064382000118d8e080000e36a1e
noncomputable def c184t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2169898009474) c184tl c184tr
noncomputable def c184S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x1c6201c40018000), (unpackWindows 9 3 5 0x29f901e7353cf353f27c9ce739c0038000), c184t⟩
theorem c184tl_closed : every (GhostNGram.checkLocal c184M c184S 2) c184tl.values = true := by
  decide +kernel
theorem c184tr_closed : every (GhostNGram.checkLocal c184M c184S 2) c184tr.values = true := by
  decide +kernel
theorem c184t_closed : every (GhostNGram.checkLocal c184M c184S 2) c184t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2169898009474) c184tl c184tr (by decide +kernel) c184tl_closed c184tr_closed
noncomputable def c184 : VerifiedNonhalting4 := ⟨c184M,
  GhostNGram.check_neverHalts c184M c184S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c184t_closed)⟩
noncomputable def c185M : Machine 4 := unpackMachine4 8965419497
noncomputable def c185tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x7b528f8e0002c01c638007b00038e001ec063e38007b328f8e03cd4063d310f35328f4c400000000600f3500001803cd4000d310f35528f4c4
noncomputable def c185tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x79d28fc29000e01c71640798003c2901e6063f0a4079b28fc293cd40651e94f3532947a5002d47c638000000032013cd40031e94f3552947a5
noncomputable def c185tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3005159648) c185tll c185tlr
noncomputable def c185trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x79807154601e6c7c55180038003992000038e2c780003e38b1e00000190e080004638382000f47c71640000e31c590000f8c7164079800050e
noncomputable def c185trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x9a934a528fe6a4800ca3f9a9206528fe6a4b294a3f000e38c6788003be319e2000e01e2d38003b1f8b4e000f47e2d3a6a4800060f
noncomputable def c185tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 32700831046) c185trl c185trr
noncomputable def c185t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 991894617) c185tl c185tr
noncomputable def c185S : GhostNGram.Certificate 4 := ⟨(unpackWindows 14 3 5 0x294a32940328f8c4718d1f163e201c6947b28f031e00300018000), (unpackWindows 4 3 5 0x1e679a80038000), c185t⟩
theorem c185tll_closed : every (GhostNGram.checkLocal c185M c185S 2) c185tll.values = true := by
  decide +kernel
theorem c185tlr_closed : every (GhostNGram.checkLocal c185M c185S 2) c185tlr.values = true := by
  decide +kernel
theorem c185tl_closed : every (GhostNGram.checkLocal c185M c185S 2) c185tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3005159648) c185tll c185tlr (by decide +kernel) c185tll_closed c185tlr_closed
theorem c185trl_closed : every (GhostNGram.checkLocal c185M c185S 2) c185trl.values = true := by
  decide +kernel
theorem c185trr_closed : every (GhostNGram.checkLocal c185M c185S 2) c185trr.values = true := by
  decide +kernel
theorem c185tr_closed : every (GhostNGram.checkLocal c185M c185S 2) c185tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 32700831046) c185trl c185trr (by decide +kernel) c185trl_closed c185trr_closed
theorem c185t_closed : every (GhostNGram.checkLocal c185M c185S 2) c185t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 991894617) c185tl c185tr (by decide +kernel) c185tl_closed c185tr_closed
noncomputable def c185 : VerifiedNonhalting4 := ⟨c185M,
  GhostNGram.check_neverHalts c185M c185S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c185t_closed)⟩
noncomputable def c186M : Machine 4 := unpackMachine4 8965427497
noncomputable def c186tllll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x27ba03b1eb09ee838c7ac27ba4631eb09ee9d8c7ac27ba0003eb000000000600f3500001809ee80003ac27ba0071eb0
noncomputable def c186tlllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x27ba0fbdeb09ee918f7ac27ba763deb09ee80ef7ac27ba007deb09ee91ec7ac27ba77b1eb09ee80077ac27ba0e3deb0
noncomputable def c186tlll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2730005044912) c186tllll c186tlllr
noncomputable def c186tllrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xf3547b14c43cd5d8c5310f3503b14c43cd43ec5310f350e314c49ee9def7ac0f3500034c43cd401c5310f3546314c4
noncomputable def c186tllrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xf3577bd4c43cd40ef5310f350fbd4c43cd51ef5310f35463d4c43cd40075310f35007d4c43cd438f5310f35763d4c4
noncomputable def c186tllr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1045144736964) c186tllrl c186tllrr
noncomputable def c186tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2730063814320) c186tlll c186tllr
noncomputable def c186tlrll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xf3b001d8e001ec3ec638007b47b18e001eddec638000b76318e0002c01c638000b0e318e0002d18c638007b03b18e0
noncomputable def c186tlrlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xf35000c7a53ced1ef6380f3b77bd8e00000000c804f3b03bd8e03cec38f6380f3b463d8e03cedd8f6380f3b0fbd8e0
noncomputable def c186tlrl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1046630357216) c186tlrll c186tlrlr
noncomputable def c186tlrrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xf3d801dc513cd51eb1e94f3577ac7a501e6000f0a4f3503ac7a53cd438b1e94f35462c7a53cd5d8b1e94f350fac7a5
noncomputable def c186tlrrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xe31c593cf71ef7144f3df7bdc51000e01c7164f3d83bdc513cf638f7144f3dc63dc513cf7d8f7144f3d8fbdc51
noncomputable def c186tlrr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1047301446737) c186tlrrl c186tlrrr
noncomputable def c186tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1045019674533) c186tlrl c186tlrr
noncomputable def c186tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 33017575648) c186tll c186tlr
noncomputable def c186trlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x3800399200000190e08000463838201e60001438079c7b1c59000fd8c716407983b1c5901e63ec7164079f7b1c59
noncomputable def c186trllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xf3dc62ca3e3cf600328f8f3d806ca3e3cf638b28f8079c58fdaa000118e2c78079818fdaa01e6363f6a8079f58fdaa
noncomputable def c186trll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 14912286) c186trlll c186trllr
noncomputable def c186trlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x7983b154601e638c5518079c63154601e7d8c5518f3df7aca3e3cf60eb28f8f3d8faca3e3cf71eb28f80798071546
noncomputable def c186trlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x798fb8b6e000f18c6788003f6319e201e60ee2db8003f638b4e01e71ec5518079f7b1546000e01e2d380038e319e2
noncomputable def c186trlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 32631362886) c186trlrl c186trlrr
noncomputable def c186trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1047424846398) c186trll c186trlr
noncomputable def c186trrll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x26a48fb16479a9318c591e6a4f6316479a920ec591e6a4807164701e7dee2dba6a4800060f9a92000d91e6a48e31647
noncomputable def c186trrlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x26a4c7bd6479a93d8f591e6a483bd6479a923ef591e6a48e3d6479a93dec591e6a4801d6479a9201f591e6a4c63d647
noncomputable def c186trrl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2655572923975) c186trrll c186trrlr
noncomputable def c186trrrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x26a4c7b16779a93d8c59de6a483b16779a923ec59de6a48e316779a9200019de6a480036779a9201c59de6a4c631677
noncomputable def c186trrrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x26a4f7bd6779a920ef59de6a48fbd6779a931ef59de6a4c63d6779a9200759de6a4807d6779a9238f59de6a4f63d677
noncomputable def c186trrr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2655623255671) c186trrrl c186trrrr
noncomputable def c186trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2655623304775) c186trrl c186trrr
noncomputable def c186tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 32690113390) c186trl c186trr
noncomputable def c186t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 73604185) c186tl c186tr
noncomputable def c186S : GhostNGram.Certificate 4 := ⟨(unpackWindows 28 3 5 0xef7b1ef47de83bdec7b18f471e807d003bdec63d88fb10763d8c63188e3100e3deb23d60fac0759d8b23160e2c00d800300018000), (unpackWindows 5 3 5 0x1e7b01e679a80038000), c186t⟩
theorem c186tllll_closed : every (GhostNGram.checkLocal c186M c186S 2) c186tllll.values = true := by
  decide +kernel
theorem c186tlllr_closed : every (GhostNGram.checkLocal c186M c186S 2) c186tlllr.values = true := by
  decide +kernel
theorem c186tlll_closed : every (GhostNGram.checkLocal c186M c186S 2) c186tlll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2730005044912) c186tllll c186tlllr (by decide +kernel) c186tllll_closed c186tlllr_closed
theorem c186tllrl_closed : every (GhostNGram.checkLocal c186M c186S 2) c186tllrl.values = true := by
  decide +kernel
theorem c186tllrr_closed : every (GhostNGram.checkLocal c186M c186S 2) c186tllrr.values = true := by
  decide +kernel
theorem c186tllr_closed : every (GhostNGram.checkLocal c186M c186S 2) c186tllr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1045144736964) c186tllrl c186tllrr (by decide +kernel) c186tllrl_closed c186tllrr_closed
theorem c186tll_closed : every (GhostNGram.checkLocal c186M c186S 2) c186tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2730063814320) c186tlll c186tllr (by decide +kernel) c186tlll_closed c186tllr_closed
theorem c186tlrll_closed : every (GhostNGram.checkLocal c186M c186S 2) c186tlrll.values = true := by
  decide +kernel
theorem c186tlrlr_closed : every (GhostNGram.checkLocal c186M c186S 2) c186tlrlr.values = true := by
  decide +kernel
theorem c186tlrl_closed : every (GhostNGram.checkLocal c186M c186S 2) c186tlrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1046630357216) c186tlrll c186tlrlr (by decide +kernel) c186tlrll_closed c186tlrlr_closed
theorem c186tlrrl_closed : every (GhostNGram.checkLocal c186M c186S 2) c186tlrrl.values = true := by
  decide +kernel
theorem c186tlrrr_closed : every (GhostNGram.checkLocal c186M c186S 2) c186tlrrr.values = true := by
  decide +kernel
theorem c186tlrr_closed : every (GhostNGram.checkLocal c186M c186S 2) c186tlrr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1047301446737) c186tlrrl c186tlrrr (by decide +kernel) c186tlrrl_closed c186tlrrr_closed
theorem c186tlr_closed : every (GhostNGram.checkLocal c186M c186S 2) c186tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1045019674533) c186tlrl c186tlrr (by decide +kernel) c186tlrl_closed c186tlrr_closed
theorem c186tl_closed : every (GhostNGram.checkLocal c186M c186S 2) c186tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 33017575648) c186tll c186tlr (by decide +kernel) c186tll_closed c186tlr_closed
theorem c186trlll_closed : every (GhostNGram.checkLocal c186M c186S 2) c186trlll.values = true := by
  decide +kernel
theorem c186trllr_closed : every (GhostNGram.checkLocal c186M c186S 2) c186trllr.values = true := by
  decide +kernel
theorem c186trll_closed : every (GhostNGram.checkLocal c186M c186S 2) c186trll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 14912286) c186trlll c186trllr (by decide +kernel) c186trlll_closed c186trllr_closed
theorem c186trlrl_closed : every (GhostNGram.checkLocal c186M c186S 2) c186trlrl.values = true := by
  decide +kernel
theorem c186trlrr_closed : every (GhostNGram.checkLocal c186M c186S 2) c186trlrr.values = true := by
  decide +kernel
theorem c186trlr_closed : every (GhostNGram.checkLocal c186M c186S 2) c186trlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 32631362886) c186trlrl c186trlrr (by decide +kernel) c186trlrl_closed c186trlrr_closed
theorem c186trl_closed : every (GhostNGram.checkLocal c186M c186S 2) c186trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1047424846398) c186trll c186trlr (by decide +kernel) c186trll_closed c186trlr_closed
theorem c186trrll_closed : every (GhostNGram.checkLocal c186M c186S 2) c186trrll.values = true := by
  decide +kernel
theorem c186trrlr_closed : every (GhostNGram.checkLocal c186M c186S 2) c186trrlr.values = true := by
  decide +kernel
theorem c186trrl_closed : every (GhostNGram.checkLocal c186M c186S 2) c186trrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2655572923975) c186trrll c186trrlr (by decide +kernel) c186trrll_closed c186trrlr_closed
theorem c186trrrl_closed : every (GhostNGram.checkLocal c186M c186S 2) c186trrrl.values = true := by
  decide +kernel
theorem c186trrrr_closed : every (GhostNGram.checkLocal c186M c186S 2) c186trrrr.values = true := by
  decide +kernel
theorem c186trrr_closed : every (GhostNGram.checkLocal c186M c186S 2) c186trrr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2655623255671) c186trrrl c186trrrr (by decide +kernel) c186trrrl_closed c186trrrr_closed
theorem c186trr_closed : every (GhostNGram.checkLocal c186M c186S 2) c186trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2655623304775) c186trrl c186trrr (by decide +kernel) c186trrl_closed c186trrr_closed
theorem c186tr_closed : every (GhostNGram.checkLocal c186M c186S 2) c186tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 32690113390) c186trl c186trr (by decide +kernel) c186trl_closed c186trr_closed
theorem c186t_closed : every (GhostNGram.checkLocal c186M c186S 2) c186t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 73604185) c186tl c186tr (by decide +kernel) c186tl_closed c186tr_closed
noncomputable def c186 : VerifiedNonhalting4 := ⟨c186M,
  GhostNGram.check_neverHalts c186M c186S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c186t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part137
