import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part119
noncomputable def c830M : Machine 4 := unpackMachine4 25195473217
noncomputable def c830tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33fbc3200fbc3e33f7cfd00c3c300304c32
noncomputable def c830tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3fc3ff3fffc3f3ffbffe0fcccff
noncomputable def c830t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15614) c830tl c830tr
noncomputable def c830S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c830t⟩
theorem c830tl_closed : every (GhostNGram.checkLocal c830M c830S 1) c830tl.values = true := by
  decide +kernel
theorem c830tr_closed : every (GhostNGram.checkLocal c830M c830S 1) c830tr.values = true := by
  decide +kernel
theorem c830t_closed : every (GhostNGram.checkLocal c830M c830S 1) c830t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15614) c830tl c830tr (by decide +kernel) c830tl_closed c830tr_closed
noncomputable def c830 : VerifiedNonhalting4 := ⟨c830M,
  GhostNGram.check_neverHalts c830M c830S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c830t_closed)⟩
noncomputable def c831M : Machine 4 := unpackMachine4 25387473217
noncomputable def c831tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30fbc3e30cbc3200f83c133f43f000c3c300307cfd
noncomputable def c831tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ffffff33ffcff0fffffe0fcc3fe33fbcfe3ffbc3f
noncomputable def c831t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c831tl c831tr
noncomputable def c831S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c831t⟩
theorem c831tl_closed : every (GhostNGram.checkLocal c831M c831S 1) c831tl.values = true := by
  decide +kernel
theorem c831tr_closed : every (GhostNGram.checkLocal c831M c831S 1) c831tr.values = true := by
  decide +kernel
theorem c831t_closed : every (GhostNGram.checkLocal c831M c831S 1) c831t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c831tl c831tr (by decide +kernel) c831tl_closed c831tr_closed
noncomputable def c831 : VerifiedNonhalting4 := ⟨c831M,
  GhostNGram.check_neverHalts c831M c831S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c831t_closed)⟩
noncomputable def c832M : Machine 4 := unpackMachine4 25451473217
noncomputable def c832tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0f80fef0c803e30f8cfdf3f40c100c3c300f04c32
noncomputable def c832tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffccfff3fc3fffff83f3f3f83fe3ffbc3f
noncomputable def c832t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c832tl c832tr
noncomputable def c832S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c832t⟩
theorem c832tl_closed : every (GhostNGram.checkLocal c832M c832S 1) c832tl.values = true := by
  decide +kernel
theorem c832tr_closed : every (GhostNGram.checkLocal c832M c832S 1) c832tr.values = true := by
  decide +kernel
theorem c832t_closed : every (GhostNGram.checkLocal c832M c832S 1) c832t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c832tl c832tr (by decide +kernel) c832tl_closed c832tr_closed
noncomputable def c832 : VerifiedNonhalting4 := ⟨c832M,
  GhostNGram.check_neverHalts c832M c832S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c832t_closed)⟩
noncomputable def c833M : Machine 4 := unpackMachine4 2603489297
noncomputable def c833tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf073c1ff300c1c3043cccf300f000c3c30c3c0fcc
noncomputable def c833tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33f0cf30f80fec3f8c32f0c8cfdff0403df3f403e
noncomputable def c833t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c833tl c833tr
noncomputable def c833S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c833t⟩
theorem c833tl_closed : every (GhostNGram.checkLocal c833M c833S 1) c833tl.values = true := by
  decide +kernel
theorem c833tr_closed : every (GhostNGram.checkLocal c833M c833S 1) c833tr.values = true := by
  decide +kernel
theorem c833t_closed : every (GhostNGram.checkLocal c833M c833S 1) c833t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c833tl c833tr (by decide +kernel) c833tl_closed c833tr_closed
noncomputable def c833 : VerifiedNonhalting4 := ⟨c833M,
  GhostNGram.check_neverHalts c833M c833S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c833t_closed)⟩
noncomputable def c834M : Machine 4 := unpackMachine4 3883489297
noncomputable def c834t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33cc3200f80c100c3c300f30cfd
noncomputable def c834S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c834t⟩
theorem c834t_closed : every (GhostNGram.checkLocal c834M c834S 1) c834t.values = true := by
  decide +kernel
noncomputable def c834 : VerifiedNonhalting4 := ⟨c834M,
  GhostNGram.check_neverHalts c834M c834S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c834t_closed)⟩
noncomputable def c835M : Machine 4 := unpackMachine4 10283489297
noncomputable def c835tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf30ff0ffc3cf000c3c3033c03f0
noncomputable def c835tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfff43fd3ff4cfdff300c10f07cfd
noncomputable def c835tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4044) c835tll c835tlr
noncomputable def c835trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f8c3ef0fbf32f0c83323cc803e
noncomputable def c835trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf3f0cf0f3fffef3f83fe3ff80cf
noncomputable def c835tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c835trl c835trr
noncomputable def c835t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c835tl c835tr
noncomputable def c835S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c835t⟩
theorem c835tll_closed : every (GhostNGram.checkLocal c835M c835S 1) c835tll.values = true := by
  decide +kernel
theorem c835tlr_closed : every (GhostNGram.checkLocal c835M c835S 1) c835tlr.values = true := by
  decide +kernel
theorem c835tl_closed : every (GhostNGram.checkLocal c835M c835S 1) c835tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4044) c835tll c835tlr (by decide +kernel) c835tll_closed c835tlr_closed
theorem c835trl_closed : every (GhostNGram.checkLocal c835M c835S 1) c835trl.values = true := by
  decide +kernel
theorem c835trr_closed : every (GhostNGram.checkLocal c835M c835S 1) c835trr.values = true := by
  decide +kernel
theorem c835tr_closed : every (GhostNGram.checkLocal c835M c835S 1) c835tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c835trl c835trr (by decide +kernel) c835trl_closed c835trr_closed
theorem c835t_closed : every (GhostNGram.checkLocal c835M c835S 1) c835t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c835tl c835tr (by decide +kernel) c835tl_closed c835tr_closed
noncomputable def c835 : VerifiedNonhalting4 := ⟨c835M,
  GhostNGram.check_neverHalts c835M c835S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c835t_closed)⟩
noncomputable def c836M : Machine 4 := unpackMachine4 15403489297
noncomputable def c836tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcf30fcc03330cc0f333f03fc3c3000c0c300fc3ff0
noncomputable def c836tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30fd33f7fc130f40fd0f073c130040c1c304fc1
noncomputable def c836tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16332) c836tll c836tlr
noncomputable def c836trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3e03fbc3200f8c3efff70320ff73fd3ff4c32
noncomputable def c836trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffcffc03f03ff0ffcff8ffe33fbcfe0ffbffe
noncomputable def c836tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12542) c836trl c836trr
noncomputable def c836t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c836tl c836tr
noncomputable def c836S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c836t⟩
theorem c836tll_closed : every (GhostNGram.checkLocal c836M c836S 1) c836tll.values = true := by
  decide +kernel
theorem c836tlr_closed : every (GhostNGram.checkLocal c836M c836S 1) c836tlr.values = true := by
  decide +kernel
theorem c836tl_closed : every (GhostNGram.checkLocal c836M c836S 1) c836tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16332) c836tll c836tlr (by decide +kernel) c836tll_closed c836tlr_closed
theorem c836trl_closed : every (GhostNGram.checkLocal c836M c836S 1) c836trl.values = true := by
  decide +kernel
theorem c836trr_closed : every (GhostNGram.checkLocal c836M c836S 1) c836trr.values = true := by
  decide +kernel
theorem c836tr_closed : every (GhostNGram.checkLocal c836M c836S 1) c836tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12542) c836trl c836trr (by decide +kernel) c836trl_closed c836trr_closed
theorem c836t_closed : every (GhostNGram.checkLocal c836M c836S 1) c836t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c836tl c836tr (by decide +kernel) c836tl_closed c836tr_closed
noncomputable def c836 : VerifiedNonhalting4 := ⟨c836M,
  GhostNGram.check_neverHalts c836M c836S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c836t_closed)⟩
noncomputable def c837M : Machine 4 := unpackMachine4 16683489297
noncomputable def c837t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3fcc3e03ffc32f3f4c3200fb0c1ff300c1cf30030f0c03cc3f30cfd
noncomputable def c837S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c837t⟩
theorem c837t_closed : every (GhostNGram.checkLocal c837M c837S 1) c837t.values = true := by
  decide +kernel
noncomputable def c837 : VerifiedNonhalting4 := ⟨c837M,
  GhostNGram.check_neverHalts c837M c837S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c837t_closed)⟩
noncomputable def c838M : Machine 4 := unpackMachine4 20523489297
noncomputable def c838tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ffd0ff4ffd33f40c10f07cfd3f33ff00f303f000c3c303fc3fcc
noncomputable def c838tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfff3ff03fcffefffb0fff3f80fe33f8c3ef0c803ef0f83fe
noncomputable def c838t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c838tl c838tr
noncomputable def c838S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c838t⟩
theorem c838tl_closed : every (GhostNGram.checkLocal c838M c838S 1) c838tl.values = true := by
  decide +kernel
theorem c838tr_closed : every (GhostNGram.checkLocal c838M c838S 1) c838tr.values = true := by
  decide +kernel
theorem c838t_closed : every (GhostNGram.checkLocal c838M c838S 1) c838t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c838tl c838tr (by decide +kernel) c838tl_closed c838tr_closed
noncomputable def c838 : VerifiedNonhalting4 := ⟨c838M,
  GhostNGram.check_neverHalts c838M c838S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c838t_closed)⟩
noncomputable def c839M : Machine 4 := unpackMachine4 21803489297
noncomputable def c839tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33c13f040c1c3043c1cf30fcc00c3c300f33fcc
noncomputable def c839tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3fc0fec3f80fff0c803e33f7cfd30c8c3e
noncomputable def c839t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16321) c839tl c839tr
noncomputable def c839S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c839t⟩
theorem c839tl_closed : every (GhostNGram.checkLocal c839M c839S 1) c839tl.values = true := by
  decide +kernel
theorem c839tr_closed : every (GhostNGram.checkLocal c839M c839S 1) c839tr.values = true := by
  decide +kernel
theorem c839t_closed : every (GhostNGram.checkLocal c839M c839S 1) c839t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16321) c839tl c839tr (by decide +kernel) c839tl_closed c839tr_closed
noncomputable def c839 : VerifiedNonhalting4 := ⟨c839M,
  GhostNGram.check_neverHalts c839M c839S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c839t_closed)⟩
noncomputable def c840M : Machine 4 := unpackMachine4 427489397
noncomputable def c840tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfcc3cfc0fff000f30fc30000c0f030030c0ff30
noncomputable def c840tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf030fcc8003e030f830320c3f43cfd0fff43c32
noncomputable def c840t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 193) c840tl c840tr
noncomputable def c840S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 2 3 2 0xc0), c840t⟩
theorem c840tl_closed : every (GhostNGram.checkLocal c840M c840S 2) c840tl.values = true := by
  decide +kernel
theorem c840tr_closed : every (GhostNGram.checkLocal c840M c840S 2) c840tr.values = true := by
  decide +kernel
theorem c840t_closed : every (GhostNGram.checkLocal c840M c840S 2) c840t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 193) c840tl c840tr (by decide +kernel) c840tl_closed c840tr_closed
noncomputable def c840 : VerifiedNonhalting4 := ⟨c840M,
  GhostNGram.check_neverHalts c840M c840S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c840t_closed)⟩
noncomputable def c841M : Machine 4 := unpackMachine4 619489397
noncomputable def c841tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc3f403cc03f3000c13fcc0f3f0000c0f0303f0c0fff0
noncomputable def c841tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf03030f800030300c3f320fff430320f0c8003e
noncomputable def c841t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15613) c841tl c841tr
noncomputable def c841S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 2 3 2 0xc0), c841t⟩
theorem c841tl_closed : every (GhostNGram.checkLocal c841M c841S 2) c841tl.values = true := by
  decide +kernel
theorem c841tr_closed : every (GhostNGram.checkLocal c841M c841S 2) c841tr.values = true := by
  decide +kernel
theorem c841t_closed : every (GhostNGram.checkLocal c841M c841S 2) c841t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15613) c841tl c841tr (by decide +kernel) c841tl_closed c841tr_closed
noncomputable def c841 : VerifiedNonhalting4 := ⟨c841M,
  GhostNGram.check_neverHalts c841M c841S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c841t_closed)⟩
noncomputable def c842M : Machine 4 := unpackMachine4 1259489397
noncomputable def c842t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f303fcc003e03ccc0cf30030430fd000c0f03000f303032
noncomputable def c842S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 2 3 2 0xc0), c842t⟩
theorem c842t_closed : every (GhostNGram.checkLocal c842M c842S 2) c842t.values = true := by
  decide +kernel
noncomputable def c842 : VerifiedNonhalting4 := ⟨c842M,
  GhostNGram.check_neverHalts c842M c842S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c842t_closed)⟩
noncomputable def c843M : Machine 4 := unpackMachine4 2603489497
noncomputable def c843tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff0ff0ffc3cf000c3c3033c03f0
noncomputable def c843tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff4cfdf3f703dfff00c10f070fd
noncomputable def c843tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4092) c843tll c843tlr
noncomputable def c843trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f8c3ef0fbc323ff7ffd30c803e
noncomputable def c843trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3fccf3f3fffef3f83fe3ff8ccf
noncomputable def c843tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c843trl c843trr
noncomputable def c843t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c843tl c843tr
noncomputable def c843S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c843t⟩
theorem c843tll_closed : every (GhostNGram.checkLocal c843M c843S 1) c843tll.values = true := by
  decide +kernel
theorem c843tlr_closed : every (GhostNGram.checkLocal c843M c843S 1) c843tlr.values = true := by
  decide +kernel
theorem c843tl_closed : every (GhostNGram.checkLocal c843M c843S 1) c843tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4092) c843tll c843tlr (by decide +kernel) c843tll_closed c843tlr_closed
theorem c843trl_closed : every (GhostNGram.checkLocal c843M c843S 1) c843trl.values = true := by
  decide +kernel
theorem c843trr_closed : every (GhostNGram.checkLocal c843M c843S 1) c843trr.values = true := by
  decide +kernel
theorem c843tr_closed : every (GhostNGram.checkLocal c843M c843S 1) c843tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c843trl c843trr (by decide +kernel) c843trl_closed c843trr_closed
theorem c843t_closed : every (GhostNGram.checkLocal c843M c843S 1) c843t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c843tl c843tr (by decide +kernel) c843tl_closed c843tr_closed
noncomputable def c843 : VerifiedNonhalting4 := ⟨c843M,
  GhostNGram.check_neverHalts c843M c843S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c843t_closed)⟩
noncomputable def c844M : Machine 4 := unpackMachine4 3883489497
noncomputable def c844t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x303e333ccfd30c803ecff00c100c3c300ff30c1
noncomputable def c844S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c844t⟩
theorem c844t_closed : every (GhostNGram.checkLocal c844M c844S 1) c844t.values = true := by
  decide +kernel
noncomputable def c844 : VerifiedNonhalting4 := ⟨c844M,
  GhostNGram.check_neverHalts c844M c844S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c844t_closed)⟩
noncomputable def c845M : Machine 4 := unpackMachine4 15403489497
noncomputable def c845tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcff0ffc33f3cfc0ff33f03fc3c3000c0c300fc3ff0
noncomputable def c845tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30fd33f7fc1f0f40fd0f073c1f0040c1c304fc1
noncomputable def c845tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c845tll c845tlr
noncomputable def c845trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3e03fbc3200f8c3efff70320ff73fd3ff4c32
noncomputable def c845trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfffffffc3f33ffcffcff8ffe33fbcfe0ffbffe
noncomputable def c845tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12542) c845trl c845trr
noncomputable def c845t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c845tl c845tr
noncomputable def c845S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c845t⟩
theorem c845tll_closed : every (GhostNGram.checkLocal c845M c845S 1) c845tll.values = true := by
  decide +kernel
theorem c845tlr_closed : every (GhostNGram.checkLocal c845M c845S 1) c845tlr.values = true := by
  decide +kernel
theorem c845tl_closed : every (GhostNGram.checkLocal c845M c845S 1) c845tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c845tll c845tlr (by decide +kernel) c845tll_closed c845tlr_closed
theorem c845trl_closed : every (GhostNGram.checkLocal c845M c845S 1) c845trl.values = true := by
  decide +kernel
theorem c845trr_closed : every (GhostNGram.checkLocal c845M c845S 1) c845trr.values = true := by
  decide +kernel
theorem c845tr_closed : every (GhostNGram.checkLocal c845M c845S 1) c845tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12542) c845trl c845trr (by decide +kernel) c845trl_closed c845trr_closed
theorem c845t_closed : every (GhostNGram.checkLocal c845M c845S 1) c845t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c845tl c845tr (by decide +kernel) c845tl_closed c845tr_closed
noncomputable def c845 : VerifiedNonhalting4 := ⟨c845M,
  GhostNGram.check_neverHalts c845M c845S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c845t_closed)⟩
noncomputable def c846M : Machine 4 := unpackMachine4 16683489497
noncomputable def c846t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33ffcff00f8c32f0cbc3e33f7ffc03043fc00c3c303ff3cfd
noncomputable def c846S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c846t⟩
theorem c846t_closed : every (GhostNGram.checkLocal c846M c846S 1) c846t.values = true := by
  decide +kernel
noncomputable def c846 : VerifiedNonhalting4 := ⟨c846M,
  GhostNGram.check_neverHalts c846M c846S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c846t_closed)⟩
noncomputable def c847M : Machine 4 := unpackMachine4 20523489497
noncomputable def c847t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33fcc3200f80c100c3c300ff0cfd
noncomputable def c847S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c847t⟩
theorem c847t_closed : every (GhostNGram.checkLocal c847M c847S 1) c847t.values = true := by
  decide +kernel
noncomputable def c847 : VerifiedNonhalting4 := ⟨c847M,
  GhostNGram.check_neverHalts c847M c847S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c847t_closed)⟩
noncomputable def c848M : Machine 4 := unpackMachine4 21803489497
noncomputable def c848tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfff4c320ff4cfdf3f4ffd0304ffcfff03f000c3c300ff03c1
noncomputable def c848tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffffffccff3ffbffef3fccfef3fbc3e00f8c3e03f83fe
noncomputable def c848t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c848tl c848tr
noncomputable def c848S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c848t⟩
theorem c848tl_closed : every (GhostNGram.checkLocal c848M c848S 1) c848tl.values = true := by
  decide +kernel
theorem c848tr_closed : every (GhostNGram.checkLocal c848M c848S 1) c848tr.values = true := by
  decide +kernel
theorem c848t_closed : every (GhostNGram.checkLocal c848M c848S 1) c848t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c848tl c848tr (by decide +kernel) c848tl_closed c848tr_closed
noncomputable def c848 : VerifiedNonhalting4 := ⟨c848M,
  GhostNGram.check_neverHalts c848M c848S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c848t_closed)⟩
noncomputable def c849M : Machine 4 := unpackMachine4 23083489497
noncomputable def c849tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc320304cfdf3f4ffc00c3c300ff3ffc
noncomputable def c849tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cff3ffbffe33ffcfe00fbc3e33f83fe
noncomputable def c849t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c849tl c849tr
noncomputable def c849S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c849t⟩
theorem c849tl_closed : every (GhostNGram.checkLocal c849M c849S 1) c849tl.values = true := by
  decide +kernel
theorem c849tr_closed : every (GhostNGram.checkLocal c849M c849S 1) c849tr.values = true := by
  decide +kernel
theorem c849t_closed : every (GhostNGram.checkLocal c849M c849S 1) c849t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c849tl c849tr (by decide +kernel) c849tl_closed c849tr_closed
noncomputable def c849 : VerifiedNonhalting4 := ⟨c849M,
  GhostNGram.check_neverHalts c849M c849S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c849t_closed)⟩
noncomputable def c850M : Machine 4 := unpackMachine4 107489597
noncomputable def c850t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c333f4c3200f83fc00c3c3003f00c1
noncomputable def c850S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c850t⟩
theorem c850t_closed : every (GhostNGram.checkLocal c850M c850S 1) c850t.values = true := by
  decide +kernel
noncomputable def c850 : VerifiedNonhalting4 := ⟨c850M,
  GhostNGram.check_neverHalts c850M c850S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c850t_closed)⟩
noncomputable def c851M : Machine 4 := unpackMachine4 619489597
noncomputable def c851tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc3f403fc03ff000c13fcc0f3f0000c0f0303f0c0fff0
noncomputable def c851tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3f0c00030300c0f030fcc8003e0fff430320f0c80c3e
noncomputable def c851t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15613) c851tl c851tr
noncomputable def c851S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 2 3 2 0xc0), c851t⟩
theorem c851tl_closed : every (GhostNGram.checkLocal c851M c851S 2) c851tl.values = true := by
  decide +kernel
theorem c851tr_closed : every (GhostNGram.checkLocal c851M c851S 2) c851tr.values = true := by
  decide +kernel
theorem c851t_closed : every (GhostNGram.checkLocal c851M c851S 2) c851t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15613) c851tl c851tr (by decide +kernel) c851tl_closed c851tr_closed
noncomputable def c851 : VerifiedNonhalting4 := ⟨c851M,
  GhostNGram.check_neverHalts c851M c851S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c851t_closed)⟩
noncomputable def c852M : Machine 4 := unpackMachine4 811489597
noncomputable def c852t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f33ff4c3200f80c100c3c300ff0cfd
noncomputable def c852S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c852t⟩
theorem c852t_closed : every (GhostNGram.checkLocal c852M c852S 1) c852t.values = true := by
  decide +kernel
noncomputable def c852 : VerifiedNonhalting4 := ⟨c852M,
  GhostNGram.check_neverHalts c852M c852S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c852t_closed)⟩
noncomputable def c853M : Machine 4 := unpackMachine4 1259489597
noncomputable def c853t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfccc3200f80c100c3c300ff0cfd
noncomputable def c853S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c853t⟩
theorem c853t_closed : every (GhostNGram.checkLocal c853M c853S 1) c853t.values = true := by
  decide +kernel
noncomputable def c853 : VerifiedNonhalting4 := ⟨c853M,
  GhostNGram.check_neverHalts c853M c853S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c853t_closed)⟩
noncomputable def c854M : Machine 4 := unpackMachine4 43497217
noncomputable def c854tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30c83fd3ff7ffd0f04cfd00c3c300307cfd
noncomputable def c854tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffef3f83fe3ff80fe00f8c3ef0f8cfe
noncomputable def c854t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c854tl c854tr
noncomputable def c854S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c854t⟩
theorem c854tl_closed : every (GhostNGram.checkLocal c854M c854S 1) c854tl.values = true := by
  decide +kernel
theorem c854tr_closed : every (GhostNGram.checkLocal c854M c854S 1) c854tr.values = true := by
  decide +kernel
theorem c854t_closed : every (GhostNGram.checkLocal c854M c854S 1) c854t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c854tl c854tr (by decide +kernel) c854tl_closed c854tr_closed
noncomputable def c854 : VerifiedNonhalting4 := ⟨c854M,
  GhostNGram.check_neverHalts c854M c854S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c854t_closed)⟩
noncomputable def c855M : Machine 4 := unpackMachine4 43505217
noncomputable def c855t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ffbffef3fbc3e33f83fef0cbcfd30c80c100c3c3033f403e
noncomputable def c855S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c855t⟩
theorem c855t_closed : every (GhostNGram.checkLocal c855M c855S 1) c855t.values = true := by
  decide +kernel
noncomputable def c855 : VerifiedNonhalting4 := ⟨c855M,
  GhostNGram.check_neverHalts c855M c855S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c855t_closed)⟩
noncomputable def c856M : Machine 4 := unpackMachine4 1323513237
noncomputable def c856t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf33f4c3200f80cc00c3c3000300c1
noncomputable def c856S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c856t⟩
theorem c856t_closed : every (GhostNGram.checkLocal c856M c856S 1) c856t.values = true := by
  decide +kernel
noncomputable def c856 : VerifiedNonhalting4 := ⟨c856M,
  GhostNGram.check_neverHalts c856M c856S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c856t_closed)⟩
noncomputable def c857M : Machine 4 := unpackMachine4 1323513277
noncomputable def c857t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3cc3200f80c100c3c300330cfd
noncomputable def c857S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c857t⟩
theorem c857t_closed : every (GhostNGram.checkLocal c857M c857S 1) c857t.values = true := by
  decide +kernel
noncomputable def c857 : VerifiedNonhalting4 := ⟨c857M,
  GhostNGram.check_neverHalts c857M c857S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c857t_closed)⟩
noncomputable def c858M : Machine 4 := unpackMachine4 1323513297
noncomputable def c858t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf30c803e003c0c100c3c300330cfd
noncomputable def c858S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c858t⟩
theorem c858t_closed : every (GhostNGram.checkLocal c858M c858S 1) c858t.values = true := by
  decide +kernel
noncomputable def c858 : VerifiedNonhalting4 := ⟨c858M,
  GhostNGram.check_neverHalts c858M c858S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c858t_closed)⟩
noncomputable def c859M : Machine 4 := unpackMachine4 1323513337
noncomputable def c859tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfc300cc3033c0c3c33cf0ffc033000c3c30fcc000c
noncomputable def c859tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcf83cf33c8ff200f8ffd30c80c10f33fcc33f4f32
noncomputable def c859t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15564) c859tl c859tr
noncomputable def c859S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c859t⟩
theorem c859tl_closed : every (GhostNGram.checkLocal c859M c859S 1) c859tl.values = true := by
  decide +kernel
theorem c859tr_closed : every (GhostNGram.checkLocal c859M c859S 1) c859tr.values = true := by
  decide +kernel
theorem c859t_closed : every (GhostNGram.checkLocal c859M c859S 1) c859t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15564) c859tl c859tr (by decide +kernel) c859tl_closed c859tr_closed
noncomputable def c859 : VerifiedNonhalting4 := ⟨c859M,
  GhostNGram.check_neverHalts c859M c859S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c859t_closed)⟩
noncomputable def c860M : Machine 4 := unpackMachine4 1323513437
noncomputable def c860t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf33f4c3200f80fc00c3c3030f00c1
noncomputable def c860S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c860t⟩
theorem c860t_closed : every (GhostNGram.checkLocal c860M c860S 1) c860t.values = true := by
  decide +kernel
noncomputable def c860 : VerifiedNonhalting4 := ⟨c860M,
  GhostNGram.check_neverHalts c860M c860S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c860t_closed)⟩
noncomputable def c861M : Machine 4 := unpackMachine4 1323513477
noncomputable def c861t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff3f3cf3f3cc3ef0c803e0f3fcfdc304cfdc3f0030f0c00fc0304c32
noncomputable def c861S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c861t⟩
theorem c861t_closed : every (GhostNGram.checkLocal c861M c861S 1) c861t.values = true := by
  decide +kernel
noncomputable def c861 : VerifiedNonhalting4 := ⟨c861M,
  GhostNGram.check_neverHalts c861M c861S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c861t_closed)⟩
noncomputable def c862M : Machine 4 := unpackMachine4 1323513497
noncomputable def c862t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3f3cfc0f8c3200f8c0f33040c1c307c3000c303003f0cfd
noncomputable def c862S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c862t⟩
theorem c862t_closed : every (GhostNGram.checkLocal c862M c862S 1) c862t.values = true := by
  decide +kernel
noncomputable def c862 : VerifiedNonhalting4 := ⟨c862M,
  GhostNGram.check_neverHalts c862M c862S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c862t_closed)⟩
noncomputable def c863M : Machine 4 := unpackMachine4 1323513537
noncomputable def c863tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2006fbd05a5601bef400ca0df77cc4ae977ddf300ca5df77cc0128000df112ba00037c40000000060089380001805a4e00006012ba0df77cc
noncomputable def c863tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x12b4ddf79ad031377de6b52b4800389d4ad237de6b40c48df79ad0000000c8040000df76115a56fbbef41895beefbd00018fbbef40044800389d
noncomputable def c863tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1689399000016) c863tll c863tlr
noncomputable def c863trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x12b4ddf75be031377dd6f80c480035be4ad237dd6f80c48df75be5a560001239895800048e01120000e092b48000382000800012392b480035be
noncomputable def c863trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x1895bef3a270018fbce89d6958071a27625601c689d695bef3a276256fbbd3780063eef4de625601bd378006006f4de5a56fbbd3780020071a27
noncomputable def c863tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1551960044766) c863trl c863trr
noncomputable def c863t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 98530865) c863tl c863tr
noncomputable def c863S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x2efb8df77dde01bc0018000), (unpackWindows 8 3 5 0x18c4ad69581894ad202240020000), c863t⟩
theorem c863tll_closed : every (GhostNGram.checkLocal c863M c863S 2) c863tll.values = true := by
  decide +kernel
theorem c863tlr_closed : every (GhostNGram.checkLocal c863M c863S 2) c863tlr.values = true := by
  decide +kernel
theorem c863tl_closed : every (GhostNGram.checkLocal c863M c863S 2) c863tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1689399000016) c863tll c863tlr (by decide +kernel) c863tll_closed c863tlr_closed
theorem c863trl_closed : every (GhostNGram.checkLocal c863M c863S 2) c863trl.values = true := by
  decide +kernel
theorem c863trr_closed : every (GhostNGram.checkLocal c863M c863S 2) c863trr.values = true := by
  decide +kernel
theorem c863tr_closed : every (GhostNGram.checkLocal c863M c863S 2) c863tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1551960044766) c863trl c863trr (by decide +kernel) c863trl_closed c863trr_closed
theorem c863t_closed : every (GhostNGram.checkLocal c863M c863S 2) c863t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 98530865) c863tl c863tr (by decide +kernel) c863tl_closed c863tr_closed
noncomputable def c863 : VerifiedNonhalting4 := ⟨c863M,
  GhostNGram.check_neverHalts c863M c863S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c863t_closed)⟩
noncomputable def c864M : Machine 4 := unpackMachine4 1323513557
noncomputable def c864tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fc133f43c1cf04fc1c3f00c100c3c3003f30c1
noncomputable def c864tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3c3cfcf3cfcf30f80fe30cbc3200fb0fe
noncomputable def c864t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c864tl c864tr
noncomputable def c864S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c864t⟩
theorem c864tl_closed : every (GhostNGram.checkLocal c864M c864S 1) c864tl.values = true := by
  decide +kernel
theorem c864tr_closed : every (GhostNGram.checkLocal c864M c864S 1) c864tr.values = true := by
  decide +kernel
theorem c864t_closed : every (GhostNGram.checkLocal c864M c864S 1) c864t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c864tl c864tr (by decide +kernel) c864tl_closed c864tr_closed
noncomputable def c864 : VerifiedNonhalting4 := ⟨c864M,
  GhostNGram.check_neverHalts c864M c864S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c864t_closed)⟩
noncomputable def c865M : Machine 4 := unpackMachine4 1323513577
noncomputable def c865tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0c83f233f7cfd30c8cfcf3f00fc00c3c30c3f00c1
noncomputable def c865tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfcfff3cffefff83cf33fbcfeffc803ef0f83fe
noncomputable def c865t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c865tl c865tr
noncomputable def c865S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c865t⟩
theorem c865tl_closed : every (GhostNGram.checkLocal c865M c865S 1) c865tl.values = true := by
  decide +kernel
theorem c865tr_closed : every (GhostNGram.checkLocal c865M c865S 1) c865tr.values = true := by
  decide +kernel
theorem c865t_closed : every (GhostNGram.checkLocal c865M c865S 1) c865t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c865tl c865tr (by decide +kernel) c865tl_closed c865tr_closed
noncomputable def c865 : VerifiedNonhalting4 := ⟨c865M,
  GhostNGram.check_neverHalts c865M c865S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c865t_closed)⟩
noncomputable def c866M : Machine 4 := unpackMachine4 2795513217
noncomputable def c866tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3200f8cfdf3f4c32c3040fd00c3c3003070fd
noncomputable def c866tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3c3cfcf3cfcfcf0cfc303fb0fe0f0ffc3
noncomputable def c866t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c866tl c866tr
noncomputable def c866S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c866t⟩
theorem c866tl_closed : every (GhostNGram.checkLocal c866M c866S 1) c866tl.values = true := by
  decide +kernel
theorem c866tr_closed : every (GhostNGram.checkLocal c866M c866S 1) c866tr.values = true := by
  decide +kernel
theorem c866t_closed : every (GhostNGram.checkLocal c866M c866S 1) c866t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c866tl c866tr (by decide +kernel) c866tl_closed c866tr_closed
noncomputable def c866 : VerifiedNonhalting4 := ⟨c866M,
  GhostNGram.check_neverHalts c866M c866S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c866t_closed)⟩
noncomputable def c867M : Machine 4 := unpackMachine4 2859513217
noncomputable def c867t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3c00f033c0c330c803e0f0ccfd00f40fd000403030c3c300304032
noncomputable def c867S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c867t⟩
theorem c867t_closed : every (GhostNGram.checkLocal c867M c867S 1) c867t.values = true := by
  decide +kernel
noncomputable def c867 : VerifiedNonhalting4 := ⟨c867M,
  GhostNGram.check_neverHalts c867M c867S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c867t_closed)⟩
noncomputable def c868M : Machine 4 := unpackMachine4 3115513217
noncomputable def c868t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c30f3c3320ff4c3200f80c103f4cf000c3c303fc0cfd
noncomputable def c868S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c868t⟩
theorem c868t_closed : every (GhostNGram.checkLocal c868M c868S 1) c868t.values = true := by
  decide +kernel
noncomputable def c868 : VerifiedNonhalting4 := ⟨c868M,
  GhostNGram.check_neverHalts c868M c868S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c868t_closed)⟩
noncomputable def c869M : Machine 4 := unpackMachine4 3179513217
noncomputable def c869tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3fd03ff40cfd003f430fd0f3f4f3f03ffc0fc30000c0f0303fcc000c1
noncomputable def c869tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf3c0fcf03c0c03c303f0c0c3e0000c3f320c0c83c32000f80c03
noncomputable def c869t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16381) c869tl c869tr
noncomputable def c869S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 2 3 2 0xc0), c869t⟩
theorem c869tl_closed : every (GhostNGram.checkLocal c869M c869S 2) c869tl.values = true := by
  decide +kernel
theorem c869tr_closed : every (GhostNGram.checkLocal c869M c869S 2) c869tr.values = true := by
  decide +kernel
theorem c869t_closed : every (GhostNGram.checkLocal c869M c869S 2) c869t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16381) c869tl c869tr (by decide +kernel) c869tl_closed c869tr_closed
noncomputable def c869 : VerifiedNonhalting4 := ⟨c869M,
  GhostNGram.check_neverHalts c869M c869S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c869t_closed)⟩
noncomputable def c870M : Machine 4 := unpackMachine4 3435513217
noncomputable def c870tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3233f7cfd30c80fd00c3c3003070fd
noncomputable def c870tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcfffcc3cf3f3c3f3f0f8cfef3f8ff3
noncomputable def c870t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c870tl c870tr
noncomputable def c870S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c870t⟩
theorem c870tl_closed : every (GhostNGram.checkLocal c870M c870S 1) c870tl.values = true := by
  decide +kernel
theorem c870tr_closed : every (GhostNGram.checkLocal c870M c870S 1) c870tr.values = true := by
  decide +kernel
theorem c870t_closed : every (GhostNGram.checkLocal c870M c870S 1) c870t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c870tl c870tr (by decide +kernel) c870tl_closed c870tr_closed
noncomputable def c870 : VerifiedNonhalting4 := ⟨c870M,
  GhostNGram.check_neverHalts c870M c870S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c870t_closed)⟩
noncomputable def c871M : Machine 4 := unpackMachine4 3499513217
noncomputable def c871tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3230c8cfd03f70fdf3f40c1c307c3000c0c30c00703d
noncomputable def c871tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfcfff3c3cf333fccfcf3cff3ffcc3f333cfcf3cfcfc0f
noncomputable def c871t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c871tl c871tr
noncomputable def c871S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c871t⟩
theorem c871tl_closed : every (GhostNGram.checkLocal c871M c871S 1) c871tl.values = true := by
  decide +kernel
theorem c871tr_closed : every (GhostNGram.checkLocal c871M c871S 1) c871tr.values = true := by
  decide +kernel
theorem c871t_closed : every (GhostNGram.checkLocal c871M c871S 1) c871t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c871tl c871tr (by decide +kernel) c871tl_closed c871tr_closed
noncomputable def c871 : VerifiedNonhalting4 := ⟨c871M,
  GhostNGram.check_neverHalts c871M c871S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c871t_closed)⟩
noncomputable def c872M : Machine 4 := unpackMachine4 3691513217
noncomputable def c872tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30cbc323ff43fdcff7ffd33f40fdc3f40c100c3c300f07cfd
noncomputable def c872tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f3ffcfffcc3f33fcc3cf3ffbcfe0ff80fe30fbc3e33fbffe
noncomputable def c872t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c872tl c872tr
noncomputable def c872S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c872t⟩
theorem c872tl_closed : every (GhostNGram.checkLocal c872M c872S 1) c872tl.values = true := by
  decide +kernel
theorem c872tr_closed : every (GhostNGram.checkLocal c872M c872S 1) c872tr.values = true := by
  decide +kernel
theorem c872t_closed : every (GhostNGram.checkLocal c872M c872S 1) c872t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c872tl c872tr (by decide +kernel) c872tl_closed c872tr_closed
noncomputable def c872 : VerifiedNonhalting4 := ⟨c872M,
  GhostNGram.check_neverHalts c872M c872S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c872t_closed)⟩
noncomputable def c873M : Machine 4 := unpackMachine4 3883513217
noncomputable def c873t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff3f3cf3f3f0fe30f80fe0f3fc32f3f4c32c304030f0c00c133f403e
noncomputable def c873S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c873t⟩
theorem c873t_closed : every (GhostNGram.checkLocal c873M c873S 1) c873t.values = true := by
  decide +kernel
noncomputable def c873 : VerifiedNonhalting4 := ⟨c873M,
  GhostNGram.check_neverHalts c873M c873S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c873t_closed)⟩
noncomputable def c874M : Machine 4 := unpackMachine4 5227513217
noncomputable def c874t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3c003003c0cf33f4c3200c3c30030403e
noncomputable def c874S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c874t⟩
theorem c874t_closed : every (GhostNGram.checkLocal c874M c874S 1) c874t.values = true := by
  decide +kernel
noncomputable def c874 : VerifiedNonhalting4 := ⟨c874M,
  GhostNGram.check_neverHalts c874M c874S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c874t_closed)⟩
noncomputable def c875M : Machine 4 := unpackMachine4 5291513217
noncomputable def c875t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cf003c0cf000cc3200f83c333f40c103f7c3000c0c300004032
noncomputable def c875S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c875t⟩
theorem c875t_closed : every (GhostNGram.checkLocal c875M c875S 1) c875t.values = true := by
  decide +kernel
noncomputable def c875 : VerifiedNonhalting4 := ⟨c875M,
  GhostNGram.check_neverHalts c875M c875S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c875t_closed)⟩
noncomputable def c876M : Machine 4 := unpackMachine4 5355513217
noncomputable def c876tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf8c3e30cbcfd00cbc32c3f70c103f7c3000c0c300304cfd
noncomputable def c876tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfcfff3c3cf033f0cfcf3cfc3ff0c3c3c3f8003cf0c00f
noncomputable def c876t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c876tl c876tr
noncomputable def c876S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c876t⟩
theorem c876tl_closed : every (GhostNGram.checkLocal c876M c876S 1) c876tl.values = true := by
  decide +kernel
theorem c876tr_closed : every (GhostNGram.checkLocal c876M c876S 1) c876tr.values = true := by
  decide +kernel
theorem c876t_closed : every (GhostNGram.checkLocal c876M c876S 1) c876t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c876tl c876tr (by decide +kernel) c876tl_closed c876tr_closed
noncomputable def c876 : VerifiedNonhalting4 := ⟨c876M,
  GhostNGram.check_neverHalts c876M c876S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c876t_closed)⟩
noncomputable def c877M : Machine 4 := unpackMachine4 5547513217
noncomputable def c877t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3c003003c0cf33f4c3200c3c30030403e
noncomputable def c877S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c877t⟩
theorem c877t_closed : every (GhostNGram.checkLocal c877M c877S 1) c877t.values = true := by
  decide +kernel
noncomputable def c877 : VerifiedNonhalting4 := ⟨c877M,
  GhostNGram.check_neverHalts c877M c877S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c877t_closed)⟩
noncomputable def c878M : Machine 4 := unpackMachine4 5675513217
noncomputable def c878tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fd03040fd33f4cf000c0c30f0c0ff0
noncomputable def c878tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c00f033c00330c833200f83c3
noncomputable def c878t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c878tl c878tr
noncomputable def c878S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c878t⟩
theorem c878tl_closed : every (GhostNGram.checkLocal c878M c878S 1) c878tl.values = true := by
  decide +kernel
theorem c878tr_closed : every (GhostNGram.checkLocal c878M c878S 1) c878tr.values = true := by
  decide +kernel
theorem c878t_closed : every (GhostNGram.checkLocal c878M c878S 1) c878t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c878tl c878tr (by decide +kernel) c878tl_closed c878tr_closed
noncomputable def c878 : VerifiedNonhalting4 := ⟨c878M,
  GhostNGram.check_neverHalts c878M c878S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c878t_closed)⟩
noncomputable def c879M : Machine 4 := unpackMachine4 5931513217
noncomputable def c879tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfdc0c80fdc3f4cfd30040c100c0c30f0c30c1
noncomputable def c879tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33cf3f3c0cfc33c3cfcfccff300f80330fcc00f
noncomputable def c879t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c879tl c879tr
noncomputable def c879S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c879t⟩
theorem c879tl_closed : every (GhostNGram.checkLocal c879M c879S 1) c879tl.values = true := by
  decide +kernel
theorem c879tr_closed : every (GhostNGram.checkLocal c879M c879S 1) c879tr.values = true := by
  decide +kernel
theorem c879t_closed : every (GhostNGram.checkLocal c879M c879S 1) c879t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c879tl c879tr (by decide +kernel) c879tl_closed c879tr_closed
noncomputable def c879 : VerifiedNonhalting4 := ⟨c879M,
  GhostNGram.check_neverHalts c879M c879S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c879t_closed)⟩
noncomputable def c880M : Machine 4 := unpackMachine4 5995513217
noncomputable def c880t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3c033003c0cf33f4c3200c3c30030403e
noncomputable def c880S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c880t⟩
theorem c880t_closed : every (GhostNGram.checkLocal c880M c880S 1) c880t.values = true := by
  decide +kernel
noncomputable def c880 : VerifiedNonhalting4 := ⟨c880M,
  GhostNGram.check_neverHalts c880M c880S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c880t_closed)⟩
noncomputable def c881M : Machine 4 := unpackMachine4 6187513217
noncomputable def c881tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cfd30cbfc1cf04fc133f40c1c3040f000c3c30c3c03c1
noncomputable def c881tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f3ffcfc33c3cfcf3c033003c0fe00f8c3ec3f80cf
noncomputable def c881t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c881tl c881tr
noncomputable def c881S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c881t⟩
theorem c881tl_closed : every (GhostNGram.checkLocal c881M c881S 1) c881tl.values = true := by
  decide +kernel
theorem c881tr_closed : every (GhostNGram.checkLocal c881M c881S 1) c881tr.values = true := by
  decide +kernel
theorem c881t_closed : every (GhostNGram.checkLocal c881M c881S 1) c881t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c881tl c881tr (by decide +kernel) c881tl_closed c881tr_closed
noncomputable def c881 : VerifiedNonhalting4 := ⟨c881M,
  GhostNGram.check_neverHalts c881M c881S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c881t_closed)⟩
noncomputable def c882M : Machine 4 := unpackMachine4 6251513217
noncomputable def c882t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3c033003c0cf33f4c3200c3c30030403e
noncomputable def c882S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c882t⟩
theorem c882t_closed : every (GhostNGram.checkLocal c882M c882S 1) c882t.values = true := by
  decide +kernel
noncomputable def c882 : VerifiedNonhalting4 := ⟨c882M,
  GhostNGram.check_neverHalts c882M c882S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c882t_closed)⟩
noncomputable def c883M : Machine 4 := unpackMachine4 7723513237
noncomputable def c883tl : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 15 0xbc18b0000399d000001ce8f2010008b0000399dbb1770000384c62ef000e747b0011770000384c00000000032010000000e7479022ef00000040c62ef00000040c8316700000180000000000018001167000001805de080000018022ef000e747b0
noncomputable def c883tr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 14 0x400073a2f5de0c00073a2f0008b00073bd222eec00e745be62eec00e745be5dd8b00073bd25de0c0000058ebc18b00000382000040000058ebb1771ce8f64162ef000003621011771ce8f6410008b000003820000400e745be
noncomputable def c883t : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 614558280463905) c883tl c883tr
noncomputable def c883S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 4 5 0xe74000730000300000), (unpackWindows 12 4 5 0xbb1770117762ef022ef062eec22eec5de0c5dd8bbc18b0008b0000400000), c883t⟩
theorem c883tl_closed : every (GhostNGram.checkLocal c883M c883S 3) c883tl.values = true := by
  decide +kernel
theorem c883tr_closed : every (GhostNGram.checkLocal c883M c883S 3) c883tr.values = true := by
  decide +kernel
theorem c883t_closed : every (GhostNGram.checkLocal c883M c883S 3) c883t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 614558280463905) c883tl c883tr (by decide +kernel) c883tl_closed c883tr_closed
noncomputable def c883 : VerifiedNonhalting4 := ⟨c883M,
  GhostNGram.check_neverHalts c883M c883S 3
    (ghost_check_of_parts _ _ _ (by decide +kernel) c883t_closed)⟩
noncomputable def c884M : Machine 4 := unpackMachine4 7723513277
noncomputable def c884tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x330fd0f3f400c10330430fd3fcc0f0cc000c0f03003cc0fccc
noncomputable def c884tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf0f3c0f3ef3cf803cfccfc8003e0c0cb30320cfcbc03e
noncomputable def c884t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212221) c884tl c884tr
noncomputable def c884S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xfcc3f00), (unpackWindows 5 3 2 0xfcc3f00), c884t⟩
theorem c884tl_closed : every (GhostNGram.checkLocal c884M c884S 2) c884tl.values = true := by
  decide +kernel
theorem c884tr_closed : every (GhostNGram.checkLocal c884M c884S 2) c884tr.values = true := by
  decide +kernel
theorem c884t_closed : every (GhostNGram.checkLocal c884M c884S 2) c884t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212221) c884tl c884tr (by decide +kernel) c884tl_closed c884tr_closed
noncomputable def c884 : VerifiedNonhalting4 := ⟨c884M,
  GhostNGram.check_neverHalts c884M c884S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c884t_closed)⟩
noncomputable def c885M : Machine 4 := unpackMachine4 7723513297
noncomputable def c885t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3c00f00f3c003e0c0c833f203cf800c1033040f30000c0f0303c33030fd
noncomputable def c885S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0x3c3f00), (unpackWindows 3 3 2 0xf0c0), c885t⟩
theorem c885t_closed : every (GhostNGram.checkLocal c885M c885S 2) c885t.values = true := by
  decide +kernel
noncomputable def c885 : VerifiedNonhalting4 := ⟨c885M,
  GhostNGram.check_neverHalts c885M c885S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c885t_closed)⟩
noncomputable def c886M : Machine 4 := unpackMachine4 7723513337
noncomputable def c886tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf0cfc3000c3033c0cfcc3cf000c3c300cc3ff0
noncomputable def c886tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33e0f3ccf23fc803e3ff4c32ff300c133f4f32
noncomputable def c886t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15564) c886tl c886tr
noncomputable def c886S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c886t⟩
theorem c886tl_closed : every (GhostNGram.checkLocal c886M c886S 1) c886tl.values = true := by
  decide +kernel
theorem c886tr_closed : every (GhostNGram.checkLocal c886M c886S 1) c886tr.values = true := by
  decide +kernel
theorem c886t_closed : every (GhostNGram.checkLocal c886M c886S 1) c886t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15564) c886tl c886tr (by decide +kernel) c886tl_closed c886tr_closed
noncomputable def c886 : VerifiedNonhalting4 := ⟨c886M,
  GhostNGram.check_neverHalts c886M c886S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c886t_closed)⟩
noncomputable def c887M : Machine 4 := unpackMachine4 7723513357
noncomputable def c887tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fcc0307c0cfc33cccfcc3cf000c3c300cc3ff0
noncomputable def c887tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf0f3cff200f833e30c8f323cf4cfd3ff4cf2
noncomputable def c887t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c887tl c887tr
noncomputable def c887S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c887t⟩
theorem c887tl_closed : every (GhostNGram.checkLocal c887M c887S 1) c887tl.values = true := by
  decide +kernel
theorem c887tr_closed : every (GhostNGram.checkLocal c887M c887S 1) c887tr.values = true := by
  decide +kernel
theorem c887t_closed : every (GhostNGram.checkLocal c887M c887S 1) c887t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c887tl c887tr (by decide +kernel) c887tl_closed c887tr_closed
noncomputable def c887 : VerifiedNonhalting4 := ⟨c887M,
  GhostNGram.check_neverHalts c887M c887S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c887t_closed)⟩
noncomputable def c888M : Machine 4 := unpackMachine4 7723513377
noncomputable def c888tlll : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 12 0x7aacca6446c36adab0446c2a7c0032c3c56fc003406436acca6446c7ab4000100c00007921a105644000060000000000600161c000060036b4000100c0001a9c1a10
noncomputable def c888tllr : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 12 0x2ae5ab740d456fdab740d47ab419974cc2ae4cb340d456fccb340d44abdbb56ec052bdbb56ec04abd9b56ec04abc199669852bc199669852bd9b56ec036b419974cc
noncomputable def c888tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 7 8430394819692) c888tlll c888tllr
noncomputable def c888tlrl : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 12 0x7aac00332453694cb36abd0000e0d0801082c0031e1d36ac00332450855ab080f4000000308017ab5bb574dc7ab59b574dc36b5bb574dc0854ca680f4000090d0801
noncomputable def c888tlrr : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 11 0x11a9c2a36085418f3e4a36ac00022227aac000222200107922a3608a5ab76abd082c0000e0208a4cb36abd3695ab76abd7a95ab76abd0010000160e
noncomputable def c888tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 7 8423717694141) c888tlrl c888tlrr
noncomputable def c888tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 7 3759601448156) c888tll c888tlr
noncomputable def c888trll : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 12 0x3694ca65e8a7a94ca65e8a2af4cb35a82566dab75a822af5ab75a8208541967a7e566c0035a8208559b57272001184052562af40035a5a0855bb57272566ccb35a82
noncomputable def c888trlr : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 11 0x566daba56b62af5aba56b62af400856b6566ccba56b62af4cba56b6566d8224aae2af58224aae7a95ab05e8a566d3224aae2af53224aae566c00856b6
noncomputable def c888trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 7 3751027957386) c888trll c888trlr
noncomputable def c888trrl : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 12 0x7aad9a036fe36adba036fe36ac1a036fe7aac1a036fe36ad9a036fe7aad9b57eea36adbb57eea7aac1997eea0855ba07ae636ac1997eea36ad9b57eea7aadbb57eea
noncomputable def c888trrr : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 11 0x566c1994caf2af41994caf2af5bb5609700119b538a70011bb538a7566d9b560972af59b5609708a4ca65f0208a5ab05f02001018f242f566dbb56097
noncomputable def c888trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 7 8430410544894) c888trrl c888trrr
noncomputable def c888tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 7 572734339814) c888trl c888trr
noncomputable def c888t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 7 4617949782) c888tl c888tr
noncomputable def c888S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 2 7 0x6addbb566d4cb36ac0ca66a701991e4818f000c000), (unpackWindows 11 2 7 0xabd7aacdab08a5ea5369559b085420b0010000), c888t⟩
theorem c888tlll_closed : every (GhostNGram.checkLocal c888M c888S 1) c888tlll.values = true := by
  decide +kernel
theorem c888tllr_closed : every (GhostNGram.checkLocal c888M c888S 1) c888tllr.values = true := by
  decide +kernel
theorem c888tll_closed : every (GhostNGram.checkLocal c888M c888S 1) c888tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 7 8430394819692) c888tlll c888tllr (by decide +kernel) c888tlll_closed c888tllr_closed
theorem c888tlrl_closed : every (GhostNGram.checkLocal c888M c888S 1) c888tlrl.values = true := by
  decide +kernel
theorem c888tlrr_closed : every (GhostNGram.checkLocal c888M c888S 1) c888tlrr.values = true := by
  decide +kernel
theorem c888tlr_closed : every (GhostNGram.checkLocal c888M c888S 1) c888tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 7 8423717694141) c888tlrl c888tlrr (by decide +kernel) c888tlrl_closed c888tlrr_closed
theorem c888tl_closed : every (GhostNGram.checkLocal c888M c888S 1) c888tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 7 3759601448156) c888tll c888tlr (by decide +kernel) c888tll_closed c888tlr_closed
theorem c888trll_closed : every (GhostNGram.checkLocal c888M c888S 1) c888trll.values = true := by
  decide +kernel
theorem c888trlr_closed : every (GhostNGram.checkLocal c888M c888S 1) c888trlr.values = true := by
  decide +kernel
theorem c888trl_closed : every (GhostNGram.checkLocal c888M c888S 1) c888trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 7 3751027957386) c888trll c888trlr (by decide +kernel) c888trll_closed c888trlr_closed
theorem c888trrl_closed : every (GhostNGram.checkLocal c888M c888S 1) c888trrl.values = true := by
  decide +kernel
theorem c888trrr_closed : every (GhostNGram.checkLocal c888M c888S 1) c888trrr.values = true := by
  decide +kernel
theorem c888trr_closed : every (GhostNGram.checkLocal c888M c888S 1) c888trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 7 8430410544894) c888trrl c888trrr (by decide +kernel) c888trrl_closed c888trrr_closed
theorem c888tr_closed : every (GhostNGram.checkLocal c888M c888S 1) c888tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 7 572734339814) c888trl c888trr (by decide +kernel) c888trl_closed c888trr_closed
theorem c888t_closed : every (GhostNGram.checkLocal c888M c888S 1) c888t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 7 4617949782) c888tl c888tr (by decide +kernel) c888tl_closed c888tr_closed
noncomputable def c888 : VerifiedNonhalting4 := ⟨c888M,
  GhostNGram.check_neverHalts c888M c888S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c888t_closed)⟩
noncomputable def c889M : Machine 4 := unpackMachine4 7723513437
noncomputable def c889tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x4d52000eaf3f548003abcaa6bd7c1a92a9a8df06a45fea37c1a917faf5f06a40001d7ea642a9a800048c5fea00012313548000180000000006008b38000180fd5200006000000f3a990
noncomputable def c889tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xaa6a01bd3d17fa806f4f422eefebfb01356bfafec0fd5afebfb008bf8003ae4fd5a01bfb008bff5fdabc4d5a01bfb01354f5fdabcfd5237f6af08bf8dfdabcfd53d7f6af08bb806fec0
noncomputable def c889tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1328367524540) c889tll c889tlr
noncomputable def c889trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x5febd7f5ed40458dfd7dd5fea37f5ed57fa80037a5aa6a37f5ed6a9af5fd7b50116000f2740003f5320100019d4c804045f5f0bfc5feafebd3d00458df0bfc0000000c806a9a80037a5
noncomputable def c889trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xfd52febe15c8bfbfaf85722fe01be15d354806f857fd5201be15d354bfaf8570008febf4bc045bfaffea011601e7fa800275fa5ce01160000e08002000058e00083ce97380020079d2f
noncomputable def c889tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 18779985885) c889trl c889trr
noncomputable def c889t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2927758079220) c889tl c889tr
noncomputable def c889S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x75fd1bfa3cebafd00797f5e01bc0018000), (unpackWindows 8 3 5 0x22febfd6a9a808bfd529aa40020000), c889t⟩
theorem c889tll_closed : every (GhostNGram.checkLocal c889M c889S 2) c889tll.values = true := by
  decide +kernel
theorem c889tlr_closed : every (GhostNGram.checkLocal c889M c889S 2) c889tlr.values = true := by
  decide +kernel
theorem c889tl_closed : every (GhostNGram.checkLocal c889M c889S 2) c889tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1328367524540) c889tll c889tlr (by decide +kernel) c889tll_closed c889tlr_closed
theorem c889trl_closed : every (GhostNGram.checkLocal c889M c889S 2) c889trl.values = true := by
  decide +kernel
theorem c889trr_closed : every (GhostNGram.checkLocal c889M c889S 2) c889trr.values = true := by
  decide +kernel
theorem c889tr_closed : every (GhostNGram.checkLocal c889M c889S 2) c889tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 18779985885) c889trl c889trr (by decide +kernel) c889trl_closed c889trr_closed
theorem c889t_closed : every (GhostNGram.checkLocal c889M c889S 2) c889t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2927758079220) c889tl c889tr (by decide +kernel) c889tl_closed c889tr_closed
noncomputable def c889 : VerifiedNonhalting4 := ⟨c889M,
  GhostNGram.check_neverHalts c889M c889S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c889t_closed)⟩
noncomputable def c890M : Machine 4 := unpackMachine4 7723513457
noncomputable def c890tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x30fdfc0f7ff3d0330400c13c304fcc13c3f0333ccccf00f30000c0f0303fcc0fcfc
noncomputable def c890tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf3fc3cf3c33c0f3ef3cf8fccf000f833f2ccfc830320f3f73cfdcc0cbc03e
noncomputable def c890t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209149) c890tl c890tr
noncomputable def c890S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xfcc3f00), (unpackWindows 5 3 2 0xfcc3f00), c890t⟩
theorem c890tl_closed : every (GhostNGram.checkLocal c890M c890S 2) c890tl.values = true := by
  decide +kernel
theorem c890tr_closed : every (GhostNGram.checkLocal c890M c890S 2) c890tr.values = true := by
  decide +kernel
theorem c890t_closed : every (GhostNGram.checkLocal c890M c890S 2) c890t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209149) c890tl c890tr (by decide +kernel) c890tl_closed c890tr_closed
noncomputable def c890 : VerifiedNonhalting4 := ⟨c890M,
  GhostNGram.check_neverHalts c890M c890S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c890t_closed)⟩
noncomputable def c891M : Machine 4 := unpackMachine4 7723513477
noncomputable def c891tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf3ff0f0f3f3000c3c300cc3cf0
noncomputable def c891tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfff7cfd3ff40c1fcf3cfcfff0cfd
noncomputable def c891tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3900) c891tll c891tlr
noncomputable def c891tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff3c3cf3f3fcfe0cfbf3efff803e3fcbff233cbc323ccbf32f3cbc3e
noncomputable def c891t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c891tl c891tr
noncomputable def c891S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c891t⟩
theorem c891tll_closed : every (GhostNGram.checkLocal c891M c891S 1) c891tll.values = true := by
  decide +kernel
theorem c891tlr_closed : every (GhostNGram.checkLocal c891M c891S 1) c891tlr.values = true := by
  decide +kernel
theorem c891tl_closed : every (GhostNGram.checkLocal c891M c891S 1) c891tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3900) c891tll c891tlr (by decide +kernel) c891tll_closed c891tlr_closed
theorem c891tr_closed : every (GhostNGram.checkLocal c891M c891S 1) c891tr.values = true := by
  decide +kernel
theorem c891t_closed : every (GhostNGram.checkLocal c891M c891S 1) c891t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c891tl c891tr (by decide +kernel) c891tl_closed c891tr_closed
noncomputable def c891 : VerifiedNonhalting4 := ⟨c891M,
  GhostNGram.check_neverHalts c891M c891S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c891t_closed)⟩
noncomputable def c892M : Machine 4 := unpackMachine4 7723513537
noncomputable def c892tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33c3cf03f0ffc3c3cfcc00f000c3c300cc3cf0
noncomputable def c892tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfd3ff40c10f04cfd0ff0ffc03f0cfcf3f3ffc
noncomputable def c892tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16188) c892tll c892tlr
noncomputable def c892trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3ef0f8ff2ffc803efcc8cf230cbc323ccbcf2
noncomputable def c892trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfcfff3cffefff83cf33fbcfe3cfbf3e03f83fe
noncomputable def c892tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 830) c892trl c892trr
noncomputable def c892t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c892tl c892tr
noncomputable def c892S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c892t⟩
theorem c892tll_closed : every (GhostNGram.checkLocal c892M c892S 1) c892tll.values = true := by
  decide +kernel
theorem c892tlr_closed : every (GhostNGram.checkLocal c892M c892S 1) c892tlr.values = true := by
  decide +kernel
theorem c892tl_closed : every (GhostNGram.checkLocal c892M c892S 1) c892tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16188) c892tll c892tlr (by decide +kernel) c892tll_closed c892tlr_closed
theorem c892trl_closed : every (GhostNGram.checkLocal c892M c892S 1) c892trl.values = true := by
  decide +kernel
theorem c892trr_closed : every (GhostNGram.checkLocal c892M c892S 1) c892trr.values = true := by
  decide +kernel
theorem c892tr_closed : every (GhostNGram.checkLocal c892M c892S 1) c892tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 830) c892trl c892trr (by decide +kernel) c892trl_closed c892trr_closed
theorem c892t_closed : every (GhostNGram.checkLocal c892M c892S 1) c892t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c892tl c892tr (by decide +kernel) c892tl_closed c892tr_closed
noncomputable def c892 : VerifiedNonhalting4 := ⟨c892M,
  GhostNGram.check_neverHalts c892M c892S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c892t_closed)⟩
noncomputable def c893M : Machine 4 := unpackMachine4 7723513557
noncomputable def c893tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfff3c3cfcf3cfcfcc3cf000c3c300cc3ff0
noncomputable def c893tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf3fc803e0cf8f3233f4ffd30c8cf2
noncomputable def c893t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c893tl c893tr
noncomputable def c893S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c893t⟩
theorem c893tl_closed : every (GhostNGram.checkLocal c893M c893S 1) c893tl.values = true := by
  decide +kernel
theorem c893tr_closed : every (GhostNGram.checkLocal c893M c893S 1) c893tr.values = true := by
  decide +kernel
theorem c893t_closed : every (GhostNGram.checkLocal c893M c893S 1) c893t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c893tl c893tr (by decide +kernel) c893tl_closed c893tr_closed
noncomputable def c893 : VerifiedNonhalting4 := ⟨c893M,
  GhostNGram.check_neverHalts c893M c893S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c893t_closed)⟩
noncomputable def c894M : Machine 4 := unpackMachine4 7723513577
noncomputable def c894tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cf0c3cf0f033cfcc3cf000c3c300cc3ff0
noncomputable def c894tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c323ff7ffd30c8cfdf3f3ffc0307cfd
noncomputable def c894tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16188) c894tll c894tlr
noncomputable def c894trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf803e30fbc3ef3c8ff2fcc80f233cbff2
noncomputable def c894trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcffff83cf3f3fcfefcf80fe33f8ffe
noncomputable def c894tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3902) c894trl c894trr
noncomputable def c894t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c894tl c894tr
noncomputable def c894S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c894t⟩
theorem c894tll_closed : every (GhostNGram.checkLocal c894M c894S 1) c894tll.values = true := by
  decide +kernel
theorem c894tlr_closed : every (GhostNGram.checkLocal c894M c894S 1) c894tlr.values = true := by
  decide +kernel
theorem c894tl_closed : every (GhostNGram.checkLocal c894M c894S 1) c894tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16188) c894tll c894tlr (by decide +kernel) c894tll_closed c894tlr_closed
theorem c894trl_closed : every (GhostNGram.checkLocal c894M c894S 1) c894trl.values = true := by
  decide +kernel
theorem c894trr_closed : every (GhostNGram.checkLocal c894M c894S 1) c894trr.values = true := by
  decide +kernel
theorem c894tr_closed : every (GhostNGram.checkLocal c894M c894S 1) c894tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3902) c894trl c894trr (by decide +kernel) c894trl_closed c894trr_closed
theorem c894t_closed : every (GhostNGram.checkLocal c894M c894S 1) c894t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c894tl c894tr (by decide +kernel) c894tl_closed c894tr_closed
noncomputable def c894 : VerifiedNonhalting4 := ⟨c894M,
  GhostNGram.check_neverHalts c894M c894S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c894t_closed)⟩
noncomputable def c895M : Machine 4 := unpackMachine4 9003513237
noncomputable def c895tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc07301cf30ccc0f30fcc033300c3033c3000c303000330cc
noncomputable def c895tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cfcf3c03e0fcb3f2c0f8c3203c8cc103070c133f70f2
noncomputable def c895t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3841) c895tl c895tr
noncomputable def c895S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c895t⟩
theorem c895tl_closed : every (GhostNGram.checkLocal c895M c895S 1) c895tl.values = true := by
  decide +kernel
theorem c895tr_closed : every (GhostNGram.checkLocal c895M c895S 1) c895tr.values = true := by
  decide +kernel
theorem c895t_closed : every (GhostNGram.checkLocal c895M c895S 1) c895t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3841) c895tl c895tr (by decide +kernel) c895tl_closed c895tr_closed
noncomputable def c895 : VerifiedNonhalting4 := ⟨c895M,
  GhostNGram.check_neverHalts c895M c895S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c895t_closed)⟩
noncomputable def c896M : Machine 4 := unpackMachine4 9003513277
noncomputable def c896tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30fd0fc073f010030730cc000c0f0300c3300f01
noncomputable def c896tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30f3cc03e00f3cc3f20c0cb303200fc8003e
noncomputable def c896t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209149) c896tl c896tr
noncomputable def c896S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xcc3300), c896t⟩
theorem c896tl_closed : every (GhostNGram.checkLocal c896M c896S 2) c896tl.values = true := by
  decide +kernel
theorem c896tr_closed : every (GhostNGram.checkLocal c896M c896S 2) c896tr.values = true := by
  decide +kernel
theorem c896t_closed : every (GhostNGram.checkLocal c896M c896S 2) c896t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209149) c896tl c896tr (by decide +kernel) c896tl_closed c896tr_closed
noncomputable def c896 : VerifiedNonhalting4 := ⟨c896M,
  GhostNGram.check_neverHalts c896M c896S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c896t_closed)⟩
noncomputable def c897M : Machine 4 := unpackMachine4 9003513337
noncomputable def c897tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf330fccfc3030c3c30ccc3033ff00033f3000c3c30f3c3c0c
noncomputable def c897tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33e0f3cff233c83f200f8c323cc8cfd0c040c13ff40f2
noncomputable def c897t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16332) c897tl c897tr
noncomputable def c897S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c897t⟩
theorem c897tl_closed : every (GhostNGram.checkLocal c897M c897S 1) c897tl.values = true := by
  decide +kernel
theorem c897tr_closed : every (GhostNGram.checkLocal c897M c897S 1) c897tr.values = true := by
  decide +kernel
theorem c897t_closed : every (GhostNGram.checkLocal c897M c897S 1) c897t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16332) c897tl c897tr (by decide +kernel) c897tl_closed c897tr_closed
noncomputable def c897 : VerifiedNonhalting4 := ⟨c897M,
  GhostNGram.check_neverHalts c897M c897S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c897t_closed)⟩
noncomputable def c898M : Machine 4 := unpackMachine4 9003513477
noncomputable def c898tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xcb80037c4bbee000df12efbd1727ac032e38d1eb2efb8e347ac032f25c9eb2efbc9727ac0000000060089380001807a4e00006000cbd1727ac
noncomputable def c898tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xcb8e345bdbbee38d16f6efbc9725bd032f45c96f6efbd1725bd000125c98c40005172631000038d1844044800389dbbd2000e2740cbc9725bd
noncomputable def c898tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 12801) c898tll c898tlr
noncomputable def c898trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x1f77c68bbca001801c6f49f77ae4bbca00191a2ef29977c68bbca7dde00012380062e4bbcabbd20000e08002000048e65de0001239977ae4bbca
noncomputable def c898trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x7ddf1a2e57df77ae4b95f00191a2e57d977c68b95f7dde01c689c0062e4b95f7dde01c6f480020071a2765de01c689d977ae4b95f
noncomputable def c898tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1750065421266) c898trl c898trr
noncomputable def c898t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 18387829634) c898tl c898tr
noncomputable def c898S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0x1c6945ca4b900718d16b92c0018000), (unpackWindows 9 3 5 0x5df7032efbbd977800cbbd202240020000), c898t⟩
theorem c898tll_closed : every (GhostNGram.checkLocal c898M c898S 2) c898tll.values = true := by
  decide +kernel
theorem c898tlr_closed : every (GhostNGram.checkLocal c898M c898S 2) c898tlr.values = true := by
  decide +kernel
theorem c898tl_closed : every (GhostNGram.checkLocal c898M c898S 2) c898tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 12801) c898tll c898tlr (by decide +kernel) c898tll_closed c898tlr_closed
theorem c898trl_closed : every (GhostNGram.checkLocal c898M c898S 2) c898trl.values = true := by
  decide +kernel
theorem c898trr_closed : every (GhostNGram.checkLocal c898M c898S 2) c898trr.values = true := by
  decide +kernel
theorem c898tr_closed : every (GhostNGram.checkLocal c898M c898S 2) c898tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1750065421266) c898trl c898trr (by decide +kernel) c898trl_closed c898trr_closed
theorem c898t_closed : every (GhostNGram.checkLocal c898M c898S 2) c898t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 18387829634) c898tl c898tr (by decide +kernel) c898tl_closed c898tr_closed
noncomputable def c898 : VerifiedNonhalting4 := ⟨c898M,
  GhostNGram.check_neverHalts c898M c898S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c898t_closed)⟩
noncomputable def c899M : Machine 4 := unpackMachine4 9003513577
noncomputable def c899tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x9ad2000e2766b98e36aad000038d98440ccdab67d40000000c804044800389d033238d9f500cc80037c49af238d9f5169380001800000000060089380001809af2000df126bcdab67d4
noncomputable def c899tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0xc98e365be9ae76ad96f80c980035be64d6000123a6b980035be9ae638d96fa6b48000382000800012380005ab66319ae76adaab40c9dab6aad01120000e09735800048e
noncomputable def c899tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 54104648365) c899tll c899tlr
noncomputable def c899trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x6006f9e65cd71b3e799735806f9e664d75b5736800656d5cda64d601be799935c6d5cda00191b573680060071cda5cd601c73699358071cda5cd71b57369735d6d5cda
noncomputable def c899trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x1935d6d5b4f00195b56d3c00646d5b4f5cd71b56d3d935c6d5b4f5cd75b56d3c0020071b275cd601c6c9d935d6cf9e600191b3e799735d6cf9e600195b3e7999358071b27
noncomputable def c899tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1732422466022) c899trl c899trr
noncomputable def c899t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 54184863166) c899tl c899tr
noncomputable def c899S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x16ad871b56d58daa01c40018000), (unpackWindows 9 3 5 0x1939ae60031935ae6b9ad202240020000), c899t⟩
theorem c899tll_closed : every (GhostNGram.checkLocal c899M c899S 2) c899tll.values = true := by
  decide +kernel
theorem c899tlr_closed : every (GhostNGram.checkLocal c899M c899S 2) c899tlr.values = true := by
  decide +kernel
theorem c899tl_closed : every (GhostNGram.checkLocal c899M c899S 2) c899tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 54104648365) c899tll c899tlr (by decide +kernel) c899tll_closed c899tlr_closed
theorem c899trl_closed : every (GhostNGram.checkLocal c899M c899S 2) c899trl.values = true := by
  decide +kernel
theorem c899trr_closed : every (GhostNGram.checkLocal c899M c899S 2) c899trr.values = true := by
  decide +kernel
theorem c899tr_closed : every (GhostNGram.checkLocal c899M c899S 2) c899tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1732422466022) c899trl c899trr (by decide +kernel) c899trl_closed c899trr_closed
theorem c899t_closed : every (GhostNGram.checkLocal c899M c899S 2) c899t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 54184863166) c899tl c899tr (by decide +kernel) c899tl_closed c899tr_closed
noncomputable def c899 : VerifiedNonhalting4 := ⟨c899M,
  GhostNGram.check_neverHalts c899M c899S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c899t_closed)⟩
noncomputable def c900M : Machine 4 := unpackMachine4 9003513597
noncomputable def c900t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33c3cf0fc8c3203c803e0304ffc0c04c3c00c3c3033f0cfd
noncomputable def c900S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c900t⟩
theorem c900t_closed : every (GhostNGram.checkLocal c900M c900S 1) c900t.values = true := by
  decide +kernel
noncomputable def c900 : VerifiedNonhalting4 := ⟨c900M,
  GhostNGram.check_neverHalts c900M c900S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c900t_closed)⟩
noncomputable def c901M : Machine 4 := unpackMachine4 10411513217
noncomputable def c901t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c30f3c3320ff4c3200f80c103f4cf000c3c303fc0cfd
noncomputable def c901S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c901t⟩
theorem c901t_closed : every (GhostNGram.checkLocal c901M c901S 1) c901t.values = true := by
  decide +kernel
noncomputable def c901 : VerifiedNonhalting4 := ⟨c901M,
  GhostNGram.check_neverHalts c901M c901S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c901t_closed)⟩
noncomputable def c902M : Machine 4 := unpackMachine4 10539513217
noncomputable def c902t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcf0f3c03e30c83320f0c0c133f4cf000c3c303fc03fd
noncomputable def c902S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c902t⟩
theorem c902t_closed : every (GhostNGram.checkLocal c902M c902S 1) c902t.values = true := by
  decide +kernel
noncomputable def c902 : VerifiedNonhalting4 := ⟨c902M,
  GhostNGram.check_neverHalts c902M c902S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c902t_closed)⟩
noncomputable def c903M : Machine 4 := unpackMachine4 10795513217
noncomputable def c903t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0c3cf30c833200f80c133f4cf000c3c303fc03fd
noncomputable def c903S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c903t⟩
theorem c903t_closed : every (GhostNGram.checkLocal c903M c903S 1) c903t.values = true := by
  decide +kernel
noncomputable def c903 : VerifiedNonhalting4 := ⟨c903M,
  GhostNGram.check_neverHalts c903M c903S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c903t_closed)⟩
noncomputable def c904M : Machine 4 := unpackMachine4 10859513217
noncomputable def c904tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf3f40ffd3ffc000c10c3f433f03cfc0fc30000c0f0303fcc03ff0
noncomputable def c904tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf3c0fcf0300c0f0303f0c003e030f80f320c0c83c320fcc80003
noncomputable def c904t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16381) c904tl c904tr
noncomputable def c904S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 2 3 2 0xc0), c904t⟩
theorem c904tl_closed : every (GhostNGram.checkLocal c904M c904S 2) c904tl.values = true := by
  decide +kernel
theorem c904tr_closed : every (GhostNGram.checkLocal c904M c904S 2) c904tr.values = true := by
  decide +kernel
theorem c904t_closed : every (GhostNGram.checkLocal c904M c904S 2) c904t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16381) c904tl c904tr (by decide +kernel) c904tl_closed c904tr_closed
noncomputable def c904 : VerifiedNonhalting4 := ⟨c904M,
  GhostNGram.check_neverHalts c904M c904S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c904t_closed)⟩
noncomputable def c905M : Machine 4 := unpackMachine4 11051513217
noncomputable def c905t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f30f3c3323ff4c3200f80c133f4cf000c3c303fc03fd
noncomputable def c905S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c905t⟩
theorem c905t_closed : every (GhostNGram.checkLocal c905M c905S 1) c905t.values = true := by
  decide +kernel
noncomputable def c905 : VerifiedNonhalting4 := ⟨c905M,
  GhostNGram.check_neverHalts c905M c905S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c905t_closed)⟩
noncomputable def c906M : Machine 4 := unpackMachine4 11499513217
noncomputable def c906t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfcc3cf30c833200f80c133f4cf000c3c303fc03fd
noncomputable def c906S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c906t⟩
theorem c906t_closed : every (GhostNGram.checkLocal c906M c906S 1) c906t.values = true := by
  decide +kernel
noncomputable def c906 : VerifiedNonhalting4 := ⟨c906M,
  GhostNGram.check_neverHalts c906M c906S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c906t_closed)⟩
noncomputable def c907M : Machine 4 := unpackMachine4 11627513217
noncomputable def c907tlll : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 9 0x5957d58875939a562005a26958875989a5621d643355380000000c0091c00030000a0cd54e0058e69588
noncomputable def c907tllr : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 9 0x2574d55f650007d58165074d55f6581d3557d94000d55029000003100442400cd1d4c90033474001a56059
noncomputable def c907tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 126254306696) c907tlll c907tllr
noncomputable def c907tlrl : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 9 0x1d4c00090e1090001c09324000702004000243a075f55f6581d6957d96575a55f6541d7d57d96575f55f65
noncomputable def c907tlrr : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 8 0x2055f7558082269d5676589a7558080e69d5695d0034cd8040335d567650cd7559d94e69d56
noncomputable def c907tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 70665687862) c907tlrl c907tlrr
noncomputable def c907tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 70693248869) c907tll c907tlr
noncomputable def c907trll : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 9 0x2075a5657e95d7e265aa074d5657e95d35595fa575a8996a81d34e65aa574d3996a81d6a265aa075f8996a
noncomputable def c907trlr : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 8 0x41d34e693c001a896430007e2590c010334e2781d7d595fa575f5657e00034e284dd4c334e27
noncomputable def c907trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 160887563646) c907trll c907trlr
noncomputable def c907trrl : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 9 0x8157e27702089a89ddd9626a27701055f89ddd94e6a27795d34e693c040e6a27702039a89dc04226a277
noncomputable def c907trrr : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 8 0x95d7e26a5d075f89a9781d7e26a5e075a89a970006a25a0c001f8968341d6a26a5e575a89a97
noncomputable def c907trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 127059616375) c907trrl c907trrr
noncomputable def c907tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 139398978127) c907trl c907trr
noncomputable def c907t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 127059615062) c907tl c907tr
noncomputable def c907S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 2 6 0x7e26a255f89a39a7d569535534e0cd003000), (unpackWindows 11 2 6 0x76502095d81d41d7530104c9109004000), c907t⟩
theorem c907tlll_closed : every (GhostNGram.checkLocal c907M c907S 1) c907tlll.values = true := by
  decide +kernel
theorem c907tllr_closed : every (GhostNGram.checkLocal c907M c907S 1) c907tllr.values = true := by
  decide +kernel
theorem c907tll_closed : every (GhostNGram.checkLocal c907M c907S 1) c907tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 126254306696) c907tlll c907tllr (by decide +kernel) c907tlll_closed c907tllr_closed
theorem c907tlrl_closed : every (GhostNGram.checkLocal c907M c907S 1) c907tlrl.values = true := by
  decide +kernel
theorem c907tlrr_closed : every (GhostNGram.checkLocal c907M c907S 1) c907tlrr.values = true := by
  decide +kernel
theorem c907tlr_closed : every (GhostNGram.checkLocal c907M c907S 1) c907tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 70665687862) c907tlrl c907tlrr (by decide +kernel) c907tlrl_closed c907tlrr_closed
theorem c907tl_closed : every (GhostNGram.checkLocal c907M c907S 1) c907tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 70693248869) c907tll c907tlr (by decide +kernel) c907tll_closed c907tlr_closed
theorem c907trll_closed : every (GhostNGram.checkLocal c907M c907S 1) c907trll.values = true := by
  decide +kernel
theorem c907trlr_closed : every (GhostNGram.checkLocal c907M c907S 1) c907trlr.values = true := by
  decide +kernel
theorem c907trl_closed : every (GhostNGram.checkLocal c907M c907S 1) c907trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 160887563646) c907trll c907trlr (by decide +kernel) c907trll_closed c907trlr_closed
theorem c907trrl_closed : every (GhostNGram.checkLocal c907M c907S 1) c907trrl.values = true := by
  decide +kernel
theorem c907trrr_closed : every (GhostNGram.checkLocal c907M c907S 1) c907trrr.values = true := by
  decide +kernel
theorem c907trr_closed : every (GhostNGram.checkLocal c907M c907S 1) c907trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 127059616375) c907trrl c907trrr (by decide +kernel) c907trrl_closed c907trrr_closed
theorem c907tr_closed : every (GhostNGram.checkLocal c907M c907S 1) c907tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 139398978127) c907trl c907trr (by decide +kernel) c907trl_closed c907trr_closed
theorem c907t_closed : every (GhostNGram.checkLocal c907M c907S 1) c907t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 127059615062) c907tl c907tr (by decide +kernel) c907tl_closed c907tr_closed
noncomputable def c907 : VerifiedNonhalting4 := ⟨c907M,
  GhostNGram.check_neverHalts c907M c907S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c907t_closed)⟩
noncomputable def c908M : Machine 4 := unpackMachine4 11947513217
noncomputable def c908tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30fd3cfc0fff000304fc30000c0f030030c0ff30
noncomputable def c908tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfcf030f80f0300f3c3f320fff430320f0c8003e
noncomputable def c908t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15613) c908tl c908tr
noncomputable def c908S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 2 3 2 0xc0), c908t⟩
theorem c908tl_closed : every (GhostNGram.checkLocal c908M c908S 2) c908tl.values = true := by
  decide +kernel
theorem c908tr_closed : every (GhostNGram.checkLocal c908M c908S 2) c908tr.values = true := by
  decide +kernel
theorem c908t_closed : every (GhostNGram.checkLocal c908M c908S 2) c908t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15613) c908tl c908tr (by decide +kernel) c908tl_closed c908tr_closed
noncomputable def c908 : VerifiedNonhalting4 := ⟨c908M,
  GhostNGram.check_neverHalts c908M c908S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c908t_closed)⟩
noncomputable def c909M : Machine 4 := unpackMachine4 12075513217
noncomputable def c909tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33f400c10c3f433f0000c0f0300fcc03ff0
noncomputable def c909tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf3c03c303f0c003e0c0c80c3203cc80f03
noncomputable def c909t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4093) c909tl c909tr
noncomputable def c909S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 2 3 2 0xc0), c909t⟩
theorem c909tl_closed : every (GhostNGram.checkLocal c909M c909S 2) c909tl.values = true := by
  decide +kernel
theorem c909tr_closed : every (GhostNGram.checkLocal c909M c909S 2) c909tr.values = true := by
  decide +kernel
theorem c909t_closed : every (GhostNGram.checkLocal c909M c909S 2) c909t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4093) c909tl c909tr (by decide +kernel) c909tl_closed c909tr_closed
noncomputable def c909 : VerifiedNonhalting4 := ⟨c909M,
  GhostNGram.check_neverHalts c909M c909S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c909t_closed)⟩
noncomputable def c910M : Machine 4 := unpackMachine4 14123513237
noncomputable def c910t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffcffccfd30c803e33300c100c3c30c0330c1
noncomputable def c910S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c910t⟩
theorem c910t_closed : every (GhostNGram.checkLocal c910M c910S 1) c910t.values = true := by
  decide +kernel
noncomputable def c910 : VerifiedNonhalting4 := ⟨c910M,
  GhostNGram.check_neverHalts c910M c910S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c910t_closed)⟩
noncomputable def c911M : Machine 4 := unpackMachine4 14123513277
noncomputable def c911t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffcffcc3200fb03e03070c100c3c303330cfd
noncomputable def c911S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c911t⟩
theorem c911t_closed : every (GhostNGram.checkLocal c911M c911S 1) c911t.values = true := by
  decide +kernel
noncomputable def c911 : VerifiedNonhalting4 := ⟨c911M,
  GhostNGram.check_neverHalts c911M c911S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c911t_closed)⟩
noncomputable def c912M : Machine 4 := unpackMachine4 14123513337
noncomputable def c912tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfc30cccf03030c3c33ff00033f3000c3c30f3c0c0c
noncomputable def c912tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcf83ff33c8ff200f8ffd30c80c13f33fcc33f4f32
noncomputable def c912t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15564) c912tl c912tr
noncomputable def c912S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c912t⟩
theorem c912tl_closed : every (GhostNGram.checkLocal c912M c912S 1) c912tl.values = true := by
  decide +kernel
theorem c912tr_closed : every (GhostNGram.checkLocal c912M c912S 1) c912tr.values = true := by
  decide +kernel
theorem c912t_closed : every (GhostNGram.checkLocal c912M c912S 1) c912t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15564) c912tl c912tr (by decide +kernel) c912tl_closed c912tr_closed
noncomputable def c912 : VerifiedNonhalting4 := ⟨c912M,
  GhostNGram.check_neverHalts c912M c912S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c912t_closed)⟩
noncomputable def c913M : Machine 4 := unpackMachine4 14123513377
noncomputable def c913tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0c8cfdf3f4c323333ccc00c3c30f0300c1
noncomputable def c913tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffff3e0ffcffff0f833ef3c803e30f8f3e
noncomputable def c913t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c913tl c913tr
noncomputable def c913S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c913t⟩
theorem c913tl_closed : every (GhostNGram.checkLocal c913M c913S 1) c913tl.values = true := by
  decide +kernel
theorem c913tr_closed : every (GhostNGram.checkLocal c913M c913S 1) c913tr.values = true := by
  decide +kernel
theorem c913t_closed : every (GhostNGram.checkLocal c913M c913S 1) c913t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c913tl c913tr (by decide +kernel) c913tl_closed c913tr_closed
noncomputable def c913 : VerifiedNonhalting4 := ⟨c913M,
  GhostNGram.check_neverHalts c913M c913S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c913t_closed)⟩
noncomputable def c914M : Machine 4 := unpackMachine4 14123513437
noncomputable def c914t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffffffc03ef3f4c320fffcfc0307c3c00c3c3033f0cfd
noncomputable def c914S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c914t⟩
theorem c914t_closed : every (GhostNGram.checkLocal c914M c914S 1) c914t.values = true := by
  decide +kernel
noncomputable def c914 : VerifiedNonhalting4 := ⟨c914M,
  GhostNGram.check_neverHalts c914M c914S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c914t_closed)⟩
noncomputable def c915M : Machine 4 := unpackMachine4 14123513477
noncomputable def c915t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fffffff0fbc3200f83fff3f40c133f4cfc00c3c30f3f0c32
noncomputable def c915S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c915t⟩
theorem c915t_closed : every (GhostNGram.checkLocal c915M c915S 1) c915t.values = true := by
  decide +kernel
noncomputable def c915 : VerifiedNonhalting4 := ⟨c915M,
  GhostNGram.check_neverHalts c915M c915S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c915t_closed)⟩
noncomputable def c916M : Machine 4 := unpackMachine4 14123513497
noncomputable def c916t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfffffffc3f30c803e0ffc0c133f4cfc00c3c30f3f3cfd
noncomputable def c916S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c916t⟩
theorem c916t_closed : every (GhostNGram.checkLocal c916M c916S 1) c916t.values = true := by
  decide +kernel
noncomputable def c916 : VerifiedNonhalting4 := ⟨c916M,
  GhostNGram.check_neverHalts c916M c916S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c916t_closed)⟩
noncomputable def c917M : Machine 4 := unpackMachine4 14123513537
noncomputable def c917tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cfd30c83c1fff00c133f7cfc0ff03f000c3c3033f0ffc
noncomputable def c917tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ffffff3ffbffe0ffccfef3fbc3e00f8c3e03f83fe
noncomputable def c917t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c917tl c917tr
noncomputable def c917S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c917t⟩
theorem c917tl_closed : every (GhostNGram.checkLocal c917M c917S 1) c917tl.values = true := by
  decide +kernel
theorem c917tr_closed : every (GhostNGram.checkLocal c917M c917S 1) c917tr.values = true := by
  decide +kernel
theorem c917t_closed : every (GhostNGram.checkLocal c917M c917S 1) c917t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c917tl c917tr (by decide +kernel) c917tl_closed c917tr_closed
noncomputable def c917 : VerifiedNonhalting4 := ⟨c917M,
  GhostNGram.check_neverHalts c917M c917S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c917t_closed)⟩
noncomputable def c918M : Machine 4 := unpackMachine4 14123513577
noncomputable def c918tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3233f7cfd30cbcfc00c3c3033f00c1
noncomputable def c918tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffffff83ff3ffc3fef0f8cfef3f8ffe
noncomputable def c918t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c918tl c918tr
noncomputable def c918S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c918t⟩
theorem c918tl_closed : every (GhostNGram.checkLocal c918M c918S 1) c918tl.values = true := by
  decide +kernel
theorem c918tr_closed : every (GhostNGram.checkLocal c918M c918S 1) c918tr.values = true := by
  decide +kernel
theorem c918t_closed : every (GhostNGram.checkLocal c918M c918S 1) c918t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c918tl c918tr (by decide +kernel) c918tl_closed c918tr_closed
noncomputable def c918 : VerifiedNonhalting4 := ⟨c918M,
  GhostNGram.check_neverHalts c918M c918S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c918t_closed)⟩
noncomputable def c919M : Machine 4 := unpackMachine4 14123513597
noncomputable def c919t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcc3200f80c100c3c3033f0cfd
noncomputable def c919S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c919t⟩
theorem c919t_closed : every (GhostNGram.checkLocal c919M c919S 1) c919t.values = true := by
  decide +kernel
noncomputable def c919 : VerifiedNonhalting4 := ⟨c919M,
  GhostNGram.check_neverHalts c919M c919S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c919t_closed)⟩
noncomputable def c920M : Machine 4 := unpackMachine4 15403513217
noncomputable def c920t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3ff30c803e0304030f0c0cfd
noncomputable def c920S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c920t⟩
theorem c920t_closed : every (GhostNGram.checkLocal c920M c920S 1) c920t.values = true := by
  decide +kernel
noncomputable def c920 : VerifiedNonhalting4 := ⟨c920M,
  GhostNGram.check_neverHalts c920M c920S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c920t_closed)⟩
noncomputable def c921M : Machine 4 := unpackMachine4 16683513217
noncomputable def c921t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fffffff3fbc3e33f83fff0cbcfd30c80c100c3c3033f403e
noncomputable def c921S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c921t⟩
theorem c921t_closed : every (GhostNGram.checkLocal c921M c921S 1) c921t.values = true := by
  decide +kernel
noncomputable def c921 : VerifiedNonhalting4 := ⟨c921M,
  GhostNGram.check_neverHalts c921M c921S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c921t_closed)⟩
noncomputable def c922M : Machine 4 := unpackMachine4 18027513217
noncomputable def c922tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30cbcc133f7cfd03070c100c3030f0c0cc1
noncomputable def c922tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff0fff3ff3ffccffc0fbc03f0ffcff
noncomputable def c922t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c922tl c922tr
noncomputable def c922S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c922t⟩
theorem c922tl_closed : every (GhostNGram.checkLocal c922M c922S 1) c922tl.values = true := by
  decide +kernel
theorem c922tr_closed : every (GhostNGram.checkLocal c922M c922S 1) c922tr.values = true := by
  decide +kernel
theorem c922t_closed : every (GhostNGram.checkLocal c922M c922S 1) c922t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c922tl c922tr (by decide +kernel) c922tl_closed c922tr_closed
noncomputable def c922 : VerifiedNonhalting4 := ⟨c922M,
  GhostNGram.check_neverHalts c922M c922S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c922t_closed)⟩
noncomputable def c923M : Machine 4 := unpackMachine4 18091513217
noncomputable def c923tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc8c32c3f4cfdf3f40c1c307c3000c0c30c0040fd
noncomputable def c923tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fffffff3fc3ffcffffc3f0ff3c3f00c3c33f0ccff
noncomputable def c923t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c923tl c923tr
noncomputable def c923S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c923t⟩
theorem c923tl_closed : every (GhostNGram.checkLocal c923M c923S 1) c923tl.values = true := by
  decide +kernel
theorem c923tr_closed : every (GhostNGram.checkLocal c923M c923S 1) c923tr.values = true := by
  decide +kernel
theorem c923t_closed : every (GhostNGram.checkLocal c923M c923S 1) c923t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c923tl c923tr (by decide +kernel) c923tl_closed c923tr_closed
noncomputable def c923 : VerifiedNonhalting4 := ⟨c923M,
  GhostNGram.check_neverHalts c923M c923S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c923t_closed)⟩
noncomputable def c924M : Machine 4 := unpackMachine4 18155513217
noncomputable def c924tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf8c3e30cbcfdc0cbc32c3f70c103f7c3000c0c300304cfd
noncomputable def c924tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffffffc3ff33ffcffcffcfc3ff0c3c3c3fbc03cf0fc3f
noncomputable def c924t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c924tl c924tr
noncomputable def c924S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c924t⟩
theorem c924tl_closed : every (GhostNGram.checkLocal c924M c924S 1) c924tl.values = true := by
  decide +kernel
theorem c924tr_closed : every (GhostNGram.checkLocal c924M c924S 1) c924tr.values = true := by
  decide +kernel
theorem c924t_closed : every (GhostNGram.checkLocal c924M c924S 1) c924t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c924tl c924tr (by decide +kernel) c924tl_closed c924tr_closed
noncomputable def c924 : VerifiedNonhalting4 := ⟨c924M,
  GhostNGram.check_neverHalts c924M c924S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c924t_closed)⟩
noncomputable def c925M : Machine 4 := unpackMachine4 18411513217
noncomputable def c925tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3e33f7cfd30c8c3d00c3c300307c3d
noncomputable def c925tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccff30ffc3f03ffcff
noncomputable def c925t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15363) c925tl c925tr
noncomputable def c925S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c925t⟩
theorem c925tl_closed : every (GhostNGram.checkLocal c925M c925S 1) c925tl.values = true := by
  decide +kernel
theorem c925tr_closed : every (GhostNGram.checkLocal c925M c925S 1) c925tr.values = true := by
  decide +kernel
theorem c925t_closed : every (GhostNGram.checkLocal c925M c925S 1) c925t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15363) c925tl c925tr (by decide +kernel) c925tl_closed c925tr_closed
noncomputable def c925 : VerifiedNonhalting4 := ⟨c925M,
  GhostNGram.check_neverHalts c925M c925S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c925t_closed)⟩
noncomputable def c926M : Machine 4 := unpackMachine4 18475513217
noncomputable def c926tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf8c32f0c8cfd00c3c300307cfd
noncomputable def c926tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccfff0fbc03f0ffcff
noncomputable def c926t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c926tl c926tr
noncomputable def c926S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c926t⟩
theorem c926tl_closed : every (GhostNGram.checkLocal c926M c926S 1) c926tl.values = true := by
  decide +kernel
theorem c926tr_closed : every (GhostNGram.checkLocal c926M c926S 1) c926tr.values = true := by
  decide +kernel
theorem c926t_closed : every (GhostNGram.checkLocal c926M c926S 1) c926t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c926tl c926tr (by decide +kernel) c926tl_closed c926tr_closed
noncomputable def c926 : VerifiedNonhalting4 := ⟨c926M,
  GhostNGram.check_neverHalts c926M c926S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c926t_closed)⟩
noncomputable def c927M : Machine 4 := unpackMachine4 18667513217
noncomputable def c927t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fffffff3ffc3f33fc3ff00fbcfd30c80c100c3c3033f7c33
noncomputable def c927S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c927t⟩
theorem c927t_closed : every (GhostNGram.checkLocal c927M c927S 1) c927t.values = true := by
  decide +kernel
noncomputable def c927 : VerifiedNonhalting4 := ⟨c927M,
  GhostNGram.check_neverHalts c927M c927S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c927t_closed)⟩
noncomputable def c928M : Machine 4 := unpackMachine4 18731513217
noncomputable def c928tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0c8c32c3f4cfdf3f40c1c307c3000c0c30f0040fd
noncomputable def c928tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fffffff3fc3ffcfffff3f0ff3f3f0cc3f33fcccff
noncomputable def c928t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c928tl c928tr
noncomputable def c928S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c928t⟩
theorem c928tl_closed : every (GhostNGram.checkLocal c928M c928S 1) c928tl.values = true := by
  decide +kernel
theorem c928tr_closed : every (GhostNGram.checkLocal c928M c928S 1) c928tr.values = true := by
  decide +kernel
theorem c928t_closed : every (GhostNGram.checkLocal c928M c928S 1) c928t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c928tl c928tr (by decide +kernel) c928tl_closed c928tr_closed
noncomputable def c928 : VerifiedNonhalting4 := ⟨c928M,
  GhostNGram.check_neverHalts c928M c928S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c928t_closed)⟩
noncomputable def c929M : Machine 4 := unpackMachine4 18795513217
noncomputable def c929t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fff0ffcfff33ffc33f0ffcfff0cbcfd30c80c100c3c3033f403e
noncomputable def c929S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c929t⟩
theorem c929t_closed : every (GhostNGram.checkLocal c929M c929S 1) c929t.values = true := by
  decide +kernel
noncomputable def c929 : VerifiedNonhalting4 := ⟨c929M,
  GhostNGram.check_neverHalts c929M c929S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c929t_closed)⟩
noncomputable def c930M : Machine 4 := unpackMachine4 19051513217
noncomputable def c930t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fffffff3ffc3f33fc3ff00fbcfd30c80c100c3c3033f7c33
noncomputable def c930S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c930t⟩
theorem c930t_closed : every (GhostNGram.checkLocal c930M c930S 1) c930t.values = true := by
  decide +kernel
noncomputable def c930 : VerifiedNonhalting4 := ⟨c930M,
  GhostNGram.check_neverHalts c930M c930S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c930t_closed)⟩
noncomputable def c931M : Machine 4 := unpackMachine4 19115513217
noncomputable def c931tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3e30cbc3200f8cfd00c3c300307cfd
noncomputable def c931tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccfff3fbc33f0ffcff
noncomputable def c931t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c931tl c931tr
noncomputable def c931S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c931t⟩
theorem c931tl_closed : every (GhostNGram.checkLocal c931M c931S 1) c931tl.values = true := by
  decide +kernel
theorem c931tr_closed : every (GhostNGram.checkLocal c931M c931S 1) c931tr.values = true := by
  decide +kernel
theorem c931t_closed : every (GhostNGram.checkLocal c931M c931S 1) c931t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c931tl c931tr (by decide +kernel) c931tl_closed c931tr_closed
noncomputable def c931 : VerifiedNonhalting4 := ⟨c931M,
  GhostNGram.check_neverHalts c931M c931S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c931t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part119
