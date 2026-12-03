import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part011
noncomputable def c31M : Machine 4 := unpackMachine4 21313833487
noncomputable def c31tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3010034cfcf3f00010300c3c0000c00f0000fc
noncomputable def c31tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0ffc3300fcc3ff0c80f2f03403230c8033
noncomputable def c31t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c31tl c31tr
noncomputable def c31S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c31t⟩
theorem c31tl_closed : every (GhostNGram.checkLocal c31M c31S 1) c31tl.values = true := by
  decide +kernel
theorem c31tr_closed : every (GhostNGram.checkLocal c31M c31S 1) c31tr.values = true := by
  decide +kernel
theorem c31t_closed : every (GhostNGram.checkLocal c31M c31S 1) c31t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c31tl c31tr (by decide +kernel) c31tl_closed c31tr_closed
noncomputable def c31 : VerifiedNonhalting4 := ⟨c31M,
  GhostNGram.check_neverHalts c31M c31S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c31t_closed)⟩
noncomputable def c32M : Machine 4 := unpackMachine4 21313833547
noncomputable def c32tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xd00043013cf0c3cf0f3f3c3303f000303c000000c003c03cc0
noncomputable def c32tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfc33f00cc0f233c83330cc803230c80cd0c34f0d3334f32
noncomputable def c32t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c32tl c32tr
noncomputable def c32S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c32t⟩
theorem c32tl_closed : every (GhostNGram.checkLocal c32M c32S 1) c32tl.values = true := by
  decide +kernel
theorem c32tr_closed : every (GhostNGram.checkLocal c32M c32S 1) c32tr.values = true := by
  decide +kernel
theorem c32t_closed : every (GhostNGram.checkLocal c32M c32S 1) c32t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c32tl c32tr (by decide +kernel) c32tl_closed c32tr_closed
noncomputable def c32 : VerifiedNonhalting4 := ⟨c32M,
  GhostNGram.check_neverHalts c32M c32S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c32t_closed)⟩
noncomputable def c33M : Machine 4 := unpackMachine4 21313833587
noncomputable def c33tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc04cfc3ff000103003c00000c00f000c3c
noncomputable def c33tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff00cc03f03fc0f2303403230c83f2
noncomputable def c33t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13) c33tl c33tr
noncomputable def c33S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c33t⟩
theorem c33tl_closed : every (GhostNGram.checkLocal c33M c33S 1) c33tl.values = true := by
  decide +kernel
theorem c33tr_closed : every (GhostNGram.checkLocal c33M c33S 1) c33tr.values = true := by
  decide +kernel
theorem c33t_closed : every (GhostNGram.checkLocal c33M c33S 1) c33t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13) c33tl c33tr (by decide +kernel) c33tl_closed c33tr_closed
noncomputable def c33 : VerifiedNonhalting4 := ⟨c33M,
  GhostNGram.check_neverHalts c33M c33S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c33t_closed)⟩
noncomputable def c34M : Machine 4 := unpackMachine4 22597033207
noncomputable def c34t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc03f00c8c3200380c10037c000000c000004c0d
noncomputable def c34S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c34t⟩
theorem c34t_closed : every (GhostNGram.checkLocal c34M c34S 1) c34t.values = true := by
  decide +kernel
noncomputable def c34 : VerifiedNonhalting4 := ⟨c34M,
  GhostNGram.check_neverHalts c34M c34S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c34t_closed)⟩
noncomputable def c35M : Machine 4 := unpackMachine4 22600233207
noncomputable def c35t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc03f00c8c3200380c10037c000000c000004c0d
noncomputable def c35S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c35t⟩
theorem c35t_closed : every (GhostNGram.checkLocal c35M c35S 1) c35t.values = true := by
  decide +kernel
noncomputable def c35 : VerifiedNonhalting4 := ⟨c35M,
  GhostNGram.check_neverHalts c35M c35S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c35t_closed)⟩
noncomputable def c36M : Machine 4 := unpackMachine4 22603433207
noncomputable def c36t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc03f00c8c3200380c10037c000000c000004c0d
noncomputable def c36S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c36t⟩
theorem c36t_closed : every (GhostNGram.checkLocal c36M c36S 1) c36t.values = true := by
  decide +kernel
noncomputable def c36 : VerifiedNonhalting4 := ⟨c36M,
  GhostNGram.check_neverHalts c36M c36S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c36t_closed)⟩
noncomputable def c37M : Machine 4 := unpackMachine4 22606633207
noncomputable def c37t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc03f00c8c3200380c10037c000000c000004c0d
noncomputable def c37S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c37t⟩
theorem c37t_closed : every (GhostNGram.checkLocal c37M c37S 1) c37t.values = true := by
  decide +kernel
noncomputable def c37 : VerifiedNonhalting4 := ⟨c37M,
  GhostNGram.check_neverHalts c37M c37S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c37t_closed)⟩
noncomputable def c38M : Machine 4 := unpackMachine4 22613033207
noncomputable def c38t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc03f00c8c3200380c10037c000000c000004c0d
noncomputable def c38S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c38t⟩
theorem c38t_closed : every (GhostNGram.checkLocal c38M c38S 1) c38t.values = true := by
  decide +kernel
noncomputable def c38 : VerifiedNonhalting4 := ⟨c38M,
  GhostNGram.check_neverHalts c38M c38S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c38t_closed)⟩
noncomputable def c39M : Machine 4 := unpackMachine4 22616233207
noncomputable def c39t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc03f00c8c3200380c10037c000000c000004c0d
noncomputable def c39S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c39t⟩
theorem c39t_closed : every (GhostNGram.checkLocal c39M c39S 1) c39t.values = true := by
  decide +kernel
noncomputable def c39 : VerifiedNonhalting4 := ⟨c39M,
  GhostNGram.check_neverHalts c39M c39S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c39t_closed)⟩
noncomputable def c40M : Machine 4 := unpackMachine4 22619433207
noncomputable def c40t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc03f00c8c3200380c10037c000000c000004c0d
noncomputable def c40S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c40t⟩
theorem c40t_closed : every (GhostNGram.checkLocal c40M c40S 1) c40t.values = true := by
  decide +kernel
noncomputable def c40 : VerifiedNonhalting4 := ⟨c40M,
  GhostNGram.check_neverHalts c40M c40S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c40t_closed)⟩
noncomputable def c41M : Machine 4 := unpackMachine4 22622633207
noncomputable def c41t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc03f00c8c3200380c10037c000000c000004c0d
noncomputable def c41S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c41t⟩
theorem c41t_closed : every (GhostNGram.checkLocal c41M c41S 1) c41t.values = true := by
  decide +kernel
noncomputable def c41 : VerifiedNonhalting4 := ⟨c41M,
  GhostNGram.check_neverHalts c41M c41S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c41t_closed)⟩
noncomputable def c42M : Machine 4 := unpackMachine4 22629033207
noncomputable def c42t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc03f00c8c3200f80c10037c000000c000004c0d
noncomputable def c42S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c42t⟩
theorem c42t_closed : every (GhostNGram.checkLocal c42M c42S 1) c42t.values = true := by
  decide +kernel
noncomputable def c42 : VerifiedNonhalting4 := ⟨c42M,
  GhostNGram.check_neverHalts c42M c42S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c42t_closed)⟩
noncomputable def c43M : Machine 4 := unpackMachine4 22635433207
noncomputable def c43t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc03f00c8c3200f80c10037c000000c000004c0d
noncomputable def c43S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c43t⟩
theorem c43t_closed : every (GhostNGram.checkLocal c43M c43S 1) c43t.values = true := by
  decide +kernel
noncomputable def c43 : VerifiedNonhalting4 := ⟨c43M,
  GhostNGram.check_neverHalts c43M c43S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c43t_closed)⟩
noncomputable def c44M : Machine 4 := unpackMachine4 22648233207
noncomputable def c44t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc03f00c8c3200f80c10037c000000c000004c0d
noncomputable def c44S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c44t⟩
theorem c44t_closed : every (GhostNGram.checkLocal c44M c44S 1) c44t.values = true := by
  decide +kernel
noncomputable def c44 : VerifiedNonhalting4 := ⟨c44M,
  GhostNGram.check_neverHalts c44M c44S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c44t_closed)⟩
noncomputable def c45M : Machine 4 := unpackMachine4 22654633207
noncomputable def c45tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3200f800d303403200040c10000c00f0003c1
noncomputable def c45tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffc3f300fc0ff3ff803303f8cfe0ff80f3
noncomputable def c45t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c45tl c45tr
noncomputable def c45S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c45t⟩
theorem c45tl_closed : every (GhostNGram.checkLocal c45M c45S 1) c45tl.values = true := by
  decide +kernel
theorem c45tr_closed : every (GhostNGram.checkLocal c45M c45S 1) c45tr.values = true := by
  decide +kernel
theorem c45t_closed : every (GhostNGram.checkLocal c45M c45S 1) c45t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c45tl c45tr (by decide +kernel) c45tl_closed c45tr_closed
noncomputable def c45 : VerifiedNonhalting4 := ⟨c45M,
  GhostNGram.check_neverHalts c45M c45S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c45t_closed)⟩
noncomputable def c46M : Machine 4 := unpackMachine4 23873833247
noncomputable def c46tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x4f00cfc030300c0000030003c003300c
noncomputable def c46tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc00cb300d000cb000d30007c00100034300d
noncomputable def c46tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196609) c46tll c46tlr
noncomputable def c46trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c3c830f2cc3c8c0f2cc0c800f2c03cbc0f2
noncomputable def c46trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf00ff003f300ffc033000cf0033300cc003f
noncomputable def c46tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258290) c46trl c46trr
noncomputable def c46t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12338) c46tl c46tr
noncomputable def c46S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c46t⟩
theorem c46tll_closed : every (GhostNGram.checkLocal c46M c46S 2) c46tll.values = true := by
  decide +kernel
theorem c46tlr_closed : every (GhostNGram.checkLocal c46M c46S 2) c46tlr.values = true := by
  decide +kernel
theorem c46tl_closed : every (GhostNGram.checkLocal c46M c46S 2) c46tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196609) c46tll c46tlr (by decide +kernel) c46tll_closed c46tlr_closed
theorem c46trl_closed : every (GhostNGram.checkLocal c46M c46S 2) c46trl.values = true := by
  decide +kernel
theorem c46trr_closed : every (GhostNGram.checkLocal c46M c46S 2) c46trr.values = true := by
  decide +kernel
theorem c46tr_closed : every (GhostNGram.checkLocal c46M c46S 2) c46tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258290) c46trl c46trr (by decide +kernel) c46trl_closed c46trr_closed
theorem c46t_closed : every (GhostNGram.checkLocal c46M c46S 2) c46t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12338) c46tl c46tr (by decide +kernel) c46tl_closed c46tr_closed
noncomputable def c46 : VerifiedNonhalting4 := ⟨c46M,
  GhostNGram.check_neverHalts c46M c46S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c46t_closed)⟩
noncomputable def c47M : Machine 4 := unpackMachine4 23873833287
noncomputable def c47tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc8303200034300dcc034f00cfc030f0000000030000c0300001
noncomputable def c47tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc03ff00fcc033f00cc003f3c3cbf0f2003c830f2cc3c80033
noncomputable def c47t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208946) c47tl c47tr
noncomputable def c47S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 7 3 2 0x3f3f30fc300), c47t⟩
theorem c47tl_closed : every (GhostNGram.checkLocal c47M c47S 2) c47tl.values = true := by
  decide +kernel
theorem c47tr_closed : every (GhostNGram.checkLocal c47M c47S 2) c47tr.values = true := by
  decide +kernel
theorem c47t_closed : every (GhostNGram.checkLocal c47M c47S 2) c47t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208946) c47tl c47tr (by decide +kernel) c47tl_closed c47tr_closed
noncomputable def c47 : VerifiedNonhalting4 := ⟨c47M,
  GhostNGram.check_neverHalts c47M c47S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c47t_closed)⟩
noncomputable def c48M : Machine 4 := unpackMachine4 23873833327
noncomputable def c48t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3300fcc32303403203c8c0c0007c000000c00003000d
noncomputable def c48S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c48t⟩
theorem c48t_closed : every (GhostNGram.checkLocal c48M c48S 1) c48t.values = true := by
  decide +kernel
noncomputable def c48 : VerifiedNonhalting4 := ⟨c48M,
  GhostNGram.check_neverHalts c48M c48S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c48t_closed)⟩
noncomputable def c49M : Machine 4 := unpackMachine4 23873833347
noncomputable def c49t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc03f00c8c3203c80010037c000000c003030c0d
noncomputable def c49S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c49t⟩
theorem c49t_closed : every (GhostNGram.checkLocal c49M c49S 1) c49t.values = true := by
  decide +kernel
noncomputable def c49 : VerifiedNonhalting4 := ⟨c49M,
  GhostNGram.check_neverHalts c49M c49S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c49t_closed)⟩
noncomputable def c50M : Machine 4 := unpackMachine4 23873833387
noncomputable def c50t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc03f00c8c3203c80010037c000000c003030c0d
noncomputable def c50S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c50t⟩
theorem c50t_closed : every (GhostNGram.checkLocal c50M c50S 1) c50t.values = true := by
  decide +kernel
noncomputable def c50 : VerifiedNonhalting4 := ⟨c50M,
  GhostNGram.check_neverHalts c50M c50S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c50t_closed)⟩
noncomputable def c51M : Machine 4 := unpackMachine4 23873833427
noncomputable def c51t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc03f00c8c3203c80010037c000000c0030f0c0d
noncomputable def c51S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c51t⟩
theorem c51t_closed : every (GhostNGram.checkLocal c51M c51S 1) c51t.values = true := by
  decide +kernel
noncomputable def c51 : VerifiedNonhalting4 := ⟨c51M,
  GhostNGram.check_neverHalts c51M c51S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c51t_closed)⟩
noncomputable def c52M : Machine 4 := unpackMachine4 23873833527
noncomputable def c52tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xffc03f0cfc0ff03c00000c00f000c3c
noncomputable def c52tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f03c83f200cc0320c0400d3034c32
noncomputable def c52t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1) c52tl c52tr
noncomputable def c52S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c52t⟩
theorem c52tl_closed : every (GhostNGram.checkLocal c52M c52S 1) c52tl.values = true := by
  decide +kernel
theorem c52tr_closed : every (GhostNGram.checkLocal c52M c52S 1) c52tr.values = true := by
  decide +kernel
theorem c52t_closed : every (GhostNGram.checkLocal c52M c52S 1) c52t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1) c52tl c52tr (by decide +kernel) c52tl_closed c52tr_closed
noncomputable def c52 : VerifiedNonhalting4 := ⟨c52M,
  GhostNGram.check_neverHalts c52M c52S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c52t_closed)⟩
noncomputable def c53M : Machine 4 := unpackMachine4 23873833547
noncomputable def c53tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x34c0dfcf3c3c3cf0001f303f003303c000000c003c00c3c
noncomputable def c53tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f0cfc03303c8cf20cccc320cc8ccd3c340cd00c8f32
noncomputable def c53t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 781) c53tl c53tr
noncomputable def c53S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c53t⟩
theorem c53tl_closed : every (GhostNGram.checkLocal c53M c53S 1) c53tl.values = true := by
  decide +kernel
theorem c53tr_closed : every (GhostNGram.checkLocal c53M c53S 1) c53tr.values = true := by
  decide +kernel
theorem c53t_closed : every (GhostNGram.checkLocal c53M c53S 1) c53t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 781) c53tl c53tr (by decide +kernel) c53tl_closed c53tr_closed
noncomputable def c53 : VerifiedNonhalting4 := ⟨c53M,
  GhostNGram.check_neverHalts c53M c53S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c53t_closed)⟩
noncomputable def c54M : Machine 4 := unpackMachine4 23873833587
noncomputable def c54tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x34ffc0004c3c0000c00f000cfc
noncomputable def c54tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffc03f03fc3f200c8c3203c8033
noncomputable def c54t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c54tl c54tr
noncomputable def c54S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c54t⟩
theorem c54tl_closed : every (GhostNGram.checkLocal c54M c54S 1) c54tl.values = true := by
  decide +kernel
theorem c54tr_closed : every (GhostNGram.checkLocal c54M c54S 1) c54tr.values = true := by
  decide +kernel
theorem c54t_closed : every (GhostNGram.checkLocal c54M c54S 1) c54t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c54tl c54tr (by decide +kernel) c54tl_closed c54tr_closed
noncomputable def c54 : VerifiedNonhalting4 := ⟨c54M,
  GhostNGram.check_neverHalts c54M c54S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c54t_closed)⟩
noncomputable def c55M : Machine 4 := unpackMachine4 25160233207
noncomputable def c55tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x34c001f000400010000030003c0030001
noncomputable def c55tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcc03b30320c03b00320c037300d000c83032
noncomputable def c55tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196621) c55tll c55tlr
noncomputable def c55trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x303cc00f3c03ccc033fc0380033c00cfc033
noncomputable def c55trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf00ff003f300fff0f30c3cf30f33c3cc003f
noncomputable def c55tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246003) c55trl c55trr
noncomputable def c55t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61454) c55tl c55tr
noncomputable def c55S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c55t⟩
theorem c55tll_closed : every (GhostNGram.checkLocal c55M c55S 2) c55tll.values = true := by
  decide +kernel
theorem c55tlr_closed : every (GhostNGram.checkLocal c55M c55S 2) c55tlr.values = true := by
  decide +kernel
theorem c55tl_closed : every (GhostNGram.checkLocal c55M c55S 2) c55tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196621) c55tll c55tlr (by decide +kernel) c55tll_closed c55tlr_closed
theorem c55trl_closed : every (GhostNGram.checkLocal c55M c55S 2) c55trl.values = true := by
  decide +kernel
theorem c55trr_closed : every (GhostNGram.checkLocal c55M c55S 2) c55trr.values = true := by
  decide +kernel
theorem c55tr_closed : every (GhostNGram.checkLocal c55M c55S 2) c55tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246003) c55trl c55trr (by decide +kernel) c55trl_closed c55trr_closed
theorem c55t_closed : every (GhostNGram.checkLocal c55M c55S 2) c55t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61454) c55tl c55tr (by decide +kernel) c55tl_closed c55tr_closed
noncomputable def c55 : VerifiedNonhalting4 := ⟨c55M,
  GhostNGram.check_neverHalts c55M c55S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c55t_closed)⟩
noncomputable def c56M : Machine 4 := unpackMachine4 25163433207
noncomputable def c56tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0c8c323037c0d00cb0010037c000000c00000700d
noncomputable def c56tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33ce3f38ccef3383cef0380ce003b00e303b0ce
noncomputable def c56tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c56tll c56tlr
noncomputable def c56trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fcfff3f3cc3f3cfcc0f3c3ccc3300cf033f0cccf3
noncomputable def c56trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfffffffcff0fff3ff03ff0ffc0fcc3ff0fccff
noncomputable def c56tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 63) c56trl c56trr
noncomputable def c56t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16334) c56tl c56tr
noncomputable def c56S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c56t⟩
theorem c56tll_closed : every (GhostNGram.checkLocal c56M c56S 1) c56tll.values = true := by
  decide +kernel
theorem c56tlr_closed : every (GhostNGram.checkLocal c56M c56S 1) c56tlr.values = true := by
  decide +kernel
theorem c56tl_closed : every (GhostNGram.checkLocal c56M c56S 1) c56tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c56tll c56tlr (by decide +kernel) c56tll_closed c56tlr_closed
theorem c56trl_closed : every (GhostNGram.checkLocal c56M c56S 1) c56trl.values = true := by
  decide +kernel
theorem c56trr_closed : every (GhostNGram.checkLocal c56M c56S 1) c56trr.values = true := by
  decide +kernel
theorem c56tr_closed : every (GhostNGram.checkLocal c56M c56S 1) c56tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 63) c56trl c56trr (by decide +kernel) c56trl_closed c56trr_closed
theorem c56t_closed : every (GhostNGram.checkLocal c56M c56S 1) c56t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16334) c56tl c56tr (by decide +kernel) c56tl_closed c56tr_closed
noncomputable def c56 : VerifiedNonhalting4 := ⟨c56M,
  GhostNGram.check_neverHalts c56M c56S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c56t_closed)⟩
noncomputable def c57M : Machine 4 := unpackMachine4 25166633207
noncomputable def c57tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcb00d3037c0d00070010000c00f00000d
noncomputable def c57tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30cffce00cf033333bccef0c8c0ef038fce
noncomputable def c57tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c57tll c57tlr
noncomputable def c57trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0fcff3ffcc03ff3cc3f303cf0f333cf3f3
noncomputable def c57trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff0fff3ff3ffccfff0fc0ffc3ffcff
noncomputable def c57tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3135) c57trl c57trr
noncomputable def c57t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15411) c57tl c57tr
noncomputable def c57S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c57t⟩
theorem c57tll_closed : every (GhostNGram.checkLocal c57M c57S 1) c57tll.values = true := by
  decide +kernel
theorem c57tlr_closed : every (GhostNGram.checkLocal c57M c57S 1) c57tlr.values = true := by
  decide +kernel
theorem c57tl_closed : every (GhostNGram.checkLocal c57M c57S 1) c57tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c57tll c57tlr (by decide +kernel) c57tll_closed c57tlr_closed
theorem c57trl_closed : every (GhostNGram.checkLocal c57M c57S 1) c57trl.values = true := by
  decide +kernel
theorem c57trr_closed : every (GhostNGram.checkLocal c57M c57S 1) c57trr.values = true := by
  decide +kernel
theorem c57tr_closed : every (GhostNGram.checkLocal c57M c57S 1) c57tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3135) c57trl c57trr (by decide +kernel) c57trl_closed c57trr_closed
theorem c57t_closed : every (GhostNGram.checkLocal c57M c57S 1) c57t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15411) c57tl c57tr (by decide +kernel) c57tl_closed c57tr_closed
noncomputable def c57 : VerifiedNonhalting4 := ⟨c57M,
  GhostNGram.check_neverHalts c57M c57S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c57t_closed)⟩
noncomputable def c58M : Machine 4 := unpackMachine4 25176233207
noncomputable def c58t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cc03f30c8c0e00cc00d3037c000000c000004032
noncomputable def c58S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c58t⟩
theorem c58t_closed : every (GhostNGram.checkLocal c58M c58S 1) c58t.values = true := by
  decide +kernel
noncomputable def c58 : VerifiedNonhalting4 := ⟨c58M,
  GhostNGram.check_neverHalts c58M c58S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c58t_closed)⟩
noncomputable def c59M : Machine 4 := unpackMachine4 25179433207
noncomputable def c59t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf300fcc0e30c800e00cc00d3037c000000c000004032
noncomputable def c59S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c59t⟩
theorem c59t_closed : every (GhostNGram.checkLocal c59M c59S 1) c59t.values = true := by
  decide +kernel
noncomputable def c59 : VerifiedNonhalting4 := ⟨c59M,
  GhostNGram.check_neverHalts c59M c59S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c59t_closed)⟩
noncomputable def c60M : Machine 4 := unpackMachine4 25189033207
noncomputable def c60t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cc03f30c8c3e00cc00d3037c000000c000004032
noncomputable def c60S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c60t⟩
theorem c60t_closed : every (GhostNGram.checkLocal c60M c60S 1) c60t.values = true := by
  decide +kernel
noncomputable def c60 : VerifiedNonhalting4 := ⟨c60M,
  GhostNGram.check_neverHalts c60M c60S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c60t_closed)⟩
noncomputable def c61M : Machine 4 := unpackMachine4 25192233207
noncomputable def c61tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x6800894500000008804002000292d3edc000a4b40d88000408000000004000458000100db9600004036d88000408
noncomputable def c61tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x1a000a328002000058a3edc000168807ddf18c5501f60021d2407da257c5501f72be315407de318c55
noncomputable def c61tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1079781656901) c61tll c61tlr
noncomputable def c61trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x4af5b9f00017adce0c00062b738300000149a4c003e315dde000e044b778003caf5dde000f7c577780002257383
noncomputable def c61trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xf8c62bbc003caf8aef000f7c62bbc07d80526bb00018c56e7c0000112bb701f6044aedc003a257aef
noncomputable def c61tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 99703711) c61trl c61trr
noncomputable def c61t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1079781632202) c61tl c61tr
noncomputable def c61S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x18c62f8c4af844af8c56f8acaf5022400200010000), (unpackWindows 7 3 5 0x3ecfb71f6d001a001c0020000), c61t⟩
theorem c61tll_closed : every (GhostNGram.checkLocal c61M c61S 2) c61tll.values = true := by
  decide +kernel
theorem c61tlr_closed : every (GhostNGram.checkLocal c61M c61S 2) c61tlr.values = true := by
  decide +kernel
theorem c61tl_closed : every (GhostNGram.checkLocal c61M c61S 2) c61tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1079781656901) c61tll c61tlr (by decide +kernel) c61tll_closed c61tlr_closed
theorem c61trl_closed : every (GhostNGram.checkLocal c61M c61S 2) c61trl.values = true := by
  decide +kernel
theorem c61trr_closed : every (GhostNGram.checkLocal c61M c61S 2) c61trr.values = true := by
  decide +kernel
theorem c61tr_closed : every (GhostNGram.checkLocal c61M c61S 2) c61tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 99703711) c61trl c61trr (by decide +kernel) c61trl_closed c61trr_closed
theorem c61t_closed : every (GhostNGram.checkLocal c61M c61S 2) c61t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1079781632202) c61tl c61tr (by decide +kernel) c61tl_closed c61tr_closed
noncomputable def c61 : VerifiedNonhalting4 := ⟨c61M,
  GhostNGram.check_neverHalts c61M c61S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c61t_closed)⟩
noncomputable def c62M : Machine 4 := unpackMachine4 25195433207
noncomputable def c62tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33fbcfe30f8c32f0cbc3ef03400d3037c000000c000004032
noncomputable def c62tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfffffffcff03fccff0ffc03f30fc0f3fff80330fcfc3f
noncomputable def c62t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4094) c62tl c62tr
noncomputable def c62S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c62t⟩
theorem c62tl_closed : every (GhostNGram.checkLocal c62M c62S 1) c62tl.values = true := by
  decide +kernel
theorem c62tr_closed : every (GhostNGram.checkLocal c62M c62S 1) c62tr.values = true := by
  decide +kernel
theorem c62t_closed : every (GhostNGram.checkLocal c62M c62S 1) c62t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4094) c62tl c62tr (by decide +kernel) c62tl_closed c62tr_closed
noncomputable def c62 : VerifiedNonhalting4 := ⟨c62M,
  GhostNGram.check_neverHalts c62M c62S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c62t_closed)⟩
noncomputable def c63M : Machine 4 := unpackMachine4 25198633207
noncomputable def c63tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfe3ffbc3200c8c3230f800d3037c000000c000007c0d
noncomputable def c63tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ffffff33ffcff0ffcc3ff0fc3f3f0cc0f300fc0ff
noncomputable def c63t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 51) c63tl c63tr
noncomputable def c63S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c63t⟩
theorem c63tl_closed : every (GhostNGram.checkLocal c63M c63S 1) c63tl.values = true := by
  decide +kernel
theorem c63tr_closed : every (GhostNGram.checkLocal c63M c63S 1) c63tr.values = true := by
  decide +kernel
theorem c63t_closed : every (GhostNGram.checkLocal c63M c63S 1) c63t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 51) c63tl c63tr (by decide +kernel) c63tl_closed c63tr_closed
noncomputable def c63 : VerifiedNonhalting4 := ⟨c63M,
  GhostNGram.check_neverHalts c63M c63S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c63t_closed)⟩
noncomputable def c64M : Machine 4 := unpackMachine4 1025833227
noncomputable def c64tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc300f00030030000030003003300
noncomputable def c64tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0070cc0004f0c0030c0c0c300cc
noncomputable def c64tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3264) c64tll c64tlr
noncomputable def c64tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x30cc033c0cc0f20ccb332c3c80320c3730d0034301cc04f01c037032
noncomputable def c64t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3073) c64tl c64tr
noncomputable def c64S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c64t⟩
theorem c64tll_closed : every (GhostNGram.checkLocal c64M c64S 1) c64tll.values = true := by
  decide +kernel
theorem c64tlr_closed : every (GhostNGram.checkLocal c64M c64S 1) c64tlr.values = true := by
  decide +kernel
theorem c64tl_closed : every (GhostNGram.checkLocal c64M c64S 1) c64tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3264) c64tll c64tlr (by decide +kernel) c64tll_closed c64tlr_closed
theorem c64tr_closed : every (GhostNGram.checkLocal c64M c64S 1) c64tr.values = true := by
  decide +kernel
theorem c64t_closed : every (GhostNGram.checkLocal c64M c64S 1) c64t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3073) c64tl c64tr (by decide +kernel) c64tl_closed c64tr_closed
noncomputable def c64 : VerifiedNonhalting4 := ⟨c64M,
  GhostNGram.check_neverHalts c64M c64S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c64t_closed)⟩
noncomputable def c65M : Machine 4 := unpackMachine4 1025833247
noncomputable def c65tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcc0303c0c0c30330c00c03000c0c03003c000000030000cc00c0c0
noncomputable def c65tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc3010cc04cc0100c0703010000700010033300cc30330c001
noncomputable def c65tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 211980) c65tll c65tlr
noncomputable def c65trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc32c30c8c30d000cb0032c3034030d00037000d03037030d
noncomputable def c65trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3c33cf0cc0c33c30cccc33000cf0033003cb00f2303c8c033
noncomputable def c65tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197426) c65trl c65trr
noncomputable def c65t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209665) c65tl c65tr
noncomputable def c65S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xccc00), (unpackWindows 5 3 2 0x330ccc00), c65t⟩
theorem c65tll_closed : every (GhostNGram.checkLocal c65M c65S 2) c65tll.values = true := by
  decide +kernel
theorem c65tlr_closed : every (GhostNGram.checkLocal c65M c65S 2) c65tlr.values = true := by
  decide +kernel
theorem c65tl_closed : every (GhostNGram.checkLocal c65M c65S 2) c65tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 211980) c65tll c65tlr (by decide +kernel) c65tll_closed c65tlr_closed
theorem c65trl_closed : every (GhostNGram.checkLocal c65M c65S 2) c65trl.values = true := by
  decide +kernel
theorem c65trr_closed : every (GhostNGram.checkLocal c65M c65S 2) c65trr.values = true := by
  decide +kernel
theorem c65tr_closed : every (GhostNGram.checkLocal c65M c65S 2) c65tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197426) c65trl c65trr (by decide +kernel) c65trl_closed c65trr_closed
theorem c65t_closed : every (GhostNGram.checkLocal c65M c65S 2) c65t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209665) c65tl c65tr (by decide +kernel) c65tl_closed c65tr_closed
noncomputable def c65 : VerifiedNonhalting4 := ⟨c65M,
  GhostNGram.check_neverHalts c65M c65S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c65t_closed)⟩
noncomputable def c66M : Machine 4 := unpackMachine4 1029033267
noncomputable def c66tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3301c004301c330f0c033000133000c0c3003000000c003c00c0c
noncomputable def c66tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc3300cf03300380f2c3c830e0cc8032c0c830d003700dcc37332
noncomputable def c66t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3841) c66tl c66tr
noncomputable def c66S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c66t⟩
theorem c66tl_closed : every (GhostNGram.checkLocal c66M c66S 1) c66tl.values = true := by
  decide +kernel
theorem c66tr_closed : every (GhostNGram.checkLocal c66M c66S 1) c66tr.values = true := by
  decide +kernel
theorem c66t_closed : every (GhostNGram.checkLocal c66M c66S 1) c66t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3841) c66tl c66tr (by decide +kernel) c66tl_closed c66tr_closed
noncomputable def c66 : VerifiedNonhalting4 := ⟨c66M,
  GhostNGram.check_neverHalts c66M c66S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c66t_closed)⟩
noncomputable def c67M : Machine 4 := unpackMachine4 1032233267
noncomputable def c67tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf010c0730100040ccc33300130330c03300f000000c000300f0c
noncomputable def c67tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc3300cf03300380f2c3c830e0cc8032c0c830d003700dcc37332
noncomputable def c67t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c67tl c67tr
noncomputable def c67S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c67t⟩
theorem c67tl_closed : every (GhostNGram.checkLocal c67M c67S 1) c67tl.values = true := by
  decide +kernel
theorem c67tr_closed : every (GhostNGram.checkLocal c67M c67S 1) c67tr.values = true := by
  decide +kernel
theorem c67t_closed : every (GhostNGram.checkLocal c67M c67S 1) c67t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c67tl c67tr (by decide +kernel) c67tl_closed c67tr_closed
noncomputable def c67 : VerifiedNonhalting4 := ⟨c67M,
  GhostNGram.check_neverHalts c67M c67S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c67t_closed)⟩
noncomputable def c68M : Machine 4 := unpackMachine4 1035433267
noncomputable def c68tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf010c0730100040ccc33300130330c03300f000000c000300f0c
noncomputable def c68tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc0ccc330c3b0f20038033cccb0320ccb30dc03430d00c80f2
noncomputable def c68t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13) c68tl c68tr
noncomputable def c68S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c68t⟩
theorem c68tl_closed : every (GhostNGram.checkLocal c68M c68S 1) c68tl.values = true := by
  decide +kernel
theorem c68tr_closed : every (GhostNGram.checkLocal c68M c68S 1) c68tr.values = true := by
  decide +kernel
theorem c68t_closed : every (GhostNGram.checkLocal c68M c68S 1) c68t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13) c68tl c68tr (by decide +kernel) c68tl_closed c68tr_closed
noncomputable def c68 : VerifiedNonhalting4 := ⟨c68M,
  GhostNGram.check_neverHalts c68M c68S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c68t_closed)⟩
noncomputable def c69M : Machine 4 := unpackMachine4 1038633267
noncomputable def c69t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xc0cc000e000ccc032300340032003c803010033000010030000000c00330000c030000d
noncomputable def c69S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0x3300), c69t⟩
theorem c69t_closed : every (GhostNGram.checkLocal c69M c69S 2) c69t.values = true := by
  decide +kernel
noncomputable def c69 : VerifiedNonhalting4 := ⟨c69M,
  GhostNGram.check_neverHalts c69M c69S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c69t_closed)⟩
noncomputable def c70M : Machine 4 := unpackMachine4 1045033267
noncomputable def c70tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcc04c010c0400103330ccc004c0cc300cc03c00000c000c000300f0c
noncomputable def c70tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc3300cf03300380f2c3c830e0cc8032c0c830d003700dcc37332
noncomputable def c70t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3841) c70tl c70tr
noncomputable def c70S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c70t⟩
theorem c70tl_closed : every (GhostNGram.checkLocal c70M c70S 1) c70tl.values = true := by
  decide +kernel
theorem c70tr_closed : every (GhostNGram.checkLocal c70M c70S 1) c70tr.values = true := by
  decide +kernel
theorem c70t_closed : every (GhostNGram.checkLocal c70M c70S 1) c70t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3841) c70tl c70tr (by decide +kernel) c70tl_closed c70tr_closed
noncomputable def c70 : VerifiedNonhalting4 := ⟨c70M,
  GhostNGram.check_neverHalts c70M c70S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c70t_closed)⟩
noncomputable def c71M : Machine 4 := unpackMachine4 1048233267
noncomputable def c71tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf010c0730100040ccc33300130330c03300f000000c000300f0c
noncomputable def c71tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc0ccc330c3b0f20038033cccb0320ccb30dc03430d00c80f2
noncomputable def c71t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13) c71tl c71tr
noncomputable def c71S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c71t⟩
theorem c71tl_closed : every (GhostNGram.checkLocal c71M c71S 1) c71tl.values = true := by
  decide +kernel
theorem c71tr_closed : every (GhostNGram.checkLocal c71M c71S 1) c71tr.values = true := by
  decide +kernel
theorem c71t_closed : every (GhostNGram.checkLocal c71M c71S 1) c71t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13) c71tl c71tr (by decide +kernel) c71tl_closed c71tr_closed
noncomputable def c71 : VerifiedNonhalting4 := ⟨c71M,
  GhostNGram.check_neverHalts c71M c71S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c71t_closed)⟩
noncomputable def c72M : Machine 4 := unpackMachine4 1051433267
noncomputable def c72tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf010c0730100040ccc33300130330c03300f000000c000300f0c
noncomputable def c72tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc0ccc330c3b0f20038033cccb0320ccb30dc03430d00c80f2
noncomputable def c72t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13) c72tl c72tr
noncomputable def c72S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c72t⟩
theorem c72tl_closed : every (GhostNGram.checkLocal c72M c72S 1) c72tl.values = true := by
  decide +kernel
theorem c72tr_closed : every (GhostNGram.checkLocal c72M c72S 1) c72tr.values = true := by
  decide +kernel
theorem c72t_closed : every (GhostNGram.checkLocal c72M c72S 1) c72t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13) c72tl c72tr (by decide +kernel) c72tl_closed c72tr_closed
noncomputable def c72 : VerifiedNonhalting4 := ⟨c72M,
  GhostNGram.check_neverHalts c72M c72S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c72t_closed)⟩
noncomputable def c73M : Machine 4 := unpackMachine4 1054633267
noncomputable def c73tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf010c0730100040ccc33300130330c03300f000000c000300f0c
noncomputable def c73tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc0ccc330c3b0f20038033cccb0320ccb30dc03430d00c80f2
noncomputable def c73t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13) c73tl c73tr
noncomputable def c73S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c73t⟩
theorem c73tl_closed : every (GhostNGram.checkLocal c73M c73S 1) c73tl.values = true := by
  decide +kernel
theorem c73tr_closed : every (GhostNGram.checkLocal c73M c73S 1) c73tr.values = true := by
  decide +kernel
theorem c73t_closed : every (GhostNGram.checkLocal c73M c73S 1) c73t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13) c73tl c73tr (by decide +kernel) c73tl_closed c73tr_closed
noncomputable def c73 : VerifiedNonhalting4 := ⟨c73M,
  GhostNGram.check_neverHalts c73M c73S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c73t_closed)⟩
noncomputable def c74M : Machine 4 := unpackMachine4 1061033267
noncomputable def c74tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf010c0730100040ccc33300130330c03300f000000c000300f0c
noncomputable def c74tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc0ccc330cfb0f200f8033cccb0320ccb30dc03430d00c80f2
noncomputable def c74t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13) c74tl c74tr
noncomputable def c74S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c74t⟩
theorem c74tl_closed : every (GhostNGram.checkLocal c74M c74S 1) c74tl.values = true := by
  decide +kernel
theorem c74tr_closed : every (GhostNGram.checkLocal c74M c74S 1) c74tr.values = true := by
  decide +kernel
theorem c74t_closed : every (GhostNGram.checkLocal c74M c74S 1) c74t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13) c74tl c74tr (by decide +kernel) c74tl_closed c74tr_closed
noncomputable def c74 : VerifiedNonhalting4 := ⟨c74M,
  GhostNGram.check_neverHalts c74M c74S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c74t_closed)⟩
noncomputable def c75M : Machine 4 := unpackMachine4 1064233267
noncomputable def c75tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c30cc030300c00000c003c030c0
noncomputable def c75tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33073013c04c01c330001c004301
noncomputable def c75tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 204) c75tll c75tlr
noncomputable def c75tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x30cc033c0cc33e00fb03eccf80f20ccb33200cb00d0c3730dc0cb0f2
noncomputable def c75t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13) c75tl c75tr
noncomputable def c75S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c75t⟩
theorem c75tll_closed : every (GhostNGram.checkLocal c75M c75S 1) c75tll.values = true := by
  decide +kernel
theorem c75tlr_closed : every (GhostNGram.checkLocal c75M c75S 1) c75tlr.values = true := by
  decide +kernel
theorem c75tl_closed : every (GhostNGram.checkLocal c75M c75S 1) c75tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 204) c75tll c75tlr (by decide +kernel) c75tll_closed c75tlr_closed
theorem c75tr_closed : every (GhostNGram.checkLocal c75M c75S 1) c75tr.values = true := by
  decide +kernel
theorem c75t_closed : every (GhostNGram.checkLocal c75M c75S 1) c75t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13) c75tl c75tr (by decide +kernel) c75tl_closed c75tr_closed
noncomputable def c75 : VerifiedNonhalting4 := ⟨c75M,
  GhostNGram.check_neverHalts c75M c75S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c75t_closed)⟩
noncomputable def c76M : Machine 4 := unpackMachine4 1070633267
noncomputable def c76t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xc0cc003e000ccc032300340032003c803010033000010030000000c00330000c030000d
noncomputable def c76S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0x3300), c76t⟩
theorem c76t_closed : every (GhostNGram.checkLocal c76M c76S 2) c76t.values = true := by
  decide +kernel
noncomputable def c76 : VerifiedNonhalting4 := ⟨c76M,
  GhostNGram.check_neverHalts c76M c76S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c76t_closed)⟩
noncomputable def c77M : Machine 4 := unpackMachine4 1077033267
noncomputable def c77tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf010c0730100040ccc33300130330c03300f000000c000300f0c
noncomputable def c77tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc0ccc330cfb0f200f8033cccb0320ccb30dc03430d00c80f2
noncomputable def c77t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13) c77tl c77tr
noncomputable def c77S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c77t⟩
theorem c77tl_closed : every (GhostNGram.checkLocal c77M c77S 1) c77tl.values = true := by
  decide +kernel
theorem c77tr_closed : every (GhostNGram.checkLocal c77M c77S 1) c77tr.values = true := by
  decide +kernel
theorem c77t_closed : every (GhostNGram.checkLocal c77M c77S 1) c77t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13) c77tl c77tr (by decide +kernel) c77tl_closed c77tr_closed
noncomputable def c77 : VerifiedNonhalting4 := ⟨c77M,
  GhostNGram.check_neverHalts c77M c77S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c77t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part011
