import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part061
noncomputable def c0M : Machine 4 := unpackMachine4 386309287
noncomputable def c0t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x300fc0330c8003c00c031003400c0000c003030032
noncomputable def c0S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c0t⟩
theorem c0t_closed : every (GhostNGram.checkLocal c0M c0S 1) c0t.values = true := by
  decide +kernel
noncomputable def c0 : VerifiedNonhalting4 := ⟨c0M,
  GhostNGram.check_neverHalts c0M c0S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c0t_closed)⟩
noncomputable def c1M : Machine 4 := unpackMachine4 386317287
noncomputable def c1t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0330c8003c00c0310000c00303000d
noncomputable def c1S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1t⟩
theorem c1t_closed : every (GhostNGram.checkLocal c1M c1S 1) c1t.values = true := by
  decide +kernel
noncomputable def c1 : VerifiedNonhalting4 := ⟨c1M,
  GhostNGram.check_neverHalts c1M c1S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1t_closed)⟩
noncomputable def c2M : Machine 4 := unpackMachine4 4226373287
noncomputable def c2tlll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0cc00f00fc03c0000030003000300
noncomputable def c2tllr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc33c0c0c3300c3303cc00030c0c
noncomputable def c2tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12480) c2tlll c2tllr
noncomputable def c2tlrl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30c4031c0c4cccfc300ccc333ccc
noncomputable def c2tlrr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0f703d30f7f310cc73313cc403d
noncomputable def c2tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15409) c2tlrl c2tlrr
noncomputable def c2tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3852) c2tll c2tlr
noncomputable def c2trll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc8c32f0c8032ccf4f3dfcf7032
noncomputable def c2trlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc00fcf2000f0f23ccbf3203c8cf2
noncomputable def c2trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c2trll c2trlr
noncomputable def c2trrl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x330c0c3c30cf03f00c303cc0ff03
noncomputable def c2trrr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc3f30f3c3fc0f003f00f303c30f
noncomputable def c2trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15555) c2trrl c2trrr
noncomputable def c2tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3075) c2trl c2trr
noncomputable def c2t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c2tl c2tr
noncomputable def c2S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c2t⟩
theorem c2tlll_closed : every (GhostNGram.checkLocal c2M c2S 1) c2tlll.values = true := by
  decide +kernel
theorem c2tllr_closed : every (GhostNGram.checkLocal c2M c2S 1) c2tllr.values = true := by
  decide +kernel
theorem c2tll_closed : every (GhostNGram.checkLocal c2M c2S 1) c2tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12480) c2tlll c2tllr (by decide +kernel) c2tlll_closed c2tllr_closed
theorem c2tlrl_closed : every (GhostNGram.checkLocal c2M c2S 1) c2tlrl.values = true := by
  decide +kernel
theorem c2tlrr_closed : every (GhostNGram.checkLocal c2M c2S 1) c2tlrr.values = true := by
  decide +kernel
theorem c2tlr_closed : every (GhostNGram.checkLocal c2M c2S 1) c2tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15409) c2tlrl c2tlrr (by decide +kernel) c2tlrl_closed c2tlrr_closed
theorem c2tl_closed : every (GhostNGram.checkLocal c2M c2S 1) c2tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3852) c2tll c2tlr (by decide +kernel) c2tll_closed c2tlr_closed
theorem c2trll_closed : every (GhostNGram.checkLocal c2M c2S 1) c2trll.values = true := by
  decide +kernel
theorem c2trlr_closed : every (GhostNGram.checkLocal c2M c2S 1) c2trlr.values = true := by
  decide +kernel
theorem c2trl_closed : every (GhostNGram.checkLocal c2M c2S 1) c2trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c2trll c2trlr (by decide +kernel) c2trll_closed c2trlr_closed
theorem c2trrl_closed : every (GhostNGram.checkLocal c2M c2S 1) c2trrl.values = true := by
  decide +kernel
theorem c2trrr_closed : every (GhostNGram.checkLocal c2M c2S 1) c2trrr.values = true := by
  decide +kernel
theorem c2trr_closed : every (GhostNGram.checkLocal c2M c2S 1) c2trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15555) c2trrl c2trrr (by decide +kernel) c2trrl_closed c2trrr_closed
theorem c2tr_closed : every (GhostNGram.checkLocal c2M c2S 1) c2tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3075) c2trl c2trr (by decide +kernel) c2trl_closed c2trr_closed
theorem c2t_closed : every (GhostNGram.checkLocal c2M c2S 1) c2t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c2tl c2tr (by decide +kernel) c2tl_closed c2tr_closed
noncomputable def c2 : VerifiedNonhalting4 := ⟨c2M,
  GhostNGram.check_neverHalts c2M c2S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2t_closed)⟩
noncomputable def c3M : Machine 4 := unpackMachine4 15746373287
noncomputable def c3tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x2ae20b31e9400031e228100000b31e571148006954c4520059921714800695400000008a0400280166485e31663f11318c598fc440157663f11000000001000001663c400002800692c2af1663f1117148016648
noncomputable def c3tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0xc6300b322fcabc02cc8bf5e300b322fe2990000b1b8a6a0000c0c0590000b1b01560b322ff1148000ada000b663d6297148000adac62200592c718882cc7a52ae200592c578880164b1000a00016280558000303
noncomputable def c3t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1617192339365) c3tl c3tr
noncomputable def c3S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x2d663c1660000), (unpackWindows 11 3 5 0x18c6178c1578c622bc44ab880abc452b8a40028000), c3t⟩
theorem c3tl_closed : every (GhostNGram.checkLocal c3M c3S 2) c3tl.values = true := by
  decide +kernel
theorem c3tr_closed : every (GhostNGram.checkLocal c3M c3S 2) c3tr.values = true := by
  decide +kernel
theorem c3t_closed : every (GhostNGram.checkLocal c3M c3S 2) c3t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1617192339365) c3tl c3tr (by decide +kernel) c3tl_closed c3tr_closed
noncomputable def c3 : VerifiedNonhalting4 := ⟨c3M,
  GhostNGram.check_neverHalts c3M c3S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3t_closed)⟩
noncomputable def c4M : Machine 4 := unpackMachine4 17026373287
noncomputable def c4tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf030f0c3303cc03033f000303c000000c003c030c0
noncomputable def c4tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f3100f4331ccc4f31f33003103330cc3333031
noncomputable def c4tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16140) c4tll c4tlr
noncomputable def c4trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33cbcf2f0c8f32fcc8f3dfcf433d30f7c3dccf4c32
noncomputable def c4trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x333ffcff03ff0fc33fc30fcc3f00f303fc0c03f
noncomputable def c4tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12291) c4trl c4trr
noncomputable def c4t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12349) c4tl c4tr
noncomputable def c4S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c4t⟩
theorem c4tll_closed : every (GhostNGram.checkLocal c4M c4S 1) c4tll.values = true := by
  decide +kernel
theorem c4tlr_closed : every (GhostNGram.checkLocal c4M c4S 1) c4tlr.values = true := by
  decide +kernel
theorem c4tl_closed : every (GhostNGram.checkLocal c4M c4S 1) c4tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16140) c4tll c4tlr (by decide +kernel) c4tll_closed c4tlr_closed
theorem c4trl_closed : every (GhostNGram.checkLocal c4M c4S 1) c4trl.values = true := by
  decide +kernel
theorem c4trr_closed : every (GhostNGram.checkLocal c4M c4S 1) c4trr.values = true := by
  decide +kernel
theorem c4tr_closed : every (GhostNGram.checkLocal c4M c4S 1) c4tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12291) c4trl c4trr (by decide +kernel) c4trl_closed c4trr_closed
theorem c4t_closed : every (GhostNGram.checkLocal c4M c4S 1) c4t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12349) c4tl c4tr (by decide +kernel) c4tl_closed c4tr_closed
noncomputable def c4 : VerifiedNonhalting4 := ⟨c4M,
  GhostNGram.check_neverHalts c4M c4S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4t_closed)⟩
noncomputable def c5M : Machine 4 := unpackMachine4 389581287
noncomputable def c5tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf100fc4f00c000c430313c000c00c00000c0000c000300c
noncomputable def c5tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf003fc00f00033000fc0033c0c8300e0c0f400fd0c0c830ce
noncomputable def c5t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61) c5tl c5tr
noncomputable def c5S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0x3c3300), c5t⟩
theorem c5tl_closed : every (GhostNGram.checkLocal c5M c5S 2) c5tl.values = true := by
  decide +kernel
theorem c5tr_closed : every (GhostNGram.checkLocal c5M c5S 2) c5tr.values = true := by
  decide +kernel
theorem c5t_closed : every (GhostNGram.checkLocal c5M c5S 2) c5t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61) c5tl c5tr (by decide +kernel) c5tl_closed c5tr_closed
noncomputable def c5 : VerifiedNonhalting4 := ⟨c5M,
  GhostNGram.check_neverHalts c5M c5S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5t_closed)⟩
noncomputable def c6M : Machine 4 := unpackMachine4 392781287
noncomputable def c6tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f100c703103c4c0c0000c00f003c0c
noncomputable def c6tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30f403dc0f4ff1f3c43f1cfc7ff1
noncomputable def c6tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3313) c6tll c6tlr
noncomputable def c6trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfff73fd3ff7cfd03f70fd33f43fd
noncomputable def c6trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf00ffcec00fcce303bc0e3338fce
noncomputable def c6tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c6trl c6trr
noncomputable def c6t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c6tl c6tr
noncomputable def c6S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c6t⟩
theorem c6tll_closed : every (GhostNGram.checkLocal c6M c6S 1) c6tll.values = true := by
  decide +kernel
theorem c6tlr_closed : every (GhostNGram.checkLocal c6M c6S 1) c6tlr.values = true := by
  decide +kernel
theorem c6tl_closed : every (GhostNGram.checkLocal c6M c6S 1) c6tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3313) c6tll c6tlr (by decide +kernel) c6tll_closed c6tlr_closed
theorem c6trl_closed : every (GhostNGram.checkLocal c6M c6S 1) c6trl.values = true := by
  decide +kernel
theorem c6trr_closed : every (GhostNGram.checkLocal c6M c6S 1) c6trr.values = true := by
  decide +kernel
theorem c6tr_closed : every (GhostNGram.checkLocal c6M c6S 1) c6tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c6trl c6trr (by decide +kernel) c6trl_closed c6trr_closed
theorem c6t_closed : every (GhostNGram.checkLocal c6M c6S 1) c6t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c6tl c6tr (by decide +kernel) c6tl_closed c6tr_closed
noncomputable def c6 : VerifiedNonhalting4 := ⟨c6M,
  GhostNGram.check_neverHalts c6M c6S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c6t_closed)⟩
noncomputable def c7M : Machine 4 := unpackMachine4 395981287
noncomputable def c7tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c3103c7031f03003130c400cc030c000003000f000c0c
noncomputable def c7tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f70fdc0f4c3df0f4ff1ffc43f133c7cf1cfc403d
noncomputable def c7tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c7tll c7tlr
noncomputable def c7trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc038c0e30cbc32003bffd00cb3fdf3f43fd3ff7032
noncomputable def c7trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x300fc03ff38003c00c3cecf38cce033b0cef338fce
noncomputable def c7tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15374) c7trl c7trr
noncomputable def c7t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c7tl c7tr
noncomputable def c7S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c7t⟩
theorem c7tll_closed : every (GhostNGram.checkLocal c7M c7S 1) c7tll.values = true := by
  decide +kernel
theorem c7tlr_closed : every (GhostNGram.checkLocal c7M c7S 1) c7tlr.values = true := by
  decide +kernel
theorem c7tl_closed : every (GhostNGram.checkLocal c7M c7S 1) c7tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c7tll c7tlr (by decide +kernel) c7tll_closed c7tlr_closed
theorem c7trl_closed : every (GhostNGram.checkLocal c7M c7S 1) c7trl.values = true := by
  decide +kernel
theorem c7trr_closed : every (GhostNGram.checkLocal c7M c7S 1) c7trr.values = true := by
  decide +kernel
theorem c7tr_closed : every (GhostNGram.checkLocal c7M c7S 1) c7tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15374) c7trl c7trr (by decide +kernel) c7trl_closed c7trr_closed
theorem c7t_closed : every (GhostNGram.checkLocal c7M c7S 1) c7t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c7tl c7tr (by decide +kernel) c7tl_closed c7tr_closed
noncomputable def c7 : VerifiedNonhalting4 := ⟨c7M,
  GhostNGram.check_neverHalts c7M c7S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c7t_closed)⟩
noncomputable def c8M : Machine 4 := unpackMachine4 399181287
noncomputable def c8t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf00cc32303b00300c40f10000c00303003d
noncomputable def c8S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c8t⟩
theorem c8t_closed : every (GhostNGram.checkLocal c8M c8S 1) c8t.values = true := by
  decide +kernel
noncomputable def c8 : VerifiedNonhalting4 := ⟨c8M,
  GhostNGram.check_neverHalts c8M c8S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c8t_closed)⟩
noncomputable def c9M : Machine 4 := unpackMachine4 405581287
noncomputable def c9t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc00fc0330c8c0e000c03103c400c0000c00303003d
noncomputable def c9S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c9t⟩
theorem c9t_closed : every (GhostNGram.checkLocal c9M c9S 1) c9t.values = true := by
  decide +kernel
noncomputable def c9 : VerifiedNonhalting4 := ⟨c9M,
  GhostNGram.check_neverHalts c9M c9S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c9t_closed)⟩
noncomputable def c10M : Machine 4 := unpackMachine4 411981287
noncomputable def c10t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c03c00cc033038c32003800300f403103c400c0000c003030032
noncomputable def c10S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c10t⟩
theorem c10t_closed : every (GhostNGram.checkLocal c10M c10S 1) c10t.values = true := by
  decide +kernel
noncomputable def c10 : VerifiedNonhalting4 := ⟨c10M,
  GhostNGram.check_neverHalts c10M c10S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c10t_closed)⟩
noncomputable def c11M : Machine 4 := unpackMachine4 421581287
noncomputable def c11tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc40031003c4300c0000030003c000f00c
noncomputable def c11tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c00cc003f000c303e0c0f400fd0c0c830fe
noncomputable def c11t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61) c11tl c11tr
noncomputable def c11S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0xf0c0), c11t⟩
theorem c11tl_closed : every (GhostNGram.checkLocal c11M c11S 2) c11tl.values = true := by
  decide +kernel
theorem c11tr_closed : every (GhostNGram.checkLocal c11M c11S 2) c11tr.values = true := by
  decide +kernel
theorem c11t_closed : every (GhostNGram.checkLocal c11M c11S 2) c11t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61) c11tl c11tr (by decide +kernel) c11tl_closed c11tr_closed
noncomputable def c11 : VerifiedNonhalting4 := ⟨c11M,
  GhostNGram.check_neverHalts c11M c11S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c11t_closed)⟩
noncomputable def c12M : Machine 4 := unpackMachine4 424781287
noncomputable def c12tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30f7c3d03c43f100f7c0c00c7c000000c003033c31
noncomputable def c12tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc00fc0330f8cfe3ffbffd30c83fd33f7cfd3ff7c32
noncomputable def c12t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c12tl c12tr
noncomputable def c12S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c12t⟩
theorem c12tl_closed : every (GhostNGram.checkLocal c12M c12S 1) c12tl.values = true := by
  decide +kernel
theorem c12tr_closed : every (GhostNGram.checkLocal c12M c12S 1) c12tr.values = true := by
  decide +kernel
theorem c12t_closed : every (GhostNGram.checkLocal c12M c12S 1) c12t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c12tl c12tr (by decide +kernel) c12tl_closed c12tr_closed
noncomputable def c12 : VerifiedNonhalting4 := ⟨c12M,
  GhostNGram.check_neverHalts c12M c12S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c12t_closed)⟩
noncomputable def c13M : Machine 4 := unpackMachine4 427981287
noncomputable def c13tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfd33f4c3d0fc403df0f7c0c00c7c000000c0030300f1
noncomputable def c13tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3003f00cffe33fbcfefffbc3230fbffd0ff4ffd30cbc3e
noncomputable def c13t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c13tl c13tr
noncomputable def c13S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c13t⟩
theorem c13tl_closed : every (GhostNGram.checkLocal c13M c13S 1) c13tl.values = true := by
  decide +kernel
theorem c13tr_closed : every (GhostNGram.checkLocal c13M c13S 1) c13tr.values = true := by
  decide +kernel
theorem c13t_closed : every (GhostNGram.checkLocal c13M c13S 1) c13t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c13tl c13tr (by decide +kernel) c13tl_closed c13tr_closed
noncomputable def c13 : VerifiedNonhalting4 := ⟨c13M,
  GhostNGram.check_neverHalts c13M c13S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c13t_closed)⟩
noncomputable def c14M : Machine 4 := unpackMachine4 431181287
noncomputable def c14t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf00cc3230fb00300c40f10000c00303003d
noncomputable def c14S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c14t⟩
theorem c14t_closed : every (GhostNGram.checkLocal c14M c14S 1) c14t.values = true := by
  decide +kernel
noncomputable def c14 : VerifiedNonhalting4 := ⟨c14M,
  GhostNGram.check_neverHalts c14M c14S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c14t_closed)⟩
noncomputable def c15M : Machine 4 := unpackMachine4 2946389287
noncomputable def c15tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc03df00f4c031f00c4003d0c033300c000003000cc0000031
noncomputable def c15tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf00ffc03cc0033c00c300fcc3c8f0f2cc0c800f20c3cbf0f2
noncomputable def c15t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12338) c15tl c15tr
noncomputable def c15S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 7 3 2 0x3f3f30fc300), c15t⟩
theorem c15tl_closed : every (GhostNGram.checkLocal c15M c15S 2) c15tl.values = true := by
  decide +kernel
theorem c15tr_closed : every (GhostNGram.checkLocal c15M c15S 2) c15tr.values = true := by
  decide +kernel
theorem c15t_closed : every (GhostNGram.checkLocal c15M c15S 2) c15t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12338) c15tl c15tr (by decide +kernel) c15tl_closed c15tr_closed
noncomputable def c15 : VerifiedNonhalting4 := ⟨c15M,
  GhostNGram.check_neverHalts c15M c15S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c15t_closed)⟩
noncomputable def c16M : Machine 4 := unpackMachine4 5506389287
noncomputable def c16t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303c0f2c00fc0300c403d0000c003030c32
noncomputable def c16S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c16t⟩
theorem c16t_closed : every (GhostNGram.checkLocal c16M c16S 1) c16t.values = true := by
  decide +kernel
noncomputable def c16 : VerifiedNonhalting4 := ⟨c16M,
  GhostNGram.check_neverHalts c16M c16S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c16t_closed)⟩
noncomputable def c17M : Machine 4 := unpackMachine4 8066389287
noncomputable def c17t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf00cc0f03c8003c00c03100f400c0000c003030c32
noncomputable def c17S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c17t⟩
theorem c17t_closed : every (GhostNGram.checkLocal c17M c17S 1) c17t.values = true := by
  decide +kernel
noncomputable def c17 : VerifiedNonhalting4 := ⟨c17M,
  GhostNGram.check_neverHalts c17M c17S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c17t_closed)⟩
noncomputable def c18M : Machine 4 := unpackMachine4 9346389287
noncomputable def c18t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303c0f2c00fc0300c403d0000c003030c32
noncomputable def c18S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c18t⟩
theorem c18t_closed : every (GhostNGram.checkLocal c18M c18S 1) c18t.values = true := by
  decide +kernel
noncomputable def c18 : VerifiedNonhalting4 := ⟨c18M,
  GhostNGram.check_neverHalts c18M c18S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c18t_closed)⟩
noncomputable def c19M : Machine 4 := unpackMachine4 11906389287
noncomputable def c19t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cc0f000f003f00c03d30c8c0c0000c0000c40f2
noncomputable def c19S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c19t⟩
theorem c19t_closed : every (GhostNGram.checkLocal c19M c19S 1) c19t.values = true := by
  decide +kernel
noncomputable def c19 : VerifiedNonhalting4 := ⟨c19M,
  GhostNGram.check_neverHalts c19M c19S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c19t_closed)⟩
noncomputable def c20M : Machine 4 := unpackMachine4 18306389287
noncomputable def c20t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30fc0f2c00fc0300c403d0000c003030c32
noncomputable def c20S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c20t⟩
theorem c20t_closed : every (GhostNGram.checkLocal c20M c20S 1) c20t.values = true := by
  decide +kernel
noncomputable def c20 : VerifiedNonhalting4 := ⟨c20M,
  GhostNGram.check_neverHalts c20M c20S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c20t_closed)⟩
noncomputable def c21M : Machine 4 := unpackMachine4 20866389287
noncomputable def c21tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf320cf4c320cc4ccc00c403d3c30cc03030f000000c0003000cc
noncomputable def c21tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f3fccfcf3ff0ff03f30fc33ff30ff03c30fc0333cb003cc0c03f
noncomputable def c21t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c21tl c21tr
noncomputable def c21S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c21t⟩
theorem c21tl_closed : every (GhostNGram.checkLocal c21M c21S 1) c21tl.values = true := by
  decide +kernel
theorem c21tr_closed : every (GhostNGram.checkLocal c21M c21S 1) c21tr.values = true := by
  decide +kernel
theorem c21t_closed : every (GhostNGram.checkLocal c21M c21S 1) c21t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c21tl c21tr (by decide +kernel) c21tl_closed c21tr_closed
noncomputable def c21 : VerifiedNonhalting4 := ⟨c21M,
  GhostNGram.check_neverHalts c21M c21S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c21t_closed)⟩
noncomputable def c22M : Machine 4 := unpackMachine4 22146389287
noncomputable def c22t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfff30fccffc00c0f20fcbc030ff403d03f4c0c0000c0000c4c32
noncomputable def c22S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c22t⟩
theorem c22t_closed : every (GhostNGram.checkLocal c22M c22S 1) c22t.values = true := by
  decide +kernel
noncomputable def c22 : VerifiedNonhalting4 := ⟨c22M,
  GhostNGram.check_neverHalts c22M c22S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c22t_closed)⟩
noncomputable def c23M : Machine 4 := unpackMachine4 24706389287
noncomputable def c23tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3203c803100f4c323c00c0c0000c000c00f0c
noncomputable def c23tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3f03ff3c3ff0cc3fc30fcc3f00f303fc0c3c3
noncomputable def c23t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12291) c23tl c23tr
noncomputable def c23S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c23t⟩
theorem c23tl_closed : every (GhostNGram.checkLocal c23M c23S 1) c23tl.values = true := by
  decide +kernel
theorem c23tr_closed : every (GhostNGram.checkLocal c23M c23S 1) c23tr.values = true := by
  decide +kernel
theorem c23t_closed : every (GhostNGram.checkLocal c23M c23S 1) c23t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12291) c23tl c23tr (by decide +kernel) c23tl_closed c23tr_closed
noncomputable def c23 : VerifiedNonhalting4 := ⟨c23M,
  GhostNGram.check_neverHalts c23M c23S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c23t_closed)⟩
noncomputable def c24M : Machine 4 := unpackMachine4 386397287
noncomputable def c24tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf4f0c00c4f000000c000c00c0c
noncomputable def c24tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf30c0c3c30f3033ccb003f00ff03
noncomputable def c24t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c24tl c24tr
noncomputable def c24S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c24t⟩
theorem c24tl_closed : every (GhostNGram.checkLocal c24M c24S 1) c24tl.values = true := by
  decide +kernel
theorem c24tr_closed : every (GhostNGram.checkLocal c24M c24S 1) c24tr.values = true := by
  decide +kernel
theorem c24t_closed : every (GhostNGram.checkLocal c24M c24S 1) c24t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c24tl c24tr (by decide +kernel) c24tl_closed c24tr_closed
noncomputable def c24 : VerifiedNonhalting4 := ⟨c24M,
  GhostNGram.check_neverHalts c24M c24S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c24t_closed)⟩
noncomputable def c25M : Machine 4 := unpackMachine4 386245327
noncomputable def c25t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 6 0x30cbc0330300000030031
noncomputable def c25S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c25t⟩
theorem c25t_closed : every (GhostNGram.checkLocal c25M c25S 1) c25t.values = true := by
  decide +kernel
noncomputable def c25 : VerifiedNonhalting4 := ⟨c25M,
  GhostNGram.check_neverHalts c25M c25S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c25t_closed)⟩
noncomputable def c26M : Machine 4 := unpackMachine4 386309347
noncomputable def c26t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0300c8c32300c031000000c303000d
noncomputable def c26S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c26t⟩
theorem c26t_closed : every (GhostNGram.checkLocal c26M c26S 1) c26t.values = true := by
  decide +kernel
noncomputable def c26 : VerifiedNonhalting4 := ⟨c26M,
  GhostNGram.check_neverHalts c26M c26S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c26t_closed)⟩
noncomputable def c27M : Machine 4 := unpackMachine4 386317347
noncomputable def c27t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3c0330c800300c4000303000d
noncomputable def c27S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c27t⟩
theorem c27t_closed : every (GhostNGram.checkLocal c27M c27S 1) c27t.values = true := by
  decide +kernel
noncomputable def c27 : VerifiedNonhalting4 := ⟨c27M,
  GhostNGram.check_neverHalts c27M c27S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c27t_closed)⟩
noncomputable def c28M : Machine 4 := unpackMachine4 4226373347
noncomputable def c28tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf0cfc3030c3033c0ccc33cc000330c000000c0330300c
noncomputable def c28tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfcc403d0cc73313cc703130c7cccc330ccc00c7c31
noncomputable def c28tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 204) c28tll c28tlr
noncomputable def c28trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ccbf3230cbc32ccc8f3dfcf433d30f7c3dccf7032
noncomputable def c28trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c3ff0ff30cc0ff03cf03fc0cc0333cbcf2f00ccc3
noncomputable def c28tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c28trl c28trr
noncomputable def c28t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12349) c28tl c28tr
noncomputable def c28S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c28t⟩
theorem c28tll_closed : every (GhostNGram.checkLocal c28M c28S 1) c28tll.values = true := by
  decide +kernel
theorem c28tlr_closed : every (GhostNGram.checkLocal c28M c28S 1) c28tlr.values = true := by
  decide +kernel
theorem c28tl_closed : every (GhostNGram.checkLocal c28M c28S 1) c28tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 204) c28tll c28tlr (by decide +kernel) c28tll_closed c28tlr_closed
theorem c28trl_closed : every (GhostNGram.checkLocal c28M c28S 1) c28trl.values = true := by
  decide +kernel
theorem c28trr_closed : every (GhostNGram.checkLocal c28M c28S 1) c28trr.values = true := by
  decide +kernel
theorem c28tr_closed : every (GhostNGram.checkLocal c28M c28S 1) c28tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c28trl c28trr (by decide +kernel) c28trl_closed c28trr_closed
theorem c28t_closed : every (GhostNGram.checkLocal c28M c28S 1) c28t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12349) c28tl c28tr (by decide +kernel) c28tl_closed c28tr_closed
noncomputable def c28 : VerifiedNonhalting4 := ⟨c28M,
  GhostNGram.check_neverHalts c28M c28S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c28t_closed)⟩
noncomputable def c29M : Machine 4 := unpackMachine4 17026373347
noncomputable def c29tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30f7c3d0cc7ccc00c403d0330f0cfc30c0c00000c0f030ccc
noncomputable def c29tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c3ffcfff03f3cbc03f30cf32fcc8c323cf7f3df0c8cf2
noncomputable def c29t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c29tl c29tr
noncomputable def c29S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c29t⟩
theorem c29tl_closed : every (GhostNGram.checkLocal c29M c29S 1) c29tl.values = true := by
  decide +kernel
theorem c29tr_closed : every (GhostNGram.checkLocal c29M c29S 1) c29tr.values = true := by
  decide +kernel
theorem c29t_closed : every (GhostNGram.checkLocal c29M c29S 1) c29t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c29tl c29tr (by decide +kernel) c29tl_closed c29tr_closed
noncomputable def c29 : VerifiedNonhalting4 := ⟨c29M,
  GhostNGram.check_neverHalts c29M c29S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c29t_closed)⟩
noncomputable def c30M : Machine 4 := unpackMachine4 389581347
noncomputable def c30tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f1000c43031003c4300c00000c00030030f00c
noncomputable def c30tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc00c30ce3c00cf0320c0f400fd0c0c8300e
noncomputable def c30t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61) c30tl c30tr
noncomputable def c30S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0xf0c0), c30t⟩
theorem c30tl_closed : every (GhostNGram.checkLocal c30M c30S 2) c30tl.values = true := by
  decide +kernel
theorem c30tr_closed : every (GhostNGram.checkLocal c30M c30S 2) c30tr.values = true := by
  decide +kernel
theorem c30t_closed : every (GhostNGram.checkLocal c30M c30S 2) c30t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61) c30tl c30tr (by decide +kernel) c30tl_closed c30tr_closed
noncomputable def c30 : VerifiedNonhalting4 := ⟨c30M,
  GhostNGram.check_neverHalts c30M c30S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c30t_closed)⟩
noncomputable def c31M : Machine 4 := unpackMachine4 392781347
noncomputable def c31tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x30f403dc0f4ff10fc73f1ffc4cf103c70f100c40003033c0cc0c7cf1
noncomputable def c31tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf00cfceff38cce303bc0ef33bffdcff4ffdf3f40fdc3f4cfd0ff4c32
noncomputable def c31t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c31tl c31tr
noncomputable def c31S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c31t⟩
theorem c31tl_closed : every (GhostNGram.checkLocal c31M c31S 1) c31tl.values = true := by
  decide +kernel
theorem c31tr_closed : every (GhostNGram.checkLocal c31M c31S 1) c31tr.values = true := by
  decide +kernel
theorem c31t_closed : every (GhostNGram.checkLocal c31M c31S 1) c31t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c31tl c31tr (by decide +kernel) c31tl_closed c31tr_closed
noncomputable def c31 : VerifiedNonhalting4 := ⟨c31M,
  GhostNGram.check_neverHalts c31M c31S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c31t_closed)⟩
noncomputable def c32M : Machine 4 := unpackMachine4 395981347
noncomputable def c32tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf1c3c703130c7c313033c0c000000cc030031
noncomputable def c32tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfdc3f703d30f7c3d3fc7ff1f3c43f1cfc403d
noncomputable def c32tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3313) c32tll c32tlr
noncomputable def c32trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xec03b03230cbc323ff7ffdf3f43fdcff4032
noncomputable def c32trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc03f00f3ce3f3bfce333bccef0380cec3383ce
noncomputable def c32tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c32trl c32trr
noncomputable def c32t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c32tl c32tr
noncomputable def c32S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c32t⟩
theorem c32tll_closed : every (GhostNGram.checkLocal c32M c32S 1) c32tll.values = true := by
  decide +kernel
theorem c32tlr_closed : every (GhostNGram.checkLocal c32M c32S 1) c32tlr.values = true := by
  decide +kernel
theorem c32tl_closed : every (GhostNGram.checkLocal c32M c32S 1) c32tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3313) c32tll c32tlr (by decide +kernel) c32tll_closed c32tlr_closed
theorem c32trl_closed : every (GhostNGram.checkLocal c32M c32S 1) c32trl.values = true := by
  decide +kernel
theorem c32trr_closed : every (GhostNGram.checkLocal c32M c32S 1) c32trr.values = true := by
  decide +kernel
theorem c32tr_closed : every (GhostNGram.checkLocal c32M c32S 1) c32tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c32trl c32trr (by decide +kernel) c32trl_closed c32trr_closed
theorem c32t_closed : every (GhostNGram.checkLocal c32M c32S 1) c32t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c32tl c32tr (by decide +kernel) c32tl_closed c32tr_closed
noncomputable def c32 : VerifiedNonhalting4 := ⟨c32M,
  GhostNGram.check_neverHalts c32M c32S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c32t_closed)⟩
noncomputable def c33M : Machine 4 := unpackMachine4 399181347
noncomputable def c33t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf00cc32303b00300c40f10000c00303003d
noncomputable def c33S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c33t⟩
theorem c33t_closed : every (GhostNGram.checkLocal c33M c33S 1) c33t.values = true := by
  decide +kernel
noncomputable def c33 : VerifiedNonhalting4 := ⟨c33M,
  GhostNGram.check_neverHalts c33M c33S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c33t_closed)⟩
noncomputable def c34M : Machine 4 := unpackMachine4 405581347
noncomputable def c34t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0300f4c323038031000000c30300f1
noncomputable def c34S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c34t⟩
theorem c34t_closed : every (GhostNGram.checkLocal c34M c34S 1) c34t.values = true := by
  decide +kernel
noncomputable def c34 : VerifiedNonhalting4 := ⟨c34M,
  GhostNGram.check_neverHalts c34M c34S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c34t_closed)⟩
noncomputable def c35M : Machine 4 := unpackMachine4 411981347
noncomputable def c35t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x300fc0330c800e30380f100f4c0c000000c00c4032
noncomputable def c35S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c35t⟩
theorem c35t_closed : every (GhostNGram.checkLocal c35M c35S 1) c35t.values = true := by
  decide +kernel
noncomputable def c35 : VerifiedNonhalting4 := ⟨c35M,
  GhostNGram.check_neverHalts c35M c35S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c35t_closed)⟩
noncomputable def c36M : Machine 4 := unpackMachine4 424781347
noncomputable def c36tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3d03f43f100f4c3d00c7c310000c0cf0300f1
noncomputable def c36tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf00cc3e33f8ffefff4c32f3f43fd3ff7c32
noncomputable def c36t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c36tl c36tr
noncomputable def c36S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c36t⟩
theorem c36tl_closed : every (GhostNGram.checkLocal c36M c36S 1) c36tl.values = true := by
  decide +kernel
theorem c36tr_closed : every (GhostNGram.checkLocal c36M c36S 1) c36tr.values = true := by
  decide +kernel
theorem c36t_closed : every (GhostNGram.checkLocal c36M c36S 1) c36t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c36tl c36tr (by decide +kernel) c36tl_closed c36tr_closed
noncomputable def c36 : VerifiedNonhalting4 := ⟨c36M,
  GhostNGram.check_neverHalts c36M c36S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c36t_closed)⟩
noncomputable def c37M : Machine 4 := unpackMachine4 427981347
noncomputable def c37tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33f7cfd30f7c3d03f40f10fc7c0c0000c0c00c403d
noncomputable def c37tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffef00ccfef3f8ffef0c8c3e3ff7ffd30cbc3e
noncomputable def c37t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c37tl c37tr
noncomputable def c37S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c37t⟩
theorem c37tl_closed : every (GhostNGram.checkLocal c37M c37S 1) c37tl.values = true := by
  decide +kernel
theorem c37tr_closed : every (GhostNGram.checkLocal c37M c37S 1) c37tr.values = true := by
  decide +kernel
theorem c37t_closed : every (GhostNGram.checkLocal c37M c37S 1) c37t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c37tl c37tr (by decide +kernel) c37tl_closed c37tr_closed
noncomputable def c37 : VerifiedNonhalting4 := ⟨c37M,
  GhostNGram.check_neverHalts c37M c37S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c37t_closed)⟩
noncomputable def c38M : Machine 4 := unpackMachine4 431181347
noncomputable def c38t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf00cc3230f80f10000c0c00c403d
noncomputable def c38S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c38t⟩
theorem c38t_closed : every (GhostNGram.checkLocal c38M c38S 1) c38t.values = true := by
  decide +kernel
noncomputable def c38 : VerifiedNonhalting4 := ⟨c38M,
  GhostNGram.check_neverHalts c38M c38S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c38t_closed)⟩
noncomputable def c39M : Machine 4 := unpackMachine4 2946389347
noncomputable def c39tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc0c8003d300f7c03d000c4c03100000300ccc033c031
noncomputable def c39tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f00f3c00c300f3c03cf0f2003c830f2cc3cbf0f2
noncomputable def c39t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208946) c39tl c39tr
noncomputable def c39S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 7 3 2 0x3f3f30fc300), c39t⟩
theorem c39tl_closed : every (GhostNGram.checkLocal c39M c39S 2) c39tl.values = true := by
  decide +kernel
theorem c39tr_closed : every (GhostNGram.checkLocal c39M c39S 2) c39tr.values = true := by
  decide +kernel
theorem c39t_closed : every (GhostNGram.checkLocal c39M c39S 2) c39t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208946) c39tl c39tr (by decide +kernel) c39tl_closed c39tr_closed
noncomputable def c39 : VerifiedNonhalting4 := ⟨c39M,
  GhostNGram.check_neverHalts c39M c39S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c39t_closed)⟩
noncomputable def c40M : Machine 4 := unpackMachine4 5506389347
noncomputable def c40t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303c0f2c00fc0300c403d0000c003030c32
noncomputable def c40S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c40t⟩
theorem c40t_closed : every (GhostNGram.checkLocal c40M c40S 1) c40t.values = true := by
  decide +kernel
noncomputable def c40 : VerifiedNonhalting4 := ⟨c40M,
  GhostNGram.check_neverHalts c40M c40S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c40t_closed)⟩
noncomputable def c41M : Machine 4 := unpackMachine4 8066389347
noncomputable def c41t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0f30c80f2f00c031000000c303003d
noncomputable def c41S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c41t⟩
theorem c41t_closed : every (GhostNGram.checkLocal c41M c41S 1) c41t.values = true := by
  decide +kernel
noncomputable def c41 : VerifiedNonhalting4 := ⟨c41M,
  GhostNGram.check_neverHalts c41M c41S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c41t_closed)⟩
noncomputable def c42M : Machine 4 := unpackMachine4 9346389347
noncomputable def c42t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303c0f2f00c03d0000c0c00c4c32
noncomputable def c42S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c42t⟩
theorem c42t_closed : every (GhostNGram.checkLocal c42M c42S 1) c42t.values = true := by
  decide +kernel
noncomputable def c42 : VerifiedNonhalting4 := ⟨c42M,
  GhostNGram.check_neverHalts c42M c42S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c42t_closed)⟩
noncomputable def c43M : Machine 4 := unpackMachine4 11906389347
noncomputable def c43t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303c003f00c00f00f4c320000c0c00c40f2
noncomputable def c43S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c43t⟩
theorem c43t_closed : every (GhostNGram.checkLocal c43M c43S 1) c43t.values = true := by
  decide +kernel
noncomputable def c43 : VerifiedNonhalting4 := ⟨c43M,
  GhostNGram.check_neverHalts c43M c43S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c43t_closed)⟩
noncomputable def c44M : Machine 4 := unpackMachine4 18306389347
noncomputable def c44t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fc0f2f00c03d0000c0c00c4c32
noncomputable def c44S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c44t⟩
theorem c44t_closed : every (GhostNGram.checkLocal c44M c44S 1) c44t.values = true := by
  decide +kernel
noncomputable def c44 : VerifiedNonhalting4 := ⟨c44M,
  GhostNGram.check_neverHalts c44M c44S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c44t_closed)⟩
noncomputable def c45M : Machine 4 := unpackMachine4 20866389347
noncomputable def c45tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30c833100f433d0330ccc0000c0c3c30031
noncomputable def c45tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3f30ffc3f3cfff0303c8cf2f00fcc3
noncomputable def c45t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c45tl c45tr
noncomputable def c45S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c45t⟩
theorem c45tl_closed : every (GhostNGram.checkLocal c45M c45S 1) c45tl.values = true := by
  decide +kernel
theorem c45tr_closed : every (GhostNGram.checkLocal c45M c45S 1) c45tr.values = true := by
  decide +kernel
theorem c45t_closed : every (GhostNGram.checkLocal c45M c45S 1) c45t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c45tl c45tr (by decide +kernel) c45tl_closed c45tr_closed
noncomputable def c45 : VerifiedNonhalting4 := ⟨c45M,
  GhostNGram.check_neverHalts c45M c45S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c45t_closed)⟩
noncomputable def c46M : Machine 4 := unpackMachine4 22146389347
noncomputable def c46t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcff3fffc0303c83f230fc0fd0ff40310000c0c00f4c32
noncomputable def c46S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c46t⟩
theorem c46t_closed : every (GhostNGram.checkLocal c46M c46S 1) c46t.values = true := by
  decide +kernel
noncomputable def c46 : VerifiedNonhalting4 := ⟨c46M,
  GhostNGram.check_neverHalts c46M c46S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c46t_closed)⟩
noncomputable def c47M : Machine 4 := unpackMachine4 24706389347
noncomputable def c47tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cc803d30c8f0c00003003030031
noncomputable def c47tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcc3f3cfc3c3f00ff03f30ffc3
noncomputable def c47t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c47tl c47tr
noncomputable def c47S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c47t⟩
theorem c47tl_closed : every (GhostNGram.checkLocal c47M c47S 1) c47tl.values = true := by
  decide +kernel
theorem c47tr_closed : every (GhostNGram.checkLocal c47M c47S 1) c47tr.values = true := by
  decide +kernel
theorem c47t_closed : every (GhostNGram.checkLocal c47M c47S 1) c47t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c47tl c47tr (by decide +kernel) c47tl_closed c47tr_closed
noncomputable def c47 : VerifiedNonhalting4 := ⟨c47M,
  GhostNGram.check_neverHalts c47M c47S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c47t_closed)⟩
noncomputable def c48M : Machine 4 := unpackMachine4 386397347
noncomputable def c48t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30fcc33ccbc03fc0c03100f4c0c00003003c30c32
noncomputable def c48S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c48t⟩
theorem c48t_closed : every (GhostNGram.checkLocal c48M c48S 1) c48t.values = true := by
  decide +kernel
noncomputable def c48 : VerifiedNonhalting4 := ⟨c48M,
  GhostNGram.check_neverHalts c48M c48S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c48t_closed)⟩
noncomputable def c49M : Machine 4 := unpackMachine4 399045367
noncomputable def c49t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3c03003800300c40003030c32
noncomputable def c49S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c49t⟩
theorem c49t_closed : every (GhostNGram.checkLocal c49M c49S 1) c49t.values = true := by
  decide +kernel
noncomputable def c49 : VerifiedNonhalting4 := ⟨c49M,
  GhostNGram.check_neverHalts c49M c49S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c49t_closed)⟩
noncomputable def c50M : Machine 4 := unpackMachine4 405445367
noncomputable def c50t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 6 0x3bc0300c40003030c32
noncomputable def c50S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c50t⟩
theorem c50t_closed : every (GhostNGram.checkLocal c50M c50S 1) c50t.values = true := by
  decide +kernel
noncomputable def c50 : VerifiedNonhalting4 := ⟨c50M,
  GhostNGram.check_neverHalts c50M c50S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c50t_closed)⟩
noncomputable def c51M : Machine 4 := unpackMachine4 408645367
noncomputable def c51t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 6 0x3bc0300c40003030c32
noncomputable def c51S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c51t⟩
theorem c51t_closed : every (GhostNGram.checkLocal c51M c51S 1) c51t.values = true := by
  decide +kernel
noncomputable def c51 : VerifiedNonhalting4 := ⟨c51M,
  GhostNGram.check_neverHalts c51M c51S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c51t_closed)⟩
noncomputable def c52M : Machine 4 := unpackMachine4 415045367
noncomputable def c52t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3c03003800300c40003030c32
noncomputable def c52S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c52t⟩
theorem c52t_closed : every (GhostNGram.checkLocal c52M c52S 1) c52t.values = true := by
  decide +kernel
noncomputable def c52 : VerifiedNonhalting4 := ⟨c52M,
  GhostNGram.check_neverHalts c52M c52S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c52t_closed)⟩
noncomputable def c53M : Machine 4 := unpackMachine4 421517367
noncomputable def c53t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0330c803e000c0310000c00303000d
noncomputable def c53S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c53t⟩
theorem c53t_closed : every (GhostNGram.checkLocal c53M c53S 1) c53t.values = true := by
  decide +kernel
noncomputable def c53 : VerifiedNonhalting4 := ⟨c53M,
  GhostNGram.check_neverHalts c53M c53S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c53t_closed)⟩
noncomputable def c54M : Machine 4 := unpackMachine4 421597367
noncomputable def c54t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cc3fc0c0c300f8c323ccbc0300c4c0c3c303000000c003c0003d
noncomputable def c54S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c54t⟩
theorem c54t_closed : every (GhostNGram.checkLocal c54M c54S 1) c54t.values = true := by
  decide +kernel
noncomputable def c54 : VerifiedNonhalting4 := ⟨c54M,
  GhostNGram.check_neverHalts c54M c54S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c54t_closed)⟩
noncomputable def c55M : Machine 4 := unpackMachine4 1717445367
noncomputable def c55tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c30c0cf03030c03030c00003000cc0000c
noncomputable def c55tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc83313cc7f3100c4c310330cccf333c31
noncomputable def c55tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16140) c55tll c55tlr
noncomputable def c55trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf803e30fbc3efcc8cf2f0c83323ccbcf2
noncomputable def c55trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f0f330fcc3f03cf03fcf8c03f00ff03
noncomputable def c55tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3902) c55trl c55trr
noncomputable def c55t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c55tl c55tr
noncomputable def c55S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c55t⟩
theorem c55tll_closed : every (GhostNGram.checkLocal c55M c55S 1) c55tll.values = true := by
  decide +kernel
theorem c55tlr_closed : every (GhostNGram.checkLocal c55M c55S 1) c55tlr.values = true := by
  decide +kernel
theorem c55tl_closed : every (GhostNGram.checkLocal c55M c55S 1) c55tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16140) c55tll c55tlr (by decide +kernel) c55tll_closed c55tlr_closed
theorem c55trl_closed : every (GhostNGram.checkLocal c55M c55S 1) c55trl.values = true := by
  decide +kernel
theorem c55trr_closed : every (GhostNGram.checkLocal c55M c55S 1) c55trr.values = true := by
  decide +kernel
theorem c55tr_closed : every (GhostNGram.checkLocal c55M c55S 1) c55tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3902) c55trl c55trr (by decide +kernel) c55trl_closed c55trr_closed
theorem c55t_closed : every (GhostNGram.checkLocal c55M c55S 1) c55t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c55tl c55tr (by decide +kernel) c55tl_closed c55tr_closed
noncomputable def c55 : VerifiedNonhalting4 := ⟨c55M,
  GhostNGram.check_neverHalts c55M c55S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c55t_closed)⟩
noncomputable def c56M : Machine 4 := unpackMachine4 4277445367
noncomputable def c56tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xfc0c00c300c0cf30303c0cf0030300c0000000c000030f00c
noncomputable def c56tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf0c8f032030cbcc32000cbc03200330003100cc43032
noncomputable def c56tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246540) c56tll c56tlr
noncomputable def c56trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf00f30033c00ff003000f8303e00ccbc3320c3c83003
noncomputable def c56trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3f03c30c3cc30cf00fccc0cf3033f00ffc030cc0ff303
noncomputable def c56tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 211971) c56trl c56trr
noncomputable def c56t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64562) c56tl c56tr
noncomputable def c56S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xccc00), (unpackWindows 4 3 2 0x3c3f00), c56t⟩
theorem c56tll_closed : every (GhostNGram.checkLocal c56M c56S 2) c56tll.values = true := by
  decide +kernel
theorem c56tlr_closed : every (GhostNGram.checkLocal c56M c56S 2) c56tlr.values = true := by
  decide +kernel
theorem c56tl_closed : every (GhostNGram.checkLocal c56M c56S 2) c56tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246540) c56tll c56tlr (by decide +kernel) c56tll_closed c56tlr_closed
theorem c56trl_closed : every (GhostNGram.checkLocal c56M c56S 2) c56trl.values = true := by
  decide +kernel
theorem c56trr_closed : every (GhostNGram.checkLocal c56M c56S 2) c56trr.values = true := by
  decide +kernel
theorem c56tr_closed : every (GhostNGram.checkLocal c56M c56S 2) c56tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 211971) c56trl c56trr (by decide +kernel) c56trl_closed c56trr_closed
theorem c56t_closed : every (GhostNGram.checkLocal c56M c56S 2) c56t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64562) c56tl c56tr (by decide +kernel) c56tl_closed c56tr_closed
noncomputable def c56 : VerifiedNonhalting4 := ⟨c56M,
  GhostNGram.check_neverHalts c56M c56S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c56t_closed)⟩
noncomputable def c57M : Machine 4 := unpackMachine4 8117445367
noncomputable def c57t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf03ccf200fbc0300c433100000c03030c32
noncomputable def c57S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c57t⟩
theorem c57t_closed : every (GhostNGram.checkLocal c57M c57S 1) c57t.values = true := by
  decide +kernel
noncomputable def c57 : VerifiedNonhalting4 := ⟨c57M,
  GhostNGram.check_neverHalts c57M c57S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c57t_closed)⟩
noncomputable def c58M : Machine 4 := unpackMachine4 10677445367
noncomputable def c58tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30c833200c433100c830c3c3000c00000c030300cc
noncomputable def c58tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c0ffc3ff03330fcc3300fc0333c803e30f8f03
noncomputable def c58t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c58tl c58tr
noncomputable def c58S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c58t⟩
theorem c58tl_closed : every (GhostNGram.checkLocal c58M c58S 1) c58tl.values = true := by
  decide +kernel
theorem c58tr_closed : every (GhostNGram.checkLocal c58M c58S 1) c58tr.values = true := by
  decide +kernel
theorem c58t_closed : every (GhostNGram.checkLocal c58M c58S 1) c58t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c58tl c58tr (by decide +kernel) c58tl_closed c58tr_closed
noncomputable def c58 : VerifiedNonhalting4 := ⟨c58M,
  GhostNGram.check_neverHalts c58M c58S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c58t_closed)⟩
noncomputable def c59M : Machine 4 := unpackMachine4 11957445367
noncomputable def c59t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc0ff03fc0300f8003003c33130c8c0c00000c000c4cf2
noncomputable def c59S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c59t⟩
theorem c59t_closed : every (GhostNGram.checkLocal c59M c59S 1) c59t.values = true := by
  decide +kernel
noncomputable def c59 : VerifiedNonhalting4 := ⟨c59M,
  GhostNGram.check_neverHalts c59M c59S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c59t_closed)⟩
noncomputable def c60M : Machine 4 := unpackMachine4 15797445367
noncomputable def c60tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcc0c30f0cfc30c0c00000c00033c0c
noncomputable def c60tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c32f3c403230c8331f330031f0c7f31
noncomputable def c60tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3276) c60tll c60tlr
noncomputable def c60trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3e30fbc3e0cfbcf23ccbf3233c803e
noncomputable def c60trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcffcc3f0fff03300fc033c0ccc3
noncomputable def c60tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16190) c60trl c60trr
noncomputable def c60t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c60tl c60tr
noncomputable def c60S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c60t⟩
theorem c60tll_closed : every (GhostNGram.checkLocal c60M c60S 1) c60tll.values = true := by
  decide +kernel
theorem c60tlr_closed : every (GhostNGram.checkLocal c60M c60S 1) c60tlr.values = true := by
  decide +kernel
theorem c60tl_closed : every (GhostNGram.checkLocal c60M c60S 1) c60tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3276) c60tll c60tlr (by decide +kernel) c60tll_closed c60tlr_closed
theorem c60trl_closed : every (GhostNGram.checkLocal c60M c60S 1) c60trl.values = true := by
  decide +kernel
theorem c60trr_closed : every (GhostNGram.checkLocal c60M c60S 1) c60trr.values = true := by
  decide +kernel
theorem c60tr_closed : every (GhostNGram.checkLocal c60M c60S 1) c60tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16190) c60trl c60trr (by decide +kernel) c60trl_closed c60trr_closed
theorem c60t_closed : every (GhostNGram.checkLocal c60M c60S 1) c60t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c60tl c60tr (by decide +kernel) c60tl_closed c60tr_closed
noncomputable def c60 : VerifiedNonhalting4 := ⟨c60M,
  GhostNGram.check_neverHalts c60M c60S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c60t_closed)⟩
noncomputable def c61M : Machine 4 := unpackMachine4 17077445367
noncomputable def c61tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc3030c3c30c0c00000c00033c0c
noncomputable def c61tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc8c32f0c83313333ccc00c4032
noncomputable def c61tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 204) c61tll c61tlr
noncomputable def c61trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cfbc3e0cf803efcc8cf2f3c8c3e
noncomputable def c61trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcffcc3f0fff03300fc033c0ccc3
noncomputable def c61tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16190) c61trl c61trr
noncomputable def c61t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c61tl c61tr
noncomputable def c61S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c61t⟩
theorem c61tll_closed : every (GhostNGram.checkLocal c61M c61S 1) c61tll.values = true := by
  decide +kernel
theorem c61tlr_closed : every (GhostNGram.checkLocal c61M c61S 1) c61tlr.values = true := by
  decide +kernel
theorem c61tl_closed : every (GhostNGram.checkLocal c61M c61S 1) c61tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 204) c61tll c61tlr (by decide +kernel) c61tll_closed c61tlr_closed
theorem c61trl_closed : every (GhostNGram.checkLocal c61M c61S 1) c61trl.values = true := by
  decide +kernel
theorem c61trr_closed : every (GhostNGram.checkLocal c61M c61S 1) c61trr.values = true := by
  decide +kernel
theorem c61tr_closed : every (GhostNGram.checkLocal c61M c61S 1) c61tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16190) c61trl c61trr (by decide +kernel) c61trl_closed c61trr_closed
theorem c61t_closed : every (GhostNGram.checkLocal c61M c61S 1) c61t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c61tl c61tr (by decide +kernel) c61tl_closed c61tr_closed
noncomputable def c61 : VerifiedNonhalting4 := ⟨c61M,
  GhostNGram.check_neverHalts c61M c61S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c61t_closed)⟩
noncomputable def c62M : Machine 4 := unpackMachine4 18357445367
noncomputable def c62tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcc803230c80313333ccc0cc7f0c0c30f0c3030000030000cf0300cc
noncomputable def c62tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f3ff30fc3ffc0fc033c0ccc3fcf833e3cf8c3e33c803ef0f8c03
noncomputable def c62t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c62tl c62tr
noncomputable def c62S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c62t⟩
theorem c62tl_closed : every (GhostNGram.checkLocal c62M c62S 1) c62tl.values = true := by
  decide +kernel
theorem c62tr_closed : every (GhostNGram.checkLocal c62M c62S 1) c62tr.values = true := by
  decide +kernel
theorem c62t_closed : every (GhostNGram.checkLocal c62M c62S 1) c62t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c62tl c62tr (by decide +kernel) c62tl_closed c62tr_closed
noncomputable def c62 : VerifiedNonhalting4 := ⟨c62M,
  GhostNGram.check_neverHalts c62M c62S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c62t_closed)⟩
noncomputable def c63M : Machine 4 := unpackMachine4 20917445367
noncomputable def c63tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30c80310cc4f0c00000c03030ccc
noncomputable def c63tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcffcc3f0ffc0333c803e0cfbf03
noncomputable def c63t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c63tl c63tr
noncomputable def c63S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c63t⟩
theorem c63tl_closed : every (GhostNGram.checkLocal c63M c63S 1) c63tl.values = true := by
  decide +kernel
theorem c63tr_closed : every (GhostNGram.checkLocal c63M c63S 1) c63tr.values = true := by
  decide +kernel
theorem c63t_closed : every (GhostNGram.checkLocal c63M c63S 1) c63t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c63tl c63tr (by decide +kernel) c63tl_closed c63tr_closed
noncomputable def c63 : VerifiedNonhalting4 := ⟨c63M,
  GhostNGram.check_neverHalts c63M c63S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c63t_closed)⟩
noncomputable def c64M : Machine 4 := unpackMachine4 23477445367
noncomputable def c64tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xff23cc8cf230c833100c83320f3030c3c3000c00000c03030031
noncomputable def c64tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3ffffff0fcfc3ff0ff3f330cf03fc0cc0333f8ffef00fcc3
noncomputable def c64t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c64tl c64tr
noncomputable def c64S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c64t⟩
theorem c64tl_closed : every (GhostNGram.checkLocal c64M c64S 1) c64tl.values = true := by
  decide +kernel
theorem c64tr_closed : every (GhostNGram.checkLocal c64M c64S 1) c64tr.values = true := by
  decide +kernel
theorem c64t_closed : every (GhostNGram.checkLocal c64M c64S 1) c64t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c64tl c64tr (by decide +kernel) c64tl_closed c64tr_closed
noncomputable def c64 : VerifiedNonhalting4 := ⟨c64M,
  GhostNGram.check_neverHalts c64M c64S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c64t_closed)⟩
noncomputable def c65M : Machine 4 := unpackMachine4 24757445367
noncomputable def c65tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fc803e30c8f3233c8f0c00c40c000003003030331
noncomputable def c65tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffccfff3fc3ffff0fc3ffc0fcc30f0ff3f
noncomputable def c65t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15363) c65tl c65tr
noncomputable def c65S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c65t⟩
theorem c65tl_closed : every (GhostNGram.checkLocal c65M c65S 1) c65tl.values = true := by
  decide +kernel
theorem c65tr_closed : every (GhostNGram.checkLocal c65M c65S 1) c65tr.values = true := by
  decide +kernel
theorem c65t_closed : every (GhostNGram.checkLocal c65M c65S 1) c65t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15363) c65tl c65tr (by decide +kernel) c65tl_closed c65tr_closed
noncomputable def c65 : VerifiedNonhalting4 := ⟨c65M,
  GhostNGram.check_neverHalts c65M c65S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c65t_closed)⟩
noncomputable def c66M : Machine 4 := unpackMachine4 440693367
noncomputable def c66t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cc3f00ff0330f8f3200f8f3e033403103c4c0c00003003c30c32
noncomputable def c66S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c66t⟩
theorem c66t_closed : every (GhostNGram.checkLocal c66M c66S 1) c66t.values = true := by
  decide +kernel
noncomputable def c66 : VerifiedNonhalting4 := ⟨c66M,
  GhostNGram.check_neverHalts c66M c66S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c66t_closed)⟩
noncomputable def c67M : Machine 4 := unpackMachine4 440717367
noncomputable def c67t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cc30c0ff033cf803e30fbc0330c80f10334f0c0000c0c00c4f32
noncomputable def c67S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c67t⟩
theorem c67t_closed : every (GhostNGram.checkLocal c67M c67S 1) c67t.values = true := by
  decide +kernel
noncomputable def c67 : VerifiedNonhalting4 := ⟨c67M,
  GhostNGram.check_neverHalts c67M c67S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c67t_closed)⟩
noncomputable def c68M : Machine 4 := unpackMachine4 440797367
noncomputable def c68tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30c80f103f4f0c00003003030031
noncomputable def c68tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff0fcc30f0fc0300f8c3e3cfbf03
noncomputable def c68t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c68tl c68tr
noncomputable def c68S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c68t⟩
theorem c68tl_closed : every (GhostNGram.checkLocal c68M c68S 1) c68tl.values = true := by
  decide +kernel
theorem c68tr_closed : every (GhostNGram.checkLocal c68M c68S 1) c68tr.values = true := by
  decide +kernel
theorem c68t_closed : every (GhostNGram.checkLocal c68M c68S 1) c68t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c68tl c68tr (by decide +kernel) c68tl_closed c68tr_closed
noncomputable def c68 : VerifiedNonhalting4 := ⟨c68M,
  GhostNGram.check_neverHalts c68M c68S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c68t_closed)⟩
noncomputable def c69M : Machine 4 := unpackMachine4 3003845367
noncomputable def c69tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc3c83032cc0c800f2000c4c03100000300ccc033c031
noncomputable def c69tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f00f3c00c300f3c03cc03e3c3cbf0f2000fbc03e
noncomputable def c69t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209138) c69tl c69tr
noncomputable def c69S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 7 3 2 0x3f3f30fc300), c69t⟩
theorem c69tl_closed : every (GhostNGram.checkLocal c69M c69S 2) c69tl.values = true := by
  decide +kernel
theorem c69tr_closed : every (GhostNGram.checkLocal c69M c69S 2) c69tr.values = true := by
  decide +kernel
theorem c69t_closed : every (GhostNGram.checkLocal c69M c69S 2) c69t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209138) c69tl c69tr (by decide +kernel) c69tl_closed c69tr_closed
noncomputable def c69 : VerifiedNonhalting4 := ⟨c69M,
  GhostNGram.check_neverHalts c69M c69S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c69t_closed)⟩
noncomputable def c70M : Machine 4 := unpackMachine4 11963845367
noncomputable def c70t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303c003f00c00f30c80f20000c0c00c403e
noncomputable def c70S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c70t⟩
theorem c70t_closed : every (GhostNGram.checkLocal c70M c70S 1) c70t.values = true := by
  decide +kernel
noncomputable def c70 : VerifiedNonhalting4 := ⟨c70M,
  GhostNGram.check_neverHalts c70M c70S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c70t_closed)⟩
noncomputable def c71M : Machine 4 := unpackMachine4 24763845367
noncomputable def c71tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c8c323cc8f0c00003003030031
noncomputable def c71tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcc3f3cfc3c3f00ff03f30ffc3
noncomputable def c71t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c71tl c71tr
noncomputable def c71S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c71t⟩
theorem c71tl_closed : every (GhostNGram.checkLocal c71M c71S 1) c71tl.values = true := by
  decide +kernel
theorem c71tr_closed : every (GhostNGram.checkLocal c71M c71S 1) c71tr.values = true := by
  decide +kernel
theorem c71t_closed : every (GhostNGram.checkLocal c71M c71S 1) c71t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c71tl c71tr (by decide +kernel) c71tl_closed c71tr_closed
noncomputable def c71 : VerifiedNonhalting4 := ⟨c71M,
  GhostNGram.check_neverHalts c71M c71S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c71t_closed)⟩
noncomputable def c72M : Machine 4 := unpackMachine4 447045367
noncomputable def c72t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30fcc300fbc03fc0c03130c8c0c00003003c30f32
noncomputable def c72S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c72t⟩
theorem c72t_closed : every (GhostNGram.checkLocal c72M c72S 1) c72t.values = true := by
  decide +kernel
noncomputable def c72 : VerifiedNonhalting4 := ⟨c72M,
  GhostNGram.check_neverHalts c72M c72S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c72t_closed)⟩
noncomputable def c73M : Machine 4 := unpackMachine4 1666245387
noncomputable def c73t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 6 0xf00c00f00c40003030c32
noncomputable def c73S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c73t⟩
theorem c73t_closed : every (GhostNGram.checkLocal c73M c73S 1) c73t.values = true := by
  decide +kernel
noncomputable def c73 : VerifiedNonhalting4 := ⟨c73M,
  GhostNGram.check_neverHalts c73M c73S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c73t_closed)⟩
noncomputable def c74M : Machine 4 := unpackMachine4 2946245387
noncomputable def c74t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 6 0xf00c00f00c40003030c32
noncomputable def c74S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c74t⟩
theorem c74t_closed : every (GhostNGram.checkLocal c74M c74S 1) c74t.values = true := by
  decide +kernel
noncomputable def c74 : VerifiedNonhalting4 := ⟨c74M,
  GhostNGram.check_neverHalts c74M c74S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c74t_closed)⟩
noncomputable def c75M : Machine 4 := unpackMachine4 4226245387
noncomputable def c75t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c003300fc0300c4032000000c3030c32
noncomputable def c75S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c75t⟩
theorem c75t_closed : every (GhostNGram.checkLocal c75M c75S 1) c75t.values = true := by
  decide +kernel
noncomputable def c75 : VerifiedNonhalting4 := ⟨c75M,
  GhostNGram.check_neverHalts c75M c75S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c75t_closed)⟩
noncomputable def c76M : Machine 4 := unpackMachine4 5506245387
noncomputable def c76t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xf000fc0300c40003030c32
noncomputable def c76S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c76t⟩
theorem c76t_closed : every (GhostNGram.checkLocal c76M c76S 1) c76t.values = true := by
  decide +kernel
noncomputable def c76 : VerifiedNonhalting4 := ⟨c76M,
  GhostNGram.check_neverHalts c76M c76S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c76t_closed)⟩
noncomputable def c77M : Machine 4 := unpackMachine4 8066245387
noncomputable def c77t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 6 0xf00c00f00c40003030c32
noncomputable def c77S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c77t⟩
theorem c77t_closed : every (GhostNGram.checkLocal c77M c77S 1) c77t.values = true := by
  decide +kernel
noncomputable def c77 : VerifiedNonhalting4 := ⟨c77M,
  GhostNGram.check_neverHalts c77M c77S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c77t_closed)⟩
noncomputable def c78M : Machine 4 := unpackMachine4 9346245387
noncomputable def c78t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 6 0xf00c00f00c40003030c32
noncomputable def c78S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c78t⟩
theorem c78t_closed : every (GhostNGram.checkLocal c78M c78S 1) c78t.values = true := by
  decide +kernel
noncomputable def c78 : VerifiedNonhalting4 := ⟨c78M,
  GhostNGram.check_neverHalts c78M c78S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c78t_closed)⟩
noncomputable def c79M : Machine 4 := unpackMachine4 10626245387
noncomputable def c79t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c003300fc0300c4032000000c3030c32
noncomputable def c79S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c79t⟩
theorem c79t_closed : every (GhostNGram.checkLocal c79M c79S 1) c79t.values = true := by
  decide +kernel
noncomputable def c79 : VerifiedNonhalting4 := ⟨c79M,
  GhostNGram.check_neverHalts c79M c79S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c79t_closed)⟩
noncomputable def c80M : Machine 4 := unpackMachine4 11906245387
noncomputable def c80t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xf000fc0300c40003030c32
noncomputable def c80S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c80t⟩
theorem c80t_closed : every (GhostNGram.checkLocal c80M c80S 1) c80t.values = true := by
  decide +kernel
noncomputable def c80 : VerifiedNonhalting4 := ⟨c80M,
  GhostNGram.check_neverHalts c80M c80S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c80t_closed)⟩
noncomputable def c81M : Machine 4 := unpackMachine4 14466309387
noncomputable def c81t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf00c03f30c8003300c031003400c0000c003030032
noncomputable def c81S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c81t⟩
theorem c81t_closed : every (GhostNGram.checkLocal c81M c81S 1) c81t.values = true := by
  decide +kernel
noncomputable def c81 : VerifiedNonhalting4 := ⟨c81M,
  GhostNGram.check_neverHalts c81M c81S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c81t_closed)⟩
noncomputable def c82M : Machine 4 := unpackMachine4 15746245387
noncomputable def c82t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30ffc3ff0cbc0300fcc31f0c7c0c0000c0c00c4c32
noncomputable def c82S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c82t⟩
theorem c82t_closed : every (GhostNGram.checkLocal c82M c82S 1) c82t.values = true := by
  decide +kernel
noncomputable def c82 : VerifiedNonhalting4 := ⟨c82M,
  GhostNGram.check_neverHalts c82M c82S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c82t_closed)⟩
noncomputable def c83M : Machine 4 := unpackMachine4 17026245387
noncomputable def c83t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 6 0xf00c03f00c40003030c32
noncomputable def c83S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c83t⟩
theorem c83t_closed : every (GhostNGram.checkLocal c83M c83S 1) c83t.values = true := by
  decide +kernel
noncomputable def c83 : VerifiedNonhalting4 := ⟨c83M,
  GhostNGram.check_neverHalts c83M c83S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c83t_closed)⟩
noncomputable def c84M : Machine 4 := unpackMachine4 18306245387
noncomputable def c84t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f000cc03f00c031000000c3030c32
noncomputable def c84S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c84t⟩
theorem c84t_closed : every (GhostNGram.checkLocal c84M c84S 1) c84t.values = true := by
  decide +kernel
noncomputable def c84 : VerifiedNonhalting4 := ⟨c84M,
  GhostNGram.check_neverHalts c84M c84S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c84t_closed)⟩
noncomputable def c85M : Machine 4 := unpackMachine4 20866245387
noncomputable def c85tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30c80310cc4f0c00000c03030ccc
noncomputable def c85tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcffc3f0cffcc333cbc03fc0c03f
noncomputable def c85t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c85tl c85tr
noncomputable def c85S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c85t⟩
theorem c85tl_closed : every (GhostNGram.checkLocal c85M c85S 1) c85tl.values = true := by
  decide +kernel
theorem c85tr_closed : every (GhostNGram.checkLocal c85M c85S 1) c85tr.values = true := by
  decide +kernel
theorem c85t_closed : every (GhostNGram.checkLocal c85M c85S 1) c85t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c85tl c85tr (by decide +kernel) c85tl_closed c85tr_closed
noncomputable def c85 : VerifiedNonhalting4 := ⟨c85M,
  GhostNGram.check_neverHalts c85M c85S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c85t_closed)⟩
noncomputable def c86M : Machine 4 := unpackMachine4 22152645387
noncomputable def c86tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c3c400f10c3c730f1000c4c03100000300ccc033c031
noncomputable def c86tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c03f3c00c003f300fcf00e0c0cb30320c03bf00e
noncomputable def c86t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258289) c86tl c86tr
noncomputable def c86S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 7 3 2 0x3f3f30fc300), c86t⟩
theorem c86tl_closed : every (GhostNGram.checkLocal c86M c86S 2) c86tl.values = true := by
  decide +kernel
theorem c86tr_closed : every (GhostNGram.checkLocal c86M c86S 2) c86tr.values = true := by
  decide +kernel
theorem c86t_closed : every (GhostNGram.checkLocal c86M c86S 2) c86t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258289) c86tl c86tr (by decide +kernel) c86tl_closed c86tr_closed
noncomputable def c86 : VerifiedNonhalting4 := ⟨c86M,
  GhostNGram.check_neverHalts c86M c86S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c86t_closed)⟩
noncomputable def c87M : Machine 4 := unpackMachine4 22155845387
noncomputable def c87t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3c00c003f0c00c300e0000f3003300c80031003c4c00c00000000c0c0303032
noncomputable def c87S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c87t⟩
theorem c87t_closed : every (GhostNGram.checkLocal c87M c87S 2) c87t.values = true := by
  decide +kernel
noncomputable def c87 : VerifiedNonhalting4 := ⟨c87M,
  GhostNGram.check_neverHalts c87M c87S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c87t_closed)⟩
noncomputable def c88M : Machine 4 := unpackMachine4 22165445387
noncomputable def c88t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcc0e000fc0300c40f1000000c3030c32
noncomputable def c88S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c88t⟩
theorem c88t_closed : every (GhostNGram.checkLocal c88M c88S 1) c88t.values = true := by
  decide +kernel
noncomputable def c88 : VerifiedNonhalting4 := ⟨c88M,
  GhostNGram.check_neverHalts c88M c88S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c88t_closed)⟩
noncomputable def c89M : Machine 4 := unpackMachine4 22171845387
noncomputable def c89t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c0300fc0030038c0e300c0f100c8c0c000000c00c4c32
noncomputable def c89S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c89t⟩
theorem c89t_closed : every (GhostNGram.checkLocal c89M c89S 1) c89t.values = true := by
  decide +kernel
noncomputable def c89 : VerifiedNonhalting4 := ⟨c89M,
  GhostNGram.check_neverHalts c89M c89S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c89t_closed)⟩
noncomputable def c90M : Machine 4 := unpackMachine4 22175045387
noncomputable def c90t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcc0ef00c0f10000c0c00c4c32
noncomputable def c90S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c90t⟩
theorem c90t_closed : every (GhostNGram.checkLocal c90M c90S 1) c90t.values = true := by
  decide +kernel
noncomputable def c90 : VerifiedNonhalting4 := ⟨c90M,
  GhostNGram.check_neverHalts c90M c90S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c90t_closed)⟩
noncomputable def c91M : Machine 4 := unpackMachine4 22191045387
noncomputable def c91t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcc3ef00c0f10000c0c00c4c32
noncomputable def c91S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c91t⟩
theorem c91t_closed : every (GhostNGram.checkLocal c91M c91S 1) c91t.values = true := by
  decide +kernel
noncomputable def c91 : VerifiedNonhalting4 := ⟨c91M,
  GhostNGram.check_neverHalts c91M c91S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c91t_closed)⟩
noncomputable def c92M : Machine 4 := unpackMachine4 22197445387
noncomputable def c92t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ffc0fcc3f00cc3e3cf830330c803103c4f0c0000c0c0330f32
noncomputable def c92S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c92t⟩
theorem c92t_closed : every (GhostNGram.checkLocal c92M c92S 1) c92t.values = true := by
  decide +kernel
noncomputable def c92 : VerifiedNonhalting4 := ⟨c92M,
  GhostNGram.check_neverHalts c92M c92S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c92t_closed)⟩
noncomputable def c93M : Machine 4 := unpackMachine4 22207045387
noncomputable def c93t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xff0fffc0333f8ffe00fc3f130c80310000c0c03c4c3e
noncomputable def c93S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c93t⟩
theorem c93t_closed : every (GhostNGram.checkLocal c93M c93S 1) c93t.values = true := by
  decide +kernel
noncomputable def c93 : VerifiedNonhalting4 := ⟨c93M,
  GhostNGram.check_neverHalts c93M c93S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c93t_closed)⟩
noncomputable def c94M : Machine 4 := unpackMachine4 23429445387
noncomputable def c94t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f30fc0ce000fc0300c4c32000000c30300f2
noncomputable def c94S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c94t⟩
theorem c94t_closed : every (GhostNGram.checkLocal c94M c94S 1) c94t.values = true := by
  decide +kernel
noncomputable def c94 : VerifiedNonhalting4 := ⟨c94M,
  GhostNGram.check_neverHalts c94M c94S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c94t_closed)⟩
noncomputable def c95M : Machine 4 := unpackMachine4 23435845387
noncomputable def c95t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfcc3f300c0ce000fc0303c803230c8c0c000000c00c400e
noncomputable def c95S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c95t⟩
theorem c95t_closed : every (GhostNGram.checkLocal c95M c95S 1) c95t.values = true := by
  decide +kernel
noncomputable def c95 : VerifiedNonhalting4 := ⟨c95M,
  GhostNGram.check_neverHalts c95M c95S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c95t_closed)⟩
noncomputable def c96M : Machine 4 := unpackMachine4 23439045387
noncomputable def c96t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3f033bc0300fcc320000c0c00c40f2
noncomputable def c96S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c96t⟩
theorem c96t_closed : every (GhostNGram.checkLocal c96M c96S 1) c96t.values = true := by
  decide +kernel
noncomputable def c96 : VerifiedNonhalting4 := ⟨c96M,
  GhostNGram.check_neverHalts c96M c96S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c96t_closed)⟩
noncomputable def c97M : Machine 4 := unpackMachine4 23445445387
noncomputable def c97t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf3f00fcc3ffc0c0cef00fcc33cc803130c8c0c00003003c300f2
noncomputable def c97S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c97t⟩
theorem c97t_closed : every (GhostNGram.checkLocal c97M c97S 1) c97t.values = true := by
  decide +kernel
noncomputable def c97 : VerifiedNonhalting4 := ⟨c97M,
  GhostNGram.check_neverHalts c97M c97S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c97t_closed)⟩
noncomputable def c98M : Machine 4 := unpackMachine4 23451845387
noncomputable def c98tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf230c83323cc8f0c0000c0c0c30031
noncomputable def c98tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cfc03f30fccc3000fc03fc0fcc3
noncomputable def c98t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 206) c98tl c98tr
noncomputable def c98S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c98t⟩
theorem c98tl_closed : every (GhostNGram.checkLocal c98M c98S 1) c98tl.values = true := by
  decide +kernel
theorem c98tr_closed : every (GhostNGram.checkLocal c98M c98S 1) c98tr.values = true := by
  decide +kernel
theorem c98t_closed : every (GhostNGram.checkLocal c98M c98S 1) c98t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 206) c98tl c98tr (by decide +kernel) c98tl_closed c98tr_closed
noncomputable def c98 : VerifiedNonhalting4 := ⟨c98M,
  GhostNGram.check_neverHalts c98M c98S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c98t_closed)⟩
noncomputable def c99M : Machine 4 := unpackMachine4 23455045387
noncomputable def c99t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf3f00fcc3ffc0fc030c0fcc303c8c323cc8f0c0000c0c00c40ce
noncomputable def c99S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c99t⟩
theorem c99t_closed : every (GhostNGram.checkLocal c99M c99S 1) c99t.values = true := by
  decide +kernel
noncomputable def c99 : VerifiedNonhalting4 := ⟨c99M,
  GhostNGram.check_neverHalts c99M c99S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c99t_closed)⟩
noncomputable def c100M : Machine 4 := unpackMachine4 23461445387
noncomputable def c100t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3f03fbc0300fcc320000c0c00c40f2
noncomputable def c100S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c100t⟩
theorem c100t_closed : every (GhostNGram.checkLocal c100M c100S 1) c100t.values = true := by
  decide +kernel
noncomputable def c100 : VerifiedNonhalting4 := ⟨c100M,
  GhostNGram.check_neverHalts c100M c100S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c100t_closed)⟩
noncomputable def c101M : Machine 4 := unpackMachine4 23467845387
noncomputable def c101t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0fc03f30ffcfe03f8cfef00cc3ef0c80f200c40003033c0c30cbc3e
noncomputable def c101S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c101t⟩
theorem c101t_closed : every (GhostNGram.checkLocal c101M c101S 1) c101t.values = true := by
  decide +kernel
noncomputable def c101 : VerifiedNonhalting4 := ⟨c101M,
  GhostNGram.check_neverHalts c101M c101S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c101t_closed)⟩
noncomputable def c102M : Machine 4 := unpackMachine4 23471045387
noncomputable def c102t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3f03fbc0300fcc320000c0c00c40f2
noncomputable def c102S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c102t⟩
theorem c102t_closed : every (GhostNGram.checkLocal c102M c102S 1) c102t.values = true := by
  decide +kernel
noncomputable def c102 : VerifiedNonhalting4 := ⟨c102M,
  GhostNGram.check_neverHalts c102M c102S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c102t_closed)⟩
noncomputable def c103M : Machine 4 := unpackMachine4 23477445387
noncomputable def c103tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xff203f80f230c8f3233c83cc00c4c0c00003c03c30331
noncomputable def c103tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cfffffcf3f30ffc3ffcffcc3ff0c3033ffbc03fc0c03f
noncomputable def c103t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c103tl c103tr
noncomputable def c103S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c103t⟩
theorem c103tl_closed : every (GhostNGram.checkLocal c103M c103S 1) c103tl.values = true := by
  decide +kernel
theorem c103tr_closed : every (GhostNGram.checkLocal c103M c103S 1) c103tr.values = true := by
  decide +kernel
theorem c103t_closed : every (GhostNGram.checkLocal c103M c103S 1) c103t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c103tl c103tr (by decide +kernel) c103tl_closed c103tr_closed
noncomputable def c103 : VerifiedNonhalting4 := ⟨c103M,
  GhostNGram.check_neverHalts c103M c103S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c103t_closed)⟩
noncomputable def c104M : Machine 4 := unpackMachine4 23483845387
noncomputable def c104t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcff3ffc03f0ffbc0330fc0f20fc80310000c0c30c80fe
noncomputable def c104S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c104t⟩
theorem c104t_closed : every (GhostNGram.checkLocal c104M c104S 1) c104t.values = true := by
  decide +kernel
noncomputable def c104 : VerifiedNonhalting4 := ⟨c104M,
  GhostNGram.check_neverHalts c104M c104S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c104t_closed)⟩
noncomputable def c105M : Machine 4 := unpackMachine4 23487045387
noncomputable def c105tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c8c323cc8f0c00003003030031
noncomputable def c105tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cfc03f30fc3c3f00ff03f30ffc3
noncomputable def c105t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c105tl c105tr
noncomputable def c105S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c105t⟩
theorem c105tl_closed : every (GhostNGram.checkLocal c105M c105S 1) c105tl.values = true := by
  decide +kernel
theorem c105tr_closed : every (GhostNGram.checkLocal c105M c105S 1) c105tr.values = true := by
  decide +kernel
theorem c105t_closed : every (GhostNGram.checkLocal c105M c105S 1) c105t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c105tl c105tr (by decide +kernel) c105tl_closed c105tr_closed
noncomputable def c105 : VerifiedNonhalting4 := ⟨c105M,
  GhostNGram.check_neverHalts c105M c105S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c105t_closed)⟩
noncomputable def c106M : Machine 4 := unpackMachine4 24706245387
noncomputable def c106t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf30c03ff00ff03030c03130c8c0c00003003c30f32
noncomputable def c106S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c106t⟩
theorem c106t_closed : every (GhostNGram.checkLocal c106M c106S 1) c106t.values = true := by
  decide +kernel
noncomputable def c106 : VerifiedNonhalting4 := ⟨c106M,
  GhostNGram.check_neverHalts c106M c106S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c106t_closed)⟩
noncomputable def c107M : Machine 4 := unpackMachine4 415109427
noncomputable def c107t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0330c800e000c0310003c0030f0c0d
noncomputable def c107S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c107t⟩
theorem c107t_closed : every (GhostNGram.checkLocal c107M c107S 1) c107t.values = true := by
  decide +kernel
noncomputable def c107 : VerifiedNonhalting4 := ⟨c107M,
  GhostNGram.check_neverHalts c107M c107S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c107t_closed)⟩
noncomputable def c108M : Machine 4 := unpackMachine4 447109427
noncomputable def c108tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc4c3c3cf3f000003c000c03cc0
noncomputable def c108tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf30ff03030c03e3c34c323ccbc03
noncomputable def c108t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c108tl c108tr
noncomputable def c108S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c108t⟩
theorem c108tl_closed : every (GhostNGram.checkLocal c108M c108S 1) c108tl.values = true := by
  decide +kernel
theorem c108tr_closed : every (GhostNGram.checkLocal c108M c108S 1) c108tr.values = true := by
  decide +kernel
theorem c108t_closed : every (GhostNGram.checkLocal c108M c108S 1) c108t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c108tl c108tr (by decide +kernel) c108tl_closed c108tr_closed
noncomputable def c108 : VerifiedNonhalting4 := ⟨c108M,
  GhostNGram.check_neverHalts c108M c108S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c108t_closed)⟩
noncomputable def c109M : Machine 4 := unpackMachine4 10626317427
noncomputable def c109t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf00c00f000c03230c8c030034c3c00c7c000000c0000f0c0d
noncomputable def c109S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c109t⟩
theorem c109t_closed : every (GhostNGram.checkLocal c109M c109S 1) c109t.values = true := by
  decide +kernel
noncomputable def c109 : VerifiedNonhalting4 := ⟨c109M,
  GhostNGram.check_neverHalts c109M c109S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c109t_closed)⟩
noncomputable def c110M : Machine 4 := unpackMachine4 386373427
noncomputable def c110t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf00cc3d30c80fc0003c0030f0031
noncomputable def c110S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c110t⟩
theorem c110t_closed : every (GhostNGram.checkLocal c110M c110S 1) c110t.values = true := by
  decide +kernel
noncomputable def c110 : VerifiedNonhalting4 := ⟨c110M,
  GhostNGram.check_neverHalts c110M c110S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c110t_closed)⟩
noncomputable def c111M : Machine 4 := unpackMachine4 389581427
noncomputable def c111tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfccff3c3cc3f0cfcf00303c00030003000c3c
noncomputable def c111tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f1cfc70f133c7cf130c7c31fff0031c0c40f1
noncomputable def c111tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4092) c111tll c111tlr
noncomputable def c111trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fdcff70fd33f7cfd30f7c3dffc403dc0f40fd
noncomputable def c111trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf00fcce3f3bfce303bc0efff4c32f0c8cce
noncomputable def c111tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c111trl c111trr
noncomputable def c111t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c111tl c111tr
noncomputable def c111S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c111t⟩
theorem c111tll_closed : every (GhostNGram.checkLocal c111M c111S 1) c111tll.values = true := by
  decide +kernel
theorem c111tlr_closed : every (GhostNGram.checkLocal c111M c111S 1) c111tlr.values = true := by
  decide +kernel
theorem c111tl_closed : every (GhostNGram.checkLocal c111M c111S 1) c111tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4092) c111tll c111tlr (by decide +kernel) c111tll_closed c111tlr_closed
theorem c111trl_closed : every (GhostNGram.checkLocal c111M c111S 1) c111trl.values = true := by
  decide +kernel
theorem c111trr_closed : every (GhostNGram.checkLocal c111M c111S 1) c111trr.values = true := by
  decide +kernel
theorem c111tr_closed : every (GhostNGram.checkLocal c111M c111S 1) c111tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c111trl c111trr (by decide +kernel) c111trl_closed c111trr_closed
theorem c111t_closed : every (GhostNGram.checkLocal c111M c111S 1) c111t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c111tl c111tr (by decide +kernel) c111tl_closed c111tr_closed
noncomputable def c111 : VerifiedNonhalting4 := ⟨c111M,
  GhostNGram.check_neverHalts c111M c111S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c111t_closed)⟩
noncomputable def c112M : Machine 4 := unpackMachine4 392781427
noncomputable def c112tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c3dc0f4c3d3fc43f1cfc7ff133c4031c0c4c3c0003c00f0f3cf1
noncomputable def c112tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xff3bc03f33bc0e3338fcefff73fd3ff7cfdc3f4cfd0ff4c32
noncomputable def c112t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c112tl c112tr
noncomputable def c112S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c112t⟩
theorem c112tl_closed : every (GhostNGram.checkLocal c112M c112S 1) c112tl.values = true := by
  decide +kernel
theorem c112tr_closed : every (GhostNGram.checkLocal c112M c112S 1) c112tr.values = true := by
  decide +kernel
theorem c112t_closed : every (GhostNGram.checkLocal c112M c112S 1) c112t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c112tl c112tr (by decide +kernel) c112tl_closed c112tr_closed
noncomputable def c112 : VerifiedNonhalting4 := ⟨c112M,
  GhostNGram.check_neverHalts c112M c112S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c112t_closed)⟩
noncomputable def c113M : Machine 4 := unpackMachine4 395981427
noncomputable def c113tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf1c3c7c3c00c703100f303c0000c00f000c3c
noncomputable def c113tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfdc3f703d30f7c3d3fc7ff1f3c43f1cfc403d
noncomputable def c113tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3313) c113tll c113tlr
noncomputable def c113trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x300e303b03230c800e3ff7ffdf3f43fdcff4032
noncomputable def c113trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf00cfceff38c03f3383ce033b0ce333b3ce
noncomputable def c113tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15374) c113trl c113trr
noncomputable def c113t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c113tl c113tr
noncomputable def c113S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c113t⟩
theorem c113tll_closed : every (GhostNGram.checkLocal c113M c113S 1) c113tll.values = true := by
  decide +kernel
theorem c113tlr_closed : every (GhostNGram.checkLocal c113M c113S 1) c113tlr.values = true := by
  decide +kernel
theorem c113tl_closed : every (GhostNGram.checkLocal c113M c113S 1) c113tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3313) c113tll c113tlr (by decide +kernel) c113tll_closed c113tlr_closed
theorem c113trl_closed : every (GhostNGram.checkLocal c113M c113S 1) c113trl.values = true := by
  decide +kernel
theorem c113trr_closed : every (GhostNGram.checkLocal c113M c113S 1) c113trr.values = true := by
  decide +kernel
theorem c113tr_closed : every (GhostNGram.checkLocal c113M c113S 1) c113tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15374) c113trl c113trr (by decide +kernel) c113trl_closed c113trr_closed
theorem c113t_closed : every (GhostNGram.checkLocal c113M c113S 1) c113t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c113tl c113tr (by decide +kernel) c113tl_closed c113tr_closed
noncomputable def c113 : VerifiedNonhalting4 := ⟨c113M,
  GhostNGram.check_neverHalts c113M c113S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c113t_closed)⟩
noncomputable def c114M : Machine 4 := unpackMachine4 424781427
noncomputable def c114tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f4c3df0f40310003c0030f03f1
noncomputable def c114tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf00ccfe3ffbffdf3f43fd3ff4c32
noncomputable def c114t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c114tl c114tr
noncomputable def c114S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c114t⟩
theorem c114tl_closed : every (GhostNGram.checkLocal c114M c114S 1) c114tl.values = true := by
  decide +kernel
theorem c114tr_closed : every (GhostNGram.checkLocal c114M c114S 1) c114tr.values = true := by
  decide +kernel
theorem c114t_closed : every (GhostNGram.checkLocal c114M c114S 1) c114t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c114tl c114tr (by decide +kernel) c114tl_closed c114tr_closed
noncomputable def c114 : VerifiedNonhalting4 := ⟨c114M,
  GhostNGram.check_neverHalts c114M c114S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c114t_closed)⟩
noncomputable def c115M : Machine 4 := unpackMachine4 427981427
noncomputable def c115tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfdf3f4c3df0f40fdf0f00310003c0030f03f1
noncomputable def c115tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf00fcfe3ffbffef0cbc3e3ff7ffd30c8cfe
noncomputable def c115t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c115tl c115tr
noncomputable def c115S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c115t⟩
theorem c115tl_closed : every (GhostNGram.checkLocal c115M c115S 1) c115tl.values = true := by
  decide +kernel
theorem c115tr_closed : every (GhostNGram.checkLocal c115M c115S 1) c115tr.values = true := by
  decide +kernel
theorem c115t_closed : every (GhostNGram.checkLocal c115M c115S 1) c115t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c115tl c115tr (by decide +kernel) c115tl_closed c115tr_closed
noncomputable def c115 : VerifiedNonhalting4 := ⟨c115M,
  GhostNGram.check_neverHalts c115M c115S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c115t_closed)⟩
noncomputable def c116M : Machine 4 := unpackMachine4 405589427
noncomputable def c116t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf30fc03fc0cf323cf4c32033803130f0f3cfc00000f000300f300c3d
noncomputable def c116S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c116t⟩
theorem c116t_closed : every (GhostNGram.checkLocal c116M c116S 1) c116t.values = true := by
  decide +kernel
noncomputable def c116 : VerifiedNonhalting4 := ⟨c116M,
  GhostNGram.check_neverHalts c116M c116S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c116t_closed)⟩
noncomputable def c117M : Machine 4 := unpackMachine4 415189427
noncomputable def c117t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf30c303fc0c0ce30c8f32f00cc3d3cf0031f300000f003f0030f0f3d
noncomputable def c117S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c117t⟩
theorem c117t_closed : every (GhostNGram.checkLocal c117M c117S 1) c117t.values = true := by
  decide +kernel
noncomputable def c117 : VerifiedNonhalting4 := ⟨c117M,
  GhostNGram.check_neverHalts c117M c117S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c117t_closed)⟩
noncomputable def c118M : Machine 4 := unpackMachine4 421589427
noncomputable def c118t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf00cc3203f80310003c0030f0c3d
noncomputable def c118S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c118t⟩
theorem c118t_closed : every (GhostNGram.checkLocal c118M c118S 1) c118t.values = true := by
  decide +kernel
noncomputable def c118 : VerifiedNonhalting4 := ⟨c118M,
  GhostNGram.check_neverHalts c118M c118S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c118t_closed)⟩
noncomputable def c119M : Machine 4 := unpackMachine4 424789427
noncomputable def c119t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf00cc3203f80310003c0030f0c3d
noncomputable def c119S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c119t⟩
theorem c119t_closed : every (GhostNGram.checkLocal c119M c119S 1) c119t.values = true := by
  decide +kernel
noncomputable def c119 : VerifiedNonhalting4 := ⟨c119M,
  GhostNGram.check_neverHalts c119M c119S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c119t_closed)⟩
noncomputable def c120M : Machine 4 := unpackMachine4 427989427
noncomputable def c120t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c0333fbcfef0fbc3230f80fef0f403130f4c3c0003c00f0f0c32
noncomputable def c120S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c120t⟩
theorem c120t_closed : every (GhostNGram.checkLocal c120M c120S 1) c120t.values = true := by
  decide +kernel
noncomputable def c120 : VerifiedNonhalting4 := ⟨c120M,
  GhostNGram.check_neverHalts c120M c120S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c120t_closed)⟩
noncomputable def c121M : Machine 4 := unpackMachine4 447189427
noncomputable def c121tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x31ff00c3c3cf3f000003c000c03cc0
noncomputable def c121tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fc3fc0fcc30f0c0fe3cf4c323ccbc03
noncomputable def c121t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c121tl c121tr
noncomputable def c121S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c121t⟩
theorem c121tl_closed : every (GhostNGram.checkLocal c121M c121S 1) c121tl.values = true := by
  decide +kernel
theorem c121tr_closed : every (GhostNGram.checkLocal c121M c121S 1) c121tr.values = true := by
  decide +kernel
theorem c121t_closed : every (GhostNGram.checkLocal c121M c121S 1) c121t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c121tl c121tr (by decide +kernel) c121tl_closed c121tr_closed
noncomputable def c121 : VerifiedNonhalting4 := ⟨c121M,
  GhostNGram.check_neverHalts c121M c121S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c121t_closed)⟩
noncomputable def c122M : Machine 4 := unpackMachine4 2946397427
noncomputable def c122tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3d30f0f3c00c7f000003c000c03cc0
noncomputable def c122tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcffc0c0c3f30cf320cf4f3d30cbc03
noncomputable def c122t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c122tl c122tr
noncomputable def c122S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c122t⟩
theorem c122tl_closed : every (GhostNGram.checkLocal c122M c122S 1) c122tl.values = true := by
  decide +kernel
theorem c122tr_closed : every (GhostNGram.checkLocal c122M c122S 1) c122tr.values = true := by
  decide +kernel
theorem c122t_closed : every (GhostNGram.checkLocal c122M c122S 1) c122t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c122tl c122tr (by decide +kernel) c122tl_closed c122tr_closed
noncomputable def c122 : VerifiedNonhalting4 := ⟨c122M,
  GhostNGram.check_neverHalts c122M c122S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c122t_closed)⟩
noncomputable def c123M : Machine 4 := unpackMachine4 10626397427
noncomputable def c123tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3130f4c3c0cf0f3cfc00cc00003c000c03cc0
noncomputable def c123tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c0c3330fcc33ccbc033cf4c320ccbf03
noncomputable def c123t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c123tl c123tr
noncomputable def c123S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c123t⟩
theorem c123tl_closed : every (GhostNGram.checkLocal c123M c123S 1) c123tl.values = true := by
  decide +kernel
theorem c123tr_closed : every (GhostNGram.checkLocal c123M c123S 1) c123tr.values = true := by
  decide +kernel
theorem c123t_closed : every (GhostNGram.checkLocal c123M c123S 1) c123t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c123tl c123tr (by decide +kernel) c123tl_closed c123tr_closed
noncomputable def c123 : VerifiedNonhalting4 := ⟨c123M,
  GhostNGram.check_neverHalts c123M c123S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c123t_closed)⟩
noncomputable def c124M : Machine 4 := unpackMachine4 15746397427
noncomputable def c124t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcc32f00c0310003c0030f0c3d
noncomputable def c124S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c124t⟩
theorem c124t_closed : every (GhostNGram.checkLocal c124M c124S 1) c124t.values = true := by
  decide +kernel
noncomputable def c124 : VerifiedNonhalting4 := ⟨c124M,
  GhostNGram.check_neverHalts c124M c124S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c124t_closed)⟩
noncomputable def c125M : Machine 4 := unpackMachine4 2946253527
noncomputable def c125tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0f3fc000f0c3c0f033c000000c0c300fc0
noncomputable def c125tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30313ff3ffc00c43fcc3f0cfcf3f33fc
noncomputable def c125tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 252) c125tll c125tlr
noncomputable def c125trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30cdcc34f0dfc3700dccc4f31fcc430d
noncomputable def c125trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcff00fc0ff33cff230c8cf2f3cbff2
noncomputable def c125tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13261) c125trl c125trr
noncomputable def c125t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c125tl c125tr
noncomputable def c125S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c125t⟩
theorem c125tll_closed : every (GhostNGram.checkLocal c125M c125S 1) c125tll.values = true := by
  decide +kernel
theorem c125tlr_closed : every (GhostNGram.checkLocal c125M c125S 1) c125tlr.values = true := by
  decide +kernel
theorem c125tl_closed : every (GhostNGram.checkLocal c125M c125S 1) c125tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 252) c125tll c125tlr (by decide +kernel) c125tll_closed c125tlr_closed
theorem c125trl_closed : every (GhostNGram.checkLocal c125M c125S 1) c125trl.values = true := by
  decide +kernel
theorem c125trr_closed : every (GhostNGram.checkLocal c125M c125S 1) c125trr.values = true := by
  decide +kernel
theorem c125tr_closed : every (GhostNGram.checkLocal c125M c125S 1) c125tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13261) c125trl c125trr (by decide +kernel) c125trl_closed c125trr_closed
theorem c125t_closed : every (GhostNGram.checkLocal c125M c125S 1) c125t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c125tl c125tr (by decide +kernel) c125tl_closed c125tr_closed
noncomputable def c125 : VerifiedNonhalting4 := ⟨c125M,
  GhostNGram.check_neverHalts c125M c125S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c125t_closed)⟩
noncomputable def c126M : Machine 4 := unpackMachine4 2946261527
noncomputable def c126tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x5b980002e84055d632cb95b980456370000000228100015888a040028008aac2adc8ac64c000001158940000000040000022b1100732e0022a732b722b1930
noncomputable def c126tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x5581157475e560455d1f2bca2b15ca65ce000100c0558000403000a0001628002a2b158a2adc00219572b70008655732e0000e08abca2b15ca
noncomputable def c126t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1620769451193) c126tl c126tr
noncomputable def c126S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x22a8ac40040000), (unpackWindows 10 3 5 0x32bc9579732f95b8ab72dcc5e5602ac0028000), c126t⟩
theorem c126tl_closed : every (GhostNGram.checkLocal c126M c126S 2) c126tl.values = true := by
  decide +kernel
theorem c126tr_closed : every (GhostNGram.checkLocal c126M c126S 2) c126tr.values = true := by
  decide +kernel
theorem c126t_closed : every (GhostNGram.checkLocal c126M c126S 2) c126t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1620769451193) c126tl c126tr (by decide +kernel) c126tl_closed c126tr_closed
noncomputable def c126 : VerifiedNonhalting4 := ⟨c126M,
  GhostNGram.check_neverHalts c126M c126S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c126t_closed)⟩
noncomputable def c127M : Machine 4 := unpackMachine4 2946269527
noncomputable def c127tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c3c000f0303c030f00c0c00000000c0c0303c0c0
noncomputable def c127tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3f0303ccc0f0003cccf00f3c0fcf03003c
noncomputable def c127tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13248) c127tlll c127tllr
noncomputable def c127tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30cc40331c0cc70031303f3c0fc000c7c031
noncomputable def c127tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf3cc70f3133cc7f3310ccc733313ccc40f31
noncomputable def c127tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246577) c127tlrl c127tlrr
noncomputable def c127tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196860) c127tll c127tlr
noncomputable def c127trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3cf0d03c370f0d33c34c00dcfcc4ff31ffcc7c00d
noncomputable def c127trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcc3cb30320c3cb0032cfc34ff0dffc343032
noncomputable def c127trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16141) c127trll c127trlr
noncomputable def c127trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3cfc833f2ccfc8c3f2fc3c803f2c0fcbc3f2
noncomputable def c127trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc33f30cf3c33ff00f0c00cf0033c03c30cf
noncomputable def c127trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259058) c127trrl c127trrr
noncomputable def c127tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61682) c127trl c127trr
noncomputable def c127t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16177) c127tl c127tr
noncomputable def c127S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c127t⟩
theorem c127tlll_closed : every (GhostNGram.checkLocal c127M c127S 2) c127tlll.values = true := by
  decide +kernel
theorem c127tllr_closed : every (GhostNGram.checkLocal c127M c127S 2) c127tllr.values = true := by
  decide +kernel
theorem c127tll_closed : every (GhostNGram.checkLocal c127M c127S 2) c127tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13248) c127tlll c127tllr (by decide +kernel) c127tlll_closed c127tllr_closed
theorem c127tlrl_closed : every (GhostNGram.checkLocal c127M c127S 2) c127tlrl.values = true := by
  decide +kernel
theorem c127tlrr_closed : every (GhostNGram.checkLocal c127M c127S 2) c127tlrr.values = true := by
  decide +kernel
theorem c127tlr_closed : every (GhostNGram.checkLocal c127M c127S 2) c127tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246577) c127tlrl c127tlrr (by decide +kernel) c127tlrl_closed c127tlrr_closed
theorem c127tl_closed : every (GhostNGram.checkLocal c127M c127S 2) c127tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196860) c127tll c127tlr (by decide +kernel) c127tll_closed c127tlr_closed
theorem c127trll_closed : every (GhostNGram.checkLocal c127M c127S 2) c127trll.values = true := by
  decide +kernel
theorem c127trlr_closed : every (GhostNGram.checkLocal c127M c127S 2) c127trlr.values = true := by
  decide +kernel
theorem c127trl_closed : every (GhostNGram.checkLocal c127M c127S 2) c127trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16141) c127trll c127trlr (by decide +kernel) c127trll_closed c127trlr_closed
theorem c127trrl_closed : every (GhostNGram.checkLocal c127M c127S 2) c127trrl.values = true := by
  decide +kernel
theorem c127trrr_closed : every (GhostNGram.checkLocal c127M c127S 2) c127trrr.values = true := by
  decide +kernel
theorem c127trr_closed : every (GhostNGram.checkLocal c127M c127S 2) c127trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259058) c127trrl c127trrr (by decide +kernel) c127trrl_closed c127trrr_closed
theorem c127tr_closed : every (GhostNGram.checkLocal c127M c127S 2) c127tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61682) c127trl c127trr (by decide +kernel) c127trl_closed c127trr_closed
theorem c127t_closed : every (GhostNGram.checkLocal c127M c127S 2) c127t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16177) c127tl c127tr (by decide +kernel) c127tl_closed c127tr_closed
noncomputable def c127 : VerifiedNonhalting4 := ⟨c127M,
  GhostNGram.check_neverHalts c127M c127S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c127t_closed)⟩
noncomputable def c128M : Machine 4 := unpackMachine4 2946277527
noncomputable def c128tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xb49be690a9bd26f9a42a6ef9be692e9bbe6f9a462aef9be6900004df3794000a001a6900003e6f100000000004000001a6f1000000034de50002be6f9a4
noncomputable def c128tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x2a5800520a2e9600148282a5949be0a2e96526f828629949be0a0a963e6f828ba58f9be0a2e9b80149a462af49be690a9b80149a462ae00526918a63e6f828
noncomputable def c128tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3202924083620) c128tlll c128tllr
noncomputable def c128tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x8a040004de228155d20a4df712c502937dc53140a4df714c54df37dc01520a4df71574cdf37dc015337cdf71374cdf37dc4b1537cdf7137482937dc
noncomputable def c128tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xa96000654dba5800195355748290bb14b140a42ec54c50290bb1531537c2ec40548290bb14dd337c2ec5574cdf0bb14b1537c2ec53748290bb1
noncomputable def c128tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22764522417) c128tlrl c128tlrr
noncomputable def c128tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1693827811368) c128tll c128tlr
noncomputable def c128trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xba5800515358a6001454dba5949bd5358a6526f54d2a580051536e963e6f54d6298f9bd5358a61a6f54d2a5869bd536e961a6f54d2a58f9bd534a96526f54d
noncomputable def c128trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xba6f49bd3098abd26f4c2ba6ef9bd3098abbe6f4c22a6f49bd30ae9b9a6f4c262ae69bd308002d26f48a000a69bd228002be6f48a2a6e69bd308a9bbe6f4c2
noncomputable def c128trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 671089802) c128trll c128trlr
noncomputable def c128trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x15337cd8fd374cdf363f55d2034d8fd2c500d363f5314034d8fd4c50000a1b0152034d8fc0548000303ba6e00513098ab80144c24b14000286d37480d363f
noncomputable def c128trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x12c50000a535314000294d4c5029363f4dd2000294d5748000a534dd20a4d8fd574829363f4b1537cd8fd4c54df363f01520a4d8fd2c5029363f
noncomputable def c128trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1474463479359) c128trrl c128trrr
noncomputable def c128tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 728936563906) c128trl c128trr
noncomputable def c128t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1693827753293) c128tl c128tr
noncomputable def c128S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x14052737cc069d26f7cde69bc0030000), (unpackWindows 13 3 5 0x3157ba6e54dd8a65d2c2a58a6292c52ae94dd202a40028000), c128t⟩
theorem c128tlll_closed : every (GhostNGram.checkLocal c128M c128S 2) c128tlll.values = true := by
  decide +kernel
theorem c128tllr_closed : every (GhostNGram.checkLocal c128M c128S 2) c128tllr.values = true := by
  decide +kernel
theorem c128tll_closed : every (GhostNGram.checkLocal c128M c128S 2) c128tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3202924083620) c128tlll c128tllr (by decide +kernel) c128tlll_closed c128tllr_closed
theorem c128tlrl_closed : every (GhostNGram.checkLocal c128M c128S 2) c128tlrl.values = true := by
  decide +kernel
theorem c128tlrr_closed : every (GhostNGram.checkLocal c128M c128S 2) c128tlrr.values = true := by
  decide +kernel
theorem c128tlr_closed : every (GhostNGram.checkLocal c128M c128S 2) c128tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22764522417) c128tlrl c128tlrr (by decide +kernel) c128tlrl_closed c128tlrr_closed
theorem c128tl_closed : every (GhostNGram.checkLocal c128M c128S 2) c128tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1693827811368) c128tll c128tlr (by decide +kernel) c128tll_closed c128tlr_closed
theorem c128trll_closed : every (GhostNGram.checkLocal c128M c128S 2) c128trll.values = true := by
  decide +kernel
theorem c128trlr_closed : every (GhostNGram.checkLocal c128M c128S 2) c128trlr.values = true := by
  decide +kernel
theorem c128trl_closed : every (GhostNGram.checkLocal c128M c128S 2) c128trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 671089802) c128trll c128trlr (by decide +kernel) c128trll_closed c128trlr_closed
theorem c128trrl_closed : every (GhostNGram.checkLocal c128M c128S 2) c128trrl.values = true := by
  decide +kernel
theorem c128trrr_closed : every (GhostNGram.checkLocal c128M c128S 2) c128trrr.values = true := by
  decide +kernel
theorem c128trr_closed : every (GhostNGram.checkLocal c128M c128S 2) c128trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1474463479359) c128trrl c128trrr (by decide +kernel) c128trrl_closed c128trrr_closed
theorem c128tr_closed : every (GhostNGram.checkLocal c128M c128S 2) c128tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 728936563906) c128trl c128trr (by decide +kernel) c128trl_closed c128trr_closed
theorem c128t_closed : every (GhostNGram.checkLocal c128M c128S 2) c128t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1693827753293) c128tl c128tr (by decide +kernel) c128tl_closed c128tr_closed
noncomputable def c128 : VerifiedNonhalting4 := ⟨c128M,
  GhostNGram.check_neverHalts c128M c128S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c128t_closed)⟩
noncomputable def c129M : Machine 4 := unpackMachine4 2946293527
noncomputable def c129tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x4b23294aa900028006aa44b22034aa912c89a52aa400000355e500002b16794000000004000001aaf10000018b3c4000003f16794
noncomputable def c129tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x1914e2cfc3001532abf0c1914caafc3001538b3f0c0054ca4ac306452032b0c00549a4ac306452692b0c1914ca4ac30
noncomputable def c129tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22683626544) c129tlll c129tllr
noncomputable def c129tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x55e22812a58fc59f122963f167c400000008a04a962b167c48a586955f10a964a557c48a592955f122962b167c4
noncomputable def c129tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xa9600065554b2357e2c94002d9f8b254b2367e2c952c8c958b25000a6562c952c89958b25000b2562c94002d5f8b25
noncomputable def c129tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 94249601) c129tlrl c129tlrr
noncomputable def c129tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 727487698884) c129tll c129tlr
noncomputable def c129trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xa9649588d98a592949554a9619588d98a5865623662961a525552a58034955629600d25552a586949554a964a52555
noncomputable def c129trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x12c880ca4e2000a6abd228002caaf48a000b8b3d22a29659f88d92a5957e236629655f88d92a5967e2364002800048a
noncomputable def c129trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2376804436185) c129trll c129trlr
noncomputable def c129trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x1914ca5292b6452001a4ad91480d292b6452694a4ad2c8e2cf4e24b2329293892c89aaf4e24b232abd3880548000303
noncomputable def c129trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x1914bf1663f0152ac598fd914ab1663f0152fc598fc054ca5563f645203558fc0549a5563f645269558fd914ca5563f
noncomputable def c129trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22683670079) c129trrl c129trrr
noncomputable def c129tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1290799457506) c129trl c129trr
noncomputable def c129t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2376727553365) c129tl c129tr
noncomputable def c129S : GhostNGram.Certificate 4 := ⟨(unpackWindows 20 3 5 0xb3f157e24ac19587e2cac5a52a9a5501ab2948d2900d2c59f2abcd57ca4a349403280030000), (unpackWindows 7 3 5 0x9646296152c645202a40028000), c129t⟩
theorem c129tlll_closed : every (GhostNGram.checkLocal c129M c129S 2) c129tlll.values = true := by
  decide +kernel
theorem c129tllr_closed : every (GhostNGram.checkLocal c129M c129S 2) c129tllr.values = true := by
  decide +kernel
theorem c129tll_closed : every (GhostNGram.checkLocal c129M c129S 2) c129tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22683626544) c129tlll c129tllr (by decide +kernel) c129tlll_closed c129tllr_closed
theorem c129tlrl_closed : every (GhostNGram.checkLocal c129M c129S 2) c129tlrl.values = true := by
  decide +kernel
theorem c129tlrr_closed : every (GhostNGram.checkLocal c129M c129S 2) c129tlrr.values = true := by
  decide +kernel
theorem c129tlr_closed : every (GhostNGram.checkLocal c129M c129S 2) c129tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 94249601) c129tlrl c129tlrr (by decide +kernel) c129tlrl_closed c129tlrr_closed
theorem c129tl_closed : every (GhostNGram.checkLocal c129M c129S 2) c129tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 727487698884) c129tll c129tlr (by decide +kernel) c129tll_closed c129tlr_closed
theorem c129trll_closed : every (GhostNGram.checkLocal c129M c129S 2) c129trll.values = true := by
  decide +kernel
theorem c129trlr_closed : every (GhostNGram.checkLocal c129M c129S 2) c129trlr.values = true := by
  decide +kernel
theorem c129trl_closed : every (GhostNGram.checkLocal c129M c129S 2) c129trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2376804436185) c129trll c129trlr (by decide +kernel) c129trll_closed c129trlr_closed
theorem c129trrl_closed : every (GhostNGram.checkLocal c129M c129S 2) c129trrl.values = true := by
  decide +kernel
theorem c129trrr_closed : every (GhostNGram.checkLocal c129M c129S 2) c129trrr.values = true := by
  decide +kernel
theorem c129trr_closed : every (GhostNGram.checkLocal c129M c129S 2) c129trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22683670079) c129trrl c129trrr (by decide +kernel) c129trrl_closed c129trrr_closed
theorem c129tr_closed : every (GhostNGram.checkLocal c129M c129S 2) c129tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1290799457506) c129trl c129trr (by decide +kernel) c129trl_closed c129trr_closed
theorem c129t_closed : every (GhostNGram.checkLocal c129M c129S 2) c129t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2376727553365) c129tl c129tr (by decide +kernel) c129tl_closed c129tr_closed
noncomputable def c129 : VerifiedNonhalting4 := ⟨c129M,
  GhostNGram.check_neverHalts c129M c129S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c129t_closed)⟩
noncomputable def c130M : Machine 4 := unpackMachine4 2946301527
noncomputable def c130tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xb49be69000280069a4000af9be69000000d3794000000004000001a6f1000000f9bc4000004df3794
noncomputable def c130tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x8de337cdf70054cdf37dc4de337cdf70a9b80149c4bc6ef9be710a9bd26f9c4bc6f49be712f1b80149c4
noncomputable def c130tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 729001949636) c130tlll c130tllr
noncomputable def c130tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x2a5869bd534a96000654dbc580019535378828abb18de337aaec4054828abb18de20a2aec4054cdeabb14de2032aec637880cabb100013788a0537882937dc8de20a4df7000000022810152032aec5378cdeabb1
noncomputable def c130tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22685497308) c130tll c130tlr
noncomputable def c130trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xa69bd22af16001454d000a000122af16526f54d2a58f9bd536f163e6f54d2a5949bd534a96001454d
noncomputable def c130trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x2a6f49be2a8a9bbe6f8aabc6ef9be2a8a9b9a6f8aa000b49bd228a9b80068aabc6e001a2aaf1b9a6f8aa
noncomputable def c130trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 736556170) c130trll c130trlr
noncomputable def c130trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x8de2000294e378829363f4de2000294c054829363f4de337cd8fe378cdf363f4de20a4d8fe37880d363f0152034d8fd37880d363f4de2000286ca9b80148aabc6e00522a805480003038de2000286c054cdf363f
noncomputable def c130tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3237283821738) c130trl c130trr
noncomputable def c130t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3235748705613) c130tl c130tr
noncomputable def c130S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x14052737cc069d26f7cde69bc0030000), (unpackWindows 7 3 5 0x178dca9bc6f14de202a40028000), c130t⟩
theorem c130tlll_closed : every (GhostNGram.checkLocal c130M c130S 2) c130tlll.values = true := by
  decide +kernel
theorem c130tllr_closed : every (GhostNGram.checkLocal c130M c130S 2) c130tllr.values = true := by
  decide +kernel
theorem c130tll_closed : every (GhostNGram.checkLocal c130M c130S 2) c130tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 729001949636) c130tlll c130tllr (by decide +kernel) c130tlll_closed c130tllr_closed
theorem c130tlr_closed : every (GhostNGram.checkLocal c130M c130S 2) c130tlr.values = true := by
  decide +kernel
theorem c130tl_closed : every (GhostNGram.checkLocal c130M c130S 2) c130tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22685497308) c130tll c130tlr (by decide +kernel) c130tll_closed c130tlr_closed
theorem c130trll_closed : every (GhostNGram.checkLocal c130M c130S 2) c130trll.values = true := by
  decide +kernel
theorem c130trlr_closed : every (GhostNGram.checkLocal c130M c130S 2) c130trlr.values = true := by
  decide +kernel
theorem c130trl_closed : every (GhostNGram.checkLocal c130M c130S 2) c130trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 736556170) c130trll c130trlr (by decide +kernel) c130trll_closed c130trlr_closed
theorem c130trr_closed : every (GhostNGram.checkLocal c130M c130S 2) c130trr.values = true := by
  decide +kernel
theorem c130tr_closed : every (GhostNGram.checkLocal c130M c130S 2) c130tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3237283821738) c130trl c130trr (by decide +kernel) c130trl_closed c130trr_closed
theorem c130t_closed : every (GhostNGram.checkLocal c130M c130S 2) c130t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3235748705613) c130tl c130tr (by decide +kernel) c130tl_closed c130tr_closed
noncomputable def c130 : VerifiedNonhalting4 := ⟨c130M,
  GhostNGram.check_neverHalts c130M c130S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c130t_closed)⟩
noncomputable def c131M : Machine 4 := unpackMachine4 2946309527
noncomputable def c131tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xfc0c3f0fc3c3ccf0ff3c0c0f0f03c0000003c003f003c3c
noncomputable def c131tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3c3cdf3f37cf0df0337cccdf0037cc0d00ff0003103cc7c30d
noncomputable def c131tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15612) c131tll c131tlr
noncomputable def c131trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xfc03ff00c3ff23c00ff0033ccc8ff323c0c83c323f0c833f2
noncomputable def c131trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf3cf3ff3fffc33c33cfccffc30ffcc3fcc0cff03ffc0ff3c3
noncomputable def c131tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62211) c131trl c131trr
noncomputable def c131t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12338) c131tl c131tr
noncomputable def c131S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c131t⟩
theorem c131tll_closed : every (GhostNGram.checkLocal c131M c131S 2) c131tll.values = true := by
  decide +kernel
theorem c131tlr_closed : every (GhostNGram.checkLocal c131M c131S 2) c131tlr.values = true := by
  decide +kernel
theorem c131tl_closed : every (GhostNGram.checkLocal c131M c131S 2) c131tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15612) c131tll c131tlr (by decide +kernel) c131tll_closed c131tlr_closed
theorem c131trl_closed : every (GhostNGram.checkLocal c131M c131S 2) c131trl.values = true := by
  decide +kernel
theorem c131trr_closed : every (GhostNGram.checkLocal c131M c131S 2) c131trr.values = true := by
  decide +kernel
theorem c131tr_closed : every (GhostNGram.checkLocal c131M c131S 2) c131tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62211) c131trl c131trr (by decide +kernel) c131trl_closed c131trr_closed
theorem c131t_closed : every (GhostNGram.checkLocal c131M c131S 2) c131t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12338) c131tl c131tr (by decide +kernel) c131tl_closed c131tr_closed
noncomputable def c131 : VerifiedNonhalting4 := ⟨c131M,
  GhostNGram.check_neverHalts c131M c131S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c131t_closed)⟩
noncomputable def c132M : Machine 4 := unpackMachine4 2946317527
noncomputable def c132t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf0033c33fc00d0c0c833f2003f000310000003c00c0f00f31
noncomputable def c132S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0xf0c0), c132t⟩
theorem c132t_closed : every (GhostNGram.checkLocal c132M c132S 2) c132t.values = true := by
  decide +kernel
noncomputable def c132 : VerifiedNonhalting4 := ⟨c132M,
  GhostNGram.check_neverHalts c132M c132S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c132t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part061
