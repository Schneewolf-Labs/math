import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part158
noncomputable def c0M : Machine 4 := unpackMachine4 704692877
noncomputable def c0tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xc33c700f1033c43c0cc3030cc0c003c4300c00033000cc0cc000300c0c0033030cc00c0c
noncomputable def c0tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xc03cf0033003ccc30200c0b0302000cc00020033700cdccc343cf10c034330d3cc34c002
noncomputable def c0t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52465) c0tl c0tr
noncomputable def c0S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xccc00), c0t⟩
theorem c0tl_closed : every (GhostNGram.checkLocal c0M c0S 2) c0tl.values = true := by
  decide +kernel
theorem c0tr_closed : every (GhostNGram.checkLocal c0M c0S 2) c0tr.values = true := by
  decide +kernel
theorem c0t_closed : every (GhostNGram.checkLocal c0M c0S 2) c0t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52465) c0tl c0tr (by decide +kernel) c0tl_closed c0tr_closed
noncomputable def c0 : VerifiedNonhalting4 := ⟨c0M,
  GhostNGram.check_neverHalts c0M c0S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c0t_closed)⟩
noncomputable def c1M : Machine 4 := unpackMachine4 2304692877
noncomputable def c1t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc00f333400203080f10fc400c00c00f00c30c0d
noncomputable def c1S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1t⟩
theorem c1t_closed : every (GhostNGram.checkLocal c1M c1S 1) c1t.values = true := by
  decide +kernel
noncomputable def c1 : VerifiedNonhalting4 := ⟨c1M,
  GhostNGram.check_neverHalts c1M c1S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1t_closed)⟩
noncomputable def c2M : Machine 4 := unpackMachine4 4864692877
noncomputable def c2t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc00f333400203080f10fc400c00c00f00c30c0d
noncomputable def c2S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2t⟩
theorem c2t_closed : every (GhostNGram.checkLocal c2M c2S 1) c2t.values = true := by
  decide +kernel
noncomputable def c2 : VerifiedNonhalting4 := ⟨c2M,
  GhostNGram.check_neverHalts c2M c2S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2t_closed)⟩
noncomputable def c3M : Machine 4 := unpackMachine4 15104692877
noncomputable def c3tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x303c000f0c03c30330000c0303000cc0c330
noncomputable def c3tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x330300c0cc3033000cc0fc0c3f000030300c
noncomputable def c3tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1008) c3tlll c3tllr
noncomputable def c3tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc330f0c33c30330c00c33030c30c300f0c
noncomputable def c3tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30fc403f1c0fc4ccf1c03c40cf1c33c43cf1
noncomputable def c3tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c3tlrl c3tlrr
noncomputable def c3tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15372) c3tll c3tlr
noncomputable def c3trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3cc34330dccc343ff103fc70ff133fc4300d
noncomputable def c3trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xb33cd3cf34f0cdc033430cdcc33433cd
noncomputable def c3trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 205) c3trll c3trlr
noncomputable def c3trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc0f08c0c200f0800c200c0b030230c0b00c2
noncomputable def c3trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc03ff003f003ff00f3000cf0033003cc003f
noncomputable def c3trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50114) c3trrl c3trrr
noncomputable def c3tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49154) c3trl c3trr
noncomputable def c3t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13297) c3tl c3tr
noncomputable def c3S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0x3c3300), (unpackWindows 4 3 2 0xccc00), c3t⟩
theorem c3tlll_closed : every (GhostNGram.checkLocal c3M c3S 2) c3tlll.values = true := by
  decide +kernel
theorem c3tllr_closed : every (GhostNGram.checkLocal c3M c3S 2) c3tllr.values = true := by
  decide +kernel
theorem c3tll_closed : every (GhostNGram.checkLocal c3M c3S 2) c3tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1008) c3tlll c3tllr (by decide +kernel) c3tlll_closed c3tllr_closed
theorem c3tlrl_closed : every (GhostNGram.checkLocal c3M c3S 2) c3tlrl.values = true := by
  decide +kernel
theorem c3tlrr_closed : every (GhostNGram.checkLocal c3M c3S 2) c3tlrr.values = true := by
  decide +kernel
theorem c3tlr_closed : every (GhostNGram.checkLocal c3M c3S 2) c3tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c3tlrl c3tlrr (by decide +kernel) c3tlrl_closed c3tlrr_closed
theorem c3tl_closed : every (GhostNGram.checkLocal c3M c3S 2) c3tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15372) c3tll c3tlr (by decide +kernel) c3tll_closed c3tlr_closed
theorem c3trll_closed : every (GhostNGram.checkLocal c3M c3S 2) c3trll.values = true := by
  decide +kernel
theorem c3trlr_closed : every (GhostNGram.checkLocal c3M c3S 2) c3trlr.values = true := by
  decide +kernel
theorem c3trl_closed : every (GhostNGram.checkLocal c3M c3S 2) c3trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 205) c3trll c3trlr (by decide +kernel) c3trll_closed c3trlr_closed
theorem c3trrl_closed : every (GhostNGram.checkLocal c3M c3S 2) c3trrl.values = true := by
  decide +kernel
theorem c3trrr_closed : every (GhostNGram.checkLocal c3M c3S 2) c3trrr.values = true := by
  decide +kernel
theorem c3trr_closed : every (GhostNGram.checkLocal c3M c3S 2) c3trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50114) c3trrl c3trrr (by decide +kernel) c3trrl_closed c3trrr_closed
theorem c3tr_closed : every (GhostNGram.checkLocal c3M c3S 2) c3tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49154) c3trl c3trr (by decide +kernel) c3trl_closed c3trr_closed
theorem c3t_closed : every (GhostNGram.checkLocal c3M c3S 2) c3t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13297) c3tl c3tr (by decide +kernel) c3tl_closed c3tr_closed
noncomputable def c3 : VerifiedNonhalting4 := ⟨c3M,
  GhostNGram.check_neverHalts c3M c3S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3t_closed)⟩
noncomputable def c4M : Machine 4 := unpackMachine4 15232692877
noncomputable def c4tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc3033000c0c0300c0cc0cc0c330000c0303000cc0000c
noncomputable def c4tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xccc343cf10c034330d033c70cf10f03000f1c03c4ccf1
noncomputable def c4tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52236) c4tll c4tlr
noncomputable def c4trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x30308c3020030b00c23000803020033700cd0000b0302
noncomputable def c4trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc03fc003fc00fc00ffc00cc00f3c0f08c3c2000cf00f3
noncomputable def c4tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 962) c4trl c4trr
noncomputable def c4t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62221) c4tl c4tr
noncomputable def c4S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xccc00), c4t⟩
theorem c4tll_closed : every (GhostNGram.checkLocal c4M c4S 2) c4tll.values = true := by
  decide +kernel
theorem c4tlr_closed : every (GhostNGram.checkLocal c4M c4S 2) c4tlr.values = true := by
  decide +kernel
theorem c4tl_closed : every (GhostNGram.checkLocal c4M c4S 2) c4tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52236) c4tll c4tlr (by decide +kernel) c4tll_closed c4tlr_closed
theorem c4trl_closed : every (GhostNGram.checkLocal c4M c4S 2) c4trl.values = true := by
  decide +kernel
theorem c4trr_closed : every (GhostNGram.checkLocal c4M c4S 2) c4trr.values = true := by
  decide +kernel
theorem c4tr_closed : every (GhostNGram.checkLocal c4M c4S 2) c4tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 962) c4trl c4trr (by decide +kernel) c4trl_closed c4trr_closed
theorem c4t_closed : every (GhostNGram.checkLocal c4M c4S 2) c4t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62221) c4tl c4tr (by decide +kernel) c4tl_closed c4tr_closed
noncomputable def c4 : VerifiedNonhalting4 := ⟨c4M,
  GhostNGram.check_neverHalts c4M c4S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4t_closed)⟩
noncomputable def c5M : Machine 4 := unpackMachine4 1812877
noncomputable def c5t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc83320334c0d3c343cd0030cf03fc033000c0c303cc00f1
noncomputable def c5S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c5t⟩
theorem c5t_closed : every (GhostNGram.checkLocal c5M c5S 1) c5t.values = true := by
  decide +kernel
noncomputable def c5 : VerifiedNonhalting4 := ⟨c5M,
  GhostNGram.check_neverHalts c5M c5S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5t_closed)⟩
noncomputable def c6M : Machine 4 := unpackMachine4 549492877
noncomputable def c6tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c3400c03c4c0d3cc0cf000c0c300cc0ff0
noncomputable def c6tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfc3300cf03330c03e0f340320cc833e
noncomputable def c6t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c6tl c6tr
noncomputable def c6S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c6t⟩
theorem c6tl_closed : every (GhostNGram.checkLocal c6M c6S 1) c6tl.values = true := by
  decide +kernel
theorem c6tr_closed : every (GhostNGram.checkLocal c6M c6S 1) c6tr.values = true := by
  decide +kernel
theorem c6t_closed : every (GhostNGram.checkLocal c6M c6S 1) c6t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c6tl c6tr (by decide +kernel) c6tl_closed c6tr_closed
noncomputable def c6 : VerifiedNonhalting4 := ⟨c6M,
  GhostNGram.check_neverHalts c6M c6S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c6t_closed)⟩
noncomputable def c7M : Machine 4 := unpackMachine4 14658292877
noncomputable def c7tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c3400c03c4c0d3cc0cf000c0c300cc0ff0
noncomputable def c7tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f330cfc300fcc030f340320cc8f03
noncomputable def c7t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c7tl c7tr
noncomputable def c7S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c7t⟩
theorem c7tl_closed : every (GhostNGram.checkLocal c7M c7S 1) c7tl.values = true := by
  decide +kernel
theorem c7tr_closed : every (GhostNGram.checkLocal c7M c7S 1) c7tr.values = true := by
  decide +kernel
theorem c7t_closed : every (GhostNGram.checkLocal c7M c7S 1) c7t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c7tl c7tr (by decide +kernel) c7tl_closed c7tr_closed
noncomputable def c7 : VerifiedNonhalting4 := ⟨c7M,
  GhostNGram.check_neverHalts c7M c7S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c7t_closed)⟩
noncomputable def c8M : Machine 4 := unpackMachine4 1986292877
noncomputable def c8tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf1303030ccc3000c00c3030f0c300c
noncomputable def c8tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0fc0c80f230ccccd33c4c0df034032
noncomputable def c8t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c8tl c8tr
noncomputable def c8S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c8t⟩
theorem c8tl_closed : every (GhostNGram.checkLocal c8M c8S 1) c8tl.values = true := by
  decide +kernel
theorem c8tr_closed : every (GhostNGram.checkLocal c8M c8S 1) c8tr.values = true := by
  decide +kernel
theorem c8t_closed : every (GhostNGram.checkLocal c8M c8S 1) c8t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c8tl c8tr (by decide +kernel) c8tl_closed c8tr_closed
noncomputable def c8 : VerifiedNonhalting4 := ⟨c8M,
  GhostNGram.check_neverHalts c8M c8S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c8t_closed)⟩
noncomputable def c9M : Machine 4 := unpackMachine4 3266292877
noncomputable def c9tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30c4f0cfc33031c03030c00c3c30003330c
noncomputable def c9tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303c0f2c3c8c333337ccd03c70f13034032
noncomputable def c9t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15409) c9tl c9tr
noncomputable def c9S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c9t⟩
theorem c9tl_closed : every (GhostNGram.checkLocal c9M c9S 1) c9tl.values = true := by
  decide +kernel
theorem c9tr_closed : every (GhostNGram.checkLocal c9M c9S 1) c9tr.values = true := by
  decide +kernel
theorem c9t_closed : every (GhostNGram.checkLocal c9M c9S 1) c9t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15409) c9tl c9tr (by decide +kernel) c9tl_closed c9tr_closed
noncomputable def c9 : VerifiedNonhalting4 := ⟨c9M,
  GhostNGram.check_neverHalts c9M c9S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c9t_closed)⟩
noncomputable def c10M : Machine 4 := unpackMachine4 4546292877
noncomputable def c10t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc0f03c8c3300c8c0d333703203c430ccc3000c00c3c30c0330f1
noncomputable def c10S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c10t⟩
theorem c10t_closed : every (GhostNGram.checkLocal c10M c10S 1) c10t.values = true := by
  decide +kernel
noncomputable def c10 : VerifiedNonhalting4 := ⟨c10M,
  GhostNGram.check_neverHalts c10M c10S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c10t_closed)⟩
noncomputable def c11M : Machine 4 := unpackMachine4 5826292877
noncomputable def c11tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3333030cc3c3300ccc00330000c330303c0c30330
noncomputable def c11tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c0cc3030cc0cf3030f00c00033000ccc0300c0c
noncomputable def c11tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62256) c11tlll c11tllr
noncomputable def c11tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x300f1ccc30f30c003c4c30c3f030030cc0c33c30c
noncomputable def c11tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3330d3f3c4300d0cc343cf1c33c4ccf1f33c73cf1
noncomputable def c11tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3313) c11tlrl c11tlrr
noncomputable def c11tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 211980) c11tll c11tlr
noncomputable def c11trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3cccd033370ccd3333430cdfcc34c0cdf033730cd
noncomputable def c11trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf2c0cc8c332f0ccbc032cf3340032300c80332
noncomputable def c11trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15565) c11trll c11trlr
noncomputable def c11trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33033f33c8c0330c0cf0cf2303cbc0f2033c8ccf2
noncomputable def c11trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3330f0c03f300f0cc3c3cf30c3cf30f3333cf3cf3
noncomputable def c11trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49395) c11trrl c11trrr
noncomputable def c11tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196850) c11trl c11trr
noncomputable def c11t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62221) c11tl c11tr
noncomputable def c11S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 7 3 2 0xfcc3f0cc00), c11t⟩
theorem c11tlll_closed : every (GhostNGram.checkLocal c11M c11S 2) c11tlll.values = true := by
  decide +kernel
theorem c11tllr_closed : every (GhostNGram.checkLocal c11M c11S 2) c11tllr.values = true := by
  decide +kernel
theorem c11tll_closed : every (GhostNGram.checkLocal c11M c11S 2) c11tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62256) c11tlll c11tllr (by decide +kernel) c11tlll_closed c11tllr_closed
theorem c11tlrl_closed : every (GhostNGram.checkLocal c11M c11S 2) c11tlrl.values = true := by
  decide +kernel
theorem c11tlrr_closed : every (GhostNGram.checkLocal c11M c11S 2) c11tlrr.values = true := by
  decide +kernel
theorem c11tlr_closed : every (GhostNGram.checkLocal c11M c11S 2) c11tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3313) c11tlrl c11tlrr (by decide +kernel) c11tlrl_closed c11tlrr_closed
theorem c11tl_closed : every (GhostNGram.checkLocal c11M c11S 2) c11tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 211980) c11tll c11tlr (by decide +kernel) c11tll_closed c11tlr_closed
theorem c11trll_closed : every (GhostNGram.checkLocal c11M c11S 2) c11trll.values = true := by
  decide +kernel
theorem c11trlr_closed : every (GhostNGram.checkLocal c11M c11S 2) c11trlr.values = true := by
  decide +kernel
theorem c11trl_closed : every (GhostNGram.checkLocal c11M c11S 2) c11trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15565) c11trll c11trlr (by decide +kernel) c11trll_closed c11trlr_closed
theorem c11trrl_closed : every (GhostNGram.checkLocal c11M c11S 2) c11trrl.values = true := by
  decide +kernel
theorem c11trrr_closed : every (GhostNGram.checkLocal c11M c11S 2) c11trrr.values = true := by
  decide +kernel
theorem c11trr_closed : every (GhostNGram.checkLocal c11M c11S 2) c11trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49395) c11trrl c11trrr (by decide +kernel) c11trrl_closed c11trrr_closed
theorem c11tr_closed : every (GhostNGram.checkLocal c11M c11S 2) c11tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196850) c11trl c11trr (by decide +kernel) c11trl_closed c11trr_closed
theorem c11t_closed : every (GhostNGram.checkLocal c11M c11S 2) c11t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62221) c11tl c11tr (by decide +kernel) c11tl_closed c11tr_closed
noncomputable def c11 : VerifiedNonhalting4 := ⟨c11M,
  GhostNGram.check_neverHalts c11M c11S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c11t_closed)⟩
noncomputable def c12M : Machine 4 := unpackMachine4 8386292877
noncomputable def c12t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc33303cccd00c80f20c300f100c3c300030c0d
noncomputable def c12S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c12t⟩
theorem c12t_closed : every (GhostNGram.checkLocal c12M c12S 1) c12t.values = true := by
  decide +kernel
noncomputable def c12 : VerifiedNonhalting4 := ⟨c12M,
  GhostNGram.check_neverHalts c12M c12S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c12t_closed)⟩
noncomputable def c13M : Machine 4 := unpackMachine4 9666292877
noncomputable def c13t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30ccc0f333403203c80f1003400c00c3c300c30c0d
noncomputable def c13S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c13t⟩
theorem c13t_closed : every (GhostNGram.checkLocal c13M c13S 1) c13t.values = true := by
  decide +kernel
noncomputable def c13 : VerifiedNonhalting4 := ⟨c13M,
  GhostNGram.check_neverHalts c13M c13S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c13t_closed)⟩
noncomputable def c14M : Machine 4 := unpackMachine4 12226292877
noncomputable def c14tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x33330f0cc03330c0cc3fc3000cc0c330cf0c3f0300f0c33030000c030303c0c0fc30
noncomputable def c14tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xc30c00c33030ccf033cc0c0f030fc0cc3030f00c03030000c3c3c0fcf0c0030cc0c
noncomputable def c14tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62256) c14tlll c14tllr
noncomputable def c14tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x33cf1f33c43cf1c33c700f1033c4ccf1f3c330f0c33c30f30c0cc33330c03c3000f1
noncomputable def c14tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3c3340ccd0c334c0cdf033730cd00334f30dfcc34330d0c0343c0dccc3700cd
noncomputable def c14tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64753) c14tlrl c14tlrr
noncomputable def c14tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246540) c14tll c14tlr
noncomputable def c14trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xf230ccbc33200cc80c32f30cb0332000c833cdccf343ccd33337cccdcf337c032
noncomputable def c14trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc0cf3033300cc0033c00cfc03300fc8ccf2f33c80cf2303cbc0f2c33cb03f2
noncomputable def c14trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196850) c14trll c14trlr
noncomputable def c14trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xc00f0003f000f0f3cc30f3cc3cf3cf30cccc3c33cf0cccc33030cf0c33f30cf3333
noncomputable def c14trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc33c3ccf0cc3c030fc0c3f330f0f03ccc0ff303c0c0f0c03f300fc303f3c0f
noncomputable def c14trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245775) c14trrl c14trrr
noncomputable def c14tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61491) c14trl c14trr
noncomputable def c14t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 199885) c14tl c14tr
noncomputable def c14S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30ccc00), (unpackWindows 7 3 2 0xfcc3f0cc00), c14t⟩
theorem c14tlll_closed : every (GhostNGram.checkLocal c14M c14S 2) c14tlll.values = true := by
  decide +kernel
theorem c14tllr_closed : every (GhostNGram.checkLocal c14M c14S 2) c14tllr.values = true := by
  decide +kernel
theorem c14tll_closed : every (GhostNGram.checkLocal c14M c14S 2) c14tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62256) c14tlll c14tllr (by decide +kernel) c14tlll_closed c14tllr_closed
theorem c14tlrl_closed : every (GhostNGram.checkLocal c14M c14S 2) c14tlrl.values = true := by
  decide +kernel
theorem c14tlrr_closed : every (GhostNGram.checkLocal c14M c14S 2) c14tlrr.values = true := by
  decide +kernel
theorem c14tlr_closed : every (GhostNGram.checkLocal c14M c14S 2) c14tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64753) c14tlrl c14tlrr (by decide +kernel) c14tlrl_closed c14tlrr_closed
theorem c14tl_closed : every (GhostNGram.checkLocal c14M c14S 2) c14tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246540) c14tll c14tlr (by decide +kernel) c14tll_closed c14tlr_closed
theorem c14trll_closed : every (GhostNGram.checkLocal c14M c14S 2) c14trll.values = true := by
  decide +kernel
theorem c14trlr_closed : every (GhostNGram.checkLocal c14M c14S 2) c14trlr.values = true := by
  decide +kernel
theorem c14trl_closed : every (GhostNGram.checkLocal c14M c14S 2) c14trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196850) c14trll c14trlr (by decide +kernel) c14trll_closed c14trlr_closed
theorem c14trrl_closed : every (GhostNGram.checkLocal c14M c14S 2) c14trrl.values = true := by
  decide +kernel
theorem c14trrr_closed : every (GhostNGram.checkLocal c14M c14S 2) c14trrr.values = true := by
  decide +kernel
theorem c14trr_closed : every (GhostNGram.checkLocal c14M c14S 2) c14trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245775) c14trrl c14trrr (by decide +kernel) c14trrl_closed c14trrr_closed
theorem c14tr_closed : every (GhostNGram.checkLocal c14M c14S 2) c14tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61491) c14trl c14trr (by decide +kernel) c14trl_closed c14trr_closed
theorem c14t_closed : every (GhostNGram.checkLocal c14M c14S 2) c14t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 199885) c14tl c14tr (by decide +kernel) c14tl_closed c14tr_closed
noncomputable def c14 : VerifiedNonhalting4 := ⟨c14M,
  GhostNGram.check_neverHalts c14M c14S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c14t_closed)⟩
noncomputable def c15M : Machine 4 := unpackMachine4 14786292877
noncomputable def c15t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3330fcccd00c80f20c300f100c3c300030c0d
noncomputable def c15S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c15t⟩
theorem c15t_closed : every (GhostNGram.checkLocal c15M c15S 1) c15t.values = true := by
  decide +kernel
noncomputable def c15 : VerifiedNonhalting4 := ⟨c15M,
  GhostNGram.check_neverHalts c15M c15S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c15t_closed)⟩
noncomputable def c16M : Machine 4 := unpackMachine4 16066292877
noncomputable def c16tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c31cc30f0cfc3300c00c3c30003030c
noncomputable def c16tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3f03cb0f230cfccdc3c4c0d3334032
noncomputable def c16t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c16tl c16tr
noncomputable def c16S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c16t⟩
theorem c16tl_closed : every (GhostNGram.checkLocal c16M c16S 1) c16tl.values = true := by
  decide +kernel
theorem c16tr_closed : every (GhostNGram.checkLocal c16M c16S 1) c16tr.values = true := by
  decide +kernel
theorem c16t_closed : every (GhostNGram.checkLocal c16M c16S 1) c16t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c16tl c16tr (by decide +kernel) c16tl_closed c16tr_closed
noncomputable def c16 : VerifiedNonhalting4 := ⟨c16M,
  GhostNGram.check_neverHalts c16M c16S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c16t_closed)⟩
noncomputable def c17M : Machine 4 := unpackMachine4 17346292877
noncomputable def c17tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3c4f0cfc300f1c03030c00c3c30003330c
noncomputable def c17tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3fc3c8c33f0cfc323337ccd00c80f2
noncomputable def c17t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c17tl c17tr
noncomputable def c17S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c17t⟩
theorem c17tl_closed : every (GhostNGram.checkLocal c17M c17S 1) c17tl.values = true := by
  decide +kernel
theorem c17tr_closed : every (GhostNGram.checkLocal c17M c17S 1) c17tr.values = true := by
  decide +kernel
theorem c17t_closed : every (GhostNGram.checkLocal c17M c17S 1) c17t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c17tl c17tr (by decide +kernel) c17tl_closed c17tr_closed
noncomputable def c17 : VerifiedNonhalting4 := ⟨c17M,
  GhostNGram.check_neverHalts c17M c17S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c17t_closed)⟩
noncomputable def c18M : Machine 4 := unpackMachine4 18626292877
noncomputable def c18tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf1cc30f0cfc3300c00c3c30003030c
noncomputable def c18tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3fc3c8c33f0cc0323034ccdf3340f2
noncomputable def c18t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c18tl c18tr
noncomputable def c18S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c18t⟩
theorem c18tl_closed : every (GhostNGram.checkLocal c18M c18S 1) c18tl.values = true := by
  decide +kernel
theorem c18tr_closed : every (GhostNGram.checkLocal c18M c18S 1) c18tr.values = true := by
  decide +kernel
theorem c18t_closed : every (GhostNGram.checkLocal c18M c18S 1) c18t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c18tl c18tr (by decide +kernel) c18tl_closed c18tr_closed
noncomputable def c18 : VerifiedNonhalting4 := ⟨c18M,
  GhostNGram.check_neverHalts c18M c18S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c18t_closed)⟩
noncomputable def c19M : Machine 4 := unpackMachine4 22466292877
noncomputable def c19tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc3033000c3c0300c0cc0cc3c330000c0f03000cc0000c
noncomputable def c19tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3ccf1c03c40cf1c33c7c30c3f030030cc0c3000f1
noncomputable def c19tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 248844) c19tll c19tlr
noncomputable def c19trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf00c830cdcc3340032fcc3400cd0c034330dccc3700cd
noncomputable def c19trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x303fcc0cc30f3cc3cf00f2c0ccbc332003c83033
noncomputable def c19tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 818) c19trl c19trr
noncomputable def c19t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64753) c19tl c19tr
noncomputable def c19S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 6 3 2 0x3f30fcc00), c19t⟩
theorem c19tll_closed : every (GhostNGram.checkLocal c19M c19S 2) c19tll.values = true := by
  decide +kernel
theorem c19tlr_closed : every (GhostNGram.checkLocal c19M c19S 2) c19tlr.values = true := by
  decide +kernel
theorem c19tl_closed : every (GhostNGram.checkLocal c19M c19S 2) c19tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 248844) c19tll c19tlr (by decide +kernel) c19tll_closed c19tlr_closed
theorem c19trl_closed : every (GhostNGram.checkLocal c19M c19S 2) c19trl.values = true := by
  decide +kernel
theorem c19trr_closed : every (GhostNGram.checkLocal c19M c19S 2) c19trr.values = true := by
  decide +kernel
theorem c19tr_closed : every (GhostNGram.checkLocal c19M c19S 2) c19tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 818) c19trl c19trr (by decide +kernel) c19trl_closed c19trr_closed
theorem c19t_closed : every (GhostNGram.checkLocal c19M c19S 2) c19t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64753) c19tl c19tr (by decide +kernel) c19tl_closed c19tr_closed
noncomputable def c19 : VerifiedNonhalting4 := ⟨c19M,
  GhostNGram.check_neverHalts c19M c19S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c19t_closed)⟩
noncomputable def c20M : Machine 4 := unpackMachine4 1061492877
noncomputable def c20tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc3033000c0c0300c0cc0cc0c330000c0303000cc0000c
noncomputable def c20tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33c4c3cc003c700f13033003cc0f03000ccc033303cc
noncomputable def c20tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52236) c20tll c20tlr
noncomputable def c20trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x300c800cdc033400320cc37330d333c43cf10c034f30d
noncomputable def c20trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcc3cc3033cc0cc30f3c00f800fec0cc8c332000fb00fe
noncomputable def c20tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 818) c20trl c20trr
noncomputable def c20t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 199921) c20tl c20tr
noncomputable def c20S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xccc00), c20t⟩
theorem c20tll_closed : every (GhostNGram.checkLocal c20M c20S 2) c20tll.values = true := by
  decide +kernel
theorem c20tlr_closed : every (GhostNGram.checkLocal c20M c20S 2) c20tlr.values = true := by
  decide +kernel
theorem c20tl_closed : every (GhostNGram.checkLocal c20M c20S 2) c20tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52236) c20tll c20tlr (by decide +kernel) c20tll_closed c20tlr_closed
theorem c20trl_closed : every (GhostNGram.checkLocal c20M c20S 2) c20trl.values = true := by
  decide +kernel
theorem c20trr_closed : every (GhostNGram.checkLocal c20M c20S 2) c20trr.values = true := by
  decide +kernel
theorem c20tr_closed : every (GhostNGram.checkLocal c20M c20S 2) c20tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 818) c20trl c20trr (by decide +kernel) c20trl_closed c20trr_closed
theorem c20t_closed : every (GhostNGram.checkLocal c20M c20S 2) c20t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 199921) c20tl c20tr (by decide +kernel) c20tl_closed c20tr_closed
noncomputable def c20 : VerifiedNonhalting4 := ⟨c20M,
  GhostNGram.check_neverHalts c20M c20S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c20t_closed)⟩
noncomputable def c21M : Machine 4 := unpackMachine4 1090292877
noncomputable def c21t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33ccff330cc0320cc8f330334c0d3c3400c00c033003c43cd
noncomputable def c21S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c21t⟩
theorem c21t_closed : every (GhostNGram.checkLocal c21M c21S 1) c21t.values = true := by
  decide +kernel
noncomputable def c21 : VerifiedNonhalting4 := ⟨c21M,
  GhostNGram.check_neverHalts c21M c21S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c21t_closed)⟩
noncomputable def c22M : Machine 4 := unpackMachine4 1173492877
noncomputable def c22t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33ccff330cc0ce0f38f3300c8c0d3c3400c00c033003c4332
noncomputable def c22S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c22t⟩
theorem c22t_closed : every (GhostNGram.checkLocal c22M c22S 1) c22t.values = true := by
  decide +kernel
noncomputable def c22 : VerifiedNonhalting4 := ⟨c22M,
  GhostNGram.check_neverHalts c22M c22S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c22t_closed)⟩
noncomputable def c23M : Machine 4 := unpackMachine4 1176692877
noncomputable def c23tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c73313cc7f313033c0c00c000cc030331
noncomputable def c23tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc33c0c80cec33bc0d33c7cf13034032
noncomputable def c23t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c23tl c23tr
noncomputable def c23S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c23t⟩
theorem c23tl_closed : every (GhostNGram.checkLocal c23M c23S 1) c23tl.values = true := by
  decide +kernel
theorem c23tr_closed : every (GhostNGram.checkLocal c23M c23S 1) c23tr.values = true := by
  decide +kernel
theorem c23t_closed : every (GhostNGram.checkLocal c23M c23S 1) c23t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c23tl c23tr (by decide +kernel) c23tl_closed c23tr_closed
noncomputable def c23 : VerifiedNonhalting4 := ⟨c23M,
  GhostNGram.check_neverHalts c23M c23S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c23t_closed)⟩
noncomputable def c24M : Machine 4 := unpackMachine4 14339092877
noncomputable def c24tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c4ff00030f3000c0c300cc0cf0
noncomputable def c24tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfc0c300fc0323c340cd0f34332
noncomputable def c24t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c24tl c24tr
noncomputable def c24S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c24t⟩
theorem c24tl_closed : every (GhostNGram.checkLocal c24M c24S 1) c24tl.values = true := by
  decide +kernel
theorem c24tr_closed : every (GhostNGram.checkLocal c24M c24S 1) c24tr.values = true := by
  decide +kernel
theorem c24t_closed : every (GhostNGram.checkLocal c24M c24S 1) c24t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c24tl c24tr (by decide +kernel) c24tl_closed c24tr_closed
noncomputable def c24 : VerifiedNonhalting4 := ⟨c24M,
  GhostNGram.check_neverHalts c24M c24S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c24t_closed)⟩
noncomputable def c25M : Machine 4 := unpackMachine4 14979092877
noncomputable def c25tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf33403203c4c0d333430c3c3000c00c3c30f033f0c
noncomputable def c25tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ffcffffccc3ff0ffcf30fcc0f303cb0f233ccff3
noncomputable def c25t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c25tl c25tr
noncomputable def c25S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c25t⟩
theorem c25tl_closed : every (GhostNGram.checkLocal c25M c25S 1) c25tl.values = true := by
  decide +kernel
theorem c25tr_closed : every (GhostNGram.checkLocal c25M c25S 1) c25tr.values = true := by
  decide +kernel
theorem c25t_closed : every (GhostNGram.checkLocal c25M c25S 1) c25t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c25tl c25tr (by decide +kernel) c25tl_closed c25tr_closed
noncomputable def c25 : VerifiedNonhalting4 := ⟨c25M,
  GhostNGram.check_neverHalts c25M c25S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c25t_closed)⟩
noncomputable def c26M : Machine 4 := unpackMachine4 704692977
noncomputable def c26t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33300080330334c0d3c343cd0030cf03fc033000c0c303cc00f1
noncomputable def c26S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c26t⟩
theorem c26t_closed : every (GhostNGram.checkLocal c26M c26S 1) c26t.values = true := by
  decide +kernel
noncomputable def c26 : VerifiedNonhalting4 := ⟨c26M,
  GhostNGram.check_neverHalts c26M c26S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c26t_closed)⟩
noncomputable def c27M : Machine 4 := unpackMachine4 15232692977
noncomputable def c27tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0d3fc000c03c4f3000c0c300cc0cf0
noncomputable def c27tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfc33300fc0c203343cd0008033
noncomputable def c27t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3853) c27tl c27tr
noncomputable def c27S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c27t⟩
theorem c27tl_closed : every (GhostNGram.checkLocal c27M c27S 1) c27tl.values = true := by
  decide +kernel
theorem c27tr_closed : every (GhostNGram.checkLocal c27M c27S 1) c27tr.values = true := by
  decide +kernel
theorem c27t_closed : every (GhostNGram.checkLocal c27M c27S 1) c27t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3853) c27tl c27tr (by decide +kernel) c27tl_closed c27tr_closed
noncomputable def c27 : VerifiedNonhalting4 := ⟨c27M,
  GhostNGram.check_neverHalts c27M c27S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c27t_closed)⟩
noncomputable def c28M : Machine 4 := unpackMachine4 95092977
noncomputable def c28t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc03f03403200380f133c400c00c30303030c0d
noncomputable def c28S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c28t⟩
theorem c28t_closed : every (GhostNGram.checkLocal c28M c28S 1) c28t.values = true := by
  decide +kernel
noncomputable def c28 : VerifiedNonhalting4 := ⟨c28M,
  GhostNGram.check_neverHalts c28M c28S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c28t_closed)⟩
noncomputable def c29M : Machine 4 := unpackMachine4 127092977
noncomputable def c29t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x300c0c3f03403200f80f133c400c00c30303030c0d
noncomputable def c29S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c29t⟩
theorem c29t_closed : every (GhostNGram.checkLocal c29M c29S 1) c29t.values = true := by
  decide +kernel
noncomputable def c29 : VerifiedNonhalting4 := ⟨c29M,
  GhostNGram.check_neverHalts c29M c29S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c29t_closed)⟩
noncomputable def c30M : Machine 4 := unpackMachine4 706292977
noncomputable def c30t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf3300c8c333334c0d3c34fcd0c33ff00033f3000c3c30f3c00f1
noncomputable def c30S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c30t⟩
theorem c30t_closed : every (GhostNGram.checkLocal c30M c30S 1) c30t.values = true := by
  decide +kernel
noncomputable def c30 : VerifiedNonhalting4 := ⟨c30M,
  GhostNGram.check_neverHalts c30M c30S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c30t_closed)⟩
noncomputable def c31M : Machine 4 := unpackMachine4 14339092977
noncomputable def c31t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcfc0c300fc3cd3c340cd00c80f13fc000c3cc003030c033033c0c0d
noncomputable def c31S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c31t⟩
theorem c31t_closed : every (GhostNGram.checkLocal c31M c31S 1) c31t.values = true := by
  decide +kernel
noncomputable def c31 : VerifiedNonhalting4 := ⟨c31M,
  GhostNGram.check_neverHalts c31M c31S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c31t_closed)⟩
noncomputable def c32M : Machine 4 := unpackMachine4 454292977
noncomputable def c32t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xe030cc0df0340320cc40f100c000c3030cf1
noncomputable def c32S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c32t⟩
theorem c32t_closed : every (GhostNGram.checkLocal c32M c32S 1) c32t.values = true := by
  decide +kernel
noncomputable def c32 : VerifiedNonhalting4 := ⟨c32M,
  GhostNGram.check_neverHalts c32M c32S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c32t_closed)⟩
noncomputable def c33M : Machine 4 := unpackMachine4 457492977
noncomputable def c33t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xc3000c8000e0c03400f10c3c4f00dfc0c430313c0c4300c000c0000c000c40331
noncomputable def c33S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0xfcf0c0), c33t⟩
theorem c33t_closed : every (GhostNGram.checkLocal c33M c33S 2) c33t.values = true := by
  decide +kernel
noncomputable def c33 : VerifiedNonhalting4 := ⟨c33M,
  GhostNGram.check_neverHalts c33M c33S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c33t_closed)⟩
noncomputable def c34M : Machine 4 := unpackMachine4 460692977
noncomputable def c34t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xe030cc0df0340320cc40f100c000c3030cf1
noncomputable def c34S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c34t⟩
theorem c34t_closed : every (GhostNGram.checkLocal c34M c34S 1) c34t.values = true := by
  decide +kernel
noncomputable def c34 : VerifiedNonhalting4 := ⟨c34M,
  GhostNGram.check_neverHalts c34M c34S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c34t_closed)⟩
noncomputable def c35M : Machine 4 := unpackMachine4 463892977
noncomputable def c35tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf130c7c310cc7c0c00c000c3030031
noncomputable def c35tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3f038003c00c00e3037c0d00c8c0e
noncomputable def c35t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3313) c35tl c35tr
noncomputable def c35S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c35t⟩
theorem c35tl_closed : every (GhostNGram.checkLocal c35M c35S 1) c35tl.values = true := by
  decide +kernel
theorem c35tr_closed : every (GhostNGram.checkLocal c35M c35S 1) c35tr.values = true := by
  decide +kernel
theorem c35t_closed : every (GhostNGram.checkLocal c35M c35S 1) c35t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3313) c35tl c35tr (by decide +kernel) c35tl_closed c35tr_closed
noncomputable def c35 : VerifiedNonhalting4 := ⟨c35M,
  GhostNGram.check_neverHalts c35M c35S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c35t_closed)⟩
noncomputable def c36M : Machine 4 := unpackMachine4 470292977
noncomputable def c36t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xe030cc0df0340320cc40f100c000c3030cf1
noncomputable def c36S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c36t⟩
theorem c36t_closed : every (GhostNGram.checkLocal c36M c36S 1) c36t.values = true := by
  decide +kernel
noncomputable def c36 : VerifiedNonhalting4 := ⟨c36M,
  GhostNGram.check_neverHalts c36M c36S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c36t_closed)⟩
noncomputable def c37M : Machine 4 := unpackMachine4 473492977
noncomputable def c37tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf130c7c310cc7c0c00c000c3030031
noncomputable def c37tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30cc0ef0380320034c0df03400e
noncomputable def c37t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3313) c37tl c37tr
noncomputable def c37S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c37t⟩
theorem c37tl_closed : every (GhostNGram.checkLocal c37M c37S 1) c37tl.values = true := by
  decide +kernel
theorem c37tr_closed : every (GhostNGram.checkLocal c37M c37S 1) c37tr.values = true := by
  decide +kernel
theorem c37t_closed : every (GhostNGram.checkLocal c37M c37S 1) c37t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3313) c37tl c37tr (by decide +kernel) c37tl_closed c37tr_closed
noncomputable def c37 : VerifiedNonhalting4 := ⟨c37M,
  GhostNGram.check_neverHalts c37M c37S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c37t_closed)⟩
noncomputable def c38M : Machine 4 := unpackMachine4 476692977
noncomputable def c38t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xe030cc0df0340320cc40f100c000c3030cf1
noncomputable def c38S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c38t⟩
theorem c38t_closed : every (GhostNGram.checkLocal c38M c38S 1) c38t.values = true := by
  decide +kernel
noncomputable def c38 : VerifiedNonhalting4 := ⟨c38M,
  GhostNGram.check_neverHalts c38M c38S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c38t_closed)⟩
noncomputable def c39M : Machine 4 := unpackMachine4 479892977
noncomputable def c39t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x30c000e0000cf00d0c3c4300d000c803313c0c7f031000c4003000030300c0c0c400f1
noncomputable def c39S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0xfcf0c0), c39t⟩
theorem c39t_closed : every (GhostNGram.checkLocal c39M c39S 2) c39t.values = true := by
  decide +kernel
noncomputable def c39 : VerifiedNonhalting4 := ⟨c39M,
  GhostNGram.check_neverHalts c39M c39S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c39t_closed)⟩
noncomputable def c40M : Machine 4 := unpackMachine4 486292977
noncomputable def c40tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c4c0c0cc4f3000c0c300cc000c
noncomputable def c40tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30c03200fbf0d3037c0d3c340cd
noncomputable def c40t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3313) c40tl c40tr
noncomputable def c40S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c40t⟩
theorem c40tl_closed : every (GhostNGram.checkLocal c40M c40S 1) c40tl.values = true := by
  decide +kernel
theorem c40tr_closed : every (GhostNGram.checkLocal c40M c40S 1) c40tr.values = true := by
  decide +kernel
theorem c40t_closed : every (GhostNGram.checkLocal c40M c40S 1) c40t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3313) c40tl c40tr (by decide +kernel) c40tl_closed c40tr_closed
noncomputable def c40 : VerifiedNonhalting4 := ⟨c40M,
  GhostNGram.check_neverHalts c40M c40S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c40t_closed)⟩
noncomputable def c41M : Machine 4 := unpackMachine4 489492977
noncomputable def c41t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x30cc3ef0f80323037c0d00f80f1f0c4331f0300300030c0c30c4cf1
noncomputable def c41S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c41t⟩
theorem c41t_closed : every (GhostNGram.checkLocal c41M c41S 1) c41t.values = true := by
  decide +kernel
noncomputable def c41 : VerifiedNonhalting4 := ⟨c41M,
  GhostNGram.check_neverHalts c41M c41S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c41t_closed)⟩
noncomputable def c42M : Machine 4 := unpackMachine4 495892977
noncomputable def c42t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc03030c0323037c0d00f80f133c4c0c00c000c0cc400d
noncomputable def c42S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c42t⟩
theorem c42t_closed : every (GhostNGram.checkLocal c42M c42S 1) c42t.values = true := by
  decide +kernel
noncomputable def c42 : VerifiedNonhalting4 := ⟨c42M,
  GhostNGram.check_neverHalts c42M c42S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c42t_closed)⟩
noncomputable def c43M : Machine 4 := unpackMachine4 502292977
noncomputable def c43tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c433103c4c0c00c00f0003030c
noncomputable def c43tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30c03200fbf0d3037c0d3c34ccd
noncomputable def c43t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c43tl c43tr
noncomputable def c43S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c43t⟩
theorem c43tl_closed : every (GhostNGram.checkLocal c43M c43S 1) c43tl.values = true := by
  decide +kernel
theorem c43tr_closed : every (GhostNGram.checkLocal c43M c43S 1) c43tr.values = true := by
  decide +kernel
theorem c43t_closed : every (GhostNGram.checkLocal c43M c43S 1) c43t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c43tl c43tr (by decide +kernel) c43tl_closed c43tr_closed
noncomputable def c43 : VerifiedNonhalting4 := ⟨c43M,
  GhostNGram.check_neverHalts c43M c43S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c43t_closed)⟩
noncomputable def c44M : Machine 4 := unpackMachine4 505492977
noncomputable def c44t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3e030cc0df0340320cc40f100c000c3030cf1
noncomputable def c44S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c44t⟩
theorem c44t_closed : every (GhostNGram.checkLocal c44M c44S 1) c44t.values = true := by
  decide +kernel
noncomputable def c44 : VerifiedNonhalting4 := ⟨c44M,
  GhostNGram.check_neverHalts c44M c44S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c44t_closed)⟩
noncomputable def c45M : Machine 4 := unpackMachine4 508692977
noncomputable def c45tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0d03c4cf13fc4f0c00c000c3030331
noncomputable def c45tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c303c803e030ffcd3c37f0df334032
noncomputable def c45t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15373) c45tl c45tr
noncomputable def c45S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c45t⟩
theorem c45tl_closed : every (GhostNGram.checkLocal c45M c45S 1) c45tl.values = true := by
  decide +kernel
theorem c45tr_closed : every (GhostNGram.checkLocal c45M c45S 1) c45tr.values = true := by
  decide +kernel
theorem c45t_closed : every (GhostNGram.checkLocal c45M c45S 1) c45t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15373) c45tl c45tr (by decide +kernel) c45tl_closed c45tr_closed
noncomputable def c45 : VerifiedNonhalting4 := ⟨c45M,
  GhostNGram.check_neverHalts c45M c45S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c45t_closed)⟩
noncomputable def c46M : Machine 4 := unpackMachine4 511892977
noncomputable def c46t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3e030cc0df0340320cc40f100c000c3030cf1
noncomputable def c46S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c46t⟩
theorem c46t_closed : every (GhostNGram.checkLocal c46M c46S 1) c46t.values = true := by
  decide +kernel
noncomputable def c46 : VerifiedNonhalting4 := ⟨c46M,
  GhostNGram.check_neverHalts c46M c46S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c46t_closed)⟩
noncomputable def c47M : Machine 4 := unpackMachine4 751892977
noncomputable def c47tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf0c0030c0c0c33cf000c3c30fcc3ff0
noncomputable def c47tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf300f8c333cccfcd3034f0d3334032
noncomputable def c47t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c47tl c47tr
noncomputable def c47S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c47t⟩
theorem c47tl_closed : every (GhostNGram.checkLocal c47M c47S 1) c47tl.values = true := by
  decide +kernel
theorem c47tr_closed : every (GhostNGram.checkLocal c47M c47S 1) c47tr.values = true := by
  decide +kernel
theorem c47t_closed : every (GhostNGram.checkLocal c47M c47S 1) c47t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c47tl c47tr (by decide +kernel) c47tl_closed c47tr_closed
noncomputable def c47 : VerifiedNonhalting4 := ⟨c47M,
  GhostNGram.check_neverHalts c47M c47S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c47t_closed)⟩
noncomputable def c48M : Machine 4 := unpackMachine4 838292977
noncomputable def c48t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30380f3f03403200380f133c400c00c30303030c0d
noncomputable def c48S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c48t⟩
theorem c48t_closed : every (GhostNGram.checkLocal c48M c48S 1) c48t.values = true := by
  decide +kernel
noncomputable def c48 : VerifiedNonhalting4 := ⟨c48M,
  GhostNGram.check_neverHalts c48M c48S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c48t_closed)⟩
noncomputable def c49M : Machine 4 := unpackMachine4 870292977
noncomputable def c49t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ccc3e3cf8fcd3c34ccd00c80f1003030cf3c0030f0c3f30ffc0c0d
noncomputable def c49S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c49t⟩
theorem c49t_closed : every (GhostNGram.checkLocal c49M c49S 1) c49t.values = true := by
  decide +kernel
noncomputable def c49 : VerifiedNonhalting4 := ⟨c49M,
  GhostNGram.check_neverHalts c49M c49S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c49t_closed)⟩
noncomputable def c50M : Machine 4 := unpackMachine4 14979092977
noncomputable def c50t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3cfc0f330fcfcd3c34ccd00c80f1003030cf3c0030f0c3f30ffc0c0d
noncomputable def c50S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c50t⟩
theorem c50t_closed : every (GhostNGram.checkLocal c50M c50S 1) c50t.values = true := by
  decide +kernel
noncomputable def c50 : VerifiedNonhalting4 := ⟨c50M,
  GhostNGram.check_neverHalts c50M c50S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c50t_closed)⟩
noncomputable def c51M : Machine 4 := unpackMachine4 384693077
noncomputable def c51t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcc0f0c33c080cd300b003303403c03c433000c0c303cc0f0d
noncomputable def c51S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c51t⟩
theorem c51t_closed : every (GhostNGram.checkLocal c51M c51S 1) c51t.values = true := by
  decide +kernel
noncomputable def c51 : VerifiedNonhalting4 := ⟨c51M,
  GhostNGram.check_neverHalts c51M c51S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c51t_closed)⟩
noncomputable def c52M : Machine 4 := unpackMachine4 10816693077
noncomputable def c52t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c003c00cc03303400200c003c03c4c02
noncomputable def c52S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c52t⟩
theorem c52t_closed : every (GhostNGram.checkLocal c52M c52S 1) c52t.values = true := by
  decide +kernel
noncomputable def c52 : VerifiedNonhalting4 := ⟨c52M,
  GhostNGram.check_neverHalts c52M c52S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c52t_closed)⟩
noncomputable def c53M : Machine 4 := unpackMachine4 14656693077
noncomputable def c53tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c340f13034f3000c0c300cc003c
noncomputable def c53tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcf03c30cc033008f02c00f303
noncomputable def c53t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c53tl c53tr
noncomputable def c53S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c53t⟩
theorem c53tl_closed : every (GhostNGram.checkLocal c53M c53S 1) c53tl.values = true := by
  decide +kernel
theorem c53tr_closed : every (GhostNGram.checkLocal c53M c53S 1) c53tr.values = true := by
  decide +kernel
theorem c53t_closed : every (GhostNGram.checkLocal c53M c53S 1) c53t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c53tl c53tr (by decide +kernel) c53tl_closed c53tr_closed
noncomputable def c53 : VerifiedNonhalting4 := ⟨c53M,
  GhostNGram.check_neverHalts c53M c53S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c53t_closed)⟩
noncomputable def c54M : Machine 4 := unpackMachine4 21056693077
noncomputable def c54tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf34fcd3c343f13034ccd0cf0ff000f00f000c033033c00f1
noncomputable def c54tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc3ff3ffc0ff3c300ff33f3c0cc03cc0cfc23c08cc2c00f0c3
noncomputable def c54t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c54tl c54tr
noncomputable def c54S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c54t⟩
theorem c54tl_closed : every (GhostNGram.checkLocal c54M c54S 1) c54tl.values = true := by
  decide +kernel
theorem c54tr_closed : every (GhostNGram.checkLocal c54M c54S 1) c54tr.values = true := by
  decide +kernel
theorem c54t_closed : every (GhostNGram.checkLocal c54M c54S 1) c54t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c54tl c54tr (by decide +kernel) c54tl_closed c54tr_closed
noncomputable def c54 : VerifiedNonhalting4 := ⟨c54M,
  GhostNGram.check_neverHalts c54M c54S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c54t_closed)⟩
noncomputable def c55M : Machine 4 := unpackMachine4 23616693077
noncomputable def c55t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f030b003300cc0d00c003c03c4c02
noncomputable def c55S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c55t⟩
theorem c55t_closed : every (GhostNGram.checkLocal c55M c55S 1) c55t.values = true := by
  decide +kernel
noncomputable def c55 : VerifiedNonhalting4 := ⟨c55M,
  GhostNGram.check_neverHalts c55M c55S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c55t_closed)⟩
noncomputable def c56M : Machine 4 := unpackMachine4 1984693077
noncomputable def c56tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3c03ccc0f0003cc03c30cf0300f03330cccc33030000c3003000cc0f330
noncomputable def c56tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc037300d033c4c3f1f0fc400f1303c7c33c00cf0c33ccccf3c0f1
noncomputable def c56tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3132) c56tll c56tlr
noncomputable def c56trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33020c30b3002cf33430023c008cccdf333730cd30337c0cd033343ccd
noncomputable def c56trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x30c3fc30f333ccc00ff003cc033f00cf3cc23c3083cc23f308c0f3
noncomputable def c56tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209090) c56trl c56trr
noncomputable def c56t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13069) c56tl c56tr
noncomputable def c56S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 6 3 2 0x3f30fc300), c56t⟩
theorem c56tll_closed : every (GhostNGram.checkLocal c56M c56S 2) c56tll.values = true := by
  decide +kernel
theorem c56tlr_closed : every (GhostNGram.checkLocal c56M c56S 2) c56tlr.values = true := by
  decide +kernel
theorem c56tl_closed : every (GhostNGram.checkLocal c56M c56S 2) c56tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3132) c56tll c56tlr (by decide +kernel) c56tll_closed c56tlr_closed
theorem c56trl_closed : every (GhostNGram.checkLocal c56M c56S 2) c56trl.values = true := by
  decide +kernel
theorem c56trr_closed : every (GhostNGram.checkLocal c56M c56S 2) c56trr.values = true := by
  decide +kernel
theorem c56tr_closed : every (GhostNGram.checkLocal c56M c56S 2) c56tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209090) c56trl c56trr (by decide +kernel) c56trl_closed c56trr_closed
theorem c56t_closed : every (GhostNGram.checkLocal c56M c56S 2) c56t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13069) c56tl c56tr (by decide +kernel) c56tl_closed c56tr_closed
noncomputable def c56 : VerifiedNonhalting4 := ⟨c56M,
  GhostNGram.check_neverHalts c56M c56S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c56t_closed)⟩
noncomputable def c57M : Machine 4 := unpackMachine4 3264693077
noncomputable def c57tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfccc03330cccc0f330c0cc0c330000c3303000cc3c330
noncomputable def c57tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfc3cf30f03c3ccf0f30c3cc00f3303c030f0cc3c
noncomputable def c57tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 60) c57tlll c57tllr
noncomputable def c57tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc0c4f33cfccf30031f0cf0333c00cf3033c30cf3333c
noncomputable def c57tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33cf1333c7ccf10f3c40cf1fc0c400f1c03c70cf1
noncomputable def c57tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61489) c57tlrl c57tlrr
noncomputable def c57tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261180) c57tll c57tlr
noncomputable def c57trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc3334c0cdf03340ccdccc34f30dff3c4300d0cc37f30d
noncomputable def c57trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x333020c008f0020cc08fccdf33343ccdcf337fccd
noncomputable def c57trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52429) c57trll c57trlr
noncomputable def c57trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3fcc20f30b3cc23f308f0c2fcc0830c2cc30bf0c2
noncomputable def c57trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c30f3003fc00f30c3cccf3f00ccc0f3f03cfccf3
noncomputable def c57trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49203) c57trrl c57trrr
noncomputable def c57tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62210) c57trl c57trr
noncomputable def c57t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64753) c57tl c57tr
noncomputable def c57S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c57t⟩
theorem c57tlll_closed : every (GhostNGram.checkLocal c57M c57S 2) c57tlll.values = true := by
  decide +kernel
theorem c57tllr_closed : every (GhostNGram.checkLocal c57M c57S 2) c57tllr.values = true := by
  decide +kernel
theorem c57tll_closed : every (GhostNGram.checkLocal c57M c57S 2) c57tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 60) c57tlll c57tllr (by decide +kernel) c57tlll_closed c57tllr_closed
theorem c57tlrl_closed : every (GhostNGram.checkLocal c57M c57S 2) c57tlrl.values = true := by
  decide +kernel
theorem c57tlrr_closed : every (GhostNGram.checkLocal c57M c57S 2) c57tlrr.values = true := by
  decide +kernel
theorem c57tlr_closed : every (GhostNGram.checkLocal c57M c57S 2) c57tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61489) c57tlrl c57tlrr (by decide +kernel) c57tlrl_closed c57tlrr_closed
theorem c57tl_closed : every (GhostNGram.checkLocal c57M c57S 2) c57tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261180) c57tll c57tlr (by decide +kernel) c57tll_closed c57tlr_closed
theorem c57trll_closed : every (GhostNGram.checkLocal c57M c57S 2) c57trll.values = true := by
  decide +kernel
theorem c57trlr_closed : every (GhostNGram.checkLocal c57M c57S 2) c57trlr.values = true := by
  decide +kernel
theorem c57trl_closed : every (GhostNGram.checkLocal c57M c57S 2) c57trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52429) c57trll c57trlr (by decide +kernel) c57trll_closed c57trlr_closed
theorem c57trrl_closed : every (GhostNGram.checkLocal c57M c57S 2) c57trrl.values = true := by
  decide +kernel
theorem c57trrr_closed : every (GhostNGram.checkLocal c57M c57S 2) c57trrr.values = true := by
  decide +kernel
theorem c57trr_closed : every (GhostNGram.checkLocal c57M c57S 2) c57trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49203) c57trrl c57trrr (by decide +kernel) c57trrl_closed c57trrr_closed
theorem c57tr_closed : every (GhostNGram.checkLocal c57M c57S 2) c57tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62210) c57trl c57trr (by decide +kernel) c57trl_closed c57trr_closed
theorem c57t_closed : every (GhostNGram.checkLocal c57M c57S 2) c57t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64753) c57tl c57tr (by decide +kernel) c57tl_closed c57tr_closed
noncomputable def c57 : VerifiedNonhalting4 := ⟨c57M,
  GhostNGram.check_neverHalts c57M c57S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c57t_closed)⟩
noncomputable def c58M : Machine 4 := unpackMachine4 4544693077
noncomputable def c58tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf330fccc3c3300ccc3333000cc30330000c03030cc0c0c330
noncomputable def c58tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xff0f03c3ccf0f0fc3cc30f0cc3cc00f3303c030f3cc3c
noncomputable def c58tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 60) c58tlll c58tllr
noncomputable def c58tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xcf1c33c7f33c003c700f10ccf3333cc0cf0c33cf0cf0f33c
noncomputable def c58tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfcc34330dccc34f30d3f3c7fcf1f33c43cf1cf3c4300d
noncomputable def c58tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52465) c58tlrl c58tlrr
noncomputable def c58tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 828) c58tll c58tlr
noncomputable def c58trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xfccdff337cccd0f3373ccd033370ccdc0334c0cdf0334cccd
noncomputable def c58trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc30bf3020030b00c20cc0b3302c000830023c008f302
noncomputable def c58trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 2) c58trll c58trlr
noncomputable def c58trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x300ccfcc2ff3080033c33083cc23c30bf0c20330b3cc2
noncomputable def c58trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf0c3fc00f00c3cc30ff33cc000f303cfc0f3333ccc00f
noncomputable def c58trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245811) c58trrl c58trrr
noncomputable def c58tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209090) c58trl c58trr
noncomputable def c58t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 205) c58tl c58tr
noncomputable def c58S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c58t⟩
theorem c58tlll_closed : every (GhostNGram.checkLocal c58M c58S 2) c58tlll.values = true := by
  decide +kernel
theorem c58tllr_closed : every (GhostNGram.checkLocal c58M c58S 2) c58tllr.values = true := by
  decide +kernel
theorem c58tll_closed : every (GhostNGram.checkLocal c58M c58S 2) c58tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 60) c58tlll c58tllr (by decide +kernel) c58tlll_closed c58tllr_closed
theorem c58tlrl_closed : every (GhostNGram.checkLocal c58M c58S 2) c58tlrl.values = true := by
  decide +kernel
theorem c58tlrr_closed : every (GhostNGram.checkLocal c58M c58S 2) c58tlrr.values = true := by
  decide +kernel
theorem c58tlr_closed : every (GhostNGram.checkLocal c58M c58S 2) c58tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52465) c58tlrl c58tlrr (by decide +kernel) c58tlrl_closed c58tlrr_closed
theorem c58tl_closed : every (GhostNGram.checkLocal c58M c58S 2) c58tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 828) c58tll c58tlr (by decide +kernel) c58tll_closed c58tlr_closed
theorem c58trll_closed : every (GhostNGram.checkLocal c58M c58S 2) c58trll.values = true := by
  decide +kernel
theorem c58trlr_closed : every (GhostNGram.checkLocal c58M c58S 2) c58trlr.values = true := by
  decide +kernel
theorem c58trl_closed : every (GhostNGram.checkLocal c58M c58S 2) c58trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 2) c58trll c58trlr (by decide +kernel) c58trll_closed c58trlr_closed
theorem c58trrl_closed : every (GhostNGram.checkLocal c58M c58S 2) c58trrl.values = true := by
  decide +kernel
theorem c58trrr_closed : every (GhostNGram.checkLocal c58M c58S 2) c58trrr.values = true := by
  decide +kernel
theorem c58trr_closed : every (GhostNGram.checkLocal c58M c58S 2) c58trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245811) c58trrl c58trrr (by decide +kernel) c58trrl_closed c58trrr_closed
theorem c58tr_closed : every (GhostNGram.checkLocal c58M c58S 2) c58tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209090) c58trl c58trr (by decide +kernel) c58trl_closed c58trr_closed
theorem c58t_closed : every (GhostNGram.checkLocal c58M c58S 2) c58t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 205) c58tl c58tr (by decide +kernel) c58tl_closed c58tr_closed
noncomputable def c58 : VerifiedNonhalting4 := ⟨c58M,
  GhostNGram.check_neverHalts c58M c58S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c58t_closed)⟩
noncomputable def c59M : Machine 4 := unpackMachine4 5824693077
noncomputable def c59tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3ccc3c3300ccc3333000cc30330000c03030cc0c0c330
noncomputable def c59tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcf0f0cc3cf30f03c3ccc0f00c3c000f3003c0c0f30c3c
noncomputable def c59tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258864) c59tlll c59tllr
noncomputable def c59tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c7333c3ccf3f33c30cf3c33cff0f0033cc0cf0333c
noncomputable def c59tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x300dcf3c4fcf1ff3c7ccf1033c70cf1333c43cf1
noncomputable def c59tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196849) c59tlrl c59tlrr
noncomputable def c59tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64572) c59tll c59tlr
noncomputable def c59trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33337c0cd033370ccd0033700cdccc34f30dfcc34c0cd
noncomputable def c59trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfcc083302ccc08f302ff33430020f3373ccd3f334f002
noncomputable def c59trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 249037) c59trll c59trlr
noncomputable def c59trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf00cffcc2c00ccc0330f30b3cc2cc308f0c2fc308fcc2
noncomputable def c59trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c30f3003fc00f30c3cccf3303cfc0f3c33cfccf3
noncomputable def c59trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196851) c59trrl c59trrr
noncomputable def c59tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12482) c59trl c59trr
noncomputable def c59t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13069) c59tl c59tr
noncomputable def c59S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c59t⟩
theorem c59tlll_closed : every (GhostNGram.checkLocal c59M c59S 2) c59tlll.values = true := by
  decide +kernel
theorem c59tllr_closed : every (GhostNGram.checkLocal c59M c59S 2) c59tllr.values = true := by
  decide +kernel
theorem c59tll_closed : every (GhostNGram.checkLocal c59M c59S 2) c59tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258864) c59tlll c59tllr (by decide +kernel) c59tlll_closed c59tllr_closed
theorem c59tlrl_closed : every (GhostNGram.checkLocal c59M c59S 2) c59tlrl.values = true := by
  decide +kernel
theorem c59tlrr_closed : every (GhostNGram.checkLocal c59M c59S 2) c59tlrr.values = true := by
  decide +kernel
theorem c59tlr_closed : every (GhostNGram.checkLocal c59M c59S 2) c59tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196849) c59tlrl c59tlrr (by decide +kernel) c59tlrl_closed c59tlrr_closed
theorem c59tl_closed : every (GhostNGram.checkLocal c59M c59S 2) c59tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64572) c59tll c59tlr (by decide +kernel) c59tll_closed c59tlr_closed
theorem c59trll_closed : every (GhostNGram.checkLocal c59M c59S 2) c59trll.values = true := by
  decide +kernel
theorem c59trlr_closed : every (GhostNGram.checkLocal c59M c59S 2) c59trlr.values = true := by
  decide +kernel
theorem c59trl_closed : every (GhostNGram.checkLocal c59M c59S 2) c59trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 249037) c59trll c59trlr (by decide +kernel) c59trll_closed c59trlr_closed
theorem c59trrl_closed : every (GhostNGram.checkLocal c59M c59S 2) c59trrl.values = true := by
  decide +kernel
theorem c59trrr_closed : every (GhostNGram.checkLocal c59M c59S 2) c59trrr.values = true := by
  decide +kernel
theorem c59trr_closed : every (GhostNGram.checkLocal c59M c59S 2) c59trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196851) c59trrl c59trrr (by decide +kernel) c59trrl_closed c59trrr_closed
theorem c59tr_closed : every (GhostNGram.checkLocal c59M c59S 2) c59tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12482) c59trl c59trr (by decide +kernel) c59trl_closed c59trr_closed
theorem c59t_closed : every (GhostNGram.checkLocal c59M c59S 2) c59t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13069) c59tl c59tr (by decide +kernel) c59tl_closed c59tr_closed
noncomputable def c59 : VerifiedNonhalting4 := ⟨c59M,
  GhostNGram.check_neverHalts c59M c59S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c59t_closed)⟩
noncomputable def c60M : Machine 4 := unpackMachine4 8384693077
noncomputable def c60tll : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 13 0x8caa96318cbc8046596318cbc88caa90318cbc88caa90000cbc8046590018cbc8046590318cbc8000000000a8940000075dca89400000bbaee18000000000001800464700000180000001eaee18000000d5dca894
noncomputable def c60tlr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 12 0x51eaee50d0023200003d1d00000d5dc3281000050000050d00005bbaee50d046550007a4dc000000000328100232632eecd4000110007abc800232032eecd404655632ee4dc0000075dc3281
noncomputable def c60tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 74678463432) c60tll c60tlr
noncomputable def c60trl : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 12 0x46590319793a8caa96319793a000111eaee92a046590019793a8caa90319793a0023263197765000110000092a0000000f5774504655631977250000065dd7745002320319776500011bbaee92a
noncomputable def c60trr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 12 0x955326318c65f8cb326318c65f8cb320018c65f955320318c65f8cb320318c65f0023200f57abb8cb320000c65f955320000060f8caa90000396a00232000003830023265dd7abb955320018c65f
noncomputable def c60tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 77349728647482) c60trl c60trr
noncomputable def c60t : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 77330887833381) c60tl c60tr
noncomputable def c60S : GhostNGram.Certificate 4 := ⟨(unpackWindows 15 4 5 0x7a00f5765dd76319703197001971eaeebbaee632ee6318c0318c0018c0000c0000300000), (unpackWindows 6 4 5 0x46590465500232000118caa900000), c60t⟩
theorem c60tll_closed : every (GhostNGram.checkLocal c60M c60S 3) c60tll.values = true := by
  decide +kernel
theorem c60tlr_closed : every (GhostNGram.checkLocal c60M c60S 3) c60tlr.values = true := by
  decide +kernel
theorem c60tl_closed : every (GhostNGram.checkLocal c60M c60S 3) c60tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 74678463432) c60tll c60tlr (by decide +kernel) c60tll_closed c60tlr_closed
theorem c60trl_closed : every (GhostNGram.checkLocal c60M c60S 3) c60trl.values = true := by
  decide +kernel
theorem c60trr_closed : every (GhostNGram.checkLocal c60M c60S 3) c60trr.values = true := by
  decide +kernel
theorem c60tr_closed : every (GhostNGram.checkLocal c60M c60S 3) c60tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 77349728647482) c60trl c60trr (by decide +kernel) c60trl_closed c60trr_closed
theorem c60t_closed : every (GhostNGram.checkLocal c60M c60S 3) c60t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 77330887833381) c60tl c60tr (by decide +kernel) c60tl_closed c60tr_closed
noncomputable def c60 : VerifiedNonhalting4 := ⟨c60M,
  GhostNGram.check_neverHalts c60M c60S 3
    (ghost_check_of_parts _ _ _ (by decide +kernel) c60t_closed)⟩
noncomputable def c61M : Machine 4 := unpackMachine4 9664693077
noncomputable def c61tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf0f330fccc03330000c3303000cc33330
noncomputable def c61tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf0cf0033c30cf0fc3c3c0f3f03c030f3fc3c
noncomputable def c61tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208956) c61tlll c61tllr
noncomputable def c61tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf0c4f031fc0c43031cccf0f33cfccf33031
noncomputable def c61tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xff3c7f0f1033c7f3313f0c7fc313ccc400f1
noncomputable def c61tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212017) c61tlrl c61tlrr
noncomputable def c61tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13116) c61tll c61tlr
noncomputable def c61trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf33340ccd33334c0cdfc034330dfcc37c0cd
noncomputable def c61trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfcc0bf0020cc083002cf334fccdff334f002
noncomputable def c61trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15565) c61trll c61trlr
noncomputable def c61trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x300ccfcc2ff3083cc2cc308f0c2fc30b3cc2
noncomputable def c61trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf0c3fc00f30c3fccf3303cfc0f3333ccc00f
noncomputable def c61trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245811) c61trrl c61trrr
noncomputable def c61tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12482) c61trl c61trr
noncomputable def c61t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12301) c61tl c61tr
noncomputable def c61S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 7 3 2 0x3f3f30fc300), c61t⟩
theorem c61tlll_closed : every (GhostNGram.checkLocal c61M c61S 2) c61tlll.values = true := by
  decide +kernel
theorem c61tllr_closed : every (GhostNGram.checkLocal c61M c61S 2) c61tllr.values = true := by
  decide +kernel
theorem c61tll_closed : every (GhostNGram.checkLocal c61M c61S 2) c61tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208956) c61tlll c61tllr (by decide +kernel) c61tlll_closed c61tllr_closed
theorem c61tlrl_closed : every (GhostNGram.checkLocal c61M c61S 2) c61tlrl.values = true := by
  decide +kernel
theorem c61tlrr_closed : every (GhostNGram.checkLocal c61M c61S 2) c61tlrr.values = true := by
  decide +kernel
theorem c61tlr_closed : every (GhostNGram.checkLocal c61M c61S 2) c61tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212017) c61tlrl c61tlrr (by decide +kernel) c61tlrl_closed c61tlrr_closed
theorem c61tl_closed : every (GhostNGram.checkLocal c61M c61S 2) c61tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13116) c61tll c61tlr (by decide +kernel) c61tll_closed c61tlr_closed
theorem c61trll_closed : every (GhostNGram.checkLocal c61M c61S 2) c61trll.values = true := by
  decide +kernel
theorem c61trlr_closed : every (GhostNGram.checkLocal c61M c61S 2) c61trlr.values = true := by
  decide +kernel
theorem c61trl_closed : every (GhostNGram.checkLocal c61M c61S 2) c61trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15565) c61trll c61trlr (by decide +kernel) c61trll_closed c61trlr_closed
theorem c61trrl_closed : every (GhostNGram.checkLocal c61M c61S 2) c61trrl.values = true := by
  decide +kernel
theorem c61trrr_closed : every (GhostNGram.checkLocal c61M c61S 2) c61trrr.values = true := by
  decide +kernel
theorem c61trr_closed : every (GhostNGram.checkLocal c61M c61S 2) c61trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245811) c61trrl c61trrr (by decide +kernel) c61trrl_closed c61trrr_closed
theorem c61tr_closed : every (GhostNGram.checkLocal c61M c61S 2) c61tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12482) c61trl c61trr (by decide +kernel) c61trl_closed c61trr_closed
theorem c61t_closed : every (GhostNGram.checkLocal c61M c61S 2) c61t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12301) c61tl c61tr (by decide +kernel) c61tl_closed c61tr_closed
noncomputable def c61 : VerifiedNonhalting4 := ⟨c61M,
  GhostNGram.check_neverHalts c61M c61S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c61t_closed)⟩
noncomputable def c62M : Machine 4 := unpackMachine4 10944693077
noncomputable def c62tll : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 13 0x1eb43d75707add75d5c108e7a256c00d9e86d0108c33a56c7ad003d5c0000020d14000508345324c0003000000000c0101c0003000006d40c00034339b40
noncomputable def c62tlr : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 12 0x9720037134d41c9e8853500033874000e6d435000a1b50d400140c50100500020363943727c88e5d5c9de0d427aa18c0000031404015b5080d
noncomputable def c62tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 70990112632) c62tll c62tlr
noncomputable def c62trl : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 12 0x42172762aa395cb9ec28e500ac969085cb9e628e5727c28803400102200d6d4408a17b5d5cb585e0f572d65783d5cb595ed7572d639400d63a
noncomputable def c62trr : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 12 0x85ed5cb6ee57b572dbb970d5cba7e178372dbb95e0dcb6ee160372e9f9700dcba7cd40e6e353956000283e5c800132b350a1b8d4e163572e9f
noncomputable def c62tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 56908318467) c62trl c62trr
noncomputable def c62t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 71098296981) c62tl c62tr
noncomputable def c62S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 2 6 0xd750f59e8727d5c0dca1b39b6d40ce003000), (unpackWindows 9 2 6 0x9728e542342195e85e35000d000), c62t⟩
theorem c62tll_closed : every (GhostNGram.checkLocal c62M c62S 1) c62tll.values = true := by
  decide +kernel
theorem c62tlr_closed : every (GhostNGram.checkLocal c62M c62S 1) c62tlr.values = true := by
  decide +kernel
theorem c62tl_closed : every (GhostNGram.checkLocal c62M c62S 1) c62tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 70990112632) c62tll c62tlr (by decide +kernel) c62tll_closed c62tlr_closed
theorem c62trl_closed : every (GhostNGram.checkLocal c62M c62S 1) c62trl.values = true := by
  decide +kernel
theorem c62trr_closed : every (GhostNGram.checkLocal c62M c62S 1) c62trr.values = true := by
  decide +kernel
theorem c62tr_closed : every (GhostNGram.checkLocal c62M c62S 1) c62tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 56908318467) c62trl c62trr (by decide +kernel) c62trl_closed c62trr_closed
theorem c62t_closed : every (GhostNGram.checkLocal c62M c62S 1) c62t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 71098296981) c62tl c62tr (by decide +kernel) c62tl_closed c62tr_closed
noncomputable def c62 : VerifiedNonhalting4 := ⟨c62M,
  GhostNGram.check_neverHalts c62M c62S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c62t_closed)⟩
noncomputable def c63M : Machine 4 := unpackMachine4 12224693077
noncomputable def c63tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc3c00cf0003c3ccc3f330cc0f003300ccc0f030000c33030fc0c33330
noncomputable def c63tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf0cd0333430cd30337c0cdcc3340cf10c037333cf0cf0333c003c4330d
noncomputable def c63tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49980) c63tll c63tlr
noncomputable def c63trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33cc23f308f0c20c30b30c20f30830023c00b3ccdf33343ccd3f3343302
noncomputable def c63trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc30ff0c3cc00f303ccccf3f003c3c33cf0cf3033f00cc30333c0ccfc33
noncomputable def c63tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49203) c63trl c63trr
noncomputable def c63t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52429) c63tl c63tr
noncomputable def c63S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 6 3 2 0x3f30fc300), c63t⟩
theorem c63tll_closed : every (GhostNGram.checkLocal c63M c63S 2) c63tll.values = true := by
  decide +kernel
theorem c63tlr_closed : every (GhostNGram.checkLocal c63M c63S 2) c63tlr.values = true := by
  decide +kernel
theorem c63tl_closed : every (GhostNGram.checkLocal c63M c63S 2) c63tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49980) c63tll c63tlr (by decide +kernel) c63tll_closed c63tlr_closed
theorem c63trl_closed : every (GhostNGram.checkLocal c63M c63S 2) c63trl.values = true := by
  decide +kernel
theorem c63trr_closed : every (GhostNGram.checkLocal c63M c63S 2) c63trr.values = true := by
  decide +kernel
theorem c63tr_closed : every (GhostNGram.checkLocal c63M c63S 2) c63tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49203) c63trl c63trr (by decide +kernel) c63trl_closed c63trr_closed
theorem c63t_closed : every (GhostNGram.checkLocal c63M c63S 2) c63t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52429) c63tl c63tr (by decide +kernel) c63tl_closed c63tr_closed
noncomputable def c63 : VerifiedNonhalting4 := ⟨c63M,
  GhostNGram.check_neverHalts c63M c63S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c63t_closed)⟩
noncomputable def c64M : Machine 4 := unpackMachine4 14784693077
noncomputable def c64tlll : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 8 0xe65ca894000000000a89400000765ca89400000cbb2e18000000000001800468700000180ba68d00000180000001f32e180
noncomputable def c64tllr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 8 0x2341fb2eddc8d2e99ce7ecd00469b9ce7ecd08d2e91ce7ecd0000110007ccd08d2e90007ecd00469b00e7ecd00469b1ce7ecd0
noncomputable def c64tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 75693747408) c64tlll c64tllr
noncomputable def c64tlrl : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 8 0xba68d1ce739f8ba68d00e739f8a6e8d00e739f8ba68d000739f8046979fb2e4e4046970007c4e4a6e8d000039f8a6e8d000739f8
noncomputable def c64tlrr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 8 0x51f32e50d000050000050d00005cbb2e50d00000765c3281ba68d9ce739f8a6e8d9ce739f8000000000328100000e65c3281
noncomputable def c64tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 2936302121466360) c64tlrl c64tlrr
noncomputable def c64tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 2425040858588) c64tll c64tlr
noncomputable def c64trll : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 8 0x8d3741ce73f358d37400e73f35a5d341ce73f358d37400073f350469700fd9725046979cfd9725a5d3400003f35a5d3400e73f35
noncomputable def c64trlr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 8 0x111f32ea2a0001100000a2a00011cbb2ea2a002341cfd976d8d3749ce73f3500000f65d97450000000f99745002349cfd976d
noncomputable def c64trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 2917230319189813) c64trll c64trlr
noncomputable def c64trr : GhostNGram.LocalTree 4 := unpackTree4 4 5 5 16 0x8d3749ce7e6e78d3741ce7e6e7a5d349ce7e6e78d37400e7e6e78d3740007e6e7a5d3400e7e6e7a5d341ce7e6e700234f65d9bbb0023400000383a5d340000068f0469b9cfd9a3a8d2e91cfd9a3a0469b1cfd9a3a8d2e99cfd9a3a8d2e900003a720023400f99bbb
noncomputable def c64tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 77631550495290) c64trl c64trr
noncomputable def c64t : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 2422361570845) c64tl c64tr
noncomputable def c64S : GhostNGram.Certificate 4 := ⟨(unpackWindows 19 4 5 0x9ce7e1ce7e00e7e0007e0007c9cfd91cfd900fd900f99f65d99ce731ce7300e73000739fb2e1f32ecbb2e0000300000), (unpackWindows 8 4 5 0x469b046978d37400234a5d34000118d2e900000), c64t⟩
theorem c64tlll_closed : every (GhostNGram.checkLocal c64M c64S 3) c64tlll.values = true := by
  decide +kernel
theorem c64tllr_closed : every (GhostNGram.checkLocal c64M c64S 3) c64tllr.values = true := by
  decide +kernel
theorem c64tll_closed : every (GhostNGram.checkLocal c64M c64S 3) c64tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 75693747408) c64tlll c64tllr (by decide +kernel) c64tlll_closed c64tllr_closed
theorem c64tlrl_closed : every (GhostNGram.checkLocal c64M c64S 3) c64tlrl.values = true := by
  decide +kernel
theorem c64tlrr_closed : every (GhostNGram.checkLocal c64M c64S 3) c64tlrr.values = true := by
  decide +kernel
theorem c64tlr_closed : every (GhostNGram.checkLocal c64M c64S 3) c64tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 2936302121466360) c64tlrl c64tlrr (by decide +kernel) c64tlrl_closed c64tlrr_closed
theorem c64tl_closed : every (GhostNGram.checkLocal c64M c64S 3) c64tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 2425040858588) c64tll c64tlr (by decide +kernel) c64tll_closed c64tlr_closed
theorem c64trll_closed : every (GhostNGram.checkLocal c64M c64S 3) c64trll.values = true := by
  decide +kernel
theorem c64trlr_closed : every (GhostNGram.checkLocal c64M c64S 3) c64trlr.values = true := by
  decide +kernel
theorem c64trl_closed : every (GhostNGram.checkLocal c64M c64S 3) c64trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 2917230319189813) c64trll c64trlr (by decide +kernel) c64trll_closed c64trlr_closed
theorem c64trr_closed : every (GhostNGram.checkLocal c64M c64S 3) c64trr.values = true := by
  decide +kernel
theorem c64tr_closed : every (GhostNGram.checkLocal c64M c64S 3) c64tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 77631550495290) c64trl c64trr (by decide +kernel) c64trl_closed c64trr_closed
theorem c64t_closed : every (GhostNGram.checkLocal c64M c64S 3) c64t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 2422361570845) c64tl c64tr (by decide +kernel) c64tl_closed c64tr_closed
noncomputable def c64 : VerifiedNonhalting4 := ⟨c64M,
  GhostNGram.check_neverHalts c64M c64S 3
    (ghost_check_of_parts _ _ _ (by decide +kernel) c64t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part158
