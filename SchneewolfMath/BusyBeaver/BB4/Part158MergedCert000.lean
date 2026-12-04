import SchneewolfMath.BusyBeaver.BB4Partition

set_option Elab.async false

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

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part158
noncomputable def c65M : Machine 4 := unpackMachine4 16064693077
noncomputable def c65tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xc33ccf0f0033c030f0303ccc0f03c3cfccc333303ccc00330000c330300ccc0003c
noncomputable def c65tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xf30d3c034330dcf3c730f1033c4300dfc0c730313c0c4f33c0ccf3333cfccf000f1
noncomputable def c65tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246588) c65tll c65tlr
noncomputable def c65trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xf0c20c30b30c20cc0830023c008f3023f3343ccdcf334cccdf03340ccdf3337fccd
noncomputable def c65trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x30cffc33f300fcccf3f33cfc03f303ccc033f00ccfcc20f30b3cc2ff30bc0f3
noncomputable def c65tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258242) c65trl c65trr
noncomputable def c65t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49357) c65tl c65tr
noncomputable def c65S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 7 3 2 0x3f3f30fc300), c65t⟩
theorem c65tll_closed : every (GhostNGram.checkLocal c65M c65S 2) c65tll.values = true := by
  decide +kernel
theorem c65tlr_closed : every (GhostNGram.checkLocal c65M c65S 2) c65tlr.values = true := by
  decide +kernel
theorem c65tl_closed : every (GhostNGram.checkLocal c65M c65S 2) c65tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246588) c65tll c65tlr (by decide +kernel) c65tll_closed c65tlr_closed
theorem c65trl_closed : every (GhostNGram.checkLocal c65M c65S 2) c65trl.values = true := by
  decide +kernel
theorem c65trr_closed : every (GhostNGram.checkLocal c65M c65S 2) c65trr.values = true := by
  decide +kernel
theorem c65tr_closed : every (GhostNGram.checkLocal c65M c65S 2) c65tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258242) c65trl c65trr (by decide +kernel) c65trl_closed c65trr_closed
theorem c65t_closed : every (GhostNGram.checkLocal c65M c65S 2) c65t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49357) c65tl c65tr (by decide +kernel) c65tl_closed c65tr_closed
noncomputable def c65 : VerifiedNonhalting4 := ⟨c65M,
  GhostNGram.check_neverHalts c65M c65S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c65t_closed)⟩
noncomputable def c66M : Machine 4 := unpackMachine4 17344693077
noncomputable def c66tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcf0003ccc0f00c3c0ccc33330000c3303000cc0f330
noncomputable def c66tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33334c0cdf03340ccd033c4300df0cf3333c003c4330d
noncomputable def c66tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49980) c66tll c66tlr
noncomputable def c66trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf30830c2cc308f0c2cc008f0020f3373ccd0c0083302
noncomputable def c66trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c33f300ffc03f30cfcc0f33f308c033f00ccccf3
noncomputable def c66tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212162) c66trl c66trr
noncomputable def c66t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 249037) c66tl c66tr
noncomputable def c66S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 6 3 2 0x3f30fc300), c66t⟩
theorem c66tll_closed : every (GhostNGram.checkLocal c66M c66S 2) c66tll.values = true := by
  decide +kernel
theorem c66tlr_closed : every (GhostNGram.checkLocal c66M c66S 2) c66tlr.values = true := by
  decide +kernel
theorem c66tl_closed : every (GhostNGram.checkLocal c66M c66S 2) c66tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49980) c66tll c66tlr (by decide +kernel) c66tll_closed c66tlr_closed
theorem c66trl_closed : every (GhostNGram.checkLocal c66M c66S 2) c66trl.values = true := by
  decide +kernel
theorem c66trr_closed : every (GhostNGram.checkLocal c66M c66S 2) c66trr.values = true := by
  decide +kernel
theorem c66tr_closed : every (GhostNGram.checkLocal c66M c66S 2) c66tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212162) c66trl c66trr (by decide +kernel) c66trl_closed c66trr_closed
theorem c66t_closed : every (GhostNGram.checkLocal c66M c66S 2) c66t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 249037) c66tl c66tr (by decide +kernel) c66tl_closed c66tr_closed
noncomputable def c66 : VerifiedNonhalting4 := ⟨c66M,
  GhostNGram.check_neverHalts c66M c66S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c66t_closed)⟩
noncomputable def c67M : Machine 4 := unpackMachine4 18624693077
noncomputable def c67tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcf0c33c3c0f0003ccc0f00c3c3ccc03330cccc0f030000c3303000cc3f330
noncomputable def c67tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x330cd03337c0cd0cc34c0cd0c33400f1033c4f33c0ccf3333cfccf0300d
noncomputable def c67tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246588) c67tll c67tlr
noncomputable def c67trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xfc3083cc2cc30833020c308f0c23c00bfccd0c00b3ccdf33343ccd3f337f002
noncomputable def c67trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc33ff0cfcc03f333cf3cf3f00ff3033303ccc0333f30bfcc2f00cf30f3
noncomputable def c67tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212162) c67trl c67trr
noncomputable def c67t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52429) c67tl c67tr
noncomputable def c67S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 7 3 2 0x3f3f30fc300), c67t⟩
theorem c67tll_closed : every (GhostNGram.checkLocal c67M c67S 2) c67tll.values = true := by
  decide +kernel
theorem c67tlr_closed : every (GhostNGram.checkLocal c67M c67S 2) c67tlr.values = true := by
  decide +kernel
theorem c67tl_closed : every (GhostNGram.checkLocal c67M c67S 2) c67tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246588) c67tll c67tlr (by decide +kernel) c67tll_closed c67tlr_closed
theorem c67trl_closed : every (GhostNGram.checkLocal c67M c67S 2) c67trl.values = true := by
  decide +kernel
theorem c67trr_closed : every (GhostNGram.checkLocal c67M c67S 2) c67trr.values = true := by
  decide +kernel
theorem c67tr_closed : every (GhostNGram.checkLocal c67M c67S 2) c67tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212162) c67trl c67trr (by decide +kernel) c67trl_closed c67trr_closed
theorem c67t_closed : every (GhostNGram.checkLocal c67M c67S 2) c67t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52429) c67tl c67tr (by decide +kernel) c67tl_closed c67tr_closed
noncomputable def c67 : VerifiedNonhalting4 := ⟨c67M,
  GhostNGram.check_neverHalts c67M c67S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c67t_closed)⟩
noncomputable def c68M : Machine 4 := unpackMachine4 21184693077
noncomputable def c68tll : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 13 0x8caa96b5adbc8046596b5adbc88caa9035adbc88caa90000dbc804659001adbc804659035adbc8000000000a8940000075dca89400000bbaee18000000000001800464700000180000001eaee18000000d5dca894
noncomputable def c68tlr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 12 0x51eaee50d0023200003d1d00000d5dc3281000050000050d00005bbaee50d046550007a4dc0000000003281002326b6eecd4000110007abc800232036eecd4046556b6ee4dc0000075dc3281
noncomputable def c68tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 74816875464) c68tll c68tlr
noncomputable def c68trl : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 12 0x4659035b793a8caa96b5b793a000111eaee92a04659001b793a8caa9035b793a002326b5b7765000110000092a0000000f57745046556b5b7725000006ddd774500232035b776500011bbaee92a
noncomputable def c68trr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 12 0x955326b5ad6df8cb326b5ad6df8cb32001ad6df95532035ad6df8cb32035ad6df0023200f57abb8cb320000d6df955320000068f8caa90000396a0023200000383002326ddd7abb95532001ad6df
noncomputable def c68tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 77349867190586) c68trl c68trr
noncomputable def c68t : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 77330887964453) c68tl c68tr
noncomputable def c68S : GhostNGram.Certificate 4 := ⟨(unpackWindows 15 4 5 0x7a00f576ddd76b5b7035b7001b71eaeebbaee6b6ee6b5ad035ad001ad0000d0000300000), (unpackWindows 6 4 5 0x46590465500232000118caa900000), c68t⟩
theorem c68tll_closed : every (GhostNGram.checkLocal c68M c68S 3) c68tll.values = true := by
  decide +kernel
theorem c68tlr_closed : every (GhostNGram.checkLocal c68M c68S 3) c68tlr.values = true := by
  decide +kernel
theorem c68tl_closed : every (GhostNGram.checkLocal c68M c68S 3) c68tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 74816875464) c68tll c68tlr (by decide +kernel) c68tll_closed c68tlr_closed
theorem c68trl_closed : every (GhostNGram.checkLocal c68M c68S 3) c68trl.values = true := by
  decide +kernel
theorem c68trr_closed : every (GhostNGram.checkLocal c68M c68S 3) c68trr.values = true := by
  decide +kernel
theorem c68tr_closed : every (GhostNGram.checkLocal c68M c68S 3) c68tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 77349867190586) c68trl c68trr (by decide +kernel) c68trl_closed c68trr_closed
theorem c68t_closed : every (GhostNGram.checkLocal c68M c68S 3) c68t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 77330887964453) c68tl c68tr (by decide +kernel) c68tl_closed c68tr_closed
noncomputable def c68 : VerifiedNonhalting4 := ⟨c68M,
  GhostNGram.check_neverHalts c68M c68S 3
    (ghost_check_of_parts _ _ _ (by decide +kernel) c68t_closed)⟩
noncomputable def c69M : Machine 4 := unpackMachine4 22464693077
noncomputable def c69tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x303c3ccc3f330000f03330000c3303000cc33330
noncomputable def c69tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcf0fc3cff0f03c3c3c0f3f03c030f33c3c
noncomputable def c69tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208956) c69tlll c69tllr
noncomputable def c69tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcc3c400f10c3c4f33cf0cf0333ccccf3f33c
noncomputable def c69tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c037fcf10c0373cf1fc3c40cf10f3c4fcf1
noncomputable def c69tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61681) c69tlrl c69tlrr
noncomputable def c69tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49980) c69tll c69tlr
noncomputable def c69trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3ccd03334cccdf3334c0cd0cc34f30dfcc37c0cd
noncomputable def c69trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfcc0833023cc08f0023f337fccd0c00bf002
noncomputable def c69trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212173) c69trll c69trlr
noncomputable def c69trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x300ccfcc2ff3083cc2cc308f0c2fc30b3cc2
noncomputable def c69trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf0cffc03f30cffccf3303cfc0f3333ccc03f
noncomputable def c69trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245811) c69trrl c69trrr
noncomputable def c69tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12482) c69trl c69trr
noncomputable def c69t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258061) c69tl c69tr
noncomputable def c69S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 7 3 2 0x3f3f30fc300), c69t⟩
theorem c69tlll_closed : every (GhostNGram.checkLocal c69M c69S 2) c69tlll.values = true := by
  decide +kernel
theorem c69tllr_closed : every (GhostNGram.checkLocal c69M c69S 2) c69tllr.values = true := by
  decide +kernel
theorem c69tll_closed : every (GhostNGram.checkLocal c69M c69S 2) c69tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208956) c69tlll c69tllr (by decide +kernel) c69tlll_closed c69tllr_closed
theorem c69tlrl_closed : every (GhostNGram.checkLocal c69M c69S 2) c69tlrl.values = true := by
  decide +kernel
theorem c69tlrr_closed : every (GhostNGram.checkLocal c69M c69S 2) c69tlrr.values = true := by
  decide +kernel
theorem c69tlr_closed : every (GhostNGram.checkLocal c69M c69S 2) c69tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61681) c69tlrl c69tlrr (by decide +kernel) c69tlrl_closed c69tlrr_closed
theorem c69tl_closed : every (GhostNGram.checkLocal c69M c69S 2) c69tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49980) c69tll c69tlr (by decide +kernel) c69tll_closed c69tlr_closed
theorem c69trll_closed : every (GhostNGram.checkLocal c69M c69S 2) c69trll.values = true := by
  decide +kernel
theorem c69trlr_closed : every (GhostNGram.checkLocal c69M c69S 2) c69trlr.values = true := by
  decide +kernel
theorem c69trl_closed : every (GhostNGram.checkLocal c69M c69S 2) c69trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212173) c69trll c69trlr (by decide +kernel) c69trll_closed c69trlr_closed
theorem c69trrl_closed : every (GhostNGram.checkLocal c69M c69S 2) c69trrl.values = true := by
  decide +kernel
theorem c69trrr_closed : every (GhostNGram.checkLocal c69M c69S 2) c69trrr.values = true := by
  decide +kernel
theorem c69trr_closed : every (GhostNGram.checkLocal c69M c69S 2) c69trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245811) c69trrl c69trrr (by decide +kernel) c69trrl_closed c69trrr_closed
theorem c69tr_closed : every (GhostNGram.checkLocal c69M c69S 2) c69tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12482) c69trl c69trr (by decide +kernel) c69trl_closed c69trr_closed
theorem c69t_closed : every (GhostNGram.checkLocal c69M c69S 2) c69t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258061) c69tl c69tr (by decide +kernel) c69tl_closed c69tr_closed
noncomputable def c69 : VerifiedNonhalting4 := ⟨c69M,
  GhostNGram.check_neverHalts c69M c69S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c69t_closed)⟩
noncomputable def c70M : Machine 4 := unpackMachine4 23744693077
noncomputable def c70tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcf0003ccc0f00c3c0ccc33330000c3303000cc0f330
noncomputable def c70tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xccd0cc34c0cdf03340cf1f0cf3333c003c4300d
noncomputable def c70tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49980) c70tll c70tlr
noncomputable def c70trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf30830c2cc308f0c20c008f002f33343ccdcf3343302
noncomputable def c70trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c33f300ffc03f30cfcc0f33f308c033f00ccccf3
noncomputable def c70tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212162) c70trl c70trr
noncomputable def c70t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52429) c70tl c70tr
noncomputable def c70S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 6 3 2 0x3f30fc300), c70t⟩
theorem c70tll_closed : every (GhostNGram.checkLocal c70M c70S 2) c70tll.values = true := by
  decide +kernel
theorem c70tlr_closed : every (GhostNGram.checkLocal c70M c70S 2) c70tlr.values = true := by
  decide +kernel
theorem c70tl_closed : every (GhostNGram.checkLocal c70M c70S 2) c70tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49980) c70tll c70tlr (by decide +kernel) c70tll_closed c70tlr_closed
theorem c70trl_closed : every (GhostNGram.checkLocal c70M c70S 2) c70trl.values = true := by
  decide +kernel
theorem c70trr_closed : every (GhostNGram.checkLocal c70M c70S 2) c70trr.values = true := by
  decide +kernel
theorem c70tr_closed : every (GhostNGram.checkLocal c70M c70S 2) c70tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212162) c70trl c70trr (by decide +kernel) c70trl_closed c70trr_closed
theorem c70t_closed : every (GhostNGram.checkLocal c70M c70S 2) c70t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52429) c70tl c70tr (by decide +kernel) c70tl_closed c70tr_closed
noncomputable def c70 : VerifiedNonhalting4 := ⟨c70M,
  GhostNGram.check_neverHalts c70M c70S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c70t_closed)⟩
noncomputable def c71M : Machine 4 := unpackMachine4 25024693077
noncomputable def c71tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3c33c00cf0c33cfc0f3303c3c0f00c3cfccc333303ccc00330000c330300ccc0003c
noncomputable def c71tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf3373ccd33337c0cd03337cccd0cc340cf10c037f33ccccf0f33c003c4c0cd
noncomputable def c71tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13116) c71tll c71tlr
noncomputable def c71trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xff308c033cf30bf0c20f308fcc2cc30833020c308f002ff3343002fc008f0c2
noncomputable def c71trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x30cffc33f300fcfcf3ff3cfc03f0f3cff0f3333cf30f3303cc30f33c3cf3cf3
noncomputable def c71tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245811) c71trl c71trr
noncomputable def c71t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64717) c71tl c71tr
noncomputable def c71S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 7 3 2 0x3f3f30fc300), c71t⟩
theorem c71tll_closed : every (GhostNGram.checkLocal c71M c71S 2) c71tll.values = true := by
  decide +kernel
theorem c71tlr_closed : every (GhostNGram.checkLocal c71M c71S 2) c71tlr.values = true := by
  decide +kernel
theorem c71tl_closed : every (GhostNGram.checkLocal c71M c71S 2) c71tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13116) c71tll c71tlr (by decide +kernel) c71tll_closed c71tlr_closed
theorem c71trl_closed : every (GhostNGram.checkLocal c71M c71S 2) c71trl.values = true := by
  decide +kernel
theorem c71trr_closed : every (GhostNGram.checkLocal c71M c71S 2) c71trr.values = true := by
  decide +kernel
theorem c71tr_closed : every (GhostNGram.checkLocal c71M c71S 2) c71tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245811) c71trl c71trr (by decide +kernel) c71trl_closed c71trr_closed
theorem c71t_closed : every (GhostNGram.checkLocal c71M c71S 2) c71t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64717) c71tl c71tr (by decide +kernel) c71tl_closed c71tr_closed
noncomputable def c71 : VerifiedNonhalting4 := ⟨c71M,
  GhostNGram.check_neverHalts c71M c71S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c71t_closed)⟩
noncomputable def c72M : Machine 4 := unpackMachine4 1024693077
noncomputable def c72t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33f3cccf0f33c083cd300b033303403c03c4cf000c03303fc0f0d
noncomputable def c72S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c72t⟩
theorem c72t_closed : every (GhostNGram.checkLocal c72M c72S 1) c72t.values = true := by
  decide +kernel
noncomputable def c72 : VerifiedNonhalting4 := ⟨c72M,
  GhostNGram.check_neverHalts c72M c72S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c72t_closed)⟩
noncomputable def c73M : Machine 4 := unpackMachine4 15232693077
noncomputable def c73tll : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 13 0xd6b7aa9846a10d6be70035fc27686a976c7d8003435a76835a7eaa610000020d140005083451a3c0003000000000c0322c0003000009d40c0189400dd48
noncomputable def c73tlr : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 12 0xbf200348b400169d435000503140401400080d0059d420361bc34b7c886f76c7f41895d75db06250dd76c3494375db0d2575d76c000000c501
noncomputable def c73tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 113917046684) c73tll c73tlr
noncomputable def c73trl : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 12 0xd9e3690a1bc00f25a00d000408803675102200d0076908d6ac7f0a56a1b1faaf6961d76c9535a00358f6960376c95bf475db255a852deabd
noncomputable def c73trr : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 12 0x35ac27863e96034a5dfa5876c95fefd1db257f35a5a7863cd68000f1f3505a78d4cd400007036a94b762aa1bec7f4c2bf20002c3cd4309e353
noncomputable def c73tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 114467264682) c73trl c73trr
noncomputable def c73t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 50975797) c73tl c73tr
noncomputable def c73S : GhostNGram.Certificate 4 := ⟨(unpackWindows 13 2 6 0x4b77f076cc275a7b1f75d0dd0d69d40d2003000), (unpackWindows 9 2 6 0xbf4bf286f6a96a135aa5800d000), c73t⟩
theorem c73tll_closed : every (GhostNGram.checkLocal c73M c73S 1) c73tll.values = true := by
  decide +kernel
theorem c73tlr_closed : every (GhostNGram.checkLocal c73M c73S 1) c73tlr.values = true := by
  decide +kernel
theorem c73tl_closed : every (GhostNGram.checkLocal c73M c73S 1) c73tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 113917046684) c73tll c73tlr (by decide +kernel) c73tll_closed c73tlr_closed
theorem c73trl_closed : every (GhostNGram.checkLocal c73M c73S 1) c73trl.values = true := by
  decide +kernel
theorem c73trr_closed : every (GhostNGram.checkLocal c73M c73S 1) c73trr.values = true := by
  decide +kernel
theorem c73tr_closed : every (GhostNGram.checkLocal c73M c73S 1) c73tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 114467264682) c73trl c73trr (by decide +kernel) c73trl_closed c73trr_closed
theorem c73t_closed : every (GhostNGram.checkLocal c73M c73S 1) c73t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 50975797) c73tl c73tr (by decide +kernel) c73tl_closed c73tr_closed
noncomputable def c73 : VerifiedNonhalting4 := ⟨c73M,
  GhostNGram.check_neverHalts c73M c73S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c73t_closed)⟩
noncomputable def c74M : Machine 4 := unpackMachine4 11456693077
noncomputable def c74t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f30f3f03303cccf33034c0200c003c03c4302
noncomputable def c74S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c74t⟩
theorem c74t_closed : every (GhostNGram.checkLocal c74M c74S 1) c74t.values = true := by
  decide +kernel
noncomputable def c74 : VerifiedNonhalting4 := ⟨c74M,
  GhostNGram.check_neverHalts c74M c74S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c74t_closed)⟩
noncomputable def c75M : Machine 4 := unpackMachine4 21696693077
noncomputable def c75tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf34fcd3c343f13034ccd0cf0ff000f0cf000c03300fc00f1
noncomputable def c75tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfff3ffccfcff3c0ff0ff33cf333c3ccfc23c08cc2c0cf3f3
noncomputable def c75t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c75tl c75tr
noncomputable def c75S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c75t⟩
theorem c75tl_closed : every (GhostNGram.checkLocal c75M c75S 1) c75tl.values = true := by
  decide +kernel
theorem c75tr_closed : every (GhostNGram.checkLocal c75M c75S 1) c75tr.values = true := by
  decide +kernel
theorem c75t_closed : every (GhostNGram.checkLocal c75M c75S 1) c75t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c75tl c75tr (by decide +kernel) c75tl_closed c75tr_closed
noncomputable def c75 : VerifiedNonhalting4 := ⟨c75M,
  GhostNGram.check_neverHalts c75M c75S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c75t_closed)⟩
noncomputable def c76M : Machine 4 := unpackMachine4 24256693077
noncomputable def c76t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfff03333cc0ff3034c0200c003c03c43c2
noncomputable def c76S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c76t⟩
theorem c76t_closed : every (GhostNGram.checkLocal c76M c76S 1) c76t.values = true := by
  decide +kernel
noncomputable def c76 : VerifiedNonhalting4 := ⟨c76M,
  GhostNGram.check_neverHalts c76M c76S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c76t_closed)⟩
noncomputable def c77M : Machine 4 := unpackMachine4 718133077
noncomputable def c77tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c4ff000f0f3000c0c300cc0cf0
noncomputable def c77tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xccc00e00ccc023c340cd0f34f02
noncomputable def c77t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c77tl c77tr
noncomputable def c77S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c77t⟩
theorem c77tl_closed : every (GhostNGram.checkLocal c77M c77S 1) c77tl.values = true := by
  decide +kernel
theorem c77tr_closed : every (GhostNGram.checkLocal c77M c77S 1) c77tr.values = true := by
  decide +kernel
theorem c77t_closed : every (GhostNGram.checkLocal c77M c77S 1) c77t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c77tl c77tr (by decide +kernel) c77tl_closed c77tr_closed
noncomputable def c77 : VerifiedNonhalting4 := ⟨c77M,
  GhostNGram.check_neverHalts c77M c77S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c77t_closed)⟩
noncomputable def c78M : Machine 4 := unpackMachine4 750133077
noncomputable def c78tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf334c0203c4c0d333433c3cf003c00c3c30f0f3f3c
noncomputable def c78tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33cfcf3fcf8c33f0cfc3e0cf803e330bcc230f8f3e
noncomputable def c78t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c78tl c78tr
noncomputable def c78S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c78t⟩
theorem c78tl_closed : every (GhostNGram.checkLocal c78M c78S 1) c78tl.values = true := by
  decide +kernel
theorem c78tr_closed : every (GhostNGram.checkLocal c78M c78S 1) c78tr.values = true := by
  decide +kernel
theorem c78t_closed : every (GhostNGram.checkLocal c78M c78S 1) c78t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c78tl c78tr (by decide +kernel) c78tl_closed c78tr_closed
noncomputable def c78 : VerifiedNonhalting4 := ⟨c78M,
  GhostNGram.check_neverHalts c78M c78S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c78t_closed)⟩
noncomputable def c79M : Machine 4 := unpackMachine4 5825493077
noncomputable def c79tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c4ff000f0f3000c0c300cc0cf0
noncomputable def c79tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c0330cccc023c340cd0f34f02
noncomputable def c79t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c79tl c79tr
noncomputable def c79S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c79t⟩
theorem c79tl_closed : every (GhostNGram.checkLocal c79M c79S 1) c79tl.values = true := by
  decide +kernel
theorem c79tr_closed : every (GhostNGram.checkLocal c79M c79S 1) c79tr.values = true := by
  decide +kernel
theorem c79t_closed : every (GhostNGram.checkLocal c79M c79S 1) c79t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c79tl c79tr (by decide +kernel) c79tl_closed c79tr_closed
noncomputable def c79 : VerifiedNonhalting4 := ⟨c79M,
  GhostNGram.check_neverHalts c79M c79S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c79t_closed)⟩
noncomputable def c80M : Machine 4 := unpackMachine4 18625493077
noncomputable def c80tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf334c0203c4c0d333433c3cf003c00c3c30f0f3f3c
noncomputable def c80tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cfff3f30ffc3f0cfccf3f3ccc33330bcc2f0cc03f
noncomputable def c80t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c80tl c80tr
noncomputable def c80S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c80t⟩
theorem c80tl_closed : every (GhostNGram.checkLocal c80M c80S 1) c80tl.values = true := by
  decide +kernel
theorem c80tr_closed : every (GhostNGram.checkLocal c80M c80S 1) c80tr.values = true := by
  decide +kernel
theorem c80t_closed : every (GhostNGram.checkLocal c80M c80S 1) c80t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c80tl c80tr (by decide +kernel) c80tl_closed c80tr_closed
noncomputable def c80 : VerifiedNonhalting4 := ⟨c80M,
  GhostNGram.check_neverHalts c80M c80S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c80t_closed)⟩
noncomputable def c81M : Machine 4 := unpackMachine4 23169493077
noncomputable def c81t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc0c20c0cc0d00c003c03c4c02
noncomputable def c81S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c81t⟩
theorem c81t_closed : every (GhostNGram.checkLocal c81M c81S 1) c81t.values = true := by
  decide +kernel
noncomputable def c81 : VerifiedNonhalting4 := ⟨c81M,
  GhostNGram.check_neverHalts c81M c81S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c81t_closed)⟩
noncomputable def c82M : Machine 4 := unpackMachine4 1813077
noncomputable def c82t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cf2f0c8cf2f334c0d3334c32fcf033c3cf003c00c3c30f0f00f1
noncomputable def c82S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c82t⟩
theorem c82t_closed : every (GhostNGram.checkLocal c82M c82S 1) c82t.values = true := by
  decide +kernel
noncomputable def c82 : VerifiedNonhalting4 := ⟨c82M,
  GhostNGram.check_neverHalts c82M c82S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c82t_closed)⟩
noncomputable def c83M : Machine 4 := unpackMachine4 450293077
noncomputable def c83t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 6 0x30cbc0303c403000f0c0d
noncomputable def c83S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c83t⟩
theorem c83t_closed : every (GhostNGram.checkLocal c83M c83S 1) c83t.values = true := by
  decide +kernel
noncomputable def c83 : VerifiedNonhalting4 := ⟨c83M,
  GhostNGram.check_neverHalts c83M c83S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c83t_closed)⟩
noncomputable def c84M : Machine 4 := unpackMachine4 533493077
noncomputable def c84t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3c0330c8c0e03c403000f0c0d
noncomputable def c84S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c84t⟩
theorem c84t_closed : every (GhostNGram.checkLocal c84M c84S 1) c84t.values = true := by
  decide +kernel
noncomputable def c84 : VerifiedNonhalting4 := ⟨c84M,
  GhostNGram.check_neverHalts c84M c84S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c84t_closed)⟩
noncomputable def c85M : Machine 4 := unpackMachine4 536693077
noncomputable def c85t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf00cc32303800d00c003c03c4c0d
noncomputable def c85S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c85t⟩
theorem c85t_closed : every (GhostNGram.checkLocal c85M c85S 1) c85t.values = true := by
  decide +kernel
noncomputable def c85 : VerifiedNonhalting4 := ⟨c85M,
  GhostNGram.check_neverHalts c85M c85S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c85t_closed)⟩
noncomputable def c86M : Machine 4 := unpackMachine4 565493077
noncomputable def c86t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf00cc3230f80f100c003c03f0c0d
noncomputable def c86S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c86t⟩
theorem c86t_closed : every (GhostNGram.checkLocal c86M c86S 1) c86t.values = true := by
  decide +kernel
noncomputable def c86 : VerifiedNonhalting4 := ⟨c86M,
  GhostNGram.check_neverHalts c86M c86S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c86t_closed)⟩
noncomputable def c87M : Machine 4 := unpackMachine4 568693077
noncomputable def c87t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfc0fcc33cf8f3230fbc030334c0d3c3403c00c033003c4c32
noncomputable def c87S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c87t⟩
theorem c87t_closed : every (GhostNGram.checkLocal c87M c87S 1) c87t.values = true := by
  decide +kernel
noncomputable def c87 : VerifiedNonhalting4 := ⟨c87M,
  GhostNGram.check_neverHalts c87M c87S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c87t_closed)⟩
noncomputable def c88M : Machine 4 := unpackMachine4 14658293077
noncomputable def c88t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0ffc0330fccf2f334c32f3c8c0dfcf00f10cf0030f0c003c3cf0ccd
noncomputable def c88S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c88t⟩
theorem c88t_closed : every (GhostNGram.checkLocal c88M c88S 1) c88t.values = true := by
  decide +kernel
noncomputable def c88 : VerifiedNonhalting4 := ⟨c88M,
  GhostNGram.check_neverHalts c88M c88S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c88t_closed)⟩
noncomputable def c89M : Machine 4 := unpackMachine4 1986293077
noncomputable def c89tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf133c433c3cf3f3c00f0c3c00c3030f0c3c3c
noncomputable def c89tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf03ccf2f3cbc33f334c323037c0d3337c32
noncomputable def c89t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c89tl c89tr
noncomputable def c89S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c89t⟩
theorem c89tl_closed : every (GhostNGram.checkLocal c89M c89S 1) c89tl.values = true := by
  decide +kernel
theorem c89tr_closed : every (GhostNGram.checkLocal c89M c89S 1) c89tr.values = true := by
  decide +kernel
theorem c89t_closed : every (GhostNGram.checkLocal c89M c89S 1) c89t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c89tl c89tr (by decide +kernel) c89tl_closed c89tr_closed
noncomputable def c89 : VerifiedNonhalting4 := ⟨c89M,
  GhostNGram.check_neverHalts c89M c89S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c89t_closed)⟩
noncomputable def c90M : Machine 4 := unpackMachine4 3266293077
noncomputable def c90tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30c4f3cfcf3031c0f033c00c3c3000f333c
noncomputable def c90tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf03ccf2f3cbc333337ccd03c70f13034c32
noncomputable def c90t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15409) c90tl c90tr
noncomputable def c90S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c90t⟩
theorem c90tl_closed : every (GhostNGram.checkLocal c90M c90S 1) c90tl.values = true := by
  decide +kernel
theorem c90tr_closed : every (GhostNGram.checkLocal c90M c90S 1) c90tr.values = true := by
  decide +kernel
theorem c90t_closed : every (GhostNGram.checkLocal c90M c90S 1) c90t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15409) c90tl c90tr (by decide +kernel) c90tl_closed c90tr_closed
noncomputable def c90 : VerifiedNonhalting4 := ⟨c90M,
  GhostNGram.check_neverHalts c90M c90S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c90t_closed)⟩
noncomputable def c91M : Machine 4 := unpackMachine4 4546293077
noncomputable def c91tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3c4f3cfcf00f1c0f033c00c3c3000f333c
noncomputable def c91tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0ff3c8c33f0ccc323337ccdc0c8cf2
noncomputable def c91t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c91tl c91tr
noncomputable def c91S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c91t⟩
theorem c91tl_closed : every (GhostNGram.checkLocal c91M c91S 1) c91tl.values = true := by
  decide +kernel
theorem c91tr_closed : every (GhostNGram.checkLocal c91M c91S 1) c91tr.values = true := by
  decide +kernel
theorem c91t_closed : every (GhostNGram.checkLocal c91M c91S 1) c91t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c91tl c91tr (by decide +kernel) c91tl_closed c91tr_closed
noncomputable def c91 : VerifiedNonhalting4 := ⟨c91M,
  GhostNGram.check_neverHalts c91M c91S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c91t_closed)⟩
noncomputable def c92M : Machine 4 := unpackMachine4 5826293077
noncomputable def c92tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xccf3303c00cf3c33c3ccc3f330000c33030fc0c0003c
noncomputable def c92tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33ccd3c337f0cd0f334300d3ccf3f33c003c7c0cd
noncomputable def c92tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209724) c92tll c92tlr
noncomputable def c92trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3f3cbf0f20f3cb3cf20c3cb30f2ff33430323c0c8f0f2
noncomputable def c92trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f30f3c03ff00f3cc3fc0f3f00ccf033fc0cfccf3
noncomputable def c92tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261362) c92trl c92trr
noncomputable def c92t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64717) c92tl c92tr
noncomputable def c92S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 6 3 2 0xfcfcc3f00), c92t⟩
theorem c92tll_closed : every (GhostNGram.checkLocal c92M c92S 2) c92tll.values = true := by
  decide +kernel
theorem c92tlr_closed : every (GhostNGram.checkLocal c92M c92S 2) c92tlr.values = true := by
  decide +kernel
theorem c92tl_closed : every (GhostNGram.checkLocal c92M c92S 2) c92tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209724) c92tll c92tlr (by decide +kernel) c92tll_closed c92tlr_closed
theorem c92trl_closed : every (GhostNGram.checkLocal c92M c92S 2) c92trl.values = true := by
  decide +kernel
theorem c92trr_closed : every (GhostNGram.checkLocal c92M c92S 2) c92trr.values = true := by
  decide +kernel
theorem c92tr_closed : every (GhostNGram.checkLocal c92M c92S 2) c92tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261362) c92trl c92trr (by decide +kernel) c92trl_closed c92trr_closed
theorem c92t_closed : every (GhostNGram.checkLocal c92M c92S 2) c92t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64717) c92tl c92tr (by decide +kernel) c92tl_closed c92tr_closed
noncomputable def c92 : VerifiedNonhalting4 := ⟨c92M,
  GhostNGram.check_neverHalts c92M c92S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c92t_closed)⟩
noncomputable def c93M : Machine 4 := unpackMachine4 8386293077
noncomputable def c93tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf10cf0f3cfcf0c3c00c3c3000f3c3c
noncomputable def c93tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03fcf2f0cfc323337ccd30c8cf2
noncomputable def c93t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c93tl c93tr
noncomputable def c93S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c93t⟩
theorem c93tl_closed : every (GhostNGram.checkLocal c93M c93S 1) c93tl.values = true := by
  decide +kernel
theorem c93tr_closed : every (GhostNGram.checkLocal c93M c93S 1) c93tr.values = true := by
  decide +kernel
theorem c93t_closed : every (GhostNGram.checkLocal c93M c93S 1) c93t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c93tl c93tr (by decide +kernel) c93tl_closed c93tr_closed
noncomputable def c93 : VerifiedNonhalting4 := ⟨c93M,
  GhostNGram.check_neverHalts c93M c93S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c93t_closed)⟩
noncomputable def c94M : Machine 4 := unpackMachine4 9666293077
noncomputable def c94tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf10cf0f3cfcf0c3c00c3c3000f3c3c
noncomputable def c94tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0f33cbcf2f0ccc32f034ccdf337c32
noncomputable def c94t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c94tl c94tr
noncomputable def c94S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c94t⟩
theorem c94tl_closed : every (GhostNGram.checkLocal c94M c94S 1) c94tl.values = true := by
  decide +kernel
theorem c94tr_closed : every (GhostNGram.checkLocal c94M c94S 1) c94tr.values = true := by
  decide +kernel
theorem c94t_closed : every (GhostNGram.checkLocal c94M c94S 1) c94t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c94tl c94tr (by decide +kernel) c94tl_closed c94tr_closed
noncomputable def c94 : VerifiedNonhalting4 := ⟨c94M,
  GhostNGram.check_neverHalts c94M c94S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c94t_closed)⟩
noncomputable def c95M : Machine 4 := unpackMachine4 12226293077
noncomputable def c95tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xcd0c034330d003c4f33cfccf00cf1030f0003cfc0f3f030000c0303000cc0333c
noncomputable def c95tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3c03ff00f0003ff0333c3cc300f000ccf0f2fc3cbf032fc33430320ccc8f033
noncomputable def c95t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61645) c95tl c95tr
noncomputable def c95S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xfcf0c0), c95t⟩
theorem c95tl_closed : every (GhostNGram.checkLocal c95M c95S 2) c95tl.values = true := by
  decide +kernel
theorem c95tr_closed : every (GhostNGram.checkLocal c95M c95S 2) c95tr.values = true := by
  decide +kernel
theorem c95t_closed : every (GhostNGram.checkLocal c95M c95S 2) c95t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61645) c95tl c95tr (by decide +kernel) c95tl_closed c95tr_closed
noncomputable def c95 : VerifiedNonhalting4 := ⟨c95M,
  GhostNGram.check_neverHalts c95M c95S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c95t_closed)⟩
noncomputable def c96M : Machine 4 := unpackMachine4 14786293077
noncomputable def c96t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c3ff3cbc3330c8ccdf334cf203c4f3cfcf003c00c3c300cf0c0d
noncomputable def c96S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c96t⟩
theorem c96t_closed : every (GhostNGram.checkLocal c96M c96S 1) c96t.values = true := by
  decide +kernel
noncomputable def c96 : VerifiedNonhalting4 := ⟨c96M,
  GhostNGram.check_neverHalts c96M c96S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c96t_closed)⟩
noncomputable def c97M : Machine 4 := unpackMachine4 16066293077
noncomputable def c97t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0ffcf2f0ccc323337ccd33c80f1fcf3c310cf0030f0c003c3cf0c0d
noncomputable def c97S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c97t⟩
theorem c97t_closed : every (GhostNGram.checkLocal c97M c97S 1) c97t.values = true := by
  decide +kernel
noncomputable def c97 : VerifiedNonhalting4 := ⟨c97M,
  GhostNGram.check_neverHalts c97M c97S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c97t_closed)⟩
noncomputable def c98M : Machine 4 := unpackMachine4 17346293077
noncomputable def c98t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0ffcf2f0cfc32f334c3233c8c0dfcf00f10cf0030f0c003c3cf0ccd
noncomputable def c98S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c98t⟩
theorem c98t_closed : every (GhostNGram.checkLocal c98M c98S 1) c98t.values = true := by
  decide +kernel
noncomputable def c98 : VerifiedNonhalting4 := ⟨c98M,
  GhostNGram.check_neverHalts c98M c98S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c98t_closed)⟩
noncomputable def c99M : Machine 4 := unpackMachine4 18626293077
noncomputable def c99t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c3ff3cbc3330c8ccdf334cf203c4f3cfcf003c00c3c300cf0c0d
noncomputable def c99S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c99t⟩
theorem c99t_closed : every (GhostNGram.checkLocal c99M c99S 1) c99t.values = true := by
  decide +kernel
noncomputable def c99 : VerifiedNonhalting4 := ⟨c99M,
  GhostNGram.check_neverHalts c99M c99S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c99t_closed)⟩
noncomputable def c100M : Machine 4 := unpackMachine4 22466293077
noncomputable def c100t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c3ff3cbc3330c8ccdf334cf203c4f3cfcf003c00c3c300cf0c0d
noncomputable def c100S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c100t⟩
theorem c100t_closed : every (GhostNGram.checkLocal c100M c100S 1) c100t.values = true := by
  decide +kernel
noncomputable def c100 : VerifiedNonhalting4 := ⟨c100M,
  GhostNGram.check_neverHalts c100M c100S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c100t_closed)⟩
noncomputable def c101M : Machine 4 := unpackMachine4 1048693077
noncomputable def c101t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0ccc32f0380f100c003c33f0c0d
noncomputable def c101S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c101t⟩
theorem c101t_closed : every (GhostNGram.checkLocal c101M c101S 1) c101t.values = true := by
  decide +kernel
noncomputable def c101 : VerifiedNonhalting4 := ⟨c101M,
  GhostNGram.check_neverHalts c101M c101S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c101t_closed)⟩
noncomputable def c102M : Machine 4 := unpackMachine4 2370293077
noncomputable def c102tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c4f3cfcf00f130f3c3c00c303000f033c
noncomputable def c102tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf03ccf2f3cbc33f334c323037c0d3337c32
noncomputable def c102t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c102tl c102tr
noncomputable def c102S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c102t⟩
theorem c102tl_closed : every (GhostNGram.checkLocal c102M c102S 1) c102tl.values = true := by
  decide +kernel
theorem c102tr_closed : every (GhostNGram.checkLocal c102M c102S 1) c102tr.values = true := by
  decide +kernel
theorem c102t_closed : every (GhostNGram.checkLocal c102M c102S 1) c102t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c102tl c102tr (by decide +kernel) c102tl_closed c102tr_closed
noncomputable def c102 : VerifiedNonhalting4 := ⟨c102M,
  GhostNGram.check_neverHalts c102M c102S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c102t_closed)⟩
noncomputable def c103M : Machine 4 := unpackMachine4 4930293077
noncomputable def c103tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x3281000004d1f126c98134cd803e604d33600f9d334cb000000000600000000a8949b274cd32c000053347bc
noncomputable def c103tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x7e699a4d001e9a669359366699a4d7cd99a669359362699a4d64ec0026875f3b0009a1d00220026935f362699a4d
noncomputable def c103tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 671089933) c103tll c103tlr
noncomputable def c103trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x193666999d264d89a66749f3626999d2001e9a66749f3600099d27cec0000e0800880009aa64d8002674800780099d2
noncomputable def c103trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xf9d3346679b2604d199c0f981346679b274cd199e6c98000b27001f9a6674a76380004830466000120c0f98000b27
noncomputable def c103tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2144906877394) c103trl c103trr
noncomputable def c103t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1733824611202) c103tl c103tr
noncomputable def c103S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x334ca699a66804d00048000), (unpackWindows 9 3 5 0x3e7664ec07ce6c98011001ef9b19360000), c103t⟩
theorem c103tll_closed : every (GhostNGram.checkLocal c103M c103S 2) c103tll.values = true := by
  decide +kernel
theorem c103tlr_closed : every (GhostNGram.checkLocal c103M c103S 2) c103tlr.values = true := by
  decide +kernel
theorem c103tl_closed : every (GhostNGram.checkLocal c103M c103S 2) c103tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 671089933) c103tll c103tlr (by decide +kernel) c103tll_closed c103tlr_closed
theorem c103trl_closed : every (GhostNGram.checkLocal c103M c103S 2) c103trl.values = true := by
  decide +kernel
theorem c103trr_closed : every (GhostNGram.checkLocal c103M c103S 2) c103trr.values = true := by
  decide +kernel
theorem c103tr_closed : every (GhostNGram.checkLocal c103M c103S 2) c103tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2144906877394) c103trl c103trr (by decide +kernel) c103trl_closed c103trr_closed
theorem c103t_closed : every (GhostNGram.checkLocal c103M c103S 2) c103t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1733824611202) c103tl c103tr (by decide +kernel) c103tl_closed c103tr_closed
noncomputable def c103 : VerifiedNonhalting4 := ⟨c103M,
  GhostNGram.check_neverHalts c103M c103S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c103t_closed)⟩
noncomputable def c104M : Machine 4 := unpackMachine4 15170293077
noncomputable def c104t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c3ff3cbc3330c8ccdf334cf203c4f3cfcf003c00c3c300cf0c0d
noncomputable def c104S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c104t⟩
theorem c104t_closed : every (GhostNGram.checkLocal c104M c104S 1) c104t.values = true := by
  decide +kernel
noncomputable def c104 : VerifiedNonhalting4 := ⟨c104M,
  GhostNGram.check_neverHalts c104M c104S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c104t_closed)⟩
noncomputable def c105M : Machine 4 := unpackMachine4 17730293077
noncomputable def c105t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c3ff3cbc33f0cbccd30c8cf23037f3c03c433c00c003c3cf0ccd
noncomputable def c105S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c105t⟩
theorem c105t_closed : every (GhostNGram.checkLocal c105M c105S 1) c105t.values = true := by
  decide +kernel
noncomputable def c105 : VerifiedNonhalting4 := ⟨c105M,
  GhostNGram.check_neverHalts c105M c105S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c105t_closed)⟩
noncomputable def c106M : Machine 4 := unpackMachine4 1160693077
noncomputable def c106tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x330d03c700d3034f3000c0c300cc003c
noncomputable def c106tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf33f3bc33fcccf3203370cd30c8cce
noncomputable def c106t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3853) c106tl c106tr
noncomputable def c106S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c106t⟩
theorem c106tl_closed : every (GhostNGram.checkLocal c106M c106S 1) c106tl.values = true := by
  decide +kernel
theorem c106tr_closed : every (GhostNGram.checkLocal c106M c106S 1) c106tr.values = true := by
  decide +kernel
theorem c106t_closed : every (GhostNGram.checkLocal c106M c106S 1) c106t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3853) c106tl c106tr (by decide +kernel) c106tl_closed c106tr_closed
noncomputable def c106 : VerifiedNonhalting4 := ⟨c106M,
  GhostNGram.check_neverHalts c106M c106S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c106t_closed)⟩
noncomputable def c107M : Machine 4 := unpackMachine4 1176693077
noncomputable def c107t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3cfff3f0cccce3f3bf3330c830d3c340f100c003c3034f32
noncomputable def c107S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c107t⟩
theorem c107t_closed : every (GhostNGram.checkLocal c107M c107S 1) c107t.values = true := by
  decide +kernel
noncomputable def c107 : VerifiedNonhalting4 := ⟨c107M,
  GhostNGram.check_neverHalts c107M c107S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c107t_closed)⟩
noncomputable def c108M : Machine 4 := unpackMachine4 1205493077
noncomputable def c108t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0ccc3233f80f100c003c0ff0c0d
noncomputable def c108S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c108t⟩
theorem c108t_closed : every (GhostNGram.checkLocal c108M c108S 1) c108t.values = true := by
  decide +kernel
noncomputable def c108 : VerifiedNonhalting4 := ⟨c108M,
  GhostNGram.check_neverHalts c108M c108S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c108t_closed)⟩
noncomputable def c109M : Machine 4 := unpackMachine4 1208693077
noncomputable def c109t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff3fccfcf33ff8f3233fbc330f34c0d3c3403c00c033003c4c32
noncomputable def c109S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c109t⟩
theorem c109t_closed : every (GhostNGram.checkLocal c109M c109S 1) c109t.values = true := by
  decide +kernel
noncomputable def c109 : VerifiedNonhalting4 := ⟨c109M,
  GhostNGram.check_neverHalts c109M c109S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c109t_closed)⟩
noncomputable def c110M : Machine 4 := unpackMachine4 399413077
noncomputable def c110tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30340fc03c4f3000c0c300cc003c
noncomputable def c110tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc30f003cc0cc0e0334c323cc8f0e
noncomputable def c110t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3853) c110tl c110tr
noncomputable def c110S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c110t⟩
theorem c110tl_closed : every (GhostNGram.checkLocal c110M c110S 1) c110tl.values = true := by
  decide +kernel
theorem c110tr_closed : every (GhostNGram.checkLocal c110M c110S 1) c110tr.values = true := by
  decide +kernel
theorem c110t_closed : every (GhostNGram.checkLocal c110M c110S 1) c110t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3853) c110tl c110tr (by decide +kernel) c110tl_closed c110tr_closed
noncomputable def c110 : VerifiedNonhalting4 := ⟨c110M,
  GhostNGram.check_neverHalts c110M c110S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c110t_closed)⟩
noncomputable def c111M : Machine 4 := unpackMachine4 527413077
noncomputable def c111t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc00cc3230380f100c003c03f0c0d
noncomputable def c111S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c111t⟩
theorem c111t_closed : every (GhostNGram.checkLocal c111M c111S 1) c111t.values = true := by
  decide +kernel
noncomputable def c111 : VerifiedNonhalting4 := ⟨c111M,
  GhostNGram.check_neverHalts c111M c111S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c111t_closed)⟩
noncomputable def c112M : Machine 4 := unpackMachine4 1039413077
noncomputable def c112tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf0d03f00f13034ff000c033033c003c
noncomputable def c112tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfcf333c3ccf0e30c8f32303b033
noncomputable def c112t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c112tl c112tr
noncomputable def c112S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c112t⟩
theorem c112tl_closed : every (GhostNGram.checkLocal c112M c112S 1) c112tl.values = true := by
  decide +kernel
theorem c112tr_closed : every (GhostNGram.checkLocal c112M c112S 1) c112tr.values = true := by
  decide +kernel
theorem c112t_closed : every (GhostNGram.checkLocal c112M c112S 1) c112t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c112tl c112tr (by decide +kernel) c112tl_closed c112tr_closed
noncomputable def c112 : VerifiedNonhalting4 := ⟨c112M,
  GhostNGram.check_neverHalts c112M c112S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c112t_closed)⟩
noncomputable def c113M : Machine 4 := unpackMachine4 495413077
noncomputable def c113t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf00cc3230f80f100c003c03f0c0d
noncomputable def c113S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c113t⟩
theorem c113t_closed : every (GhostNGram.checkLocal c113M c113S 1) c113t.values = true := by
  decide +kernel
noncomputable def c113 : VerifiedNonhalting4 := ⟨c113M,
  GhostNGram.check_neverHalts c113M c113S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c113t_closed)⟩
noncomputable def c114M : Machine 4 := unpackMachine4 14095733077
noncomputable def c114tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c4ff000f0f3000c0c300cc0cf0
noncomputable def c114tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfc0ce00fcc323c340cd0f34f32
noncomputable def c114t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c114tl c114tr
noncomputable def c114S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c114t⟩
theorem c114tl_closed : every (GhostNGram.checkLocal c114M c114S 1) c114tl.values = true := by
  decide +kernel
theorem c114tr_closed : every (GhostNGram.checkLocal c114M c114S 1) c114tr.values = true := by
  decide +kernel
theorem c114t_closed : every (GhostNGram.checkLocal c114M c114S 1) c114t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c114tl c114tr (by decide +kernel) c114tl_closed c114tr_closed
noncomputable def c114 : VerifiedNonhalting4 := ⟨c114M,
  GhostNGram.check_neverHalts c114M c114S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c114t_closed)⟩
noncomputable def c115M : Machine 4 := unpackMachine4 159733077
noncomputable def c115t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x30330c80ce03c403000f0c0d
noncomputable def c115S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c115t⟩
theorem c115t_closed : every (GhostNGram.checkLocal c115M c115S 1) c115t.values = true := by
  decide +kernel
noncomputable def c115 : VerifiedNonhalting4 := ⟨c115M,
  GhostNGram.check_neverHalts c115M c115S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c115t_closed)⟩
noncomputable def c116M : Machine 4 := unpackMachine4 14127733077
noncomputable def c116tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf334c3203c4c0d333433c3cf003c00c3c30f0f3f3c
noncomputable def c116tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ffcfffff8c3ff0ffcfe0ff80fe33cbcf233f8ffe
noncomputable def c116t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c116tl c116tr
noncomputable def c116S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c116t⟩
theorem c116tl_closed : every (GhostNGram.checkLocal c116M c116S 1) c116tl.values = true := by
  decide +kernel
theorem c116tr_closed : every (GhostNGram.checkLocal c116M c116S 1) c116tr.values = true := by
  decide +kernel
theorem c116t_closed : every (GhostNGram.checkLocal c116M c116S 1) c116t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c116tl c116tr (by decide +kernel) c116tl_closed c116tr_closed
noncomputable def c116 : VerifiedNonhalting4 := ⟨c116M,
  GhostNGram.check_neverHalts c116M c116S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c116t_closed)⟩
noncomputable def c117M : Machine 4 := unpackMachine4 5827093077
noncomputable def c117tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30c3c330f3003c0c0f00c3cc0cc0c330000c0303000cc0003c
noncomputable def c117tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3cc34300d0cc37330dc33c4ccf1003c700f1033c43cf1
noncomputable def c117tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15420) c117tll c117tlr
noncomputable def c117trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x300f30003c0033c00cc00f30cccb3332c033430323c0c8f332
noncomputable def c117trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf33c0ccfc333ccccf0033f00cf00c3f030f30c3c30cf
noncomputable def c117tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49167) c117trl c117trr
noncomputable def c117t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 205) c117tl c117tr
noncomputable def c117S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xccc00), c117t⟩
theorem c117tll_closed : every (GhostNGram.checkLocal c117M c117S 2) c117tll.values = true := by
  decide +kernel
theorem c117tlr_closed : every (GhostNGram.checkLocal c117M c117S 2) c117tlr.values = true := by
  decide +kernel
theorem c117tl_closed : every (GhostNGram.checkLocal c117M c117S 2) c117tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15420) c117tll c117tlr (by decide +kernel) c117tll_closed c117tlr_closed
theorem c117trl_closed : every (GhostNGram.checkLocal c117M c117S 2) c117trl.values = true := by
  decide +kernel
theorem c117trr_closed : every (GhostNGram.checkLocal c117M c117S 2) c117trr.values = true := by
  decide +kernel
theorem c117tr_closed : every (GhostNGram.checkLocal c117M c117S 2) c117tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49167) c117trl c117trr (by decide +kernel) c117trl_closed c117trr_closed
theorem c117t_closed : every (GhostNGram.checkLocal c117M c117S 2) c117t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 205) c117tl c117tr (by decide +kernel) c117tl_closed c117tr_closed
noncomputable def c117 : VerifiedNonhalting4 := ⟨c117M,
  GhostNGram.check_neverHalts c117M c117S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c117t_closed)⟩
noncomputable def c118M : Machine 4 := unpackMachine4 10307093077
noncomputable def c118t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33c3cf3fc8f3233c80c330c8c0d3c3433c00c003c03c4332
noncomputable def c118S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c118t⟩
theorem c118t_closed : every (GhostNGram.checkLocal c118M c118S 1) c118t.values = true := by
  decide +kernel
noncomputable def c118 : VerifiedNonhalting4 := ⟨c118M,
  GhostNGram.check_neverHalts c118M c118S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c118t_closed)⟩
noncomputable def c119M : Machine 4 := unpackMachine4 18627093077
noncomputable def c119tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ccd30c80f13034ccd0cf0f3c00c3c3000f3f3c
noncomputable def c119tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffcff0ffcffff0fc0fff3cbc3330fccff
noncomputable def c119t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c119tl c119tr
noncomputable def c119S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c119t⟩
theorem c119tl_closed : every (GhostNGram.checkLocal c119M c119S 1) c119tl.values = true := by
  decide +kernel
theorem c119tr_closed : every (GhostNGram.checkLocal c119M c119S 1) c119tr.values = true := by
  decide +kernel
theorem c119t_closed : every (GhostNGram.checkLocal c119M c119S 1) c119t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c119tl c119tr (by decide +kernel) c119tl_closed c119tr_closed
noncomputable def c119 : VerifiedNonhalting4 := ⟨c119M,
  GhostNGram.check_neverHalts c119M c119S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c119t_closed)⟩
noncomputable def c120M : Machine 4 := unpackMachine4 717333177
noncomputable def c120tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xcf1030f000f10ffc03cf00cfc0003c0fcc0333003cc03c30000c0303000cc030f0
noncomputable def c120tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xccc0f33000cc000e030380c3303f340ccd00f343f0d0f034330d0033400c2
noncomputable def c120t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12301) c120tl c120tr
noncomputable def c120S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 1 3 2 0x0), c120t⟩
theorem c120tl_closed : every (GhostNGram.checkLocal c120M c120S 2) c120tl.values = true := by
  decide +kernel
theorem c120tr_closed : every (GhostNGram.checkLocal c120M c120S 2) c120tr.values = true := by
  decide +kernel
theorem c120t_closed : every (GhostNGram.checkLocal c120M c120S 2) c120t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12301) c120tl c120tr (by decide +kernel) c120tl_closed c120tr_closed
noncomputable def c120 : VerifiedNonhalting4 := ⟨c120M,
  GhostNGram.check_neverHalts c120M c120S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c120t_closed)⟩
noncomputable def c121M : Machine 4 := unpackMachine4 1037333177
noncomputable def c121tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf0d03c43f1303403c00c00f00fc033c
noncomputable def c121tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcc33303cc30e3f340c20038033
noncomputable def c121t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c121tl c121tr
noncomputable def c121S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c121t⟩
theorem c121tl_closed : every (GhostNGram.checkLocal c121M c121S 1) c121tl.values = true := by
  decide +kernel
theorem c121tr_closed : every (GhostNGram.checkLocal c121M c121S 1) c121tr.values = true := by
  decide +kernel
theorem c121t_closed : every (GhostNGram.checkLocal c121M c121S 1) c121t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c121tl c121tr (by decide +kernel) c121tl_closed c121tr_closed
noncomputable def c121 : VerifiedNonhalting4 := ⟨c121M,
  GhostNGram.check_neverHalts c121M c121S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c121t_closed)⟩
noncomputable def c122M : Machine 4 := unpackMachine4 1133333177
noncomputable def c122t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xff33ccccf30cf80c200f8c330334c0d3c3403c00c033003c43cd
noncomputable def c122S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c122t⟩
theorem c122t_closed : every (GhostNGram.checkLocal c122M c122S 1) c122t.values = true := by
  decide +kernel
noncomputable def c122 : VerifiedNonhalting4 := ⟨c122M,
  GhostNGram.check_neverHalts c122M c122S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c122t_closed)⟩
noncomputable def c123M : Machine 4 := unpackMachine4 509333177
noncomputable def c123tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf034cf13fc4c0d3cf033100c003c30f00f1
noncomputable def c123tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c30cf80fe030c0c2fc37ccdff3403e
noncomputable def c123t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3853) c123tl c123tr
noncomputable def c123S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c123t⟩
theorem c123tl_closed : every (GhostNGram.checkLocal c123M c123S 1) c123tl.values = true := by
  decide +kernel
theorem c123tr_closed : every (GhostNGram.checkLocal c123M c123S 1) c123tr.values = true := by
  decide +kernel
theorem c123t_closed : every (GhostNGram.checkLocal c123M c123S 1) c123t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3853) c123tl c123tr (by decide +kernel) c123tl_closed c123tr_closed
noncomputable def c123 : VerifiedNonhalting4 := ⟨c123M,
  GhostNGram.check_neverHalts c123M c123S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c123t_closed)⟩
noncomputable def c124M : Machine 4 := unpackMachine4 4864693177
noncomputable def c124t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3c030f0330800020030800330c03400f100fc4003c000c000f000cf030cd
noncomputable def c124S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 1 3 2 0x0), c124t⟩
theorem c124t_closed : every (GhostNGram.checkLocal c124M c124S 2) c124t.values = true := by
  decide +kernel
noncomputable def c124 : VerifiedNonhalting4 := ⟨c124M,
  GhostNGram.check_neverHalts c124M c124S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c124t_closed)⟩
noncomputable def c125M : Machine 4 := unpackMachine4 5824693177
noncomputable def c125tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xcf1030f000f10ffc03cf00cfc0003c0fcc0333003cc03c30000c0303000cc030f0
noncomputable def c125tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3c0c0f00ccc0033030cc0f3303f340ccd00f343f0d0f034330d0033400c2
noncomputable def c125t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12301) c125tl c125tr
noncomputable def c125S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 1 3 2 0x0), c125t⟩
theorem c125tl_closed : every (GhostNGram.checkLocal c125M c125S 2) c125tl.values = true := by
  decide +kernel
theorem c125tr_closed : every (GhostNGram.checkLocal c125M c125S 2) c125tr.values = true := by
  decide +kernel
theorem c125t_closed : every (GhostNGram.checkLocal c125M c125S 2) c125t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12301) c125tl c125tr (by decide +kernel) c125tl_closed c125tr_closed
noncomputable def c125 : VerifiedNonhalting4 := ⟨c125M,
  GhostNGram.check_neverHalts c125M c125S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c125t_closed)⟩
noncomputable def c126M : Machine 4 := unpackMachine4 10944693177
noncomputable def c126tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0d3fc003c03c4f3000c0c300cc0cf0
noncomputable def c126tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3c333003c0c203343cd0008033
noncomputable def c126t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3853) c126tl c126tr
noncomputable def c126S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c126t⟩
theorem c126tl_closed : every (GhostNGram.checkLocal c126M c126S 1) c126tl.values = true := by
  decide +kernel
theorem c126tr_closed : every (GhostNGram.checkLocal c126M c126S 1) c126tr.values = true := by
  decide +kernel
theorem c126t_closed : every (GhostNGram.checkLocal c126M c126S 1) c126t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3853) c126tl c126tr (by decide +kernel) c126tl_closed c126tr_closed
noncomputable def c126 : VerifiedNonhalting4 := ⟨c126M,
  GhostNGram.check_neverHalts c126M c126S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c126t_closed)⟩
noncomputable def c127M : Machine 4 := unpackMachine4 14080693177
noncomputable def c127t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33f030803f0334c0d3c343cd00f0cf03fc033000c0c303cc00f1
noncomputable def c127S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c127t⟩
theorem c127t_closed : every (GhostNGram.checkLocal c127M c127S 1) c127t.values = true := by
  decide +kernel
noncomputable def c127 : VerifiedNonhalting4 := ⟨c127M,
  GhostNGram.check_neverHalts c127M c127S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c127t_closed)⟩
noncomputable def c128M : Machine 4 := unpackMachine4 16704693177
noncomputable def c128t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3fc0fccc2030b0c2c00f0f1303703c00c003c03c4c02
noncomputable def c128S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c128t⟩
theorem c128t_closed : every (GhostNGram.checkLocal c128M c128S 1) c128t.values = true := by
  decide +kernel
noncomputable def c128 : VerifiedNonhalting4 := ⟨c128M,
  GhostNGram.check_neverHalts c128M c128S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c128t_closed)⟩
noncomputable def c129M : Machine 4 := unpackMachine4 17024693177
noncomputable def c129tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf034330d003c40cf10c0343330000f03c30000c0303000cc00c3c
noncomputable def c129tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfc0c3f30c0cc0c33330c00c23000c3c020333430020cc08cc03
noncomputable def c129t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 205) c129tl c129tr
noncomputable def c129S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 2 3 2 0xc0), c129t⟩
theorem c129tl_closed : every (GhostNGram.checkLocal c129M c129S 2) c129tl.values = true := by
  decide +kernel
theorem c129tr_closed : every (GhostNGram.checkLocal c129M c129S 2) c129tr.values = true := by
  decide +kernel
theorem c129t_closed : every (GhostNGram.checkLocal c129M c129S 2) c129t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 205) c129tl c129tr (by decide +kernel) c129tl_closed c129tr_closed
noncomputable def c129 : VerifiedNonhalting4 := ⟨c129M,
  GhostNGram.check_neverHalts c129M c129S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c129t_closed)⟩
noncomputable def c130M : Machine 4 := unpackMachine4 17664693177
noncomputable def c130tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf0343f0d003c40cf10c0343ff0000f030f0000c00f300f3c00c3c
noncomputable def c130tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfc0c3f33cccc3f333fcc00c2300cc3c0203f3430020fc08cc33
noncomputable def c130t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 973) c130tl c130tr
noncomputable def c130S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 2 3 2 0xc0), c130t⟩
theorem c130tl_closed : every (GhostNGram.checkLocal c130M c130S 2) c130tl.values = true := by
  decide +kernel
theorem c130tr_closed : every (GhostNGram.checkLocal c130M c130S 2) c130tr.values = true := by
  decide +kernel
theorem c130t_closed : every (GhostNGram.checkLocal c130M c130S 2) c130t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 973) c130tl c130tr (by decide +kernel) c130tl_closed c130tr_closed
noncomputable def c130 : VerifiedNonhalting4 := ⟨c130M,
  GhostNGram.check_neverHalts c130M c130S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c130t_closed)⟩
noncomputable def c131M : Machine 4 := unpackMachine4 19008693177
noncomputable def c131t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33f3fcc03f3ccc0c230cccf30334c0d3c3403c00c033003c43cd
noncomputable def c131S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c131t⟩
theorem c131t_closed : every (GhostNGram.checkLocal c131M c131S 1) c131t.values = true := by
  decide +kernel
noncomputable def c131 : VerifiedNonhalting4 := ⟨c131M,
  GhostNGram.check_neverHalts c131M c131S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c131t_closed)⟩
noncomputable def c132M : Machine 4 := unpackMachine4 3853973177
noncomputable def c132tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c3c0cf303cfcc003c30f0330ccc0c3000c3030f0c0f30
noncomputable def c132tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c70f1ccc4f31fcc4c31f0c40313cf3f3cc0c4331
noncomputable def c132tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13116) c132tll c132tlr
noncomputable def c132trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf33400203370cd333730d3c37c0df3c4c0d0c37f0d
noncomputable def c132trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3f30ff33800fc03c0cec338cc2030b0c2f308cce
noncomputable def c132tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 770) c132trl c132trr
noncomputable def c132t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3313) c132tl c132tr
noncomputable def c132S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c132t⟩
theorem c132tll_closed : every (GhostNGram.checkLocal c132M c132S 1) c132tll.values = true := by
  decide +kernel
theorem c132tlr_closed : every (GhostNGram.checkLocal c132M c132S 1) c132tlr.values = true := by
  decide +kernel
theorem c132tl_closed : every (GhostNGram.checkLocal c132M c132S 1) c132tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13116) c132tll c132tlr (by decide +kernel) c132tll_closed c132tlr_closed
theorem c132trl_closed : every (GhostNGram.checkLocal c132M c132S 1) c132trl.values = true := by
  decide +kernel
theorem c132trr_closed : every (GhostNGram.checkLocal c132M c132S 1) c132trr.values = true := by
  decide +kernel
theorem c132tr_closed : every (GhostNGram.checkLocal c132M c132S 1) c132tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 770) c132trl c132trr (by decide +kernel) c132trl_closed c132trr_closed
theorem c132t_closed : every (GhostNGram.checkLocal c132M c132S 1) c132t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3313) c132tl c132tr (by decide +kernel) c132tl_closed c132tr_closed
noncomputable def c132 : VerifiedNonhalting4 := ⟨c132M,
  GhostNGram.check_neverHalts c132M c132S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c132t_closed)⟩
noncomputable def c133M : Machine 4 := unpackMachine4 16653973177
noncomputable def c133t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xce00fcc023037c0d03080f133c4c3c00c003c0cc400d
noncomputable def c133S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c133t⟩
theorem c133t_closed : every (GhostNGram.checkLocal c133M c133S 1) c133t.values = true := by
  decide +kernel
noncomputable def c133 : VerifiedNonhalting4 := ⟨c133M,
  GhostNGram.check_neverHalts c133M c133S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c133t_closed)⟩
noncomputable def c134M : Machine 4 := unpackMachine4 93973177
noncomputable def c134tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c433103c4c3c00c00f000f033c
noncomputable def c134tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0c0c2033bf0d3037c0d3c34ccd
noncomputable def c134t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c134tl c134tr
noncomputable def c134S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c134t⟩
theorem c134tl_closed : every (GhostNGram.checkLocal c134M c134S 1) c134tl.values = true := by
  decide +kernel
theorem c134tr_closed : every (GhostNGram.checkLocal c134M c134S 1) c134tr.values = true := by
  decide +kernel
theorem c134t_closed : every (GhostNGram.checkLocal c134M c134S 1) c134t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c134tl c134tr (by decide +kernel) c134tl_closed c134tr_closed
noncomputable def c134 : VerifiedNonhalting4 := ⟨c134M,
  GhostNGram.check_neverHalts c134M c134S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c134t_closed)⟩
noncomputable def c135M : Machine 4 := unpackMachine4 157973177
noncomputable def c135t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xce0c0cc0df0340c20cc40f100c003c30f0cf1
noncomputable def c135S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c135t⟩
theorem c135t_closed : every (GhostNGram.checkLocal c135M c135S 1) c135t.values = true := by
  decide +kernel
noncomputable def c135 : VerifiedNonhalting4 := ⟨c135M,
  GhostNGram.check_neverHalts c135M c135S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c135t_closed)⟩
noncomputable def c136M : Machine 4 := unpackMachine4 221973177
noncomputable def c136t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xce0c0cc0df0340c20cc40f100c003c30f0cf1
noncomputable def c136S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c136t⟩
theorem c136t_closed : every (GhostNGram.checkLocal c136M c136S 1) c136t.values = true := by
  decide +kernel
noncomputable def c136 : VerifiedNonhalting4 := ⟨c136M,
  GhostNGram.check_neverHalts c136M c136S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c136t_closed)⟩
noncomputable def c137M : Machine 4 := unpackMachine4 413973177
noncomputable def c137t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xce0c0ff0df034f0d03080f133c4c3c00c003c0cc4c0d
noncomputable def c137S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c137t⟩
theorem c137t_closed : every (GhostNGram.checkLocal c137M c137S 1) c137t.values = true := by
  decide +kernel
noncomputable def c137 : VerifiedNonhalting4 := ⟨c137M,
  GhostNGram.check_neverHalts c137M c137S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c137t_closed)⟩
noncomputable def c138M : Machine 4 := unpackMachine4 605973177
noncomputable def c138t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc3030308f0dfc340ce30340f133c4c3c00c003c0cc7c0d
noncomputable def c138S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c138t⟩
theorem c138t_closed : every (GhostNGram.checkLocal c138M c138S 1) c138t.values = true := by
  decide +kernel
noncomputable def c138 : VerifiedNonhalting4 := ⟨c138M,
  GhostNGram.check_neverHalts c138M c138S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c138t_closed)⟩
noncomputable def c139M : Machine 4 := unpackMachine4 733973177
noncomputable def c139tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c4f3c0cc40f13fc003c00c033033c0c3c
noncomputable def c139tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xccffcd03080cefc37ccd3037c0d3c343cd
noncomputable def c139t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c139tl c139tr
noncomputable def c139S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c139t⟩
theorem c139tl_closed : every (GhostNGram.checkLocal c139M c139S 1) c139tl.values = true := by
  decide +kernel
theorem c139tr_closed : every (GhostNGram.checkLocal c139M c139S 1) c139tr.values = true := by
  decide +kernel
theorem c139t_closed : every (GhostNGram.checkLocal c139M c139S 1) c139t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c139tl c139tr (by decide +kernel) c139tl_closed c139tr_closed
noncomputable def c139 : VerifiedNonhalting4 := ⟨c139M,
  GhostNGram.check_neverHalts c139M c139S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c139t_closed)⟩
noncomputable def c140M : Machine 4 := unpackMachine4 797973177
noncomputable def c140t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xce0cccc0df0340c20cc40f100c003c30f0cf1
noncomputable def c140S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c140t⟩
theorem c140t_closed : every (GhostNGram.checkLocal c140M c140S 1) c140t.values = true := by
  decide +kernel
noncomputable def c140 : VerifiedNonhalting4 := ⟨c140M,
  GhostNGram.check_neverHalts c140M c140S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c140t_closed)⟩
noncomputable def c141M : Machine 4 := unpackMachine4 861973177
noncomputable def c141t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33333080cefc3430d3c340c230340f133c4c3c00c003c0cc7c0d
noncomputable def c141S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c141t⟩
theorem c141t_closed : every (GhostNGram.checkLocal c141M c141S 1) c141t.values = true := by
  decide +kernel
noncomputable def c141 : VerifiedNonhalting4 := ⟨c141M,
  GhostNGram.check_neverHalts c141M c141S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c141t_closed)⟩
noncomputable def c142M : Machine 4 := unpackMachine4 1053973177
noncomputable def c142tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c433103c4c3c00c00f000f033c
noncomputable def c142tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xccc0c2033bf0d3037c0d3c34ccd
noncomputable def c142t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c142tl c142tr
noncomputable def c142S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c142t⟩
theorem c142tl_closed : every (GhostNGram.checkLocal c142M c142S 1) c142tl.values = true := by
  decide +kernel
theorem c142tr_closed : every (GhostNGram.checkLocal c142M c142S 1) c142tr.values = true := by
  decide +kernel
theorem c142t_closed : every (GhostNGram.checkLocal c142M c142S 1) c142t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c142tl c142tr (by decide +kernel) c142tl_closed c142tr_closed
noncomputable def c142 : VerifiedNonhalting4 := ⟨c142M,
  GhostNGram.check_neverHalts c142M c142S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c142t_closed)⟩
noncomputable def c143M : Machine 4 := unpackMachine4 1117973177
noncomputable def c143t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xce0ccff0df034f0d03080f133c4c3c00c003c0cc4c0d
noncomputable def c143S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c143t⟩
theorem c143t_closed : every (GhostNGram.checkLocal c143M c143S 1) c143t.values = true := by
  decide +kernel
noncomputable def c143 : VerifiedNonhalting4 := ⟨c143M,
  GhostNGram.check_neverHalts c143M c143S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c143t_closed)⟩
noncomputable def c144M : Machine 4 := unpackMachine4 1181973177
noncomputable def c144t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xce0ccff0df034f0d03080f133c4c3c00c003c0cc4c0d
noncomputable def c144S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c144t⟩
theorem c144t_closed : every (GhostNGram.checkLocal c144M c144S 1) c144t.values = true := by
  decide +kernel
noncomputable def c144 : VerifiedNonhalting4 := ⟨c144M,
  GhostNGram.check_neverHalts c144M c144S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c144t_closed)⟩
noncomputable def c145M : Machine 4 := unpackMachine4 1245973177
noncomputable def c145tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0d03c4cf13fc4f3c00c003c30f0331
noncomputable def c145tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3033833303cffcd3c37f0df3340c2
noncomputable def c145t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15373) c145tl c145tr
noncomputable def c145S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c145t⟩
theorem c145tl_closed : every (GhostNGram.checkLocal c145M c145S 1) c145tl.values = true := by
  decide +kernel
theorem c145tr_closed : every (GhostNGram.checkLocal c145M c145S 1) c145tr.values = true := by
  decide +kernel
theorem c145t_closed : every (GhostNGram.checkLocal c145M c145S 1) c145t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15373) c145tl c145tr (by decide +kernel) c145tl_closed c145tr_closed
noncomputable def c145 : VerifiedNonhalting4 := ⟨c145M,
  GhostNGram.check_neverHalts c145M c145S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c145t_closed)⟩
noncomputable def c146M : Machine 4 := unpackMachine4 3885973177
noncomputable def c146tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf1f0c433103c7c3c00c003c30f0c31
noncomputable def c146tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03fcfe303c0fef0370020308cfe
noncomputable def c146t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c146tl c146tr
noncomputable def c146S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c146t⟩
theorem c146tl_closed : every (GhostNGram.checkLocal c146M c146S 1) c146tl.values = true := by
  decide +kernel
theorem c146tr_closed : every (GhostNGram.checkLocal c146M c146S 1) c146tr.values = true := by
  decide +kernel
theorem c146t_closed : every (GhostNGram.checkLocal c146M c146S 1) c146t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c146tl c146tr (by decide +kernel) c146tl_closed c146tr_closed
noncomputable def c146 : VerifiedNonhalting4 := ⟨c146M,
  GhostNGram.check_neverHalts c146M c146S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c146t_closed)⟩
noncomputable def c147M : Machine 4 := unpackMachine4 16685973177
noncomputable def c147t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f8c3ff037c0203080f133c4c3c00c003c0cc4c0d
noncomputable def c147S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c147t⟩
theorem c147t_closed : every (GhostNGram.checkLocal c147M c147S 1) c147t.values = true := by
  decide +kernel
noncomputable def c147 : VerifiedNonhalting4 := ⟨c147M,
  GhostNGram.check_neverHalts c147M c147S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c147t_closed)⟩
noncomputable def c148M : Machine 4 := unpackMachine4 125973177
noncomputable def c148tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fc433103c4cf13cf00fc00c003c30f03fc
noncomputable def c148tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c303083c203fbccdf034f0dfc37fcd
noncomputable def c148t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c148tl c148tr
noncomputable def c148S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c148t⟩
theorem c148tl_closed : every (GhostNGram.checkLocal c148M c148S 1) c148tl.values = true := by
  decide +kernel
theorem c148tr_closed : every (GhostNGram.checkLocal c148M c148S 1) c148tr.values = true := by
  decide +kernel
theorem c148t_closed : every (GhostNGram.checkLocal c148M c148S 1) c148t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c148tl c148tr (by decide +kernel) c148tl_closed c148tr_closed
noncomputable def c148 : VerifiedNonhalting4 := ⟨c148M,
  GhostNGram.check_neverHalts c148M c148S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c148t_closed)⟩
noncomputable def c149M : Machine 4 := unpackMachine4 189973177
noncomputable def c149t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c303080fefc37c0d3c340cd33c433103c403c00c033030f0c0d
noncomputable def c149S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c149t⟩
theorem c149t_closed : every (GhostNGram.checkLocal c149M c149S 1) c149t.values = true := by
  decide +kernel
noncomputable def c149 : VerifiedNonhalting4 := ⟨c149M,
  GhostNGram.check_neverHalts c149M c149S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c149t_closed)⟩
noncomputable def c150M : Machine 4 := unpackMachine4 253973177
noncomputable def c150t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfe0f0cc0df0340c20cc40f100c003c30f0cf1
noncomputable def c150S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c150t⟩
theorem c150t_closed : every (GhostNGram.checkLocal c150M c150S 1) c150t.values = true := by
  decide +kernel
noncomputable def c150 : VerifiedNonhalting4 := ⟨c150M,
  GhostNGram.check_neverHalts c150M c150S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c150t_closed)⟩
noncomputable def c151M : Machine 4 := unpackMachine4 445973177
noncomputable def c151tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff10cc40f133c4c3c00c033000f0f3c
noncomputable def c151tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0c0c203fbccdf034f0dfc37fcd
noncomputable def c151t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c151tl c151tr
noncomputable def c151S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c151t⟩
theorem c151tl_closed : every (GhostNGram.checkLocal c151M c151S 1) c151tl.values = true := by
  decide +kernel
theorem c151tr_closed : every (GhostNGram.checkLocal c151M c151S 1) c151tr.values = true := by
  decide +kernel
theorem c151t_closed : every (GhostNGram.checkLocal c151M c151S 1) c151t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c151tl c151tr (by decide +kernel) c151tl_closed c151tr_closed
noncomputable def c151 : VerifiedNonhalting4 := ⟨c151M,
  GhostNGram.check_neverHalts c151M c151S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c151t_closed)⟩
noncomputable def c152M : Machine 4 := unpackMachine4 509973177
noncomputable def c152tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc40f133c4f3c00c003c30f0331
noncomputable def c152tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0c0c203fbccdf034f0dfc37fcd
noncomputable def c152t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c152tl c152tr
noncomputable def c152S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c152t⟩
theorem c152tl_closed : every (GhostNGram.checkLocal c152M c152S 1) c152tl.values = true := by
  decide +kernel
theorem c152tr_closed : every (GhostNGram.checkLocal c152M c152S 1) c152tr.values = true := by
  decide +kernel
theorem c152t_closed : every (GhostNGram.checkLocal c152M c152S 1) c152t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c152tl c152tr (by decide +kernel) c152tl_closed c152tr_closed
noncomputable def c152 : VerifiedNonhalting4 := ⟨c152M,
  GhostNGram.check_neverHalts c152M c152S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c152t_closed)⟩
noncomputable def c153M : Machine 4 := unpackMachine4 637973177
noncomputable def c153tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0d03c4cf13fc4f3c00c003c30f0331
noncomputable def c153tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c303f80030c0ffcd3c37f0df3340c2
noncomputable def c153t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15373) c153tl c153tr
noncomputable def c153S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c153t⟩
theorem c153tl_closed : every (GhostNGram.checkLocal c153M c153S 1) c153tl.values = true := by
  decide +kernel
theorem c153tr_closed : every (GhostNGram.checkLocal c153M c153S 1) c153tr.values = true := by
  decide +kernel
theorem c153t_closed : every (GhostNGram.checkLocal c153M c153S 1) c153t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15373) c153tl c153tr (by decide +kernel) c153tl_closed c153tr_closed
noncomputable def c153 : VerifiedNonhalting4 := ⟨c153M,
  GhostNGram.check_neverHalts c153M c153S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c153t_closed)⟩
noncomputable def c154M : Machine 4 := unpackMachine4 765973177
noncomputable def c154tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fc433103c4cf13cf0cfc00c003c30f0ffc
noncomputable def c154tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f303080fe0ffbccdf034f0dfc37fcd
noncomputable def c154t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c154tl c154tr
noncomputable def c154S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c154t⟩
theorem c154tl_closed : every (GhostNGram.checkLocal c154M c154S 1) c154tl.values = true := by
  decide +kernel
theorem c154tr_closed : every (GhostNGram.checkLocal c154M c154S 1) c154tr.values = true := by
  decide +kernel
theorem c154t_closed : every (GhostNGram.checkLocal c154M c154S 1) c154t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c154tl c154tr (by decide +kernel) c154tl_closed c154tr_closed
noncomputable def c154 : VerifiedNonhalting4 := ⟨c154M,
  GhostNGram.check_neverHalts c154M c154S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c154t_closed)⟩
noncomputable def c155M : Machine 4 := unpackMachine4 829973177
noncomputable def c155t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f303080fefc37c0d3c34ccd33c433103c4c3c00c003c0cf0c0d
noncomputable def c155S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c155t⟩
theorem c155t_closed : every (GhostNGram.checkLocal c155M c155S 1) c155t.values = true := by
  decide +kernel
noncomputable def c155 : VerifiedNonhalting4 := ⟨c155M,
  GhostNGram.check_neverHalts c155M c155S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c155t_closed)⟩
noncomputable def c156M : Machine 4 := unpackMachine4 1085973177
noncomputable def c156tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f13fc433103c4cf130f033c00c03f000f0f3c
noncomputable def c156tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcffcd03080fe3337ccdf034f0dfc34fcd
noncomputable def c156t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c156tl c156tr
noncomputable def c156S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c156t⟩
theorem c156tl_closed : every (GhostNGram.checkLocal c156M c156S 1) c156tl.values = true := by
  decide +kernel
theorem c156tr_closed : every (GhostNGram.checkLocal c156M c156S 1) c156tr.values = true := by
  decide +kernel
theorem c156t_closed : every (GhostNGram.checkLocal c156M c156S 1) c156t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c156tl c156tr (by decide +kernel) c156tl_closed c156tr_closed
noncomputable def c156 : VerifiedNonhalting4 := ⟨c156M,
  GhostNGram.check_neverHalts c156M c156S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c156t_closed)⟩
noncomputable def c157M : Machine 4 := unpackMachine4 1149973177
noncomputable def c157tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fc40f133c43f10cf0f3c00c003c30f0331
noncomputable def c157tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcffcd03080fe3337ccdf034f0dfc34fcd
noncomputable def c157t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c157tl c157tr
noncomputable def c157S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c157t⟩
theorem c157tl_closed : every (GhostNGram.checkLocal c157M c157S 1) c157tl.values = true := by
  decide +kernel
theorem c157tr_closed : every (GhostNGram.checkLocal c157M c157S 1) c157tr.values = true := by
  decide +kernel
theorem c157t_closed : every (GhostNGram.checkLocal c157M c157S 1) c157t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c157tl c157tr (by decide +kernel) c157tl_closed c157tr_closed
noncomputable def c157 : VerifiedNonhalting4 := ⟨c157M,
  GhostNGram.check_neverHalts c157M c157S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c157t_closed)⟩
noncomputable def c158M : Machine 4 := unpackMachine4 1213973177
noncomputable def c158tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0d03c4cf13fc4f3c00c003c30f0331
noncomputable def c158tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcc3c203fbfcd3c37f0df3340c2
noncomputable def c158t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15373) c158tl c158tr
noncomputable def c158S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c158t⟩
theorem c158tl_closed : every (GhostNGram.checkLocal c158M c158S 1) c158tl.values = true := by
  decide +kernel
theorem c158tr_closed : every (GhostNGram.checkLocal c158M c158S 1) c158tr.values = true := by
  decide +kernel
theorem c158t_closed : every (GhostNGram.checkLocal c158M c158S 1) c158t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15373) c158tl c158tr (by decide +kernel) c158tl_closed c158tr_closed
noncomputable def c158 : VerifiedNonhalting4 := ⟨c158M,
  GhostNGram.check_neverHalts c158M c158S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c158t_closed)⟩
noncomputable def c159M : Machine 4 := unpackMachine4 1277973177
noncomputable def c159tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc40f133c4f3c00c003c30f0331
noncomputable def c159tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcc0c203fbccdf034f0dfc37fcd
noncomputable def c159t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c159tl c159tr
noncomputable def c159S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c159t⟩
theorem c159tl_closed : every (GhostNGram.checkLocal c159M c159S 1) c159tl.values = true := by
  decide +kernel
theorem c159tr_closed : every (GhostNGram.checkLocal c159M c159S 1) c159tr.values = true := by
  decide +kernel
theorem c159t_closed : every (GhostNGram.checkLocal c159M c159S 1) c159t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c159tl c159tr (by decide +kernel) c159tl_closed c159tr_closed
noncomputable def c159 : VerifiedNonhalting4 := ⟨c159M,
  GhostNGram.check_neverHalts c159M c159S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c159t_closed)⟩
noncomputable def c160M : Machine 4 := unpackMachine4 129493177
noncomputable def c160t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 6 0x30830303c403000f0c0d
noncomputable def c160S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c160t⟩
theorem c160t_closed : every (GhostNGram.checkLocal c160M c160S 1) c160t.values = true := by
  decide +kernel
noncomputable def c160 : VerifiedNonhalting4 := ⟨c160M,
  GhostNGram.check_neverHalts c160M c160S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c160t_closed)⟩
noncomputable def c161M : Machine 4 := unpackMachine4 2817493177
noncomputable def c161t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3003cc0d030830330c7c3100c003c00c40f1
noncomputable def c161S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c161t⟩
theorem c161t_closed : every (GhostNGram.checkLocal c161M c161S 1) c161t.values = true := by
  decide +kernel
noncomputable def c161 : VerifiedNonhalting4 := ⟨c161M,
  GhostNGram.check_neverHalts c161M c161S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c161t_closed)⟩
noncomputable def c162M : Machine 4 := unpackMachine4 4097493177
noncomputable def c162t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c0030c0c0c3303400200c003c03c40c2
noncomputable def c162S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c162t⟩
theorem c162t_closed : every (GhostNGram.checkLocal c162M c162S 1) c162t.values = true := by
  decide +kernel
noncomputable def c162 : VerifiedNonhalting4 := ⟨c162M,
  GhostNGram.check_neverHalts c162M c162S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c162t_closed)⟩
noncomputable def c163M : Machine 4 := unpackMachine4 9217493177
noncomputable def c163t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3003cc0d030830330c7c3100c003c00c40f1
noncomputable def c163S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c163t⟩
theorem c163t_closed : every (GhostNGram.checkLocal c163M c163S 1) c163t.values = true := by
  decide +kernel
noncomputable def c163 : VerifiedNonhalting4 := ⟨c163M,
  GhostNGram.check_neverHalts c163M c163S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c163t_closed)⟩
noncomputable def c164M : Machine 4 := unpackMachine4 14337493177
noncomputable def c164tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xcf1030f000f10ffc03cf00cfc0003c0fcc0333003cc03c30000c0303000cc030f0
noncomputable def c164tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xf3f030fc033f0330c03030030c003f03f340ccd00f343f0d0f034330d0033400c2
noncomputable def c164t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12301) c164tl c164tr
noncomputable def c164S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 1 3 2 0x0), c164t⟩
theorem c164tl_closed : every (GhostNGram.checkLocal c164M c164S 2) c164tl.values = true := by
  decide +kernel
theorem c164tr_closed : every (GhostNGram.checkLocal c164M c164S 2) c164tr.values = true := by
  decide +kernel
theorem c164t_closed : every (GhostNGram.checkLocal c164M c164S 2) c164t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12301) c164tl c164tr (by decide +kernel) c164tl_closed c164tr_closed
noncomputable def c164 : VerifiedNonhalting4 := ⟨c164M,
  GhostNGram.check_neverHalts c164M c164S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c164t_closed)⟩
noncomputable def c165M : Machine 4 := unpackMachine4 15617493177
noncomputable def c165t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc0c20c0c0c3f0c40f100c003c30c4c0d
noncomputable def c165S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c165t⟩
theorem c165t_closed : every (GhostNGram.checkLocal c165M c165S 1) c165t.values = true := by
  decide +kernel
noncomputable def c165 : VerifiedNonhalting4 := ⟨c165M,
  GhostNGram.check_neverHalts c165M c165S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c165t_closed)⟩
noncomputable def c166M : Machine 4 := unpackMachine4 16897493177
noncomputable def c166t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f0308303030cc0d00c003c03c4c02
noncomputable def c166S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c166t⟩
theorem c166t_closed : every (GhostNGram.checkLocal c166M c166S 1) c166t.values = true := by
  decide +kernel
noncomputable def c166 : VerifiedNonhalting4 := ⟨c166M,
  GhostNGram.check_neverHalts c166M c166S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c166t_closed)⟩
noncomputable def c167M : Machine 4 := unpackMachine4 455893177
noncomputable def c167tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3c4f31fcc4c31fcf0031f0c433c30f3c3c0cc003030c3c3000f0f3c
noncomputable def c167tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0cccef3380c23337ccd033bf0dcc34f0df03400dc034c0d0c340cd
noncomputable def c167t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c167tl c167tr
noncomputable def c167S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c167t⟩
theorem c167tl_closed : every (GhostNGram.checkLocal c167M c167S 1) c167tl.values = true := by
  decide +kernel
theorem c167tr_closed : every (GhostNGram.checkLocal c167M c167S 1) c167tr.values = true := by
  decide +kernel
theorem c167t_closed : every (GhostNGram.checkLocal c167M c167S 1) c167t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c167tl c167tr (by decide +kernel) c167tl_closed c167tr_closed
noncomputable def c167 : VerifiedNonhalting4 := ⟨c167M,
  GhostNGram.check_neverHalts c167M c167S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c167t_closed)⟩
noncomputable def c168M : Machine 4 := unpackMachine4 459093177
noncomputable def c168tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf13c3c7f031030c43331fc0f03031000c0003c3c0f0f031
noncomputable def c168tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3c00300c0cf0cefc338c0033003bc00efc03700020030830ce
noncomputable def c168t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12301) c168tl c168tr
noncomputable def c168S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 6 3 2 0xfcf0fc300), c168t⟩
theorem c168tl_closed : every (GhostNGram.checkLocal c168M c168S 2) c168tl.values = true := by
  decide +kernel
theorem c168tr_closed : every (GhostNGram.checkLocal c168M c168S 2) c168tr.values = true := by
  decide +kernel
theorem c168t_closed : every (GhostNGram.checkLocal c168M c168S 2) c168t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12301) c168tl c168tr (by decide +kernel) c168tl_closed c168tr_closed
noncomputable def c168 : VerifiedNonhalting4 := ⟨c168M,
  GhostNGram.check_neverHalts c168M c168S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c168t_closed)⟩
noncomputable def c169M : Machine 4 := unpackMachine4 468693177
noncomputable def c169tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0c4f31fcf003130c7c3c0cf003c00c033030f0f3c
noncomputable def c169tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cce0c0c0c20338ccef034f0d03c7cf13037f0d
noncomputable def c169t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16177) c169tl c169tr
noncomputable def c169S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c169t⟩
theorem c169tl_closed : every (GhostNGram.checkLocal c169M c169S 1) c169tl.values = true := by
  decide +kernel
theorem c169tr_closed : every (GhostNGram.checkLocal c169M c169S 1) c169tr.values = true := by
  decide +kernel
theorem c169t_closed : every (GhostNGram.checkLocal c169M c169S 1) c169t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16177) c169tl c169tr (by decide +kernel) c169tl_closed c169tr_closed
noncomputable def c169 : VerifiedNonhalting4 := ⟨c169M,
  GhostNGram.check_neverHalts c169M c169S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c169t_closed)⟩
noncomputable def c170M : Machine 4 := unpackMachine4 471893177
noncomputable def c170tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f3103c7c310cc4f31f0f003100c003c30f0c31
noncomputable def c170tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cce0c0c0c20338cce0c34f0df3c4c0df037f0d
noncomputable def c170t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3313) c170tl c170tr
noncomputable def c170S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c170t⟩
theorem c170tl_closed : every (GhostNGram.checkLocal c170M c170S 1) c170tl.values = true := by
  decide +kernel
theorem c170tr_closed : every (GhostNGram.checkLocal c170M c170S 1) c170tr.values = true := by
  decide +kernel
theorem c170t_closed : every (GhostNGram.checkLocal c170M c170S 1) c170t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3313) c170tl c170tr (by decide +kernel) c170tl_closed c170tr_closed
noncomputable def c170 : VerifiedNonhalting4 := ⟨c170M,
  GhostNGram.check_neverHalts c170M c170S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c170t_closed)⟩
noncomputable def c171M : Machine 4 := unpackMachine4 475093177
noncomputable def c171tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf034f0df3c7f3103c4c0df0c403130c4c3c00c003cf0f0f31
noncomputable def c171tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc303333bf0e033bcce0c38c0ef0380c200083020038f0e
noncomputable def c171t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16141) c171tl c171tr
noncomputable def c171S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c171t⟩
theorem c171tl_closed : every (GhostNGram.checkLocal c171M c171S 1) c171tl.values = true := by
  decide +kernel
theorem c171tr_closed : every (GhostNGram.checkLocal c171M c171S 1) c171tr.values = true := by
  decide +kernel
theorem c171t_closed : every (GhostNGram.checkLocal c171M c171S 1) c171t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16141) c171tl c171tr (by decide +kernel) c171tl_closed c171tr_closed
noncomputable def c171 : VerifiedNonhalting4 := ⟨c171M,
  GhostNGram.check_neverHalts c171M c171S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c171t_closed)⟩
noncomputable def c172M : Machine 4 := unpackMachine4 484693177
noncomputable def c172tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf31fcc403130c7c31f0f0f3c00c003c30f3f3c
noncomputable def c172tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0c0fe33fbcfe3c37f0df3c4c0df0340c2
noncomputable def c172t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c172tl c172tr
noncomputable def c172S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c172t⟩
theorem c172tl_closed : every (GhostNGram.checkLocal c172M c172S 1) c172tl.values = true := by
  decide +kernel
theorem c172tr_closed : every (GhostNGram.checkLocal c172M c172S 1) c172tr.values = true := by
  decide +kernel
theorem c172t_closed : every (GhostNGram.checkLocal c172M c172S 1) c172t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c172tl c172tr (by decide +kernel) c172tl_closed c172tr_closed
noncomputable def c172 : VerifiedNonhalting4 := ⟨c172M,
  GhostNGram.check_neverHalts c172M c172S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c172t_closed)⟩
noncomputable def c173M : Machine 4 := unpackMachine4 487893177
noncomputable def c173tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c7c313cc7f31f0f003100c003c30f0c31
noncomputable def c173tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30303f8cfef3fbf0d3037c0d3c340c2
noncomputable def c173t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c173tl c173tr
noncomputable def c173S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c173t⟩
theorem c173tl_closed : every (GhostNGram.checkLocal c173M c173S 1) c173tl.values = true := by
  decide +kernel
theorem c173tr_closed : every (GhostNGram.checkLocal c173M c173S 1) c173tr.values = true := by
  decide +kernel
theorem c173t_closed : every (GhostNGram.checkLocal c173M c173S 1) c173t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c173tl c173tr (by decide +kernel) c173tl_closed c173tr_closed
noncomputable def c173 : VerifiedNonhalting4 := ⟨c173M,
  GhostNGram.check_neverHalts c173M c173S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c173t_closed)⟩
noncomputable def c174M : Machine 4 := unpackMachine4 500693177
noncomputable def c174tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fc0cf0f3cfcf0c3c00c03f000f3c3c
noncomputable def c174tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c7f3103c7c31fff003130c4f31
noncomputable def c174tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4092) c174tll c174tlr
noncomputable def c174trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcd3337ccd3f34f0dffc4c0df037f0d
noncomputable def c174trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0cffefffbcfe0f080fe33f83fe
noncomputable def c174tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c174trl c174trr
noncomputable def c174t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c174tl c174tr
noncomputable def c174S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c174t⟩
theorem c174tll_closed : every (GhostNGram.checkLocal c174M c174S 1) c174tll.values = true := by
  decide +kernel
theorem c174tlr_closed : every (GhostNGram.checkLocal c174M c174S 1) c174tlr.values = true := by
  decide +kernel
theorem c174tl_closed : every (GhostNGram.checkLocal c174M c174S 1) c174tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4092) c174tll c174tlr (by decide +kernel) c174tll_closed c174tlr_closed
theorem c174trl_closed : every (GhostNGram.checkLocal c174M c174S 1) c174trl.values = true := by
  decide +kernel
theorem c174trr_closed : every (GhostNGram.checkLocal c174M c174S 1) c174trr.values = true := by
  decide +kernel
theorem c174tr_closed : every (GhostNGram.checkLocal c174M c174S 1) c174tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c174trl c174trr (by decide +kernel) c174trl_closed c174trr_closed
theorem c174t_closed : every (GhostNGram.checkLocal c174M c174S 1) c174t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c174tl c174tr (by decide +kernel) c174tl_closed c174tr_closed
noncomputable def c174 : VerifiedNonhalting4 := ⟨c174M,
  GhostNGram.check_neverHalts c174M c174S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c174t_closed)⟩
noncomputable def c175M : Machine 4 := unpackMachine4 503893177
noncomputable def c175tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cf1fcc40f1f0c403130c4f313cf3c3c0cf003c00c033030f3f3c
noncomputable def c175tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30333fbcfe0308fcdff340fef337f0d3337c0dffc4c0d3c343cd
noncomputable def c175t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c175tl c175tr
noncomputable def c175S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c175t⟩
theorem c175tl_closed : every (GhostNGram.checkLocal c175M c175S 1) c175tl.values = true := by
  decide +kernel
theorem c175tr_closed : every (GhostNGram.checkLocal c175M c175S 1) c175tr.values = true := by
  decide +kernel
theorem c175t_closed : every (GhostNGram.checkLocal c175M c175S 1) c175t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c175tl c175tr (by decide +kernel) c175tl_closed c175tr_closed
noncomputable def c175 : VerifiedNonhalting4 := ⟨c175M,
  GhostNGram.check_neverHalts c175M c175S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c175t_closed)⟩
noncomputable def c176M : Machine 4 := unpackMachine4 507093177
noncomputable def c176tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3c7ff1fcc7c313cc40f100c4f3cfcf0c3c00c003cf0f0c31
noncomputable def c176tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfff83030ff8cfef3f8ffe0f0bfcd030bf0df034f0df3340fe
noncomputable def c176t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c176tl c176tr
noncomputable def c176S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c176t⟩
theorem c176tl_closed : every (GhostNGram.checkLocal c176M c176S 1) c176tl.values = true := by
  decide +kernel
theorem c176tr_closed : every (GhostNGram.checkLocal c176M c176S 1) c176tr.values = true := by
  decide +kernel
theorem c176t_closed : every (GhostNGram.checkLocal c176M c176S 1) c176t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c176tl c176tr (by decide +kernel) c176tl_closed c176tr_closed
noncomputable def c176 : VerifiedNonhalting4 := ⟨c176M,
  GhostNGram.check_neverHalts c176M c176S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c176t_closed)⟩
noncomputable def c177M : Machine 4 := unpackMachine4 772693177
noncomputable def c177t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xccfc0d03080ce03c4cf100c003c30f0c0d
noncomputable def c177S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c177t⟩
theorem c177t_closed : every (GhostNGram.checkLocal c177M c177S 1) c177t.values = true := by
  decide +kernel
noncomputable def c177 : VerifiedNonhalting4 := ⟨c177M,
  GhostNGram.check_neverHalts c177M c177S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c177t_closed)⟩
noncomputable def c178M : Machine 4 := unpackMachine4 775893177
noncomputable def c178t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xce0cccc0df0340c203c4cf100c003c30f000d
noncomputable def c178S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c178t⟩
theorem c178t_closed : every (GhostNGram.checkLocal c178M c178S 1) c178t.values = true := by
  decide +kernel
noncomputable def c178 : VerifiedNonhalting4 := ⟨c178M,
  GhostNGram.check_neverHalts c178M c178S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c178t_closed)⟩
noncomputable def c179M : Machine 4 := unpackMachine4 779093177
noncomputable def c179t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xccc00ce000cc00c23c03400020003830f1fc0c400f10c0c40030000f0303c3c0c4300d
noncomputable def c179S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0xfcf0c0), c179t⟩
theorem c179t_closed : every (GhostNGram.checkLocal c179M c179S 2) c179t.values = true := by
  decide +kernel
noncomputable def c179 : VerifiedNonhalting4 := ⟨c179M,
  GhostNGram.check_neverHalts c179M c179S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c179t_closed)⟩
noncomputable def c180M : Machine 4 := unpackMachine4 788693177
noncomputable def c180t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xce0ccff0df034f0d03080f133c403c00c033030f0c0d
noncomputable def c180S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c180t⟩
theorem c180t_closed : every (GhostNGram.checkLocal c180M c180S 1) c180t.values = true := by
  decide +kernel
noncomputable def c180 : VerifiedNonhalting4 := ⟨c180M,
  GhostNGram.check_neverHalts c180M c180S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c180t_closed)⟩
noncomputable def c181M : Machine 4 := unpackMachine4 791893177
noncomputable def c181t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xce0cccc0df0340c20cc40f100c003c30f0cf1
noncomputable def c181S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c181t⟩
theorem c181t_closed : every (GhostNGram.checkLocal c181M c181S 1) c181t.values = true := by
  decide +kernel
noncomputable def c181 : VerifiedNonhalting4 := ⟨c181M,
  GhostNGram.check_neverHalts c181M c181S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c181t_closed)⟩
noncomputable def c182M : Machine 4 := unpackMachine4 795093177
noncomputable def c182tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf034f0df3c40f133c4c0d3cc4c31f0c4c3c00c003cf0f3f31
noncomputable def c182tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcc333333bf0e033bcce0c38c0ef0380c200083020038f0e
noncomputable def c182t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16141) c182tl c182tr
noncomputable def c182S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c182t⟩
theorem c182tl_closed : every (GhostNGram.checkLocal c182M c182S 1) c182tl.values = true := by
  decide +kernel
theorem c182tr_closed : every (GhostNGram.checkLocal c182M c182S 1) c182tr.values = true := by
  decide +kernel
theorem c182t_closed : every (GhostNGram.checkLocal c182M c182S 1) c182t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16141) c182tl c182tr (by decide +kernel) c182tl_closed c182tr_closed
noncomputable def c182 : VerifiedNonhalting4 := ⟨c182M,
  GhostNGram.check_neverHalts c182M c182S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c182t_closed)⟩
noncomputable def c183M : Machine 4 := unpackMachine4 798293177
noncomputable def c183t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xccfc0d03080ce03c4cf100c003c30f0c0d
noncomputable def c183S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c183t⟩
theorem c183t_closed : every (GhostNGram.checkLocal c183M c183S 1) c183t.values = true := by
  decide +kernel
noncomputable def c183 : VerifiedNonhalting4 := ⟨c183M,
  GhostNGram.check_neverHalts c183M c183S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c183t_closed)⟩
noncomputable def c184M : Machine 4 := unpackMachine4 804693177
noncomputable def c184t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xccfc0d03080fe03c4cf100c003c30f0c0d
noncomputable def c184S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c184t⟩
theorem c184t_closed : every (GhostNGram.checkLocal c184M c184S 1) c184t.values = true := by
  decide +kernel
noncomputable def c184 : VerifiedNonhalting4 := ⟨c184M,
  GhostNGram.check_neverHalts c184M c184S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c184t_closed)⟩
noncomputable def c185M : Machine 4 := unpackMachine4 807893177
noncomputable def c185t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xccfc0d03080fe03c4cf100c003c30f0c0d
noncomputable def c185S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c185t⟩
theorem c185t_closed : every (GhostNGram.checkLocal c185M c185S 1) c185t.values = true := by
  decide +kernel
noncomputable def c185 : VerifiedNonhalting4 := ⟨c185M,
  GhostNGram.check_neverHalts c185M c185S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c185t_closed)⟩
noncomputable def c186M : Machine 4 := unpackMachine4 820693177
noncomputable def c186tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fc40f133c43f130f033c00c03f000f0f3c
noncomputable def c186tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xccffcd03080fe3337ccdf034f0dfc34fcd
noncomputable def c186t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c186tl c186tr
noncomputable def c186S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c186t⟩
theorem c186tl_closed : every (GhostNGram.checkLocal c186M c186S 1) c186tl.values = true := by
  decide +kernel
theorem c186tr_closed : every (GhostNGram.checkLocal c186M c186S 1) c186tr.values = true := by
  decide +kernel
theorem c186t_closed : every (GhostNGram.checkLocal c186M c186S 1) c186t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c186tl c186tr (by decide +kernel) c186tl_closed c186tr_closed
noncomputable def c186 : VerifiedNonhalting4 := ⟨c186M,
  GhostNGram.check_neverHalts c186M c186S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c186t_closed)⟩
noncomputable def c187M : Machine 4 := unpackMachine4 823893177
noncomputable def c187t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33303080fefc37c0d3c34ccd0fc40f133c4c3c00c003c0cf0c0d
noncomputable def c187S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c187t⟩
theorem c187t_closed : every (GhostNGram.checkLocal c187M c187S 1) c187t.values = true := by
  decide +kernel
noncomputable def c187 : VerifiedNonhalting4 := ⟨c187M,
  GhostNGram.check_neverHalts c187M c187S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c187t_closed)⟩
noncomputable def c188M : Machine 4 := unpackMachine4 827093177
noncomputable def c188tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3034cf13fc4f3c00c003c30f00f1
noncomputable def c188tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xccc3c203fbfcd3c37f0df3340c2
noncomputable def c188t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15373) c188tl c188tr
noncomputable def c188S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c188t⟩
theorem c188tl_closed : every (GhostNGram.checkLocal c188M c188S 1) c188tl.values = true := by
  decide +kernel
theorem c188tr_closed : every (GhostNGram.checkLocal c188M c188S 1) c188tr.values = true := by
  decide +kernel
theorem c188t_closed : every (GhostNGram.checkLocal c188M c188S 1) c188t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15373) c188tl c188tr (by decide +kernel) c188tl_closed c188tr_closed
noncomputable def c188 : VerifiedNonhalting4 := ⟨c188M,
  GhostNGram.check_neverHalts c188M c188S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c188t_closed)⟩
noncomputable def c189M : Machine 4 := unpackMachine4 830293177
noncomputable def c189t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f303f83333334f0dfc340c230340f133c4c3c00c003c0cf3c0d
noncomputable def c189S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c189t⟩
theorem c189t_closed : every (GhostNGram.checkLocal c189M c189S 1) c189t.values = true := by
  decide +kernel
noncomputable def c189 : VerifiedNonhalting4 := ⟨c189M,
  GhostNGram.check_neverHalts c189M c189S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c189t_closed)⟩
noncomputable def c190M : Machine 4 := unpackMachine4 3393493177
noncomputable def c190t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3ccc20cccc0d00c003c03c40c2
noncomputable def c190S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c190t⟩
theorem c190t_closed : every (GhostNGram.checkLocal c190M c190S 1) c190t.values = true := by
  decide +kernel
noncomputable def c190 : VerifiedNonhalting4 := ⟨c190M,
  GhostNGram.check_neverHalts c190M c190S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c190t_closed)⟩
noncomputable def c191M : Machine 4 := unpackMachine4 3457493177
noncomputable def c191tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc308cc2c3c4c0d0308c31f0c703c00c003cc0c40f1
noncomputable def c191tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf0ffc3fc0f0c3f30ffccccf30ccf3333ccfcf3
noncomputable def c191t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15554) c191tl c191tr
noncomputable def c191S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c191t⟩
theorem c191tl_closed : every (GhostNGram.checkLocal c191M c191S 1) c191tl.values = true := by
  decide +kernel
theorem c191tr_closed : every (GhostNGram.checkLocal c191M c191S 1) c191tr.values = true := by
  decide +kernel
theorem c191t_closed : every (GhostNGram.checkLocal c191M c191S 1) c191t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15554) c191tl c191tr (by decide +kernel) c191tl_closed c191tr_closed
noncomputable def c191 : VerifiedNonhalting4 := ⟨c191M,
  GhostNGram.check_neverHalts c191M c191S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c191t_closed)⟩
noncomputable def c192M : Machine 4 := unpackMachine4 4737493177
noncomputable def c192t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf3f03cc33f0cc333303700200c003c03c40c2
noncomputable def c192S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c192t⟩
theorem c192t_closed : every (GhostNGram.checkLocal c192M c192S 1) c192t.values = true := by
  decide +kernel
noncomputable def c192 : VerifiedNonhalting4 := ⟨c192M,
  GhostNGram.check_neverHalts c192M c192S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c192t_closed)⟩
noncomputable def c193M : Machine 4 := unpackMachine4 9857493177
noncomputable def c193t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03c33333ccc0d00c003c03c40c2
noncomputable def c193S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c193t⟩
theorem c193t_closed : every (GhostNGram.checkLocal c193M c193S 1) c193t.values = true := by
  decide +kernel
noncomputable def c193 : VerifiedNonhalting4 := ⟨c193M,
  GhostNGram.check_neverHalts c193M c193S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c193t_closed)⟩
noncomputable def c194M : Machine 4 := unpackMachine4 16257493177
noncomputable def c194t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3f030833333cc0f100c003cf0c4c0d
noncomputable def c194S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c194t⟩
theorem c194t_closed : every (GhostNGram.checkLocal c194M c194S 1) c194t.values = true := by
  decide +kernel
noncomputable def c194 : VerifiedNonhalting4 := ⟨c194M,
  GhostNGram.check_neverHalts c194M c194S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c194t_closed)⟩
noncomputable def c195M : Machine 4 := unpackMachine4 17537493177
noncomputable def c195t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0fc33333ccc3f3037c0200c003c03c40c2
noncomputable def c195S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c195t⟩
theorem c195t_closed : every (GhostNGram.checkLocal c195M c195S 1) c195t.values = true := by
  decide +kernel
noncomputable def c195 : VerifiedNonhalting4 := ⟨c195M,
  GhostNGram.check_neverHalts c195M c195S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c195t_closed)⟩
noncomputable def c196M : Machine 4 := unpackMachine4 22657493177
noncomputable def c196t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0fff3f030833333ccc0d3c3433c00c003c03c4ccd
noncomputable def c196S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c196t⟩
theorem c196t_closed : every (GhostNGram.checkLocal c196M c196S 1) c196t.values = true := by
  decide +kernel
noncomputable def c196 : VerifiedNonhalting4 := ⟨c196M,
  GhostNGram.check_neverHalts c196M c196S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c196t_closed)⟩
noncomputable def c197M : Machine 4 := unpackMachine4 3854613177
noncomputable def c197tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3c40c3c0f0f0003c0cfc03ff00c0f030f003cc03f3000cc000300c0c03c300ccc03cf0
noncomputable def c197tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x303c00ce0003c0f32030c80332003c80fcd0333403cd0fc34300d0f034330d003340032
noncomputable def c197t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3313) c197tl c197tr
noncomputable def c197S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 1 3 2 0x0), c197t⟩
theorem c197tl_closed : every (GhostNGram.checkLocal c197M c197S 2) c197tl.values = true := by
  decide +kernel
theorem c197tr_closed : every (GhostNGram.checkLocal c197M c197S 2) c197tr.values = true := by
  decide +kernel
theorem c197t_closed : every (GhostNGram.checkLocal c197M c197S 2) c197t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3313) c197tl c197tr (by decide +kernel) c197tl_closed c197tr_closed
noncomputable def c197 : VerifiedNonhalting4 := ⟨c197M,
  GhostNGram.check_neverHalts c197M c197S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c197t_closed)⟩
noncomputable def c198M : Machine 4 := unpackMachine4 16654613177
noncomputable def c198tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x33032cc33430320c034f33c003c430cd30cf0f03c00cf0003c000c0f0300c0f0333c
noncomputable def c198tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xc33f300fc033fcf3380cce0f338003f0c33b3cf2003380cf20c3cb30f20f3cb30ce
noncomputable def c198t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 242) c198tl c198tr
noncomputable def c198S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xcc3300), c198t⟩
theorem c198tl_closed : every (GhostNGram.checkLocal c198M c198S 2) c198tl.values = true := by
  decide +kernel
theorem c198tr_closed : every (GhostNGram.checkLocal c198M c198S 2) c198tr.values = true := by
  decide +kernel
theorem c198t_closed : every (GhostNGram.checkLocal c198M c198S 2) c198t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 242) c198tl c198tr (by decide +kernel) c198tl_closed c198tr_closed
noncomputable def c198 : VerifiedNonhalting4 := ⟨c198M,
  GhostNGram.check_neverHalts c198M c198S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c198t_closed)⟩
noncomputable def c199M : Machine 4 := unpackMachine4 158613177
noncomputable def c199t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0c0f203380f100c003c30f0c0d
noncomputable def c199S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c199t⟩
theorem c199t_closed : every (GhostNGram.checkLocal c199M c199S 1) c199t.values = true := by
  decide +kernel
noncomputable def c199 : VerifiedNonhalting4 := ⟨c199M,
  GhostNGram.check_neverHalts c199M c199S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c199t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part158

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part158
noncomputable def c200M : Machine 4 := unpackMachine4 798613177
noncomputable def c200t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xccfc0d03c80ce03c4cf100c003c30f0c0d
noncomputable def c200S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c200t⟩
theorem c200t_closed : every (GhostNGram.checkLocal c200M c200S 1) c200t.values = true := by
  decide +kernel
noncomputable def c200 : VerifiedNonhalting4 := ⟨c200M,
  GhostNGram.check_neverHalts c200M c200S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c200t_closed)⟩
noncomputable def c201M : Machine 4 := unpackMachine4 3886613177
noncomputable def c201tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcfcc333300fcc00330000c33030cf0c03330
noncomputable def c201tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c40c3c0f0f0003ccf3c333f0cffc0303c
noncomputable def c201tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209136) c201tll c201tlr
noncomputable def c201trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30f340ccd333343f0d0c0343c0d0cc34c0cd
noncomputable def c201trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf03c00fe0c03ccf32300c8cc3230cc800f2
noncomputable def c201tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53197) c201trl c201trr
noncomputable def c201t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3313) c201tl c201tr
noncomputable def c201S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c201t⟩
theorem c201tll_closed : every (GhostNGram.checkLocal c201M c201S 2) c201tll.values = true := by
  decide +kernel
theorem c201tlr_closed : every (GhostNGram.checkLocal c201M c201S 2) c201tlr.values = true := by
  decide +kernel
theorem c201tl_closed : every (GhostNGram.checkLocal c201M c201S 2) c201tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209136) c201tll c201tlr (by decide +kernel) c201tll_closed c201tlr_closed
theorem c201trl_closed : every (GhostNGram.checkLocal c201M c201S 2) c201trl.values = true := by
  decide +kernel
theorem c201trr_closed : every (GhostNGram.checkLocal c201M c201S 2) c201trr.values = true := by
  decide +kernel
theorem c201tr_closed : every (GhostNGram.checkLocal c201M c201S 2) c201tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53197) c201trl c201trr (by decide +kernel) c201trl_closed c201trr_closed
theorem c201t_closed : every (GhostNGram.checkLocal c201M c201S 2) c201t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3313) c201tl c201tr (by decide +kernel) c201tl_closed c201tr_closed
noncomputable def c201 : VerifiedNonhalting4 := ⟨c201M,
  GhostNGram.check_neverHalts c201M c201S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c201t_closed)⟩
noncomputable def c202M : Machine 4 := unpackMachine4 16686613177
noncomputable def c202tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3c0cbf0323c33400f10c037f0cd3ccf3f03c0ccf0003c000c3f0300c0f3f33c
noncomputable def c202tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3ccfff33ffc0fffcfe0c0fc333f0f3fbf0fe033f800fe3c3cbf0f23c3f8fcfe
noncomputable def c202t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 242) c202tl c202tr
noncomputable def c202S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xfcf0c0), c202t⟩
theorem c202tl_closed : every (GhostNGram.checkLocal c202M c202S 2) c202tl.values = true := by
  decide +kernel
theorem c202tr_closed : every (GhostNGram.checkLocal c202M c202S 2) c202tr.values = true := by
  decide +kernel
theorem c202t_closed : every (GhostNGram.checkLocal c202M c202S 2) c202t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 242) c202tl c202tr (by decide +kernel) c202tl_closed c202tr_closed
noncomputable def c202 : VerifiedNonhalting4 := ⟨c202M,
  GhostNGram.check_neverHalts c202M c202S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c202t_closed)⟩
noncomputable def c203M : Machine 4 := unpackMachine4 510613177
noncomputable def c203tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc40f133c4f3c00c003c30f0331
noncomputable def c203tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0c0f203fbccdf034f0dfc37fcd
noncomputable def c203t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c203tl c203tr
noncomputable def c203S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c203t⟩
theorem c203tl_closed : every (GhostNGram.checkLocal c203M c203S 1) c203tl.values = true := by
  decide +kernel
theorem c203tr_closed : every (GhostNGram.checkLocal c203M c203S 1) c203tr.values = true := by
  decide +kernel
theorem c203t_closed : every (GhostNGram.checkLocal c203M c203S 1) c203t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c203tl c203tr (by decide +kernel) c203tl_closed c203tr_closed
noncomputable def c203 : VerifiedNonhalting4 := ⟨c203M,
  GhostNGram.check_neverHalts c203M c203S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c203t_closed)⟩
noncomputable def c204M : Machine 4 := unpackMachine4 78933177
noncomputable def c204t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c0ec00fcf2c3c8cf2303b0f1303703c00c003c03c40f2
noncomputable def c204S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c204t⟩
theorem c204t_closed : every (GhostNGram.checkLocal c204M c204S 1) c204t.values = true := by
  decide +kernel
noncomputable def c204 : VerifiedNonhalting4 := ⟨c204M,
  GhostNGram.check_neverHalts c204M c204S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c204t_closed)⟩
noncomputable def c205M : Machine 4 := unpackMachine4 398933177
noncomputable def c205t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30c3c00f30330380cd03c8f0e303403c03c433000c0c303cc0f0d
noncomputable def c205S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c205t⟩
theorem c205t_closed : every (GhostNGram.checkLocal c205M c205S 1) c205t.values = true := by
  decide +kernel
noncomputable def c205 : VerifiedNonhalting4 := ⟨c205M,
  GhostNGram.check_neverHalts c205M c205S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c205t_closed)⟩
noncomputable def c206M : Machine 4 := unpackMachine4 718933177
noncomputable def c206tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x33c40c3c003c73ff0cf3c333f0000f33f30cccc03f3000cc00030cc0c33c300ccc330f0
noncomputable def c206tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xcf33330ccc3330f03800f20c038c03330f340ccd333343f0d0f034330d30334cfcd
noncomputable def c206t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12301) c206tl c206tr
noncomputable def c206S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c206t⟩
theorem c206tl_closed : every (GhostNGram.checkLocal c206M c206S 2) c206tl.values = true := by
  decide +kernel
theorem c206tr_closed : every (GhostNGram.checkLocal c206M c206S 2) c206tr.values = true := by
  decide +kernel
theorem c206t_closed : every (GhostNGram.checkLocal c206M c206S 2) c206t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12301) c206tl c206tr (by decide +kernel) c206tl_closed c206tr_closed
noncomputable def c206 : VerifiedNonhalting4 := ⟨c206M,
  GhostNGram.check_neverHalts c206M c206S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c206t_closed)⟩
noncomputable def c207M : Machine 4 := unpackMachine4 1038933177
noncomputable def c207t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcfcf333c3ccf0e03c8c0ec0ccf0d03c4c0d3fc00300cc0cf000f03cd
noncomputable def c207S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c207t⟩
theorem c207t_closed : every (GhostNGram.checkLocal c207M c207S 1) c207t.values = true := by
  decide +kernel
noncomputable def c207 : VerifiedNonhalting4 := ⟨c207M,
  GhostNGram.check_neverHalts c207M c207S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c207t_closed)⟩
noncomputable def c208M : Machine 4 := unpackMachine4 494933177
noncomputable def c208t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3c0303c8c3e03c403000f0c0d
noncomputable def c208S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c208t⟩
theorem c208t_closed : every (GhostNGram.checkLocal c208M c208S 1) c208t.values = true := by
  decide +kernel
noncomputable def c208 : VerifiedNonhalting4 := ⟨c208M,
  GhostNGram.check_neverHalts c208M c208S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c208t_closed)⟩
noncomputable def c209M : Machine 4 := unpackMachine4 1134933177
noncomputable def c209t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff3fccfcf33cf80f230fbc333334c0d3c3433c00c003c03c4fcd
noncomputable def c209S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c209t⟩
theorem c209t_closed : every (GhostNGram.checkLocal c209M c209S 1) c209t.values = true := by
  decide +kernel
noncomputable def c209 : VerifiedNonhalting4 := ⟨c209M,
  GhostNGram.check_neverHalts c209M c209S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c209t_closed)⟩
noncomputable def c210M : Machine 4 := unpackMachine4 4226293177
noncomputable def c210t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x303fc0ff3cb0f233c8c03c0cb0f1303703c00c003c03c40f2
noncomputable def c210S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c210t⟩
theorem c210t_closed : every (GhostNGram.checkLocal c210M c210S 1) c210t.values = true := by
  decide +kernel
noncomputable def c210 : VerifiedNonhalting4 := ⟨c210M,
  GhostNGram.check_neverHalts c210M c210S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c210t_closed)⟩
noncomputable def c211M : Machine 4 := unpackMachine4 4290293177
noncomputable def c211tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x330343c0d033c4c00d0c034003c030f03c30000c0303000cc000f1
noncomputable def c211tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc03c3c0fcf00f3303cc30cc332003c8c0320cc3400cd330cb3003
noncomputable def c211t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49933) c211tl c211tr
noncomputable def c211S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xccc00), (unpackWindows 3 3 2 0x3300), c211t⟩
theorem c211tl_closed : every (GhostNGram.checkLocal c211M c211S 2) c211tl.values = true := by
  decide +kernel
theorem c211tr_closed : every (GhostNGram.checkLocal c211M c211S 2) c211tr.values = true := by
  decide +kernel
theorem c211t_closed : every (GhostNGram.checkLocal c211M c211S 2) c211t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49933) c211tl c211tr (by decide +kernel) c211tl_closed c211tr_closed
noncomputable def c211 : VerifiedNonhalting4 := ⟨c211M,
  GhostNGram.check_neverHalts c211M c211S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c211t_closed)⟩
noncomputable def c212M : Machine 4 := unpackMachine4 4546293177
noncomputable def c212tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x300c800f20c03430cdcc334c33cf0cf0003c000c0f03000cf000f1
noncomputable def c212tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3cc3ff30f0c03f300f0cc3cfcf2ff3c83cf2f03c80cf2cf3cb3033
noncomputable def c212t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49394) c212tl c212tr
noncomputable def c212S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 7 3 2 0x3f3f30fc300), c212t⟩
theorem c212tl_closed : every (GhostNGram.checkLocal c212M c212S 2) c212tl.values = true := by
  decide +kernel
theorem c212tr_closed : every (GhostNGram.checkLocal c212M c212S 2) c212tr.values = true := by
  decide +kernel
theorem c212t_closed : every (GhostNGram.checkLocal c212M c212S 2) c212t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49394) c212tl c212tr (by decide +kernel) c212tl_closed c212tr_closed
noncomputable def c212 : VerifiedNonhalting4 := ⟨c212M,
  GhostNGram.check_neverHalts c212M c212S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c212t_closed)⟩
noncomputable def c213M : Machine 4 := unpackMachine4 4930293177
noncomputable def c213tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x30f340ccd333343f0d0f034330d303340cf1030f000f10fcc0003000cc03330000f0300d
noncomputable def c213tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3c0fcffcc300fcf3cf3f33cc3cf33f3cf0cc00f2cc0ccc332300c8cc3233ccb3333
noncomputable def c213t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53197) c213tl c213tr
noncomputable def c213S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c213t⟩
theorem c213tl_closed : every (GhostNGram.checkLocal c213M c213S 2) c213tl.values = true := by
  decide +kernel
theorem c213tr_closed : every (GhostNGram.checkLocal c213M c213S 2) c213tr.values = true := by
  decide +kernel
theorem c213t_closed : every (GhostNGram.checkLocal c213M c213S 2) c213t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53197) c213tl c213tr (by decide +kernel) c213tl_closed c213tr_closed
noncomputable def c213 : VerifiedNonhalting4 := ⟨c213M,
  GhostNGram.check_neverHalts c213M c213S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c213t_closed)⟩
noncomputable def c214M : Machine 4 := unpackMachine4 5186293177
noncomputable def c214t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc0ff03fcf2c3c8cf2c00f0f1303703c00c003c03c40f2
noncomputable def c214S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c214t⟩
theorem c214t_closed : every (GhostNGram.checkLocal c214M c214S 1) c214t.values = true := by
  decide +kernel
noncomputable def c214 : VerifiedNonhalting4 := ⟨c214M,
  GhostNGram.check_neverHalts c214M c214S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c214t_closed)⟩
noncomputable def c215M : Machine 4 := unpackMachine4 5506293177
noncomputable def c215t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf0fc30cc0fc00c0cd03cb303303403c03c433000c0c303cc0f0d
noncomputable def c215S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c215t⟩
theorem c215t_closed : every (GhostNGram.checkLocal c215M c215S 1) c215t.values = true := by
  decide +kernel
noncomputable def c215 : VerifiedNonhalting4 := ⟨c215M,
  GhostNGram.check_neverHalts c215M c215S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c215t_closed)⟩
noncomputable def c216M : Machine 4 := unpackMachine4 5826293177
noncomputable def c216tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x33c40c3c003c73ff0cf3c333f0000f33f30cccc03f3000cc00030cc0c33c300ccc330f0
noncomputable def c216tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3c0f33ccc300f330cc00f2300ccc33330f340ccd333343f0d0f034330d30334cfcd
noncomputable def c216t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12301) c216tl c216tr
noncomputable def c216S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c216t⟩
theorem c216tl_closed : every (GhostNGram.checkLocal c216M c216S 2) c216tl.values = true := by
  decide +kernel
theorem c216tr_closed : every (GhostNGram.checkLocal c216M c216S 2) c216tr.values = true := by
  decide +kernel
theorem c216t_closed : every (GhostNGram.checkLocal c216M c216S 2) c216t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12301) c216tl c216tr (by decide +kernel) c216tl_closed c216tr_closed
noncomputable def c216 : VerifiedNonhalting4 := ⟨c216M,
  GhostNGram.check_neverHalts c216M c216S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c216t_closed)⟩
noncomputable def c217M : Machine 4 := unpackMachine4 6146293177
noncomputable def c217t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3c3f3f3303f33303cb033c3ccf0d03c4c0d3fc00300cc0cf000f03cd
noncomputable def c217S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c217t⟩
theorem c217t_closed : every (GhostNGram.checkLocal c217M c217S 1) c217t.values = true := by
  decide +kernel
noncomputable def c217 : VerifiedNonhalting4 := ⟨c217M,
  GhostNGram.check_neverHalts c217M c217S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c217t_closed)⟩
noncomputable def c218M : Machine 4 := unpackMachine4 14082293177
noncomputable def c218t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf3f03c8c3f3334c0d3c34fcd0cf3ff000f3f3000c3c30f3c00f1
noncomputable def c218S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c218t⟩
theorem c218t_closed : every (GhostNGram.checkLocal c218M c218S 1) c218t.values = true := by
  decide +kernel
noncomputable def c218 : VerifiedNonhalting4 := ⟨c218M,
  GhostNGram.check_neverHalts c218M c218S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c218t_closed)⟩
noncomputable def c219M : Machine 4 := unpackMachine4 18370293177
noncomputable def c219t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc3f03cbc0303c403000f0c0d
noncomputable def c219S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c219t⟩
theorem c219t_closed : every (GhostNGram.checkLocal c219M c219S 1) c219t.values = true := by
  decide +kernel
noncomputable def c219 : VerifiedNonhalting4 := ⟨c219M,
  GhostNGram.check_neverHalts c219M c219S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c219t_closed)⟩
noncomputable def c220M : Machine 4 := unpackMachine4 19010293177
noncomputable def c220t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf3fffccc3ffccc0f2f0cfcf33334c0d3c3433c00c003c03c4fcd
noncomputable def c220S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c220t⟩
theorem c220t_closed : every (GhostNGram.checkLocal c220M c220S 1) c220t.values = true := by
  decide +kernel
noncomputable def c220 : VerifiedNonhalting4 := ⟨c220M,
  GhostNGram.check_neverHalts c220M c220S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c220t_closed)⟩
noncomputable def c221M : Machine 4 := unpackMachine4 201493177
noncomputable def c221t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0c0f2033800d00c003c03c4c0d
noncomputable def c221S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c221t⟩
theorem c221t_closed : every (GhostNGram.checkLocal c221M c221S 1) c221t.values = true := by
  decide +kernel
noncomputable def c221 : VerifiedNonhalting4 := ⟨c221M,
  GhostNGram.check_neverHalts c221M c221S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c221t_closed)⟩
noncomputable def c222M : Machine 4 := unpackMachine4 217493177
noncomputable def c222t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xce0f0cc0df0340f20cc40f100c003c30f0cf1
noncomputable def c222S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c222t⟩
theorem c222t_closed : every (GhostNGram.checkLocal c222M c222S 1) c222t.values = true := by
  decide +kernel
noncomputable def c222 : VerifiedNonhalting4 := ⟨c222M,
  GhostNGram.check_neverHalts c222M c222S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c222t_closed)⟩
noncomputable def c223M : Machine 4 := unpackMachine4 233493177
noncomputable def c223t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3c303c80fe03c403000f0c0d
noncomputable def c223S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c223t⟩
theorem c223t_closed : every (GhostNGram.checkLocal c223M c223S 1) c223t.values = true := by
  decide +kernel
noncomputable def c223 : VerifiedNonhalting4 := ⟨c223M,
  GhostNGram.check_neverHalts c223M c223S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c223t_closed)⟩
noncomputable def c224M : Machine 4 := unpackMachine4 2819093177
noncomputable def c224t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c0f20f0c00d00c003c03c4c0d
noncomputable def c224S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c224t⟩
theorem c224t_closed : every (GhostNGram.checkLocal c224M c224S 1) c224t.values = true := by
  decide +kernel
noncomputable def c224 : VerifiedNonhalting4 := ⟨c224M,
  GhostNGram.check_neverHalts c224M c224S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c224t_closed)⟩
noncomputable def c225M : Machine 4 := unpackMachine4 15619093177
noncomputable def c225t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xff03c83c303c403000f0c0d
noncomputable def c225S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c225t⟩
theorem c225t_closed : every (GhostNGram.checkLocal c225M c225S 1) c225t.values = true := by
  decide +kernel
noncomputable def c225 : VerifiedNonhalting4 := ⟨c225M,
  GhostNGram.check_neverHalts c225M c225S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c225t_closed)⟩
noncomputable def c226M : Machine 4 := unpackMachine4 454293177
noncomputable def c226tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff10cc40f133c433c00c003c30f0f3c
noncomputable def c226tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0c0f2033bccdf034f0dfc37fcd
noncomputable def c226t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c226tl c226tr
noncomputable def c226S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c226t⟩
theorem c226tl_closed : every (GhostNGram.checkLocal c226M c226S 1) c226tl.values = true := by
  decide +kernel
theorem c226tr_closed : every (GhostNGram.checkLocal c226M c226S 1) c226tr.values = true := by
  decide +kernel
theorem c226t_closed : every (GhostNGram.checkLocal c226M c226S 1) c226t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c226tl c226tr (by decide +kernel) c226tl_closed c226tr_closed
noncomputable def c226 : VerifiedNonhalting4 := ⟨c226M,
  GhostNGram.check_neverHalts c226M c226S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c226t_closed)⟩
noncomputable def c227M : Machine 4 := unpackMachine4 457493177
noncomputable def c227tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xd03c4cf13fc4f3c00c003c30f0331
noncomputable def c227tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3ff340f2033bf0df03430d3c37ccd
noncomputable def c227t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c227tl c227tr
noncomputable def c227S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c227t⟩
theorem c227tl_closed : every (GhostNGram.checkLocal c227M c227S 1) c227tl.values = true := by
  decide +kernel
theorem c227tr_closed : every (GhostNGram.checkLocal c227M c227S 1) c227tr.values = true := by
  decide +kernel
theorem c227t_closed : every (GhostNGram.checkLocal c227M c227S 1) c227t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c227tl c227tr (by decide +kernel) c227tl_closed c227tr_closed
noncomputable def c227 : VerifiedNonhalting4 := ⟨c227M,
  GhostNGram.check_neverHalts c227M c227S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c227t_closed)⟩
noncomputable def c228M : Machine 4 := unpackMachine4 460693177
noncomputable def c228tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c0d3c34cf13fc4c0d3cf033100c003c30f00f1
noncomputable def c228tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc30f0c00e0c380ce0cc80f2f337fcd00c83f2
noncomputable def c228t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16141) c228tl c228tr
noncomputable def c228S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c228t⟩
theorem c228tl_closed : every (GhostNGram.checkLocal c228M c228S 1) c228tl.values = true := by
  decide +kernel
theorem c228tr_closed : every (GhostNGram.checkLocal c228M c228S 1) c228tr.values = true := by
  decide +kernel
theorem c228t_closed : every (GhostNGram.checkLocal c228M c228S 1) c228t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16141) c228tl c228tr (by decide +kernel) c228tl_closed c228tr_closed
noncomputable def c228 : VerifiedNonhalting4 := ⟨c228M,
  GhostNGram.check_neverHalts c228M c228S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c228t_closed)⟩
noncomputable def c229M : Machine 4 := unpackMachine4 470293177
noncomputable def c229tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff10cc40f133c4c3c00c033000f0f3c
noncomputable def c229tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0c0f2033bccdf034f0dfc37fcd
noncomputable def c229t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c229tl c229tr
noncomputable def c229S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c229t⟩
theorem c229tl_closed : every (GhostNGram.checkLocal c229M c229S 1) c229tl.values = true := by
  decide +kernel
theorem c229tr_closed : every (GhostNGram.checkLocal c229M c229S 1) c229tr.values = true := by
  decide +kernel
theorem c229t_closed : every (GhostNGram.checkLocal c229M c229S 1) c229t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c229tl c229tr (by decide +kernel) c229tl_closed c229tr_closed
noncomputable def c229 : VerifiedNonhalting4 := ⟨c229M,
  GhostNGram.check_neverHalts c229M c229S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c229t_closed)⟩
noncomputable def c230M : Machine 4 := unpackMachine4 473493177
noncomputable def c230tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc40f133c4f3c00c003c30f0331
noncomputable def c230tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0c0f2033bccdf034f0dfc37fcd
noncomputable def c230t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c230tl c230tr
noncomputable def c230S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c230t⟩
theorem c230tl_closed : every (GhostNGram.checkLocal c230M c230S 1) c230tl.values = true := by
  decide +kernel
theorem c230tr_closed : every (GhostNGram.checkLocal c230M c230S 1) c230tr.values = true := by
  decide +kernel
theorem c230t_closed : every (GhostNGram.checkLocal c230M c230S 1) c230t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c230tl c230tr (by decide +kernel) c230tl_closed c230tr_closed
noncomputable def c230 : VerifiedNonhalting4 := ⟨c230M,
  GhostNGram.check_neverHalts c230M c230S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c230t_closed)⟩
noncomputable def c231M : Machine 4 := unpackMachine4 476693177
noncomputable def c231tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0d03c4cf13fc4f3c00c003c30f0331
noncomputable def c231tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c303c80ce030ffcd3c37f0df334332
noncomputable def c231t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15373) c231tl c231tr
noncomputable def c231S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c231t⟩
theorem c231tl_closed : every (GhostNGram.checkLocal c231M c231S 1) c231tl.values = true := by
  decide +kernel
theorem c231tr_closed : every (GhostNGram.checkLocal c231M c231S 1) c231tr.values = true := by
  decide +kernel
theorem c231t_closed : every (GhostNGram.checkLocal c231M c231S 1) c231t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15373) c231tl c231tr (by decide +kernel) c231tl_closed c231tr_closed
noncomputable def c231 : VerifiedNonhalting4 := ⟨c231M,
  GhostNGram.check_neverHalts c231M c231S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c231t_closed)⟩
noncomputable def c232M : Machine 4 := unpackMachine4 486293177
noncomputable def c232tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc40f133c4f3c00c003c30f0331
noncomputable def c232tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0c0f203fbccdf034f0dfc37fcd
noncomputable def c232t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c232tl c232tr
noncomputable def c232S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c232t⟩
theorem c232tl_closed : every (GhostNGram.checkLocal c232M c232S 1) c232tl.values = true := by
  decide +kernel
theorem c232tr_closed : every (GhostNGram.checkLocal c232M c232S 1) c232tr.values = true := by
  decide +kernel
theorem c232t_closed : every (GhostNGram.checkLocal c232M c232S 1) c232t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c232tl c232tr (by decide +kernel) c232tl_closed c232tr_closed
noncomputable def c232 : VerifiedNonhalting4 := ⟨c232M,
  GhostNGram.check_neverHalts c232M c232S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c232t_closed)⟩
noncomputable def c233M : Machine 4 := unpackMachine4 489493177
noncomputable def c233tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc40f133c4f3c00c003c30f0331
noncomputable def c233tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0c0f203fbccdf034f0dfc37fcd
noncomputable def c233t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c233tl c233tr
noncomputable def c233S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c233t⟩
theorem c233tl_closed : every (GhostNGram.checkLocal c233M c233S 1) c233tl.values = true := by
  decide +kernel
theorem c233tr_closed : every (GhostNGram.checkLocal c233M c233S 1) c233tr.values = true := by
  decide +kernel
theorem c233t_closed : every (GhostNGram.checkLocal c233M c233S 1) c233t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c233tl c233tr (by decide +kernel) c233tl_closed c233tr_closed
noncomputable def c233 : VerifiedNonhalting4 := ⟨c233M,
  GhostNGram.check_neverHalts c233M c233S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c233t_closed)⟩
noncomputable def c234M : Machine 4 := unpackMachine4 502293177
noncomputable def c234tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f13fc433103c4cf130f033c00c03f000f0f3c
noncomputable def c234tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0ffcd03c80fe3337ccdf034f0dfc34fcd
noncomputable def c234t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c234tl c234tr
noncomputable def c234S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c234t⟩
theorem c234tl_closed : every (GhostNGram.checkLocal c234M c234S 1) c234tl.values = true := by
  decide +kernel
theorem c234tr_closed : every (GhostNGram.checkLocal c234M c234S 1) c234tr.values = true := by
  decide +kernel
theorem c234t_closed : every (GhostNGram.checkLocal c234M c234S 1) c234t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c234tl c234tr (by decide +kernel) c234tl_closed c234tr_closed
noncomputable def c234 : VerifiedNonhalting4 := ⟨c234M,
  GhostNGram.check_neverHalts c234M c234S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c234t_closed)⟩
noncomputable def c235M : Machine 4 := unpackMachine4 505493177
noncomputable def c235tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fc40f133c43f10cf0f3c00c003c30f0331
noncomputable def c235tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0ffcd03c80fe3337ccdf034f0dfc34fcd
noncomputable def c235t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c235tl c235tr
noncomputable def c235S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c235t⟩
theorem c235tl_closed : every (GhostNGram.checkLocal c235M c235S 1) c235tl.values = true := by
  decide +kernel
theorem c235tr_closed : every (GhostNGram.checkLocal c235M c235S 1) c235tr.values = true := by
  decide +kernel
theorem c235t_closed : every (GhostNGram.checkLocal c235M c235S 1) c235t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c235tl c235tr (by decide +kernel) c235tl_closed c235tr_closed
noncomputable def c235 : VerifiedNonhalting4 := ⟨c235M,
  GhostNGram.check_neverHalts c235M c235S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c235t_closed)⟩
noncomputable def c236M : Machine 4 := unpackMachine4 508693177
noncomputable def c236tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0d03c4cf13fc4f3c00c003c30f0331
noncomputable def c236tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0c3f203fbfcd3c37f0df3340f2
noncomputable def c236t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15373) c236tl c236tr
noncomputable def c236S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c236t⟩
theorem c236tl_closed : every (GhostNGram.checkLocal c236M c236S 1) c236tl.values = true := by
  decide +kernel
theorem c236tr_closed : every (GhostNGram.checkLocal c236M c236S 1) c236tr.values = true := by
  decide +kernel
theorem c236t_closed : every (GhostNGram.checkLocal c236M c236S 1) c236t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15373) c236tl c236tr (by decide +kernel) c236tl_closed c236tr_closed
noncomputable def c236 : VerifiedNonhalting4 := ⟨c236M,
  GhostNGram.check_neverHalts c236M c236S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c236t_closed)⟩
noncomputable def c237M : Machine 4 := unpackMachine4 511893177
noncomputable def c237tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc40f133c4f3c00c003c30f0331
noncomputable def c237tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0c0f203fbccdf034f0dfc37fcd
noncomputable def c237t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c237tl c237tr
noncomputable def c237S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c237t⟩
theorem c237tl_closed : every (GhostNGram.checkLocal c237M c237S 1) c237tl.values = true := by
  decide +kernel
theorem c237tr_closed : every (GhostNGram.checkLocal c237M c237S 1) c237tr.values = true := by
  decide +kernel
theorem c237t_closed : every (GhostNGram.checkLocal c237M c237S 1) c237t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c237tl c237tr (by decide +kernel) c237tl_closed c237tr_closed
noncomputable def c237 : VerifiedNonhalting4 := ⟨c237M,
  GhostNGram.check_neverHalts c237M c237S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c237t_closed)⟩
noncomputable def c238M : Machine 4 := unpackMachine4 729493177
noncomputable def c238tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fc433103c4cf13cf0cfc00c003c30f0ffc
noncomputable def c238tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f303c80ce0f3bccdf034f0dfc37fcd
noncomputable def c238t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c238tl c238tr
noncomputable def c238S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c238t⟩
theorem c238tl_closed : every (GhostNGram.checkLocal c238M c238S 1) c238tl.values = true := by
  decide +kernel
theorem c238tr_closed : every (GhostNGram.checkLocal c238M c238S 1) c238tr.values = true := by
  decide +kernel
theorem c238t_closed : every (GhostNGram.checkLocal c238M c238S 1) c238t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c238tl c238tr (by decide +kernel) c238tl_closed c238tr_closed
noncomputable def c238 : VerifiedNonhalting4 := ⟨c238M,
  GhostNGram.check_neverHalts c238M c238S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c238t_closed)⟩
noncomputable def c239M : Machine 4 := unpackMachine4 841493177
noncomputable def c239t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcce0fcc0cdcc34f0d03c80f1c03433000c0c3000f0c0d
noncomputable def c239S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c239t⟩
theorem c239t_closed : every (GhostNGram.checkLocal c239M c239S 1) c239t.values = true := by
  decide +kernel
noncomputable def c239 : VerifiedNonhalting4 := ⟨c239M,
  GhostNGram.check_neverHalts c239M c239S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c239t_closed)⟩
noncomputable def c240M : Machine 4 := unpackMachine4 870293177
noncomputable def c240t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcc0f233f80f100c003cf0f0c0d
noncomputable def c240S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c240t⟩
theorem c240t_closed : every (GhostNGram.checkLocal c240M c240S 1) c240t.values = true := by
  decide +kernel
noncomputable def c240 : VerifiedNonhalting4 := ⟨c240M,
  GhostNGram.check_neverHalts c240M c240S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c240t_closed)⟩
noncomputable def c241M : Machine 4 := unpackMachine4 873493177
noncomputable def c241t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcc0f203f8cfe03c4c0d00c003c30f3c0d
noncomputable def c241S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c241t⟩
theorem c241t_closed : every (GhostNGram.checkLocal c241M c241S 1) c241t.values = true := by
  decide +kernel
noncomputable def c241 : VerifiedNonhalting4 := ⟨c241M,
  GhostNGram.check_neverHalts c241M c241S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c241t_closed)⟩
noncomputable def c242M : Machine 4 := unpackMachine4 2179093177
noncomputable def c242tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c43fccff00fc00c003cc0f30fc
noncomputable def c242tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f3cccf0f3cff203c8cf20fc83f3
noncomputable def c242t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c242tl c242tr
noncomputable def c242S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c242t⟩
theorem c242tl_closed : every (GhostNGram.checkLocal c242M c242S 1) c242tl.values = true := by
  decide +kernel
theorem c242tr_closed : every (GhostNGram.checkLocal c242M c242S 1) c242tr.values = true := by
  decide +kernel
theorem c242t_closed : every (GhostNGram.checkLocal c242M c242S 1) c242t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c242tl c242tr (by decide +kernel) c242tl_closed c242tr_closed
noncomputable def c242 : VerifiedNonhalting4 := ⟨c242M,
  GhostNGram.check_neverHalts c242M c242S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c242t_closed)⟩
noncomputable def c243M : Machine 4 := unpackMachine4 3459093177
noncomputable def c243t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f3333c0cdcc34f0d03c80f1c03433000c0c3000f0c0d
noncomputable def c243S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c243t⟩
theorem c243t_closed : every (GhostNGram.checkLocal c243M c243S 1) c243t.values = true := by
  decide +kernel
noncomputable def c243 : VerifiedNonhalting4 := ⟨c243M,
  GhostNGram.check_neverHalts c243M c243S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c243t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part158
