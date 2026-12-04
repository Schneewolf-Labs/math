import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part178
noncomputable def c0M : Machine 4 := unpackMachine4 173765277
noncomputable def c0t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0fbc03300bcf10008c3ec3c703103c400c00c3030c030cf1
noncomputable def c0S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c0t⟩
theorem c0t_closed : every (GhostNGram.checkLocal c0M c0S 1) c0t.values = true := by
  decide +kernel
noncomputable def c0 : VerifiedNonhalting4 := ⟨c0M,
  GhostNGram.check_neverHalts c0M c0S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c0t_closed)⟩
noncomputable def c1M : Machine 4 := unpackMachine4 173813337
noncomputable def c1tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcccc0f30fcc3c3000c303030c0330
noncomputable def c1tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf1fc33031ccc730c3033c0c0c30f0c
noncomputable def c1tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12300) c1tll c1tlr
noncomputable def c1trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc02c334ccdf33730d33c7cf1c0340cd
noncomputable def c1trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf30fc03fc0cf3e3308c3ef0fbf3e
noncomputable def c1tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3842) c1trl c1trr
noncomputable def c1t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c1tl c1tr
noncomputable def c1S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c1t⟩
theorem c1tll_closed : every (GhostNGram.checkLocal c1M c1S 1) c1tll.values = true := by
  decide +kernel
theorem c1tlr_closed : every (GhostNGram.checkLocal c1M c1S 1) c1tlr.values = true := by
  decide +kernel
theorem c1tl_closed : every (GhostNGram.checkLocal c1M c1S 1) c1tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12300) c1tll c1tlr (by decide +kernel) c1tll_closed c1tlr_closed
theorem c1trl_closed : every (GhostNGram.checkLocal c1M c1S 1) c1trl.values = true := by
  decide +kernel
theorem c1trr_closed : every (GhostNGram.checkLocal c1M c1S 1) c1trr.values = true := by
  decide +kernel
theorem c1tr_closed : every (GhostNGram.checkLocal c1M c1S 1) c1tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3842) c1trl c1trr (by decide +kernel) c1trl_closed c1trr_closed
theorem c1t_closed : every (GhostNGram.checkLocal c1M c1S 1) c1t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c1tl c1tr (by decide +kernel) c1tl_closed c1tr_closed
noncomputable def c1 : VerifiedNonhalting4 := ⟨c1M,
  GhostNGram.check_neverHalts c1M c1S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1t_closed)⟩
noncomputable def c2M : Machine 4 := unpackMachine4 173821337
noncomputable def c2tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c33f0cf03030ccc3000cc030c3000c3030f0c0c0c
noncomputable def c2tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf1f3c7f3103c70f10cc7331c0c4c31f0c4f31
noncomputable def c2tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 49) c2tll c2tlr
noncomputable def c2trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf334c0203370cd333730d3c37c0dc034c0d0c37f0d
noncomputable def c2trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f03f30cf3efcfbc03f308c3e3c0bf02330bc3e
noncomputable def c2tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c2trl c2trr
noncomputable def c2t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13) c2tl c2tr
noncomputable def c2S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c2t⟩
theorem c2tll_closed : every (GhostNGram.checkLocal c2M c2S 1) c2tll.values = true := by
  decide +kernel
theorem c2tlr_closed : every (GhostNGram.checkLocal c2M c2S 1) c2tlr.values = true := by
  decide +kernel
theorem c2tl_closed : every (GhostNGram.checkLocal c2M c2S 1) c2tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 49) c2tll c2tlr (by decide +kernel) c2tll_closed c2tlr_closed
theorem c2trl_closed : every (GhostNGram.checkLocal c2M c2S 1) c2trl.values = true := by
  decide +kernel
theorem c2trr_closed : every (GhostNGram.checkLocal c2M c2S 1) c2trr.values = true := by
  decide +kernel
theorem c2tr_closed : every (GhostNGram.checkLocal c2M c2S 1) c2tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c2trl c2trr (by decide +kernel) c2trl_closed c2trr_closed
theorem c2t_closed : every (GhostNGram.checkLocal c2M c2S 1) c2t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13) c2tl c2tr (by decide +kernel) c2tl_closed c2tr_closed
noncomputable def c2 : VerifiedNonhalting4 := ⟨c2M,
  GhostNGram.check_neverHalts c2M c2S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2t_closed)⟩
noncomputable def c3M : Machine 4 := unpackMachine4 173829337
noncomputable def c3tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30cc030c0cf033c3000c303030c000c
noncomputable def c3tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcdf3c700dcc370f1c0c733103c4cf1
noncomputable def c3tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13068) c3tll c3tlr
noncomputable def c3trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcc2cc08f02fc0bc023337ccd3008302
noncomputable def c3trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cc3f00ff03330cf3ef0f833eccfbf3e
noncomputable def c3tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c3trl c3trr
noncomputable def c3t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c3tl c3tr
noncomputable def c3S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c3t⟩
theorem c3tll_closed : every (GhostNGram.checkLocal c3M c3S 1) c3tll.values = true := by
  decide +kernel
theorem c3tlr_closed : every (GhostNGram.checkLocal c3M c3S 1) c3tlr.values = true := by
  decide +kernel
theorem c3tl_closed : every (GhostNGram.checkLocal c3M c3S 1) c3tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13068) c3tll c3tlr (by decide +kernel) c3tll_closed c3tlr_closed
theorem c3trl_closed : every (GhostNGram.checkLocal c3M c3S 1) c3trl.values = true := by
  decide +kernel
theorem c3trr_closed : every (GhostNGram.checkLocal c3M c3S 1) c3trr.values = true := by
  decide +kernel
theorem c3tr_closed : every (GhostNGram.checkLocal c3M c3S 1) c3tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c3trl c3trr (by decide +kernel) c3trl_closed c3trr_closed
theorem c3t_closed : every (GhostNGram.checkLocal c3M c3S 1) c3t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c3tl c3tr (by decide +kernel) c3tl_closed c3tr_closed
noncomputable def c3 : VerifiedNonhalting4 := ⟨c3M,
  GhostNGram.check_neverHalts c3M c3S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3t_closed)⟩
noncomputable def c4M : Machine 4 := unpackMachine4 173893337
noncomputable def c4tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf1033c403cc03f33c0313cfc0fff0000c0f03003cc3c00c
noncomputable def c4tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3ff0c3f3e3c00cf3c30fff730020c3f7c3fdf3ff4303e
noncomputable def c4t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246013) c4tl c4tr
noncomputable def c4S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x3f3c3f00), (unpackWindows 4 3 2 0x3c3f00), c4t⟩
theorem c4tl_closed : every (GhostNGram.checkLocal c4M c4S 2) c4tl.values = true := by
  decide +kernel
theorem c4tr_closed : every (GhostNGram.checkLocal c4M c4S 2) c4tr.values = true := by
  decide +kernel
theorem c4t_closed : every (GhostNGram.checkLocal c4M c4S 2) c4t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246013) c4tl c4tr (by decide +kernel) c4tl_closed c4tr_closed
noncomputable def c4 : VerifiedNonhalting4 := ⟨c4M,
  GhostNGram.check_neverHalts c4M c4S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4t_closed)⟩
noncomputable def c5M : Machine 4 := unpackMachine4 173813357
noncomputable def c5tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x300c3030f30fcc000cf0c033000c303030c3330
noncomputable def c5tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf1c3c4c31f0c7331fc300310c3330c3c33031
noncomputable def c5tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15372) c5tll c5tlr
noncomputable def c5trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ccd30080cdc334ccd3037c0df3c400dc03730d
noncomputable def c5trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf30ff3ef00ff0330fbc3e3c0bf023308f3e
noncomputable def c5tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c5trl c5trr
noncomputable def c5t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3313) c5tl c5tr
noncomputable def c5S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c5t⟩
theorem c5tll_closed : every (GhostNGram.checkLocal c5M c5S 1) c5tll.values = true := by
  decide +kernel
theorem c5tlr_closed : every (GhostNGram.checkLocal c5M c5S 1) c5tlr.values = true := by
  decide +kernel
theorem c5tl_closed : every (GhostNGram.checkLocal c5M c5S 1) c5tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15372) c5tll c5tlr (by decide +kernel) c5tll_closed c5tlr_closed
theorem c5trl_closed : every (GhostNGram.checkLocal c5M c5S 1) c5trl.values = true := by
  decide +kernel
theorem c5trr_closed : every (GhostNGram.checkLocal c5M c5S 1) c5trr.values = true := by
  decide +kernel
theorem c5tr_closed : every (GhostNGram.checkLocal c5M c5S 1) c5tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c5trl c5trr (by decide +kernel) c5trl_closed c5trr_closed
theorem c5t_closed : every (GhostNGram.checkLocal c5M c5S 1) c5t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3313) c5tl c5tr (by decide +kernel) c5tl_closed c5tr_closed
noncomputable def c5 : VerifiedNonhalting4 := ⟨c5M,
  GhostNGram.check_neverHalts c5M c5S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5t_closed)⟩
noncomputable def c6M : Machine 4 := unpackMachine4 173829357
noncomputable def c6tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc7031f03030ccc3000cc030c3000c3030f0c0c0c
noncomputable def c6tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc340cdc034c0df034cf1f3c40f1f0c7331c3c400d
noncomputable def c6tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3121) c6tll c6tlr
noncomputable def c6trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x330803ecc08f02fc08c02f0080023337ccdc008302
noncomputable def c6trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x330fcc3f00cf03fc0cf3efcf833e30fbc3eccf8c03
noncomputable def c6tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12350) c6trl c6trr
noncomputable def c6t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c6tl c6tr
noncomputable def c6S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c6t⟩
theorem c6tll_closed : every (GhostNGram.checkLocal c6M c6S 1) c6tll.values = true := by
  decide +kernel
theorem c6tlr_closed : every (GhostNGram.checkLocal c6M c6S 1) c6tlr.values = true := by
  decide +kernel
theorem c6tl_closed : every (GhostNGram.checkLocal c6M c6S 1) c6tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3121) c6tll c6tlr (by decide +kernel) c6tll_closed c6tlr_closed
theorem c6trl_closed : every (GhostNGram.checkLocal c6M c6S 1) c6trl.values = true := by
  decide +kernel
theorem c6trr_closed : every (GhostNGram.checkLocal c6M c6S 1) c6trr.values = true := by
  decide +kernel
theorem c6tr_closed : every (GhostNGram.checkLocal c6M c6S 1) c6tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12350) c6trl c6trr (by decide +kernel) c6trl_closed c6trr_closed
theorem c6t_closed : every (GhostNGram.checkLocal c6M c6S 1) c6t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c6tl c6tr (by decide +kernel) c6tl_closed c6tr_closed
noncomputable def c6 : VerifiedNonhalting4 := ⟨c6M,
  GhostNGram.check_neverHalts c6M c6S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c6t_closed)⟩
noncomputable def c7M : Machine 4 := unpackMachine4 173893357
noncomputable def c7tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf30c00330fc0c00c33c30c3c0300c0c000c0000cf0033cc0c
noncomputable def c7tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf1f03c40331f0cc4f331030c7cc31000c7c0313c0c4fc31
noncomputable def c7tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245964) c7tll c7tlr
noncomputable def c7trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3302ccc083c02cf00bfc020c00b3002cc0f43c3dcf0f7f002
noncomputable def c7trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3cc0f3c3e3c00cfc030c0fb303e0c30b30c2fc3083c3e
noncomputable def c7tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258818) c7trl c7trr
noncomputable def c7t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12349) c7tl c7tr
noncomputable def c7S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xccc00), (unpackWindows 5 3 2 0xfcc3f00), c7t⟩
theorem c7tll_closed : every (GhostNGram.checkLocal c7M c7S 2) c7tll.values = true := by
  decide +kernel
theorem c7tlr_closed : every (GhostNGram.checkLocal c7M c7S 2) c7tlr.values = true := by
  decide +kernel
theorem c7tl_closed : every (GhostNGram.checkLocal c7M c7S 2) c7tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245964) c7tll c7tlr (by decide +kernel) c7tll_closed c7tlr_closed
theorem c7trl_closed : every (GhostNGram.checkLocal c7M c7S 2) c7trl.values = true := by
  decide +kernel
theorem c7trr_closed : every (GhostNGram.checkLocal c7M c7S 2) c7trr.values = true := by
  decide +kernel
theorem c7tr_closed : every (GhostNGram.checkLocal c7M c7S 2) c7tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258818) c7trl c7trr (by decide +kernel) c7trl_closed c7trr_closed
theorem c7t_closed : every (GhostNGram.checkLocal c7M c7S 2) c7t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12349) c7tl c7tr (by decide +kernel) c7tl_closed c7tr_closed
noncomputable def c7 : VerifiedNonhalting4 := ⟨c7M,
  GhostNGram.check_neverHalts c7M c7S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c7t_closed)⟩
noncomputable def c8M : Machine 4 := unpackMachine4 173765377
noncomputable def c8t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3c00c303e0c00cf0020c00b3002000f800f1300c7c031f0030003000030c00c0c0300002
noncomputable def c8S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 5 3 2 0xf0fc300), c8t⟩
theorem c8t_closed : every (GhostNGram.checkLocal c8M c8S 2) c8t.values = true := by
  decide +kernel
noncomputable def c8 : VerifiedNonhalting4 := ⟨c8M,
  GhostNGram.check_neverHalts c8M c8S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c8t_closed)⟩
noncomputable def c9M : Machine 4 := unpackMachine4 173765397
noncomputable def c9t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc03f00c0033008c3ec00f03103c700c00c000c00c70f1
noncomputable def c9S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c9t⟩
theorem c9t_closed : every (GhostNGram.checkLocal c9M c9S 1) c9t.values = true := by
  decide +kernel
noncomputable def c9 : VerifiedNonhalting4 := ⟨c9M,
  GhostNGram.check_neverHalts c9M c9S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c9t_closed)⟩
noncomputable def c10M : Machine 4 := unpackMachine4 173813437
noncomputable def c10tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0xad400002810000000ca04008ed5b9e0015aadab740056bb6add00023776e7800003b788946a220002e60ad40006894000000006000006e6e1800000ade225005682eeda0
noncomputable def c10tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x56ab73a3b015aedce8ec002ee6e68e6a0a0000c08002800068e015a000100cad400177452b69b56d5340002b73745000bb56f0d4002dddbc350000edcdd14ada5ddb54d
noncomputable def c10t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 81539713) c10tl c10tr
noncomputable def c10S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x2eeded5b002eedcd5b982eedcdceda95b50000), (unpackWindows 4 3 5 0x15a56a00028000), c10t⟩
theorem c10tl_closed : every (GhostNGram.checkLocal c10M c10S 2) c10tl.values = true := by
  decide +kernel
theorem c10tr_closed : every (GhostNGram.checkLocal c10M c10S 2) c10tr.values = true := by
  decide +kernel
theorem c10t_closed : every (GhostNGram.checkLocal c10M c10S 2) c10t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 81539713) c10tl c10tr (by decide +kernel) c10tl_closed c10tr_closed
noncomputable def c10 : VerifiedNonhalting4 := ⟨c10M,
  GhostNGram.check_neverHalts c10M c10S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c10t_closed)⟩
noncomputable def c11M : Machine 4 := unpackMachine4 173829437
noncomputable def c11tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x395eecc000b977bad1b6ae5deeb46eab977bad2ad400068940000000060000065c61802b50001a251a888000c98
noncomputable def c11tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x17aacbb3e2d5e832ecf8d57a0cbb3e1baee5cacf82b74e57bb3000ee5cacf86dbb972b3e005e832ecf8
noncomputable def c11tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2945065545420) c11tlll c11tllr
noncomputable def c11tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xadd3959ab9ab6c0066ae4add0019ab9ab6ce566ae40000003281d57aacbb3e0ad40000281ab500000a0400038c3281
noncomputable def c11tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xe565dd6d3b2b2e565d4ecacb959753b032e565ab500065d1413b032e565b4ec0cb959413b2b2e565
noncomputable def c11tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 744103188293) c11tlrl c11tlrr
noncomputable def c11tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3117788884216) c11tll c11tlr
noncomputable def c11trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x3b2e9960000acb8c08002800068e000b9719a39baae5d97752b74e565dd4002e5d97756dab9765dd5a828000302
noncomputable def c11trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xb55aacbbd69b69e5caf5a6ea7972bd68add3b2e9d6b55a0cbbc8b556832ef22ab6cecba758009e5caf5a
noncomputable def c11trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 23223004962) c11trll c11trlr
noncomputable def c11trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xd55a000100c0568000403b55a000100dbaae5ca6e66daa0001b99baa80006e66dab9729b98056ab2ef6a
noncomputable def c11trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x6ea79766cec009e5d9b3b6da79766ceed56ab2eb2b015aacbb46ed56832eb2bd55a0cbacaf556ab2eb2b
noncomputable def c11trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 23223004443) c11trrl c11trrr
noncomputable def c11tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3665397215066) c11trl c11trr
noncomputable def c11t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2945065523061) c11tl c11tr
noncomputable def c11S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0xcbb2e56400cab2e065d972b2e30000), (unpackWindows 14 3 5 0xadd55b66eaadb55ba9b6d30027aab6d5680adab5056a00028000), c11t⟩
theorem c11tlll_closed : every (GhostNGram.checkLocal c11M c11S 2) c11tlll.values = true := by
  decide +kernel
theorem c11tllr_closed : every (GhostNGram.checkLocal c11M c11S 2) c11tllr.values = true := by
  decide +kernel
theorem c11tll_closed : every (GhostNGram.checkLocal c11M c11S 2) c11tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2945065545420) c11tlll c11tllr (by decide +kernel) c11tlll_closed c11tllr_closed
theorem c11tlrl_closed : every (GhostNGram.checkLocal c11M c11S 2) c11tlrl.values = true := by
  decide +kernel
theorem c11tlrr_closed : every (GhostNGram.checkLocal c11M c11S 2) c11tlrr.values = true := by
  decide +kernel
theorem c11tlr_closed : every (GhostNGram.checkLocal c11M c11S 2) c11tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 744103188293) c11tlrl c11tlrr (by decide +kernel) c11tlrl_closed c11tlrr_closed
theorem c11tl_closed : every (GhostNGram.checkLocal c11M c11S 2) c11tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3117788884216) c11tll c11tlr (by decide +kernel) c11tll_closed c11tlr_closed
theorem c11trll_closed : every (GhostNGram.checkLocal c11M c11S 2) c11trll.values = true := by
  decide +kernel
theorem c11trlr_closed : every (GhostNGram.checkLocal c11M c11S 2) c11trlr.values = true := by
  decide +kernel
theorem c11trl_closed : every (GhostNGram.checkLocal c11M c11S 2) c11trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 23223004962) c11trll c11trlr (by decide +kernel) c11trll_closed c11trlr_closed
theorem c11trrl_closed : every (GhostNGram.checkLocal c11M c11S 2) c11trrl.values = true := by
  decide +kernel
theorem c11trrr_closed : every (GhostNGram.checkLocal c11M c11S 2) c11trrr.values = true := by
  decide +kernel
theorem c11trr_closed : every (GhostNGram.checkLocal c11M c11S 2) c11trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 23223004443) c11trrl c11trrr (by decide +kernel) c11trrl_closed c11trrr_closed
theorem c11tr_closed : every (GhostNGram.checkLocal c11M c11S 2) c11tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3665397215066) c11trl c11trr (by decide +kernel) c11trl_closed c11trr_closed
theorem c11t_closed : every (GhostNGram.checkLocal c11M c11S 2) c11t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2945065523061) c11tl c11tr (by decide +kernel) c11tl_closed c11tr_closed
noncomputable def c11 : VerifiedNonhalting4 := ⟨c11M,
  GhostNGram.check_neverHalts c11M c11S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c11t_closed)⟩
noncomputable def c12M : Machine 4 := unpackMachine4 173837437
noncomputable def c12t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfc0f3033c0fc033008c3e0c0c0cd03c70f1c0f003030c003cc0c70cd
noncomputable def c12S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c12t⟩
theorem c12t_closed : every (GhostNGram.checkLocal c12M c12S 1) c12t.values = true := by
  decide +kernel
noncomputable def c12 : VerifiedNonhalting4 := ⟨c12M,
  GhostNGram.check_neverHalts c12M c12S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c12t_closed)⟩
noncomputable def c13M : Machine 4 := unpackMachine4 173893437
noncomputable def c13tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f3fc03ff033fc3c3f3f0fc3cff3f3f0f00f3f030000c330303cfc3f03c
noncomputable def c13tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x303e3c00ffffd0fff4fffdcc00bc0fd3c3f7c0313fff3fffc003c7f0fd
noncomputable def c13t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16380) c13tl c13tr
noncomputable def c13S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 5 3 2 0x3f3c3f00), c13t⟩
theorem c13tl_closed : every (GhostNGram.checkLocal c13M c13S 2) c13tl.values = true := by
  decide +kernel
theorem c13tr_closed : every (GhostNGram.checkLocal c13M c13S 2) c13tr.values = true := by
  decide +kernel
theorem c13t_closed : every (GhostNGram.checkLocal c13M c13S 2) c13t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16380) c13tl c13tr (by decide +kernel) c13tl_closed c13tr_closed
noncomputable def c13 : VerifiedNonhalting4 := ⟨c13M,
  GhostNGram.check_neverHalts c13M c13S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c13t_closed)⟩
noncomputable def c14M : Machine 4 := unpackMachine4 173917437
noncomputable def c14t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff0f3c33f0fc033008c3e0f0c0fd03c70f1c0f003030c003cc0c70fd
noncomputable def c14S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c14t⟩
theorem c14t_closed : every (GhostNGram.checkLocal c14M c14S 1) c14t.values = true := by
  decide +kernel
noncomputable def c14 : VerifiedNonhalting4 := ⟨c14M,
  GhostNGram.check_neverHalts c14M c14S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c14t_closed)⟩
noncomputable def c15M : Machine 4 := unpackMachine4 173765557
noncomputable def c15t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0fbc03f3c4c0230f80f1c3c703c00c003cc0c4cf1
noncomputable def c15S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c15t⟩
theorem c15t_closed : every (GhostNGram.checkLocal c15M c15S 1) c15t.values = true := by
  decide +kernel
noncomputable def c15 : VerifiedNonhalting4 := ⟨c15M,
  GhostNGram.check_neverHalts c15M c15S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c15t_closed)⟩
noncomputable def c16M : Machine 4 := unpackMachine4 1453765577
noncomputable def c16tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xcc008f3f1fcfc7f0f1003c4f0f10cfc7f33c0ccf0f33cf03c00030f00c0c0f0f00f3c031
noncomputable def c16tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3f30f0cc3cf30ffc00ffcfe3c00ff00f0f3fbf0fe033fbf03efc308303e3c3f8fcfe
noncomputable def c16t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61634) c16tl c16tr
noncomputable def c16S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 5 3 2 0x3f3c3f00), c16t⟩
theorem c16tl_closed : every (GhostNGram.checkLocal c16M c16S 2) c16tl.values = true := by
  decide +kernel
theorem c16tr_closed : every (GhostNGram.checkLocal c16M c16S 2) c16tr.values = true := by
  decide +kernel
theorem c16t_closed : every (GhostNGram.checkLocal c16M c16S 2) c16t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61634) c16tl c16tr (by decide +kernel) c16tl_closed c16tr_closed
noncomputable def c16 : VerifiedNonhalting4 := ⟨c16M,
  GhostNGram.check_neverHalts c16M c16S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c16t_closed)⟩
noncomputable def c17M : Machine 4 := unpackMachine4 2733765577
noncomputable def c17tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x1d3700d1ae95a0a0000c0aadb00002810000000ca0413700d1ae9000a68eb2b26ea9a3acb400000000600ab40006894ab6c001a250ab40000281
noncomputable def c17tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x99a3a7679ba668e9d9dd5680d1d5a0156000100dd568000b1b9baa0019b1813747599d6000a0001638000475999601560347489d3747599d6
noncomputable def c17t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1881866765058) c17tl c17tr
noncomputable def c17S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x347403440030000), (unpackWindows 11 3 5 0x156da6eacdd30026e9b81373aad015655a00028000), c17t⟩
theorem c17tl_closed : every (GhostNGram.checkLocal c17M c17S 2) c17tl.values = true := by
  decide +kernel
theorem c17tr_closed : every (GhostNGram.checkLocal c17M c17S 2) c17tr.values = true := by
  decide +kernel
theorem c17t_closed : every (GhostNGram.checkLocal c17M c17S 2) c17t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1881866765058) c17tl c17tr (by decide +kernel) c17tl_closed c17tr_closed
noncomputable def c17 : VerifiedNonhalting4 := ⟨c17M,
  GhostNGram.check_neverHalts c17M c17S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c17t_closed)⟩
noncomputable def c18M : Machine 4 := unpackMachine4 10413765577
noncomputable def c18tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xa000163800047999965a0a0000c081bf00d1af1f6fc0346bc5b628000302ab6c0000a077ea9a3ccb42ad00000a06adb000689400000000600ab40006894000a68f32b00000003281
noncomputable def c18tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x99a3c767dfa668f1d9c00d9a3cf3b0156000100fd568000b1bdfb668f3cec1bf47999d6f6fd1e667581bf478edcedfaa0019b18000478edcef6fd1e3b73bd5680d1e5a
noncomputable def c18t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22952091170) c18tl c18tr
noncomputable def c18S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x347803440030000), (unpackWindows 11 3 5 0x1edf81bf6fdb003756db7eafaad015655a00028000), c18t⟩
theorem c18tl_closed : every (GhostNGram.checkLocal c18M c18S 2) c18tl.values = true := by
  decide +kernel
theorem c18tr_closed : every (GhostNGram.checkLocal c18M c18S 2) c18tr.values = true := by
  decide +kernel
theorem c18t_closed : every (GhostNGram.checkLocal c18M c18S 2) c18t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22952091170) c18tl c18tr (by decide +kernel) c18tl_closed c18tr_closed
noncomputable def c18 : VerifiedNonhalting4 := ⟨c18M,
  GhostNGram.check_neverHalts c18M c18S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c18t_closed)⟩
noncomputable def c19M : Machine 4 := unpackMachine4 15533765577
noncomputable def c19tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x330023c30800f13c3c7f0f13ccf3f33c000c3c03c0ccf3c031
noncomputable def c19tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf33ffccfcf003fc00c333f0f3f8fcfe0c0fbf03e033fbfcfe
noncomputable def c19t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258242) c19tl c19tr
noncomputable def c19S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 5 3 2 0x3f3c3f00), c19t⟩
theorem c19tl_closed : every (GhostNGram.checkLocal c19M c19S 2) c19tl.values = true := by
  decide +kernel
theorem c19tr_closed : every (GhostNGram.checkLocal c19M c19S 2) c19tr.values = true := by
  decide +kernel
theorem c19t_closed : every (GhostNGram.checkLocal c19M c19S 2) c19t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258242) c19tl c19tr (by decide +kernel) c19tl_closed c19tr_closed
noncomputable def c19 : VerifiedNonhalting4 := ⟨c19M,
  GhostNGram.check_neverHalts c19M c19S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c19t_closed)⟩
noncomputable def c20M : Machine 4 := unpackMachine4 16813765577
noncomputable def c20t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf0030ccfcf0c20c0f80cfef00c400f1000c3c03c0ccf33002
noncomputable def c20S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0x3c3f00), c20t⟩
theorem c20t_closed : every (GhostNGram.checkLocal c20M c20S 2) c20t.values = true := by
  decide +kernel
noncomputable def c20 : VerifiedNonhalting4 := ⟨c20M,
  GhostNGram.check_neverHalts c20M c20S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c20t_closed)⟩
noncomputable def c21M : Machine 4 := unpackMachine4 23213765577
noncomputable def c21t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf0030ccfcf0c20c0f80cfef00c400f1000c3c03c0ccf33002
noncomputable def c21S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0x3c3f00), c21t⟩
theorem c21t_closed : every (GhostNGram.checkLocal c21M c21S 2) c21t.values = true := by
  decide +kernel
noncomputable def c21 : VerifiedNonhalting4 := ⟨c21M,
  GhostNGram.check_neverHalts c21M c21S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c21t_closed)⟩
noncomputable def c22M : Machine 4 := unpackMachine4 173773597
noncomputable def c22t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cc3c30ccc3f00cc0230f80c300340f1c3c703c00c003cc0c700d
noncomputable def c22S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c22t⟩
theorem c22t_closed : every (GhostNGram.checkLocal c22M c22S 1) c22t.values = true := by
  decide +kernel
noncomputable def c22 : VerifiedNonhalting4 := ⟨c22M,
  GhostNGram.check_neverHalts c22M c22S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c22t_closed)⟩
noncomputable def c23M : Machine 4 := unpackMachine4 173781597
noncomputable def c23t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf30f0c3330fc033008c3e030c00d03c70f100c403000f303cc0c700d
noncomputable def c23S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c23t⟩
theorem c23t_closed : every (GhostNGram.checkLocal c23M c23S 1) c23t.values = true := by
  decide +kernel
noncomputable def c23 : VerifiedNonhalting4 := ⟨c23M,
  GhostNGram.check_neverHalts c23M c23S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c23t_closed)⟩
noncomputable def c24M : Machine 4 := unpackMachine4 173789597
noncomputable def c24tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x370f133c7cf1c0f303100c303000f00f1
noncomputable def c24tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cc3030f0c3330fc3e0008c0230fbc03
noncomputable def c24t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12301) c24tl c24tr
noncomputable def c24S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c24t⟩
theorem c24tl_closed : every (GhostNGram.checkLocal c24M c24S 1) c24tl.values = true := by
  decide +kernel
theorem c24tr_closed : every (GhostNGram.checkLocal c24M c24S 1) c24tr.values = true := by
  decide +kernel
theorem c24t_closed : every (GhostNGram.checkLocal c24M c24S 1) c24t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12301) c24tl c24tr (by decide +kernel) c24tl_closed c24tr_closed
noncomputable def c24 : VerifiedNonhalting4 := ⟨c24M,
  GhostNGram.check_neverHalts c24M c24S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c24t_closed)⟩
noncomputable def c25M : Machine 4 := unpackMachine4 173797597
noncomputable def c25tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x340f1c3c403100c003cc0f3031
noncomputable def c25tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf30f0c3330fc033008c3e000c0c3
noncomputable def c25t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12301) c25tl c25tr
noncomputable def c25S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c25t⟩
theorem c25tl_closed : every (GhostNGram.checkLocal c25M c25S 1) c25tl.values = true := by
  decide +kernel
theorem c25tr_closed : every (GhostNGram.checkLocal c25M c25S 1) c25tr.values = true := by
  decide +kernel
theorem c25t_closed : every (GhostNGram.checkLocal c25M c25S 1) c25t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12301) c25tl c25tr (by decide +kernel) c25tl_closed c25tr_closed
noncomputable def c25 : VerifiedNonhalting4 := ⟨c25M,
  GhostNGram.check_neverHalts c25M c25S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c25t_closed)⟩
noncomputable def c26M : Machine 4 := unpackMachine4 173813597
noncomputable def c26tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xc37c00df303400f1f30c7c331f03c7c33cf30f0033c3f0c000303c0c00c30f00f3c031
noncomputable def c26tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3f30cf0c30330cfc03cf0f8f0033cc0f303ecc308303ecf00830cdcc3373002ccc083c3e
noncomputable def c26t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246541) c26tl c26tr
noncomputable def c26S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xccc00), (unpackWindows 5 3 2 0xfcc3f00), c26t⟩
theorem c26tl_closed : every (GhostNGram.checkLocal c26M c26S 2) c26tl.values = true := by
  decide +kernel
theorem c26tr_closed : every (GhostNGram.checkLocal c26M c26S 2) c26tr.values = true := by
  decide +kernel
theorem c26t_closed : every (GhostNGram.checkLocal c26M c26S 2) c26t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246541) c26tl c26tr (by decide +kernel) c26tl_closed c26tr_closed
noncomputable def c26 : VerifiedNonhalting4 := ⟨c26M,
  GhostNGram.check_neverHalts c26M c26S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c26t_closed)⟩
noncomputable def c27M : Machine 4 := unpackMachine4 173837597
noncomputable def c27tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300d03c70f1003403100c003cc0f3031
noncomputable def c27tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cc3030f0c3330cc0330f8003c00fc03
noncomputable def c27t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c27tl c27tr
noncomputable def c27S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c27t⟩
theorem c27tl_closed : every (GhostNGram.checkLocal c27M c27S 1) c27tl.values = true := by
  decide +kernel
theorem c27tr_closed : every (GhostNGram.checkLocal c27M c27S 1) c27tr.values = true := by
  decide +kernel
theorem c27t_closed : every (GhostNGram.checkLocal c27M c27S 1) c27t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c27tl c27tr (by decide +kernel) c27tl_closed c27tr_closed
noncomputable def c27 : VerifiedNonhalting4 := ⟨c27M,
  GhostNGram.check_neverHalts c27M c27S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c27t_closed)⟩
noncomputable def c28M : Machine 4 := unpackMachine4 173869597
noncomputable def c28t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cc3c30ccc3f00cc0230f80c300f40f1c3c703c00c003cc0c703d
noncomputable def c28S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c28t⟩
theorem c28t_closed : every (GhostNGram.checkLocal c28M c28S 1) c28t.values = true := by
  decide +kernel
noncomputable def c28 : VerifiedNonhalting4 := ⟨c28M,
  GhostNGram.check_neverHalts c28M c28S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c28t_closed)⟩
noncomputable def c29M : Machine 4 := unpackMachine4 173877597
noncomputable def c29t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf30f0c3330fc0330f8c03030f03dc3c403dc0c403000f303c03c4c02
noncomputable def c29S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c29t⟩
theorem c29t_closed : every (GhostNGram.checkLocal c29M c29S 1) c29t.values = true := by
  decide +kernel
noncomputable def c29 : VerifiedNonhalting4 := ⟨c29M,
  GhostNGram.check_neverHalts c29M c29S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c29t_closed)⟩
noncomputable def c30M : Machine 4 := unpackMachine4 173901597
noncomputable def c30tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3dc3c4cf1f3c703100c003cc0f00f1
noncomputable def c30tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf30f0c3330fc033008c3ef0f80c3
noncomputable def c30t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12349) c30tl c30tr
noncomputable def c30S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c30t⟩
theorem c30tl_closed : every (GhostNGram.checkLocal c30M c30S 1) c30tl.values = true := by
  decide +kernel
theorem c30tr_closed : every (GhostNGram.checkLocal c30M c30S 1) c30tr.values = true := by
  decide +kernel
theorem c30t_closed : every (GhostNGram.checkLocal c30M c30S 1) c30t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12349) c30tl c30tr (by decide +kernel) c30tl_closed c30tr_closed
noncomputable def c30 : VerifiedNonhalting4 := ⟨c30M,
  GhostNGram.check_neverHalts c30M c30S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c30t_closed)⟩
noncomputable def c31M : Machine 4 := unpackMachine4 173917597
noncomputable def c31t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cc3c30ccc3f00cc0230f80c300f40f1c3c703c00c003cc0c703d
noncomputable def c31S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c31t⟩
theorem c31t_closed : every (GhostNGram.checkLocal c31M c31S 1) c31t.values = true := by
  decide +kernel
noncomputable def c31 : VerifiedNonhalting4 := ⟨c31M,
  GhostNGram.check_neverHalts c31M c31S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c31t_closed)⟩
noncomputable def c32M : Machine 4 := unpackMachine4 173973257
noncomputable def c32tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30cccc0f30fcc3c3000c303030c0330
noncomputable def c32tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c70f133c73313c33f0cc0c40f1
noncomputable def c32tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13068) c32tll c32tlr
noncomputable def c32trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3008ccdf3340cdc03430dcc370cd
noncomputable def c32trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf30fc03fc0cf3e3308c3ef0fbf3e
noncomputable def c32tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3842) c32trl c32trr
noncomputable def c32t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13) c32tl c32tr
noncomputable def c32S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c32t⟩
theorem c32tll_closed : every (GhostNGram.checkLocal c32M c32S 1) c32tll.values = true := by
  decide +kernel
theorem c32tlr_closed : every (GhostNGram.checkLocal c32M c32S 1) c32tlr.values = true := by
  decide +kernel
theorem c32tl_closed : every (GhostNGram.checkLocal c32M c32S 1) c32tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13068) c32tll c32tlr (by decide +kernel) c32tll_closed c32tlr_closed
theorem c32trl_closed : every (GhostNGram.checkLocal c32M c32S 1) c32trl.values = true := by
  decide +kernel
theorem c32trr_closed : every (GhostNGram.checkLocal c32M c32S 1) c32trr.values = true := by
  decide +kernel
theorem c32tr_closed : every (GhostNGram.checkLocal c32M c32S 1) c32tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3842) c32trl c32trr (by decide +kernel) c32trl_closed c32trr_closed
theorem c32t_closed : every (GhostNGram.checkLocal c32M c32S 1) c32t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13) c32tl c32tr (by decide +kernel) c32tl_closed c32tr_closed
noncomputable def c32 : VerifiedNonhalting4 := ⟨c32M,
  GhostNGram.check_neverHalts c32M c32S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c32t_closed)⟩
noncomputable def c33M : Machine 4 := unpackMachine4 173973277
noncomputable def c33tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc3330c303000cc033c0c3cc0330ccc0c3000c3030f0c3f30
noncomputable def c33tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3c400dc3c7f3103c4cf1ccc7c310cc7031fc3003130c4f31
noncomputable def c33tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3852) c33tll c33tlr
noncomputable def c33trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x300bc020008ccdf3370020334f0dfc3430d3037c0dcc370cd
noncomputable def c33trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfc0fcc3fcfbc3e3cfbc03f30b0c2330bf02cc08f020308c3e
noncomputable def c33tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 770) c33trl c33trr
noncomputable def c33t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12301) c33tl c33tr
noncomputable def c33S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c33t⟩
theorem c33tll_closed : every (GhostNGram.checkLocal c33M c33S 1) c33tll.values = true := by
  decide +kernel
theorem c33tlr_closed : every (GhostNGram.checkLocal c33M c33S 1) c33tlr.values = true := by
  decide +kernel
theorem c33tl_closed : every (GhostNGram.checkLocal c33M c33S 1) c33tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3852) c33tll c33tlr (by decide +kernel) c33tll_closed c33tlr_closed
theorem c33trl_closed : every (GhostNGram.checkLocal c33M c33S 1) c33trl.values = true := by
  decide +kernel
theorem c33trr_closed : every (GhostNGram.checkLocal c33M c33S 1) c33trr.values = true := by
  decide +kernel
theorem c33tr_closed : every (GhostNGram.checkLocal c33M c33S 1) c33tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 770) c33trl c33trr (by decide +kernel) c33trl_closed c33trr_closed
theorem c33t_closed : every (GhostNGram.checkLocal c33M c33S 1) c33t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12301) c33tl c33tr (by decide +kernel) c33tl_closed c33tr_closed
noncomputable def c33 : VerifiedNonhalting4 := ⟨c33M,
  GhostNGram.check_neverHalts c33M c33S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c33t_closed)⟩
noncomputable def c34M : Machine 4 := unpackMachine4 173973297
noncomputable def c34tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30cccc0f30fcc3c3000c303030c0330
noncomputable def c34tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xdc3c4cf1f3c73313c33f0cc0c40f1
noncomputable def c34tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13068) c34tll c34tlr
noncomputable def c34trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcc2f334c023c0b0cd0c3730d0334ccd
noncomputable def c34trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf30c0c3c30fc03f0f8f3efcfbf03
noncomputable def c34tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c34trl c34trr
noncomputable def c34t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12301) c34tl c34tr
noncomputable def c34S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c34t⟩
theorem c34tll_closed : every (GhostNGram.checkLocal c34M c34S 1) c34tll.values = true := by
  decide +kernel
theorem c34tlr_closed : every (GhostNGram.checkLocal c34M c34S 1) c34tlr.values = true := by
  decide +kernel
theorem c34tl_closed : every (GhostNGram.checkLocal c34M c34S 1) c34tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13068) c34tll c34tlr (by decide +kernel) c34tll_closed c34tlr_closed
theorem c34trl_closed : every (GhostNGram.checkLocal c34M c34S 1) c34trl.values = true := by
  decide +kernel
theorem c34trr_closed : every (GhostNGram.checkLocal c34M c34S 1) c34trr.values = true := by
  decide +kernel
theorem c34tr_closed : every (GhostNGram.checkLocal c34M c34S 1) c34tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c34trl c34trr (by decide +kernel) c34trl_closed c34trr_closed
theorem c34t_closed : every (GhostNGram.checkLocal c34M c34S 1) c34t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12301) c34tl c34tr (by decide +kernel) c34tl_closed c34tr_closed
noncomputable def c34 : VerifiedNonhalting4 := ⟨c34M,
  GhostNGram.check_neverHalts c34M c34S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c34t_closed)⟩
noncomputable def c35M : Machine 4 := unpackMachine4 173973337
noncomputable def c35tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc030f30fcc000cf0c033000c303030c3330
noncomputable def c35tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f1c0c733103c4f0cf03030ccc33f0c
noncomputable def c35tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3084) c35tll c35tlr
noncomputable def c35trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccd03370cd333430df3c400dc03730d
noncomputable def c35trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cc3fcfbc03fc0fc3e3c08cc230f8f3e
noncomputable def c35tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c35trl c35trr
noncomputable def c35t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3313) c35tl c35tr
noncomputable def c35S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c35t⟩
theorem c35tll_closed : every (GhostNGram.checkLocal c35M c35S 1) c35tll.values = true := by
  decide +kernel
theorem c35tlr_closed : every (GhostNGram.checkLocal c35M c35S 1) c35tlr.values = true := by
  decide +kernel
theorem c35tl_closed : every (GhostNGram.checkLocal c35M c35S 1) c35tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3084) c35tll c35tlr (by decide +kernel) c35tll_closed c35tlr_closed
theorem c35trl_closed : every (GhostNGram.checkLocal c35M c35S 1) c35trl.values = true := by
  decide +kernel
theorem c35trr_closed : every (GhostNGram.checkLocal c35M c35S 1) c35trr.values = true := by
  decide +kernel
theorem c35tr_closed : every (GhostNGram.checkLocal c35M c35S 1) c35tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c35trl c35trr (by decide +kernel) c35trl_closed c35trr_closed
theorem c35t_closed : every (GhostNGram.checkLocal c35M c35S 1) c35t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3313) c35tl c35tr (by decide +kernel) c35tl_closed c35tr_closed
noncomputable def c35 : VerifiedNonhalting4 := ⟨c35M,
  GhostNGram.check_neverHalts c35M c35S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c35t_closed)⟩
noncomputable def c36M : Machine 4 := unpackMachine4 173973357
noncomputable def c36tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x300c3030f30fcc000cf0c033000c303030c3330
noncomputable def c36tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf1c3c4c31f0c7331fc300310c3330c3c33031
noncomputable def c36tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15372) c36tll c36tlr
noncomputable def c36trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccdf33730d03370cd3037c0df3c400dc03430d
noncomputable def c36trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f03f30cf3efcfbc033308c3ef008f02fc0bc3e
noncomputable def c36tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c36trl c36trr
noncomputable def c36t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3313) c36tl c36tr
noncomputable def c36S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c36t⟩
theorem c36tll_closed : every (GhostNGram.checkLocal c36M c36S 1) c36tll.values = true := by
  decide +kernel
theorem c36tlr_closed : every (GhostNGram.checkLocal c36M c36S 1) c36tlr.values = true := by
  decide +kernel
theorem c36tl_closed : every (GhostNGram.checkLocal c36M c36S 1) c36tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15372) c36tll c36tlr (by decide +kernel) c36tll_closed c36tlr_closed
theorem c36trl_closed : every (GhostNGram.checkLocal c36M c36S 1) c36trl.values = true := by
  decide +kernel
theorem c36trr_closed : every (GhostNGram.checkLocal c36M c36S 1) c36trr.values = true := by
  decide +kernel
theorem c36tr_closed : every (GhostNGram.checkLocal c36M c36S 1) c36tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c36trl c36trr (by decide +kernel) c36trl_closed c36trr_closed
theorem c36t_closed : every (GhostNGram.checkLocal c36M c36S 1) c36t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3313) c36tl c36tr (by decide +kernel) c36tl_closed c36tr_closed
noncomputable def c36 : VerifiedNonhalting4 := ⟨c36M,
  GhostNGram.check_neverHalts c36M c36S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c36t_closed)⟩
noncomputable def c37M : Machine 4 := unpackMachine4 173973377
noncomputable def c37tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c0c0c3300cfcc000c3030330ccc0c3000c3030f0c0f30
noncomputable def c37tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3c400d03c70f133c4c31f0c40313c33f0cc0c7331
noncomputable def c37tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13068) c37tll c37tlr
noncomputable def c37trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c023c0b002f33400230080cdc33430d3037c0dcc34ccd
noncomputable def c37trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfc0fcc3300fc033c0fc3e3cfb03e330803e30fbf3e
noncomputable def c37tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16130) c37trl c37trr
noncomputable def c37t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12301) c37tl c37tr
noncomputable def c37S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c37t⟩
theorem c37tll_closed : every (GhostNGram.checkLocal c37M c37S 1) c37tll.values = true := by
  decide +kernel
theorem c37tlr_closed : every (GhostNGram.checkLocal c37M c37S 1) c37tlr.values = true := by
  decide +kernel
theorem c37tl_closed : every (GhostNGram.checkLocal c37M c37S 1) c37tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13068) c37tll c37tlr (by decide +kernel) c37tll_closed c37tlr_closed
theorem c37trl_closed : every (GhostNGram.checkLocal c37M c37S 1) c37trl.values = true := by
  decide +kernel
theorem c37trr_closed : every (GhostNGram.checkLocal c37M c37S 1) c37trr.values = true := by
  decide +kernel
theorem c37tr_closed : every (GhostNGram.checkLocal c37M c37S 1) c37tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16130) c37trl c37trr (by decide +kernel) c37trl_closed c37trr_closed
theorem c37t_closed : every (GhostNGram.checkLocal c37M c37S 1) c37t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12301) c37tl c37tr (by decide +kernel) c37tl_closed c37tr_closed
noncomputable def c37 : VerifiedNonhalting4 := ⟨c37M,
  GhostNGram.check_neverHalts c37M c37S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c37t_closed)⟩
noncomputable def c38M : Machine 4 := unpackMachine4 173973397
noncomputable def c38tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x30df0037cc0d003c40331f0cc7c0f1f00c4030cf0c300c30000c0f0303f0c3cc31
noncomputable def c38tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xf3030300cfc03cf0fb303e0f0f8f003cc30b33020c30b30020c33730cdcf008303e
noncomputable def c38t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246541) c38tl c38tr
noncomputable def c38S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xccc00), (unpackWindows 5 3 2 0xfcc3f00), c38t⟩
theorem c38tl_closed : every (GhostNGram.checkLocal c38M c38S 2) c38tl.values = true := by
  decide +kernel
theorem c38tr_closed : every (GhostNGram.checkLocal c38M c38S 2) c38tr.values = true := by
  decide +kernel
theorem c38t_closed : every (GhostNGram.checkLocal c38M c38S 2) c38t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246541) c38tl c38tr (by decide +kernel) c38tl_closed c38tr_closed
noncomputable def c38 : VerifiedNonhalting4 := ⟨c38M,
  GhostNGram.check_neverHalts c38M c38S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c38t_closed)⟩
noncomputable def c39M : Machine 4 := unpackMachine4 173973437
noncomputable def c39tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xca0400055c32810023b56eb800089a5bae02b500000a0405680d2da0015aadab7600002b78894000000006000006eae18000012de2250056cb6add8
noncomputable def c39tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x15aadd6cec056cb75b3b000a0001a38002eeae68e015a000100cadb6d5b5552b6c696d5540002b75745000bb56f0d40029a5bc3500012dd5d15a828000302
noncomputable def c39t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 744103110933) c39tl c39tr
noncomputable def c39S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0xd2ded5b96eaadd40696eae96d4ada80030000), (unpackWindows 4 3 5 0x15a56a00028000), c39t⟩
theorem c39tl_closed : every (GhostNGram.checkLocal c39M c39S 2) c39tl.values = true := by
  decide +kernel
theorem c39tr_closed : every (GhostNGram.checkLocal c39M c39S 2) c39tr.values = true := by
  decide +kernel
theorem c39t_closed : every (GhostNGram.checkLocal c39M c39S 2) c39t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 744103110933) c39tl c39tr (by decide +kernel) c39tl_closed c39tr_closed
noncomputable def c39 : VerifiedNonhalting4 := ⟨c39M,
  GhostNGram.check_neverHalts c39M c39S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c39t_closed)⟩
noncomputable def c40M : Machine 4 := unpackMachine4 173973457
noncomputable def c40tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33cccc0f30fcc3c3000c303030c0330
noncomputable def c40tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c70f133c73313cf3f3cc0c40f1
noncomputable def c40tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13116) c40tll c40tlr
noncomputable def c40trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3008ccdf3340cdc03430dcc370cd
noncomputable def c40trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf30fc03fc0cf3e3308c3ef0fbf3e
noncomputable def c40tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3842) c40trl c40trr
noncomputable def c40t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13) c40tl c40tr
noncomputable def c40S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c40t⟩
theorem c40tll_closed : every (GhostNGram.checkLocal c40M c40S 1) c40tll.values = true := by
  decide +kernel
theorem c40tlr_closed : every (GhostNGram.checkLocal c40M c40S 1) c40tlr.values = true := by
  decide +kernel
theorem c40tl_closed : every (GhostNGram.checkLocal c40M c40S 1) c40tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13116) c40tll c40tlr (by decide +kernel) c40tll_closed c40tlr_closed
theorem c40trl_closed : every (GhostNGram.checkLocal c40M c40S 1) c40trl.values = true := by
  decide +kernel
theorem c40trr_closed : every (GhostNGram.checkLocal c40M c40S 1) c40trr.values = true := by
  decide +kernel
theorem c40tr_closed : every (GhostNGram.checkLocal c40M c40S 1) c40tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3842) c40trl c40trr (by decide +kernel) c40trl_closed c40trr_closed
theorem c40t_closed : every (GhostNGram.checkLocal c40M c40S 1) c40t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13) c40tl c40tr (by decide +kernel) c40tl_closed c40tr_closed
noncomputable def c40 : VerifiedNonhalting4 := ⟨c40M,
  GhostNGram.check_neverHalts c40M c40S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c40t_closed)⟩
noncomputable def c41M : Machine 4 := unpackMachine4 173973477
noncomputable def c41tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x303c30f0f30fcc003cf0c033000c303030c3330
noncomputable def c41tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cf100340f1c3c4cf1fcf30310cf333c3cf3331
noncomputable def c41tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15420) c41tll c41tlr
noncomputable def c41trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ccd30080cdc334ccdcc34f0d3037c0d0c37f0d
noncomputable def c41trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f03f30cf3efcfbc03f308c3e3c0bf02330bc3e
noncomputable def c41tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c41trl c41trr
noncomputable def c41t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12301) c41tl c41tr
noncomputable def c41S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c41t⟩
theorem c41tll_closed : every (GhostNGram.checkLocal c41M c41S 1) c41tll.values = true := by
  decide +kernel
theorem c41tlr_closed : every (GhostNGram.checkLocal c41M c41S 1) c41tlr.values = true := by
  decide +kernel
theorem c41tl_closed : every (GhostNGram.checkLocal c41M c41S 1) c41tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15420) c41tll c41tlr (by decide +kernel) c41tll_closed c41tlr_closed
theorem c41trl_closed : every (GhostNGram.checkLocal c41M c41S 1) c41trl.values = true := by
  decide +kernel
theorem c41trr_closed : every (GhostNGram.checkLocal c41M c41S 1) c41trr.values = true := by
  decide +kernel
theorem c41tr_closed : every (GhostNGram.checkLocal c41M c41S 1) c41tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c41trl c41trr (by decide +kernel) c41trl_closed c41trr_closed
theorem c41t_closed : every (GhostNGram.checkLocal c41M c41S 1) c41t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12301) c41tl c41tr (by decide +kernel) c41tl_closed c41tr_closed
noncomputable def c41 : VerifiedNonhalting4 := ⟨c41M,
  GhostNGram.check_neverHalts c41M c41S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c41t_closed)⟩
noncomputable def c42M : Machine 4 := unpackMachine4 173973497
noncomputable def c42tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33cccc0f30fcc3c3000c303030c0330
noncomputable def c42tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c70f133c73313cf3f3cc0c40f1
noncomputable def c42tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13116) c42tll c42tlr
noncomputable def c42trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf023337ccd30080cdc03430dcc370cd
noncomputable def c42trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf30ff03330ff3e30fbc3e3cfbc03
noncomputable def c42tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3266) c42trl c42trr
noncomputable def c42t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13) c42tl c42tr
noncomputable def c42S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c42t⟩
theorem c42tll_closed : every (GhostNGram.checkLocal c42M c42S 1) c42tll.values = true := by
  decide +kernel
theorem c42tlr_closed : every (GhostNGram.checkLocal c42M c42S 1) c42tlr.values = true := by
  decide +kernel
theorem c42tl_closed : every (GhostNGram.checkLocal c42M c42S 1) c42tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13116) c42tll c42tlr (by decide +kernel) c42tll_closed c42tlr_closed
theorem c42trl_closed : every (GhostNGram.checkLocal c42M c42S 1) c42trl.values = true := by
  decide +kernel
theorem c42trr_closed : every (GhostNGram.checkLocal c42M c42S 1) c42trr.values = true := by
  decide +kernel
theorem c42tr_closed : every (GhostNGram.checkLocal c42M c42S 1) c42tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3266) c42trl c42trr (by decide +kernel) c42trl_closed c42trr_closed
theorem c42t_closed : every (GhostNGram.checkLocal c42M c42S 1) c42t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13) c42tl c42tr (by decide +kernel) c42tl_closed c42tr_closed
noncomputable def c42 : VerifiedNonhalting4 := ⟨c42M,
  GhostNGram.check_neverHalts c42M c42S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c42t_closed)⟩
noncomputable def c43M : Machine 4 := unpackMachine4 173973557
noncomputable def c43tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33cccc0f30fcc3c3000c303030c0330
noncomputable def c43tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c70f133c73313cf3f3cc0c40f1
noncomputable def c43tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13116) c43tll c43tlr
noncomputable def c43trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3008ccdf3340cdc03430dcc370cd
noncomputable def c43trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf30fc03fc0cf3e3308c3ef0fbf3e
noncomputable def c43tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3842) c43trl c43trr
noncomputable def c43t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13) c43tl c43tr
noncomputable def c43S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c43t⟩
theorem c43tll_closed : every (GhostNGram.checkLocal c43M c43S 1) c43tll.values = true := by
  decide +kernel
theorem c43tlr_closed : every (GhostNGram.checkLocal c43M c43S 1) c43tlr.values = true := by
  decide +kernel
theorem c43tl_closed : every (GhostNGram.checkLocal c43M c43S 1) c43tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13116) c43tll c43tlr (by decide +kernel) c43tll_closed c43tlr_closed
theorem c43trl_closed : every (GhostNGram.checkLocal c43M c43S 1) c43trl.values = true := by
  decide +kernel
theorem c43trr_closed : every (GhostNGram.checkLocal c43M c43S 1) c43trr.values = true := by
  decide +kernel
theorem c43tr_closed : every (GhostNGram.checkLocal c43M c43S 1) c43tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3842) c43trl c43trr (by decide +kernel) c43trl_closed c43trr_closed
theorem c43t_closed : every (GhostNGram.checkLocal c43M c43S 1) c43t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13) c43tl c43tr (by decide +kernel) c43tl_closed c43tr_closed
noncomputable def c43 : VerifiedNonhalting4 := ⟨c43M,
  GhostNGram.check_neverHalts c43M c43S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c43t_closed)⟩
noncomputable def c44M : Machine 4 := unpackMachine4 173973577
noncomputable def c44tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3cc3100cc4033cf0cf3c0313f0c00c3c000c0f030030c3cc3c
noncomputable def c44tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc337c30d0cc37330df0037cc0d003c7c0f1f33c4030d
noncomputable def c44tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246577) c44tll c44tlr
noncomputable def c44trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcf308f0c2033083cc20030830c2cc00b3c02ccc0b30c2
noncomputable def c44trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3f30cfc033cc0cf0c3cf0fb333e0c0fb303e0f0f8f003
noncomputable def c44tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64706) c44trl c44trr
noncomputable def c44t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209101) c44tl c44tr
noncomputable def c44S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 5 3 2 0xfcc3f00), c44t⟩
theorem c44tll_closed : every (GhostNGram.checkLocal c44M c44S 2) c44tll.values = true := by
  decide +kernel
theorem c44tlr_closed : every (GhostNGram.checkLocal c44M c44S 2) c44tlr.values = true := by
  decide +kernel
theorem c44tl_closed : every (GhostNGram.checkLocal c44M c44S 2) c44tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246577) c44tll c44tlr (by decide +kernel) c44tll_closed c44tlr_closed
theorem c44trl_closed : every (GhostNGram.checkLocal c44M c44S 2) c44trl.values = true := by
  decide +kernel
theorem c44trr_closed : every (GhostNGram.checkLocal c44M c44S 2) c44trr.values = true := by
  decide +kernel
theorem c44tr_closed : every (GhostNGram.checkLocal c44M c44S 2) c44tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64706) c44trl c44trr (by decide +kernel) c44trl_closed c44trr_closed
theorem c44t_closed : every (GhostNGram.checkLocal c44M c44S 2) c44t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209101) c44tl c44tr (by decide +kernel) c44tl_closed c44tr_closed
noncomputable def c44 : VerifiedNonhalting4 := ⟨c44M,
  GhostNGram.check_neverHalts c44M c44S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c44t_closed)⟩
noncomputable def c45M : Machine 4 := unpackMachine4 173973597
noncomputable def c45tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3c30df3034030df03c7c331003c7c00df00c4033cf0cf00c30000c0f0303f0c3cc31
noncomputable def c45tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x330cfcc33f00f3c3e3c00cf303cc0fb30c20c0fb3c02cc3373002ccc083c3e
noncomputable def c45t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12493) c45tl c45tr
noncomputable def c45S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xccc00), (unpackWindows 5 3 2 0xfcc3f00), c45t⟩
theorem c45tl_closed : every (GhostNGram.checkLocal c45M c45S 2) c45tl.values = true := by
  decide +kernel
theorem c45tr_closed : every (GhostNGram.checkLocal c45M c45S 2) c45tr.values = true := by
  decide +kernel
theorem c45t_closed : every (GhostNGram.checkLocal c45M c45S 2) c45t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12493) c45tl c45tr (by decide +kernel) c45tl_closed c45tr_closed
noncomputable def c45 : VerifiedNonhalting4 := ⟨c45M,
  GhostNGram.check_neverHalts c45M c45S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c45t_closed)⟩
noncomputable def c46M : Machine 4 := unpackMachine4 173997217
noncomputable def c46t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc03f00c0033008c3ec00f0f1003703100c003103c700d
noncomputable def c46S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c46t⟩
theorem c46t_closed : every (GhostNGram.checkLocal c46M c46S 1) c46t.values = true := by
  decide +kernel
noncomputable def c46 : VerifiedNonhalting4 := ⟨c46M,
  GhostNGram.check_neverHalts c46M c46S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c46t_closed)⟩
noncomputable def c47M : Machine 4 := unpackMachine4 174053237
noncomputable def c47t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x303e3c00c33fd003c7c03dcc00803cc03f30000c000c0f0f000333c031
noncomputable def c47S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0x3c3f00), c47t⟩
theorem c47t_closed : every (GhostNGram.checkLocal c47M c47S 2) c47t.values = true := by
  decide +kernel
noncomputable def c47 : VerifiedNonhalting4 := ⟨c47M,
  GhostNGram.check_neverHalts c47M c47S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c47t_closed)⟩
noncomputable def c48M : Machine 4 := unpackMachine4 174053337
noncomputable def c48tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf00f7c031003c40cf13cfc0fff0000c00f303c3c00fcc
noncomputable def c48tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3ff0c3f3e3c00cf3c30fff73002f0ff433fdf3ff4303e
noncomputable def c48t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246013) c48tl c48tr
noncomputable def c48S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x3f3c3f00), (unpackWindows 4 3 2 0x3c3f00), c48t⟩
theorem c48tl_closed : every (GhostNGram.checkLocal c48M c48S 2) c48tl.values = true := by
  decide +kernel
theorem c48tr_closed : every (GhostNGram.checkLocal c48M c48S 2) c48tr.values = true := by
  decide +kernel
theorem c48t_closed : every (GhostNGram.checkLocal c48M c48S 2) c48t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246013) c48tl c48tr (by decide +kernel) c48tl_closed c48tr_closed
noncomputable def c48 : VerifiedNonhalting4 := ⟨c48M,
  GhostNGram.check_neverHalts c48M c48S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c48t_closed)⟩
noncomputable def c49M : Machine 4 := unpackMachine4 174053437
noncomputable def c49tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3ff03ffc0cff0f3fcfcff3f03c3c3f0f0f0000c3f030fc3c3f0fc
noncomputable def c49tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc0f8f0033cff7f3fdcc008f0fdfc3f400f1ffff3c031f00f433fd
noncomputable def c49t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65532) c49tl c49tr
noncomputable def c49S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 5 3 2 0x3f3c3f00), c49t⟩
theorem c49tl_closed : every (GhostNGram.checkLocal c49M c49S 2) c49tl.values = true := by
  decide +kernel
theorem c49tr_closed : every (GhostNGram.checkLocal c49M c49S 2) c49tr.values = true := by
  decide +kernel
theorem c49t_closed : every (GhostNGram.checkLocal c49M c49S 2) c49t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65532) c49tl c49tr (by decide +kernel) c49tl_closed c49tr_closed
noncomputable def c49 : VerifiedNonhalting4 := ⟨c49M,
  GhostNGram.check_neverHalts c49M c49S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c49t_closed)⟩
noncomputable def c50M : Machine 4 := unpackMachine4 174053457
noncomputable def c50t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c00c33fdcc008303ef00c400f1000c0f0f003ff3c03d
noncomputable def c50S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0x3c3f00), c50t⟩
theorem c50t_closed : every (GhostNGram.checkLocal c50M c50S 2) c50t.values = true := by
  decide +kernel
noncomputable def c50 : VerifiedNonhalting4 := ⟨c50M,
  GhostNGram.check_neverHalts c50M c50S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c50t_closed)⟩
noncomputable def c51M : Machine 4 := unpackMachine4 174061217
noncomputable def c51t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0fbc03c0f4c0230f8cf1f3c40f100c3031c3c403d
noncomputable def c51S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c51t⟩
theorem c51t_closed : every (GhostNGram.checkLocal c51M c51S 1) c51t.values = true := by
  decide +kernel
noncomputable def c51 : VerifiedNonhalting4 := ⟨c51M,
  GhostNGram.check_neverHalts c51M c51S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c51t_closed)⟩
noncomputable def c52M : Machine 4 := unpackMachine4 1454069217
noncomputable def c52tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c73313cc7f31c3c303100c3030ccc0331
noncomputable def c52tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcf433dccf4f3dffc403d33c7cf13fc703d
noncomputable def c52tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c52tll c52tlr
noncomputable def c52trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fbc3e3cfbf3e330bcc23c080c2c308c3e
noncomputable def c52trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f0f303fc0f3c3ff0333fbcfef00fcc3
noncomputable def c52tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12542) c52trl c52trr
noncomputable def c52t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c52tl c52tr
noncomputable def c52S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c52t⟩
theorem c52tll_closed : every (GhostNGram.checkLocal c52M c52S 1) c52tll.values = true := by
  decide +kernel
theorem c52tlr_closed : every (GhostNGram.checkLocal c52M c52S 1) c52tlr.values = true := by
  decide +kernel
theorem c52tl_closed : every (GhostNGram.checkLocal c52M c52S 1) c52tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c52tll c52tlr (by decide +kernel) c52tll_closed c52tlr_closed
theorem c52trl_closed : every (GhostNGram.checkLocal c52M c52S 1) c52trl.values = true := by
  decide +kernel
theorem c52trr_closed : every (GhostNGram.checkLocal c52M c52S 1) c52trr.values = true := by
  decide +kernel
theorem c52tr_closed : every (GhostNGram.checkLocal c52M c52S 1) c52tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12542) c52trl c52trr (by decide +kernel) c52trl_closed c52trr_closed
theorem c52t_closed : every (GhostNGram.checkLocal c52M c52S 1) c52t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c52tl c52tr (by decide +kernel) c52tl_closed c52tr_closed
noncomputable def c52 : VerifiedNonhalting4 := ⟨c52M,
  GhostNGram.check_neverHalts c52M c52S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c52t_closed)⟩
noncomputable def c53M : Machine 4 := unpackMachine4 174077217
noncomputable def c53t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcc3f30c0c330fbc03c30c03dc0f40f100c3031c3c4c02
noncomputable def c53S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c53t⟩
theorem c53t_closed : every (GhostNGram.checkLocal c53M c53S 1) c53t.values = true := by
  decide +kernel
noncomputable def c53 : VerifiedNonhalting4 := ⟨c53M,
  GhostNGram.check_neverHalts c53M c53S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c53t_closed)⟩
noncomputable def c54M : Machine 4 := unpackMachine4 7854261217
noncomputable def c54tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cf100340f1c3c4cf1f0c003100c303030c3031
noncomputable def c54tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc03fc3ef00c00ff334c0203370cd3334c3e
noncomputable def c54t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12301) c54tl c54tr
noncomputable def c54S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c54t⟩
theorem c54tl_closed : every (GhostNGram.checkLocal c54M c54S 1) c54tl.values = true := by
  decide +kernel
theorem c54tr_closed : every (GhostNGram.checkLocal c54M c54S 1) c54tr.values = true := by
  decide +kernel
theorem c54t_closed : every (GhostNGram.checkLocal c54M c54S 1) c54t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12301) c54tl c54tr (by decide +kernel) c54tl_closed c54tr_closed
noncomputable def c54 : VerifiedNonhalting4 := ⟨c54M,
  GhostNGram.check_neverHalts c54M c54S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c54t_closed)⟩
noncomputable def c55M : Machine 4 := unpackMachine4 7854269217
noncomputable def c55tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcdc3370f133c7cf1f0c303100c303030c00f1
noncomputable def c55tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc03cc03f00c00fc0f8c3ef334c0200fbc3e
noncomputable def c55t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c55tl c55tr
noncomputable def c55S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c55t⟩
theorem c55tl_closed : every (GhostNGram.checkLocal c55M c55S 1) c55tl.values = true := by
  decide +kernel
theorem c55tr_closed : every (GhostNGram.checkLocal c55M c55S 1) c55tr.values = true := by
  decide +kernel
theorem c55t_closed : every (GhostNGram.checkLocal c55M c55S 1) c55t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c55tl c55tr (by decide +kernel) c55tl_closed c55tr_closed
noncomputable def c55 : VerifiedNonhalting4 := ⟨c55M,
  GhostNGram.check_neverHalts c55M c55S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c55t_closed)⟩
noncomputable def c56M : Machine 4 := unpackMachine4 7854277217
noncomputable def c56tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf103c70f133c7c3000c303030c3031
noncomputable def c56tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300ff0fbc03003cc02c334ccdf334c3e
noncomputable def c56t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c56tl c56tr
noncomputable def c56S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c56t⟩
theorem c56tl_closed : every (GhostNGram.checkLocal c56M c56S 1) c56tl.values = true := by
  decide +kernel
theorem c56tr_closed : every (GhostNGram.checkLocal c56M c56S 1) c56tr.values = true := by
  decide +kernel
theorem c56t_closed : every (GhostNGram.checkLocal c56M c56S 1) c56t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c56tl c56tr (by decide +kernel) c56tl_closed c56tr_closed
noncomputable def c56 : VerifiedNonhalting4 := ⟨c56M,
  GhostNGram.check_neverHalts c56M c56S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c56t_closed)⟩
noncomputable def c57M : Machine 4 := unpackMachine4 7854301217
noncomputable def c57tl : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 13 0x5bc1d7a2d0157833af49c10000083af46150000075e8c2810000033af461500005019d7a2d01568000002810000000003281000ab000ceba0000000000018000000bd20e180000ab75e0ebe000000a41c3281
noncomputable def c57tr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 13 0x157833af074f0157883af074f0000075e90717000ab000004030156800006717000ab75e90c3b0000583af48322af13019d785200005bd20e58e2ad0500000302000050000058e0000533af48322af13bc1d7852
noncomputable def c57t : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 23607349561793) c57tl c57tr
noncomputable def c57S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 4 5 0xbc1d7019d783af433af483af033af075e9075e0ebd20e000ce0000600000), (unpackWindows 5 4 5 0x1578000ab015680000500000), c57t⟩
theorem c57tl_closed : every (GhostNGram.checkLocal c57M c57S 3) c57tl.values = true := by
  decide +kernel
theorem c57tr_closed : every (GhostNGram.checkLocal c57M c57S 3) c57tr.values = true := by
  decide +kernel
theorem c57t_closed : every (GhostNGram.checkLocal c57M c57S 3) c57t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 23607349561793) c57tl c57tr (by decide +kernel) c57tl_closed c57tr_closed
noncomputable def c57 : VerifiedNonhalting4 := ⟨c57M,
  GhostNGram.check_neverHalts c57M c57S 3
    (ghost_check_of_parts _ _ _ (by decide +kernel) c57t_closed)⟩
noncomputable def c58M : Machine 4 := unpackMachine4 7854309217
noncomputable def c58t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3fc00f3c00c303e00cf830c30c008c00d0c337c031000c0f030003c73002
noncomputable def c58S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0x3c3f00), c58t⟩
theorem c58t_closed : every (GhostNGram.checkLocal c58M c58S 2) c58t.values = true := by
  decide +kernel
noncomputable def c58 : VerifiedNonhalting4 := ⟨c58M,
  GhostNGram.check_neverHalts c58M c58S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c58t_closed)⟩
noncomputable def c59M : Machine 4 := unpackMachine4 7854317217
noncomputable def c59tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33002cf00830cd003c7c0f1cc337c031f30c40c30000c0f0303f0c3c331
noncomputable def c59tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc3fc30f3cc0fc00ff303f3c3e3c00f303ecc308303e0f0f8fc03
noncomputable def c59t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209666) c59tl c59tr
noncomputable def c59S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xccc00), (unpackWindows 5 3 2 0xfcc3f00), c59t⟩
theorem c59tl_closed : every (GhostNGram.checkLocal c59M c59S 2) c59tl.values = true := by
  decide +kernel
theorem c59tr_closed : every (GhostNGram.checkLocal c59M c59S 2) c59tr.values = true := by
  decide +kernel
theorem c59t_closed : every (GhostNGram.checkLocal c59M c59S 2) c59t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209666) c59tl c59tr (by decide +kernel) c59tl_closed c59tr_closed
noncomputable def c59 : VerifiedNonhalting4 := ⟨c59M,
  GhostNGram.check_neverHalts c59M c59S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c59t_closed)⟩
noncomputable def c60M : Machine 4 := unpackMachine4 7854349217
noncomputable def c60tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf103c70f133c7c3000c303030c3031
noncomputable def c60tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300ff0fbc03003cc02c3f4cfdf3f4c3e
noncomputable def c60t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c60tl c60tr
noncomputable def c60S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c60t⟩
theorem c60tl_closed : every (GhostNGram.checkLocal c60M c60S 1) c60tl.values = true := by
  decide +kernel
theorem c60tr_closed : every (GhostNGram.checkLocal c60M c60S 1) c60tr.values = true := by
  decide +kernel
theorem c60t_closed : every (GhostNGram.checkLocal c60M c60S 1) c60t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c60tl c60tr (by decide +kernel) c60tl_closed c60tr_closed
noncomputable def c60 : VerifiedNonhalting4 := ⟨c60M,
  GhostNGram.check_neverHalts c60M c60S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c60t_closed)⟩
noncomputable def c61M : Machine 4 := unpackMachine4 7854397217
noncomputable def c61t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3cf3cf0fc00f0fcfb30020c0f8f003f03f400f1033c40f30000c0f030f00c430fd
noncomputable def c61S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0x3c3f00), (unpackWindows 4 3 2 0x3c3f00), c61t⟩
theorem c61t_closed : every (GhostNGram.checkLocal c61M c61S 2) c61t.values = true := by
  decide +kernel
noncomputable def c61 : VerifiedNonhalting4 := ⟨c61M,
  GhostNGram.check_neverHalts c61M c61S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c61t_closed)⟩
noncomputable def c62M : Machine 4 := unpackMachine4 14254309217
noncomputable def c62tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x1777bfafc0ad4000028100377f2afc005d82febf00176abfafc008882f7bc80222abdef200888017bc800000000601a888000b980223e55ef20088def7bc8
noncomputable def c62tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x1e55fdb4002dfd7f6d03e80bf95740fa2afe55d03e97bf957400402f7f450010abdfd140045efec9900100bfb2640042afec992b50005fd140045ef7f45
noncomputable def c62tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 12929) c62tll c62tlr
noncomputable def c62trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x233e55e5e808c82f797a00017bfb888007dfcae520232005e5e8002800068e0001ebf9e59a8280003020010abfb3c40045efecf10000abf8c0805682fee22
noncomputable def c62trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x45ef28e7001f7f5e9ec000795cdbf00100bca39c0042af28e700017f7100cad4000689702337bde5e8056800040300017f1900c002dfdcdb7
noncomputable def c62tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 37760235898) c62trl c62trr
noncomputable def c62t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1076882673) c62tl c62tr
noncomputable def c62S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x17bf957f02febfaf7bdd57b82f7f2ae005efe50000), (unpackWindows 6 3 5 0x780ad2b5000200028000), c62t⟩
theorem c62tll_closed : every (GhostNGram.checkLocal c62M c62S 2) c62tll.values = true := by
  decide +kernel
theorem c62tlr_closed : every (GhostNGram.checkLocal c62M c62S 2) c62tlr.values = true := by
  decide +kernel
theorem c62tl_closed : every (GhostNGram.checkLocal c62M c62S 2) c62tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 12929) c62tll c62tlr (by decide +kernel) c62tll_closed c62tlr_closed
theorem c62trl_closed : every (GhostNGram.checkLocal c62M c62S 2) c62trl.values = true := by
  decide +kernel
theorem c62trr_closed : every (GhostNGram.checkLocal c62M c62S 2) c62trr.values = true := by
  decide +kernel
theorem c62tr_closed : every (GhostNGram.checkLocal c62M c62S 2) c62tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 37760235898) c62trl c62trr (by decide +kernel) c62trl_closed c62trr_closed
theorem c62t_closed : every (GhostNGram.checkLocal c62M c62S 2) c62t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1076882673) c62tl c62tr (by decide +kernel) c62tl_closed c62tr_closed
noncomputable def c62 : VerifiedNonhalting4 := ⟨c62M,
  GhostNGram.check_neverHalts c62M c62S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c62t_closed)⟩
noncomputable def c63M : Machine 4 := unpackMachine4 14254317217
noncomputable def c63t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0fff0300ff303f00c3033c0cc0203370cd03c403030c3031c3c4c3e
noncomputable def c63S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c63t⟩
theorem c63t_closed : every (GhostNGram.checkLocal c63M c63S 1) c63t.values = true := by
  decide +kernel
noncomputable def c63 : VerifiedNonhalting4 := ⟨c63M,
  GhostNGram.check_neverHalts c63M c63S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c63t_closed)⟩
noncomputable def c64M : Machine 4 := unpackMachine4 14254397217
noncomputable def c64t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0fffc300ff3c3f00c3c33f0cc0203f70fd03c403030c3031c3c4c3e
noncomputable def c64S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c64t⟩
theorem c64t_closed : every (GhostNGram.checkLocal c64M c64S 1) c64t.values = true := by
  decide +kernel
noncomputable def c64 : VerifiedNonhalting4 := ⟨c64M,
  GhostNGram.check_neverHalts c64M c64S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c64t_closed)⟩
noncomputable def c65M : Machine 4 := unpackMachine4 21934245217
noncomputable def c65t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xff03f30fbc3ef00ccf1f3c40f100c3031c3c4c02
noncomputable def c65S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c65t⟩
theorem c65t_closed : every (GhostNGram.checkLocal c65M c65S 1) c65t.values = true := by
  decide +kernel
noncomputable def c65 : VerifiedNonhalting4 := ⟨c65M,
  GhostNGram.check_neverHalts c65M c65S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c65t_closed)⟩
noncomputable def c66M : Machine 4 := unpackMachine4 23214245217
noncomputable def c66t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xccfc0cfe3c00fc03fcc008f0c2000c3c031003c4303e
noncomputable def c66S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0x3c3f00), c66t⟩
theorem c66t_closed : every (GhostNGram.checkLocal c66M c66S 2) c66t.values = true := by
  decide +kernel
noncomputable def c66 : VerifiedNonhalting4 := ⟨c66M,
  GhostNGram.check_neverHalts c66M c66S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c66t_closed)⟩
noncomputable def c67M : Machine 4 := unpackMachine4 24494253217
noncomputable def c67t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x303ff30c03fc30fc03030ccc3300800dc0340f100c3031c3c4c3e
noncomputable def c67S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c67t⟩
theorem c67t_closed : every (GhostNGram.checkLocal c67M c67S 1) c67t.values = true := by
  decide +kernel
noncomputable def c67 : VerifiedNonhalting4 := ⟨c67M,
  GhostNGram.check_neverHalts c67M c67S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c67t_closed)⟩
noncomputable def c68M : Machine 4 := unpackMachine4 174613257
noncomputable def c68t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30fbc03f3370f13334c32c0c4f0cfc3030c00c3c30cc300f1
noncomputable def c68S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c68t⟩
theorem c68t_closed : every (GhostNGram.checkLocal c68M c68S 1) c68t.values = true := by
  decide +kernel
noncomputable def c68 : VerifiedNonhalting4 := ⟨c68M,
  GhostNGram.check_neverHalts c68M c68S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c68t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part178
