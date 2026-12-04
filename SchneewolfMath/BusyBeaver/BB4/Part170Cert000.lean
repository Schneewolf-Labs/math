import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part170
noncomputable def c0M : Machine 4 := unpackMachine4 141765277
noncomputable def c0t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf03b003300bcf10008c0ec3c403103c400c00c3030c030cf1
noncomputable def c0S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c0t⟩
theorem c0t_closed : every (GhostNGram.checkLocal c0M c0S 1) c0t.values = true := by
  decide +kernel
noncomputable def c0 : VerifiedNonhalting4 := ⟨c0M,
  GhostNGram.check_neverHalts c0M c0S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c0t_closed)⟩
noncomputable def c1M : Machine 4 := unpackMachine4 141765337
noncomputable def c1tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc0f1f03c70031003c700f1f00c0000c000c30030300c3000c
noncomputable def c1tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf000cf00efc038c0030c008300ecc3c4f0f1fc3c7300e
noncomputable def c1t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12529) c1tl c1tr
noncomputable def c1S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1t⟩
theorem c1tl_closed : every (GhostNGram.checkLocal c1M c1S 2) c1tl.values = true := by
  decide +kernel
theorem c1tr_closed : every (GhostNGram.checkLocal c1M c1S 2) c1tr.values = true := by
  decide +kernel
theorem c1t_closed : every (GhostNGram.checkLocal c1M c1S 2) c1t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12529) c1tl c1tr (by decide +kernel) c1tl_closed c1tr_closed
noncomputable def c1 : VerifiedNonhalting4 := ⟨c1M,
  GhostNGram.check_neverHalts c1M c1S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1t_closed)⟩
noncomputable def c2M : Machine 4 := unpackMachine4 141813357
noncomputable def c2tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x300c3030f30fcc000cf0c033000c303030c3330
noncomputable def c2tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf1c3c4c31f0c4331fc300310c3330c3c33031
noncomputable def c2tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15372) c2tll c2tlr
noncomputable def c2trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ccd30080cdc334ccd3037c0df3c400dc03430d
noncomputable def c2trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc30ff0ec00f303303bc0e3c0bf023308f0e
noncomputable def c2tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c2trl c2trr
noncomputable def c2t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3313) c2tl c2tr
noncomputable def c2S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c2t⟩
theorem c2tll_closed : every (GhostNGram.checkLocal c2M c2S 1) c2tll.values = true := by
  decide +kernel
theorem c2tlr_closed : every (GhostNGram.checkLocal c2M c2S 1) c2tlr.values = true := by
  decide +kernel
theorem c2tl_closed : every (GhostNGram.checkLocal c2M c2S 1) c2tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15372) c2tll c2tlr (by decide +kernel) c2tll_closed c2tlr_closed
theorem c2trl_closed : every (GhostNGram.checkLocal c2M c2S 1) c2trl.values = true := by
  decide +kernel
theorem c2trr_closed : every (GhostNGram.checkLocal c2M c2S 1) c2trr.values = true := by
  decide +kernel
theorem c2tr_closed : every (GhostNGram.checkLocal c2M c2S 1) c2tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c2trl c2trr (by decide +kernel) c2trl_closed c2trr_closed
theorem c2t_closed : every (GhostNGram.checkLocal c2M c2S 1) c2t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3313) c2tl c2tr (by decide +kernel) c2tl_closed c2tr_closed
noncomputable def c2 : VerifiedNonhalting4 := ⟨c2M,
  GhostNGram.check_neverHalts c2M c2S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2t_closed)⟩
noncomputable def c3M : Machine 4 := unpackMachine4 141829357
noncomputable def c3tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc7031f03030ccc3000cc030c3000c3030f0c0c0c
noncomputable def c3tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc340cdc034c0df034cf1f3c40f1f0c4331c3c400d
noncomputable def c3tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3121) c3tll c3tlr
noncomputable def c3trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x330800ecc08f02fc08c02f0080023337ccdc008302
noncomputable def c3trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30f0c3c00c303cc0cf0efc3830e303bc0ecc38003
noncomputable def c3tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12302) c3trl c3trr
noncomputable def c3t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c3tl c3tr
noncomputable def c3S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c3t⟩
theorem c3tll_closed : every (GhostNGram.checkLocal c3M c3S 1) c3tll.values = true := by
  decide +kernel
theorem c3tlr_closed : every (GhostNGram.checkLocal c3M c3S 1) c3tlr.values = true := by
  decide +kernel
theorem c3tl_closed : every (GhostNGram.checkLocal c3M c3S 1) c3tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3121) c3tll c3tlr (by decide +kernel) c3tll_closed c3tlr_closed
theorem c3trl_closed : every (GhostNGram.checkLocal c3M c3S 1) c3trl.values = true := by
  decide +kernel
theorem c3trr_closed : every (GhostNGram.checkLocal c3M c3S 1) c3trr.values = true := by
  decide +kernel
theorem c3tr_closed : every (GhostNGram.checkLocal c3M c3S 1) c3tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12302) c3trl c3trr (by decide +kernel) c3trl_closed c3trr_closed
theorem c3t_closed : every (GhostNGram.checkLocal c3M c3S 1) c3t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c3tl c3tr (by decide +kernel) c3tl_closed c3tr_closed
noncomputable def c3 : VerifiedNonhalting4 := ⟨c3M,
  GhostNGram.check_neverHalts c3M c3S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3t_closed)⟩
noncomputable def c4M : Machine 4 := unpackMachine4 141837357
noncomputable def c4tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c703130c4c0c00c000cc030031
noncomputable def c4tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x300c003c00fc02003700d3008c0e
noncomputable def c4t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c4tl c4tr
noncomputable def c4S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c4t⟩
theorem c4tl_closed : every (GhostNGram.checkLocal c4M c4S 1) c4tl.values = true := by
  decide +kernel
theorem c4tr_closed : every (GhostNGram.checkLocal c4M c4S 1) c4tr.values = true := by
  decide +kernel
theorem c4t_closed : every (GhostNGram.checkLocal c4M c4S 1) c4t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c4tl c4tr (by decide +kernel) c4tl_closed c4tr_closed
noncomputable def c4 : VerifiedNonhalting4 := ⟨c4M,
  GhostNGram.check_neverHalts c4M c4S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4t_closed)⟩
noncomputable def c5M : Machine 4 := unpackMachine4 141901357
noncomputable def c5tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x5a1b0c874000a66321b0002e18c86c015403321d0b471b1885c00000000600aa400068142d1c0362170b47631885c
noncomputable def c5tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xb47630cbb1000a66436a4b4700ccbb12d1c6c32ec400031909952a900000a0400000032810000c84ca0405500d0ea1
noncomputable def c5tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 24263051380) c5tll c5tlr
noncomputable def c5trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xaae8006642a3ae03630ca8eb9b18c32a3af8c630c8002800050e01698c43ae4002e190dd1520a0000c0a8eb8006c32
noncomputable def c5trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x5a618c743000ac642938055000040301686631d0cb4e9b1864201766c3190805de30c6422d3a0361908b4ee318642
noncomputable def c5tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 25099552322) c5trl c5trr
noncomputable def c5t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 24187571897) c5tl c5tr
noncomputable def c5S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x18c60d8c00d863218c30d86618c331803300030000), (unpackWindows 6 3 5 0x5a168e015455200028000), c5t⟩
theorem c5tll_closed : every (GhostNGram.checkLocal c5M c5S 2) c5tll.values = true := by
  decide +kernel
theorem c5tlr_closed : every (GhostNGram.checkLocal c5M c5S 2) c5tlr.values = true := by
  decide +kernel
theorem c5tl_closed : every (GhostNGram.checkLocal c5M c5S 2) c5tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 24263051380) c5tll c5tlr (by decide +kernel) c5tll_closed c5tlr_closed
theorem c5trl_closed : every (GhostNGram.checkLocal c5M c5S 2) c5trl.values = true := by
  decide +kernel
theorem c5trr_closed : every (GhostNGram.checkLocal c5M c5S 2) c5trr.values = true := by
  decide +kernel
theorem c5tr_closed : every (GhostNGram.checkLocal c5M c5S 2) c5tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 25099552322) c5trl c5trr (by decide +kernel) c5trl_closed c5trr_closed
theorem c5t_closed : every (GhostNGram.checkLocal c5M c5S 2) c5t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 24187571897) c5tl c5tr (by decide +kernel) c5tl_closed c5tr_closed
noncomputable def c5 : VerifiedNonhalting4 := ⟨c5M,
  GhostNGram.check_neverHalts c5M c5S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5t_closed)⟩
noncomputable def c6M : Machine 4 := unpackMachine4 141909357
noncomputable def c6tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x2998eca900013e5e25405500ceda10001130ca04aa400002810000000ca04000318e895000a6631d90002ba7cba8000b79f2ea00005e26180000000006000003a261802a900019c5005500cc76c
noncomputable def c6tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x154c74686c05572f1a1b0155cbcf94805c80cc63a0154c74f9480550000403000b7899438002800050e000ae89943800031d13022aa93e5e71548280003020001cbc4c08aad800663a
noncomputable def c6t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 732880759237) c6tl c6tr
noncomputable def c6S : GhostNGram.Certificate 4 := ⟨(unpackWindows 14 3 5 0x2f3e3a7c9f2fcbcd8e9f2f163a2c638cc600ccbc4ce8980030000), (unpackWindows 4 3 5 0x15455200028000), c6t⟩
theorem c6tl_closed : every (GhostNGram.checkLocal c6M c6S 2) c6tl.values = true := by
  decide +kernel
theorem c6tr_closed : every (GhostNGram.checkLocal c6M c6S 2) c6tr.values = true := by
  decide +kernel
theorem c6t_closed : every (GhostNGram.checkLocal c6M c6S 2) c6t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 732880759237) c6tl c6tr (by decide +kernel) c6tl_closed c6tr_closed
noncomputable def c6 : VerifiedNonhalting4 := ⟨c6M,
  GhostNGram.check_neverHalts c6M c6S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c6t_closed)⟩
noncomputable def c7M : Machine 4 := unpackMachine4 141917357
noncomputable def c7tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f1c0c4c3103c4c0c00c000cc030031
noncomputable def c7tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x330c0c3c30cc0ec0f4c02f00b003
noncomputable def c7t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c7tl c7tr
noncomputable def c7S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c7t⟩
theorem c7tl_closed : every (GhostNGram.checkLocal c7M c7S 1) c7tl.values = true := by
  decide +kernel
theorem c7tr_closed : every (GhostNGram.checkLocal c7M c7S 1) c7tr.values = true := by
  decide +kernel
theorem c7t_closed : every (GhostNGram.checkLocal c7M c7S 1) c7t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c7tl c7tr (by decide +kernel) c7tl_closed c7tr_closed
noncomputable def c7 : VerifiedNonhalting4 := ⟨c7M,
  GhostNGram.check_neverHalts c7M c7S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c7t_closed)⟩
noncomputable def c8M : Machine 4 := unpackMachine4 141813377
noncomputable def c8tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x300c3030f30fcc000cf0c033000c303030c3330
noncomputable def c8tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3c40f1c3c4cf1fc300310c3330c3c30331
noncomputable def c8tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15372) c8tll c8tlr
noncomputable def c8trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf02330b002300bc023337ccd0c340cdc334002
noncomputable def c8trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc30f0030c0f3033c3bf0ec038c0ef038003
noncomputable def c8tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 14) c8trl c8trr
noncomputable def c8t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13) c8tl c8tr
noncomputable def c8S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c8t⟩
theorem c8tll_closed : every (GhostNGram.checkLocal c8M c8S 1) c8tll.values = true := by
  decide +kernel
theorem c8tlr_closed : every (GhostNGram.checkLocal c8M c8S 1) c8tlr.values = true := by
  decide +kernel
theorem c8tl_closed : every (GhostNGram.checkLocal c8M c8S 1) c8tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15372) c8tll c8tlr (by decide +kernel) c8tll_closed c8tlr_closed
theorem c8trl_closed : every (GhostNGram.checkLocal c8M c8S 1) c8trl.values = true := by
  decide +kernel
theorem c8trr_closed : every (GhostNGram.checkLocal c8M c8S 1) c8trr.values = true := by
  decide +kernel
theorem c8tr_closed : every (GhostNGram.checkLocal c8M c8S 1) c8tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 14) c8trl c8trr (by decide +kernel) c8trl_closed c8trr_closed
theorem c8t_closed : every (GhostNGram.checkLocal c8M c8S 1) c8t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13) c8tl c8tr (by decide +kernel) c8tl_closed c8tr_closed
noncomputable def c8 : VerifiedNonhalting4 := ⟨c8M,
  GhostNGram.check_neverHalts c8M c8S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c8t_closed)⟩
noncomputable def c9M : Machine 4 := unpackMachine4 141821377
noncomputable def c9tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f0c00c730cf03030c3c3000cc030c3000c3030f0c0c0c
noncomputable def c9tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x300d3037cf1c3c4cf10034f31fcc433130c7c31ccc40f1
noncomputable def c9tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12337) c9tll c9tlr
noncomputable def c9trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c023c0b002f33400230080cdc334f0d0c3730dfc34ccd
noncomputable def c9trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3303c30f003fc380030c0cc0ef03800e330bcc2c038f0e
noncomputable def c9tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16130) c9trl c9trr
noncomputable def c9t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15373) c9tl c9tr
noncomputable def c9S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c9t⟩
theorem c9tll_closed : every (GhostNGram.checkLocal c9M c9S 1) c9tll.values = true := by
  decide +kernel
theorem c9tlr_closed : every (GhostNGram.checkLocal c9M c9S 1) c9tlr.values = true := by
  decide +kernel
theorem c9tl_closed : every (GhostNGram.checkLocal c9M c9S 1) c9tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12337) c9tll c9tlr (by decide +kernel) c9tll_closed c9tlr_closed
theorem c9trl_closed : every (GhostNGram.checkLocal c9M c9S 1) c9trl.values = true := by
  decide +kernel
theorem c9trr_closed : every (GhostNGram.checkLocal c9M c9S 1) c9trr.values = true := by
  decide +kernel
theorem c9tr_closed : every (GhostNGram.checkLocal c9M c9S 1) c9tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16130) c9trl c9trr (by decide +kernel) c9trl_closed c9trr_closed
theorem c9t_closed : every (GhostNGram.checkLocal c9M c9S 1) c9t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15373) c9tl c9tr (by decide +kernel) c9tl_closed c9tr_closed
noncomputable def c9 : VerifiedNonhalting4 := ⟨c9M,
  GhostNGram.check_neverHalts c9M c9S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c9t_closed)⟩
noncomputable def c10M : Machine 4 := unpackMachine4 141829377
noncomputable def c10tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x330c00c4c0cf03030cf0c000c00c303030c300c
noncomputable def c10tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3340cdc334ccdf3c400d03c70f133c430d
noncomputable def c10tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c10tll c10tlr
noncomputable def c10trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x300e303bf02330800e0c0b302c008c02f008f02
noncomputable def c10trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc30c303cc0c0c3fc380030c3b30e3c3b003
noncomputable def c10tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15374) c10trl c10trr
noncomputable def c10t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 2) c10tl c10tr
noncomputable def c10S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c10t⟩
theorem c10tll_closed : every (GhostNGram.checkLocal c10M c10S 1) c10tll.values = true := by
  decide +kernel
theorem c10tlr_closed : every (GhostNGram.checkLocal c10M c10S 1) c10tlr.values = true := by
  decide +kernel
theorem c10tl_closed : every (GhostNGram.checkLocal c10M c10S 1) c10tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c10tll c10tlr (by decide +kernel) c10tll_closed c10tlr_closed
theorem c10trl_closed : every (GhostNGram.checkLocal c10M c10S 1) c10trl.values = true := by
  decide +kernel
theorem c10trr_closed : every (GhostNGram.checkLocal c10M c10S 1) c10trr.values = true := by
  decide +kernel
theorem c10tr_closed : every (GhostNGram.checkLocal c10M c10S 1) c10tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15374) c10trl c10trr (by decide +kernel) c10trl_closed c10trr_closed
theorem c10t_closed : every (GhostNGram.checkLocal c10M c10S 1) c10t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 2) c10tl c10tr (by decide +kernel) c10tl_closed c10tr_closed
noncomputable def c10 : VerifiedNonhalting4 := ⟨c10M,
  GhostNGram.check_neverHalts c10M c10S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c10t_closed)⟩
noncomputable def c11M : Machine 4 := unpackMachine4 141837377
noncomputable def c11tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xca066ab00147342a900000a04089d1daca800000000600aa40006714000a676b2a01c9d1daca8
noncomputable def c11tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xa000143800e3b5984d520a0000c0800e3b599c19aac0019ae66ab00146b90010ed667040043b5984d
noncomputable def c11tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 62232597) c11tll c11tlr
noncomputable def c11tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x1acc39cd135028eb6be4d40a3adad13500ceb6b0001acc100c0006b30e23e4d4033adac1c9d1da56607266769598089d1da566e4d40a3b56805500ced22559a0002949135028ed5a022667695980550000403
noncomputable def c11t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1470623648282) c11tl c11tr
noncomputable def c11S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0xa3b46769dac8014051c03380030000), (unpackWindows 11 3 5 0x726ab03930227c9a913500aa2a9000200028000), c11t⟩
theorem c11tll_closed : every (GhostNGram.checkLocal c11M c11S 2) c11tll.values = true := by
  decide +kernel
theorem c11tlr_closed : every (GhostNGram.checkLocal c11M c11S 2) c11tlr.values = true := by
  decide +kernel
theorem c11tl_closed : every (GhostNGram.checkLocal c11M c11S 2) c11tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 62232597) c11tll c11tlr (by decide +kernel) c11tll_closed c11tlr_closed
theorem c11tr_closed : every (GhostNGram.checkLocal c11M c11S 2) c11tr.values = true := by
  decide +kernel
theorem c11t_closed : every (GhostNGram.checkLocal c11M c11S 2) c11t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1470623648282) c11tl c11tr (by decide +kernel) c11tl_closed c11tr_closed
noncomputable def c11 : VerifiedNonhalting4 := ⟨c11M,
  GhostNGram.check_neverHalts c11M c11S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c11t_closed)⟩
noncomputable def c12M : Machine 4 := unpackMachine4 141909377
noncomputable def c12tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x11b55e5400000032810000f30ca0400032d5795000a665aaa0002d636aa80000000060000055e61802a900019850aa40000281
noncomputable def c12tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x555aaf91b01540332c880555ab1b4a0154000100c002800050e2aa51b562f5482800030200016abcc08002d5e650e
noncomputable def c12t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 732613662909) c12tl c12tr
noncomputable def c12S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x2b1b19968daacb56d58daaf019957980030000), (unpackWindows 4 3 5 0x15455200028000), c12t⟩
theorem c12tl_closed : every (GhostNGram.checkLocal c12M c12S 2) c12tl.values = true := by
  decide +kernel
theorem c12tr_closed : every (GhostNGram.checkLocal c12M c12S 2) c12tr.values = true := by
  decide +kernel
theorem c12t_closed : every (GhostNGram.checkLocal c12M c12S 2) c12t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 732613662909) c12tl c12tr (by decide +kernel) c12tl_closed c12tr_closed
noncomputable def c12 : VerifiedNonhalting4 := ⟨c12M,
  GhostNGram.check_neverHalts c12M c12S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c12t_closed)⟩
noncomputable def c13M : Machine 4 := unpackMachine4 141917377
noncomputable def c13t : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x5271b5b000149bd00c0005271b23015403328894828000302000a000143805500004030010ca4e2f400000032810000ca4de5400299949a800000000600aa400066142a900000a0400b32938c5
noncomputable def c13S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x1994652603300030000), (unpackWindows 4 3 5 0x15455200028000), c13t⟩
theorem c13t_closed : every (GhostNGram.checkLocal c13M c13S 2) c13t.values = true := by
  decide +kernel
noncomputable def c13 : VerifiedNonhalting4 := ⟨c13M,
  GhostNGram.check_neverHalts c13M c13S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c13t_closed)⟩
noncomputable def c14M : Machine 4 := unpackMachine4 141765397
noncomputable def c14t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc00cc033008c0e000f03103c700c00c000c00c70f1
noncomputable def c14S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c14t⟩
theorem c14t_closed : every (GhostNGram.checkLocal c14M c14S 1) c14t.values = true := by
  decide +kernel
noncomputable def c14 : VerifiedNonhalting4 := ⟨c14M,
  GhostNGram.check_neverHalts c14M c14S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c14t_closed)⟩
noncomputable def c15M : Machine 4 := unpackMachine4 141813437
noncomputable def c15tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc00f0c330f0cc0003c0c0c00330000c0c030f00c30330
noncomputable def c15tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xccf1fc3c40cf1c33c730f1003c700f10c3c4f0f1
noncomputable def c15tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196657) c15tll c15tlr
noncomputable def c15trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x300e0033700cd0c00bfcf10f3c73cf13f3c7000d
noncomputable def c15trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c0c33000fc0033030cf30efc038330eccc3bf30e
noncomputable def c15tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61454) c15trl c15trr
noncomputable def c15t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 249073) c15tl c15tr
noncomputable def c15S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c15t⟩
theorem c15tll_closed : every (GhostNGram.checkLocal c15M c15S 2) c15tll.values = true := by
  decide +kernel
theorem c15tlr_closed : every (GhostNGram.checkLocal c15M c15S 2) c15tlr.values = true := by
  decide +kernel
theorem c15tl_closed : every (GhostNGram.checkLocal c15M c15S 2) c15tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196657) c15tll c15tlr (by decide +kernel) c15tll_closed c15tlr_closed
theorem c15trl_closed : every (GhostNGram.checkLocal c15M c15S 2) c15trl.values = true := by
  decide +kernel
theorem c15trr_closed : every (GhostNGram.checkLocal c15M c15S 2) c15trr.values = true := by
  decide +kernel
theorem c15tr_closed : every (GhostNGram.checkLocal c15M c15S 2) c15tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61454) c15trl c15trr (by decide +kernel) c15trl_closed c15trr_closed
theorem c15t_closed : every (GhostNGram.checkLocal c15M c15S 2) c15t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 249073) c15tl c15tr (by decide +kernel) c15tl_closed c15tr_closed
noncomputable def c15 : VerifiedNonhalting4 := ⟨c15M,
  GhostNGram.check_neverHalts c15M c15S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c15t_closed)⟩
noncomputable def c16M : Machine 4 := unpackMachine4 141829437
noncomputable def c16tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x2a900000a05569d59aca8000b986b2a1569e61aca89a900019e514878000a980000000060000066061802a900019e50002d59aca8
noncomputable def c16tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x2aad0d667066a4001563d2aaccd667066ab33599c100010d660566ab00159b10000000ca0400040c32810000cd66054aa4001563d
noncomputable def c16tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2655363531393) c16tll c16tlr
noncomputable def c16trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xb4d40ab3488002800050e000b981943805502acd229aad0d6613548280003022aaccd661366ab335984d2aad0d661340006b30302
noncomputable def c16trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2d356b30b6bb4d4000100c0556b30b1bb4d40ab2dad569e61a5660155acc356ad356b30d5a55a756695980550000403
noncomputable def c16tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1471428953430) c16trl c16trr
noncomputable def c16t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2657313200577) c16tl c16tr
noncomputable def c16S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x661aab350d659ac8015d6600ab33030000), (unpackWindows 9 3 5 0x4d562aacab4ed3500aa9a9055200028000), c16t⟩
theorem c16tll_closed : every (GhostNGram.checkLocal c16M c16S 2) c16tll.values = true := by
  decide +kernel
theorem c16tlr_closed : every (GhostNGram.checkLocal c16M c16S 2) c16tlr.values = true := by
  decide +kernel
theorem c16tl_closed : every (GhostNGram.checkLocal c16M c16S 2) c16tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2655363531393) c16tll c16tlr (by decide +kernel) c16tll_closed c16tlr_closed
theorem c16trl_closed : every (GhostNGram.checkLocal c16M c16S 2) c16trl.values = true := by
  decide +kernel
theorem c16trr_closed : every (GhostNGram.checkLocal c16M c16S 2) c16trr.values = true := by
  decide +kernel
theorem c16tr_closed : every (GhostNGram.checkLocal c16M c16S 2) c16tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1471428953430) c16trl c16trr (by decide +kernel) c16trl_closed c16trr_closed
theorem c16t_closed : every (GhostNGram.checkLocal c16M c16S 2) c16t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2657313200577) c16tl c16tr (by decide +kernel) c16tl_closed c16tr_closed
noncomputable def c16 : VerifiedNonhalting4 := ⟨c16M,
  GhostNGram.check_neverHalts c16M c16S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c16t_closed)⟩
noncomputable def c17M : Machine 4 := unpackMachine4 141837437
noncomputable def c17t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf030c0f303303b0cd300b003c3c403103c403c00c0c30c0f00cd
noncomputable def c17S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c17t⟩
theorem c17t_closed : every (GhostNGram.checkLocal c17M c17S 1) c17t.values = true := by
  decide +kernel
noncomputable def c17 : VerifiedNonhalting4 := ⟨c17M,
  GhostNGram.check_neverHalts c17M c17S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c17t_closed)⟩
noncomputable def c18M : Machine 4 := unpackMachine4 141909437
noncomputable def c18tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x375989500013d66254aa400002810000000ca0400044c3281521e0002a60002d5baca80000000060000066261802a900019e50002e67aca8
noncomputable def c18tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x155acc6c6c05502add220155accf56805500004030001acc4c08002800050e2aacdd66714aab4f599c5520a0000c08002e62650e
noncomputable def c18t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 731218269885) c18tl c18tr
noncomputable def c18S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x333d55ba9eb2dd6400aeb33d6620ab73130000), (unpackWindows 4 3 5 0x15455200028000), c18t⟩
theorem c18tl_closed : every (GhostNGram.checkLocal c18M c18S 2) c18tl.values = true := by
  decide +kernel
theorem c18tr_closed : every (GhostNGram.checkLocal c18M c18S 2) c18tr.values = true := by
  decide +kernel
theorem c18t_closed : every (GhostNGram.checkLocal c18M c18S 2) c18t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 731218269885) c18tl c18tr (by decide +kernel) c18tl_closed c18tr_closed
noncomputable def c18 : VerifiedNonhalting4 := ⟨c18M,
  GhostNGram.check_neverHalts c18M c18S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c18t_closed)⟩
noncomputable def c19M : Machine 4 := unpackMachine4 141917437
noncomputable def c19t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfc30f0f3c3303b0fd300b003c3c403103c403c00c0c30c0f00fd
noncomputable def c19S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c19t⟩
theorem c19t_closed : every (GhostNGram.checkLocal c19M c19S 1) c19t.values = true := by
  decide +kernel
noncomputable def c19 : VerifiedNonhalting4 := ⟨c19M,
  GhostNGram.check_neverHalts c19M c19S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c19t_closed)⟩
noncomputable def c20M : Machine 4 := unpackMachine4 1421765537
noncomputable def c20tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x303f1f03c403f1c03c70031003c4c0f1000f0c0f0f03c000f0000c30030c03c3003c
noncomputable def c20tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3c00f3000cc00f3c33830cecc33bf0ce0c03bf3f10c00b33f1f0fc433f13cfc7300e
noncomputable def c20t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50161) c20tl c20tr
noncomputable def c20S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c20t⟩
theorem c20tl_closed : every (GhostNGram.checkLocal c20M c20S 2) c20tl.values = true := by
  decide +kernel
theorem c20tr_closed : every (GhostNGram.checkLocal c20M c20S 2) c20tr.values = true := by
  decide +kernel
theorem c20t_closed : every (GhostNGram.checkLocal c20M c20S 2) c20t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50161) c20tl c20tr (by decide +kernel) c20tl_closed c20tr_closed
noncomputable def c20 : VerifiedNonhalting4 := ⟨c20M,
  GhostNGram.check_neverHalts c20M c20S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c20t_closed)⟩
noncomputable def c21M : Machine 4 := unpackMachine4 2701765537
noncomputable def c21tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x303f130fc700f1c00c400f100fc7c0f0000f300f0000c000f0303c3003c
noncomputable def c21tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc00ff003ff0cecc338f0ce3000c30020c038f3f10cfc733f1fcfc430ce
noncomputable def c21t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246769) c21tl c21tr
noncomputable def c21S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c21t⟩
theorem c21tl_closed : every (GhostNGram.checkLocal c21M c21S 2) c21tl.values = true := by
  decide +kernel
theorem c21tr_closed : every (GhostNGram.checkLocal c21M c21S 2) c21tr.values = true := by
  decide +kernel
theorem c21t_closed : every (GhostNGram.checkLocal c21M c21S 2) c21t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246769) c21tl c21tr (by decide +kernel) c21tl_closed c21tr_closed
noncomputable def c21 : VerifiedNonhalting4 := ⟨c21M,
  GhostNGram.check_neverHalts c21M c21S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c21t_closed)⟩
noncomputable def c22M : Machine 4 := unpackMachine4 3981765537
noncomputable def c22tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3003c303c3c0f0000f000f0000c0c030f00c300f0
noncomputable def c22tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc0fc7f0f100fc730f1003c700f10c3c4f0f1
noncomputable def c22tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196657) c22tll c22tlr
noncomputable def c22trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf00ec000830020c038f3f1f0fc433f1ccfc7f3f1
noncomputable def c22trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf003fc0033003ff0ce0c33b30ce3c338c003
noncomputable def c22tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258062) c22trl c22trr
noncomputable def c22t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50161) c22tl c22tr
noncomputable def c22S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c22t⟩
theorem c22tll_closed : every (GhostNGram.checkLocal c22M c22S 2) c22tll.values = true := by
  decide +kernel
theorem c22tlr_closed : every (GhostNGram.checkLocal c22M c22S 2) c22tlr.values = true := by
  decide +kernel
theorem c22tl_closed : every (GhostNGram.checkLocal c22M c22S 2) c22tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196657) c22tll c22tlr (by decide +kernel) c22tll_closed c22tlr_closed
theorem c22trl_closed : every (GhostNGram.checkLocal c22M c22S 2) c22trl.values = true := by
  decide +kernel
theorem c22trr_closed : every (GhostNGram.checkLocal c22M c22S 2) c22trr.values = true := by
  decide +kernel
theorem c22tr_closed : every (GhostNGram.checkLocal c22M c22S 2) c22tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258062) c22trl c22trr (by decide +kernel) c22trl_closed c22trr_closed
theorem c22t_closed : every (GhostNGram.checkLocal c22M c22S 2) c22t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50161) c22tl c22tr (by decide +kernel) c22tl_closed c22tr_closed
noncomputable def c22 : VerifiedNonhalting4 := ⟨c22M,
  GhostNGram.check_neverHalts c22M c22S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c22t_closed)⟩
noncomputable def c23M : Machine 4 := unpackMachine4 5261765537
noncomputable def c23tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc0fc4c3f1c03c70031003c403f1c00f3c0f0000f300f0000c000f0303c00031
noncomputable def c23tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3003fc00fc000cf0cefc338c0030c33830020c038f3f10cfc733f1fcfc730ce
noncomputable def c23t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246769) c23tl c23tr
noncomputable def c23S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c23t⟩
theorem c23tl_closed : every (GhostNGram.checkLocal c23M c23S 2) c23tl.values = true := by
  decide +kernel
theorem c23tr_closed : every (GhostNGram.checkLocal c23M c23S 2) c23tr.values = true := by
  decide +kernel
theorem c23t_closed : every (GhostNGram.checkLocal c23M c23S 2) c23t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246769) c23tl c23tr (by decide +kernel) c23tl_closed c23tr_closed
noncomputable def c23 : VerifiedNonhalting4 := ⟨c23M,
  GhostNGram.check_neverHalts c23M c23S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c23t_closed)⟩
noncomputable def c24M : Machine 4 := unpackMachine4 9101765537
noncomputable def c24tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xa6a3df100003e8f7940154033e680aa40006794000000006000003def180000147bc60000051ef794
noncomputable def c24tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xb47b22a405880cc8a9000af7b22a40000003281000af7d1f10002d1f47c42a900000a040003de3281
noncomputable def c24tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 23757408196) c24tll c24tlr
noncomputable def c24tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x154fa3d8fc05551ef63f01546a3d8fcb15000663f0162033d53805500004030154f7bd8fc0589a8fa320162f7be8c8058d1efa32000b47bd4394828000302000a0001438002bdef50e2c62001a8c8058be8fa32
noncomputable def c24t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 698300585) c24tl c24tr
noncomputable def c24S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x28fa3df401a8fa3cd47d1ef7bde033c0030000), (unpackWindows 5 3 5 0xb1015455200028000), c24t⟩
theorem c24tll_closed : every (GhostNGram.checkLocal c24M c24S 2) c24tll.values = true := by
  decide +kernel
theorem c24tlr_closed : every (GhostNGram.checkLocal c24M c24S 2) c24tlr.values = true := by
  decide +kernel
theorem c24tl_closed : every (GhostNGram.checkLocal c24M c24S 2) c24tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 23757408196) c24tll c24tlr (by decide +kernel) c24tll_closed c24tlr_closed
theorem c24tr_closed : every (GhostNGram.checkLocal c24M c24S 2) c24tr.values = true := by
  decide +kernel
theorem c24t_closed : every (GhostNGram.checkLocal c24M c24S 2) c24t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 698300585) c24tl c24tr (by decide +kernel) c24tl_closed c24tr_closed
noncomputable def c24 : VerifiedNonhalting4 := ⟨c24M,
  GhostNGram.check_neverHalts c24M c24S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c24t_closed)⟩
noncomputable def c25M : Machine 4 := unpackMachine4 10381765537
noncomputable def c25tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x1278ca0400299f58a90000000ca0400299927c42a900000a040003de328100012649e50000324f7940000f649e50000324f1800000000060000049ef1802a900019e5005500cfaa0
noncomputable def c25tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x553d9263f015526498fc055324f63f0154000100cb15000663f015466498fc002c9ec92a000ac9324a8002b24f50e000a0001438002c9ef50e016203324a805880cf556
noncomputable def c25t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1409420362498) c25tl c25tr
noncomputable def c25S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x12649ec91992649f27bc067b24c93d803300030000), (unpackWindows 5 3 5 0xb1015455200028000), c25t⟩
theorem c25tl_closed : every (GhostNGram.checkLocal c25M c25S 2) c25tl.values = true := by
  decide +kernel
theorem c25tr_closed : every (GhostNGram.checkLocal c25M c25S 2) c25tr.values = true := by
  decide +kernel
theorem c25t_closed : every (GhostNGram.checkLocal c25M c25S 2) c25t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1409420362498) c25tl c25tr (by decide +kernel) c25tl_closed c25tr_closed
noncomputable def c25 : VerifiedNonhalting4 := ⟨c25M,
  GhostNGram.check_neverHalts c25M c25S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c25t_closed)⟩
noncomputable def c26M : Machine 4 := unpackMachine4 21901765537
noncomputable def c26tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc00c4003cc00f0c0f0000c000f0c03c3c0f0
noncomputable def c26tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30fc403f1c0fc4f0f1c03c430f1cc3c7f0f1
noncomputable def c26tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c26tll c26tlr
noncomputable def c26tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xf00ffc003300fff0cecc338f0ce3000ff00e0c038f00efcfc433f1ccfc4f3f10c00830ce
noncomputable def c26t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246769) c26tl c26tr
noncomputable def c26S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c26t⟩
theorem c26tll_closed : every (GhostNGram.checkLocal c26M c26S 2) c26tll.values = true := by
  decide +kernel
theorem c26tlr_closed : every (GhostNGram.checkLocal c26M c26S 2) c26tlr.values = true := by
  decide +kernel
theorem c26tl_closed : every (GhostNGram.checkLocal c26M c26S 2) c26tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c26tll c26tlr (by decide +kernel) c26tll_closed c26tlr_closed
theorem c26tr_closed : every (GhostNGram.checkLocal c26M c26S 2) c26tr.values = true := by
  decide +kernel
theorem c26t_closed : every (GhostNGram.checkLocal c26M c26S 2) c26t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246769) c26tl c26tr (by decide +kernel) c26tl_closed c26tr_closed
noncomputable def c26 : VerifiedNonhalting4 := ⟨c26M,
  GhostNGram.check_neverHalts c26M c26S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c26t_closed)⟩
noncomputable def c27M : Machine 4 := unpackMachine4 23181765537
noncomputable def c27tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x1278ca0400299f58a90000000ca0400299b27c42a900000a040003de3281000126c9e50000364f7940000f6c9e50000364f1800000000060000049ef1802a900019e5005500cfaa0
noncomputable def c27tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x553db26bf015526c9afc055364f6bf0154000100cb1500066bf015466c9afc002c9ed92a000ad9364a8002b64f50e000a0001438002c9ef50e016203364a805880cf556
noncomputable def c27t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1409420362498) c27tl c27tr
noncomputable def c27S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x126c9ed919b26c9f27bc067b64d93da03340030000), (unpackWindows 5 3 5 0xb1015455200028000), c27t⟩
theorem c27tl_closed : every (GhostNGram.checkLocal c27M c27S 2) c27tl.values = true := by
  decide +kernel
theorem c27tr_closed : every (GhostNGram.checkLocal c27M c27S 2) c27tr.values = true := by
  decide +kernel
theorem c27t_closed : every (GhostNGram.checkLocal c27M c27S 2) c27t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1409420362498) c27tl c27tr (by decide +kernel) c27tl_closed c27tr_closed
noncomputable def c27 : VerifiedNonhalting4 := ⟨c27M,
  GhostNGram.check_neverHalts c27M c27S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c27t_closed)⟩
noncomputable def c28M : Machine 4 := unpackMachine4 141765557
noncomputable def c28t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf03b003f3c4c0230380f1c3c703c00c003c00c4cf1
noncomputable def c28S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c28t⟩
theorem c28t_closed : every (GhostNGram.checkLocal c28M c28S 1) c28t.values = true := by
  decide +kernel
noncomputable def c28 : VerifiedNonhalting4 := ⟨c28M,
  GhostNGram.check_neverHalts c28M c28S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c28t_closed)⟩
noncomputable def c29M : Machine 4 := unpackMachine4 141781577
noncomputable def c29tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc00f000313ccc3f330000f3c3300ccc30330000c0033030cc33330
noncomputable def c29tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3fcf1c00343cf1cf3c4fcf1c33c4ccf1003c700f1033c7ccf1
noncomputable def c29tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196657) c29tll c29tlr
noncomputable def c29trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xff33430020f3373ccd3f3370ccd33337c30dc0c34c30d03337cccd
noncomputable def c29trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc0c3f030cf30efcc38c0030c038330ec0308c0c2f030b330e
noncomputable def c29tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 194) c29trl c29trr
noncomputable def c29t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 781) c29tl c29tr
noncomputable def c29S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c29t⟩
theorem c29tll_closed : every (GhostNGram.checkLocal c29M c29S 2) c29tll.values = true := by
  decide +kernel
theorem c29tlr_closed : every (GhostNGram.checkLocal c29M c29S 2) c29tlr.values = true := by
  decide +kernel
theorem c29tl_closed : every (GhostNGram.checkLocal c29M c29S 2) c29tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196657) c29tll c29tlr (by decide +kernel) c29tll_closed c29tlr_closed
theorem c29trl_closed : every (GhostNGram.checkLocal c29M c29S 2) c29trl.values = true := by
  decide +kernel
theorem c29trr_closed : every (GhostNGram.checkLocal c29M c29S 2) c29trr.values = true := by
  decide +kernel
theorem c29tr_closed : every (GhostNGram.checkLocal c29M c29S 2) c29tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 194) c29trl c29trr (by decide +kernel) c29trl_closed c29trr_closed
theorem c29t_closed : every (GhostNGram.checkLocal c29M c29S 2) c29t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 781) c29tl c29tr (by decide +kernel) c29tl_closed c29tr_closed
noncomputable def c29 : VerifiedNonhalting4 := ⟨c29M,
  GhostNGram.check_neverHalts c29M c29S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c29t_closed)⟩
noncomputable def c30M : Machine 4 := unpackMachine4 141789577
noncomputable def c30tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc00c400f1000f0f330fccc3003c0ccc0c330f0cc00330000c30030c0cc33330
noncomputable def c30tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3000d03337fcf1cf3c4fcf100034ccf1f33c40cf1303c7c0f1c33c43cf1
noncomputable def c30tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196849) c30tll c30tlr
noncomputable def c30trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3c0c20c03b00c20c00800c230308fccdff3343ccd33337cccdcf3340002
noncomputable def c30trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc0c3f030c00c3fcc38c003c030c330eccc38c30e00c3b030ef0c38f30e
noncomputable def c30tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208910) c30trl c30trr
noncomputable def c30t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 199885) c30tl c30tr
noncomputable def c30S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c30t⟩
theorem c30tll_closed : every (GhostNGram.checkLocal c30M c30S 2) c30tll.values = true := by
  decide +kernel
theorem c30tlr_closed : every (GhostNGram.checkLocal c30M c30S 2) c30tlr.values = true := by
  decide +kernel
theorem c30tl_closed : every (GhostNGram.checkLocal c30M c30S 2) c30tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196849) c30tll c30tlr (by decide +kernel) c30tll_closed c30tlr_closed
theorem c30trl_closed : every (GhostNGram.checkLocal c30M c30S 2) c30trl.values = true := by
  decide +kernel
theorem c30trr_closed : every (GhostNGram.checkLocal c30M c30S 2) c30trr.values = true := by
  decide +kernel
theorem c30tr_closed : every (GhostNGram.checkLocal c30M c30S 2) c30tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208910) c30trl c30trr (by decide +kernel) c30trl_closed c30trr_closed
theorem c30t_closed : every (GhostNGram.checkLocal c30M c30S 2) c30t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 199885) c30tl c30tr (by decide +kernel) c30tl_closed c30tr_closed
noncomputable def c30 : VerifiedNonhalting4 := ⟨c30M,
  GhostNGram.check_neverHalts c30M c30S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c30t_closed)⟩
noncomputable def c31M : Machine 4 := unpackMachine4 141813577
noncomputable def c31tll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 11 0x574c81b49f5075d3206d27d40014c46029f5015d31180a7d41d74c46029f505ce6000064450000519181b300000000000c00000081b4830014c2000064450c51719181b38
noncomputable def c31tlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 10 0x15d75b49f74c4575d80a7dd3175d76029f74c4015d6d27dd3100001181b4854000580a7dd315ce600000140400000000c50100001b4831404015d80a7dd31
noncomputable def c31tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 91293824845057) c31tll c31tlr
noncomputable def c31trl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 11 0xc51700018e465173801918188000500000c0e0001606d23038014c0064602274c5001915e04c2050000060274c51181b4974531419180a6d74c50646029b4e60500000602
noncomputable def c31trr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 10 0x75d31181b512c574c1918142b75d30646050ac014c4606d44b75d7606d231f8014c0000080315d75180a31f9d75d46028c7e15d7606d231f945ce0000181b
noncomputable def c31tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 1500118158462) c31trl c31trr
noncomputable def c31t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 518271239970097) c31tl c31tr
noncomputable def c31S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 6 0x64604606e06d200645180a000180000), (unpackWindows 13 3 6 0x1d75d15d74015d5ce60c51774c5145ce75d30574c005305308000140000), c31t⟩
theorem c31tll_closed : every (GhostNGram.checkLocal c31M c31S 2) c31tll.values = true := by
  decide +kernel
theorem c31tlr_closed : every (GhostNGram.checkLocal c31M c31S 2) c31tlr.values = true := by
  decide +kernel
theorem c31tl_closed : every (GhostNGram.checkLocal c31M c31S 2) c31tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 91293824845057) c31tll c31tlr (by decide +kernel) c31tll_closed c31tlr_closed
theorem c31trl_closed : every (GhostNGram.checkLocal c31M c31S 2) c31trl.values = true := by
  decide +kernel
theorem c31trr_closed : every (GhostNGram.checkLocal c31M c31S 2) c31trr.values = true := by
  decide +kernel
theorem c31tr_closed : every (GhostNGram.checkLocal c31M c31S 2) c31tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 1500118158462) c31trl c31trr (by decide +kernel) c31trl_closed c31trr_closed
theorem c31t_closed : every (GhostNGram.checkLocal c31M c31S 2) c31t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 518271239970097) c31tl c31tr (by decide +kernel) c31tl_closed c31tr_closed
noncomputable def c31 : VerifiedNonhalting4 := ⟨c31M,
  GhostNGram.check_neverHalts c31M c31S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c31t_closed)⟩
noncomputable def c32M : Machine 4 := unpackMachine4 141821577
noncomputable def c32tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x5562527ec0154fc49fb000299fcba801552949fb00555e527ec2a900019e5000072f27940000000060000049e61800001879860000049f8794
noncomputable def c32tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xaaa49f863d01552933744aaa625263d2aa9cbc98f4aaa3f1263d0000fe5e054aaa4a5263d0000000ca040003cc32810001cbc0a04aaa5e5263d
noncomputable def c32tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 731218182785) c32tll c32tlr
noncomputable def c32trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2ca4fc2a000b893f0a8002c9e650e000b879943805500cfe220001793cc080003f0f302015589337440553f0cdd1520a0000c08002800050e
noncomputable def c32trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x55624fa1b0154fc3e86c05500004030155293e86c0555e4fa1b2ab6fc4a4c8aadc9f89322ab7794a4c8aade2529322ab7cbca4c8002bf97942
noncomputable def c32tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 733846251826) c32trl c32trr
noncomputable def c32t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22915894737) c32tl c32tr
noncomputable def c32S : GhostNGram.Certificate 4 := ⟨(unpackWindows 17 3 5 0x19fc93f0fe5df8972f2c4a5794a5293f0fc49f793e52780cfc3cd27980030000), (unpackWindows 4 3 5 0x15455200028000), c32t⟩
theorem c32tll_closed : every (GhostNGram.checkLocal c32M c32S 2) c32tll.values = true := by
  decide +kernel
theorem c32tlr_closed : every (GhostNGram.checkLocal c32M c32S 2) c32tlr.values = true := by
  decide +kernel
theorem c32tl_closed : every (GhostNGram.checkLocal c32M c32S 2) c32tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 731218182785) c32tll c32tlr (by decide +kernel) c32tll_closed c32tlr_closed
theorem c32trl_closed : every (GhostNGram.checkLocal c32M c32S 2) c32trl.values = true := by
  decide +kernel
theorem c32trr_closed : every (GhostNGram.checkLocal c32M c32S 2) c32trr.values = true := by
  decide +kernel
theorem c32tr_closed : every (GhostNGram.checkLocal c32M c32S 2) c32tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 733846251826) c32trl c32trr (by decide +kernel) c32trl_closed c32trr_closed
theorem c32t_closed : every (GhostNGram.checkLocal c32M c32S 2) c32t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22915894737) c32tl c32tr (by decide +kernel) c32tl_closed c32tr_closed
noncomputable def c32 : VerifiedNonhalting4 := ⟨c32M,
  GhostNGram.check_neverHalts c32M c32S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c32t_closed)⟩
noncomputable def c33M : Machine 4 := unpackMachine4 141829577
noncomputable def c33tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x2a900000a0400000032812aac0051f30002e61aca855a7986b2a26ab00147cc000b47eb2a1569d19aca8000a67eb2a0aa4000679400000000600000660618055a6666b2a1569d1faca8
noncomputable def c33tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x2aaccd661366ab335984d2aad0d66704aab3f599c19aacfd667066ab43599c12aaccd667066ab000663d9aac00518f66ab00069b10000fd6605400043598159aac00526c66ab33599c1
noncomputable def c33tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 67908225) c33tll c33tlr
noncomputable def c33trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x1540a3f56ad35028fd5ab4d4033356805500cfd2255a6000294ad35028cd5a000b98194380006b30302000a000143a6ab435984d9aacfd66134aab435984d520a0000c095698000a1a
noncomputable def c33trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x2d35028fb6bb4d5acc2daed35028cb6b0155acc2c6ed3500ccb6bb4d4033edad569d1fa56655a79869599569d19a566b4d5acc3569569999a56655a667e95980550000403
noncomputable def c33tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22929411418) c33trl c33trr
noncomputable def c33t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 733163657293) c33tl c33tr
noncomputable def c33S : GhostNGram.Certificate 4 := ⟨(unpackWindows 17 3 5 0x661aa3f467ea8cd199a86b2fd659ac8014d6600a3c067828c019998180030000), (unpackWindows 8 3 5 0x9aac5559569da6a015455200028000), c33t⟩
theorem c33tll_closed : every (GhostNGram.checkLocal c33M c33S 2) c33tll.values = true := by
  decide +kernel
theorem c33tlr_closed : every (GhostNGram.checkLocal c33M c33S 2) c33tlr.values = true := by
  decide +kernel
theorem c33tl_closed : every (GhostNGram.checkLocal c33M c33S 2) c33tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 67908225) c33tll c33tlr (by decide +kernel) c33tll_closed c33tlr_closed
theorem c33trl_closed : every (GhostNGram.checkLocal c33M c33S 2) c33trl.values = true := by
  decide +kernel
theorem c33trr_closed : every (GhostNGram.checkLocal c33M c33S 2) c33trr.values = true := by
  decide +kernel
theorem c33tr_closed : every (GhostNGram.checkLocal c33M c33S 2) c33tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22929411418) c33trl c33trr (by decide +kernel) c33trl_closed c33trr_closed
theorem c33t_closed : every (GhostNGram.checkLocal c33M c33S 2) c33t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 733163657293) c33tl c33tr (by decide +kernel) c33tl_closed c33tr_closed
noncomputable def c33 : VerifiedNonhalting4 := ⟨c33M,
  GhostNGram.check_neverHalts c33M c33S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c33t_closed)⟩
noncomputable def c34M : Machine 4 := unpackMachine4 141837577
noncomputable def c34tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x9ab8001a6c4aa400002810000000ca040003f59815022747eb2a01c9d1faca800000000600aa40006794000a67eb2a26ae00147cc
noncomputable def c34tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x15c98000a1a0038fd661354828000302000a000143800e3f599c19aac00198f66ab001463d0010fd667040043f5984d
noncomputable def c34tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2658047969713) c34tll c34tlr
noncomputable def c34trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x6b3040344d40a3f5cb935028fd720154000100c089d1fa5665726000294808999fa566072667e95981c9d1fa566
noncomputable def c34trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x6b30e73e4d4033edad135028fb6be4d40a3edaf935028ce5b44d4033396f93500cce5b44d40a3396d13500cfb6b
noncomputable def c34tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 112397859) c34trl c34trr
noncomputable def c34t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22817864994) c34tl c34tr
noncomputable def c34S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0xa3f467e9fac8014051e033c0030000), (unpackWindows 11 3 5 0x1357000e03930227c9a913500aa2a9000200028000), c34t⟩
theorem c34tll_closed : every (GhostNGram.checkLocal c34M c34S 2) c34tll.values = true := by
  decide +kernel
theorem c34tlr_closed : every (GhostNGram.checkLocal c34M c34S 2) c34tlr.values = true := by
  decide +kernel
theorem c34tl_closed : every (GhostNGram.checkLocal c34M c34S 2) c34tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2658047969713) c34tll c34tlr (by decide +kernel) c34tll_closed c34tlr_closed
theorem c34trl_closed : every (GhostNGram.checkLocal c34M c34S 2) c34trl.values = true := by
  decide +kernel
theorem c34trr_closed : every (GhostNGram.checkLocal c34M c34S 2) c34trr.values = true := by
  decide +kernel
theorem c34tr_closed : every (GhostNGram.checkLocal c34M c34S 2) c34tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 112397859) c34trl c34trr (by decide +kernel) c34trl_closed c34trr_closed
theorem c34t_closed : every (GhostNGram.checkLocal c34M c34S 2) c34t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22817864994) c34tl c34tr (by decide +kernel) c34tl_closed c34tr_closed
noncomputable def c34 : VerifiedNonhalting4 := ⟨c34M,
  GhostNGram.check_neverHalts c34M c34S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c34t_closed)⟩
noncomputable def c35M : Machine 4 := unpackMachine4 141861577
noncomputable def c35tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x135c7599d55cd71d66756aeb00002810000000ca040004759995000a68eb2c26ba9a3acb800000000600ac40006894abac001a250ac40000281
noncomputable def c35tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x5600004035d5c0002c6c05600d1d229aea0019d1975700d1d5a620a0000c09d6280003029ae668e979413580d1ae95cd60346ba4002800060e
noncomputable def c35t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2577638885) c35tl c35tr
noncomputable def c35S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x347403440030000), (unpackWindows 11 3 5 0x1575a6bacd730026bab80562e6b04d656200028000), c35t⟩
theorem c35tl_closed : every (GhostNGram.checkLocal c35M c35S 2) c35tl.values = true := by
  decide +kernel
theorem c35tr_closed : every (GhostNGram.checkLocal c35M c35S 2) c35tr.values = true := by
  decide +kernel
theorem c35t_closed : every (GhostNGram.checkLocal c35M c35S 2) c35t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2577638885) c35tl c35tr (by decide +kernel) c35tl_closed c35tr_closed
noncomputable def c35 : VerifiedNonhalting4 := ⟨c35M,
  GhostNGram.check_neverHalts c35M c35S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c35t_closed)⟩
noncomputable def c36M : Machine 4 := unpackMachine4 141869577
noncomputable def c36tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3cc00f333303ccc3f33030cc3c330000c00330c0cc03330
noncomputable def c36tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xff3c43cf1cf3c4fcf1c33c4ccf1003c700f1033c7ccf1
noncomputable def c36tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196657) c36tll c36tlr
noncomputable def c36trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x308fcfdff3f43002f33f43cfd033f70cfd333f73cfd
noncomputable def c36trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf030ff30e3000cc0c30cc3b330e3030bc0c20c038f30e
noncomputable def c36tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196802) c36trl c36trr
noncomputable def c36t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196669) c36tl c36tr
noncomputable def c36S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c36t⟩
theorem c36tll_closed : every (GhostNGram.checkLocal c36M c36S 2) c36tll.values = true := by
  decide +kernel
theorem c36tlr_closed : every (GhostNGram.checkLocal c36M c36S 2) c36tlr.values = true := by
  decide +kernel
theorem c36tl_closed : every (GhostNGram.checkLocal c36M c36S 2) c36tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196657) c36tll c36tlr (by decide +kernel) c36tll_closed c36tlr_closed
theorem c36trl_closed : every (GhostNGram.checkLocal c36M c36S 2) c36trl.values = true := by
  decide +kernel
theorem c36trr_closed : every (GhostNGram.checkLocal c36M c36S 2) c36trr.values = true := by
  decide +kernel
theorem c36tr_closed : every (GhostNGram.checkLocal c36M c36S 2) c36tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196802) c36trl c36trr (by decide +kernel) c36trl_closed c36trr_closed
theorem c36t_closed : every (GhostNGram.checkLocal c36M c36S 2) c36t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196669) c36tl c36tr (by decide +kernel) c36tl_closed c36tr_closed
noncomputable def c36 : VerifiedNonhalting4 := ⟨c36M,
  GhostNGram.check_neverHalts c36M c36S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c36t_closed)⟩
noncomputable def c37M : Machine 4 := unpackMachine4 141909577
noncomputable def c37tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x11b55e5400000032810000f30ca0400036d5795000a66daaa0002d636aa80000000060000055e61802a900019a50aa40000281
noncomputable def c37tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x555aaf91b01540336c880555ab1b4a0154000100c002800050e2aa51b562f5482800030200016abcc08002d5e650e
noncomputable def c37t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 732617857213) c37tl c37tr
noncomputable def c37S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x2b1b19b68daadb56d58daaf019b57980030000), (unpackWindows 4 3 5 0x15455200028000), c37t⟩
theorem c37tl_closed : every (GhostNGram.checkLocal c37M c37S 2) c37tl.values = true := by
  decide +kernel
theorem c37tr_closed : every (GhostNGram.checkLocal c37M c37S 2) c37tr.values = true := by
  decide +kernel
theorem c37t_closed : every (GhostNGram.checkLocal c37M c37S 2) c37t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 732617857213) c37tl c37tr (by decide +kernel) c37tl_closed c37tr_closed
noncomputable def c37 : VerifiedNonhalting4 := ⟨c37M,
  GhostNGram.check_neverHalts c37M c37S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c37t_closed)⟩
noncomputable def c38M : Machine 4 := unpackMachine4 141917577
noncomputable def c38t : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x5271b5b000149bd00c0005271b23015403368894828000302000a000143805500004030010da4e2f400000032810000da4de5400299b49a800000000600aa400066942a900000a0400b36938c5
noncomputable def c38S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x19b46d2603340030000), (unpackWindows 4 3 5 0x15455200028000), c38t⟩
theorem c38t_closed : every (GhostNGram.checkLocal c38M c38S 2) c38t.values = true := by
  decide +kernel
noncomputable def c38 : VerifiedNonhalting4 := ⟨c38M,
  GhostNGram.check_neverHalts c38M c38S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c38t_closed)⟩
noncomputable def c39M : Machine 4 := unpackMachine4 141773597
noncomputable def c39t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc30ccc3c00cc0230380c300340f1c3c703c00c003c00c700d
noncomputable def c39S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c39t⟩
theorem c39t_closed : every (GhostNGram.checkLocal c39M c39S 1) c39t.values = true := by
  decide +kernel
noncomputable def c39 : VerifiedNonhalting4 := ⟨c39M,
  GhostNGram.check_neverHalts c39M c39S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c39t_closed)⟩
noncomputable def c40M : Machine 4 := unpackMachine4 141781597
noncomputable def c40t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc30ccc3c00cc0230380c300340f1c3c703c00c003c00c700d
noncomputable def c40S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c40t⟩
theorem c40t_closed : every (GhostNGram.checkLocal c40M c40S 1) c40t.values = true := by
  decide +kernel
noncomputable def c40 : VerifiedNonhalting4 := ⟨c40M,
  GhostNGram.check_neverHalts c40M c40S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c40t_closed)⟩
noncomputable def c41M : Machine 4 := unpackMachine4 141789597
noncomputable def c41tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x370f133c7cf1c0f003100c303000f00f1
noncomputable def c41tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cc3030f0c3330fc0e0008c02303b003
noncomputable def c41t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12301) c41tl c41tr
noncomputable def c41S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c41t⟩
theorem c41tl_closed : every (GhostNGram.checkLocal c41M c41S 1) c41tl.values = true := by
  decide +kernel
theorem c41tr_closed : every (GhostNGram.checkLocal c41M c41S 1) c41tr.values = true := by
  decide +kernel
theorem c41t_closed : every (GhostNGram.checkLocal c41M c41S 1) c41t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12301) c41tl c41tr (by decide +kernel) c41tl_closed c41tr_closed
noncomputable def c41 : VerifiedNonhalting4 := ⟨c41M,
  GhostNGram.check_neverHalts c41M c41S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c41t_closed)⟩
noncomputable def c42M : Machine 4 := unpackMachine4 141797597
noncomputable def c42t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcc3030f0c3000cc02303b00300340f1c3c703c00c003c00c700d
noncomputable def c42S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c42t⟩
theorem c42t_closed : every (GhostNGram.checkLocal c42M c42S 1) c42t.values = true := by
  decide +kernel
noncomputable def c42 : VerifiedNonhalting4 := ⟨c42M,
  GhostNGram.check_neverHalts c42M c42S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c42t_closed)⟩
noncomputable def c43M : Machine 4 := unpackMachine4 141813597
noncomputable def c43tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcc3c4f0f1f03c700f1303c430f1c00c4003cc00f0c030000c30030f00c000f1
noncomputable def c43tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc0c3f030c00c33000fc003c030f300e3c038300200037000d0c03bf00e
noncomputable def c43t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258289) c43tl c43tr
noncomputable def c43S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c43t⟩
theorem c43tl_closed : every (GhostNGram.checkLocal c43M c43S 2) c43tl.values = true := by
  decide +kernel
theorem c43tr_closed : every (GhostNGram.checkLocal c43M c43S 2) c43tr.values = true := by
  decide +kernel
theorem c43t_closed : every (GhostNGram.checkLocal c43M c43S 2) c43t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258289) c43tl c43tr (by decide +kernel) c43tl_closed c43tr_closed
noncomputable def c43 : VerifiedNonhalting4 := ⟨c43M,
  GhostNGram.check_neverHalts c43M c43S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c43t_closed)⟩
noncomputable def c44M : Machine 4 := unpackMachine4 141829597
noncomputable def c44tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x2a900000a04000000328155a7986b2a0aab00147cc9aac0051f30002d19aca855a7466b2a0aa40006794000000006000006606180000a666b2a0002e61aca8
noncomputable def c44tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x9aad0d66704aab335984d2aaccd667066ab33599c12aad0d66704aae000663d2ab800518f66ab00069b10000cd6605400043598159aac00526c66ae001463d
noncomputable def c44tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 67908225) c44tll c44tlr
noncomputable def c44trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x55a66669599569d19a56655a600029480556b30d5ab4d5acc3568002800050e000b981943948280003022aad0d661366ab435984d0001acc0c095698000a1a
noncomputable def c44trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2d35028cb6bb4d5acc2dac055028fe5bb4d40a3f96ed3500ccb6b0154000100c0556b30b1b015403335c8055028cd72b4d40a335c805500cfe23
noncomputable def c44tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1471536014694) c44trl c44trr
noncomputable def c44t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2657296422989) c44tl c44tr
noncomputable def c44S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0xcc354668ccd435966b20053598028c019998180030000), (unpackWindows 8 3 5 0x9aac5559569da6a015455200028000), c44t⟩
theorem c44tll_closed : every (GhostNGram.checkLocal c44M c44S 2) c44tll.values = true := by
  decide +kernel
theorem c44tlr_closed : every (GhostNGram.checkLocal c44M c44S 2) c44tlr.values = true := by
  decide +kernel
theorem c44tl_closed : every (GhostNGram.checkLocal c44M c44S 2) c44tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 67908225) c44tll c44tlr (by decide +kernel) c44tll_closed c44tlr_closed
theorem c44trl_closed : every (GhostNGram.checkLocal c44M c44S 2) c44trl.values = true := by
  decide +kernel
theorem c44trr_closed : every (GhostNGram.checkLocal c44M c44S 2) c44trr.values = true := by
  decide +kernel
theorem c44tr_closed : every (GhostNGram.checkLocal c44M c44S 2) c44tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1471536014694) c44trl c44trr (by decide +kernel) c44trl_closed c44trr_closed
theorem c44t_closed : every (GhostNGram.checkLocal c44M c44S 2) c44t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2657296422989) c44tl c44tr (by decide +kernel) c44tl_closed c44tr_closed
noncomputable def c44 : VerifiedNonhalting4 := ⟨c44M,
  GhostNGram.check_neverHalts c44M c44S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c44t_closed)⟩
noncomputable def c45M : Machine 4 := unpackMachine4 141837597
noncomputable def c45tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x340f1c3c403100c003cc0f3031
noncomputable def c45tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x330c0c3c30f0033008c0e000cc03
noncomputable def c45t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12301) c45tl c45tr
noncomputable def c45S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c45t⟩
theorem c45tl_closed : every (GhostNGram.checkLocal c45M c45S 1) c45tl.values = true := by
  decide +kernel
theorem c45tr_closed : every (GhostNGram.checkLocal c45M c45S 1) c45tr.values = true := by
  decide +kernel
theorem c45t_closed : every (GhostNGram.checkLocal c45M c45S 1) c45t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12301) c45tl c45tr (by decide +kernel) c45tl_closed c45tr_closed
noncomputable def c45 : VerifiedNonhalting4 := ⟨c45M,
  GhostNGram.check_neverHalts c45M c45S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c45t_closed)⟩
noncomputable def c46M : Machine 4 := unpackMachine4 141869597
noncomputable def c46t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc30ccc3c00cc0230380c300f40f1c3c703c00c003c00c703d
noncomputable def c46S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c46t⟩
theorem c46t_closed : every (GhostNGram.checkLocal c46M c46S 1) c46t.values = true := by
  decide +kernel
noncomputable def c46 : VerifiedNonhalting4 := ⟨c46M,
  GhostNGram.check_neverHalts c46M c46S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c46t_closed)⟩
noncomputable def c47M : Machine 4 := unpackMachine4 141877597
noncomputable def c47t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x330c0c3c30f0033008c0e300c03d03c70f100c403000f303cc0c703d
noncomputable def c47S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c47t⟩
theorem c47t_closed : every (GhostNGram.checkLocal c47M c47S 1) c47t.values = true := by
  decide +kernel
noncomputable def c47 : VerifiedNonhalting4 := ⟨c47M,
  GhostNGram.check_neverHalts c47M c47S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c47t_closed)⟩
noncomputable def c48M : Machine 4 := unpackMachine4 141901597
noncomputable def c48tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3dc3c4cf1f3c403100c003cc0f00f1
noncomputable def c48tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf30f0c3330f0033008c0ef0380c3
noncomputable def c48t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12349) c48tl c48tr
noncomputable def c48S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c48t⟩
theorem c48tl_closed : every (GhostNGram.checkLocal c48M c48S 1) c48tl.values = true := by
  decide +kernel
theorem c48tr_closed : every (GhostNGram.checkLocal c48M c48S 1) c48tr.values = true := by
  decide +kernel
theorem c48t_closed : every (GhostNGram.checkLocal c48M c48S 1) c48t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12349) c48tl c48tr (by decide +kernel) c48tl_closed c48tr_closed
noncomputable def c48 : VerifiedNonhalting4 := ⟨c48M,
  GhostNGram.check_neverHalts c48M c48S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c48t_closed)⟩
noncomputable def c49M : Machine 4 := unpackMachine4 141909597
noncomputable def c49tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x4f178952ab40019af400000032810001130ca040003717895000a66e2ea0002de78ba8000000006000005e261802a900019e50aa40000281
noncomputable def c49tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x154033f48c05500cdc6a0154000100c05562f1a1b000a0001438002de2650e2aa93c5e715482800030200018bc4c0805562f3c52
noncomputable def c49t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 732886563269) c49tl c49tr
noncomputable def c49S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x2f3c19b89e2edc5f179e2f1019b78980030000), (unpackWindows 4 3 5 0x15455200028000), c49t⟩
theorem c49tl_closed : every (GhostNGram.checkLocal c49M c49S 2) c49tl.values = true := by
  decide +kernel
theorem c49tr_closed : every (GhostNGram.checkLocal c49M c49S 2) c49tr.values = true := by
  decide +kernel
theorem c49t_closed : every (GhostNGram.checkLocal c49M c49S 2) c49t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 732886563269) c49tl c49tr (by decide +kernel) c49tl_closed c49tr_closed
noncomputable def c49 : VerifiedNonhalting4 := ⟨c49M,
  GhostNGram.check_neverHalts c49M c49S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c49t_closed)⟩
noncomputable def c50M : Machine 4 := unpackMachine4 141917597
noncomputable def c50t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc30ccc3c00cc0230380c300f40f1c3c703c00c003c00c703d
noncomputable def c50S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c50t⟩
theorem c50t_closed : every (GhostNGram.checkLocal c50M c50S 1) c50t.values = true := by
  decide +kernel
noncomputable def c50 : VerifiedNonhalting4 := ⟨c50M,
  GhostNGram.check_neverHalts c50M c50S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c50t_closed)⟩
noncomputable def c51M : Machine 4 := unpackMachine4 141973217
noncomputable def c51tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30f1cc3c700f1303c7c0f1f00c30031000c30030300c000f1
noncomputable def c51tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf000cf00efc038c0030c008300efc3c4000dc0037300e
noncomputable def c51t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61681) c51tl c51tr
noncomputable def c51S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c51t⟩
theorem c51tl_closed : every (GhostNGram.checkLocal c51M c51S 2) c51tl.values = true := by
  decide +kernel
theorem c51tr_closed : every (GhostNGram.checkLocal c51M c51S 2) c51tr.values = true := by
  decide +kernel
theorem c51t_closed : every (GhostNGram.checkLocal c51M c51S 2) c51t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61681) c51tl c51tr (by decide +kernel) c51tl_closed c51tr_closed
noncomputable def c51 : VerifiedNonhalting4 := ⟨c51M,
  GhostNGram.check_neverHalts c51M c51S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c51t_closed)⟩
noncomputable def c52M : Machine 4 := unpackMachine4 141997217
noncomputable def c52t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc00cc033008c0e000f0f1003703100c003103c700d
noncomputable def c52S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c52t⟩
theorem c52t_closed : every (GhostNGram.checkLocal c52M c52S 1) c52t.values = true := by
  decide +kernel
noncomputable def c52 : VerifiedNonhalting4 := ⟨c52M,
  GhostNGram.check_neverHalts c52M c52S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c52t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part170
